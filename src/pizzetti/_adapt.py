"""A proposal learned from weighted draws, on top of a b profile (``proposal="gn"``).

The first draws of the profile proposal show where the posterior differs from it: conditionals that are skewed, wider or
narrower than the Laplace approximation, a mean that curves between the grid points, a marginal in b that the Laplace
integral gets wrong. ``fit_map`` turns these draws into a corrected proposal of the same structure, a triangular
(Knothe-Rosenblatt) map

    b            the profile's piecewise-linear density times a smoothed ratio posterior / proposal,
    z_j | b, z_<j  ~  split Student t with mode m_j, widths exp(g_j + h_j) above and exp(g_j - h_j) below it,

for the whitened offsets z = L(b)^-1 (x - mu(b)), standardised with the draws. m_j, g_j and h_j are low-order polynomials
of s (the normal score of b under the profile) and of the previous z, so a conditional can be curved, change its width
and be skewed to either side along the ridge. Their coefficients maximise the weighted log likelihood of the draws, i.e.
they minimise the Kullback-Leibler divergence from the posterior to the proposal, with a ridge penalty that pulls
towards the uncorrected profile; the features are clipped, so the map stays tame where no draws constrain it. The density
is exact and the map is smooth in one Sobol sequence, so the quasi-random draws keep their low noise. Every draw made so
far is kept and weighted against the mixture of all proposals used, which corrects any error of the map."""
import numpy as np
from scipy.special import gammaln, ndtri, stdtrit

from . import _sampling as S

# the sampler (class Learned); n: the draws of a stage of profile_is
N_FIRST = 0.5       # draws of the profile proposal, in units of n
N_ROUND = 0.5       # draws of each round of the learned proposal (_adapt.py)
ROUNDS = 6          # at most this many rounds before the fallbacks (0: no learned proposal)
GROW = 1.0          # growth of the rounds after the second
ESS_LEARN = 2.5     # effective draws per dimension needed to learn a proposal
ESS_PASS = 0.25     # effective sample size a learned proposal must reach, in units of n
W_MAX = 5.0         # largest weight of a single draw, in units of the mean weight, with which the weights pass: a branch that
                    # the proposal misses shows first as a few large weights, before k-hat rises
KHAT_SAFE = 0.3     # ... unless k-hat is below this
BROAD = 0.05        # share of the broad component in the learned proposal
BROAD_OPEN = 0.15   # share of the broad component while a grid is not closed
LOCAL = 0.2         # share of components at the largest weights (above 4 x the mean weight; 0: none)
BOX = 0.2           # share of a component over the whole prior box, where the data say little: the posterior is less than
H_BOX = 7.0         # this many nats (Kullback-Leibler divergence) away from that component, so its draws hit the posterior
GMM = 0.3           # share of a Gaussian mixture fitted to the draws, from the third round on
SPREAD = 0.6        # share of the draws spread along b where the quantiles miss their error target
END_MASS = 0.05     # a grid that did not close: largest share of the mass beyond its end,
N_END = 20          # or this many draws beyond it (inside the support or not: their weights tell what is there)
# the map
NU = 8.0                                             # degrees of freedom of each conditional
RIDGE = 10.0                                         # pseudo-observations behind every coefficient
S_CLIP, Z_CLIP = 2.5, 3.0
SPREAD_POW = 0.2                                     # of the flattened marginal of b (spread_out)
H_MAX = 1.5                                          # largest |h_j| (a ratio of the two widths of 20)


class Profile:
    """The b profile as a density in (b, z): grid bs, density pb on it, conditional means and Cholesky factors."""

    def __init__(self, bs, pb, mus, covs):
        self.bs, self.mus, self.covs = bs, mus, covs
        self.pb0 = pb
        c = np.concatenate([[0.0], np.cumsum(0.5 * (pb[1:] + pb[:-1]) * np.diff(bs))])
        self.cdf, self.Z = c / c[-1], c[-1]

    def cond(self, b):
        bs = self.bs
        k = np.clip(np.searchsorted(bs, b) - 1, 0, len(bs) - 2)
        f = (b - bs[k]) / (bs[k + 1] - bs[k])
        mu = self.mus[k] * (1 - f)[:, None] + self.mus[k + 1] * f[:, None]
        cov = self.covs[k] * (1 - f)[:, None, None] + self.covs[k + 1] * f[:, None, None]
        return mu, np.linalg.cholesky(cov)

    def score(self, b):
        """Normal score of b under the profile's marginal."""
        bs, pb = self.bs, self.pb0
        k = np.clip(np.searchsorted(bs, b) - 1, 0, len(bs) - 2)
        h = bs[k + 1] - bs[k]
        x = np.clip((b - bs[k]) / h, 0.0, 1.0)
        F = self.cdf[k] + h * x * (pb[k] + 0.5 * x * (pb[k + 1] - pb[k])) / self.Z
        return ndtri(np.clip(F, 1e-12, 1 - 1e-12))


def _feat(s, Zp, full=True):
    s = np.clip(s, -S_CLIP, S_CLIP)
    Zp = np.clip(Zp, -Z_CLIP, Z_CLIP)
    c = [np.ones_like(s), s, s * s - 1.0]
    p = Zp.shape[1]
    for i in range(p):
        c += [Zp[:, i], Zp[:, i] ** 2 - 1.0]
        if full:
            c.append(s * Zp[:, i])
            c += [Zp[:, i] * Zp[:, j] for j in range(i)]
    return np.column_stack(c)


def spread_out(mp):
    """The map with its marginal of b flattened (density^SPREAD_POW): more draws in thin tails along the ridge."""
    bs, pb = mp.p.bs, np.maximum(mp.pb, 0.0) ** SPREAD_POW
    return Map(mp.p, pb / np.sum(0.5 * (pb[1:] + pb[:-1]) * np.diff(bs)), mp.coef, mp.za, mp.zb)


class Map:
    def __init__(self, prof, pb, coef, za, zb):
        self.p, self.pb, self.coef, self.za, self.zb = prof, pb, coef, za, zb
        self.seg = 0.5 * (pb[1:] + pb[:-1]) * np.diff(prof.bs)
        self.Z = self.seg.sum()
        self.lc = gammaln((NU + 1) / 2) - gammaln(NU / 2) - 0.5 * np.log(NU * np.pi)

    def sample(self, U):
        """Rows (b, x_rest) from uniforms (n x (1 + dr))."""
        bs, pb = self.p.bs, self.pb
        c = np.cumsum(self.seg) / self.Z
        j = np.minimum(np.searchsorted(c, U[:, 0], side="right"), len(c) - 1)
        pj = self.seg[j] / self.Z
        u = np.clip((U[:, 0] - (c[j] - pj)) / np.maximum(pj, 1e-300), 0.0, 1.0)
        y0, y1 = pb[j], pb[j + 1]
        q = np.sqrt(np.maximum(y0 * y0 + u * (y1 * y1 - y0 * y0), 0.0))
        t = u * (y0 + y1) / np.maximum(y0 + q, 1e-300)
        b = bs[j] + np.clip(t, 0.0, 1.0) * (bs[j + 1] - bs[j])
        s = self.p.score(b)
        z = np.empty((len(b), len(self.coef)))
        for i, (bm, bg, bh) in enumerate(self.coef):
            m, g, h = _parts(s, z[:, :i], bm, bg, bh)
            lo = 1.0 / (1.0 + np.exp(2.0 * h))                       # the mass below the mode
            v = U[:, i + 1]
            low = v < lo
            q = np.where(low, 0.5 * v / lo, 0.5 + 0.5 * (v - lo) / (1.0 - lo))
            z[:, i] = m + np.exp(np.where(low, g - h, g + h)) * stdtrit(NU, np.clip(q, 1e-15, 1.0 - 1e-15))
        mu, L = self.p.cond(b)
        return b, mu + np.einsum("nij,nj->ni", L, self.za + self.zb * z)

    def logpdf(self, b, xr):
        bs = self.p.bs
        out = np.full(len(b), -np.inf)
        ok = (b >= bs[0]) & (b <= bs[-1]) & np.all(np.isfinite(xr), axis=1)
        if not ok.any():
            return out
        b, xr = b[ok], xr[ok]
        with np.errstate(divide="ignore"):
            l_ = np.log(np.interp(b, bs, self.pb) / self.Z)
        mu, L = self.p.cond(b)
        z = (np.linalg.solve(L, (xr - mu)[:, :, None])[:, :, 0] - self.za) / self.zb
        l_ = l_ - np.sum(np.log(self.zb)) - np.sum(np.log(np.diagonal(L, axis1=1, axis2=2)), axis=1)
        s = self.p.score(b)
        for i, (bm, bg, bh) in enumerate(self.coef):
            m, g, h = _parts(s, z[:, :i], bm, bg, bh)
            r = z[:, i] - m
            t = r * np.exp(-np.where(r < 0, g - h, g + h))
            l_ = l_ + self.lc - 0.5 * (NU + 1) * np.log1p(t * t / NU) - g - np.log(np.cosh(h))
        out[ok] = l_
        return out


def _parts(s, Zp, bm, bg, bh):
    B = _feat(s, Zp, False)
    return _feat(s, Zp) @ bm, np.clip(B @ bg, -3.0, 3.0), H_MAX * np.tanh(B @ bh / H_MAX)


def _fit_split_t(A, B, y, W):
    """Coefficients (mode, log width, skewness) of the split t: penalised maximum likelihood by Gauss-Newton steps."""
    na, nb = A.shape[1], B.shape[1]
    th = np.zeros(na + 2 * nb)

    def parts(th):
        g, u = B @ th[na:na + nb], B @ th[na + nb:] / H_MAX
        h = H_MAX * np.tanh(u)
        r = y - A @ th[:na]
        sg = np.where(r < 0, -1.0, 1.0)
        isg = np.exp(-np.clip(g, -3.0, 3.0) - sg * h)
        x = r * isg
        f = W @ (g + np.log(np.cosh(h)) + 0.5 * (NU + 1) * np.log1p(x * x / NU)) + 0.5 * RIDGE * th @ th
        return f, h, 1.0 - np.tanh(u) ** 2, sg, isg, x
    cur = parts(th)
    for _ in range(12):
        f, h, dh, sg, isg, x = cur
        k = (NU + 1) / (NU + x * x)
        J = np.hstack([-A * isg[:, None], -B * x[:, None], -B * (sg * x * dh)[:, None]])
        gr = J.T @ (W * k * x) + RIDGE * th
        gr[na:na + nb] += B.T @ W
        gr[na + nb:] += B.T @ (W * np.tanh(h) * dh)
        H = (J * (W * k)[:, None]).T @ J + RIDGE * np.eye(len(th))
        q = (B * (W * k * x * x)[:, None]).T @ B                     # second derivatives of x in the log widths
        H[na:na + nb, na:na + nb] += q
        H[na + nb:, na + nb:] += (B * (W * (k * x * x + 1.0 / np.cosh(h) ** 2) * dh ** 2)[:, None]).T @ B
        st = -np.linalg.solve(H, gr)
        t = 1.0
        while t > 0.02:
            new = parts(th + t * st)
            if new[0] < f:
                break
            t *= 0.4
        else:
            break
        th, cur = th + t * st, new
        if f - new[0] < 0.1:
            break
    return th[:na], th[na:na + nb], th[na + nb:]


def fit_map(prof, b, xr, w, r1):
    """The map from draws (b, xr) with normalised weights w; r1: q_profile / q_drawn of each draw (its share under the
    profile proposal, for the ratio in b), any normalisation."""
    bs = prof.bs
    ok = (w > 0) & (b >= bs[0]) & (b <= bs[-1])
    b, xr, r1 = b[ok], xr[ok], r1[ok]
    w = np.minimum(w[ok], 0.02)                      # a single draw does not shape the map
    w = w / w.sum()
    neff = 1.0 / np.sum(w ** 2)
    s, sb = prof.score(b), np.clip(prof.score(bs), -4.0, 4.0)
    # marginal of b: smoothed ratio posterior / profile at the grid points
    v = r1 / r1.sum()
    nv = 1.0 / np.sum(v ** 2)
    Kn = np.exp(-0.5 * ((sb[:, None] - np.clip(s, -4, 4)[None, :]) / 0.3) ** 2)
    c = 5.0 / min(neff, nv)
    pb = prof.pb0 * (Kn @ w + c) / (Kn @ v + c)
    mu, L = prof.cond(b)
    z = np.linalg.solve(L, (xr - mu)[:, :, None])[:, :, 0]
    # standardised first: where the cone cuts the posterior off, the Laplace width can be several times too small
    za = w @ z
    zb = np.sqrt(w @ (z - za) ** 2) + 1e-300
    z = (z - za) / zb
    W = w * neff
    coef = []
    for i in range(z.shape[1]):
        coef.append(_fit_split_t(_feat(s, z[:, :i]), _feat(s, z[:, :i], False), z[:, i], W))
    return Map(prof, pb, coef, za, zb)


class Box:
    """A proposal over the whole prior, in the unbounded coordinates of ``T`` (marginal._BoundedCoords): parameters with two
    bounds uniform between them (T14 between its limits at the row's rp and b, b from 0 to the last contact), the others
    from a broad Student t around the draws."""

    def __init__(self, T, X, w, nu=5.0):
        self.T, self.nu = T, nu
        self.flat = np.zeros(X.shape[1], dtype=bool)
        self.flat[[j for j, kind, _, _ in T.cols if kind in ("box", "a14")] + ([T.jb] if T.logit_beta else [])] = True
        with np.errstate(all="ignore"):
            U = T.to_u(X)[:, ~self.flat]
        self.m = w @ U
        self.s = 3.0 * np.sqrt(w @ (U - self.m) ** 2) + 1e-300
        self.lc = gammaln((nu + 1) / 2) - gammaln(nu / 2) - 0.5 * np.log(nu * np.pi)

    def sample(self, U):
        V = np.empty(U.shape)
        u = np.clip(U[:, self.flat], 1e-12, 1.0 - 1e-12)
        V[:, self.flat] = np.log(u) - np.log1p(-u)
        V[:, ~self.flat] = self.m + self.s * stdtrit(self.nu, U[:, ~self.flat])
        return self.T.to_x(V)[0]

    def logpdf(self, X):
        out = np.full(len(X), -np.inf)
        ok = np.all(np.isfinite(X), axis=1)
        with np.errstate(all="ignore"):
            V = self.T.to_u(X[ok])
            v = np.abs(V[:, self.flat])
            t = (V[:, ~self.flat] - self.m) / self.s
            l_ = (np.sum(-v - 2.0 * np.log1p(np.exp(-v)), axis=1) - self.T.to_x(V)[1]
                  + np.sum(self.lc - np.log(self.s) - 0.5 * (self.nu + 1) * np.log1p(t * t / self.nu), axis=1))
        out[ok] = np.where(np.isfinite(l_), l_, -np.inf)
        return out


def local_components(X, w, k_max, share, d_min=1.0):
    """Student-t components (weight, mean, Cholesky factor) at the draws with the largest weights, with the covariance of
    their neighbours (incremental mixture importance sampling, Raftery & Bao 2010): a region that the map still
    misses shows as a few large weights."""
    m = w @ X
    C = ((w[:, None] * (X - m)).T @ (X - m))
    d = X.shape[1]
    s0 = np.sqrt(np.diag(C))
    if not np.all(s0 > 0):
        return []
    Li = np.linalg.inv(np.linalg.cholesky(C + 1e-12 * np.diag(s0 ** 2)))
    Y = (X - m) @ Li.T
    n = len(w)
    k_nn = max(int(0.05 * n), 10 * d)
    centres, comps = [], []
    for j in np.argsort(-w)[: 10 * k_max]:
        if w[j] * n < 4.0 or len(centres) >= k_max:
            break
        if any(np.sum((Y[j] - Y[c]) ** 2) < d_min ** 2 for c in centres):
            continue
        centres.append(j)
        r2 = np.sum((Y - Y[j]) ** 2, axis=1)
        nn = np.argpartition(r2, k_nn)[:k_nn]
        v = 0.5 * (np.minimum(w[nn], 10.0 / n) + 1.0 / n)
        v = v / v.sum()
        D = X[nn] - X[j]
        comps.append((X[j].copy(), np.linalg.cholesky((v[:, None] * D).T @ D + 1e-9 * np.diag(s0 ** 2))))
    return [(share / len(comps), m_, L_) for m_, L_ in comps]



class Learned:
    """Draws of a b profile and of the proposals learned from them.

    The first draws come from the profile proposal. Each round then learns a proposal from all draws so far and draws from
    it: the map (fit_map), a broad component (mass outside the profile gets large weights, which the diagnostics see),
    components at the largest weights (local_components) and, from the third round on, a Gaussian mixture (several
    modes). All draws are weighted against the mixture of all proposals used, each with its number of draws."""

    def __init__(self, first, profile, sample, logpdf, prof, rest, evaluate, rng, n, khat_ok, nu, inflate, closed, view=None, box=None):
        """first: (X, ln p, ln q, labels) of the draws of the profile proposal (sample, logpdf); closed: whether its grid
        closed at both ends; view: rows -> columns whose quantiles the Monte Carlo error covers; box: bounded coordinates of the
        prior (Box)."""
        self.X, self.lp, self.lq, self.lab = first
        self.profile, self.prof, self.rest, self.evaluate = profile, prof, rest, evaluate
        self.rng, self.n, self.khat_ok, self.nu, self.inflate, self.closed = rng, n, khat_ok, nu, inflate, closed
        self.view, self.box = view, box
        self.d = self.X.shape[1]
        self.props, self.LQ = [(len(self.X), logpdf)], [self.lq]
        self.n_rounds, self.final, self.last, self.spread, self.n_eval = 0, None, None, False, 0

    def weights(self):
        """(normalised smoothed weights, k-hat) of all draws."""
        lw, k = S.psis(self.lp - self.lq)
        return np.exp(lw), k

    def passes(self):
        w, k = self.weights()
        small = np.max(w) * len(w) < W_MAX
        return bool(1.0 / np.sum(w ** 2) >= ESS_PASS * self.n
                    and (S.even_weights(w) or (k < self.khat_ok and (k < KHAT_SAFE or small))))

    def _uniforms(self, k):
        if S._MC["qmc"]:
            return S._sobol(self.rng, k, self.d)
        return np.clip(self.rng.random((k, self.d)), 1e-15, 1 - 1e-15), S._rep_labels(k)

    def _box_draws(self, bx, k):
        U, lab = self._uniforms(k)
        return bx.sample(U), lab

    def _box(self, w):
        """The component over the prior box if the draws are close enough to it for its draws to be of use, else None."""
        if self.box is None or BOX <= 0:
            return None
        bx = Box(self.box, self.X, w)
        with np.errstate(all="ignore"):
            r = self.lp - bx.logpdf(self.X)
        ok = (w > 0) & np.isfinite(r)
        lnz = S.log_mean_weight(self.lp - self.lq)[0]
        return bx if ok.any() and np.sum(w[ok] * r[ok]) / np.sum(w[ok]) - lnz < H_BOX else None

    def _map_draws(self, mp, k):
        U, lab = self._uniforms(k)
        Y = np.empty((k, self.d))
        Y[:, self.prof], Y[:, self.rest] = mp.sample(U)
        return Y, lab

    def learn(self, spread=0.0):
        """The proposal learned from all draws, as a list of components (weight, sampler, log density). spread: this
        share of the map's draws comes from a flatter marginal along the profiled coordinate."""
        w, _ = self.weights()
        X, nu = self.X, self.nu
        mp = fit_map(self.profile, X[:, self.prof], X[:, self.rest], w, np.exp(np.minimum(self.LQ[0] - self.lq, 50.0)))
        t_comps = []
        if LOCAL > 0 and self.n_rounds >= 1:
            t_comps = local_components(X, w, 6, LOCAL)
        if GMM > 0 and self.n_rounds >= 2:
            K = min(6, max(1, int(1.0 / np.sum(w ** 2)) // 50))
            t_comps += [(GMM * p, m, np.linalg.cholesky(c * self.inflate ** 2))
                        for p, m, c in zip(*S._weighted_gmm(X, w, K, self.rng, iters=30))]
        bx = self._box(w)
        f = 1.0 - sum(p for p, _, _ in t_comps) - (BOX if bx is not None else 0.0)
        broad = BROAD if self.closed else BROAD_OPEN
        m = w @ X
        t_comps.append((f * broad, m, S._chol_floored(((w[:, None] * (X - m)).T @ (X - m)) * (2.0 * self.inflate) ** 2)))
        maps = [(1.0 - spread, mp)] + ([(spread, spread_out(mp))] if spread > 0.0 else [])
        out = [(f * (1.0 - broad) * p, lambda k, q=q: self._map_draws(q, k),
                lambda Y, q=q: q.logpdf(Y[:, self.prof], Y[:, self.rest])) for p, q in maps]
        if bx is not None:
            out.append((BOX, lambda k: self._box_draws(bx, k), bx.logpdf))
        return out + [(p, lambda k, m=m, L=L: S._mvt_draw(self.rng, m, L, nu, k), lambda Y, m=m, L=L: S._mvt_logpdf(Y, m, L, nu))
                      for p, m, L in t_comps]

    def add(self, k, comps):
        """k draws from the components, weighted with all others."""
        cnt = S._counts(self.rng, k, [p for p, _, _ in comps])
        got = [f(c) for (_, f, _), c in zip(comps, cnt) if c > 0]
        Y = np.vstack([y for y, _ in got])
        self.n_eval += len(Y)
        lp = self.evaluate(Y)
        self.LQ = [np.concatenate([l_, q(Y)]) for l_, (_, q) in zip(self.LQ, self.props)]
        self.X, self.lp = np.vstack([self.X, Y]), np.concatenate([self.lp, lp])
        self.lab = S._cat_labels(self.lab, *[l_ for _, l_ in got])
        if self.last is comps:                # more draws of the same proposal
            self.props[-1] = (self.props[-1][0] + len(Y), self.props[-1][1])
        else:
            def q(Z, comps=comps):
                return np.logaddexp.reduce([np.log(p) + f(Z) for p, _, f in comps], axis=0)
            self.last = comps
            self.props.append((len(Y), q))
            self.LQ.append(q(self.X))
        N = float(sum(c for c, _ in self.props))
        self.lq = np.logaddexp.reduce([np.log(c / N) + l_ for (c, _), l_ in zip(self.props, self.LQ)], axis=0)

    def scout(self):
        """A round over the prior box, where the profile gave too few usable draws to learn from."""
        bx = Box(self.box, self.X, self.weights()[0])
        self.add(int(round(N_ROUND * self.n)), [(1.0, lambda k: self._box_draws(bx, k), bx.logpdf)])

    def rounds(self, k_max):
        """Learn and draw until the weights pass, at most k_max times."""
        for i in range(k_max):
            self.add(int(round(N_ROUND * self.n * GROW ** max(i - 1, 0))), self.learn())
            self.n_rounds += 1
            self.final = None
            if self.passes():
                break

    def closes(self, bs, lb, lo_ok, hi_ok, lo_wall, lim):
        """(lo_ok, hi_ok) with the learned draws: a grid that stops with mass at its end (a grazing ridge that runs into
        the bound on rp) counts as closed if draws lie beyond it (their weights tell what is there), or if the density at
        its end times the rest of the support holds little mass."""
        b = self.X[:, self.prof]
        p = np.exp(lb - np.max(lb))
        Z = np.sum(0.5 * (p[1:] + p[:-1]) * np.diff(bs))
        hi_ok = hi_ok or np.sum(b > bs[-1]) >= N_END or (lim is not None and p[-1] * max(lim - bs[-1], 0.0) < END_MASS * Z)
        lo_ok = lo_ok or np.sum(b < bs[0]) >= N_END or (
            lo_wall is not None and p[0] * max(bs[0] - lo_wall, 0.0) < END_MASS * Z)
        return bool(lo_ok), bool(hi_ok)

    def topup(self, tol, max_add, min_ess):
        """Draws from a proposal learned from all rounds until the replicate Monte Carlo error is <= tol and the
        effective sample size >= min_ess (None: no target), at most max_add; returns the number added."""
        n0 = len(self.X)
        for _ in range(8):
            w, _k = self.weights()
            err = S.mc_error(self.X, w, self.lab)[0]
            if self.view is not None:
                err = max(err, S.mc_error(self.view(self.X), w, self.lab)[0])
            added = len(self.X) - n0
            k = min(S._topup_size(len(self.X), err, tol, 1.0 / np.sum((w / w.sum()) ** 2), min_ess, 1.0), max_add - added)
            if k <= 0:
                break
            wide = bool(tol is not None and err > tol)
            if self.final is None or (wide and not self.spread):
                # an error above its target: spread the draws, the quantiles in question lie in a thin tail
                self.spread = wide
                self.final = self.learn(SPREAD if wide else 0.0)
            self.add(k, self.final)
            if not self.passes():                # the larger sample shows a tail that the proposal misses
                room = max(max_add - (len(self.X) - n0), 0)
                self.rounds(min(ROUNDS, int(np.ceil(room / max(N_ROUND * self.n, 1)))))
        return len(self.X) - n0
