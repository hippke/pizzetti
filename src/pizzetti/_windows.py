"""Gaussian windows along one parameter: the ``proposal="windows"`` option of ``profile_is`` and ``fit()``.

E. Agol's "umbrella-reloaded" idea, used as an importance-sampling proposal. A flat prior in b is a sum of Gaussians
G_k(b) of width s at spacing s, so the posterior is a sum of window posteriors p(x) G_k(b). Each window posterior is
close to Gaussian when s is small, and a Laplace fit of each (mean, covariance, evidence Z_k) gives one Student-t
component. The proposal is the mixture with weights Z_k h_k / s_k (h_k the local spacing). The importance weights use
the whole mixture density (balance heuristic), so they are unbiased whatever the widths and positions of the windows,
and the fits only have to be good proposals.

Settings (paper benchmark, 100 light curves x 18 seeds, 2026-12-03): width = spacing = min(Laplace sd of b at the
maximum, 0.02); window fits by gradient-only Newton steps with the Hessian of log p carried along the chain by BFGS
updates and a full stencil every third window; a chain ends where a profile-like value at the window centre is 12
below its maximum; two-piece widths along one coordinate (T14 in fit()). The mixture is drawn from one Sobol sequence,
the residual of the component's uniform driving b, so that the draws keep the QMC structure (drawing a fixed number per
window doubled the replicate MC error). Expected cost 0.893 [0.860, 0.926] of the profile, the same accuracy.
"""
import numpy as np
from scipy.optimize import minimize
from scipy.special import gammaincinv, gammaln, logsumexp, ndtri

LOG2PI = float(np.log(2.0 * np.pi))

SIG_CAP = 0.02      # largest window width in b
SIG_MIN, SIG_MAX = 2e-3, 0.3
DROP = 12.0         # a chain ends where the profile-like value at the window centre is this far below its maximum
KMAX = 200          # most windows per direction
HALVE = 3           # a failed window fit: up to 3 halvings of the width
QN_REFRESH = 2      # a full Hessian stencil after this many gradient-only windows
NEWTON_TOL = 0.5    # Newton steps until the step is below this (Mahalanobis length)
HSTEP = 0.2         # finite-difference steps in units of the window posterior's sd
LAG_TOL = 1.0       # a window posterior this many widths behind its centre is fitted again from the centre
CLIFF_TOL = 5.0     # the chain's last window within this of the largest log Z: mass at its end (grazing guard)
PROBE_K = 2.5       # two-piece widths: log p probed at +- PROBE_K conditional sd
INFLATE = 1.0       # covariance inflation of the components


def stencil(f, x, h):
    """f(x), central-difference gradient and Hessian diagonal, one-sided cross terms (f(x+hi+hj) - f(x+hi) - f(x+hj)
    + f(x)): one batch call of 1 + 2 d + d (d - 1) / 2 points. Returns (f(x), g, H, number of points)."""
    d = len(x)
    P = [x.copy()]
    for i in range(d):
        for s in (1, -1):
            y = x.copy()
            y[i] += s * h[i]
            P.append(y)
    pairs = [(i, j) for i in range(d) for j in range(i + 1, d)]
    for i, j in pairs:
        y = x.copy()
        y[i] += h[i]
        y[j] += h[j]
        P.append(y)
    v = f(np.array(P))
    g = np.empty(d)
    H = np.empty((d, d))
    with np.errstate(invalid="ignore"):          # points outside the support (-inf): nan entries, checked by the callers
        for i in range(d):
            a, b = v[1 + 2 * i], v[2 + 2 * i]
            g[i] = (a - b) / (2 * h[i])
            H[i, i] = (a - 2 * v[0] + b) / h[i] ** 2
        o = 1 + 2 * d
        for n, (i, j) in enumerate(pairs):
            H[i, j] = H[j, i] = (v[o + n] - v[1 + 2 * i] - v[1 + 2 * j] + v[0]) / (h[i] * h[j])
    return v[0], g, H, len(P)


def find_map_loose(logp_batch, theta0, scale):
    """The maximum to the precision the window chain needs (its Newton steps correct the rest): Powell with loose
    tolerances, then BFGS to gtol 1e-3 with steps of 1e-4 scale. Returns (theta, log p, evaluations)."""
    theta0 = np.asarray(theta0, float)
    scale = np.asarray(scale, float)

    def nlp(x):
        v = logp_batch((theta0 + x * scale)[None, :])[0]
        return -v if np.isfinite(v) else 1e300
    r = minimize(nlp, np.zeros_like(theta0), method="Powell", options=dict(xtol=1e-2, ftol=1e-4))
    nev = r.nfev
    r2 = minimize(nlp, r.x, method="BFGS", options=dict(gtol=1e-3, eps=1e-4))
    nev += r2.nfev
    r = r2 if r2.fun <= r.fun else r
    return theta0 + r.x * scale, -r.fun, nev


def _negdef_cov(H):
    """(covariance, log det of -H) from a Hessian of log p if it is negative definite, else None."""
    if not np.all(np.isfinite(H)):
        return None
    A = -0.5 * (H + H.T)
    lam, V = np.linalg.eigh(A)
    if not lam.min() > 0:
        return None
    return (V / lam) @ V.T, float(np.sum(np.log(lam)))


def window_chain(logp, theta_map, sd_b, prof, scale, fold, lo_wall, hi_wall, skew_coord=None):
    """Fit the windows along coordinate ``prof`` outward from the one that holds the maximum.

    ``logp``: batch log density (with ``fold``, the symmetric extension b -> |b|). Width = spacing =
    clip(sd_b, SIG_MIN, SIG_MAX), at most SIG_CAP. ``skew_coord``: coordinates with two-piece widths (probes of log p at
    the window optimum +- PROBE_K conditional sd). Returns (windows, width, lo_ok, hi_ok, evaluations): the windows
    sorted by centre, dicts with c, s, mu, cov, logz, ld, lbeta (and r_hi_l, r_lo_l); the last window carries ``cliff``
    (its log Z within CLIFF_TOL of the largest). lo_ok / hi_ok: that end of the chain closed (drop rule, wall, or the
    mirror at 0 with fold)."""
    d = len(theta_map)
    sig = min(float(np.clip(sd_b, SIG_MIN, SIG_MAX)), SIG_CAP)
    nev = 0
    scale = np.asarray(scale, float)
    rest = [i for i in range(d) if i != prof]
    e_b = np.eye(d)[prof]

    def wl(c, s):
        def f(X):
            return logp(X) - 0.5 * ((X[:, prof] - c) / s) ** 2
        return f

    def fit_bfgs(c, s, start, cov0):
        """Fallback: BFGS from the start, then the stencil (two step sizes) for the covariance."""
        nonlocal nev
        f = wl(c, s)
        sc = np.sqrt(np.clip(np.diag(cov0), 1e-300, None)) if cov0 is not None else scale.copy()
        sc[prof] = min(sc[prof], s)

        def nlp(z):
            v = f((start + z * sc)[None, :])[0]
            return -v if np.isfinite(v) else 1e300
        o = dict(gtol=1e-3, eps=1e-3)
        if cov0 is not None:
            o["hess_inv0"] = cov0 / np.outer(sc, sc)
        try:
            r = minimize(nlp, np.zeros(d), method="BFGS", options=o)
        except ValueError:
            o.pop("hess_inv0", None)
            r = minimize(nlp, np.zeros(d), method="BFGS", options=o)
        nev += r.nfev
        if not r.fun < 1e299:
            return None
        mu = start + r.x * sc
        for shrink in (0.2, 0.05):
            v0, g, H, k = stencil(f, mu, shrink * sc)
            nev += k
            cv = _negdef_cov(H)
            if cv is not None:
                cov, ld = cv
                return dict(c=c, s=s, mu=mu, cov=cov, logz=float(v0 + 0.5 * d * LOG2PI - 0.5 * ld))
        return None

    def fit_newton(c, s, mu_pred, cov0):
        """Newton steps with the full stencil (at most 3), BFGS if the Hessian is not negative definite."""
        nonlocal nev
        f = wl(c, s)
        x = mu_pred.copy()
        cov = cov0
        for _ in range(3):
            h = HSTEP * np.sqrt(np.clip(np.diag(cov), 1e-300, None))
            h[prof] = min(h[prof], HSTEP * s)
            v0, g, H, k = stencil(f, x, h)
            nev += k
            cv = _negdef_cov(H) if np.isfinite(v0) else None
            if cv is None:
                return fit_bfgs(c, s, x if np.isfinite(v0) else mu_pred, cov0)
            cov, ld = cv
            step = cov @ g
            m2 = float(step @ g)                      # squared Mahalanobis length of the Newton step
            x_new = x + step
            if m2 <= NEWTON_TOL ** 2:
                return dict(c=c, s=s, mu=x_new, cov=cov, logz=float(v0 + 0.5 * m2 + 0.5 * d * LOG2PI - 0.5 * ld))
            x = x_new
        return fit_bfgs(c, s, x, cov)

    qn = dict(B=None, x=None, gp=None, count=0)      # -Hessian of log p carried along the chain (BFGS updates)

    def grad(f, x, h):
        """f(x) and the central-difference gradient (2 d + 1 points, one batch call)."""
        nonlocal nev
        P = [x.copy()]
        for i in range(d):
            for sgn in (1, -1):
                y = x.copy()
                y[i] += sgn * h[i]
                P.append(y)
        v = f(np.array(P))
        nev += len(P)
        with np.errstate(invalid="ignore"):
            return v[0], np.array([(v[1 + 2 * i] - v[2 + 2 * i]) / (2.0 * h[i]) for i in range(d)])

    def bfgs_update(B, sx, y):
        """B approximates -Hessian of log p (positive definite); sx step, y = -(change of the gradient of log p)."""
        sy = float(sx @ y)
        if not sy > 1e-12 * np.sqrt(float(sx @ sx) * float(y @ y)):
            return B
        Bs = B @ sx
        return B - np.outer(Bs, Bs) / float(sx @ Bs) + np.outer(y, y) / sy

    def fit_qn(c, s, mu_pred, cov0):
        """Window fit from gradients only, with the carried Hessian; a full stencil (fit_newton) every QN_REFRESH + 1
        windows or when the carried Hessian fails."""
        if qn["B"] is None or qn["count"] >= QN_REFRESH:
            w = fit_newton(c, s, mu_pred, cov0)
            if w is not None:
                Bp = np.linalg.inv(w["cov"]) - np.outer(e_b, e_b) / s ** 2     # -Hessian of log p at the optimum
                # grad log p at the optimum = -grad of the window term
                qn.update(B=0.5 * (Bp + Bp.T), x=w["mu"].copy(), gp=(w["mu"][prof] - c) / s ** 2 * e_b, count=0)
            return w
        f = wl(c, s)
        x = mu_pred.copy()
        B = qn["B"]
        for _ in range(4):
            Bf = B + np.outer(e_b, e_b) / s ** 2                                 # -Hessian of the window posterior
            lam, V = np.linalg.eigh(0.5 * (Bf + Bf.T))
            if not lam.min() > 0:
                qn["B"] = None
                return fit_newton(c, s, mu_pred, cov0)
            cov = (V / lam) @ V.T
            h = HSTEP * np.sqrt(np.clip(np.diag(cov), 1e-300, None))
            h[prof] = min(h[prof], HSTEP * s)
            v0, g = grad(f, x, h)
            if not (np.isfinite(v0) and np.all(np.isfinite(g))):
                qn["B"] = None
                return fit_newton(c, s, mu_pred, cov0)
            gp = g + (x[prof] - c) / s ** 2 * e_b                                # gradient of log p at x
            if qn["x"] is not None:
                B = bfgs_update(B, x - qn["x"], -(gp - qn["gp"]))
            qn.update(x=x.copy(), gp=gp.copy())
            Bf = B + np.outer(e_b, e_b) / s ** 2
            lam, V = np.linalg.eigh(0.5 * (Bf + Bf.T))
            if not lam.min() > 0:
                qn["B"] = None
                return fit_newton(c, s, mu_pred, cov0)
            cov = (V / lam) @ V.T
            step = cov @ g
            m2 = float(step @ g)
            if m2 <= NEWTON_TOL ** 2:
                qn.update(B=B, count=qn["count"] + 1)
                return dict(c=c, s=s, mu=x + step, cov=cov,
                            logz=float(v0 + 0.5 * m2 + 0.5 * d * LOG2PI - 0.5 * np.sum(np.log(lam))))
            x = x + step
        qn["B"] = None
        return fit_newton(c, s, x, cov0)

    def fit(c, s, start, cov0):
        nonlocal nev
        w = fit_qn(c, s, start, cov0)
        if w is None:
            return None
        C = w["cov"]
        v = C[prof, prof]
        if abs(w["mu"][prof] - c) > LAG_TOL * s:
            # the window posterior lags behind its centre (a ridge that turns, or the end of the posterior): the
            # conditional maximum at b = c, and the window fitted again from there; the better one is kept
            xc = w["mu"] + C[:, prof] * (c - w["mu"][prof]) / v
            xc[prof] = c
            sc_r = np.sqrt(np.clip(np.diag(C)[rest], 1e-300, None))

            def nlr(u):
                val = logp(np.insert((xc[rest] + u * sc_r)[None, :], prof, c, axis=1))[0]
                return -val if np.isfinite(val) else 1e300
            r = minimize(nlr, np.zeros(d - 1), method="BFGS", options=dict(gtol=1e-3, eps=1e-3))
            nev += r.nfev
            if r.fun < 1e299:
                xs = xc.copy()
                xs[rest] = xc[rest] + r.x * sc_r
                w2 = fit_qn(c, s, xs, cov0)
                if w2 is not None and w2["logz"] > w["logz"] + 1e-6:
                    w, C = w2, w2["cov"]
                    v = C[prof, prof]
        # profile-like value at b = c (one evaluation): log p at the window Gaussian's conditional mean given b = c,
        # + 1/2 log det of its conditional covariance (unlike log Z_k, it does not drop at a valley the window straddles)
        xc = w["mu"] + C[:, prof] * (c - w["mu"][prof]) / v
        xc[prof] = c
        Cr = C[np.ix_(rest, rest)] - np.outer(C[rest, prof], C[prof, rest]) / v
        sgn, ldc = np.linalg.slogdet(Cr)
        lpc = float(logp(xc[None, :])[0])
        nev += 1
        w["ld"] = lpc + 0.5 * ldc if (np.isfinite(lpc) and sgn > 0) else -np.inf
        return w

    x0 = np.array(theta_map, float)
    if fold:
        x0[prof] = abs(x0[prof])
        c0 = (np.floor(x0[prof] / sig) + 0.5) * sig
    else:
        c0 = x0[prof]
    # covariance at the maximum (start of the first window): a fine stencil, then one with steps of 0.2 sd
    h0 = 1e-3 * scale
    h0[prof] = min(h0[prof], 0.1 * sig)
    _, _, H0, k = stencil(logp, x0, np.maximum(h0, 1e-12))
    nev += k
    cv = _negdef_cov(H0)
    if cv is None:
        C0 = np.diag(scale ** 2)
    else:
        C0 = cv[0]
        h1 = 0.2 * np.sqrt(np.diag(C0))
        h1[prof] = min(h1[prof], 0.2 * sig)
        _, _, H1, k = stencil(logp, x0, h1)
        nev += k
        cv1 = _negdef_cov(H1)
        if cv1 is not None:
            C0 = cv1[0]

    # mean and covariance of N(x0, C0) times the window G(b; c0, sig)
    P = np.linalg.inv(C0)
    P[prof, prof] += 1.0 / sig ** 2
    Cw0 = np.linalg.inv(P)
    Cw0 = 0.5 * (Cw0 + Cw0.T)
    mu0 = Cw0 @ (P @ x0 - e_b * x0[prof] / sig ** 2 + e_b * c0 / sig ** 2)
    W0 = fit(c0, sig, mu0, Cw0)
    if W0 is None:
        return [], sig, False, False, nev
    chain = {0: W0}
    zmax = W0["ld"]
    ends = {}
    for direction in (1, -1):
        prev, k = W0, direction
        ends[direction] = False
        halved = 0
        while abs(k) <= KMAX:
            s_new = prev["s"] * 0.5 ** halved
            c = prev["c"] + direction * 0.5 * (prev["s"] + s_new)
            if fold and c < 0:
                ends[direction] = True                    # fold: the mirror covers b < 0
                break
            if (direction > 0 and hi_wall is not None and c - 3 * s_new > hi_wall) or \
               (direction < 0 and lo_wall is not None and not fold and c + 3 * s_new < lo_wall):
                ends[direction] = True                    # beyond a wall
                break
            # the window posterior's mean moves by Cov[:, b] dc / s^2 when the window moves (Gaussian algebra)
            P = np.linalg.inv(prev["cov"])
            P[prof, prof] += 1.0 / s_new ** 2 - 1.0 / prev["s"] ** 2
            Cp = np.linalg.inv(P)
            Cp = 0.5 * (Cp + Cp.T)
            mu_p = prev["mu"] + Cp[:, prof] * (c - prev["c"]) / s_new ** 2
            w = fit(c, s_new, mu_p, Cp)
            if w is None:
                if (direction > 0 and hi_wall is not None and c + 2 * s_new > hi_wall) or \
                   (direction < 0 and lo_wall is not None and not fold and c - 2 * s_new < lo_wall):
                    ends[direction] = True                # a window at a wall that cuts the posterior: the neighbours'
                    break                                 # proposals cover the rest, the weights correct them
                if halved < HALVE:
                    halved += 1                           # a failed fit: a narrower window at a closer centre
                    continue
                break
            halved = 0
            zmax = max(zmax, w["ld"])
            chain[k] = w
            if w["ld"] < zmax - DROP:
                ends[direction] = True
                break
            prev = w
            k += direction
    ws = [chain[k] for k in sorted(chain)]
    if skew_coord is None:
        jas = []
    else:
        jas = [j for j in np.atleast_1d(skew_coord).tolist() if j != prof]
    for ja in jas:
        # two-piece widths along coordinate ja (conditional on the others): log p at mu +- k sd_cond; a Gaussian drops by
        # k^2 / 2 on each side, a long tail by less (T14 of short transits)
        for w_ in ws:
            sc = 1.0 / np.sqrt(max(np.linalg.inv(w_["cov"])[ja, ja], 1e-300))
            pts = np.repeat(w_["mu"][None, :], 3, axis=0)
            pts[1, ja] += PROBE_K * sc
            pts[2, ja] -= PROBE_K * sc
            v = wl(w_["c"], w_["s"])(pts)
            nev += 3
            r = [float(np.clip(np.sqrt(0.5 * PROBE_K ** 2 / dv), 0.7, 3.0)) if np.isfinite(dv) and dv > 0 else 3.0
                 for dv in (v[0] - v[1], v[0] - v[2])]
            w_.setdefault("r_hi_l", []).append(r[0])
            w_.setdefault("r_lo_l", []).append(r[1])
    lzs = np.array([w["logz"] for w in ws])
    cs = np.array([w["c"] for w in ws])
    for i, w in enumerate(ws):                           # local spacing h_k: half the distance to each neighbour
        lo_n = cs[i] - cs[i - 1] if i > 0 else (cs[1] - cs[0] if len(cs) > 1 else w["s"])
        hi_n = cs[i + 1] - cs[i] if i < len(cs) - 1 else lo_n
        w["lbeta"] = float(np.log(0.5 * (lo_n + hi_n) / w["s"]))
    ws[-1]["cliff"] = bool(lzs[-1] > lzs.max() - CLIFF_TOL)   # the chain's high end still holds mass
    return ws, sig, bool(ends[-1]), bool(ends[1]), nev


class Mixture:
    """Student-t mixture over the windows, weights Z_k h_k / s_k; with ``fold``, the density of |b| (q(b) + q(-b)).
    Coordinates in ``skew_coord`` have two-piece widths (r_hi above, r_lo below the component's conditional mean)."""

    def __init__(self, ws, prof, nu, fold, skew_coord=None, inflate=INFLATE):
        self.prof, self.nu, self.fold = prof, nu, fold
        lz = np.array([w["logz"] + w["lbeta"] for w in ws])
        self.p = np.exp(lz - logsumexp(lz))
        self.p /= self.p.sum()
        self.mu = np.array([w["mu"] for w in ws])
        self.d = self.mu.shape[1]
        self.L = np.array([np.linalg.cholesky(w["cov"] * inflate ** 2 + 1e-300 * np.eye(self.d)) for w in ws])
        self.ldet = np.sum(np.log(np.diagonal(self.L, axis1=1, axis2=2)), axis=1)
        self.cum = np.cumsum(self.p)
        self.ja = None
        sk = [] if skew_coord is None else [j for j in np.atleast_1d(skew_coord).tolist() if j != prof]
        if sk and all(len(w.get("r_hi_l", ())) == len(sk) for w in ws):
            self.ja = sk
            self.r_hi = np.array([w["r_hi_l"] for w in ws])     # (K, len(ja))
            self.r_lo = np.array([w["r_lo_l"] for w in ws])
        # Cholesky factors with b first and the two-piece coordinates last (each then moves alone)
        rest_o = [i for i in range(self.d) if i != prof and (self.ja is None or i not in self.ja)]
        self.order = np.array([prof] + rest_o + (list(self.ja) if self.ja is not None else []))
        o = self.order
        self.Lp = np.array([np.linalg.cholesky((L @ L.T)[np.ix_(o, o)]) for L in self.L])

    def _draw(self, j, z, g):
        if self.ja is not None:
            m_ = len(self.ja)
            z[:, -m_:] *= np.where(z[:, -m_:] > 0, self.r_hi[j], self.r_lo[j])
        Y = np.einsum("nij,nj->ni", self.Lp[j], z) / np.sqrt(g)[:, None]
        X = self.mu[j].copy()
        X[:, self.order] += Y
        if self.fold:
            X[:, self.prof] = np.abs(X[:, self.prof])
        return X

    def sample_u(self, U):
        """Draws from uniforms U (m, d + 1), e.g. a scrambled Sobol sequence: U[:, 0] picks the component (components
        ordered along b) and its residual within the component's interval is the uniform of b, so b is a smooth
        function of U[:, 0] within each component and the draws keep the QMC structure; then d - 1 normals and the
        chi-square."""
        d, nu = self.d, self.nu
        c = self.cum / self.cum[-1]
        j = np.minimum(np.searchsorted(c, U[:, 0], side="right"), len(self.p) - 1)
        lo = np.where(j > 0, c[np.maximum(j - 1, 0)], 0.0)
        ures = np.clip((U[:, 0] - lo) / np.maximum(c[j] - lo, 1e-300), 1e-15, 1 - 1e-15)
        z = np.column_stack([ndtri(ures), ndtri(U[:, 1:d])])
        g = 2.0 * gammaincinv(0.5 * nu, U[:, d]) / nu
        return self._draw(j, z, g)

    def sample(self, rng, m):
        """m pseudo-random draws."""
        j = rng.choice(len(self.p), size=m, p=self.p)
        z = rng.standard_normal((m, self.d))
        g = rng.chisquare(self.nu, m) / self.nu
        return self._draw(j, z, g)

    def _lpdf(self, X):
        """log of the (unfolded) mixture density at the rows of X: all components at once with the inverse Cholesky
        factors, in chunks; a two-piece coordinate's z is divided by r_hi or r_lo (by its sign)."""
        d, nu = self.d, self.nu
        K = len(self.p)
        if not hasattr(self, "_Li"):
            self._Li = np.linalg.inv(self.Lp)                                       # (K, d, d)
            self._Lm = np.einsum("kij,kj->ki", self._Li, self.mu[:, self.order])    # (K, d)
            c = gammaln(0.5 * (nu + d)) - gammaln(0.5 * nu) - 0.5 * d * np.log(nu * np.pi)
            self._c = np.log(self.p) + c - self.ldet                                 # (K,)
        X = np.atleast_2d(X)[:, self.order]
        out = np.empty(len(X))
        step = max(1, int(2_000_000 // max(K * d, 1)))
        for i in range(0, len(X), step):
            Xi = X[i:i + step]
            Z = (Xi @ self._Li.reshape(K * d, d).T).reshape(len(Xi), K, d) - self._Lm[None, :, :]
            cst = self._c[None, :]
            if self.ja is not None:
                m_ = len(self.ja)
                zl = Z[:, :, -m_:]
                r = np.where(zl > 0, self.r_hi[None, :, :], self.r_lo[None, :, :])
                Z[:, :, -m_:] = zl / r
                cst = cst - np.log(r).sum(axis=2)
            q = np.einsum("nki,nki->nk", Z, Z)
            out[i:i + step] = logsumexp(cst - 0.5 * (nu + d) * np.log1p(q / nu), axis=1)
        return out

    def logpdf(self, X):
        """log density of the proposal at the rows of X (with fold: of |b|, -inf for b < 0)."""
        if not self.fold:
            return self._lpdf(X)
        Y = X.copy()
        Y[:, self.prof] = -Y[:, self.prof]
        v = np.logaddexp(self._lpdf(X), self._lpdf(Y))
        return np.where(X[:, self.prof] >= 0, v, -np.inf)
