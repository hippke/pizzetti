"""Gauss-Newton construction of the b profile: the ``proposal="gn"`` option of ``profile_is`` and ``fit()``.

The profile along b needs, at every grid point, the maximum of the log posterior over the other parameters and its
Hessian there. The scalar route (BFGS + finite-difference Hessian of ln p) spends about 50 evaluations per grid point.
Here a stencil of k + 1 evaluations (the point and one displaced point per free parameter z_j) keeps the design matrices
A_0, A_1 .. A_k (n x 3, whitened) and not only ln p. Between them the design is taken as linear,

    A(z) = A_0 + sum_j phi_j (A_j - A_0),   phi_j = (z_j - z0_j) / h_j ,

which is the Gauss-Newton approximation (no second derivatives of the light curve). The marginal likelihood of that
design needs only its normal equations, which are quadratic in phi and follow from the (4 + 3 k)^2 matrix of inner
products of (residual, A_0, A_j - A_0). The local model of ln p therefore

* is exact at the k + 1 points (no separate evaluation of ln p is needed);
* contains the marginalisation over the coefficients in full: the projection of the limb-darkening directions, ln det F
  and the probability of the cone, so no active faces have to be chosen;
* takes the T14 Jacobian, the coordinate Jacobians and the priors exactly (they need no data).

Its maximum and Hessian cost no further evaluation of the light curve. A step is accepted on the true ln p at the new
point, which is the first point of the next stencil. Supported: the fast path of the model (quadratic law, physical
prior, primary transit, white noise; circular or eccentric), without Gaussian process or limb-darkening prior.
"""
import math

import numpy as np
from numba import njit

from . import _marginal as K
from . import _series
from .terms import _A_HALF

H_COND = 1.0        # displacement of the stencil in units of the conditional sd of each parameter
TOL = 0.5           # a predicted step below this Mahalanobis length is taken without a further stencil
GRID_STEP = 0.7     # first step of the b grid, in units of the profile's
GRID_GROW = 1.2     # growth of the step from one grid point to the next (1.3 in the profile)
CLIMB_TOL = 0.05    # squared Mahalanobis length of the last Newton step on the local model
MAX_MID = 8         # grid: at most this many midpoints between points whose log densities differ by more than
DL_MID = 3.0        # this, not closer than
MIN_MID = 0.01      # this in b
FLAT = 0.5          # a rejected step with a predicted gain below this ends the fit at the best point
CHECK_STEP = 0.5    # a fit that does not converge: ln p itself around its last point, difference steps in units of the sd
CHECK_CLIP = 0.2    # curvatures are kept within this factor (and its inverse) of the Gauss-Newton ones
MOMENTS = 128       # points for the moments of the local model at each grid point (0: its maximum and Hessian)
JUMP = 3.0          # a grid point whose widths differ by more than this factor from its neighbour's is checked with ln p
COARSE_B = (0.15, 0.4, 0.6, 0.75, 0.87, 0.97, 1.05, 1.15)     # the coarse profile before the maximum: b (at
                                                               # conjunction),
COARSE_V = (0.15, 0.4, 0.6, 0.8, 0.93)                         # or another coordinate on (0, 1)
N_SCAN = 12         # looks along the coordinates after the maximum, each followed by a new climb if it finds a better point
N_START = 12        # points tried where the start of a conditional fit lies outside the support,
DL_LOOK = 8.0       # and where the profile falls by more than this from one grid point to the next (a fit that went astray?)
N_BOUNDED = 5       # stencils of a conditional fit against a bound
MAX_STENCIL = 8     # stencils per conditional fit; then the scalar fit takes over
MAX_STENCIL_MAP = 30
_x6, _w6 = np.polynomial.legendre.leggauss(6)
_FINE, _COARSE = (K.GL_X, K.GL_W), (0.5 * (_x6 + 1.0), 0.5 * _w6)      # outer rules of the cone integral
_NO = np.zeros((0, 3))
_NOE = np.zeros(0)


class BudgetExceeded(Exception):
    """Raised by a log density whose evaluation budget is spent."""


@njit(cache=True)
def _valid(P, i, lo, hi):
    for k in range(7):
        v = P[i, k]
        if not (v == v and lo[k] < v < hi[k]):
            return False
    ecc, b = P[i, 5], P[i, 4]
    return (0.0 <= ecc < 1.0 and 0.0 <= b and K.b_conj(b, ecc, P[i, 6], 1) < 1.0 + P[i, 2] and P[i, 1] > 0.0
            and P[i, 2] > 0.0 and P[i, 3] > 1.0)


@njit(cache=True)
def valid_rows(P, lo, hi):
    out = np.empty(P.shape[0], dtype=np.bool_)
    for i in range(P.shape[0]):
        out[i] = _valid(P, i, lo, hi)
    return out


@njit(cache=True)
def products(P, tt, ksup, wts, yw, tol, A_half, Gt, ws, D, mark, union):
    """Designs at the k + 1 canonical rows of P (all inside the support) and the inner products of
    Z = (d, A_0, A_1 - A_0, .., A_k - A_0), d = yw - A_0 cref, over all data points. Returns (Q, cref).
    D (n x 3 (k + 1), zeros), mark (n, zeros), union (n): work arrays, returned cleaned."""
    k1 = P.shape[0]
    keep, a0, dl, tot = ws[14], ws[18], ws[19], ws[21]
    nu = 0
    for j in range(k1):
        B, m = K.design_theta_ws(tt, ksup, wts, P[j, 0], P[j, 1], P[j, 2], P[j, 3], P[j, 4], P[j, 5], P[j, 6],
                                 tol, A_half, Gt, ws, False)
        for q in range(m):
            i = keep[q]
            if mark[i] == 0:
                mark[i] = 1
                union[nu] = i
                nu += 1
            D[i, 3 * j] = B[q, 0] - a0[i]            # difference from the unocculted row (a0, 0, 0)
            D[i, 3 * j + 1] = B[q, 1]
            D[i, 3 * j + 2] = B[q, 2]
    # sums over the points off the star in every row
    s_aa, s_ad, s_dd = tot[0], tot[3], tot[2]
    for q in range(nu):
        i = union[q]
        s_aa -= a0[i] * a0[i]
        s_ad -= a0[i] * dl[i]
        s_dd -= dl[i] * dl[i]
    s0 = tot[4]
    # reference coefficients: the unconstrained solution at the first row (any value near the data would do; the
    # residual at noise level keeps chi2 free of cancellation)
    G = np.zeros((3, 3))
    r = np.zeros(3)
    x = np.empty(3)
    for q in range(nu):
        i = union[q]
        x[0], x[1], x[2] = D[i, 0] + a0[i], D[i, 1], D[i, 2]
        res = yw[i] - s0 * x[0]
        for u in range(3):
            r[u] += x[u] * res
            for v in range(3):
                G[u, v] += x[u] * x[v]
    G[0, 0] += s_aa
    r[0] += s_ad
    cref = np.array([s0, 0.0, 0.0])
    s = np.ones(3)
    for u in range(3):
        if G[u, u] > 0.0:
            s[u] = math.sqrt(G[u, u])
    Gs = np.empty((3, 3))
    for u in range(3):
        for v in range(3):
            Gs[u, v] = G[u, v] / (s[u] * s[v])
        Gs[u, u] += 1e-9
    e = np.linalg.solve(Gs, r / s) / s
    if np.all(np.isfinite(e)):
        cref += e
    nz = 1 + 3 * k1
    Z = np.empty((nu, nz))
    for q in range(nu):
        i = union[q]
        x[0], x[1], x[2] = D[i, 0] + a0[i], D[i, 1], D[i, 2]
        Z[q, 0] = yw[i] - x[0] * cref[0] - x[1] * cref[1] - x[2] * cref[2]
        Z[q, 1], Z[q, 2], Z[q, 3] = x[0], x[1], x[2]
        for j in range(1, k1):
            for c in range(3):
                Z[q, 1 + 3 * j + c] = D[i, 3 * j + c] - D[i, c]
        for c in range(3 * k1):
            D[i, c] = 0.0
        mark[i] = 0
    Q = np.dot(Z.T, Z) if nu > 0 else np.zeros((nz, nz))
    df = s0 - cref[0]
    Q[0, 0] += s_dd + 2.0 * df * s_ad + df * df * s_aa
    Q[0, 1] += s_ad + df * s_aa
    Q[1, 0] += s_ad + df * s_aa
    Q[1, 1] += s_aa
    return Q, cref


@njit(cache=True)
def local_lp(Q, cref, Phi, cone, gx, gw):
    """Marginal log-likelihood of the designs A_0 + sum_j phi_j (A_j - A_0), rows phi of Phi (without the cone's
    probability if not cone; gx, gw: the outer rule of the cone integral)."""
    k = Phi.shape[1]
    nz = Q.shape[0]
    out = np.empty(Phi.shape[0])
    M = np.zeros((nz, 3))
    v = np.zeros(nz)
    yd = np.zeros(0)
    for i in range(Phi.shape[0]):
        v[0] = 1.0
        for c in range(3):
            M[1 + c, c] = 1.0
            for j in range(k):
                M[4 + 3 * j + c, c] = Phi[i, j]
                v[4 + 3 * j + c] = -Phi[i, j] * cref[c]
        G = np.zeros((3, 3))
        r = np.zeros(3)
        yy = 0.0
        for a in range(nz):
            qv = 0.0
            for b in range(nz):
                qv += Q[a, b] * v[b]
            yy += v[a] * qv
            if a == 0:
                continue
            ca = (a - 1) % 3
            r[ca] += M[a, ca] * qv
            for b in range(1, nz):
                cb = (b - 1) % 3
                G[ca, cb] += M[a, ca] * Q[a, b] * M[b, cb]
        for a in range(3):
            for b in range(a):
                G[a, b] = G[b, a] = 0.5 * (G[a, b] + G[b, a])
        f, lP = K.theta_parts_normal(G, r, _NO, yd, yy, 0.0, gx, gw, _NOE, cref)
        out[i] = f + lP if cone else f
    return out


_PTS = {}


def _points(k, n):
    """n fixed quasi-random points of a k-dimensional Student t (5 degrees of freedom) and their log density."""
    if (k, n) not in _PTS:
        from scipy.special import gammaincinv, gammaln, ndtri
        from scipy.stats import qmc
        nu = 5.0
        U = np.clip(qmc.Sobol(d=k + 1, scramble=True, seed=1).random(n), 1e-6, 1.0 - 1e-6)
        W = ndtri(U[:, :k]) / np.sqrt(2.0 * gammaincinv(0.5 * nu, U[:, k]) / nu)[:, None]
        lq = (gammaln(0.5 * (nu + k)) - gammaln(0.5 * nu) - 0.5 * k * np.log(nu * np.pi)
              - 0.5 * (nu + k) * np.log1p(np.sum(W * W, axis=1) / nu))
        _PTS[(k, n)] = W, lq
    return _PTS[(k, n)]


class Target:
    """The log posterior of a model in coordinates u (``T``: a coordinate map with to_x and inside, None = internal
    coordinates), with stencils of its design. ``flat``: without the probability of the cone. ``n``: evaluations."""

    def __init__(self, model, T=None, flat=False):
        self.m, self.T, self.cone = model, T, not flat
        self.n = 0
        self.n_stencil = self.n_fallback = self.n_fit = self.n_check = 0

    @staticmethod
    def supports(model):
        return bool(model.fast and not model.has_ldp and model.gp is None and model._nthreads() == 1)

    def rows(self, U):
        """(canonical rows, ln p - ln likelihood: Jacobians and priors; -inf outside the support)."""
        m = self.m
        U = np.atleast_2d(np.asarray(U, float))
        with np.errstate(all="ignore"):
            if self.T is None:
                X, lj, ok = U, 0.0, True
            else:
                X, lj = self.T.to_x(U)
                ok = self.T.inside(U, X, lj)
            P, l14 = m._canonical_internal(X)
        ok = valid_rows(P, m.lo, m.hi) & ok
        ex = np.where(ok, l14 + lj, -np.inf)
        if m.log_prior is not None and ok.any():
            ex[ok] += np.asarray(m.log_prior(m._as_dict(P[ok])), dtype=float)
        return P, np.where(np.isfinite(ex), ex, -np.inf)

    def stencil(self, P):
        """Inner products of the designs at the canonical rows P (len(P) evaluations)."""
        m = self.m
        if m._budget is not None:
            m._budget.charge(len(P))
        m.n_eval += len(P)
        self.n += len(P)
        self.n_stencil += 1
        n, c = len(m.yw), 3 * len(P)
        buf = m.__dict__.get("_gnws")
        if buf is None or buf[0].shape[0] != n or buf[0].shape[1] < c:
            buf = m._gnws = (np.zeros((n, c)), np.zeros(n, dtype=np.int8), np.empty(n, dtype=np.int64))
        return products(np.ascontiguousarray(P), m.tt, m.k, m.wts, m.yw, m.tol, _A_HALF, _series._GTAB, m._workspace(), *buf)

    def logp(self, U):
        """ln p itself (with ``flat``: without the probability of the cone)."""
        if self.cone:
            return self.m.log_prob_internal(U) if self.T is None else self.T.log_prob(U)
        X, lj, ok = U, 0.0, None
        if self.T is not None:
            with np.errstate(all="ignore"):
                X, lj = self.T.to_x(U)
                ok = self.T.inside(U, X, lj)
            if not ok.all():
                out = np.full(len(X), -np.inf)
                if ok.any():
                    lp, lP = self.m.log_prob_internal(X[ok], parts=True)
                    out[ok] = lp - lP + lj[ok]
                return out
        lp, lP = self.m.log_prob_internal(X, parts=True)
        return lp - lP + lj

    # -- local model --------------------------------------------------------------------------------------------------
    def expand(self, z0, h, to_u, lo, hi):
        """Stencil at z0 with displacements h (sign and size changed where a point leaves the support). Returns the
        local model f(Z) -> ln p (with a coarser quadrature of the cone's probability, to about 0.003) and its exact
        value at z0; None if z0 is outside the support."""
        k = len(z0)
        h = np.minimum(np.abs(h), np.where(np.isfinite(hi - lo), 0.25 * (hi - lo), np.inf))
        h = np.where(z0 + h > hi, -h, h)
        for _ in range(12):
            Zs = np.vstack([z0, z0 + np.diag(h)])
            P, ex = self.rows(to_u(Zs))
            if not np.isfinite(ex[0]):
                return None
            bad = ~np.isfinite(ex[1:])
            if not bad.any():
                break
            h2 = np.where(bad, np.where(h > 0, -h, -0.5 * h), h)
            h = np.where((z0 + h2 < lo) | (z0 + h2 > hi), -0.5 * h2, h2)
        else:
            return None
        Q, cref = self.stencil(P)

        def f(Z, rule=_COARSE):
            ex_ = self.rows(to_u(Z))[1]
            out = np.full(len(Z), -np.inf)
            ok = np.isfinite(ex_)
            if ok.any():
                v = local_lp(Q, cref, np.ascontiguousarray((Z[ok] - z0) / h), self.cone, *rule)
                out[ok] = v + ex_[ok]
            return np.where(np.isnan(out), -np.inf, out)
        f0 = float(f(z0[None], _FINE)[0])
        return (f, f0, np.abs(h)) if np.isfinite(f0) else None

    @staticmethod
    def _climb(f, z0, f0, sd, lo, hi):
        """Maximum of the local model from z0 by Newton steps (bounds lo, hi: active set). Returns (z, f, H), H the
        Hessian of -f over all coordinates at z (not necessarily positive definite)."""
        from ._windows import stencil as fd
        z, fz, d = z0.copy(), f0, len(z0)
        for it in range(12):
            hs = 0.1 * sd
            zc = np.clip(z, lo + hs, hi - hs)               # the stencil of the local model stays inside the bounds
            v0, g, H, _ = fd(f, zc, hs)
            if not (np.isfinite(v0) and np.all(np.isfinite(g)) and np.all(np.isfinite(H))):
                hs = 0.1 * hs
                zc = np.clip(z, lo + hs, hi - hs)
                v0, g, H, _ = fd(f, zc, hs)
                if not (np.isfinite(v0) and np.all(np.isfinite(g)) and np.all(np.isfinite(H))):
                    return z, fz, None
            H = -0.5 * (H + H.T)
            g = g - H @ (z - zc)
            free = ~(((z <= lo) & (g < 0)) | ((z >= hi) & (g > 0)))
            step = np.zeros(d)
            for _ in range(d + 1):
                if not free.any():
                    break
                s_ = np.where(np.diag(H) > 0, 1.0 / np.sqrt(np.abs(np.diag(H)) + 1e-300), sd)[free]
                lam, V = np.linalg.eigh(H[np.ix_(free, free)] * np.outer(s_, s_))
                lam = np.maximum(np.abs(lam), 1e-6)
                step[:] = 0.0
                step[free] = s_ * (V @ ((V.T @ (s_ * g[free])) / lam))
                out = free & ((z + step < lo) | (z + step > hi))
                if not out.any():
                    break
                j = int(np.flatnonzero(out)[0])             # onto the bound, the others again given that move
                mv = (lo[j] if z[j] + step[j] < lo[j] else hi[j]) - z[j]
                g = g - H[:, j] * mv
                z_new = z.copy()
                z_new[j] += mv
                z = z_new
                fz = float(f(z[None])[0])
                free = free.copy()
                free[j] = False
            m2 = float(step @ H @ step)
            T_ = 0.5 ** np.arange(8)
            Zt = np.clip(z + T_[:, None] * step, lo, hi)
            vt = f(Zt[:1])
            if not vt[0] >= fz - 1e-9:
                vt = f(Zt)
            j = int(np.argmax(vt))
            if not vt[j] > fz:
                break
            z, fz = Zt[j], float(vt[j])
            if 0 <= m2 < CLIMB_TOL:
                break
        return z, fz, H

    def maximise(self, z0, h0, to_u, lo, hi, tol, max_stencil):
        """Gauss-Newton maximisation from z0. Returns (z, ln p there from the local model, H = -Hessian, converged)."""
        z0 = np.clip(z0, lo, hi)
        cur = self.expand(z0, h0, to_u, lo, hi)
        if cur is None:
            return None
        base, sd = z0, np.abs(h0)
        H = None
        used = 1
        while True:
            f, fb, _ = cur
            z1, f1, H = self._climb(f, base, fb, sd, lo, hi)
            self.gain = f1 - fb                              # still promised by the local model
            if H is None:
                return base, fb, None, False
            dg = np.diag(H)
            sd = np.where(dg > 0, 1.0 / np.sqrt(np.abs(dg) + 1e-300), sd)
            dz = z1 - base
            fine = bool(np.all(cur[2] <= 3.0 * H_COND * sd))     # displacements of the order of the sd
            if fine and max(2.0 * (f1 - fb), float(dz @ H @ dz)) <= tol ** 2:
                self.last = f
                return z1, f1, H, True
            if used >= max_stencil:
                return base, fb, H, False
            box, new = 4.0, None
            zt = z1
            while used < max_stencil:
                new = self.expand(zt, H_COND * sd, to_u, lo, hi)
                used += 1
                if new is not None and new[1] > fb - 1e-2:
                    break
                new = None
                if fine and f1 - fb < FLAT:
                    # the model promises little and ln p does not follow: ln p is bumpy on this scale (many transits at
                    # long cadence, low signal to noise); the point is as good as any near it
                    self.last = f
                    return base, fb, H, True
                # the model's maximum within a box around the point, in units of the displacements it was built on
                zt = self._climb(f, base, fb, np.minimum(sd, box * cur[2]), np.maximum(lo, base - box * cur[2]),
                                 np.minimum(hi, base + box * cur[2]))[0]
                box *= 0.25
            if new is None:
                return base, fb, H, False
            base, cur = zt, new

    @staticmethod
    def _moments(f, z, L, iters=3):
        """(mean, covariance factor L, log integral) of exp(local model) by importance sampling with a fixed set of
        quasi-random points, from the point z with widths L. The local model needs no light curve, so the conditional
        integral need not be a Laplace approximation: next to an edge (the cone, the grazing limit) the maximum and the
        curvature there say little about the mass. None where the points do not cover it."""
        k = len(z)
        W, lq = _points(k, MOMENTS)
        m = z
        for it in range(iters):
            v = f(m + W @ L.T) - lq
            top = np.max(v)
            if not np.isfinite(top):
                return None
            w = np.exp(v - top)
            lz = float(top + np.log(np.mean(w)) + np.linalg.slogdet(L)[1])
            w /= w.sum()
            ess = 1.0 / np.sum(w ** 2)
            if ess < 4.0 * k:                            # too narrow or too wide: tempered weights for the next step
                if it == iters - 1:
                    return None
                w = np.sqrt(w)
                w /= w.sum()
            D = W - w @ W
            C = (w[:, None] * D).T @ D
            m = m + L @ (w @ W)
            L = L @ np.linalg.cholesky(C + 1e-6 * np.eye(k))
            if ess > 0.5 * len(W):
                break
        return m, L, lz

    def _bounded_fit(self, z, sd, to_u):
        """A conditional whose maximum lies on a bound (of a/R*, rp, t0: no Hessian there): stencil, moments of the local
        model inside the support, a stencil at the mean, until it stays. As cond_fit's result, or None."""
        k = len(z)
        if not MOMENTS:
            return None
        free = np.full(k, np.inf)
        s, mo = np.abs(np.asarray(sd, float)), None
        for it in range(N_BOUNDED):
            cur = self.expand(z, H_COND * s, to_u, -free, free)
            if cur is None:
                break
            new = self._moments(cur[0], z, np.diag(s), 8)
            if new is None:
                s = s * 0.3
                continue
            m, L, _ = mo = new
            step = np.linalg.solve(L, m - z)
            z, s = m, np.sqrt(np.sum(L * L, axis=1))
            if step @ step < 0.25 * k and np.all(cur[2] < 3.0 * H_COND * s):
                break
        if mo is None:
            return None
        m, L, lz = mo
        ld = np.linalg.slogdet(L)[1]
        return m, lz - 0.5 * k * math.log(2.0 * math.pi) - ld, L @ L.T, float(2.0 * ld)

    # -- the two uses in profile_is -----------------------------------------------------------------------------------
    def find_map(self, theta0, scale, prof, lo_wall, hi_wall, square):
        """The maximum over all parameters. ``square``: the profiled coordinate enters as its square (the light curve
        depends on b^2, so the design's derivative in b vanishes at b = 0). Returns (theta, ln p, conditional sd of
        the profiled coordinate or nan, converged or nearly) or None."""
        d = len(theta0)
        lo, hi = np.full(d, -np.inf), np.full(d, np.inf)
        if lo_wall is not None:
            lo[prof] = lo_wall ** 2 if square else lo_wall
        if hi_wall is not None:
            hi[prof] = hi_wall ** 2 if square else hi_wall

        def to_u(Z):
            U = np.array(Z, float)
            if square:
                U[:, prof] = np.sqrt(np.maximum(U[:, prof], 0.0))
            return U
        z0, h = np.array(theta0, float), np.array(scale, float)
        if square:
            h[prof] = max(2.0 * abs(z0[prof]) * h[prof], h[prof] ** 2)
            z0[prof] = z0[prof] ** 2
        # short climbs from the start and, for other maxima along the profiled coordinate (grazing against non-grazing, at
        # high signal to noise with a deep valley between), from the peaks of a coarse profile
        def feasible(z):
            """z, or the best of a few points inside the support at the same b (other durations and radii)."""
            if np.isfinite(self.rows(to_u(z[None]))[1][0]):
                return z
            X = np.array([np.where(np.arange(d) == j, z + sg * q * h, z) for q in (3.0, 10.0, 30.0, 60.0)
                          for sg in (-1.0, 1.0) for j in range(d) if j != prof])
            X = X[np.isfinite(self.rows(to_u(X))[1])]
            if len(X) == 0:
                return None
            self.n += len(X)
            v = self.logp(to_u(X))
            return X[int(np.argmax(v))] if np.isfinite(np.max(v)) else None

        z = feasible(z0)
        best = None if z is None else self.maximise(z, h, to_u, lo, hi, 1.0, 10)
        rest = [i for i in range(d) if i != prof]
        c = z0 if best is None else best[0]
        qs = np.array(COARSE_B if square else COARSE_V)
        if self.T is None:                                   # b_conj = g b on an eccentric orbit
            qs = qs / float(self.m._conj_factor(np.atleast_2d(theta0))[0])
        zq = qs ** 2 if square else qs
        zq = zq[(zq > lo[prof]) & (zq < hi[prof])]
        nodes = {}
        for side in (zq[zq < c[prof]][::-1], zq[zq >= c[prof]]):
            x, sdr = c[rest].copy(), h[rest].copy()
            for v in side:
                def to_r(Z, v=v):
                    Y = np.empty((len(Z), d))
                    Y[:, rest], Y[:, prof] = Z, v
                    return to_u(Y)
                y = np.empty(d)
                y[rest], y[prof] = x, v
                y = feasible(y)
                r = None if y is None else self.maximise(y[rest], sdr, to_r, np.full(d - 1, -np.inf), np.full(d - 1, np.inf), 1.0, 5)
                if r is None:
                    continue
                y[rest] = r[0]
                nodes[v] = (r[1], y)
                x = r[0]
                if r[2] is not None:
                    dg = np.diag(r[2])
                    sdr = np.where(dg > 0, 1.0 / np.sqrt(np.abs(dg) + 1e-300), h[rest])
        vs = sorted(nodes)
        l_ = np.array([-np.inf] + [nodes[v][0] for v in vs] + [-np.inf])
        peaks = [vs[i] for i in range(len(vs)) if l_[i + 1] >= max(l_[i], l_[i + 2])]
        for v in sorted(peaks, key=lambda v: -nodes[v][0])[:2]:
            r = self.maximise(nodes[v][1], h, to_u, lo, hi, 1.0, 10)
            if r is not None and (best is None or r[1] > best[1]):
                best = r
        if best is None:
            return None
        H = best[2]
        if H is not None:
            dg = np.diag(H)
            h = np.where(dg > 0, H_COND / np.sqrt(np.abs(dg) + 1e-300), h)
        r = self.maximise(best[0], h, to_u, lo, hi, TOL, MAX_STENCIL_MAP)
        if r is None or not r[1] >= best[1]:
            r = best
        # a look along each coordinate, from the maximum's own width to the scale of the start: a better point anywhere is a
        # new start (a step that failed, or a local maximum: a transit time off by more than the ingress)
        z_sc = np.array(scale, float)
        if square:
            z_sc[prof] = 0.15
        for _ in range(N_SCAN):
            z, lp, H, ok = r
            dg = np.diag(H) if H is not None else np.zeros(d)
            sd = np.where(dg > 0, 1.0 / np.sqrt(np.abs(dg) + 1e-300), z_sc)
            X = []
            for j in range(d):
                a, b = 2.0 * min(sd[j], z_sc[j]), max(sd[j], (2.0 if j == prof else 30.0) * z_sc[j])
                for q in np.geomspace(a, max(b, 2.0 * a), 5):
                    for sg in (-1.0, 1.0):
                        x = z.copy()
                        x[j] = np.clip(x[j] + sg * q, lo[j], hi[j])
                        X.append(x)
            X = np.array(X)
            X = X[np.isfinite(self.rows(to_u(X))[1])]
            if len(X) == 0:
                break
            self.n += len(X)
            v = self.logp(to_u(X))
            i = int(np.argmax(v))
            if not v[i] > lp + 1.0:
                break
            new = self.maximise(X[i], np.maximum(np.minimum(sd, z_sc), 1e-3 * z_sc), to_u, lo, hi, TOL, MAX_STENCIL_MAP)
            if new is None or not new[1] > lp:
                new = (X[i], float(v[i]), None, False)
            r = new
        z, lp, H, ok = r
        ok = bool(ok or (H is not None and self.gain < 3.0))
        th = to_u(z[None])[0]
        sdb = np.nan
        if H is not None and H[prof, prof] > 0:
            sdb = 1.0 / np.sqrt(H[prof, prof])
            if square:
                b = th[prof]                                 # half-width in b of +- sd in b^2, from the maximum
                sdb = np.sqrt(b * b + sdb) - b if b * b < sdb else sdb / (2.0 * b)
        return th, lp, sdb, ok

    def second_look(self, bv, x0, cov, prof, d):
        """The best of N_START points around x0 (covariance cov) at b = bv: (x, ln p there), or None."""
        rest = [i for i in range(d) if i != prof]
        U = np.empty((N_START, d))
        U[:, rest] = x0 + _points(d - 1, 256)[0][:N_START] @ np.linalg.cholesky(0.5 * (cov + cov.T)).T
        U[0, rest] = x0
        U[:, prof] = bv
        self.n += N_START
        v = self.logp(U)
        i = int(np.argmax(v))
        return (U[i, rest], float(v[i])) if np.isfinite(v[i]) else None

    def cond_fit(self, bv, x0, sd, prof, d, cov_prev=None):
        """Maximum over the other parameters at fixed b = bv: (mu, ln p, cov, ln det cov) or None. cov_prev: the
        covariance of the neighbouring grid point."""
        rest = [i for i in range(d) if i != prof]

        def to_u(Z):
            U = np.empty((len(Z), d))
            U[:, rest] = Z
            U[:, prof] = bv
            return U
        k = d - 1
        self.n_fit += 1
        x0 = np.asarray(x0, float)
        if not np.isfinite(self.rows(to_u(x0[None]))[1][0]):
            # the extrapolated start lies outside the support (b > 1 + rp of a grazing ridge): the best of a few points
            # inside it, nearest in units of the neighbour's widths (finding them needs no light curve)
            Lp = np.linalg.cholesky(0.5 * (cov_prev + cov_prev.T)) if cov_prev is not None else np.diag(2.0 * np.abs(sd))
            W = _points(k, 256)[0]
            W = np.vstack([W, 3.0 * W])
            X = x0 + W @ Lp.T
            i = np.flatnonzero(np.isfinite(self.rows(to_u(X))[1]))
            if len(i) == 0:
                return None
            X = X[i[np.argsort(np.sum(W[i] ** 2, axis=1))[:N_START]]]
            self.n += len(X)
            v = self.logp(to_u(X))
            if not np.isfinite(np.max(v)):
                return None
            x0 = X[int(np.argmax(v))]
        r = self.maximise(x0, sd, to_u, np.full(k, -np.inf), np.full(k, np.inf), TOL, MAX_STENCIL)
        if r is None:
            return None
        mu, lp, H, ok = r
        lam, V = np.linalg.eigh(H) if H is not None else (np.array([-1.0]), None)
        if not lam.min() > 0:
            return self._bounded_fit(mu, sd, to_u)
        L = V / np.sqrt(lam)
        if ok and MOMENTS:
            mo = self._moments(self.last, mu, 1.3 * L)
            if mo is not None:
                mu, L, lz = mo
                lp = lz - 0.5 * k * math.log(2.0 * math.pi) - np.linalg.slogdet(L)[1]     # + ln det L is the integral
        jump = False
        if cov_prev is not None:
            # widths that jump against the neighbouring grid point (a direction that the linear model leaves free, where
            # the cone or the grazing edge cuts the posterior off)
            Lp = np.linalg.cholesky(0.5 * (cov_prev + cov_prev.T))
            A = np.linalg.solve(Lp, L)
            e, Q = np.linalg.eigh(A @ A.T)
            jump = bool(e.max() > JUMP ** 2 or e.min() < 1.0 / JUMP ** 2)
            if jump:
                e = np.clip(e, 1.0 / JUMP ** 2, JUMP ** 2)
                L = Lp @ (Q * np.sqrt(e))
        if ok and not jump:
            return mu, lp, L @ L.T, float(2.0 * np.linalg.slogdet(L)[1])
        # not converged, or a jump: ln p itself around the last point, in whitened coordinates, gradient and Hessian from
        # 1 + 2 k + k (k - 1) / 2 points
        from ._windows import stencil as fd

        def f(W):
            self.n += len(W)
            return self.logp(to_u(mu + W @ L.T))
        self.n_check += 1
        lp0, g, Hw, _ = fd(f, np.zeros(k), np.full(k, CHECK_STEP))
        if not (np.isfinite(lp0) and np.all(np.isfinite(g)) and np.all(np.isfinite(Hw))):
            return None
        e, W = np.linalg.eigh(-0.5 * (Hw + Hw.T))
        e = np.clip(e, CHECK_CLIP, 1.0 / CHECK_CLIP)
        gw = W.T @ g
        step = gw / e
        m2 = float(np.sum(step * gw))
        if m2 > 1.0:                                         # not at the optimum
            return None
        LW = L @ W
        return (mu + LW @ step, float(lp0 + 0.5 * m2), (LW / e) @ LW.T, float(2.0 * np.linalg.slogdet(L)[1] - np.sum(np.log(e))))
