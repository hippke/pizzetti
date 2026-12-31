"""Profile importance sampling (and plain Laplace IS) with Pareto-smoothed weights, used by
pizzetti.MarginalTransitModel.fit().

After LD (and optionally nuisance trends) are integrated out, the posterior is
over 4-5 geometry parameters only and, in the T14 parametrisation, close to
Gaussian. Instead of MCMC:

  1. MAP by optimisation (Nelder-Mead then BFGS, in scaled coordinates);
  2. Hessian by central finite differences at the posterior scale -> Sigma = H^-1;
  3. heavy-tailed proposal q = multivariate t (nu dof, scale Sigma * s^2);
  4. importance weights w = p / q with the exact (marginalised) log-posterior,
     evaluated in one vectorised numba call per batch;
  5. Pareto-smoothed importance sampling (PSIS; Vehtari et al. 2024) for
     stable weights and the k-hat diagnostic; optionally one or two rounds of
     adaptation (proposal re-fitted to the weighted samples) if k-hat is high.

Validity: importance sampling is exact in the limit (any proposal whose support
covers the posterior); finite-sample reliability is judged by k-hat (< 0.7 is
reliable, < 0.5 good) and the weight ESS.

    res = laplace_is(logp_batch, theta0, scale, n=4000, rng=rng)
    res["theta"], res["w"]  -> weighted posterior samples (w sums to 1)

profile_is (the recommended method) builds the proposal along one parameter
(the impact parameter) from conditional optima, so that skewed posteriors and
the b = 0 wall are covered by construction.
"""
import contextlib
import os
import warnings

import numpy as np
from scipy.optimize import minimize
from scipy.special import gammaln

from ._gn import BudgetExceeded


# ----------------------------------------------------------------------------
# PSIS (Pareto-smoothed importance sampling)
# ----------------------------------------------------------------------------
def _gpdfit(x):
    """Generalised Pareto fit (Zhang & Stephens 2009, with the weakly
    informative prior on k used by loo/arviz). x > 0, sorted ascending."""
    n = len(x)
    prior_bs, prior_k = 3.0, 10.0
    m = 30 + int(np.sqrt(n))
    bs = 1.0 - np.sqrt(m / (np.arange(1, m + 1) - 0.5))
    bs /= prior_bs * x[int(n / 4 + 0.5) - 1]
    bs += 1.0 / x[-1]
    ks = np.log1p(-bs[:, None] * x).mean(axis=1)
    L = n * (np.log(-bs / ks) - ks - 1.0)
    w = 1.0 / np.exp(L - L[:, None]).sum(axis=1)
    keep = w >= 10 * np.finfo(float).eps
    w, bs = w[keep] / w[keep].sum(), bs[keep]
    b = np.sum(bs * w)
    k = np.log1p(-b * x).mean()
    sigma = -k / b
    k = (n * k + prior_k * 0.5) / (n + prior_k)
    return k, sigma


def psis(logw):
    """Pareto-smooth log importance weights. Returns (normalised log weights, khat)."""
    logw = np.asarray(logw, float).copy()
    ok = np.isfinite(logw)
    lw = logw[ok]
    n = lw.size
    if n == 0:                                   # no finite weight at all
        return np.full(logw.shape, -np.inf), np.inf
    lw -= lw.max()
    M = int(np.ceil(min(0.2 * n, 3.0 * np.sqrt(n))))
    khat = np.nan
    if M >= 5:
        order = np.argsort(lw)
        cutoff = lw[order[n - M - 1]]
        tail = order[n - M:]
        x = np.exp(lw[tail]) - np.exp(cutoff)
        if np.all(x > 0):
            k, sigma = _gpdfit(np.sort(x))
            khat = k
            p = (np.arange(1, M + 1) - 0.5) / M
            q = sigma * ((1 - p) ** (-k) - 1) / k if abs(k) > 1e-12 else -sigma * np.log1p(-p)
            sm = np.log(q + np.exp(cutoff))
            lw[tail] = np.minimum(sm, 0.0)               # truncate at the largest raw weight
    lw -= np.log(np.sum(np.exp(lw)))
    out = np.full(logw.shape, -np.inf)
    out[ok] = lw
    return out, khat


# ----------------------------------------------------------------------------
# Laplace approximation
# ----------------------------------------------------------------------------
def even_weights(w, w_max=5.0, eff=0.5):
    """Weights without a tail to speak of: none above w_max x the mean, and an effective sample size above eff x the number
    of draws. k-hat describes the shape of the largest weights whatever their size, and can be large for such a sample
    (a step in the density that every proposal rounds off)."""
    s = np.sum(w)
    return bool(s > 0 and np.max(w) * len(w) < w_max * s and s * s > eff * len(w) * np.sum(w * w))


def log_mean_weight(logw):
    """(ln mean, sd of the ln mean) of raw importance weights p / q, for a normalised q: the estimate of the
    integral of exp(logp). Draws outside the support (not finite) count as zero. No Pareto smoothing: it
    biases the mean, which the normalised weights of ``psis`` do not need. Over a deterministic mixture of
    proposals, q is the mixture. The sd is only meaningful for k-hat < 0.7."""
    logw = np.asarray(logw, float)
    ok = np.isfinite(logw)
    if not ok.any():
        return -np.inf, np.inf
    top = np.max(logw[ok])
    v = np.where(ok, np.exp(logw - top), 0.0)
    m = np.mean(v)
    return float(top + np.log(m)), float(np.std(v) / (m * np.sqrt(len(v))))


def find_map(logp_batch, theta0, scale, n_restarts=1, nelder_mead=True):
    theta0 = np.asarray(theta0, float)
    scale = np.asarray(scale, float)

    def nlp(x):
        v = logp_batch((theta0 + x * scale)[None, :])[0]
        return -v if np.isfinite(v) else 1e300

    nev = 0
    best = None
    x = np.zeros_like(theta0)
    for _ in range(n_restarts):
        if nelder_mead:
            r = minimize(nlp, x, method="Nelder-Mead",
                         options=dict(xatol=1e-6, fatol=1e-9, maxiter=20000, maxfev=20000))
            nev += r.nfev
        else:
            r = minimize(nlp, x, method="Powell", options=dict(xtol=1e-3, ftol=1e-6))
            nev += r.nfev
        r2 = minimize(nlp, r.x, method="BFGS", options=dict(gtol=1e-6))
        nev += r2.nfev
        r = r2 if r2.fun <= r.fun else r
        if best is None or r.fun < best.fun:
            best = r
        x = best.x
    return theta0 + best.x * scale, -best.fun, nev


def hessian(logp_batch, theta, h):
    """Central finite-difference Hessian of log p at theta (steps h per dim);
    all stencil points in one batch call."""
    d = len(theta)
    pts = [theta.copy()]
    idx = {}
    for i in range(d):
        for j in range(i, d):
            for si in (1, -1):
                for sj in (1, -1):
                    p = theta.copy()
                    p[i] += si * h[i]
                    p[j] += sj * h[j]
                    idx[(i, j, si, sj)] = len(pts)
                    pts.append(p)
    v = logp_batch(np.array(pts))
    H = np.empty((d, d))
    for i in range(d):
        for j in range(i, d):
            f = lambda si, sj: v[idx[(i, j, si, sj)]]  # noqa: E731
            H[i, j] = H[j, i] = (f(1, 1) - f(1, -1) - f(-1, 1) + f(-1, -1)) / (4 * h[i] * h[j])
    return H, len(pts)


def stuck_walkers(lp, min_gap=25.0):
    """Indices of ensemble walkers stuck far below the others: lp (steps, walkers) is the log
    posterior over the last stretch of the chain; a walker whose mean is more than
    max(min_gap, 10 MAD) below the median walker's sits at a local mode or on a plateau the
    stretch move does not leave (its posterior mass is negligible: e^-25 at the peak)."""
    m = np.mean(lp, axis=0)
    ok = np.isfinite(m)
    if ok.sum() < 2:
        return np.zeros(0, dtype=int)
    med = np.median(m[ok])
    mad = np.median(np.abs(m[ok] - med))
    return np.where(~ok | (m < med - max(min_gap, 10.0 * mad)))[0]


def reset_walkers(coords, bad, rng, logp_batch=None):
    """coords with the walkers ``bad`` moved next to randomly chosen other walkers (jitter of
    1 % of the ensemble spread; an exact copy where the jittered point is outside the prior)."""
    X = np.array(coords, dtype=float)
    good = np.setdiff1d(np.arange(len(X)), bad)
    src = X[rng.choice(good, len(bad))]
    new = src + 0.01 * X[good].std(axis=0) * rng.standard_normal(src.shape)
    if logp_batch is not None:
        out = ~np.isfinite(logp_batch(new))
        new[out] = src[out]
    X[bad] = new
    return X


def _mvt_logpdf(x, mu, L, nu):
    d = mu.size
    z = np.linalg.solve(L, (x - mu).T).T
    q = np.sum(z * z, axis=1)
    logdet = np.sum(np.log(np.diag(L)))
    return (gammaln((nu + d) / 2) - gammaln(nu / 2) - 0.5 * d * np.log(nu * np.pi) - logdet
            - 0.5 * (nu + d) * np.log1p(q / nu))


def _chol_floored(C):
    """Cholesky factor of a proposal covariance, for any C from weighted draws (few effective draws: rank deficient,
    possibly zero). The eigenvalues are floored in the scale of the diagonal: an absolute floor is lost to rounding
    next to a large eigenvalue, and the factorisation of the rebuilt matrix fails."""
    C = 0.5 * (C + C.T)
    d = np.sqrt(np.clip(np.diag(C), 1e-30, None))
    R = C / np.outer(d, d)
    np.fill_diagonal(R, 1.0)
    ev, V = np.linalg.eigh(R)
    return np.linalg.cholesky((V * np.clip(ev, 1e-12, None)) @ V.T) * d[:, None]


# Monte Carlo options of the importance samplers (experimental; ``mc_options``):
#   qmc   randomised quasi-Monte Carlo proposal draws: scrambled Sobol points through the inverse CDFs instead of
#         iid draws (each draw has the same distribution, so every estimator stays consistent; the draws are
#         spread more evenly, which lowers the variance of smooth averages and quantiles)
#   reps  R >= 2: every batch of draws is split into R replicates (independent scrambles under qmc, round-robin
#         labels for iid draws); the spread of the R replicate estimates is the Monte Carlo error (``mc_error``),
#         which the ESS does not show for qmc draws
#   tol   target Monte Carlo error (rms over coordinates x 2.5/16/50/84/97.5 % quantiles, in posterior sd):
#         ``profile_is`` adds draws from its final proposal until it is reached, at most ``max_factor`` x n
#   min_ess  a floor on the Kish ESS of the draws (e.g. for a corner plot: about as many distinct equal-weight draws),
#         reached by the same top-up
#   defer skip that top-up inside profile_is (the caller tops up through the returned ``topup_to``)
_MC = dict(qmc=False, reps=0, tol=None, max_factor=4.0, defer=False, min_ess=None)


def _topup_size(n_have, err, tol, ess, min_ess, margin=1.05):
    """Draws to add for the error target and the ESS floor (0: both met). The error falls as N^-1/2 for iid draws
    and faster for qmc (exponent 1.5 assumed); the ESS grows ~ N for draws from the same proposal."""
    m = 0.0
    if tol is not None and not np.isnan(err) and err > tol:
        ratio = (err / tol) if np.isfinite(err) else 2.0
        m = max(m, (ratio ** (1.5 if _MC["qmc"] else 2.0) - 1.0) * n_have, n_have / 4)
    if min_ess is not None and ess < min_ess:
        m = max(m, margin * (min_ess / max(ess, 1.0) - 1.0) * n_have)
    return 0 if m <= 0 else int(max(np.ceil(m), 64))
_QS = np.array([0.025, 0.16, 0.5, 0.84, 0.975])


@contextlib.contextmanager
def mc_options(**kw):
    """Set ``_MC`` options for the samplers called inside the block (restored afterwards)."""
    bad = set(kw) - set(_MC)
    if bad:
        raise ValueError(f"unknown Monte Carlo options {sorted(bad)}")
    old = dict(_MC)
    _MC.update(kw)
    try:
        yield
    finally:
        _MC.clear()
        _MC.update(old)


def _rep_labels(m):
    R = int(_MC["reps"])
    return (np.arange(m) % R) if R >= 2 else None


def _sobol(rng, m, k):
    """(m, k) uniforms from scrambled Sobol sequences, one independent scramble per replicate (rows grouped by
    replicate; a prefix of each sequence), and the replicate labels (None without replicates)."""
    from scipy.stats import qmc
    R = max(int(_MC["reps"]), 1)
    sizes = [m // R + (r < m % R) for r in range(R)]
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")          # sizes that are not powers of 2: balance warning
        U = np.vstack([qmc.Sobol(d=k, scramble=True, seed=rng).random(s_) for s_ in sizes if s_ > 0]) if m > 0 \
            else np.empty((0, k))
    lab = np.repeat(np.arange(R), sizes) if R >= 2 else None
    return np.clip(U, 1e-15, 1.0 - 1e-15), lab


def _cat_labels(*labs):
    return None if any(l is None for l in labs) else np.concatenate(labs)


def _counts(rng, n, p):
    """Draws per mixture component: multinomial, or systematic (within 1 of n p) for qmc draws."""
    p = np.asarray(p, float)
    p = p / p.sum()
    if not _MC["qmc"]:
        return rng.multinomial(n, p)
    edges = np.floor(np.concatenate([[0.0], np.cumsum(p)]) * n + rng.random())
    edges[-1] = edges[0] + n
    return np.diff(edges).astype(np.int64)


def _mvt_draw(rng, mu, L, nu, n):
    """n multivariate-t draws and their replicate labels (iid, or qmc under ``mc_options``)."""
    d = mu.size
    if _MC["qmc"]:
        from scipy.special import gammaincinv, ndtri
        U, lab = _sobol(rng, n, d + 1)
        z = ndtri(U[:, :d])
        g = 2.0 * gammaincinv(0.5 * nu, U[:, d]) / nu
    else:
        z = rng.standard_normal((n, d))
        g = rng.chisquare(nu, n) / nu
        lab = _rep_labels(n)
    return mu + (z @ L.T) / np.sqrt(g)[:, None], lab


def _mvt_sample(rng, mu, L, nu, n):
    return _mvt_draw(rng, mu, L, nu, n)[0]


def _wquant(Y, w, qs=_QS):
    """Weighted quantiles (columns of Y x qs); w >= 0."""
    Y = np.atleast_2d(Y)
    out = np.empty((Y.shape[1], len(qs)))
    for j in range(Y.shape[1]):
        o = np.argsort(Y[:, j])
        cw = np.cumsum(w[o])
        out[j] = np.interp(qs, (cw - 0.5 * w[o]) / cw[-1], Y[o, j])
    return out


def mc_error(X, w, lab, qs=_QS):
    """Monte Carlo error of the weighted quantiles from the spread of the replicate estimates: (rms, max) over
    coordinates x quantiles of sd(replicate quantiles) / sqrt(R), in units of the posterior sd. (inf, inf) if a
    replicate has no weight; (nan, nan) without labels."""
    if lab is None:
        return np.nan, np.nan
    X, w, lab = np.atleast_2d(X), np.asarray(w, float), np.asarray(lab)
    ok = np.isfinite(w) & (w > 0) & np.all(np.isfinite(X), axis=1)
    X, w, lab = X[ok], w[ok], lab[ok]
    R = int(lab.max()) + 1 if len(lab) else 0
    if R < 2:
        return np.nan, np.nan
    w = w / w.sum()
    sd = np.sqrt(np.clip(np.diag(np.atleast_2d(np.cov(X.T, aweights=w))), 1e-300, None))
    Q = []
    for r in range(R):
        s_ = lab == r
        if s_.sum() < 2 or w[s_].sum() <= 0:
            return np.inf, np.inf
        Q.append(_wquant(X[s_], w[s_] / w[s_].sum(), qs))
    se = np.std(np.array(Q), axis=0, ddof=1) / np.sqrt(R) / sd[:, None]
    return float(np.sqrt(np.mean(se ** 2))), float(np.max(se))



def _weighted_gmm(X, w, K, rng, iters=60):
    """Gaussian mixture fitted to weighted points (EM; w sums to 1). Returns (pi, mu, cov)."""
    from scipy.special import logsumexp
    n, d = X.shape
    C0 = np.cov(X.T, aweights=w).reshape(d, d)
    reg = 1e-6 * np.diag(np.diag(C0))
    mu = X[rng.choice(n, size=K, replace=False, p=w)].copy()
    cov = np.repeat((C0 + reg)[None], K, axis=0)
    pi = np.full(K, 1.0 / K)
    for _ in range(iters):
        lr = np.empty((n, K))
        for k in range(K):
            L = np.linalg.cholesky(cov[k])
            z = np.linalg.solve(L, (X - mu[k]).T).T
            lr[:, k] = np.log(pi[k]) - np.sum(np.log(np.diag(L))) - 0.5 * np.sum(z * z, axis=1)
        lr -= logsumexp(lr, axis=1)[:, None]
        R = np.exp(lr) * w[:, None]
        Nk = R.sum(0) + 1e-300
        pi = Nk / Nk.sum()
        for k in range(K):
            mu[k] = R[:, k] @ X / Nk[k]
            D = X - mu[k]
            cov[k] = (R[:, k][:, None] * D).T @ D / Nk[k] + reg
    keep = pi > 1e-3
    return pi[keep] / pi[keep].sum(), mu[keep], cov[keep]


def pmc_refine(logp_batch, X, logw, rng, n=4000, iters=6, K=6, nu=5.0, inflate=1.2, defensive=0.15,
               batch=2000, extra=(), min_iters=None, khat_ok=0.7, ess_min=0.1, dq_tol=0.1):
    """Adaptive multiple importance sampling (AMIS) from weighted draws (X, logw).

    Each iteration fits a Gaussian mixture to all weighted draws so far and draws n new points
    from its Student-t version (covariances x inflate^2) plus a broad defensive t (weight
    ``defensive``, 2 x the overall sd). All draws of all iterations are kept and weighted against
    the mixture of all proposals used (deterministic-mixture weights), which is unbiased and much
    more stable than the weights of a single iteration. For posteriors that a Laplace-based
    proposal covers badly (skewed or curved conditionals), where k-hat need not see the missing
    mass. The start draws (X, logw) seed the first fit only. Returns dict(theta, w, logw, khat,
    ess, n_eval, history, converged, log_int, log_int_err); log_int: ``log_mean_weight`` of all draws.

    ``extra``: fixed components (weight, mean, covariance) added to every iteration's proposal
    (e.g. a component over the whole prior box: then every region of the support keeps a proposal
    density, and the estimate is consistent whatever the start draws missed). ``min_iters``: run
    adaptively, at least min_iters and at most ``iters`` iterations, until k-hat < ``khat_ok``, the
    ESS of the latest n draws' share is >= ``ess_min`` n and the 2.5/16/50/84/97.5 % quantiles of
    every coordinate moved by less than ``dq_tol`` sd since the previous iteration (``converged``);
    None: exactly ``iters`` iterations."""
    from scipy.special import logsumexp
    logw = np.asarray(logw, float)
    fail = dict(theta=np.atleast_2d(X), w=np.zeros(len(logw)), logw=np.full(len(logw), -np.inf),
                khat=np.inf, ess=0.0, n_eval=0, history=[], converged=False, log_int=np.nan, log_int_err=np.nan)
    if np.sum(np.isfinite(logw)) < 10 * (np.atleast_2d(X).shape[1] + 1):
        return fail                              # too few weighted draws to fit a proposal
    w = np.exp(logw - np.max(logw[np.isfinite(logw)]))
    w = np.where(np.isfinite(w), w, 0.0)
    w /= w.sum()
    Xs, lps, props, counts = None, None, [], []
    labs = None
    nev, hist = 0, []
    extra = [(float(p), np.asarray(m, float), np.linalg.cholesky(np.asarray(c, float))) for p, m, c in extra]
    f_extra = sum(p for p, _, _ in extra)
    qs = np.array([0.025, 0.16, 0.5, 0.84, 0.975])

    def wquant(Y, ww):
        out = np.empty((Y.shape[1], len(qs)))
        for j in range(Y.shape[1]):
            o = np.argsort(Y[:, j])
            cw = np.cumsum(ww[o])
            out[j] = np.interp(qs, (cw - 0.5 * ww[o]) / cw[-1], Y[o, j])
        return out
    q_prev, converged = None, False

    def lq_one(comps, Y):
        return logsumexp(np.column_stack([np.log(p) + _mvt_logpdf(Y, m, L, nu) for p, m, L in comps]), axis=1)

    LQ = []                                  # LQ[t]: log density of proposal t at all draws so far

    def lq_all(Xn):
        """Append the new draws Xn (of the newest proposal) and return the log density of the
        deterministic mixture of all proposals so far (weights n_t / N) at all draws. Each
        proposal's density at each draw is computed once."""
        for t in range(len(LQ)):
            LQ[t] = np.concatenate([LQ[t], lq_one(props[t], Xn)])
        LQ.append(lq_one(props[-1], Xn if Xs is None else np.vstack([Xs, Xn])))
        N = float(sum(counts))
        return logsumexp(np.column_stack([np.log(c / N) + lq for lq, c in zip(LQ, counts)]), axis=1)

    for it in range(iters):
        ess = 1.0 / np.sum(w ** 2)
        if ess < 1.0 + 1e-6:                     # one draw holds all the weight: no proposal to fit, no covariance
            if it == 0:
                return fail
            break
        pi, mu, cov = _weighted_gmm(X, w, min(K, max(1, int(ess) // 50)), rng)
        m0 = w @ X
        C0 = np.cov(X.T, aweights=w).reshape(X.shape[1], X.shape[1])
        comps = [(p * (1 - defensive) * (1 - f_extra), m, np.linalg.cholesky(c * inflate ** 2))
                 for p, m, c in zip(pi, mu, cov)]
        comps.append((defensive * (1 - f_extra), m0, _chol_floored(C0 * 4.0)))
        comps += extra
        k = _counts(rng, n, [c[0] for c in comps])
        drawn = [_mvt_draw(rng, m, L, nu, c) for (p, m, L), c in zip(comps, k) if c > 0]
        Xn = np.vstack([x_ for x_, _ in drawn])
        labn = _cat_labels(*[l_ for _, l_ in drawn])
        labs = labn if it == 0 else _cat_labels(labs, labn)
        lpn = np.concatenate([logp_batch(Xn[i:i + batch]) for i in range(0, len(Xn), batch)])
        nev += len(Xn)
        props.append(comps)
        counts.append(len(Xn))
        lqa = lq_all(Xn)
        Xs = Xn if Xs is None else np.vstack([Xs, Xn])
        lps = lpn if lps is None else np.concatenate([lps, lpn])
        lw, khat = psis(lps - lqa)
        if not np.isfinite(khat) or not np.any(np.isfinite(lw)):
            fail.update(n_eval=int(nev), history=hist)
            return fail                          # no usable weights (e.g. all draws outside the prior)
        w = np.exp(lw)
        X = Xs
        ess = float(1.0 / np.sum(w ** 2))
        hist.append(dict(khat=float(khat), ess=ess, n=int(len(Xs))))
        if min_iters is not None:
            q = wquant(Xs, w)
            sd = np.sqrt(np.clip(np.diag(np.atleast_2d(np.cov(Xs.T, aweights=w))), 1e-300, None))
            dq = np.inf if q_prev is None else float(np.max(np.abs(q - q_prev) / sd[:, None]))
            q_prev = q
            hist[-1]["dq"] = dq
            # the pooled draws' ESS against n (one iteration's draws), as for a single IS run
            if (it + 1 >= min_iters and khat < khat_ok and ess >= ess_min * n and dq < dq_tol):
                converged = True
                break
    log_int, log_int_err = log_mean_weight(lps - lqa)

    def topup_to(tol, max_add, min_ess=None):
        """Draws from the last proposal, added as one more proposal of the deterministic mixture, until the
        replicate Monte Carlo error (rms, ``mc_error``) is <= tol and the ESS >= min_ess (None: no target),
        at most max_add; returns the changed fields."""
        nonlocal Xs, lps, labs, lqa, nev
        added = 0
        for _ in range(8):
            lw_, _k = psis(lps - lqa)
            w_ = np.exp(lw_)
            err, _ = mc_error(Xs, w_, labs)
            m_add = min(_topup_size(len(Xs), err, tol, 1.0 / np.sum((w_ / w_.sum()) ** 2), min_ess), max_add - added)
            if m_add <= 0:
                break
            last = props[-1]
            k_ = _counts(rng, m_add, [c[0] for c in last])
            drawn = [_mvt_draw(rng, m, L, nu, c) for (p, m, L), c in zip(last, k_) if c > 0]
            Xn = np.vstack([x_ for x_, _ in drawn])
            lpn = np.concatenate([logp_batch(Xn[i:i + batch]) for i in range(0, len(Xn), batch)])
            nev += len(Xn)
            added += len(Xn)
            props.append(last)
            counts.append(len(Xn))
            lqa = lq_all(Xn)
            Xs, lps = np.vstack([Xs, Xn]), np.concatenate([lps, lpn])
            labs = _cat_labels(labs, *[l_ for _, l_ in drawn])
        lw_, k_ = psis(lps - lqa)
        w_ = np.exp(lw_)
        li, lie = log_mean_weight(lps - lqa)
        return dict(theta=Xs, w=w_, logw=lw_, khat=float(k_), ess=float(1.0 / np.sum(w_ ** 2)), rep=labs,
                    mc_err=mc_error(Xs, w_, labs), log_int=li, log_int_err=lie, n_added=added)
    return dict(theta=Xs, w=w, logw=lw, khat=float(khat), ess=float(1.0 / np.sum(w ** 2)), n_eval=int(nev),
                history=hist, converged=converged, log_int=log_int, log_int_err=log_int_err, rep=labs,
                mc_err=mc_error(Xs, w, labs), topup_to=topup_to if labs is not None else None)

def laplace_is(logp_batch, theta0, scale, n=4000, nu=5.0, inflate=1.2, rng=None,
               adapt=2, khat_target=0.5, batch=2000):
    """Laplace + (adaptive) importance sampling. Returns a dict with weighted
    samples and diagnostics. ``scale``: rough posterior scales (for the
    optimiser and the first Hessian step)."""
    rng = np.random.default_rng() if rng is None else rng
    theta_map, lp_map, nev = find_map(logp_batch, theta0, scale)
    # Hessian: first with small steps to get the scales, then at the posterior scale
    H, k1 = hessian(logp_batch, theta_map, 1e-3 * np.asarray(scale, float))
    cov = np.linalg.inv(-H)
    sd = np.sqrt(np.clip(np.diag(cov), 1e-300, None))
    H, k2 = hessian(logp_batch, theta_map, 0.5 * sd)
    nev += k1 + k2
    cov = np.linalg.inv(-H)
    mu = theta_map.copy()
    hist = []
    for it in range(adapt + 1):
        L = _chol_floored(cov * inflate ** 2)
        X = _mvt_sample(rng, mu, L, nu, n)
        lp = np.concatenate([logp_batch(X[i:i + batch]) for i in range(0, n, batch)])
        nev += n
        lq = _mvt_logpdf(X, mu, L, nu)
        lw_raw = lp - lq
        lw, khat = psis(lw_raw)
        w = np.exp(lw)
        ess = 1.0 / np.sum(w ** 2)
        hist.append(dict(iter=it, khat=float(khat), ess=float(ess), n=n,
                         frac_outside=float(np.mean(~np.isfinite(lp)))))
        if khat < khat_target or it == adapt:
            break
        # adapt: weighted mean/covariance of the current samples
        mu = np.sum(w[:, None] * X, axis=0)
        Xc = X - mu
        cov = (w[:, None] * Xc).T @ Xc
        cov = 0.5 * (cov + cov.T)
    log_int, log_int_err = log_mean_weight(lw_raw)
    return dict(theta=X, w=w, logw=lw, khat=float(khat), ess=float(ess), n_eval=int(nev),
                theta_map=theta_map, lp_map=float(lp_map), cov_laplace=np.linalg.inv(-H),
                history=hist, log_int=log_int, log_int_err=log_int_err)


# ----------------------------------------------------------------------------
# Profile-conditional proposal (robust to a skewed / walled parameter, e.g. b)
# ----------------------------------------------------------------------------
def profile_is(logp_batch, theta0, scale, prof=4, n=4000, nu=5.0, inflate=1.1, rng=None,
               drop=12.0, step_sd=1.0, lo_wall=0.0, hi_wall=None, max_grid=60, batch=2000,
               nelder_mead=False, b_temper=1.0, b_uniform=0.0, robust_cond=True, h_sd=0.2,
               mix_stage=True, khat_ok=0.5, h_ref="prev", refine_tol=0.25, max_refine=10,
               lazy_refine=True, khat_refine=0.7, logp_target=None, carry_cov=None, max_carry=3,
               defensive=0.1, clip_map=False, stop_incomplete=None, proposal="profile", skew_coord=None,
               gn=None, gn_square=False, prof_lim=None, learn=None, mc_view=None, box=None):
    """Importance sampling with a proposal built along one parameter (index ``prof``):

    * profile: for b on an adaptive grid around the MAP (step ``step_sd`` x the
      local Laplace sd, extended until the profile drops by ``drop`` nats or a
      wall is reached), maximise over the other parameters -> mu(b), Sigma(b)
      (Hessian), and the Laplace-marginal log density l(b) = lp_max(b) + 1/2 log det Sigma(b);
    * proposal: b ~ piecewise-linear density exp(l) on the grid; the others ~
      multivariate t(nu) with mean/covariance linearly interpolated in b
      (covariance x inflate^2; 1.1, was 1.2: on the paper's benchmark 1.07x fewer evaluations per fit at the same
      accuracy, the ESS floor binding in nearly every fit and the draws gaining ESS per draw 0.61 -> 0.67);
    * PSIS-smoothed weights with the exact log posterior; ``log_int``, ``log_int_err``: the integral
      of exp(logp_target or logp_batch) from the raw weights (``log_mean_weight``).
    Defensive options for the b proposal: ``b_temper`` < 1 uses exp(b_temper * l)
    (wider tails), ``b_uniform`` > 0 mixes in a uniform density over the grid range.
    ``refine_tol``: after the grid is built, intervals with probability mass are
    refined where the conditional mean at the midpoint differs from its linear
    interpolation by more than ``refine_tol`` conditional sd (Mahalanobis); at most
    ``max_refine`` extra conditional fits (None: no refinement). Near a wall the
    conditional optimum moves non-linearly in b (it depends on b^2) and the
    geometric grid steps are largest there (Kepler-2 LC: 0.55 sd interpolation error).
    ``lazy_refine`` (default): refine only if the final k-hat (after stage 2) is still
    >= ``khat_refine`` (0.7, where the estimate is unreliable), then sample again from the
    refined grid. The refinement costs up to ``max_refine`` conditional fits; a poor stage-1
    proposal is mostly due to non-Gaussian conditionals, which stage 2 handles and refinement
    does not. False refines always, before the first draws.
    ``logp_target``: the density the importance weights refer to, if not ``logp_batch``: the
    proposal (MAP, profile, Hessians) is built on ``logp_batch`` and the draws are weighted against
    ``logp_target``. With logp_target = logp_batch + log g, g <= 1 (e.g. a smooth posterior times
    a cut-off), the weights stay bounded.
    ``carry_cov`` (experimental, default False; environment PIZZETTI_CARRY_COV=1): a conditional
    optimum whose Hessian is not negative definite (a flat or slightly non-concave conditional, as
    near the grazing edge) takes the neighbouring grid point's covariance instead of failing (at the
    MAP: |eigenvalues| of the Hessian), for at most ``max_carry`` consecutive grid points; otherwise
    such steps fail, the step is halved and the grid can end early (incomplete profile). In 36
    grazing injections that fell back to emcee it made 14 usable instead of 10, but 4 of the 10 failed
    instead: not adopted.
    ``stop_incomplete``: dict(n, when): if the first grid does not close (``complete`` False: such a result never passes
    its caller's check, and refinement keeps the ends) and ``when(grid_b, theta_map)`` is True, only n draws are made,
    with no second stage or refinement, and the result is returned with ``stopped_incomplete`` (fit(): a first profile
    that reaches the grazing boundary goes on to the strata; the n draws serve its mass cross-check and fallbacks).
    ``clip_map``: a maximum beyond a wall (at a wall that bounds the support, within rounding) is moved onto the wall, where
    the conditional fits have a finite target.
    ``proposal="gn"``: the same profile, its maximum and conditional fits by Gauss-Newton steps on the design matrices
    of ``gn`` (a ``_gn.Target`` of the same density as logp_batch) instead of BFGS on ln p; a fit that does not
    converge falls back to BFGS. ``learn`` (default: with proposal="gn"): after the
    first draws, a proposal learned from all draws (``_adapt.py``) takes over, and is learned again while the weights do
    not pass. ``mc_view``: rows -> further columns whose quantiles the Monte Carlo error covers
    (a/R* where T14 is sampled). ``box``: bounded coordinates of the prior, for draws over the whole of it where the data
    say little (``_adapt.Box``). ``prof_lim``: the end of the support along the profiled coordinate if it is not a wall
    (b < 1 + the upper bound on rp), for the mass beyond a grid that stops short of it. ``gn_square``: the profiled coordinate enters the light curve as its square (b).
    ``h_ref``: finite-difference steps of the conditional Hessians: "prev" (default) the
    neighbouring grid point's sd; "map" ``h_sd`` x the conditional sd at the MAP for
    every grid point (smoother log det Sigma(b) for strongly curved conditionals, but
    tested worse: the grid can stop early, Kepler-1 LC).
    """
    rng = np.random.default_rng() if rng is None else rng
    if proposal not in ("profile", "windows", "gn"):
        raise ValueError('proposal must be "profile", "windows" or "gn"')
    if proposal == "gn" and gn is None:
        raise ValueError('proposal="gn" needs the target with its designs (gn, a _gn.Target)')
    if carry_cov is None:                    # default off; PIZZETTI_CARRY_COV=1 for experiments
        carry_cov = os.environ.get("PIZZETTI_CARRY_COV", "0") == "1"
    scale = np.asarray(scale, float)
    d = len(theta0)
    rest = [i for i in range(d) if i != prof]
    gn_sdb = np.nan
    if proposal == "windows" or (proposal == "profile" and learn):
        from ._windows import find_map_loose     # the window chain's Newton steps (the learned proposal) correct the rest
        theta_map, lp_map, nev = find_map_loose(logp_batch, theta0, scale)
    elif proposal == "gn":
        from ._windows import find_map_loose
        n0 = gn.n
        g_ = gn.find_map(theta0, scale, prof, lo_wall, hi_wall, gn_square)
        nev = gn.n - n0
        if g_ is not None and g_[3]:
            theta_map, lp_map, gn_sdb, _ = g_
        else:                                    # not converged: the scalar search, from the best point so far
            gn.n_fallback += 1
            theta_map, lp_map, k_ = find_map_loose(logp_batch, theta0 if g_ is None else g_[0], scale)
            nev += k_
            if g_ is not None and g_[1] >= lp_map:
                theta_map, lp_map, gn_sdb, _ = g_
    else:
        theta_map, lp_map, nev = find_map(logp_batch, theta0, scale, nelder_mead=nelder_mead)
    if clip_map:
        v = theta_map[prof]
        if lo_wall is not None:
            v = max(v, lo_wall)
        if hi_wall is not None:
            v = min(v, hi_wall)
        if v != theta_map[prof]:
            theta_map = np.array(theta_map)
            theta_map[prof] = v
            lp_map = float(logp_batch(theta_map[None, :])[0])
            nev += 1
    nev_map = nev

    sd_ref = [None]                       # conditional sd at the MAP (h_ref="map")

    def cond_fit(bv, x0, cov_prev=None):
        """maximise over the other parameters at fixed b = bv (warm start x0).
        cov_prev (neighbouring grid point): seeds BFGS' inverse Hessian and the
        Hessian step sizes, so only one Hessian is needed (R7b)."""
        sc = scale[rest]
        if cov_prev is not None:
            sc = np.sqrt(np.clip(np.diag(cov_prev), 1e-300, None))      # posterior-scaled coords

        if proposal == "gn":
            n0 = gn.n
            g = gn.cond_fit(bv, x0, sc if cov_prev is None else 0.5 / np.sqrt(np.diag(np.linalg.inv(cov_prev))), prof, d,
                            cov_prev)
            k0 = gn.n - n0
            if g is not None:
                return g + (k0, False)
            gn.n_fallback += 1
            f = cond_fit_scalar(bv, x0, sc, cov_prev)
            return None if f is None else f[:4] + (f[4] + k0, f[5])
        if learn and cov_prev is not None:
            f, k0 = cond_fit_newton(bv, x0, sc)
            if f is not None:
                return f
            f = cond_fit_scalar(bv, x0, sc, cov_prev)
            return None if f is None else f[:4] + (f[4] + k0, f[5])
        return cond_fit_scalar(bv, x0, sc, cov_prev)

    def cond_fit_newton(bv, x0, sc):
        """cond_fit by Newton steps on ln p from one stencil each (gradient, Hessian; _windows.stencil), from the
        neighbour's extrapolated optimum: precise enough where a learned proposal follows. (fit or None, evaluations)."""
        from ._windows import _negdef_cov, stencil

        def f(X):
            Y = np.empty((len(X), d))
            Y[:, rest] = X
            Y[:, prof] = bv
            return logp_batch(Y)
        x, k_ = np.array(x0, float), 0
        for _ in range(3):
            v0, g, H, k = stencil(f, x, 0.3 * sc)
            k_ += k
            cv = _negdef_cov(H) if np.isfinite(v0) and np.all(np.isfinite(g)) else None
            if cv is None:
                return None, k_
            step = cv[0] @ g
            m2 = float(step @ g)
            if m2 <= 1.0:
                return (x + step, float(v0 + 0.5 * m2), cv[0], -cv[1], k_, False), k_
            x = x + step * min(1.0, 3.0 / np.sqrt(m2))
        return None, k_

    def cond_fit_scalar(bv, x0, sc, cov_prev):
        """cond_fit by BFGS on ln p and a finite-difference Hessian (sc: coordinate scales)."""
        def nlp(x):
            th = np.empty(d)
            th[rest] = x0 + x * sc
            th[prof] = bv
            v = logp_batch(th[None, :])[0]
            return -v if np.isfinite(v) else 1e300

        # finite-difference step and tolerance in the coordinates of the conditional sd: scipy's default step
        # (1.5e-8) is below the numerical noise of log p, so the gradients near the optimum were noise and BFGS
        # searched on (about 300 evaluations per grid point); 1e-3 sd is far below what the importance weights
        # need. 94 benchmark light curves x 2 seeds: 1.67x fewer evaluations per fit, the same accuracy.
        opts = dict(gtol=1e-3, eps=1e-3)
        if cov_prev is not None:
            opts["hess_inv0"] = cov_prev / np.outer(sc, sc)
        x_start = np.zeros(len(rest))
        nf_extra = 0
        if robust_cond:                      # derivative-free pre-step (rough/awkward conditionals)
            # loose (xtol 1e-2, ftol 1e-3; was 1e-3, 1e-8): BFGS refines. Its long coordinate searches are what find an
            # improper posterior's mass at rp -> 0 (flat ld_prior without a transit, test_marginal_laws), which BFGS
            # alone misses while the draws pass their diagnostics; at these tolerances it costs 3 % of the saving.
            rp_ = minimize(nlp, x_start, method="Powell", options=dict(xtol=1e-2, ftol=1e-3))
            x_start, nf_extra = rp_.x, rp_.nfev
        try:
            r = minimize(nlp, x_start, method="BFGS", options=opts)
        except ValueError:                   # hess_inv0 rejected (nearly singular seed): no seed
            opts.pop("hess_inv0", None)
            r = minimize(nlp, x_start, method="BFGS", options=opts)
        r.nfev += nf_extra
        if not r.fun < 1e299:                # no finite target at this b (outside the support)
            return None
        mu = x0 + r.x * sc
        th = np.empty(d)
        th[rest] = mu
        th[prof] = bv

        def lp_rest(X):
            Y = np.repeat(th[None, :], len(X), axis=0)
            Y[:, rest] = X
            return logp_batch(Y)
        k = k2 = 0
        H = None
        try:
            if cov_prev is None:
                H, k = hessian(lp_rest, mu, 1e-3 * sc)
                if not (np.all(np.isfinite(H)) and np.all(np.linalg.eigvalsh(-0.5 * (H + H.T)) > 0)):
                    # steps of 1e-3 scale below the numerical noise of log p (a long, precise light
                    # curve: ~5e-3 nats for Kepler-10, 79 000 points): once more with larger steps
                    H, k1 = hessian(lp_rest, mu, 0.1 * sc)
                    k += k1
                cov = np.linalg.inv(-H)
                sd = np.sqrt(np.clip(np.diag(cov), 1e-300, None))
            elif h_ref == "map" and sd_ref[0] is not None:
                sd = sd_ref[0]
            else:
                sd = sc
            H, k2 = hessian(lp_rest, mu, h_sd * sd)     # same relative step everywhere
            cov = np.linalg.inv(-H)
            cov = 0.5 * (cov + cov.T)
            ev, V = np.linalg.eigh(cov)
            if not (np.all(np.isfinite(cov)) and ev.min() > 0):     # (NaN: non-finite Hessian)
                raise np.linalg.LinAlgError("conditional Hessian not negative definite")
            ldet = np.sum(np.log(ev))
        except np.linalg.LinAlgError:
            # a finite conditional optimum whose Hessian is not negative definite (a flat or
            # slightly non-concave conditional, e.g. grazing geometries): with carry_cov, take the
            # neighbouring grid point's covariance (or at the MAP, |eigenvalues| of the Hessian);
            # the importance weights correct the approximate proposal, k-hat flags a poor one
            if not carry_cov:
                return None
            if cov_prev is not None:
                cp = 0.5 * (cov_prev + cov_prev.T)
                ev = np.linalg.eigvalsh(cp)
                if not (np.all(np.isfinite(cp)) and ev.min() > 0):
                    return None
                return mu, -r.fun, cp, float(np.sum(np.log(ev))), r.nfev + k + k2, True
            if H is None or not np.all(np.isfinite(H)):
                return None
            lam, V = np.linalg.eigh(-0.5 * (H + H.T))
            lam = np.abs(lam)
            if not lam.min() > 0:
                return None
            cov = (V / lam) @ V.T
            return mu, -r.fun, cov, float(-np.sum(np.log(lam))), r.nfev + k + k2, True
        return mu, -r.fun, cov, ldet, r.nfev + k + k2, False

    # local sd of b at the MAP (1-d second difference)
    def lp1(bv):
        th = theta_map.copy()
        th[prof] = bv
        return logp_batch(th[None, :])[0]
    hb = 1e-3 * scale[prof]
    if np.isfinite(gn_sdb):
        c2 = -1.0 / gn_sdb ** 2
    else:
        c2 = (lp1(theta_map[prof] + hb) - 2 * lp_map + lp1(theta_map[prof] - hb)) / hb ** 2
        nev += 2
    # at a wall (e.g. b = 0, where the likelihood depends on b^2) the profile is
    # flat and the curvature useless: fall back to the user scale
    sd_b = 1.0 / np.sqrt(-c2) if (np.isfinite(c2) and c2 < 0) else scale[prof]
    sd_b = min(sd_b, 3.0 * scale[prof])
    grow = 1.3                                   # geometric growth of the grid step: reach long tails / walls
    from . import _gn as GN
    if proposal == "gn":                         # grid points are cheap: a finer grid
        step_sd, grow = step_sd * GN.GRID_STEP, GN.GRID_GROW
        if lo_wall is not None and theta_map[prof] - lo_wall < sd_b:
            sd_b = min(sd_b, scale[prof])        # maximum at the wall: its curvature in b says little about the scale

    win = None
    if proposal == "windows":
        # Gaussian windows along b (_windows.py): a mixture proposal instead of the profile grid
        from . import _windows as WN
        fold = bool(lo_wall is not None and 0.0 <= lo_wall <= 1e-6)    # b -> |b| at a wall at 0 (fit()'s first stage)

        def lp_ext(X):
            if not fold:
                return logp_batch(X)
            Y = np.array(X, float)
            Y[:, prof] = np.abs(Y[:, prof])
            return logp_batch(Y)
        ws, sig_w, w_lo_ok, w_hi_ok, nw = WN.window_chain(lp_ext, theta_map, sd_b, prof, scale, fold, lo_wall, hi_wall,
                                                          skew_coord=skew_coord)
        nev += nw
        if ws:                                   # else (no window at the maximum): the profile grid
            win = dict(ws=ws, sig=sig_w, lo_ok=w_lo_ok, hi_ok=w_hi_ok,
                       mix=WN.Mixture(ws, prof, nu, fold, skew_coord=skew_coord))
            grid = {float(w_["c"]): (w_["mu"], w_["logz"], w_["cov"], 0.0, 0, False) for w_ in ws}
            lref = max(w_["logz"] for w_ in ws)
    if win is None:
        grid = {}
        f0 = cond_fit(theta_map[prof], theta_map[rest])
        if f0 is None and proposal == "gn":
            # no conditional at the maximum (it lies on an edge of the support): start the grid elsewhere
            top_ = hi_wall if hi_wall is not None else np.inf
            for db in (-1.0, 1.0, -3.0, 3.0, -10.0, 10.0):
                bn = theta_map[prof] + db * max(sd_b, 0.3 * scale[prof])
                if (lo_wall is not None and bn < lo_wall) or bn > top_:
                    continue
                f0 = cond_fit(bn, theta_map[rest])
                if f0 is not None:
                    theta_map = np.array(theta_map, float)
                    theta_map[prof], theta_map[rest] = bn, f0[0]
                    break
        if f0 is None:                       # conditional Hessian not positive definite at the MAP
            return dict(theta=np.atleast_2d(theta_map), w=np.ones(1), logw=np.zeros(1), log_int=np.nan, log_int_err=np.nan,
                        khat=np.inf, ess=0.0, n_eval=int(nev), theta_map=theta_map,
                        grid_b=np.array([theta_map[prof]]), grid_logdens=np.zeros(1), stage=0,
                        n_grid=0, complete=False, n_eval_map=int(nev_map), n_refine=0,
                        grid_lpmax=np.zeros(1), grid_logdet=np.zeros(1))
        nev += f0[4]
        sd_ref[0] = np.sqrt(np.clip(np.diag(f0[2]), 1e-300, None))
        grid[theta_map[prof]] = f0
        lref = f0[1] + 0.5 * f0[3]
        for direction in (-1, 1):
            bv, x0 = theta_map[prof], f0[0]
            cov_prev, b_prev, x_prev = f0[2], None, None
            step = step_sd * sd_b
            tries = 0
            carried = 0                          # consecutive grid points with a borrowed covariance
            for _ in range(max_grid // 2):
                if lo_wall is not None and direction < 0 and bv <= lo_wall:
                    break
                if hi_wall is not None and direction > 0 and bv >= hi_wall:
                    break
                bn = bv + direction * step
                hit_wall = False
                if lo_wall is not None and bn <= lo_wall:
                    bn, hit_wall = lo_wall, True
                if hi_wall is not None and bn >= hi_wall:
                    bn, hit_wall = hi_wall, True
                # linear predictor of the conditional optimum from the last two grid points
                xg = x0 if b_prev is None else x0 + (x0 - x_prev) * (bn - bv) / (bv - b_prev)
                f = cond_fit(bn, xg, cov_prev)
                if f is None and b_prev is not None:
                    f = cond_fit(bn, x0, cov_prev)
                if f is not None and proposal == "gn":
                    l_ = grid[bv][1] + 0.5 * grid[bv][3]
                    if l_ > lref - 6.0 and f[1] + 0.5 * f[3] < l_ - GN.DL_LOOK:
                        n0 = gn.n
                        g_ = gn.second_look(bn, x0, cov_prev, prof, d)
                        nev += gn.n - n0
                        if g_ is not None and g_[1] > f[1] + 1.0:       # a better point near the neighbour's: again from there
                            f2 = cond_fit(bn, g_[0], cov_prev)
                            if f2 is None:                              # no fit, but mass: the neighbour's shape at that point
                                f2 = (g_[0], g_[1], cov_prev, float(np.linalg.slogdet(cov_prev)[1]), 0, False)
                            if f2[1] + 0.5 * f2[3] > f[1] + 0.5 * f[3]:
                                f = f2
                if f is not None and f[5]:
                    carried += 1
                    if carried > max_carry:      # a long stretch without a usable curvature: stop
                        f = None
                elif f is not None:
                    carried = 0
                if f is None:                    # e.g. outside the prior: halve the step, retry
                    step *= 0.5
                    tries += 1
                    if tries > 6:
                        break
                    continue
                step *= grow
                nev += f[4]
                grid[bn] = f
                b_prev, x_prev = bv, x0
                bv, x0, cov_prev = bn, f[0], f[2]
                if proposal == "gn":             # the loose maximum can lie below the profile's
                    lref = max(lref, f[1] + 0.5 * f[3])
                if hit_wall or (f[1] + 0.5 * f[3] - lref) < -drop:
                    break
        if len(grid) < 2:                    # no step away from the MAP succeeded: no proposal in b
            return dict(theta=np.atleast_2d(theta_map), w=np.ones(1), logw=np.zeros(1), log_int=np.nan, log_int_err=np.nan,
                        khat=np.inf, ess=0.0, n_eval=int(nev), theta_map=theta_map,
                        grid_b=np.array([theta_map[prof]]), grid_logdens=np.zeros(1), stage=0,
                        n_grid=1, complete=False, n_eval_map=int(nev_map), n_refine=0,
                        grid_lpmax=np.array([f0[1]]), grid_logdet=np.array([f0[3]]))

    if proposal == "gn":
        # midpoints where the marginal density falls steeply between two grid points (a cliff at the grazing limit after a
        # flat stretch that let the steps grow)
        for _ in range(GN.MAX_MID):
            bs_ = sorted(grid)
            l_ = np.array([grid[b][1] + 0.5 * grid[b][3] for b in bs_])
            gap = np.where(np.maximum(l_[1:], l_[:-1]) > lref - 8.0, np.abs(np.diff(l_)), 0.0)
            gap[np.diff(bs_) < GN.MIN_MID] = 0.0
            i = int(np.argmax(gap))
            if gap[i] < GN.DL_MID:
                break
            bm = 0.5 * (bs_[i] + bs_[i + 1])
            g = min((grid[bs_[i]], grid[bs_[i + 1]]), key=lambda g_: -(g_[1] + 0.5 * g_[3]))    # from the denser side
            f = cond_fit(bm, 0.5 * (grid[bs_[i]][0] + grid[bs_[i + 1]][0]), g[2])
            if f is None:
                f = cond_fit(bm, g[0], g[2])
            if f is None:
                break
            nev += f[4]
            grid[bm] = f

    def refine():
        """Insert midpoints where the linear interpolation of mu(b) between grid
        points is off by more than refine_tol conditional sd; returns the number of
        extra conditional fits (at most max_refine)."""
        nonlocal nev
        todo = list(zip(sorted(grid)[:-1], sorted(grid)[1:]))
        n_ref = 0
        while todo and n_ref < max_refine:
            b0, b1 = todo.pop(0)
            g0, g1 = grid[b0], grid[b1]
            if max(g0[1] + 0.5 * g0[3], g1[1] + 0.5 * g1[3]) - lref < -drop:
                continue                     # no probability mass in this interval
            bm = 0.5 * (b0 + b1)
            pred = 0.5 * (g0[0] + g1[0])
            f = cond_fit(bm, pred, 0.5 * (g0[2] + g1[2]))
            n_ref += 1
            if f is None:
                continue
            nev += f[4]
            dlt = f[0] - pred
            try:
                err = float(np.sqrt(dlt @ np.linalg.solve(f[2], dlt)))
            except np.linalg.LinAlgError:
                continue
            grid[bm] = f
            if err > refine_tol:
                todo += [(b0, bm), (bm, b1)]
        return n_ref

    def build():
        """Proposal from the current grid; stage-1 draws and PSIS weights."""
        nonlocal nev
        if win is not None:
            return build_windows()
        bs = np.array(sorted(grid))
        lb_all = {b: grid[b][1] + 0.5 * grid[b][3] for b in bs}
        end_lo_ok = (lo_wall is not None and bs[0] <= lo_wall) or (lb_all[bs[0]] - lref < -drop)
        end_hi_ok = (hi_wall is not None and bs[-1] >= hi_wall) or (lb_all[bs[-1]] - lref < -drop)
        mus = np.array([grid[b][0] for b in bs])
        covs = np.array([grid[b][2] for b in bs])
        lb = np.array([grid[b][1] + 0.5 * grid[b][3] for b in bs])
        # piecewise-linear proposal density in b (optionally tempered / mixed with uniform)
        pb = np.exp(b_temper * (lb - lb.max()))
        seg0 = 0.5 * (pb[1:] + pb[:-1]) * np.diff(bs)
        pb = (1 - b_uniform) * pb / seg0.sum() + b_uniform / (bs[-1] - bs[0])
        seg = 0.5 * (pb[1:] + pb[:-1]) * np.diff(bs)
        Z = seg.sum()
        state["prof"] = (bs, pb / Z, mus, covs)

        def q_b_logpdf(bv):
            out = np.full(bv.shape, -np.inf)
            ok = (bv >= bs[0]) & (bv <= bs[-1])
            out[ok] = np.log(np.interp(bv[ok], bs, pb) / Z)
            return out

        def q_b_sample(m, uq=None):
            if uq is None:
                j = rng.choice(len(seg), size=m, p=seg / Z)
                u = rng.random(m)
            else:                                # one uniform: the inverse CDF over all segments
                c = np.cumsum(seg) / Z
                j = np.minimum(np.searchsorted(c, uq, side="right"), len(seg) - 1)
                pj = seg[j] / Z
                u = np.clip((uq - (c[j] - pj)) / np.maximum(pj, 1e-300), 0.0, 1.0)
            y0, y1, x0_, x1 = pb[j], pb[j + 1], bs[j], bs[j + 1]
            # inverse CDF of a linear density on [x0, x1]
            dy = y1 - y0
            with np.errstate(invalid="ignore", divide="ignore"):
                t = np.where(np.abs(dy) < 1e-12 * np.maximum(y0, 1e-300), u,
                             (-y0 + np.sqrt(y0 * y0 + u * (y1 * y1 - y0 * y0))) / dy)
            return x0_ + t * (x1 - x0_)

        def interp_params(bv):
            k = np.clip(np.searchsorted(bs, bv) - 1, 0, len(bs) - 2)
            f = ((bv - bs[k]) / (bs[k + 1] - bs[k]))[:, None]
            mu = mus[k] * (1 - f) + mus[k + 1] * f
            cov = covs[k] * (1 - f)[:, :, None] + covs[k + 1] * f[:, :, None]
            return mu, cov

        dr = len(rest)

        def q_prof_sample(m):
            """m draws of the profile proposal and their replicate labels."""
            if _MC["qmc"]:
                U, lab = _sobol(rng, m, dr + 2)
                bsamp = q_b_sample(m, U[:, 0])
            else:
                bsamp = q_b_sample(m)
                lab = _rep_labels(m)
            mu, cov = interp_params(bsamp)
            Ls = np.linalg.cholesky(cov * inflate ** 2)
            if _MC["qmc"]:
                from scipy.special import gammaincinv, ndtri
                z = ndtri(U[:, 1:dr + 1])
                g = 2.0 * gammaincinv(0.5 * nu, U[:, dr + 1]) / nu
            else:
                z = rng.standard_normal((m, dr))
                g = rng.chisquare(nu, m) / nu
            X = np.empty((m, d))
            X[:, rest] = mu + np.einsum("nij,nj->ni", Ls, z) / np.sqrt(g)[:, None]
            X[:, prof] = bsamp
            return X, lab

        def q_prof_logpdf(X):
            bv = X[:, prof]
            out = q_b_logpdf(bv)
            ok = np.isfinite(out)
            if ok.any():
                mu, cov = interp_params(bv[ok])
                Ls = np.linalg.cholesky(cov * inflate ** 2)
                xr = X[ok][:, rest]
                zz = np.linalg.solve(Ls, (xr - mu)[:, :, None])[:, :, 0]
                qq = np.sum(zz * zz, axis=1)
                logdet = np.sum(np.log(np.diagonal(Ls, axis1=1, axis2=2)), axis=1)
                out[ok] += (gammaln((nu + dr) / 2) - gammaln(nu / 2) - 0.5 * dr * np.log(nu * np.pi)
                            - logdet - 0.5 * (nu + dr) * np.log1p(qq / nu))
            return out

        def evaluate(X):
            f = logp_batch if logp_target is None else logp_target
            return np.concatenate([f(X[i:i + batch]) for i in range(0, len(X), batch)])

        if stop_incomplete is not None and not stop_state["done"]:
            stop_state["done"] = True             # the first build only (a refined grid keeps its ends)
            if not (end_lo_ok and end_hi_ok) and stop_incomplete["when"](bs, theta_map):
                m_ = int(stop_incomplete["n"])
                X1, lab1 = q_prof_sample(m_)
                lp1 = evaluate(X1)
                nev += m_
                lq1 = q_prof_logpdf(X1)
                lw1, k1 = psis(lp1 - lq1)
                stop_state["draws"] = (X1, lp1, lq1, lw1, k1, lab1, bs, lb, end_lo_ok, end_hi_ok)
                return None
        n1 = n if not adapt else int(round(AD.N_FIRST * n))
        X, lab = q_prof_sample(n1)
        lp = evaluate(X)
        nev += n1
        lq = q_prof_logpdf(X)
        lw, khat = psis(lp - lq)
        return (bs, lb, end_lo_ok, end_hi_ok, q_prof_sample, q_prof_logpdf, evaluate, X, lp, lq, lw, khat, lab)

    def evaluate_t(X):
        f = logp_batch if logp_target is None else logp_target
        return np.concatenate([f(X[i:i + batch]) for i in range(0, len(X), batch)])

    def build_windows():
        """build() for the window mixture: the same outputs, the profile grid replaced by the windows."""
        nonlocal nev
        mix = win["mix"]
        bs = np.array(sorted(grid))
        lb = np.array([grid[b][1] for b in bs]) - 0.5 * d * np.log(2 * np.pi)

        def q_sample(m):
            if _MC["qmc"]:                       # one Sobol sequence over the mixture (Mixture.sample_u)
                U, lab = _sobol(rng, m, d + 1)
                return mix.sample_u(U), lab
            return mix.sample(rng, m), _rep_labels(m)
        q_logpdf = mix.logpdf
        lo_ok, hi_ok = win["lo_ok"], win["hi_ok"]
        if win["ws"][-1]["cliff"] and stop_incomplete is not None and stop_incomplete["when"](bs, theta_map):
            # grazing guard: a chain that ends inside the grazing zone with mass at its end may have stopped at a valley
            # before a grazing mode (LHS 1140 b). As a profile that reaches the boundary, it does not count as closed,
            # so fit() goes on to the strata.
            hi_ok = False
        if stop_incomplete is not None and not stop_state["done"]:
            stop_state["done"] = True
            if not (lo_ok and hi_ok) and stop_incomplete["when"](bs, theta_map):
                m_ = int(stop_incomplete["n"])
                X1, lab1 = q_sample(m_)
                lp1 = evaluate_t(X1)
                nev += m_
                lq1 = q_logpdf(X1)
                lw1, k1 = psis(lp1 - lq1)
                stop_state["draws"] = (X1, lp1, lq1, lw1, k1, lab1, bs, lb, lo_ok, hi_ok)
                return None
        X, lab = q_sample(n)
        lp = evaluate_t(X)
        nev += n
        lq = q_logpdf(X)
        lw, khat = psis(lp - lq)
        return (bs, lb, lo_ok, hi_ok, q_sample, q_logpdf, evaluate_t, X, lp, lq, lw, khat, lab)

    def stages(out):
        """Stage 1 (draws from the profile proposal) and, if k-hat >= khat_ok, stage 2."""
        nonlocal nev
        bs, lb, end_lo_ok, end_hi_ok, q_prof_sample, q_prof_logpdf, evaluate, X, lp, lq, lw, khat, lab = out
        w = np.exp(lw)
        stage = 1
        _q_final = q_prof_logpdf                 # the density the final draws were drawn from
        comps = [(1.0, q_prof_sample)]           # the final proposal as a mixture (weight, sampler), for top-ups
        if mix_stage and not (khat < khat_ok):
            # stage 2: defensive mixture 0.5 profile proposal + 0.5 multivariate t fitted to the
            # stage-1 weighted samples (covers near-Gaussian posteriors where the
            # Laplace-marginal profile l(b) is distorted by non-Gaussian conditionals)
            m1 = np.sum(w[:, None] * X, axis=0)
            C1 = (w[:, None] * (X - m1)).T @ (X - m1)
            L1 = _chol_floored(C1 * inflate ** 2)
            n1 = n // 2
            (Xa_, la_), (Xb_, lb_) = q_prof_sample(n - n1), _mvt_draw(rng, m1, L1, nu, n1)
            X2 = np.vstack([Xa_, Xb_])
            lab = _cat_labels(lab, la_, lb_)
            lp2 = evaluate(X2)
            nev += n
            # multiple-importance (balance heuristic) over all 2n samples:
            # stage-1 draws from q1, stage-2 from 0.5 q1 + 0.5 qt -> overall mixture 0.75 q1 + 0.25 qt
            Xa = np.vstack([X, X2])
            lpa = np.concatenate([lp, lp2])
            lq1 = q_prof_logpdf(Xa)
            lqt = _mvt_logpdf(Xa, m1, L1, nu)
            lqa = np.logaddexp(np.log(0.75) + lq1, np.log(0.25) + lqt)
            lw, khat = psis(lpa - lqa)
            w = np.exp(lw)
            X, lp, lq = Xa, lpa, lqa
            stage = 2

            def _q_final(Y):
                return np.logaddexp(np.log(0.75) + q_prof_logpdf(Y), np.log(0.25) + _mvt_logpdf(Y, m1, L1, nu))
            comps = [(0.75, q_prof_sample), (0.25, lambda k_, m1=m1, L1=L1: _mvt_draw(rng, m1, L1, nu, k_))]
        if defensive and np.any(np.isfinite(lw)):
            # defensive draws from a broad t around the weighted draws (2 x their sd, beyond the
            # inflation), all draws weighted against the deterministic mixture: a proposal that stops
            # short of part of the posterior (an end of the grid cut off) gets large weights there,
            # which k-hat sees -- otherwise the weights of the draws it does make can look fine
            md = max(int(round(defensive * len(X))), 10 * (d + 1))
            md_mu = w @ X / w.sum()
            Cd = ((w[:, None] * (X - md_mu)).T @ (X - md_mu)) / w.sum()
            Ld = _chol_floored(Cd * (2.0 * inflate) ** 2)
            Xd, ld_ = _mvt_draw(rng, md_mu, Ld, nu, md)
            lab = _cat_labels(lab, ld_)
            lpd = evaluate(Xd)
            nev += md
            na = len(X)
            Xa = np.vstack([X, Xd])
            lpa = np.concatenate([lp, lpd])
            lq_old = np.concatenate([lq, _q_final(Xd)])
            lqa = np.logaddexp(np.log(na / (na + md)) + lq_old, np.log(md / (na + md)) + _mvt_logpdf(Xa, md_mu, Ld, nu))
            lw, khat = psis(lpa - lqa)
            w = np.exp(lw)
            X, lp, lq = Xa, lpa, lqa
            a_ = na / (na + md)
            q_old = _q_final

            def _q_final(Y, q_old=q_old, a_=a_, md_mu=md_mu, Ld=Ld):
                return np.logaddexp(np.log(a_) + q_old(Y), np.log(1.0 - a_) + _mvt_logpdf(Y, md_mu, Ld, nu))
            comps = [(a_ * p_, f_) for p_, f_ in comps] + [(1.0 - a_, lambda k_, md_mu=md_mu, Ld=Ld: _mvt_draw(rng, md_mu, Ld, nu, k_))]
        state.update(X=X, lp=lp, lq=lq, lab=lab, comps=comps, q_final=_q_final, evaluate=evaluate)
        return X, w, lw, khat, stage, bs, lb, end_lo_ok, end_hi_ok, lp - lq

    def stages_learned(out):
        """stages() with learned proposals (_adapt.Learned): the first draws, then rounds until the weights pass.
        None: too few usable draws to learn from."""
        nonlocal nev
        bs, lb, lo_ok, hi_ok, q_sample, q_logpdf, evaluate, X, lp, lq, lw, khat, lab = out
        if not np.any(np.isfinite(lw)):
            return None
        few = 1.0 / np.sum(np.exp(2.0 * lw)) < AD.ESS_LEARN * d
        if few and (box is None or AD.BOX <= 0):
            return None
        L = AD.Learned((X, lp, lq, lab), AD.Profile(*state["prof"]), q_sample, q_logpdf, prof, rest, evaluate, rng, n,
                       khat_ok, nu, inflate, lo_ok and hi_ok,
                       None if mc_view is None else lambda X_: np.column_stack([X_, mc_view(X_)]), box)
        if few:                                  # too few to learn from: first draws over the prior box
            L.scout()
            nev += L.n_eval
            L.n_eval = 0
            if 1.0 / np.sum(L.weights()[0] ** 2) < AD.ESS_LEARN * d:
                return None
        try:
            L.rounds(AD.ROUNDS)
        except BudgetExceeded:                   # the draws so far; the caller's next evaluation raises it again
            pass
        nev += L.n_eval
        L.n_eval = 0
        lw, khat = psis(L.lp - L.lq)
        lo_ok, hi_ok = L.closes(bs, lb, lo_ok, hi_ok, lo_wall, hi_wall if hi_wall is not None else prof_lim)
        state.update(learned=L, X=L.X, lp=L.lp, lq=L.lq, lab=L.lab)
        return L.X, np.exp(lw), lw, khat, 1 + L.n_rounds, bs, lb, lo_ok, hi_ok, L.lp - L.lq

    from . import _adapt as AD
    adapt = bool((proposal == "gn" if learn is None else learn) and AD.ROUNDS > 0 and win is None and rest)
    state = {}                                   # the latest stages(): draws, labels and final proposal
    stop_state = dict(done=False, draws=None)

    def topup_to(tol, max_add, min_ess=None):
        """Draws from the final proposal (the mixture of everything drawn so far, so the weights keep their form)
        until the replicate Monte Carlo error (rms, ``mc_error``) is <= tol and the ESS >= min_ess (None: no
        target), at most max_add; returns the number added."""
        nonlocal nev
        L = state.get("learned")
        if L is not None:
            try:
                added = L.topup(tol, max_add, min_ess)
            finally:
                nev, L.n_eval = nev + L.n_eval, 0
            state.update(X=L.X, lp=L.lp, lq=L.lq, lab=L.lab)
            return added
        added = 0
        for _ in range(8):
            X_, lp_, lq_, lab_ = state["X"], state["lp"], state["lq"], state["lab"]
            lw_, k_ = psis(lp_ - lq_)
            w_ = np.exp(lw_)
            err, _ = mc_error(X_, w_, lab_)
            state["mc_err"] = err
            m_add = min(_topup_size(len(X_), err, tol, 1.0 / np.sum((w_ / w_.sum()) ** 2), min_ess), max_add - added)
            if m_add <= 0:
                break
            cnt = _counts(rng, m_add, [p_ for p_, _ in state["comps"]])
            got = [f_(c_) for (p_, f_), c_ in zip(state["comps"], cnt) if c_ > 0]
            Xn = np.vstack([x_ for x_, _ in got])
            lpn = state["evaluate"](Xn)
            nev += len(Xn)
            added += len(Xn)
            state.update(X=np.vstack([X_, Xn]), lp=np.concatenate([lp_, lpn]), lq=np.concatenate([lq_, state["q_final"](Xn)]),
                         lab=_cat_labels(lab_, *[l_ for _, l_ in got]))
        return added

    def snapshot():
        lw_, k_ = psis(state["lp"] - state["lq"])
        w_ = np.exp(lw_)
        li, lie = log_mean_weight(state["lp"] - state["lq"])
        return dict(theta=state["X"], w=w_, logw=lw_, khat=float(k_), ess=float(1.0 / np.sum(w_ ** 2)), rep=state["lab"],
                    mc_err=mc_error(state["X"], w_, state["lab"]), log_int=li, log_int_err=lie)

    can_refine = refine_tol is not None and len(grid) > 1 and win is None
    n_ref = refine() if (can_refine and not lazy_refine) else 0
    if adapt:
        stop_incomplete = None                   # the learned proposal does not need the grid to close
    first = build()
    if first is None:                            # stop_incomplete: the few draws of an incomplete profile, flagged
        X1, lp1, lq1, lw1, k1, lab1, bs, lb, lo_ok, hi_ok = stop_state["draws"]
        w1 = np.exp(lw1)
        li, lie = log_mean_weight(lp1 - lq1)
        return dict(theta=X1, w=w1, logw=lw1, khat=float(k1), ess=float(1.0 / np.sum(w1 ** 2)), rep=lab1,
                    mc_err=mc_error(X1, w1, lab1), n_topup=0, topup_to=None, n_eval=int(nev), theta_map=theta_map,
                    grid_b=bs, grid_logdens=lb, stage=1, n_grid=len(bs), complete=bool(lo_ok and hi_ok),
                    n_eval_map=int(nev_map), n_refine=0, log_int=li, log_int_err=lie,
                    grid_lpmax=np.array([grid[b][1] for b in bs]), grid_logdet=np.array([grid[b][3] for b in bs]),
                    stopped_incomplete=True)
    got_ = stages_learned(first) if adapt else None
    if adapt and got_ is not None:
        can_refine = False
    X, w, lw, khat, stage, bs, lb, end_lo_ok, end_hi_ok, lraw = stages(first) if got_ is None else got_
    if can_refine and lazy_refine and not (khat < khat_refine):
        # last resort before giving up: refine the grid and sample again (the draws so far are
        # discarded). Most poor stage-1 proposals come from non-Gaussian conditionals, which
        # stage 2 handles and refinement does not; refining whenever stage 1 is poor was tested
        # more expensive.
        n_ref = refine()
        if n_ref:
            X, w, lw, khat, stage, bs, lb, end_lo_ok, end_hi_ok, lraw = stages(build())
    n_top = 0
    if ((_MC["tol"] is not None or _MC["min_ess"] is not None) and _MC["reps"] >= 2 and not _MC["defer"]
            and state.get("lab") is not None):
        n_top = topup_to(_MC["tol"], int(_MC["max_factor"] * n), _MC["min_ess"])
        if n_top:
            sn = snapshot()
            X, w, lw, khat, lraw = sn["theta"], sn["w"], sn["logw"], sn["khat"], state["lp"] - state["lq"]

    def topup_fields(tol, max_add, min_ess=None):
        """For a caller that defers the top-up: run it, then the fields of the result that change."""
        k_ = topup_to(tol, max_add, min_ess)
        out_ = snapshot()
        out_["n_added"] = k_
        return out_
    log_int, log_int_err = log_mean_weight(lraw)
    return dict(theta=X, w=w, logw=lw, khat=float(khat), ess=float(1.0 / np.sum(w ** 2)),
                rep=state.get("lab"), mc_err=mc_error(X, w, state.get("lab")), n_topup=int(n_top),
                topup_to=topup_fields if state.get("lab") is not None else None,
                n_eval=int(nev), theta_map=theta_map, grid_b=bs, grid_logdens=lb, stage=stage,
                n_grid=len(bs), complete=bool(end_lo_ok and end_hi_ok), n_eval_map=int(nev_map),
                n_refine=int(n_ref), log_int=log_int, log_int_err=log_int_err,
                grid_lpmax=np.array([grid[b][1] for b in bs]),
                grid_logdet=np.array([grid[b][3] for b in bs]))
