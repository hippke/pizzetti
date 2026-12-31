"""Gaussian windows along b (``proposal="windows"`` of ``profile_is`` and ``fit()``, ``_windows.py``)."""
import math

import numpy as np
import pytest

import pizzetti

pytest.importorskip("scipy")
_trapz = getattr(np, "trapezoid", None) or np.trapz       # numpy < 2


def _truncated_curved(X):
    """x | b ~ N(4 b^2, 0.05^2), b ~ N(0.3, 0.2) on b >= 0 (as test_profile_is_lazy_refinement)."""
    X = np.atleast_2d(X)
    b, x = X[:, 1], X[:, 0]
    out = -0.5 * ((b - 0.3) / 0.2) ** 2 - 0.5 * ((x - 4 * b ** 2) / 0.05) ** 2
    return np.where(b >= 0, out, -np.inf)


def test_windows_curved_conditional():
    """Folded windows (wall at b = 0) on a curved conditional mean: the truncated-normal mean of b, E[x] = 4 E[b^2],
    and the integral sqrt(2 pi) 0.2 x sqrt(2 pi) 0.05 x P(b >= 0)."""
    from scipy.stats import norm
    from pizzetti._sampling import profile_is
    th0, sc = np.array([0.4, 0.3]), np.array([0.05, 0.2])
    r = profile_is(_truncated_curved, th0, sc, prof=1, n=4000, rng=np.random.default_rng(1), proposal="windows")
    assert r["complete"] and r["khat"] < 0.5 and r["n_grid"] >= 10
    mb = np.sum(r["w"] * r["theta"][:, 1])
    mx = np.sum(r["w"] * r["theta"][:, 0])
    assert abs(mb - 0.32776) < 0.01
    assert abs(mx - 4 * np.sum(r["w"] * r["theta"][:, 1] ** 2)) < 0.01
    lz = math.log(2 * math.pi * 0.2 * 0.05 * norm.cdf(0.3 / 0.2))
    assert abs(r["log_int"] - lz) < 4 * r["log_int_err"] + 0.01


def test_windows_correlated_gaussian_no_fold():
    """No wall: a correlated 3-d Gaussian, b the middle coordinate. Mean, covariance and integral."""
    from pizzetti._sampling import profile_is
    mu = np.array([1.0, 0.5, -2.0])
    C = np.array([[0.04, 0.012, 0.0], [0.012, 0.01, -0.004], [0.0, -0.004, 0.09]])
    P = np.linalg.inv(C)

    def logp(X):
        D = np.atleast_2d(X) - mu
        return -0.5 * np.einsum("ni,ij,nj->n", D, P, D)
    r = profile_is(logp, mu + 0.05, np.sqrt(np.diag(C)), prof=1, n=4000, rng=np.random.default_rng(2), lo_wall=None,
                   proposal="windows")
    assert r["complete"] and r["khat"] < 0.5
    w, X = r["w"], r["theta"]
    m = w @ X
    S = (w[:, None] * (X - m)).T @ (X - m)
    assert np.all(np.abs(m - mu) < 0.05 * np.sqrt(np.diag(C)))
    assert np.all(np.abs(np.sqrt(np.diag(S)) / np.sqrt(np.diag(C)) - 1) < 0.05)
    lz = 0.5 * np.linalg.slogdet(2 * np.pi * C)[1]
    assert abs(r["log_int"] - lz) < 4 * r["log_int_err"] + 0.005


@pytest.mark.parametrize("fold", [False, True])
def test_mixture_density_normalised(fold):
    """The mixture density (two-piece widths along one coordinate, folded or not) integrates to 1 and is the density
    of its QMC and pseudo-random draws (histogram of b against the marginal of logpdf)."""
    from pizzetti._windows import Mixture
    from pizzetti._sampling import _sobol
    rng = np.random.default_rng(3)
    ws = []
    for k, c in enumerate([0.05, 0.15, 0.25]):
        A = rng.standard_normal((2, 2)) * 0.05
        ws.append(dict(c=c, s=0.1, mu=np.array([c + 0.01, 1.0 + k]), cov=A @ A.T + np.diag([0.01, 0.04]),
                       logz=-0.3 * k, lbeta=0.0, r_hi_l=[1.6 - 0.2 * k], r_lo_l=[0.8 + 0.1 * k]))
    mix = Mixture(ws, prof=0, nu=5.0, fold=fold, skew_coord=1)
    assert mix.ja == [1]
    b = np.linspace(-1.5, 1.5, 1201)
    x = np.linspace(-12, 16, 1401)
    B, Xg = np.meshgrid(b, x, indexing="ij")
    dens = np.exp(mix.logpdf(np.column_stack([B.ravel(), Xg.ravel()]))).reshape(B.shape)
    total = _trapz(_trapz(dens, x, axis=1), b)
    assert abs(total - 1) < 0.01                   # Student-t tails beyond the grid
    marg = _trapz(dens, x, axis=1)
    U, _ = _sobol(rng, 2 ** 14, 3)
    for draws in (mix.sample_u(U), mix.sample(rng, 2 ** 14)):
        if fold:
            assert np.all(draws[:, 0] >= 0)
        h, edges = np.histogram(draws[:, 0], bins=np.linspace(-0.4, 0.6, 21), density=False)
        h = h / len(draws) / np.diff(edges)
        mid = 0.5 * (edges[1:] + edges[:-1])
        assert np.max(np.abs(h - np.interp(mid, b, marg))) < 0.08 * marg.max()
        # the two-piece coordinate: its median against the density's
        cdf = np.cumsum(_trapz(dens, b, axis=0))
        med = np.interp(0.5, cdf / cdf[-1], x)
        assert abs(np.median(draws[:, 1]) - med) < 0.05


def test_fit_windows_matches_profile():
    """fit(proposal="windows") on a simulated light curve: the posterior agrees with the profile's."""
    from test_marginal import data
    t, y, p = data(sigma=200e-6)
    m = pizzetti.MarginalTransitModel(p, t, y, 200e-6)
    rp_ = m.fit(seed=3, proposal="profile")
    rw = m.fit(seed=3, proposal="windows")
    assert rp_.diagnostics["proposal"] == "profile" and rw.diagnostics["proposal"] == "windows"
    assert rw.diagnostics["is_ok"] and rw.diagnostics["method"] == "profile-IS"
    for name in ("t0", "rp", "a", "b"):
        j = rw.labels.index(name)
        sd = np.std(rp_.samples[:, j])
        qp = np.percentile(rp_.samples[:, j], [2.5, 16, 50, 84, 97.5])
        qw = np.percentile(rw.samples[:, j], [2.5, 16, 50, 84, 97.5])
        assert np.max(np.abs(qw - qp)) < 0.1 * sd, name


def test_fit_windows_grazing():
    """A grazing transit with windows: the chain reaches the grazing boundary, so the strata follow (as for the
    profile), and b is recovered."""
    b_true = 0.95
    t = np.linspace(-0.12, 0.12, 2000)
    p = pizzetti.TransitParams()
    p.t0, p.per, p.rp, p.a = 0.0, 3.0, 0.1, 9.0
    p.inc = math.degrees(math.acos(b_true / 9.0))
    p.ecc, p.w, p.limb_dark, p.u = 0.0, 90.0, "quadratic", [0.4, 0.25]
    y = pizzetti.TransitModel(p, t).light_curve(p) + 3e-4 * np.random.default_rng(0).standard_normal(t.size)
    m = pizzetti.MarginalTransitModel(p, t, y, 3e-4, free=("t0", "rp", "a", "b"), bounds={"rp": (0.0, 0.3)})
    r = m.fit(method="is", seed=0, n=4000, proposal="windows")
    b = r.samples[:, r.labels.index("b")]
    assert np.all(np.isfinite(r.samples))
    assert np.percentile(b, 0.5) < b_true < np.percentile(b, 99.5)
    assert r.diagnostics["complete"] and r.diagnostics["stratified"] is True


def test_proposal_argument_checked():
    from test_marginal import data
    from pizzetti._sampling import profile_is
    t, y, p = data(sigma=200e-6)
    m = pizzetti.MarginalTransitModel(p, t, y, 200e-6)
    with pytest.raises(ValueError):
        m.fit(seed=0, proposal="window")
    with pytest.raises(ValueError):
        profile_is(_truncated_curved, np.array([0.4, 0.3]), np.array([0.05, 0.2]), prof=1, proposal="grid")
