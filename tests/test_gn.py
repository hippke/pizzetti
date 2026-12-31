"""fit(proposal="gn"): the b profile built by Gauss-Newton steps on the design matrices (_gn.py) and the proposal learned
from its draws (_adapt.py)."""
import json
import math

import numpy as np
import pytest

import pizzetti
from pizzetti import _adapt, _gn, marginal


def _model(b=0.35, rp=0.1, ecc=0.0, k=1, sigma=5e-4, seed=1, free=("t0", "rp", "a", "b"), log_prior=None, law="quadratic"):
    p = pizzetti.TransitParams()
    p.t0, p.per, p.rp, p.a, p.ecc, p.w = 0.0, 3.5, rp, 9.0, ecc, 40.0
    p.inc = math.degrees(math.acos(b / p.a))
    p.limb_dark, p.u = "quadratic", [0.4, 0.25]
    t = np.arange(-0.15, 0.15, 2.0 / 1440 if k == 1 else 10.0 / 1440)
    t = np.concatenate([t + 3.5 * i for i in range(3)])
    kw = dict(supersample_factor=k, exp_time=10.0 / 1440 if k > 1 else 0.0)
    y = pizzetti.TransitModel(p, t, **kw).light_curve(p) + sigma * np.random.default_rng(seed).standard_normal(len(t))
    p.limb_dark = law
    return pizzetti.MarginalTransitModel(p, t, y, sigma, free=free, bounds={"t0": (-0.05, 0.05), "rp": (1e-4, 0.5)},
                                         offsets="midpoint", log_prior=log_prior, **kw)


def _expand(m, T=None, flat=False):
    g = _gn.Target(m, T, flat)
    x = m._start_internal()
    z = x if T is None else T.to_u(x)[0]
    h = 0.3 * m._default_scales(x)
    n = len(z)
    f, f0, h = g.expand(z, h, lambda Z: Z, np.full(n, -np.inf), np.full(n, np.inf))
    return g, f, f0, np.vstack([z, z + np.diag(h)])


@pytest.mark.parametrize("kw", [{}, dict(k=5), dict(ecc=0.3), dict(b=0.95), dict(sigma=2e-2), dict(free=("t0", "per", "rp", "a", "b")),
                                dict(log_prior=lambda d: -0.5 * ((d["a"] - 9.0) / 0.2) ** 2)])
def test_local_model_is_exact_at_the_stencil(kw):
    m = _model(**kw)
    g, f, f0, Z = _expand(m)
    ref = m.log_prob_internal(Z)
    assert np.all(np.isfinite(ref))
    np.testing.assert_allclose(f(Z, _gn._FINE), ref, rtol=0, atol=1e-7)
    np.testing.assert_allclose(f(Z), ref, rtol=0, atol=0.02)          # its coarse quadrature
    assert g.n == m.ndim + 1 and abs(f0 - ref[0]) < 1e-7


def test_local_model_in_other_coordinates_and_without_the_cone():
    m = _model(sigma=5e-3)
    for T in (marginal._StratumCoords(m, "beta"), marginal._BoundedCoords(m), marginal._BoundedCoords(m, graze=True)):
        _, f, _, Z = _expand(m, T)
        np.testing.assert_allclose(f(Z, _gn._FINE), T.log_prob(Z), rtol=0, atol=1e-7)
    _, f, _, Z = _expand(m, flat=True)
    lp, lP = m.log_prob_internal(Z, parts=True)
    np.testing.assert_allclose(f(Z, _gn._FINE), lp - lP, rtol=0, atol=1e-7)


def test_work_arrays_are_clean_after_a_stencil():
    m = _model()
    a = _expand(m)[1](_expand(m)[3])
    np.testing.assert_array_equal(a, _expand(m)[1](_expand(m)[3]))
    assert not m._gnws[0].any() and not m._gnws[1].any()


@pytest.mark.parametrize("kw", [{}, dict(b=0.0), dict(b=0.7, k=5), dict(ecc=0.3)])
def test_fit_agrees_with_the_profile_and_is_cheaper(kw):
    m = _model(**kw)
    r0, r1 = m.fit(method="is", seed=1, proposal="profile"), m.fit(method="is", seed=1)          # "gn": the default
    d0, d1 = r0.diagnostics, r1.diagnostics
    assert d1["is_ok"] and d1["proposal"] == "gn" and d1["gn"]["n_fit"] > 0
    assert d1["n_eval"] == m.n_eval                         # every evaluation is counted
    b0, b1 = (d["first"]["n_eval"] - d["first"]["n_draws"] for d in (d0, d1))
    assert b1 < 0.5 * b0 and d1["n_eval"] < d0["n_eval"]
    if d0["is_ok"]:
        assert abs(d1["log_int"] - d0["log_int"]) < 0.1
        w0, w1 = r0.weights / r0.weights.sum(), r1.weights / r1.weights.sum()
        for q in ("rp", "b", "a"):
            j = list(r0.labels).index(q)
            x0, x1 = r0.weighted_samples[:, j], r1.weighted_samples[:, j]
            mu = w0 @ x0
            assert abs(w1 @ x1 - mu) < 0.15 * math.sqrt(w0 @ (x0 - mu) ** 2)


@pytest.mark.parametrize("case, graze", [("b035", False), ("b100", True), ("b100lo", True)])
def test_evidence_and_grazing_mass_against_nested_sampling(case, graze):
    """One learned proposal on both sides of the grazing boundary, against the nested-sampling runs of test_strata."""
    from _evidence_refs import F_HI, F_LO, PATH, build
    with open(PATH) as f:
        runs = [q for q in json.load(f)["runs"] if q["case"] == case and q["mode"] == "ns_marg"]
    m, _ = build(case)
    r = m.profile_is(n=4000, rng=np.random.default_rng(1), proposal="gn")
    assert r["is_ok"] and r["n_eval"] < 25_000
    assert abs(r["lnz"] - math.log(F_HI - F_LO) - np.mean([q["lnz"] for q in runs])) < 0.35
    if graze:
        d = m.fit(method="is", seed=1, proposal="gn").diagnostics
        assert abs(d["grazing_mass"] - np.mean([q["grazing"] for q in runs])) < 0.03


def test_models_without_the_fast_likelihood_learn_from_scalar_fits():
    for kw in (dict(law="linear"), dict(law="squareroot")):
        m = _model(**kw)
        a, b = (m.fit(method="is", seed=1, proposal=q) for q in ("profile", "gn"))
        assert b.diagnostics["is_ok"] and b.diagnostics["gn"] is None and b.diagnostics["n_eval"] == m.n_eval
        assert abs(a.diagnostics["log_int"] - b.diagnostics["log_int"]) < 0.05


def test_budget_binds():
    m = _model(b=0.95)
    with pytest.warns(UserWarning, match="budget"):
        d = m.fit(method="is", seed=1, proposal="gn", max_evals=2500).diagnostics
    assert d["budget_exceeded"] and not d["is_ok"] and d["n_eval"] <= 2500


def _profile3():
    bs = np.linspace(0.0, 1.0, 12)
    pb = np.exp(-3.0 * (bs - 0.4) ** 2)
    C = np.array([[1.0, 0.3, 0.0], [0.3, 1.0, 0.2], [0.0, 0.2, 1.0]])
    pb /= np.sum(0.5 * (pb[1:] + pb[:-1]) * np.diff(bs))
    return _adapt.Profile(bs, pb, np.column_stack([bs, bs ** 2, 0.0 * bs]), np.repeat(C[None], 12, axis=0))


def test_learned_map_is_a_normalised_density_and_follows_a_skewed_target():
    """Draws whose conditionals are skewed upwards at large b and downwards at small b: the map's density integrates to
    one, its draws have that density, and it fits the draws far better than the profile does."""
    rng = np.random.default_rng(1)
    P = _profile3()

    def target(n):
        b = rng.random(n)
        return b, rng.gamma(2.0, 1.0, (n, 3)) * np.where(b > 0.5, 1.0, -1.0)[:, None]
    b, x = target(4000)
    w = np.full(4000, 1.0 / 4000)
    mp = _adapt.fit_map(P, b, x, w, np.ones(4000))
    n = 200_000
    Y = rng.standard_t(3, (n, 3)) * 3.0
    from scipy.stats import t as student
    f = np.exp(mp.logpdf(rng.random(n), Y) - np.sum(student.logpdf(Y / 3.0, 3) - np.log(3.0), axis=1))
    assert abs(f.mean() - 1.0) < 4.0 * f.std() / math.sqrt(n)
    bs, xs = mp.sample(np.clip(rng.random((n, 4)), 1e-12, 1.0 - 1e-12))
    g = np.exp(np.sum(student.logpdf(xs / 3.0, 3) - np.log(3.0), axis=1) - mp.logpdf(bs, xs))       # E_q[g / q] = 1
    assert abs(g.mean() - 1.0) < 5.0 * g.std() / math.sqrt(n)
    bt, xt = target(4000)
    plain = _adapt.Map(P, P.pb0, [(0 * a, 0 * c, 0 * h) for a, c, h in mp.coef], 0 * mp.za, 0 * mp.zb + 1.0)
    assert np.mean(mp.logpdf(bt, xt)) > np.mean(plain.logpdf(bt, xt)) + 0.5


def test_box_component_is_a_normalised_density():
    from pizzetti.marginal import _BoundedCoords
    t = np.concatenate([np.arange(-0.13, 0.13, 2 / 1440) + i * 3.5 for i in range(3)])
    p = pizzetti.TransitParams()
    p.t0, p.per, p.rp, p.a, p.inc, p.ecc, p.w, p.limb_dark, p.u = 0.0, 3.5, 0.1, 9.0, 88.0, 0.0, 90.0, "quadratic", [0.4, 0.25]
    m = pizzetti.MarginalTransitModel(p, t, np.ones_like(t), 1e-3, free=("t0", "per", "rp", "a", "b"),
                                      bounds={"t0": (-0.05, 0.05), "rp": (1e-4, 0.5), "a": (1.5, 30.0)})     # per: one-sided
    rng = np.random.default_rng(0)
    c, s = np.array([0.0, 3.5, 0.2, 0.09, 0.5]), np.array([0.01, 0.01, 0.05, 0.01, 0.1])
    X = c + s * rng.standard_normal((500, 5))
    B = _adapt.Box(_BoundedCoords(m, graze=True, logit_beta=True), X, np.full(500, 1.0 / 500))
    assert list(B.flat) == [True, False, True, True, True]
    Y = B.sample(rng.random((400_000, 5)))
    f = np.exp(np.sum(-0.5 * ((Y - c) / s) ** 2 - np.log(s) - 0.5 * np.log(2 * np.pi), axis=1) - B.logpdf(Y))
    assert abs(f.mean() - 1.0) < 4.0 * f.std() / math.sqrt(len(f)) and f.std() / math.sqrt(len(f)) < 0.1


def test_even_weights():
    from pizzetti._sampling import even_weights
    w = np.ones(1000)
    assert even_weights(w) and even_weights(w / 1000)
    w[0] = 20.0
    assert not even_weights(w)                             # one draw far above the mean
    assert not even_weights(np.r_[np.ones(300), np.zeros(700)])
    assert not even_weights(np.zeros(10))


def test_pooled_runs():
    m = _model()
    a, b = m.fit(method="is", seed=1, proposal="gn"), m.fit(method="is", seed=2, proposal="gn")
    r, d = m._pool(a, b, np.random.default_rng(0))
    assert len(r.weights) == len(a.weights) + len(b.weights) and abs(r.weights.sum() - 1.0) < 1e-12
    e = lambda q: q.weights / q.weights.sum() @ q.weighted_samples                    # noqa: E731
    lo, hi = np.minimum(e(a), e(b)), np.maximum(e(a), e(b))
    assert np.all((e(r) >= lo - 1e-12) & (e(r) <= hi + 1e-12))
    assert d["mc_err"] < max(a.diagnostics["mc_err"], b.diagnostics["mc_err"]) and d["pooled"]


@pytest.mark.parametrize("b, b_start", [(0.8, 0.2), (0.3, 0.95), (1.02, 0.5)])
def test_the_maximum_is_found_from_the_wrong_side_of_the_ridge(b, b_start):
    """High signal to noise: a grazing and a non-grazing maximum with a deep valley between, the start at the wrong b."""
    m = _model(b=b, sigma=5e-5)
    truth = m._start_internal()
    x, jb = truth.copy(), m.free.index("b")
    x[jb] = b_start
    x[m.free.index("t0")] += 0.004
    g = _gn.Target(m)
    th, lp, _, ok = g.find_map(x, m._default_scales(x), jb, 1e-9, None, True)
    assert ok and lp > m.log_prob_internal(truth)[0] - 0.5 and g.n < 600
    assert abs(m.log_prob_internal(th)[0] - lp) < 0.5
