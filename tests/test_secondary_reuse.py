"""Regression tests for reusing secondary eclipse models."""
import numpy as np

import pizzetti


def test_secondary_stays_centered_when_orbit_changes():
    p = pizzetti.TransitParams()
    p.t0, p.per, p.rp, p.a, p.inc = 0.0, 3.0, 0.1, 15.0, 90.0
    p.ecc, p.w = 0.0, 90.0
    p.u, p.limb_dark = [], "uniform"
    p.fp, p.t_secondary = 0.001, 1.5
    times = p.t_secondary + np.linspace(-0.1, 0.1, 101)
    model = pizzetti.TransitModel(p, times, transittype="secondary")

    for p.per, p.ecc, p.w in [(4.0, 0.0, 90.0), (4.0, 0.2, 90.0), (4.0, 0.2, 45.0)]:
        reused = model.light_curve(p)
        fresh = pizzetti.TransitModel(p, times, transittype="secondary")
        np.testing.assert_allclose(reused, fresh.light_curve(p), rtol=0, atol=1e-14)
        np.testing.assert_allclose(reused[50], 1.0)
