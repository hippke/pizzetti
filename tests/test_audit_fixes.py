"""Regression tests for the fixes of the 2026-12-24 math audit (see CHANGELOG 0.7.1)."""
import numpy as np
import pytest

from pizzetti import occult
from pizzetti import _orbit, _series


def test_proven_mode_negative_total_flux():
    """A law with negative disk-integrated intensity: proven mode used to return flux 1 marked certified."""
    p = 0.1137
    u = [0.882, 0.983, 0.447, 0.618]
    z = np.linspace(1 - 1.3 * p, 1 + p, 600)
    ref = occult(z, p, u, "nonlinear", limb="quadrature", series_tol=0)
    f, cert = occult(z, p, u, "nonlinear", limb="proven", return_certified=True)
    err = np.abs(f - ref)
    assert np.all(err[cert] <= 1e-9)
    assert err.max() < 1e-8


@pytest.mark.parametrize("MM", [2, 4, 10])
def test_series_bound_needs_odd_order(MM):
    assert _series.bound(0.5, 0.1, 0.75, MM) >= 1e299


def test_series_bound_exponent_range():
    """Theorem 2 extended (lean/Pizzetti/Ext/Series.lean): proven for g = alpha/2 <= 2M + 3 only."""
    M = _series.M
    assert _series.bound(0.5, 0.1, 2 * M + 3 - 0.25, M) < 1.0
    assert _series.bound(0.5, 0.1, 2 * M + 3 + 0.25, M) >= 1e299


@pytest.mark.parametrize("p", [0.1, 0.32])
@pytest.mark.parametrize("dalpha", [2.1e-9, 1e-7, 5e-4])
def test_near_half_integer_exponent(p, dalpha):
    """alpha just off an odd integer: the connection formula used to cancel (3.9e-8 at p = 0.32)."""
    z = np.linspace(1 - p - 0.05, 1 + p - 1e-4, 20000)
    for limb in ("fast", "contact"):
        ref = occult(z, p, [0.6, 3.0 + dalpha], "power2", limb="quadrature")
        f = occult(z, p, [0.6, 3.0 + dalpha], "power2", limb=limb)
        assert np.max(np.abs(f - ref)) < 1e-12


@pytest.mark.parametrize("alpha", [24.37, 40.37, 70.0])
def test_large_exponent_default_mode(alpha):
    """limb="fast" with a large exponent used to use the band rule beyond its tuning (1e14 at 70)."""
    p = 0.29
    z = np.linspace(0, 1 + p, 4001)
    ref = occult(z, p, [0.5, alpha], "power2", limb="quadrature", series_tol=0)
    f = occult(z, p, [0.5, alpha], "power2")
    assert np.max(np.abs(f - ref)) < 2e-9


def test_orbit_continuous_in_small_eccentricity():
    """The circular formula was used below e = 1e-5, a jump of the separation of order a e."""
    t = np.linspace(-0.2, 0.2, 501)
    args = (0.0, 3.0, 10.0, np.radians(88.0))
    d0 = _orbit.rsky(t, *args, 0.0, np.radians(70.0), 1)
    for e in (1e-9, 0.99e-5, 1.01e-5):
        d = _orbit.rsky(t, *args, e, np.radians(70.0), 1)
        assert np.max(np.abs(d - d0)) < 30 * 10.0 * e + 1e-12
    d1 = _orbit.rsky(t, *args, 0.99e-5, np.radians(70.0), 1)
    d2 = _orbit.rsky(t, *args, 1.01e-5, np.radians(70.0), 1)
    assert np.max(np.abs(d2 - d1)) < 30 * 10.0 * 0.02e-5
