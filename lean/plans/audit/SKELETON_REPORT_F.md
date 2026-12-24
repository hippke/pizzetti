# Group F skeleton report (fit paper, `Pizzetti/Fit/`), 2026-12-24

Paper: `/astro/papers/pizzetti_fit/paper.tex`. Code: `/astro/pizzetti/pizzetti/src/pizzetti/`.
Numerical checks: `/tmp/claude-1000/pizlean/archF/check1.py` (Kipping Jacobians, Kish, radial closed
form), `check2.py` (completing the square, Eq. marg/orthant, θ coordinates, Eq. ray),
`check3.py` (T14 and grazing Jacobians), plus sympy checks of the Kish integrals and degree elevation.
All checks pass (errors at round-off or at the accuracy of the reference integrator).

Design choices shared by all files:
* Coefficients live in `EuclideanSpace ℝ (Fin 3)`, matrices act by `Matrix.toEuclideanLin`, the
  Gaussian law is Mathlib's `multivariateGaussian`; its density comes from TauCeti
  (`multivariateGaussian_eq_withDensity`), its linear images from TauCeti
  `map_affine_multivariateGaussian`. The two TauCeti modules were built once for this round.
* `P(θ)` is defined as `(multivariateGaussian ĉ F⁻¹).real cone` (`Defs.coneProb`), i.e. literally the
  paper's "fraction of 𝒩(ĉ, F⁻¹) inside the cone".
* Change-of-variables statements are `lintegral` identities for arbitrary non-negative measurable
  integrands (no integrability side conditions); triangles are open (null-set difference).

## Item 2: Eq. (marg), D, θ coordinates, basis design (Basis, GaussQuad, Marg)

| paper / code | Lean | comparison |
|---|---|---|
| Eq. (square), lines 332-335 | `GaussQuad.chi2_eq_complete_square` | same; hypotheses `W` symmetric, `det F` a unit |
| line 338 "linearly independent ⇒ F PD" | `GaussQuad.fisher_posDef` | same (`W` PD, `A` injective) |
| line 338 Gaussian integral `(2π)^{3/2}|F|^{-1/2}` | `integral_gaussKernel`, `setIntegral_gaussKernel` | stronger: any dimension, and the set version with the Gaussian probability |
| Eq. (marg), lines 340-345 (`∝`) | `Marg.marg_eq` | stronger: exact constant `(2π)^{3/2}` |
| lines 357-361 `P = Pr[δ ≥ 0]`, `δ ~ 𝒩(Dĉ, DF⁻¹Dᵀ)`, `|det D| = 1` | `coneProb_eq_orthant`, `cone_eq_preimage_orthant`, `det_diffD` | same |
| lines 395-397, `_marginal.py:589-682`: θ = (f0,c1,c2), `dc = 6dθ`, `v = -χ²/2 - ½log|G| + log 6` | `det_thetaM`, `setIntegral_theta`, `fisher_theta`, `chi2_theta`, `chat_theta`, `logdet_theta`, `coneProb_theta` (code line 678 `lP`) | same; shows the code's θ-route value equals the c-route value of `marg_loglike_parts` |
| Eq. (fluxsum), Eq. (basis), lines 274-297 | `Basis.basisFlux_zero/one/two`, `diskIntegral_bernBasis` | same, with `λ_e = P_0/π`, `λ_d = P_1/π`, `η_d = (P_0-P_2)/π` from the project's `P_alpha` |
| link to `Defs.transitFlux` | `flux_eq_baseFlux_mul_transitFlux` | `∑ c_k Φ_k = f_0 · transitFlux` (needs `f_0 ≠ 0`, since `transitFlux` normalises) |
| `theta_cols` (`_marginal.py:384-388`), `B = [1-6D0, 2D0-D1, 3D0-D2]` | `basisRow_mul_thetaM`, `thetaCols_eq_deficits`, `thetaCols_out_of_transit` | same (code identified via `terms.py:296-317`: `(lex, ldx, edx) = (λ_e, λ_d, η_d)`) |

Not included: the hybrid blending (Eq. blend) and quadrature accuracy claims (numerical), Cholesky
column scaling, the ridge fallback `1e-9` (`_marginal.py:612-624`).

## Item 3: Kipping prior equivalence (Kipping, Marg)

| paper / code | Lean | comparison |
|---|---|---|
| uniform `q` ⟺ uniform `u`-triangle (line 1110) | `image_kipU`, `lintegral_kipU` | same (`|det| = 1`, checked numerically: det = -1) |
| ratios linear in `u`, density 2 (line 1111; `marginal.py:1621` `+ ln 2`) | `lintegral_uOfRatios` with the code's inverse map (`marginal.py:1237-1238`) | same |
| `d³c = c2² dc2 dr`, `df0 = (f0/c2)dc2`, `w d³c = df0 dr` (lines 1112-1115) | `lintegral_cone_weight` | same (Jacobian `c2³/f0` checked numerically) |
| combined (lines 1108-1116) | `lintegral_kipping_prior` | same, `2 ×` made explicit |
| evidence `(2/Δf0)∫π∫_𝒞 L w` (lines 1036-1040) | `evidence_box` (fixed θ) | **exact only with `f0(c) ∈ [a,b]` in the cone integral**; the paper's `∫_𝒞` is exact only if `L` is negligible outside the baseline box (true in practice) |
| constant `2(2π)^{3/2}` (lines 862-865) | `Marg.direct_integration_constant` | exact for `f0 > 0`; the check script `eq6.py` integrates `f0` over all of `ℝ` (the `f0 < 0` half is the mirror cone `-𝒞`; negligible for real data, not an error of substance) |
| Kish efficiency 84% (lines 1118-1120) | `kish_efficiency`, `integral_ratioTriangle_inv_cube` (= 6/5), `integral_ratioTriangle_cube` (= 107/432) | stronger: exactly `90/107 = 0.84112` |

Not included: the general-`K` weight `w = f0/I(1)^K` (only the quadratic law `K = 3`); "E[w] finite"
of the audit list is implied by `lintegral_kipping_prior` for integrable `L` (not stated separately).

## Item 6: ray integral (Ray)

| paper / code | Lean | comparison |
|---|---|---|
| triangle vertices (0,2),(1,1),(6/5,6/5) (lines 1262-1264) | `Defs.rayTriangle` (cone inequalities at `f0 = 1`), `rayTriangle_vertices` | same |
| `θ = f0(1,v)`, `d³θ = f0² df0 d²v` (line 1265) | `lintegral_thetaCone_polar` | same |
| exponent `ν(f0-f̃)² + Q` | `ray_quadratic`, `rayNu_pos` | same |
| radial closed form (line 1273, `_log_m2` main branch) | `integral_radial`, `integral_radial_scaled` | same |
| Eq. (ray) (lines 1270-1274) | `setIntegral_thetaCone_ray`, `coneProb_eq_ray` | same (checked: 0.744622 vs Genz/MC 0.744617/0.7447) |

Not included: the asymptotic branches of `_log_m2` (`|z| > 8`), whitening/rotation and the
Gauss-Legendre quadrature of `log_cone_integral`.

## Item 9: Jacobians (Jacobians)

| paper / code | Lean | comparison |
|---|---|---|
| `a² = b² + Q/sin²(πT/P)`, `log|da/dT| = log(Qπcos x/(a sin³x P))` (lines 618-621; `_marginal.py:1081-1094`) | `hasDerivAt_aOfT14`, `jacT14_pos`, `image_aOfT14`, `lintegral_T14` | same, plus the support: the map covers exactly `a > 1+p` |
| β = b/(1-p), Jacobian `1-p` (lines 1210-1213; `marginal.py:385`) | `lintegral_nonGraze` (needs `p_max ≤ 1`) | same |
| `(ln λ, v)`, Jacobian `λ ln(p_max/p0)` (lines 1211-1213; `marginal.py:387-390`) | `lintegral_graze`, `log_grazeJac` | same; the determinant is independent of `∂p0/∂λ` (so the kink of `p0` is harmless) — checked numerically |
| partition at γ = 1 (lines 748-760) | `lintegral_transit_split` | needs `0 ≤ p_min`, `p_max ≤ 1` (otherwise the strata do not tile `0 ≤ b < 1+p`); the code has `r_lo > 0` and rejects `b < 0` |

Fine point (audit "Jacobian support a ≥ 1+p"): sampling `T14` cannot reach prior mass at
`a ≤ 1+p`; this is visible in `image_aOfT14`. Eccentric conjunction factor `g` set to 1 (circular).

## Item 11: Bernstein cone and endpoint criterion (Cone)

| paper | Lean | comparison |
|---|---|---|
| basis properties (i), (ii), (iv) (lines 238-240) | `bernBasis_nonneg`, `bernBasis_sum`, `integral_bernBasis` | same ((iii) "peaks" omitted) |
| Eq. (bern), Eq. (slope) | `bernI_quadratic`, `hasDerivAt_bernI` | same |
| physical ⟺ `0 ≤ c0 ≤ c1 ≤ c2` (lines 255-257) | `physical_iff_cone` (I ≥ 0), `physical_strict_iff` (I > 0 ⟺ c0 > 0) | the paper's condition (A) is strict (`I > 0`) but its cone is closed; Lean states both versions |
| Kipping triangle (lines 262-264) | `cone_iff_kipping` | same |
| cone property (lines 258-260) | `cone_add_smul` | same |
| Eq. (endpoint) (lines 463-470) | `endpoint_criterion` (slope monotone or antitone) | same |
| square-root law (lines 489-496) | `sqrtLaw_sq_eq_bernI`, `sqrtLaw_physical_iff` (slope in μ on `(0,1]`) | same (Kipping's conditions, closed form) |
| log law (lines 497-500) | `hasDerivAt_logLaw`, `logLaw_physical_iff` | limit form: slope required on `(0,1]` since `dI/dμ → ±∞` at 0; result `0 ≤ u2 ≤ u1 ≤ 1` confirmed |

## Item 13: importance sampling (Sampling)

`integral_is_weight` (unbiasedness, support condition), `integral_is_weight_one` (evidence),
`balance_heuristic_unbiased` (deterministic mixture with counts `n_j`, as `_sampling.py:420`),
`defensive_mixture` (support + weight bound), `stratified_sum` (stratum means add to the total),
`stratum_shares`. Stated as expectations under the proposal law `μ.withDensity g` (no i.i.d. layer,
per the brief). Not included: PSIS, the `k̂` diagnostic, RQMC variance claims.

## Item 15 (low priority)

Included (cheap): the nested inner cone of the nonlinear law — `Cone.bernsteinPoly_nonneg`,
`bernsteinPoly_derivative_nonneg` (ordered degree-N coefficients ⇒ positive and monotone),
`bernsteinPoly_elevate`, `elevate_ordered` (nesting in N by degree elevation).
Left out: the Genz sequential-conditioning identity (Eq. genz): it needs three nested
inverse-CDF substitutions and conditional Gaussian densities, a package of its own, and it is only
the fallback estimator blended into the ray integral; the completeness numbers `κ_N` (Monte Carlo).

## Errors found

No mathematical error in the paper or the code. Imprecisions (all minor, wording-level):
1. Evidence formula (lines 1036-1040) and the `2(2π)^{3/2}` check (lines 862-865, `eq6.py`): exact
   only with the baseline box / `f0 > 0` restriction (see item 3 table).
2. Lines 255-257 call the conditions "strictly equivalent" to the closed ordering `0 ≤ c0`, while
   condition (A) is `I > 0` (gives `c0 > 0`); closed vs open cone, null difference.
3. The `T14` coordinates only cover `a > 1+p` (known audit fine point).
4. Eq. (endpoint) as written needs the slope at `μ = 0`, which is infinite for the log and
   square-root laws (in `μ`); the limit form used in Lean is what the paper's conclusions need.
