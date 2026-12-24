# Group F packages (fit paper), namespace `Pizzetti.Fit`, directory `Pizzetti/Fit/`

Shared definitions: `Pizzetti/Fit/Defs.lean` (frozen, no theorems, no sorry). Skeleton copies of all
files are in `/astro/pizzetti/lean_audit/skeleton/Pizzetti/Fit/`. All files compile; the only warnings
are `declaration uses sorry`. Oleans of every Fit module (and of the TauCeti modules
`Probability.Distributions.Gaussian.{Density,Affine}`, built once for this round) exist, so workers
can start at once. Packages that import other packages may use their sorried statements.

Total: 8 packages, 83 sorries.

| file | audit items | sorries | difficulty | depends on | first model | worker brief |
|---|---|---|---|---|---|---|
| `Cone.lean` | 11, 15 (inner cone) | 19 | medium (most easy) | Defs | haiku | Bernstein quadratic: basis facts, Eq. (slope), physical ⟺ `0 ≤ c0 ≤ c1 ≤ c2`, Kipping triangle, general endpoint criterion, square-root and log laws (slopes on `(0,1]`). Last four: degree-`N` Bernstein (Mathlib `bernsteinPolynomial`) positivity/monotonicity and degree elevation. |
| `Basis.lean` | 2 (basis columns) | 9 | medium | Defs, `Pizzetti.Interior.Polar` | haiku | Basis light curves `Φ_k = π⁻¹∫_visible B_k(μ)` in terms of `P_alpha` (Eq. basis), disk integrals `(1/6,1/3,1/2)` via `integral_stellarDisk_rpow`, `∑ c_k Φ_k = f_0 · transitFlux`, code's θ-design columns `= row · thetaM`. Mostly `integral_diff` + algebra. |
| `GaussQuad.lean` | 2 (Gaussian integral) | 7 | medium-hard | Defs, TauCeti Gaussian Density/Affine | sonnet | Completing the square for `χ²` (inner products with `toEuclideanLin`, transpose moves), Fisher PosDef, Gaussian set integral from TauCeti `multivariateGaussian_eq_withDensity` (with `S = F⁻¹`), linear change of variables `|det B|`, Gaussian pushforward (`map_affine_multivariateGaussian`). |
| `Marg.lean` | 2 (Eq. marg, D, θ-coords), 3 (constant 2(2π)^{3/2}) | 15 | medium | GaussQuad, Kipping | haiku (sonnet for `direct_integration_constant`, `coneProb_theta`) | Eq. (marg) with exact constant, `P` as Gaussian orthant probability (`|det D| = 1`), θ coordinates (`det M = 6`, `log 6` identity, `χ²` and `ĉ` transform), code's `log P` in θ, direct-integration constant. Mostly assembling upstream lemmas. |
| `Kipping.lean` | 3 | 11 | hard | Defs | sonnet | App. A: `(q1,q2) ↦ (u1,u2)` (|Jacobian| = 1), `u ↦ ratios` (factor 2), the cone volume element `w d³c = df_0 dr` (3-D nonlinear change of variables, the hard one), combined prior identity, box-prior evidence, Kish efficiency `90/107` (two explicit triangle integrals). |
| `Ray.lean` | 6 | 8 | hard | Marg | sonnet | Radial closed form `∫_0^∞ x² e^{-(x-ζ)²/2} = √(2π)(1+ζ²)Ψ(ζ) + ζe^{-ζ²/2}` (FTC on `Ioi`), scaled form, ray completing-the-square, polar change of variables `θ = f(1,v)`, `d³θ = f² df d²v` (hard), assembly to Eq. (ray). |
| `Jacobians.lean` | 9 | 8 | hard | Defs | sonnet | `T14` reparametrisation: derivative, positivity, image `(1+p, ∞)`, 1-D change of variables; strata: partition at `b = 1-p`, `β` map (Jacobian `1-p`), grazing `(ln λ, v)` map (Jacobian `λ ln(p_max/p_0)`, two 1-D substitutions + Tonelli, hard), code log-Jacobian. |
| `Sampling.lean` | 13 | 6 | easy | none (Mathlib only) | haiku | Importance-sampling identities under `μ.withDensity g`: raw-weight unbiasedness, evidence, balance heuristic (deterministic mixture), defensive mixture bound, stratified sum, stratum shares. `integral_withDensity_eq_integral_smul` + pointwise algebra. |

Suggested order: Sampling, Cone, Basis, GaussQuad, Jacobians, Kipping, Marg, Ray (all can run in
parallel; Marg and Ray only consume upstream statements).

Hard-sorry hotspots (if a worker stalls, split these off): `Kipping.lintegral_cone_weight`,
`Ray.lintegral_thetaCone_polar`, `Jacobians.lintegral_graze`, `GaussQuad.chi2_eq_complete_square`
(inner-product bookkeeping), `Cone.bernsteinPoly_elevate`.
