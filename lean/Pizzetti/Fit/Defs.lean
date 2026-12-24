import Pizzetti.Defs
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Shared definitions for the fit paper (group F of the 2026-12-24 audit round)

Fit paper: `/astro/papers/pizzetti_fit/paper.tex` (Hippke, Heller et al., "Analytic
marginalisation of limb darkening ..."). Code: `/astro/pizzetti/pizzetti/src/pizzetti/`.

All objects are transcribed concretely from the paper or the code (the line numbers below refer
to these files as of 2026-12-24). This file is frozen: it contains definitions only, no theorems.

* Sect. 3.2 (`sec:cone`, lines 227-257): Bernstein basis, Eq. (`bern`), Eq. (`slope`),
  cone Eq. (`cone`), baseline `f_0 = c·(1/6, 1/3, 1/2)` (line 300).
* Sect. 3.3-3.4 (lines 260-406): design matrix, chi^2, Fisher matrix `F = Aᵀ Σ⁻¹ A`,
  `ĉ = F⁻¹ Aᵀ Σ⁻¹ y` (lines 328-331), difference matrix `D` (lines 352-354), the cone
  probability `P(θ)` (lines 346-361). Coordinates `(f_0, c_1, c_2)` (lines 395-397,
  code `_marginal.py:380-389, 589-682`).
* Eq. (`weight`) (line 318): `w(c) = f_0 / c_2^3`.
* App. D, Eq. (`ray`) (lines 1254-1276): `Ψ`, the radial closed form, the triangle `𝒯`.
-/

noncomputable section

open MeasureTheory Real ProbabilityTheory
open scoped RealInnerProductSpace

namespace Pizzetti.Fit

/-! ### Bernstein form of the quadratic law (Sect. 3.2) -/

/-- The three second-degree Bernstein basis polynomials `B_0 = (1-μ)²`, `B_1 = 2μ(1-μ)`,
`B_2 = μ²` (paper line 239). -/
def bernBasis (k : Fin 3) (μ : ℝ) : ℝ :=
  ![(1 - μ) ^ 2, 2 * μ * (1 - μ), μ ^ 2] k

/-- The quadratic intensity profile in Bernstein form, Eq. (`bern`) (line 244):
`I(μ) = c_0 (1-μ)² + c_1 2μ(1-μ) + c_2 μ²`. -/
def bernI (c0 c1 c2 μ : ℝ) : ℝ :=
  c0 * (1 - μ) ^ 2 + c1 * (2 * μ * (1 - μ)) + c2 * μ ^ 2

/-- The unocculted flux (baseline) `f_0 = c_0/6 + c_1/3 + c_2/2` (line 300, Eq. `weight`). -/
def baseFlux (c0 c1 c2 : ℝ) : ℝ :=
  c0 / 6 + c1 / 3 + c2 / 2

/-- The physical cone `𝒞 = {c : 0 ≤ c_0 ≤ c_1 ≤ c_2}`, Eq. (`cone`) (line 257). -/
def cone : Set (EuclideanSpace ℝ (Fin 3)) :=
  {c | 0 ≤ c 0 ∧ c 0 ≤ c 1 ∧ c 1 ≤ c 2}

/-- The closed positive orthant `δ ≥ 0` of `ℝ³` (line 357). -/
def orthant : Set (EuclideanSpace ℝ (Fin 3)) :=
  {d | ∀ i, 0 ≤ d i}

/-- The difference matrix `D` with `δ = D c = (c_0, c_1 - c_0, c_2 - c_1)` (lines 350-354). -/
def diffD : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; -1, 1, 0; 0, -1, 1]

/-- The change of coordinates `c = M θ` from `θ = (f_0, c_1, c_2)` to `c`:
`c_0 = 6 f_0 - 2 c_1 - 3 c_2` (lines 395-397; code `_marginal.py:654-656`,
`Mi = [[6, -2, -3], [0, 1, 0], [0, 0, 1]]`). -/
def thetaM : Matrix (Fin 3) (Fin 3) ℝ :=
  !![6, -2, -3; 0, 1, 0; 0, 0, 1]

/-- The physical cone in the coordinates `θ = (f_0, c_1, c_2)`: `M θ ∈ 𝒞`. -/
def thetaCone : Set (EuclideanSpace ℝ (Fin 3)) :=
  {θ | 0 ≤ 6 * θ 0 - 2 * θ 1 - 3 * θ 2 ∧ 6 * θ 0 - 2 * θ 1 - 3 * θ 2 ≤ θ 1 ∧ θ 1 ≤ θ 2}

/-! ### Linear least squares (Sect. 3.4) -/

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The misfit `χ²(c) = (y - A c)ᵀ W (y - A c)` with `W = Σ⁻¹` (lines 328-336). -/
def chi2 (W : Matrix N N ℝ) (A : Matrix N (Fin 3) ℝ) (y : EuclideanSpace ℝ N)
    (c : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪y - A.toEuclideanLin c, W.toEuclideanLin (y - A.toEuclideanLin c)⟫

/-- The Fisher information matrix `F = Aᵀ Σ⁻¹ A` (line 329), written with `W = Σ⁻¹`. -/
def fisher (W : Matrix N N ℝ) (A : Matrix N (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  A.transpose * W * A

/-- The unconstrained least-squares solution `ĉ = F⁻¹ Aᵀ Σ⁻¹ y` (line 330). -/
def chat (W : Matrix N N ℝ) (A : Matrix N (Fin 3) ℝ) (y : EuclideanSpace ℝ N) :
    EuclideanSpace ℝ (Fin 3) :=
  (fisher W A)⁻¹.toEuclideanLin ((A.transpose * W).toEuclideanLin y)

/-- The unnormalised Gaussian `exp(-½ (x - m)ᵀ F (x - m))` on `ℝ^ι` (line 338). -/
def gaussKernel {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι ℝ)
    (m x : EuclideanSpace ℝ ι) : ℝ :=
  exp (-⟪x - m, F.toEuclideanLin (x - m)⟫ / 2)

/-- The cone probability `P(θ) = Pr[c ∈ 𝒞]` for `c ~ 𝒩(ĉ, F⁻¹)` (lines 346-347), using
Mathlib's `multivariateGaussian`. -/
def coneProb (W : Matrix N N ℝ) (A : Matrix N (Fin 3) ℝ) (y : EuclideanSpace ℝ N) : ℝ :=
  (multivariateGaussian (chat W A y) (fisher W A)⁻¹).real cone

/-! ### Kipping weight (Eq. `weight`, App. A) -/

/-- The importance weight `w(c) = f_0 / c_2³`, Eq. (`weight`) (line 318; code
`marginal.py:1239-1242`, `logw = log(f0) - 3 log(c2)`). -/
def kippingWeight (c : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  baseFlux (c 0) (c 1) (c 2) / c 2 ^ 3

/-! ### Ray integral (App. D, Eq. `ray`) -/

/-- The standard normal distribution function `Ψ(x) = (2π)^{-1/2} ∫_{-∞}^x e^{-t²/2} dt`
(line 372; the paper writes `½[1 + erf(x/√2)]`). -/
def Psi (x : ℝ) : ℝ :=
  (√(2 * π))⁻¹ * ∫ t in Set.Iic x, exp (-t ^ 2 / 2)

/-- The radial closed form `√(2π)(1 + ζ²)Ψ(ζ) + ζ e^{-ζ²/2}` of Eq. (`ray`) (line 1273;
code `_marginal.py:393-403`, `_log_m2`). -/
def radialM2 (ζ : ℝ) : ℝ :=
  √(2 * π) * (1 + ζ ^ 2) * Psi ζ + ζ * exp (-ζ ^ 2 / 2)

/-- The triangle `𝒯` with vertices `(0,2)`, `(1,1)`, `(6/5,6/5)` (lines 1262-1264): the points
`(v_1, v_2)` with `(1, v_1, v_2) ∈ thetaCone`, i.e. `0 ≤ c_0 ≤ c_1 ≤ c_2` for
`c_0 = 6 - 2 v_1 - 3 v_2`, `c_1 = v_1`, `c_2 = v_2`. -/
def rayTriangle : Set (ℝ × ℝ) :=
  {v | 0 ≤ 6 - 2 * v.1 - 3 * v.2 ∧ 6 - 2 * v.1 - 3 * v.2 ≤ v.1 ∧ v.1 ≤ v.2}

/-- The ray direction `r = (1, v_1, v_2)` (line 1260). -/
def rayVec (v : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, v.1, v.2]

end Pizzetti.Fit
