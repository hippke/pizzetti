import Mathlib
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Affine
import Pizzetti.Fit.Defs

/-!
# Gaussian integrals over `ℝⁿ`, completing the square, linear changes of variables (item 2, part 1)

Fit paper `/astro/papers/pizzetti_fit/paper.tex`, Sect. 3.4 (`sec:likelihood`), lines 326-340:
* Eq. (`square`) (lines 332-335): `χ²(c) = χ²(ĉ) + (c - ĉ)ᵀ F (c - ĉ)` for the linear model
  `m = A c`, `F = Aᵀ Σ⁻¹ A`, `ĉ = F⁻¹ Aᵀ Σ⁻¹ y` (normal equations).
* Line 338: "(for linearly independent basis light curves, so that `F` is positive definite)
  `exp[-½ (c-ĉ)ᵀ F (c-ĉ)]` integrates to `(2π)^{3/2} |F|^{-1/2}`" (here for any `ℝ^ι`).
* The set version, `∫_s exp(-½ (c-ĉ)ᵀF(c-ĉ)) dc = (2π)^{n/2}|F|^{-1/2} Pr[𝒩(ĉ,F⁻¹) ∈ s]`, which
  is the step from the cone integral to `P(θ)` in Eq. (`marg`).
* Linear changes of variables (`dc = |det B| dθ`) and the image of a Gaussian under a linear map
  (used for `δ = D c`, line 357, and `c = M θ`, lines 395-397).

Code: `_marginal.py:274-291` (`marg_loglike_parts`: `-χ²/2 - ½ log det F`), `inv3_chol`.

Reused: TauCeti `multivariateGaussian_eq_withDensity` (density of `multivariateGaussian m S` for
`S.PosDef`), TauCeti `map_affine_multivariateGaussian`, Mathlib
`Matrix.PosDef.conjTranspose_mul_mul_same`,
`MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar`.
-/

noncomputable section

open MeasureTheory Real ProbabilityTheory
open scoped RealInnerProductSpace

namespace Pizzetti.Fit

variable {N : Type*} [Fintype N] [DecidableEq N]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! Helper lemmas (prefix `gaussquad_`): linear-map facts about `Matrix.toEuclideanLin`. -/

private lemma gaussquad_toEuclideanLin_mul_apply {a b c : Type*} [Fintype a] [Fintype b]
    [Fintype c] [DecidableEq a] [DecidableEq b] (M : Matrix c b ℝ) (K : Matrix b a ℝ)
    (x : EuclideanSpace ℝ a) :
    (M * K).toEuclideanLin x = M.toEuclideanLin (K.toEuclideanLin x) := by
  have h := Matrix.toLin_mul (EuclideanSpace.basisFun a ℝ).toBasis
    (EuclideanSpace.basisFun b ℝ).toBasis (EuclideanSpace.basisFun c ℝ).toBasis M K
  exact congrArg (fun f : _ →ₗ[ℝ] _ => f x) h

private lemma gaussquad_toEuclideanLin_one_apply {a : Type*} [Fintype a] [DecidableEq a]
    (x : EuclideanSpace ℝ a) : (1 : Matrix a a ℝ).toEuclideanLin x = x := by
  have h := Matrix.toLin_one (EuclideanSpace.basisFun a ℝ).toBasis
  exact congrArg (fun f : _ →ₗ[ℝ] _ => f x) h

private lemma gaussquad_adjoint_toEuclideanLin {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (M : Matrix a b ℝ) :
    LinearMap.adjoint M.toEuclideanLin = M.transpose.toEuclideanLin := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Pointwise form of the Gaussian density via the kernel: `PDFReal m F⁻¹ x = K · kernel`. -/
private lemma gaussquad_pdf_apply {F : Matrix ι ι ℝ} (hF : F.PosDef) (m : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal m F⁻¹ x =
      (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * F.det ^ ((1 : ℝ) / 2) * gaussKernel F m x := by
  have hd : 0 < F.det := hF.det_pos
  have hdet : (F⁻¹).det = (F.det)⁻¹ := by
    rw [Matrix.det_nonsing_inv]; simp
  unfold TauCeti.Probability.multivariateGaussianPDFReal gaussKernel
  rw [hdet, Real.inv_rpow hd.le, show (-1 : ℝ) / 2 = -(1 / 2) by norm_num,
    Real.rpow_neg hd.le, inv_inv, Matrix.nonsing_inv_nonsing_inv F (isUnit_iff_ne_zero.mpr hd.ne')]

private lemma gaussquad_pdf_nonneg {F : Matrix ι ι ℝ} (hF : F.PosDef) (m : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) :
    0 ≤ TauCeti.Probability.multivariateGaussianPDFReal m F⁻¹ x := by
  rw [gaussquad_pdf_apply hF m x]
  have h1 : (0 : ℝ) < (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have h2 : (0 : ℝ) < F.det ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hF.det_pos _
  unfold gaussKernel
  exact mul_nonneg (mul_nonneg h1.le h2.le) (Real.exp_pos _).le

private lemma gaussquad_pdf_integrable {F : Matrix ι ι ℝ} (hF : F.PosDef)
    (m : EuclideanSpace ℝ ι) :
    Integrable (TauCeti.Probability.multivariateGaussianPDFReal m F⁻¹) := by
  have hfin : ∫⁻ x, TauCeti.Probability.multivariateGaussianPDF m F⁻¹ x ≠ ⊤ := by
    have h1 : multivariateGaussian m F⁻¹ Set.univ = 1 := measure_univ
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hF.inv m,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    rw [h1]
    exact ENNReal.one_ne_top
  have h := integrable_toReal_of_lintegral_ne_top
    (TauCeti.Probability.measurable_multivariateGaussianPDF m F⁻¹).aemeasurable hfin
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  exact TauCeti.Probability.toReal_multivariateGaussianPDF m F⁻¹ x

/-- Line 338: linearly independent basis light curves (`A` injective) and a positive definite
`W = Σ⁻¹` give a positive definite Fisher matrix.
Proof plan: `fisher W A = Aᴴ * W * A` (`Matrix.conjTranspose_eq_transpose_of_trivial`), then
`Matrix.PosDef.conjTranspose_mul_mul_same hW hA`. -/
theorem fisher_posDef {W : Matrix N N ℝ} (hW : W.PosDef) {A : Matrix N (Fin 3) ℝ}
    (hA : Function.Injective A.mulVec) : (fisher W A).PosDef := by
  have h := Matrix.PosDef.conjTranspose_mul_mul_same hW hA
  unfold fisher
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- Eq. (`square`) (lines 332-335): completing the square around `ĉ`; the cross term vanishes by
the normal equations `F ĉ = Aᵀ W y`.
Proof plan: write `y - A c = (y - A ĉ) - A (c - ĉ)`, expand with `inner_sub_left/right`,
`map_sub`. Move matrices across the inner product: for real matrices
`⟪B x, z⟫ = ⟪x, Bᵀ z⟫` (`Matrix.toEuclideanLin` is `Matrix.toLin'` on `WithLp`; use
`EuclideanSpace.inner_eq_star_dotProduct`, `Matrix.dotProduct_mulVec`, `Matrix.vecMul_transpose`).
With `Wᵀ = W` (`hW`), the cross term is `2⟪c - ĉ, Aᵀ W y - F ĉ⟫ = 0` since
`F ĉ = F F⁻¹ Aᵀ W y = Aᵀ W y` (`Matrix.mul_nonsing_inv _ hF`, `Matrix.toEuclideanLin` is
multiplicative: `Matrix.toLin'_mul`). -/
theorem chi2_eq_complete_square {W : Matrix N N ℝ} (hW : W.IsHermitian) (A : Matrix N (Fin 3) ℝ)
    (hF : IsUnit (fisher W A).det) (y : EuclideanSpace ℝ N) (c : EuclideanSpace ℝ (Fin 3)) :
    chi2 W A y c = chi2 W A y (chat W A y) +
      ⟪c - chat W A y, (fisher W A).toEuclideanLin (c - chat W A y)⟫ := by
  have hsymW : (W.toEuclideanLin).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hW
  have hadj := gaussquad_adjoint_toEuclideanLin A
  -- the Fisher map is `Aᵀ W A` (as linear maps)
  have hFapp : ∀ x, (fisher W A).toEuclideanLin x =
      A.transpose.toEuclideanLin (W.toEuclideanLin (A.toEuclideanLin x)) := by
    intro x
    unfold fisher
    rw [gaussquad_toEuclideanLin_mul_apply, gaussquad_toEuclideanLin_mul_apply]
  -- normal equations: `F ĉ = Aᵀ W y`
  have hFchat : (fisher W A).toEuclideanLin (chat W A y) =
      (A.transpose * W).toEuclideanLin y := by
    have h1 := gaussquad_toEuclideanLin_mul_apply (fisher W A) (fisher W A)⁻¹
      ((A.transpose * W).toEuclideanLin y)
    rw [Matrix.mul_nonsing_inv _ hF, gaussquad_toEuclideanLin_one_apply] at h1
    unfold chat
    exact h1.symm
  have hzero : A.transpose.toEuclideanLin
      (W.toEuclideanLin (y - A.toEuclideanLin (chat W A y))) = 0 := by
    have h1 : A.transpose.toEuclideanLin (W.toEuclideanLin y) =
        (A.transpose * W).toEuclideanLin y :=
      (gaussquad_toEuclideanLin_mul_apply _ _ _).symm
    have h2 : A.transpose.toEuclideanLin (W.toEuclideanLin (A.toEuclideanLin (chat W A y))) =
        (A.transpose * W).toEuclideanLin y := by
      rw [← hFapp, hFchat]
    rw [map_sub, map_sub, h1, h2, sub_self]
  have hu : ⟪A.toEuclideanLin (c - chat W A y),
      W.toEuclideanLin (y - A.toEuclideanLin (chat W A y))⟫ = 0 := by
    rw [← LinearMap.adjoint_inner_right, hadj, hzero, inner_zero_right]
  have hquad : ⟪A.toEuclideanLin (c - chat W A y),
      W.toEuclideanLin (A.toEuclideanLin (c - chat W A y))⟫ =
      ⟪c - chat W A y, (fisher W A).toEuclideanLin (c - chat W A y)⟫ := by
    rw [← LinearMap.adjoint_inner_right, hadj, hFapp]
  have hsym : ⟪y - A.toEuclideanLin (chat W A y),
      W.toEuclideanLin (A.toEuclideanLin (c - chat W A y))⟫ =
      ⟪A.toEuclideanLin (c - chat W A y),
        W.toEuclideanLin (y - A.toEuclideanLin (chat W A y))⟫ := by
    have hs := hsymW (y - A.toEuclideanLin (chat W A y)) (A.toEuclideanLin (c - chat W A y))
    exact hs.symm.trans (real_inner_comm _ _)
  have hdec : y - A.toEuclideanLin c =
      (y - A.toEuclideanLin (chat W A y)) - A.toEuclideanLin (c - chat W A y) := by
    rw [map_sub]; abel
  have expand : ∀ (r u : EuclideanSpace ℝ N),
      ⟪r - u, W.toEuclideanLin (r - u)⟫ = ⟪r, W.toEuclideanLin r⟫ -
        ⟪r, W.toEuclideanLin u⟫ - ⟪u, W.toEuclideanLin r⟫ + ⟪u, W.toEuclideanLin u⟫ := by
    intro r u
    rw [map_sub]
    simp only [inner_sub_left, inner_sub_right]
    ring
  unfold chi2
  rw [hdec, expand]
  linarith [hsym, hu, hquad]

/-- The Gaussian kernel is integrable for positive definite `F`.
Proof plan: `TauCeti.Probability.multivariateGaussian_eq_withDensity hF.inv m`: the density
`multivariateGaussianPDFReal m F⁻¹ = (2π)^{-n/2} (det F⁻¹)^{-1/2} gaussKernel F m` (`inv_inv`) and
`∫⁻ density = 1` (probability measure: `measure_univ`, `withDensity_apply`); hence
`HasFiniteIntegral`; continuity gives measurability. -/
theorem integrable_gaussKernel {F : Matrix ι ι ℝ} (hF : F.PosDef) (m : EuclideanSpace ℝ ι) :
    Integrable (gaussKernel F m) := by
  have hKne : (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * F.det ^ ((1 : ℝ) / 2) ≠ 0 := by
    have h1 : (0 : ℝ) < (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by positivity) _
    exact mul_ne_zero h1.ne' (Real.rpow_pos_of_pos hF.det_pos _).ne'
  have heq : gaussKernel F m = fun x => ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) *
      F.det ^ ((1 : ℝ) / 2))⁻¹ * TauCeti.Probability.multivariateGaussianPDFReal m F⁻¹ x := by
    funext x
    rw [gaussquad_pdf_apply hF m x, ← mul_assoc, inv_mul_cancel₀ hKne, one_mul]
  rw [heq]
  exact (gaussquad_pdf_integrable hF m).const_mul _

/-- Set version of line 338: `∫_s exp(-½(x-m)ᵀF(x-m)) dx = (2π)^{n/2} (det F)^{-1/2} ·
Pr[𝒩(m, F⁻¹) ∈ s]`.
Proof plan: `multivariateGaussian_eq_withDensity hF.inv m`, `Measure.real`,
`withDensity_apply _ hs`, `ofReal_integral_eq_lintegral_ofReal` (`integrable_gaussKernel`,
nonnegativity by `exp_pos`); `multivariateGaussianPDFReal m F⁻¹ x =
(2π)^{-n/2} (det F)^{1/2} gaussKernel F m x` by `Matrix.det_nonsing_inv`, `inv_inv`,
`Real.inv_rpow`, `Real.rpow_neg`; `hF.det_pos`. -/
theorem setIntegral_gaussKernel {F : Matrix ι ι ℝ} (hF : F.PosDef) (m : EuclideanSpace ℝ ι)
    {s : Set (EuclideanSpace ℝ ι)} (hs : MeasurableSet s) :
    ∫ x in s, gaussKernel F m x =
      (2 * π) ^ ((Fintype.card ι : ℝ) / 2) * F.det ^ (-(1 : ℝ) / 2) *
        (multivariateGaussian m F⁻¹).real s := by
  have hd : 0 < F.det := hF.det_pos
  have hKne : (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * F.det ^ ((1 : ℝ) / 2) ≠ 0 := by
    have h1 : (0 : ℝ) < (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by positivity) _
    exact mul_ne_zero h1.ne' (Real.rpow_pos_of_pos hd _).ne'
  have hint := (gaussquad_pdf_integrable hF m).integrableOn (s := s)
  have hP : ∫ x in s, TauCeti.Probability.multivariateGaussianPDFReal m F⁻¹ x =
      (multivariateGaussian m F⁻¹).real s := by
    have hnn : 0 ≤ᵐ[volume.restrict s]
        fun x => TauCeti.Probability.multivariateGaussianPDFReal m F⁻¹ x :=
      Filter.Eventually.of_forall fun x => gaussquad_pdf_nonneg hF m x
    have h2 : ∫⁻ x in s, TauCeti.Probability.multivariateGaussianPDF m F⁻¹ x =
        ENNReal.ofReal (∫ x in s, TauCeti.Probability.multivariateGaussianPDFReal m F⁻¹ x) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
      rfl
    rw [measureReal_def, TauCeti.Probability.multivariateGaussian_eq_withDensity hF.inv m,
      withDensity_apply _ hs, h2,
      ENNReal.toReal_ofReal (setIntegral_nonneg hs fun x _ => gaussquad_pdf_nonneg hF m x)]
  have hG : ∫ x in s, gaussKernel F m x =
      ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * F.det ^ ((1 : ℝ) / 2))⁻¹ *
        ∫ x in s, TauCeti.Probability.multivariateGaussianPDFReal m F⁻¹ x := by
    rw [← integral_const_mul]
    congr 1
    funext x
    rw [gaussquad_pdf_apply hF m x, ← mul_assoc, inv_mul_cancel₀ hKne, one_mul]
  have hKinv : ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * F.det ^ ((1 : ℝ) / 2))⁻¹ =
      (2 * π) ^ ((Fintype.card ι : ℝ) / 2) * F.det ^ (-(1 : ℝ) / 2) := by
    rw [mul_inv, show -(Fintype.card ι : ℝ) / 2 = -((Fintype.card ι : ℝ) / 2) by ring,
      Real.rpow_neg (by positivity), show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by norm_num,
      Real.rpow_neg hd.le, inv_inv]
  rw [hG, hP, hKinv]

/-- Line 338: the full Gaussian integral `(2π)^{n/2} |F|^{-1/2}`.
Proof plan: `setIntegral_gaussKernel hF m MeasurableSet.univ`, `Measure.restrict_univ`,
`measureReal_univ_eq_one` (probability measure). -/
theorem integral_gaussKernel {F : Matrix ι ι ℝ} (hF : F.PosDef) (m : EuclideanSpace ℝ ι) :
    ∫ x, gaussKernel F m x = (2 * π) ^ ((Fintype.card ι : ℝ) / 2) * F.det ^ (-(1 : ℝ) / 2) := by
  have h := setIntegral_gaussKernel hF m (s := Set.univ) MeasurableSet.univ
  rw [Measure.restrict_univ, probReal_univ, mul_one] at h
  exact h

/-- Linear change of variables `x = B θ`, `dx = |det B| dθ` (used for `c = M θ`, line 397, and
`δ = D c`). No integrability or measurability is needed (linear equivalences are measurable
embeddings).
Proof plan: `Measure.map_linearMap_addHaar_eq_smul_addHaar` with
`LinearMap.det_toLin'`/`Matrix.toEuclideanLin` (`LinearMap.det` of `Matrix.toEuclideanLin B` is
`B.det`: `Matrix.toEuclideanLin` = `WithLp.linearEquiv` conjugate of `Matrix.toLin'`,
`LinearMap.det_conj`), then `MeasurableEmbedding.setIntegral_map` (from
`(Matrix.toEuclideanCLE B hB').toHomeomorph.measurableEmbedding`), `integral_smul_measure`. -/
theorem setIntegral_comp_matrix (B : Matrix ι ι ℝ) (hB : IsUnit B.det)
    (g : EuclideanSpace ℝ ι → ℝ) (s : Set (EuclideanSpace ℝ ι)) :
    ∫ x in s, g x = |B.det| * ∫ θ in B.toEuclideanLin ⁻¹' s, g (B.toEuclideanLin θ) := by
  have hne : B.det ≠ 0 := hB.ne_zero
  have hdet : LinearMap.det (B.toEuclideanLin) = B.det :=
    LinearMap.det_toLin (EuclideanSpace.basisFun ι ℝ).toBasis B
  have hdetLM : LinearMap.det (B.toEuclideanLin) ≠ 0 := by
    rw [hdet]; exact hne
  have hmap : Measure.map (B.toEuclideanLin) (volume : Measure (EuclideanSpace ℝ ι)) =
      ENNReal.ofReal |(B.det)⁻¹| • volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdetLM, hdet]
  have hemb : MeasurableEmbedding (B.toEuclideanLin) := by
    have hL : Function.LeftInverse (B⁻¹).toEuclideanLin (B.toEuclideanLin) := fun x => by
      rw [← gaussquad_toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul B hB,
        gaussquad_toEuclideanLin_one_apply]
    refine MeasurableEmbedding.of_measurable_inverse
      (LinearMap.continuous_of_finiteDimensional _).measurable ?_
      (LinearMap.continuous_of_finiteDimensional _).measurable hL
    have hsurj : Function.Surjective (B.toEuclideanLin) := fun y =>
      ⟨(B⁻¹).toEuclideanLin y, by
        rw [← gaussquad_toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv B hB,
          gaussquad_toEuclideanLin_one_apply]⟩
    rw [hsurj.range_eq]
    exact MeasurableSet.univ
  have key := MeasurableEmbedding.setIntegral_map (μ := (volume : Measure (EuclideanSpace ℝ ι)))
    hemb g s
  rw [hmap, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
    smul_eq_mul] at key
  rw [← key, abs_inv, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hne), one_mul]

/-- The image of `𝒩(m, S)` under a square matrix `B` is `𝒩(B m, B S Bᵀ)` (lines 357-361:
`δ = D c ~ 𝒩(D ĉ, D F⁻¹ Dᵀ)`).
Proof plan: `TauCeti.Probability.map_affine_multivariateGaussian m hS B 0`, `add_zero`
(`funext`). -/
theorem map_multivariateGaussian_matrix (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (B : Matrix ι ι ℝ) :
    (multivariateGaussian m S).map B.toEuclideanLin =
      multivariateGaussian (B.toEuclideanLin m) (B * S * B.transpose) := by
  have h := TauCeti.Probability.map_affine_multivariateGaussian m hS B 0
  simp only [add_zero] at h
  exact h

end Pizzetti.Fit
