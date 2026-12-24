import Mathlib
import Pizzetti.Fit.GaussQuad
import Pizzetti.Fit.Kipping

/-!
# The marginal likelihood over the Bernstein cone, Eq. (marg) (item 2, part 2)

Fit paper `/astro/papers/pizzetti_fit/paper.tex`, Sect. 3.4 (`sec:likelihood`), lines 318-406:
* Eq. (`marg`) (lines 340-345): `∫_𝒞 exp(-χ²/2) d³c = exp(-χ²_min/2) (2π)^{3/2} |F|^{-1/2} P(θ)`,
  `P(θ) = Pr[c ∈ 𝒞]` under `𝒩(ĉ, F⁻¹)` (the paper writes `∝`; here with the exact constant).
* Lines 346-361: `δ = D c`, `𝒞 = {D c ≥ 0}`, `P = Pr[δ ≥ 0]`, `δ ~ 𝒩(D ĉ, D F⁻¹ Dᵀ)`, `|det D| = 1`.
* Lines 395-399: coordinates `θ = (f_0, c_1, c_2)`, `c = M θ`, `d³c = 6 d³θ`, and the code's
  `v = -χ²/2 - ½ log|G| + log 6` with `G = Mᵀ F M` (`_marginal.py:589-682`,
  `theta_parts_normal`, line 645 `v = -0.5 * chi2 - 0.5 * logdetG + math.log(6.0)`; line 678
  `lP = log_cone_integral(...) - 1.5 log 2π + 0.5 logdetG`), equal to `-χ²/2 - ½ log|F|` of
  `marg_loglike_parts` (`_marginal.py:274-291`).
* Lines 862-865: direct integration of the conventional likelihood over `(q_1, q_2, f_0)`, divided
  by `w(c)`, equals Eq. (`marg`) times `2(2π)^{3/2}` (check script
  `/astro/pizzetti/paper_work/scripts/revision/eq6.py`). The script integrates `f_0` over all of
  `ℝ`;
  the identity is exact for `f_0 > 0` (the negative half lies in `-𝒞`, negligible for real data).
-/

noncomputable section

open MeasureTheory Real ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace Pizzetti.Fit

variable {N : Type*} [Fintype N] [DecidableEq N]

/-! Helpers (prefix `marg_`). -/

private lemma marg_toEuclideanLin_mul_apply {a b c : Type*} [Fintype a] [Fintype b]
    [Fintype c] [DecidableEq a] [DecidableEq b] (M : Matrix c b ℝ) (K : Matrix b a ℝ)
    (x : EuclideanSpace ℝ a) :
    (M * K).toEuclideanLin x = M.toEuclideanLin (K.toEuclideanLin x) := by
  have h := Matrix.toLin_mul (EuclideanSpace.basisFun a ℝ).toBasis
    (EuclideanSpace.basisFun b ℝ).toBasis (EuclideanSpace.basisFun c ℝ).toBasis M K
  exact congrArg (fun f : _ →ₗ[ℝ] _ => f x) h

private lemma marg_apply3 (M : Matrix (Fin 3) (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) : M.toEuclideanLin x i = M i 0 * x 0 + M i 1 * x 1 + M i 2 * x 2 := by
  fin_cases i <;> simp [Matrix.toEuclideanLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]

private lemma marg_continuous_coord (i : Fin 3) :
    Continuous (fun c : EuclideanSpace ℝ (Fin 3) => c i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

private lemma marg_zero_of_coords (c : EuclideanSpace ℝ (Fin 3)) (h0 : c 0 = 0) (h1 : c 1 = 0)
    (h2 : c 2 = 0) : c = 0 := by
  ext i
  fin_cases i <;> simp [h0, h1, h2]

private lemma marg_exp_eq {N : Type*} [Fintype N] [DecidableEq N] {W : Matrix N N ℝ}
    (hW : W.PosDef) (A : Matrix N (Fin 3) ℝ) (hF : (fisher W A).PosDef)
    (y : EuclideanSpace ℝ N) (c : EuclideanSpace ℝ (Fin 3)) :
    exp (-chi2 W A y c / 2) =
      exp (-chi2 W A y (chat W A y) / 2) * gaussKernel (fisher W A) (chat W A y) c := by
  have hU : IsUnit (fisher W A).det := isUnit_iff_ne_zero.mpr hF.det_pos.ne'
  unfold gaussKernel
  rw [chi2_eq_complete_square hW.isHermitian A hU y c, ← Real.exp_add]
  congr 1
  ring

private lemma marg_alg (P a b d e : ℝ) (h1 : a * b = 1) (h2 : d * e = 1) :
    P = a * d * (b * e * P) := by
  linear_combination (-P * d * e) * h1 + (-P) * h2

/-- `|det D| = 1` (line 357). Proof plan: `simp [diffD, Matrix.det_fin_three]`. -/
theorem det_diffD : diffD.det = 1 := by
  norm_num [diffD, Matrix.det_fin_three]

/-- `det M = 6`, hence `d³c = 6 d³θ` (lines 395-397). Proof plan:
`simp [thetaM, Matrix.det_fin_three]`. -/
theorem det_thetaM : thetaM.det = 6 := by
  norm_num [thetaM, Matrix.det_fin_three]

/-- The cone is the preimage of the orthant under `D` (lines 348-357).
Proof plan: `ext c`; `Matrix.toEuclideanLin` applied entrywise (`Matrix.toLin'_apply`,
`Matrix.mulVec`, `dotProduct`, `Fin.sum_univ_three`), `diffD` entries; `Fin.forall_fin_succ`;
`sub_nonneg`. -/
theorem cone_eq_preimage_orthant : cone = diffD.toEuclideanLin ⁻¹' orthant := by
  ext c
  simp only [cone, orthant, Set.mem_setOf_eq, Set.mem_preimage]
  constructor
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, marg_apply3] <;>
      simp [diffD] <;> linarith
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp only [marg_apply3] at h0 h1 h2
    simp [diffD] at h0 h1 h2
    exact ⟨h0, by linarith, by linarith⟩

/-- `thetaCone` is the preimage of `cone` under `M`. Proof plan: as above, entries of `thetaM`. -/
theorem thetaCone_eq_preimage : thetaCone = thetaM.toEuclideanLin ⁻¹' cone := by
  ext θ
  have e0 : thetaM.toEuclideanLin θ 0 = 6 * θ 0 - 2 * θ 1 - 3 * θ 2 := by
    rw [marg_apply3]; simp [thetaM]; ring
  have e1 : thetaM.toEuclideanLin θ 1 = θ 1 := by
    rw [marg_apply3]; simp [thetaM]
  have e2 : thetaM.toEuclideanLin θ 2 = θ 2 := by
    rw [marg_apply3]; simp [thetaM]
  simp only [thetaCone, cone, Set.mem_setOf_eq, Set.mem_preimage, e0, e1, e2]

/-- Proof plan: `cone` is an intersection of closed half-spaces (`isClosed_le` of continuous
coordinate maps `PiLp.continuous_apply`); `IsClosed.measurableSet`. -/
theorem measurableSet_cone : MeasurableSet cone := by
  have h0 := marg_continuous_coord 0
  have h1 := marg_continuous_coord 1
  have h2 := marg_continuous_coord 2
  have hset : cone = {c | 0 ≤ c 0} ∩ ({c | c 0 ≤ c 1} ∩ {c | c 1 ≤ c 2}) := by
    ext c
    simp [cone, and_assoc]
  rw [hset]
  exact IsClosed.measurableSet ((isClosed_le continuous_const h0).inter
    ((isClosed_le h0 h1).inter (isClosed_le h1 h2)))

/-- Eq. (`marg`) (lines 340-345) with its exact constant.
Proof plan: `chi2_eq_complete_square hW.isHermitian A hF.isUnit_det y` (`IsUnit` from
`hF.det_pos.ne'`) turns the integrand into `exp(-χ²_min/2) * gaussKernel F ĉ c`
(`Real.exp_add`, `gaussKernel`); `integral_const_mul`; `setIntegral_gaussKernel hF _
measurableSet_cone`; `Fintype.card_fin`; `coneProb`. -/
theorem marg_eq {W : Matrix N N ℝ} (hW : W.PosDef) (A : Matrix N (Fin 3) ℝ)
    (hF : (fisher W A).PosDef) (y : EuclideanSpace ℝ N) :
    ∫ c in cone, exp (-chi2 W A y c / 2) =
      exp (-chi2 W A y (chat W A y) / 2) * (2 * π) ^ ((3 : ℝ) / 2) *
        (fisher W A).det ^ (-(1 : ℝ) / 2) * coneProb W A y := by
  rw [setIntegral_congr_fun measurableSet_cone (fun c _ => marg_exp_eq hW A hF y c)]
  rw [integral_const_mul, setIntegral_gaussKernel hF (chat W A y) measurableSet_cone]
  simp only [coneProb, Fintype.card_fin, Nat.cast_ofNat]
  ring

/-- Lines 357-361: `P(θ) = Pr[δ ≥ 0]` for `δ ~ 𝒩(D ĉ, D F⁻¹ Dᵀ)`.
Proof plan: `coneProb`, `cone_eq_preimage_orthant`, `Measure.real`, `Measure.map_apply`
(`diffD.toEuclideanLin` continuous hence measurable; orthant closed hence measurable),
`map_multivariateGaussian_matrix _ hF.inv.posSemidef diffD`. -/
theorem coneProb_eq_orthant (A : Matrix N (Fin 3) ℝ) {W : Matrix N N ℝ}
    (hF : (fisher W A).PosDef) (y : EuclideanSpace ℝ N) :
    coneProb W A y =
      (multivariateGaussian (diffD.toEuclideanLin (chat W A y))
        (diffD * (fisher W A)⁻¹ * diffD.transpose)).real orthant := by
  have hmeas : Measurable diffD.toEuclideanLin :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have horth : MeasurableSet orthant := by
    have hset : orthant = ⋂ i : Fin 3, {d : EuclideanSpace ℝ (Fin 3) | 0 ≤ d i} := by
      ext d
      simp [orthant]
    rw [hset]
    exact MeasurableSet.iInter fun i =>
      (isClosed_le continuous_const (marg_continuous_coord i)).measurableSet
  have hmap := map_multivariateGaussian_matrix (chat W A y) hF.inv.posSemidef diffD
  unfold coneProb
  rw [← hmap, measureReal_def, measureReal_def, Measure.map_apply hmeas horth,
    cone_eq_preimage_orthant]

/-- The design in `θ = (f_0, c_1, c_2)` is `B = A M` (line 395; `theta_cols`), and the misfit is
unchanged: `χ²_B(θ) = χ²_A(M θ)`. Proof plan: `Matrix.toEuclideanLin` is multiplicative
(`Matrix.toLin'_mul`, `LinearMap.mul_apply`); unfold `chi2`. -/
theorem chi2_theta (W : Matrix N N ℝ) (A : Matrix N (Fin 3) ℝ) (y : EuclideanSpace ℝ N)
    (θ : EuclideanSpace ℝ (Fin 3)) :
    chi2 W (A * thetaM) y θ = chi2 W A y (thetaM.toEuclideanLin θ) := by
  unfold chi2
  rw [marg_toEuclideanLin_mul_apply]

/-- `G = Mᵀ F M` (line 395). Proof plan: `fisher`, `Matrix.transpose_mul`, `Matrix.mul_assoc`. -/
theorem fisher_theta (W : Matrix N N ℝ) (A : Matrix N (Fin 3) ℝ) :
    fisher W (A * thetaM) = thetaM.transpose * fisher W A * thetaM := by
  unfold fisher
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

private lemma marg_key (W : Matrix N N ℝ) (A : Matrix N (Fin 3) ℝ) :
    thetaM * (fisher W (A * thetaM))⁻¹ * thetaM.transpose = (fisher W A)⁻¹ := by
  have hM : IsUnit thetaM.det := isUnit_iff_ne_zero.mpr (by rw [det_thetaM]; norm_num)
  have hMt : IsUnit thetaM.transpose.det := by rw [Matrix.det_transpose]; exact hM
  rw [fisher_theta, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc thetaM thetaM⁻¹,
    Matrix.mul_nonsing_inv _ hM, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hMt, Matrix.mul_one]


/-- The least-squares solutions correspond: `M θ̂ = ĉ`. Proof plan: `fisher_theta`,
`Matrix.mul_inv_rev` (`det_thetaM ≠ 0`), `Matrix.toLin'_mul`, `thetaM * thetaM⁻¹ = 1`,
`(A * M)ᵀ W = Mᵀ Aᵀ W`, `(Mᵀ)⁻¹ Mᵀ = 1`. -/
theorem chat_theta (W : Matrix N N ℝ) (A : Matrix N (Fin 3) ℝ) (hF : IsUnit (fisher W A).det)
    (y : EuclideanSpace ℝ N) :
    thetaM.toEuclideanLin (chat W (A * thetaM) y) = chat W A y := by
  have hz : ((A * thetaM).transpose * W).toEuclideanLin y =
      thetaM.transpose.toEuclideanLin ((A.transpose * W).toEuclideanLin y) := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, marg_toEuclideanLin_mul_apply]
  unfold chat
  rw [hz]
  calc thetaM.toEuclideanLin ((fisher W (A * thetaM))⁻¹.toEuclideanLin
        (thetaM.transpose.toEuclideanLin ((A.transpose * W).toEuclideanLin y)))
      = (thetaM * (fisher W (A * thetaM))⁻¹ * thetaM.transpose).toEuclideanLin
          ((A.transpose * W).toEuclideanLin y) := by
        have hA := marg_toEuclideanLin_mul_apply (thetaM * (fisher W (A * thetaM))⁻¹)
          thetaM.transpose ((A.transpose * W).toEuclideanLin y)
        have hB := marg_toEuclideanLin_mul_apply thetaM (fisher W (A * thetaM))⁻¹
          (thetaM.transpose.toEuclideanLin ((A.transpose * W).toEuclideanLin y))
        rw [hA, hB]
    _ = (fisher W A)⁻¹.toEuclideanLin ((A.transpose * W).toEuclideanLin y) := by
        rw [marg_key]

/-- Line 397 and code `_marginal.py:645`: `-½ log|F| = -½ log|G| + log 6`, so
`v = -χ²/2 - ½ log|G| + log 6` equals `-χ²/2 - ½ log|F|`.
Proof plan: `fisher_theta`, `Matrix.det_mul`, `Matrix.det_transpose`, `det_thetaM`
(`det G = 36 det F`), `Real.log_mul`, `Real.log` of `36 = 6^2` (`Real.log_pow`); `hF.det_pos`. -/
theorem logdet_theta {W : Matrix N N ℝ} (A : Matrix N (Fin 3) ℝ) (hF : (fisher W A).PosDef) :
    -(1 / 2) * Real.log (fisher W A).det =
      -(1 / 2) * Real.log (fisher W (A * thetaM)).det + Real.log 6 := by
  have hdet : (fisher W (A * thetaM)).det = 36 * (fisher W A).det := by
    rw [fisher_theta, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_thetaM]
    ring
  have h36 : Real.log 36 = 2 * Real.log 6 := by
    rw [show (36 : ℝ) = 6 * 6 by norm_num,
      Real.log_mul (by norm_num : (6 : ℝ) ≠ 0) (by norm_num : (6 : ℝ) ≠ 0)]
    ring
  rw [hdet, Real.log_mul (by norm_num : (36 : ℝ) ≠ 0) hF.det_pos.ne', h36]
  ring

/-- The cone integral in `θ` coordinates, `∫_𝒞 g d³c = 6 ∫_{M⁻¹𝒞} g(Mθ) d³θ` (line 397).
Proof plan: `setIntegral_comp_matrix thetaM (by rw [det_thetaM]; norm_num)`, `det_thetaM`,
`thetaCone_eq_preimage`, `abs_of_pos`. -/
theorem setIntegral_theta (g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ∫ c in cone, g c = 6 * ∫ θ in thetaCone, g (thetaM.toEuclideanLin θ) := by
  have hM : IsUnit thetaM.det := isUnit_iff_ne_zero.mpr (by rw [det_thetaM]; norm_num)
  have h := setIntegral_comp_matrix thetaM hM g cone
  rw [det_thetaM, ← thetaCone_eq_preimage, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at h
  exact h

/-- The code's `log P` in `θ` coordinates (`_marginal.py:678`):
`P = (2π)^{-3/2} |G|^{1/2} ∫_{θ-cone} exp(-½ (θ - θ̂)ᵀ G (θ - θ̂)) d³θ`.
Proof plan: `fisher_theta`/`hF` give `G.PosDef` (`Matrix.PosDef.conjTranspose_mul_mul_same` with
`thetaM` injective, `Matrix.mulVec_injective_iff_isUnit`); `setIntegral_gaussKernel` in `θ` with
`s = thetaCone` gives `(2π)^{3/2}|G|^{-1/2} Pr_{𝒩(θ̂,G⁻¹)}[thetaCone]`; the image of
`𝒩(θ̂, G⁻¹)` under `M` is `𝒩(ĉ, F⁻¹)` (`map_multivariateGaussian_matrix`, `chat_theta`,
`M G⁻¹ Mᵀ = F⁻¹` by `Matrix.mul_inv_rev`), and `thetaCone_eq_preimage`. -/
theorem coneProb_theta {W : Matrix N N ℝ} (A : Matrix N (Fin 3) ℝ)
    (hF : (fisher W A).PosDef) (y : EuclideanSpace ℝ N) :
    coneProb W A y =
      (2 * π) ^ (-(3 : ℝ) / 2) * (fisher W (A * thetaM)).det ^ ((1 : ℝ) / 2) *
        ∫ θ in thetaCone, gaussKernel (fisher W (A * thetaM)) (chat W (A * thetaM) y) θ := by
  have hFu : IsUnit (fisher W A).det := isUnit_iff_ne_zero.mpr hF.det_pos.ne'
  have hMmeas : Measurable thetaM.toEuclideanLin :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have hM : IsUnit thetaM.det := isUnit_iff_ne_zero.mpr (by rw [det_thetaM]; norm_num)
  have hinj : Function.Injective thetaM.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hM)
  have hG : (fisher W (A * thetaM)).PosDef := by
    rw [fisher_theta]
    have h := Matrix.PosDef.conjTranspose_mul_mul_same hF hinj
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hthetaMeas : MeasurableSet thetaCone := by
    rw [thetaCone_eq_preimage]
    exact measurableSet_cone.preimage hMmeas
  have hmapG : (multivariateGaussian (chat W (A * thetaM) y) (fisher W (A * thetaM))⁻¹).map
      thetaM.toEuclideanLin = multivariateGaussian (chat W A y) (fisher W A)⁻¹ := by
    rw [map_multivariateGaussian_matrix _ hG.inv.posSemidef thetaM, chat_theta W A hFu y,
      marg_key]
  have hP : coneProb W A y =
      (multivariateGaussian (chat W (A * thetaM) y) (fisher W (A * thetaM))⁻¹).real
        thetaCone := by
    unfold coneProb
    rw [← hmapG, measureReal_def, measureReal_def, Measure.map_apply hMmeas measurableSet_cone,
      ← thetaCone_eq_preimage]
  rw [hP, setIntegral_gaussKernel hG (chat W (A * thetaM) y) hthetaMeas]
  have h1 : (2 * π) ^ (-(3 : ℝ) / 2) * (2 * π) ^ ((3 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2 * π)]
    norm_num
  have h2 : (fisher W (A * thetaM)).det ^ ((1 : ℝ) / 2) *
      (fisher W (A * thetaM)).det ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hG.det_pos]
    norm_num
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  exact marg_alg _ _ _ _ _ h1 h2

/-- Lines 862-865: integrating the conventional likelihood over Kipping's `(q_1, q_2)` and the
baseline `f_0 > 0`, divided by `w(c)`, gives Eq. (`marg`) times the constant `2(2π)^{3/2}`
(the code's marginal likelihood is `exp(-χ²_min/2)|F|^{-1/2}P`).
Proof plan: `lintegral_kipping_prior` with `g c = ofReal (exp(-χ²(c)/2) / w(c))` (measurable:
continuity of `chi2`, `Measurable.div`); on the cone interior `w > 0`, so `w * (L / w) = L`
(`ENNReal.ofReal_mul`, `mul_div_cancel₀`), the cone boundary being null (or: the integrand agrees
a.e.); then `ofReal_integral_eq_lintegral_ofReal` (integrability from
`exp(-χ²/2) = exp(-χ²_min/2) gaussKernel` and `integrable_gaussKernel`), `marg_eq`,
`ENNReal.ofReal_mul`. -/
theorem direct_integration_constant {W : Matrix N N ℝ} (hW : W.PosDef) (A : Matrix N (Fin 3) ℝ)
    (hF : (fisher W A).PosDef) (y : EuclideanSpace ℝ N) :
    ∫⁻ q in Ioo 0 1 ×ˢ Ioo 0 1, ∫⁻ f0 in Ioi 0,
        ENNReal.ofReal (exp (-chi2 W A y (cOfKipping q f0) / 2) /
          kippingWeight (cOfKipping q f0)) =
      ENNReal.ofReal (2 * (2 * π) ^ ((3 : ℝ) / 2) *
        (exp (-chi2 W A y (chat W A y) / 2) * (fisher W A).det ^ (-(1 : ℝ) / 2) *
          coneProb W A y)) := by
  have hcont : Continuous (fun c : EuclideanSpace ℝ (Fin 3) => chi2 W A y c) := by
    unfold chi2
    have h1 : Continuous (fun c : EuclideanSpace ℝ (Fin 3) => y - A.toEuclideanLin c) :=
      continuous_const.sub (LinearMap.continuous_of_finiteDimensional A.toEuclideanLin)
    exact h1.inner ((LinearMap.continuous_of_finiteDimensional W.toEuclideanLin).comp h1)
  have hchim : Measurable (fun c : EuclideanSpace ℝ (Fin 3) => chi2 W A y c) :=
    hcont.measurable
  have hwm : Measurable kippingWeight := by
    unfold kippingWeight baseFlux
    have m0 := (marg_continuous_coord 0).measurable
    have m1 := (marg_continuous_coord 1).measurable
    have m2 := (marg_continuous_coord 2).measurable
    exact (((m0.div_const 6).add (m1.div_const 3)).add (m2.div_const 2)).div (m2.pow_const 3)
  have hg : Measurable (fun c : EuclideanSpace ℝ (Fin 3) =>
      ENNReal.ofReal (exp (-chi2 W A y c / 2) / kippingWeight c)) :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.measurable.comp (hchim.neg.div_const 2)).div hwm)
  rw [lintegral_kipping_prior _ hg]
  have h0 : ∀ᵐ c ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), c ≠ 0 := by
    rw [ae_iff]
    simp
  have hae : (fun c : EuclideanSpace ℝ (Fin 3) => ENNReal.ofReal (kippingWeight c) *
      ENNReal.ofReal (exp (-chi2 W A y c / 2) / kippingWeight c)) =ᵐ[volume.restrict cone]
      (fun c : EuclideanSpace ℝ (Fin 3) => ENNReal.ofReal (exp (-chi2 W A y c / 2))) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_cone]
    filter_upwards [h0] with c hc0
    intro hcone
    obtain ⟨hA, hB, hC⟩ := hcone
    have hc2 : 0 ≤ c 2 := by linarith
    have hbf : 0 ≤ baseFlux (c 0) (c 1) (c 2) := by
      unfold baseFlux
      linarith
    have hw : 0 ≤ kippingWeight c := by
      unfold kippingWeight
      exact div_nonneg hbf (pow_nonneg hc2 3)
    by_cases hz : kippingWeight c = 0
    · exfalso
      have hc00 : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 := by
        unfold kippingWeight baseFlux at hz
        rcases div_eq_zero_iff.mp hz with h | h
        · exact ⟨by linarith, by linarith, by linarith⟩
        · have h2 : c 2 = 0 := (pow_eq_zero_iff (by norm_num)).mp h
          exact ⟨by linarith, by linarith, by linarith⟩
      exact hc0 (marg_zero_of_coords c hc00.1 hc00.2.1 hc00.2.2)
    · rw [← ENNReal.ofReal_mul hw]
      congr 1
      field_simp
  have hint : Integrable (fun c : EuclideanSpace ℝ (Fin 3) => exp (-chi2 W A y c / 2))
      (volume.restrict cone) := by
    have h := (integrable_gaussKernel hF (chat W A y)).const_mul
      (exp (-chi2 W A y (chat W A y) / 2))
    refine (h.integrableOn).congr_fun ?_ measurableSet_cone
    intro c _
    exact (marg_exp_eq hW A hF y c).symm
  have hnn : 0 ≤ᵐ[volume.restrict cone]
      (fun c : EuclideanSpace ℝ (Fin 3) => exp (-chi2 W A y c / 2)) :=
    Filter.Eventually.of_forall fun c => (exp_pos _).le
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hint hnn, marg_eq hW A hF y,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

/-- Satisfiability of the hypotheses of `marg_eq`: the identity weight and a full-rank `A`
(here `N = Fin 3`, `A = 1`) give a positive definite Fisher matrix.
Proof plan: `fisher_posDef Matrix.PosDef.one` with `Function.Injective (1 : Matrix _ _ ℝ).mulVec`
(`Matrix.one_mulVec`, `Function.injective_id`). -/
theorem fisher_posDef_example : (fisher (1 : Matrix (Fin 3) (Fin 3) ℝ) 1).PosDef := by
  have hinj : Function.Injective (1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec := by
    intro a b h
    simpa [Matrix.one_mulVec] using h
  exact fisher_posDef Matrix.PosDef.one hinj

end Pizzetti.Fit
