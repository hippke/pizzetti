import Pizzetti.Exact.LineIntegral

/-!
# Exact partial derivatives of `P_α`, `D_α` and the transit flux (paper Sect. 3.2)

Route (see `plans/track3.md`, Part C):

1. **Reynolds transport, regime-free.** With the continuous clamped intensity `muPow α`
   (`P_alpha_eq_integral_muPow`):
   * `∂P/∂p = p ∫_{-π}^{π} μ^α(z + p e^{iφ}) dφ` from occulter-centred polar coordinates and the
     FTC in the upper radial limit (`hasDerivAt_P_alpha_p_rim`);
   * `∂P/∂z = p ∫_{-π}^{π} μ^α(z + p e^{iφ}) cos φ dφ` from Cartesian slicing
     `x ∈ [z - √(p²-y²), z + √(p²-y²)]` and the FTC in both limits (`hasDerivAt_P_alpha_z_rim`).
   Only continuity of `muPow α` is used, so the kink at `r = 1` is harmless.
2. **Rim integrals → `₂F₁`.** `1 - r(φ)² = x - 4 z p cos²(φ/2)`; the half-angle substitution
   `integral_half_angle_sub` and the real Euler integral `ordinaryHypergeometric_eq_eulerHyp`.
   On the limb a further scaling `t = k τ` produces the factor `√k Β(1/2, α/2 + 1)`.
3. `D_α`, `transitFlux`: algebra on top of (1)–(2).

**Erratum.** The limb formula for `∂P/∂z` printed in the paper (Eq. 268–274) has
`2k (α + 2)⁻¹`; the correct factor is `2k (α + 3)⁻¹` (it comes from
`Β(3/2, α/2 + 1) = Β(1/2, α/2 + 1)/(α + 3)`, and agrees with the commented-out line of the TeX
source). Checked numerically to 30 digits; the statement below uses `α + 3`.
-/

noncomputable section

open MeasureTheory Real Set

namespace Pizzetti.Exact

/-! ### Step 1: Reynolds transport for the clamped intensity -/

private theorem rimPt_eq_add_polarCoord_symm (z : ℝ) (q : ℝ × ℝ) :
    rimPt z q.1 q.2 = (z : ℂ) + Complex.polarCoord.symm q := by
  simp [rimPt, Complex.polarCoord_symm_apply]

private theorem continuous_rimPt_prod (z : ℝ) : Continuous fun q : ℝ × ℝ => rimPt z q.1 q.2 := by
  unfold rimPt
  fun_prop

private theorem rimPt_add_two_pi (z ρ φ : ℝ) : rimPt z ρ (φ + 2 * π) = rimPt z ρ φ := by
  simp [rimPt, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem setIntegral_occulterDisk_translate' (z p : ℝ) (f : ℂ → ℝ) :
    ∫ u in occulterDisk z p, f u = ∫ w in Metric.closedBall (0 : ℂ) p, f (z + w) := by
  rw [occulterDisk, ← integral_indicator measurableSet_closedBall,
    ← integral_indicator measurableSet_closedBall,
    ← integral_add_left_eq_self (μ := (volume : Measure ℂ))
      ((Metric.closedBall (z : ℂ) p).indicator f) (z : ℂ)]
  congr 1; ext w
  simp only [Set.indicator, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero]

private theorem setIntegral_closedBall_zero_polar' (p : ℝ) (f : ℂ → ℝ) :
    ∫ w in Metric.closedBall (0 : ℂ) p, f w =
      ∫ q in Set.Ioc 0 p ×ˢ Set.Ioo (-π) π, q.1 * f (Complex.polarCoord.symm q) := by
  rw [← integral_indicator measurableSet_closedBall,
    ← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  have hset : Set.Ioc 0 p ×ˢ Set.Ioo (-π) π =
      (Set.Ioi (0:ℝ) ×ˢ Set.Ioo (-π) π) ∩ {q : ℝ × ℝ | q.1 ≤ p} := by
    ext ⟨a, b⟩; simp; tauto
  rw [hset, ← setIntegral_indicator (measurableSet_le measurable_fst measurable_const)]
  refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun q hq => ?_
  have h1 : ‖Complex.polarCoord.symm q‖ = q.1 := by
    rw [Complex.norm_polarCoord_symm, abs_of_pos hq.1]
  simp only [Set.indicator, Metric.mem_closedBall, dist_zero_right, h1, Set.mem_ofPred_eq,
    smul_eq_mul]
  split_ifs <;> simp

private theorem setIntegral_occulterDisk_polar_prod' (z p : ℝ) (f : ℂ → ℝ) :
    ∫ u in occulterDisk z p, f u =
      ∫ q in Set.Ioc 0 p ×ˢ Set.Ioo (-π) π, q.1 * f (rimPt z q.1 q.2) := by
  rw [setIntegral_occulterDisk_translate', setIntegral_closedBall_zero_polar']
  congr 1
  funext q
  simp [rimPt_eq_add_polarCoord_symm]

/-- `ρ` outer, `φ ∈ (-π, π)` inner. -/
private theorem integral_occulterDisk_polar_rho {f : ℂ → ℝ} (hf : Continuous f) (z : ℝ) {p : ℝ}
    (hp : 0 ≤ p) :
    ∫ u in occulterDisk z p, f u =
      ∫ ρ in (0 : ℝ)..p, ∫ φ in (-π)..π, ρ * f (rimPt z ρ φ) := by
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  have hcont : Continuous fun q : ℝ × ℝ => q.1 * f (rimPt z q.1 q.2) :=
    continuous_fst.mul (hf.comp (continuous_rimPt_prod z))
  have hint : IntegrableOn (fun q : ℝ × ℝ => q.1 * f (rimPt z q.1 q.2))
      (Set.Ioc 0 p ×ˢ Set.Ioo (-π) π) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hcont.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := 0) (b := p)).prod (isCompact_Icc (a := -π) (b := π)))).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioo_subset_Icc_self)
  rw [setIntegral_occulterDisk_polar_prod', Measure.volume_eq_prod, setIntegral_prod _ hint,
    intervalIntegral.integral_of_le hp]
  simp only [intervalIntegral.integral_of_le hpi, integral_Ioc_eq_integral_Ioo]

/-- Occulter-centred polar form of a disk integral, for continuous `f` and `p ≥ 0`. -/
theorem integral_occulterDisk_polar {f : ℂ → ℝ} (hf : Continuous f) (z : ℝ) {p : ℝ}
    (hp : 0 ≤ p) :
    ∫ u in occulterDisk z p, f u = ∫ φ in (-π)..π, ∫ ρ in (0 : ℝ)..p, ρ * f (rimPt z ρ φ) := by
  rw [integral_occulterDisk_polar_rho hf z hp]
  have hcont : Continuous fun q : ℝ × ℝ => q.1 * f (rimPt z q.1 q.2) :=
    continuous_fst.mul (hf.comp (continuous_rimPt_prod z))
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  have hint : IntegrableOn (fun q : ℝ × ℝ => q.1 * f (rimPt z q.1 q.2))
      (uIoc 0 p ×ˢ uIoc (-π) π) := by
    rw [uIoc_of_le hp, uIoc_of_le hpi]
    exact (hcont.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := 0) (b := p)).prod (isCompact_Icc (a := -π) (b := π)))).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact intervalIntegral_intervalIntegral_swap (F := fun ρ φ => ρ * f (rimPt z ρ φ)) hint


private theorem mem_occulterDisk_slice_iff (z p x y : ℝ) (hy : |y| ≤ p) :
    ((x : ℂ) + (y : ℂ) * Complex.I) ∈ occulterDisk z p ↔
      x ∈ Icc (z - √(p ^ 2 - y ^ 2)) (z + √(p ^ 2 - y ^ 2)) := by
  have hD : 0 ≤ p ^ 2 - y ^ 2 := by
    have := sq_le_sq' (neg_le_of_abs_le hy) (le_of_abs_le hy)
    nlinarith
  have h1 : ((x : ℂ) + (y : ℂ) * Complex.I) ∈ occulterDisk z p ↔ (x - z) ^ 2 + y ^ 2 ≤ p ^ 2 := by
    unfold occulterDisk
    rw [Metric.mem_closedBall, dist_eq_norm]
    have e : ((x : ℂ) + (y : ℂ) * Complex.I) - (z : ℂ) =
        ((x - z : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
      push_cast; ring
    rw [e, ← sq_le_sq₀ (norm_nonneg _) (by linarith [abs_nonneg y]), Complex.sq_norm,
      Complex.normSq_add_mul_I]
  rw [h1, Set.mem_Icc]
  constructor
  · intro h
    have := Real.abs_le_sqrt (show (x - z) ^ 2 ≤ p ^ 2 - y ^ 2 by linarith)
    rw [abs_le] at this
    constructor <;> linarith [this.1, this.2]
  · rintro ⟨h1, h2⟩
    have h3 : |x - z| ≤ √(p ^ 2 - y ^ 2) := abs_le.2 ⟨by linarith, by linarith⟩
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs, Real.sq_sqrt hD] at h4
    linarith

private theorem not_mem_occulterDisk_slice (z p x y : ℝ) (hy : p < |y|) :
    ((x : ℂ) + (y : ℂ) * Complex.I) ∉ occulterDisk z p := by
  unfold occulterDisk
  rw [Metric.mem_closedBall, dist_eq_norm]
  intro h
  have : |y| ≤ ‖((x : ℂ) + (y : ℂ) * Complex.I) - (z : ℂ)‖ := by
    have e : ((x : ℂ) + (y : ℂ) * Complex.I) - (z : ℂ) =
        ((x - z : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
      push_cast; ring
    rw [e]
    have := Complex.abs_im_le_norm (((x - z : ℝ) : ℂ) + (y : ℂ) * Complex.I)
    simpa using this
  linarith

/-- Cartesian (horizontal-slice) form of a disk integral, for continuous `f` and `p ≥ 0`. -/
theorem integral_occulterDisk_cartesian {f : ℂ → ℝ} (hf : Continuous f) (z : ℝ) {p : ℝ}
    (hp : 0 ≤ p) :
    ∫ u in occulterDisk z p, f u =
      ∫ y in (-p)..p, ∫ x in (z - √(p ^ 2 - y ^ 2))..(z + √(p ^ 2 - y ^ 2)),
        f ((x : ℂ) + (y : ℂ) * Complex.I) := by
  set S := occulterDisk z p with hS
  have hSm : MeasurableSet S := measurableSet_closedBall
  have hI : Integrable (S.indicator f) volume :=
    (integrable_indicator_iff hSm).2
      (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  have hemb : MeasurableEmbedding (Complex.measurableEquivRealProd.symm) :=
    Complex.measurableEquivRealProd.symm.measurableEmbedding
  rw [← integral_indicator hSm, ← hmp.integral_comp']
  have hG : Integrable (fun q : ℝ × ℝ => S.indicator f (Complex.measurableEquivRealProd.symm q))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp.integrable_comp_emb hemb).2 hI
  rw [Measure.volume_eq_prod, integral_prod_symm _ hG]
  have hpt : ∀ x y : ℝ, Complex.measurableEquivRealProd.symm (x, y) =
      (x : ℂ) + (y : ℂ) * Complex.I := fun x y => by
    simp [Complex.mk_eq_add_mul_I]
  have hinner : ∀ y : ℝ, ∫ x, S.indicator f (Complex.measurableEquivRealProd.symm (x, y)) =
      (Icc (-p) p).indicator (fun y => ∫ x in (z - √(p ^ 2 - y ^ 2))..(z + √(p ^ 2 - y ^ 2)),
        f ((x : ℂ) + (y : ℂ) * Complex.I)) y := by
    intro y
    by_cases hy : y ∈ Icc (-p) p
    · have hy' : |y| ≤ p := abs_le.2 ⟨hy.1, hy.2⟩
      rw [Set.indicator_of_mem hy, intervalIntegral.integral_of_le
        (by linarith [Real.sqrt_nonneg (p ^ 2 - y ^ 2)]), ← integral_Icc_eq_integral_Ioc,
        ← integral_indicator measurableSet_Icc]
      congr 1
      funext x
      simp only [hpt]
      by_cases hx : x ∈ Icc (z - √(p ^ 2 - y ^ 2)) (z + √(p ^ 2 - y ^ 2))
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem]
        exact (mem_occulterDisk_slice_iff z p x y hy').2 hx
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem]
        exact fun h => hx ((mem_occulterDisk_slice_iff z p x y hy').1 h)
    · have hy' : p < |y| := by
        by_contra h
        exact hy (abs_le.1 (not_lt.1 h) |> fun h => ⟨h.1, h.2⟩)
      rw [Set.indicator_of_notMem hy]
      have : ∀ x : ℝ, S.indicator f (Complex.measurableEquivRealProd.symm (x, y)) = 0 := by
        intro x
        rw [hpt]
        exact Set.indicator_of_notMem (not_mem_occulterDisk_slice z p x y hy') _
      rw [integral_congr_ae (Filter.Eventually.of_forall this), integral_zero]
  simp only [hinner]
  rw [integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le (by linarith),
    ← integral_Icc_eq_integral_Ioc]


private theorem continuous_rimPt_phi (z p : ℝ) : Continuous fun φ : ℝ => rimPt z p φ := by
  unfold rimPt
  fun_prop

private theorem rimPt_eq_re_im (z p φ : ℝ) :
    rimPt z p φ = ((z + p * Real.cos φ : ℝ) : ℂ) + ((p * Real.sin φ : ℝ) : ℂ) * Complex.I := by
  unfold rimPt
  push_cast
  ring

private theorem rimPt_pi_sub (z p φ : ℝ) :
    rimPt z p (π - φ) =
      ((z - p * Real.cos φ : ℝ) : ℂ) + ((p * Real.sin φ : ℝ) : ℂ) * Complex.I := by
  rw [rimPt_eq_re_im, Real.cos_pi_sub, Real.sin_pi_sub]
  congr 3
  ring

/-- Boundary form of the slice derivative: substitute `y = p sin φ`. -/
theorem integral_slice_boundary_eq_rim {f : ℂ → ℝ} (hf : Continuous f) (z : ℝ) {p : ℝ}
    (hp : 0 < p) :
    ∫ y in (-p)..p, (f (((z + √(p ^ 2 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I) -
        f (((z - √(p ^ 2 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      p * ∫ φ in (-π)..π, f (rimPt z p φ) * Real.cos φ := by
  set G : ℝ → ℝ := fun y => f (((z + √(p ^ 2 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I) -
        f (((z - √(p ^ 2 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I) with hG
  have hGc : Continuous G := by
    rw [hG]
    refine Continuous.sub (hf.comp ?_) (hf.comp ?_) <;> fun_prop
  set F : ℝ → ℝ := fun φ => f (rimPt z p φ) * Real.cos φ with hF
  have hFc : Continuous F := (hf.comp (continuous_rimPt_phi z p)).mul Real.continuous_cos
  have hFper : Function.Periodic F (2 * π) := by
    intro φ
    simp only [hF, rimPt_add_two_pi, Real.cos_add_two_pi]
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := -(π / 2)) (b := π / 2)
    (f := fun φ => p * Real.sin φ) (f' := fun φ => p * Real.cos φ) (g := G)
    (fun x _ => (Real.hasDerivAt_sin x).const_mul p)
    (by fun_prop) hGc
  rw [show p * Real.sin (-(π / 2)) = -p by simp, show p * Real.sin (π / 2) = p by simp] at hsub
  rw [← hsub]
  have hpt : ∀ φ ∈ uIcc (-(π / 2)) (π / 2),
      (G ∘ fun φ => p * Real.sin φ) φ * (p * Real.cos φ) = p * (F φ + F (π - φ)) := by
    intro φ hφ
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hφ
    have hcos : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨hφ.1, hφ.2⟩
    have hsq : √(p ^ 2 - (p * Real.sin φ) ^ 2) = p * Real.cos φ := by
      have : p ^ 2 - (p * Real.sin φ) ^ 2 = (p * Real.cos φ) ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq φ]
      rw [this, Real.sqrt_sq (by positivity)]
    simp only [Function.comp, hG, hsq, hF]
    rw [rimPt_eq_re_im, ← rimPt_eq_re_im, rimPt_pi_sub, Real.cos_pi_sub]
    ring
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul]
  congr 1
  have hint : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b => hFc.intervalIntegrable a b
  have hF2 : IntervalIntegrable (fun φ : ℝ => F (π - φ)) volume (-(π / 2)) (π / 2) :=
    (hFc.comp (by fun_prop : Continuous fun φ : ℝ => π - φ)).intervalIntegrable _ _
  have hadd := intervalIntegral.integral_add (μ := volume) (a := -(π / 2)) (b := π / 2)
    (hint _ _) hF2
  rw [hadd, intervalIntegral.integral_comp_sub_left F π,
    show π - π / 2 = π / 2 by ring,
    intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  have h := hFper.intervalIntegral_add_eq (-(π / 2)) (-π)
  rw [show -π + 2 * π = π by ring, show -(π / 2) + 2 * π = π - -(π / 2) by ring] at h
  exact h


/-- **Reynolds transport in `p`** (any `z`, any regime). -/
theorem hasDerivAt_P_alpha_p_rim {α : ℝ} (hα : 0 < α) (z : ℝ) {p : ℝ} (hp : 0 < p) :
    HasDerivAt (fun q => P_alpha α z q)
      (p * ∫ φ in (0 : ℝ)..2 * π, muPow α (rimPt z p φ)) p := by
  set H : ℝ → ℝ := fun ρ => ∫ φ in (-π)..π, ρ * muPow α (rimPt z ρ φ) with hH
  have hm := continuous_muPow hα
  have hHc : Continuous H := by
    have hc : Continuous (Function.uncurry fun ρ φ : ℝ => ρ * muPow α (rimPt z ρ φ)) :=
      continuous_fst.mul (hm.comp (continuous_rimPt_prod z))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc (-π) π
  have hD : HasDerivAt (fun q : ℝ => ∫ ρ in (0 : ℝ)..q, H ρ) (H p) p :=
    (hHc.integral_hasStrictDerivAt 0 p).hasDerivAt
  have hev : (fun q => P_alpha α z q) =ᶠ[nhds p] fun q : ℝ => ∫ ρ in (0 : ℝ)..q, H ρ := by
    filter_upwards [Ioi_mem_nhds hp] with q hq
    rw [P_alpha_eq_integral_muPow hα, integral_occulterDisk_polar_rho hm z (le_of_lt hq)]
  refine (hD.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hH]
  simp only
  rw [intervalIntegral.integral_const_mul]
  congr 1
  exact integral_neg_pi_pi_eq_zero_two_pi _ (fun φ => by simp only [rimPt_add_two_pi])

/-- **Reynolds transport in `z`** (any `z`, any regime). -/
theorem hasDerivAt_P_alpha_z_rim {α : ℝ} (hα : 0 < α) (z : ℝ) {p : ℝ} (hp : 0 < p) :
    HasDerivAt (fun w => P_alpha α w p)
      (p * ∫ φ in (0 : ℝ)..2 * π, muPow α (rimPt z p φ) * Real.cos φ) z := by
  have hm := continuous_muPow hα
  set c : ℝ → ℝ := fun y => √(p ^ 2 - y ^ 2) with hc
  have hcc : Continuous c := by rw [hc]; fun_prop
  set g : ℝ → ℝ → ℝ := fun y x => muPow α ((x : ℂ) + (y : ℂ) * Complex.I) with hg
  have hgc : Continuous (Function.uncurry g) := by
    rw [hg]
    exact hm.comp (by fun_prop)
  set F : ℝ → ℝ → ℝ := fun w y => ∫ x in (w - c y)..(w + c y), g y x with hF
  set F' : ℝ → ℝ → ℝ := fun w y => muPow α (((w + c y : ℝ) : ℂ) + (y : ℂ) * Complex.I) -
      muPow α (((w - c y : ℝ) : ℂ) + (y : ℂ) * Complex.I) with hF'
  have hFeq : ∀ w y, F w y =
      (∫ x in (0 : ℝ)..(w + c y), g y x) - ∫ x in (0 : ℝ)..(w - c y), g y x := by
    intro w y
    rw [hF]
    simp only
    rw [intervalIntegral.integral_interval_sub_left]
    · exact (hgc.comp (by fun_prop : Continuous fun x : ℝ => (y, x))).intervalIntegrable _ _
    · exact (hgc.comp (by fun_prop : Continuous fun x : ℝ => (y, x))).intervalIntegrable _ _
  have hFc : ∀ w, Continuous (F w) := by
    intro w
    have e : F w = fun y => (∫ x in (0 : ℝ)..(w + c y), g y x) - ∫ x in (0 : ℝ)..(w - c y), g y x :=
      funext (hFeq w)
    rw [e]
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := 0) hgc
      (by fun_prop)).sub
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := 0) hgc
      (by fun_prop))
  have hF'c : Continuous (F' z) := by
    rw [hF']
    refine Continuous.sub (hm.comp ?_) (hm.comp ?_) <;> fun_prop
  have hdiff : ∀ w y, HasDerivAt (fun w => F w y) (F' w y) w := by
    intro w y
    have hy : ∀ t, HasDerivAt (fun t => ∫ x in (0 : ℝ)..t, g y x) (g y t) t := fun t =>
      ((hgc.comp (by fun_prop : Continuous fun x : ℝ => (y, x))).integral_hasStrictDerivAt
        0 t).hasDerivAt
    have h1 := (hy (w + c y)).comp_add_const w (c y)
    have h2 := (hy (w - c y)).comp_sub_const w (c y)
    have e : (fun w => F w y) = fun w => (∫ x in (0 : ℝ)..(w + c y), g y x) -
        ∫ x in (0 : ℝ)..(w - c y), g y x := funext fun w => hFeq w y
    rw [e]
    exact h1.sub h2
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := -p) (b := p) (F := F) (F' := F') (x₀ := z) (s := univ)
    (bound := fun _ => 2) Filter.univ_mem
    (Filter.Eventually.of_forall fun w => (hFc w).aestronglyMeasurable)
    ((hFc z).intervalIntegrable _ _) hF'c.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y _ w _ => by
      have h1 := muPow_nonneg α (((w + c y : ℝ) : ℂ) + (y : ℂ) * Complex.I)
      have h2 := muPow_nonneg α (((w - c y : ℝ) : ℂ) + (y : ℂ) * Complex.I)
      have h3 := muPow_le_one hα.le (((w + c y : ℝ) : ℂ) + (y : ℂ) * Complex.I)
      have h4 := muPow_le_one hα.le (((w - c y : ℝ) : ℂ) + (y : ℂ) * Complex.I)
      rw [hF', Real.norm_eq_abs, abs_le]
      constructor <;> linarith)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun y _ w _ => hdiff w y)
  have hP : (fun w => P_alpha α w p) = fun w => ∫ y in (-p)..p, F w y := by
    funext w
    rw [P_alpha_eq_integral_muPow hα, integral_occulterDisk_cartesian hm w hp.le]
  rw [hP]
  refine hres.2.congr_deriv ?_
  have := integral_slice_boundary_eq_rim hm z hp
  rw [hF']
  simp only
  rw [this]
  congr 1
  exact integral_neg_pi_pi_eq_zero_two_pi _
    (fun φ => by simp only [rimPt_add_two_pi, Real.cos_add_two_pi])


/-! ### Step 2: rim integrals as Gauss functions -/

/-- Rim intensity in half-angle form: `μ^α(rim) = (max (x - 4 z p t) 0)^{α/2}` at
`t = (1 + cos φ)/2`. -/
theorem muPow_rimPt (α z p φ : ℝ) :
    muPow α (rimPt z p φ) =
      (max (xVar z p - 4 * z * p * ((1 + Real.cos φ) / 2)) 0) ^ (α / 2) := by
  unfold muPow
  rw [norm_rimPt_sq, one_sub_rimS]

/-- `Β(3/2, b) = Β(1/2, b) / (2 b + 1)`. -/
theorem beta_three_halves {b : ℝ} (hb : 0 < b) :
    ProbabilityTheory.beta (3 / 2) b = ProbabilityTheory.beta (1 / 2) b / (2 * b + 1) := by
  have hbh : (0 : ℝ) < b + 1 / 2 := by linarith
  have hG1 : Real.Gamma (3 / 2) = 1 / 2 * Real.Gamma (1 / 2) := by
    have h := Real.Gamma_add_one (show (1 / 2 : ℝ) ≠ 0 by norm_num)
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h
    exact h
  have hG2 : Real.Gamma (3 / 2 + b) = (b + 1 / 2) * Real.Gamma (b + 1 / 2) := by
    have h := Real.Gamma_add_one hbh.ne'
    rw [show b + 1 / 2 + 1 = 3 / 2 + b by ring] at h
    exact h
  have hp1 := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  have hp2 := Real.Gamma_pos_of_pos hbh
  have hp3 := Real.Gamma_pos_of_pos hb
  unfold ProbabilityTheory.beta
  rw [hG1, hG2, show (1 / 2 : ℝ) + b = b + 1 / 2 by ring]
  field_simp

private theorem beta_half_half_eq_pi : ProbabilityTheory.beta (1 / 2) (1 / 2) = π := by
  unfold ProbabilityTheory.beta
  rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one, Real.Gamma_one_half_eq, div_one,
    Real.mul_self_sqrt Real.pi_pos.le]

/-- Euler's integral for `₂F₁` (real form, `0 < b < c`, `|x| < 1`). -/
private theorem euler_form (a b c x : ℝ) (hb : 0 < b) (hbc : b < c) (hx : |x| < 1) :
    ₂F₁ a b c x = (ProbabilityTheory.beta b (c - b))⁻¹ *
      ∫ t in (0 : ℝ)..1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a) := by
  rw [ordinaryHypergeometric_eq_eulerHyp a hb hbc hx]
  rfl

/-- Integrability of `t^{-1/2}(1-t)^{-1/2}(1-κt)^{α/2}` on `[0, 1]`. -/
private theorem intervalIntegrable_half_A (α κ : ℝ) (hκ : |κ| < 1) :
    IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
      (1 - κ * t) ^ (α / 2)) volume 0 1 := by
  have h := intervalIntegrable_eulerHyp_integrand (-α / 2) (b := 1 / 2) (c := 1) (x := κ)
    (by norm_num) (by norm_num) (abs_lt.mp hκ).2
  have hfun : (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
      (1 - κ * t) ^ (α / 2)) = (fun t : ℝ => t ^ ((1 : ℝ) / 2 - 1) *
      (1 - t) ^ ((1 : ℝ) - 1 / 2 - 1) * (1 - κ * t) ^ (-(-α / 2))) := by
    funext t
    rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num,
      show (1 : ℝ) - 1 / 2 - 1 = -(1 / 2) by norm_num, show -(-α / 2 : ℝ) = α / 2 by ring]
  rw [hfun]
  exact h

/-- Integrability of `t^{1/2}(1-t)^{-1/2}(1-κt)^{α/2}` on `[0, 1]`. -/
private theorem intervalIntegrable_half_B (α κ : ℝ) (hκ : |κ| < 1) :
    IntervalIntegrable (fun t : ℝ => t ^ (1 / 2 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ)) *
      (1 - κ * t) ^ (α / 2)) volume 0 1 := by
  have h := intervalIntegrable_eulerHyp_integrand (-α / 2) (b := 3 / 2) (c := 2) (x := κ)
    (by norm_num) (by norm_num) (abs_lt.mp hκ).2
  have hfun : (fun t : ℝ => t ^ (1 / 2 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ)) *
      (1 - κ * t) ^ (α / 2)) = (fun t : ℝ => t ^ ((3 : ℝ) / 2 - 1) *
      (1 - t) ^ ((2 : ℝ) - 3 / 2 - 1) * (1 - κ * t) ^ (-(-α / 2))) := by
    funext t
    rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num,
      show (2 : ℝ) - 3 / 2 - 1 = -(1 / 2) by norm_num, show -(-α / 2 : ℝ) = α / 2 by ring]
  rw [hfun]
  exact h

/-- `∫₀¹ t^{-1/2}(1-t)^{-1/2}(1-κt)^{α/2} dt = π ₂F₁(-α/2, 1/2; 1; κ)`. -/
private theorem integral_half_A_eq (α κ : ℝ) (hκ : |κ| < 1) :
    ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - κ * t) ^ (α / 2) =
      π * ₂F₁ (-α / 2 : ℝ) (1 / 2) 1 κ := by
  have hE := euler_form (-α / 2) (1 / 2) 1 κ (by norm_num) (by norm_num) hκ
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, beta_half_half_eq_pi] at hE
  have hI2 : ∫ t in (0 : ℝ)..1, t ^ ((1 : ℝ) / 2 - 1) * (1 - t) ^ ((1 : ℝ) / 2 - 1) *
      (1 - κ * t) ^ (-(-α / 2)) =
      ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - κ * t) ^ (α / 2) := by
    apply intervalIntegral.integral_congr
    intro t _
    simp only
    rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, show -(-α / 2 : ℝ) = α / 2 by ring]
  rw [hI2] at hE
  rw [hE, ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]

/-- `∫₀¹ t^{1/2}(1-t)^{-1/2}(1-κt)^{α/2} dt = (π/2) ₂F₁(-α/2, 3/2; 2; κ)`. -/
private theorem integral_half_B_eq (α κ : ℝ) (hκ : |κ| < 1) :
    ∫ t in (0 : ℝ)..1, t ^ (1 / 2 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - κ * t) ^ (α / 2) =
      π / 2 * ₂F₁ (-α / 2 : ℝ) (3 / 2) 2 κ := by
  have hE := euler_form (-α / 2) (3 / 2) 2 κ (by norm_num) (by norm_num) hκ
  have hb32 : ProbabilityTheory.beta (3 / 2) (2 - 3 / 2) = π / 2 := by
    rw [show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num, beta_three_halves (by norm_num),
      beta_half_half_eq_pi]
    norm_num
  rw [hb32] at hE
  have hI2 : ∫ t in (0 : ℝ)..1, t ^ ((3 : ℝ) / 2 - 1) * (1 - t) ^ ((2 : ℝ) - 3 / 2 - 1) *
      (1 - κ * t) ^ (-(-α / 2)) =
      ∫ t in (0 : ℝ)..1, t ^ (1 / 2 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - κ * t) ^ (α / 2) := by
    apply intervalIntegral.integral_congr
    intro t _
    simp only
    rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, show (2 : ℝ) - 3 / 2 - 1 = -(1 / 2) by norm_num,
      show -(-α / 2 : ℝ) = α / 2 by ring]
  rw [hI2] at hE
  rw [hE, ← mul_assoc, mul_inv_cancel₀ (div_ne_zero Real.pi_ne_zero two_ne_zero), one_mul]

/-- Interior rim integral: `∫₀^{2π} μ^α dφ = 2π x^{α/2} ₂F₁(-α/2, 1/2; 1; κ)`. -/
theorem rim_integral_interior {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hz : 0 ≤ z)
    (hzp : z + p < 1) :
    ∫ φ in (0 : ℝ)..2 * π, muPow α (rimPt z p φ) =
      2 * π * xVar z p ^ (α / 2) * ₂F₁ (-α / 2 : ℝ) (1 / 2) 1 (kappaVar z p) := by
  have hx : 0 < xVar z p := by unfold xVar; nlinarith
  have hxk : xVar z p * kappaVar z p = 4 * z * p := by
    unfold kappaVar; field_simp
  have hκ0 : 0 ≤ kappaVar z p := by unfold kappaVar; positivity
  have hκ1 : kappaVar z p < 1 := by
    unfold kappaVar
    rw [div_lt_one hx]
    unfold xVar
    nlinarith
  have hκ : |kappaVar z p| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hg : ContinuousOn (fun t : ℝ => (max (xVar z p - 4 * z * p * t) 0) ^ (α / 2)) (Icc 0 1) :=
    (((by fun_prop : Continuous fun t : ℝ => max (xVar z p - 4 * z * p * t) 0)).rpow_const
      (fun _ => Or.inr (by linarith))).continuousOn
  have hhalf := integral_half_angle_sub
    (fun t : ℝ => (max (xVar z p - 4 * z * p * t) 0) ^ (α / 2)) hg
  beta_reduce at hhalf
  simp only [muPow_rimPt]
  rw [hhalf]
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, (max (xVar z p - 4 * z * p * t) 0) ^ (α / 2) =
      xVar z p ^ (α / 2) * (1 - kappaVar z p * t) ^ (α / 2) := by
    intro t ht
    have h1 : 0 ≤ 1 - kappaVar z p * t := by
      have : kappaVar z p * t ≤ kappaVar z p * 1 := mul_le_mul_of_nonneg_left ht.2 hκ0
      linarith
    have e : xVar z p - 4 * z * p * t = xVar z p * (1 - kappaVar z p * t) := by
      linear_combination t * hxk
    rw [e, max_eq_left (mul_nonneg hx.le h1), Real.mul_rpow hx.le h1]
  have hI : ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
      (max (xVar z p - 4 * z * p * t) 0) ^ (α / 2) =
      xVar z p ^ (α / 2) * ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
        (1 - kappaVar z p * t) ^ (α / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    simp only
    rw [hpt t ht]
    ring
  rw [hI, integral_half_A_eq α (kappaVar z p) hκ]
  ring

/-- Interior rim integral with `cos φ = 2 cos²(φ/2) - 1`. -/
theorem rim_integral_cos_interior {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hz : 0 ≤ z)
    (hzp : z + p < 1) :
    ∫ φ in (0 : ℝ)..2 * π, muPow α (rimPt z p φ) * Real.cos φ =
      2 * π * xVar z p ^ (α / 2) *
        (₂F₁ (-α / 2 : ℝ) (3 / 2) 2 (kappaVar z p) -
          ₂F₁ (-α / 2 : ℝ) (1 / 2) 1 (kappaVar z p)) := by
  have hx : 0 < xVar z p := by unfold xVar; nlinarith
  have hxk : xVar z p * kappaVar z p = 4 * z * p := by
    unfold kappaVar; field_simp
  have hκ0 : 0 ≤ kappaVar z p := by unfold kappaVar; positivity
  have hκ1 : kappaVar z p < 1 := by
    unfold kappaVar
    rw [div_lt_one hx]
    unfold xVar
    nlinarith
  have hκ : |kappaVar z p| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hg : ContinuousOn
      (fun t : ℝ => (2 * t - 1) * (max (xVar z p - 4 * z * p * t) 0) ^ (α / 2)) (Icc 0 1) :=
    ((by fun_prop : Continuous fun t : ℝ => 2 * t - 1).mul
      ((by fun_prop : Continuous fun t : ℝ => max (xVar z p - 4 * z * p * t) 0).rpow_const
        (fun _ => Or.inr (by linarith)))).continuousOn
  have hhalf := integral_half_angle_sub
    (fun t : ℝ => (2 * t - 1) * (max (xVar z p - 4 * z * p * t) 0) ^ (α / 2)) hg
  beta_reduce at hhalf
  have hcongr : ∫ φ in (0 : ℝ)..2 * π, muPow α (rimPt z p φ) * Real.cos φ =
      ∫ φ in (0 : ℝ)..2 * π, (2 * ((1 + Real.cos φ) / 2) - 1) *
        (max (xVar z p - 4 * z * p * ((1 + Real.cos φ) / 2)) 0) ^ (α / 2) := by
    apply intervalIntegral.integral_congr
    intro φ _
    simp only [muPow_rimPt]
    ring
  rw [hcongr, hhalf]
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, (max (xVar z p - 4 * z * p * t) 0) ^ (α / 2) =
      xVar z p ^ (α / 2) * (1 - kappaVar z p * t) ^ (α / 2) := by
    intro t ht
    have h1 : 0 ≤ 1 - kappaVar z p * t := by
      have : kappaVar z p * t ≤ kappaVar z p * 1 := mul_le_mul_of_nonneg_left ht.2 hκ0
      linarith
    have e : xVar z p - 4 * z * p * t = xVar z p * (1 - kappaVar z p * t) := by
      linear_combination t * hxk
    rw [e, max_eq_left (mul_nonneg hx.le h1), Real.mul_rpow hx.le h1]
  have hsq : ∀ t ∈ Icc (0 : ℝ) 1, t ^ (1 / 2 : ℝ) = t ^ (-(1 / 2 : ℝ)) * t := by
    intro t ht
    conv_lhs => rw [show (1 / 2 : ℝ) = -(1 / 2) + 1 by norm_num]
    rw [Real.rpow_add' ht.1 (by norm_num), Real.rpow_one]
  have hB := intervalIntegrable_half_B α (kappaVar z p) hκ
  have hA := intervalIntegrable_half_A α (kappaVar z p) hκ
  have hcomb : ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
      ((2 * t - 1) * (max (xVar z p - 4 * z * p * t) 0) ^ (α / 2)) =
      xVar z p ^ (α / 2) * (2 * (∫ t in (0 : ℝ)..1, t ^ (1 / 2 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ)) *
        (1 - kappaVar z p * t) ^ (α / 2)) -
        ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
        (1 - kappaVar z p * t) ^ (α / 2)) := by
    calc _ = ∫ t in (0 : ℝ)..1, xVar z p ^ (α / 2) *
          (2 * (t ^ (1 / 2 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - kappaVar z p * t) ^ (α / 2)) -
            t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - kappaVar z p * t) ^ (α / 2)) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le zero_le_one] at ht
          simp only
          rw [hpt t ht, hsq t ht]
          ring
      _ = xVar z p ^ (α / 2) * ∫ t in (0 : ℝ)..1,
          (2 * (t ^ (1 / 2 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - kappaVar z p * t) ^ (α / 2)) -
            t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - kappaVar z p * t) ^ (α / 2)) :=
          intervalIntegral.integral_const_mul _ _
      _ = _ := by
          rw [intervalIntegral.integral_sub (hB.const_mul 2) hA,
            intervalIntegral.integral_const_mul]
  rw [hcomb, integral_half_B_eq α (kappaVar z p) hκ, integral_half_A_eq α (kappaVar z p) hκ]
  ring

/-- Limb scaling `t = k τ`: `∫₀¹ t^{-1/2}(1-t)^{-1/2} (max(x - 4zpt) 0)^{a} dt
= √k x^{a} ∫₀¹ τ^{-1/2} (1-τ)^{a} (1-kτ)^{-1/2} dτ` for `0 < k < 1`. -/
theorem limb_scaling {a z p : ℝ} (ha : 0 < a) (hp : 0 < p) (hz : 0 < z) (h1 : 1 - p < z)
    (h2 : z < 1 + p) (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 1)) :
    ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
        ((max (xVar z p - 4 * z * p * t) 0) ^ a * g t) =
      √(kVar z p) * xVar z p ^ a * ∫ τ in (0 : ℝ)..1, τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ a *
        (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ)) * g (kVar z p * τ) := by
  by_cases hx : 0 < xVar z p
  · have hp0 : 0 < 4 * z * p := by positivity
    have hk0 : 0 < kVar z p := div_pos hx hp0
    have hk4 : 4 * z * p * kVar z p = xVar z p := by
      unfold kVar
      field_simp
    have hk1 : kVar z p < 1 := by
      have : xVar z p < 4 * z * p := by unfold xVar; nlinarith
      unfold kVar
      rw [div_lt_one hp0]
      exact this
    have hH : ContinuousOn (fun t : ℝ => (max (xVar z p - 4 * z * p * t) 0) ^ a * g t) (Icc 0 1) :=
      ((by fun_prop : Continuous fun t : ℝ => max (xVar z p - 4 * z * p * t) 0).rpow_const
        (fun _ => Or.inr ha.le)).continuousOn.mul hg
    have hbase : IntervalIntegrable
        (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
      have h := intervalIntegrable_half_A 0 0 (by norm_num)
      simpa using h
    have hF := hbase.mul_continuousOn hH
    have hk_mem : kVar z p ∈ uIcc (0 : ℝ) 1 := Set.mem_uIcc_of_le hk0.le hk1.le
    have h0k := hF.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hk_mem)
    have hk1' := hF.mono_set (Set.uIcc_subset_uIcc hk_mem Set.right_mem_uIcc)
    have hzero : ∫ t in kVar z p..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
        ((max (xVar z p - 4 * z * p * t) 0) ^ a * g t) = 0 := by
      have : ∫ t in kVar z p..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
          ((max (xVar z p - 4 * z * p * t) 0) ^ a * g t) = ∫ t in kVar z p..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hk1.le] at ht
        have hmax : max (xVar z p - 4 * z * p * t) 0 = 0 := by
          apply max_eq_right
          have := mul_le_mul_of_nonneg_left ht.1 hp0.le
          linarith
        simp only [hmax, Real.zero_rpow ha.ne', zero_mul, mul_zero]
      rw [this, intervalIntegral.integral_zero]
    have hsplit : ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
        ((max (xVar z p - 4 * z * p * t) 0) ^ a * g t) =
        ∫ t in (0 : ℝ)..kVar z p, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
        ((max (xVar z p - 4 * z * p * t) 0) ^ a * g t) := by
      have h := intervalIntegral.integral_add_adjacent_intervals h0k hk1'
      rw [hzero, add_zero] at h
      exact h.symm
    have hscale := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
      (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
        ((max (xVar z p - 4 * z * p * t) 0) ^ a * g t)) hk0.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hscale
    have hA : ∫ t in (0 : ℝ)..kVar z p, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
        ((max (xVar z p - 4 * z * p * t) 0) ^ a * g t) =
        kVar z p * ∫ τ in (0 : ℝ)..1, (kVar z p * τ) ^ (-(1 / 2 : ℝ)) *
          (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ)) *
          ((max (xVar z p - 4 * z * p * (kVar z p * τ)) 0) ^ a * g (kVar z p * τ)) := by
      rw [hscale, ← mul_assoc, mul_inv_cancel₀ hk0.ne', one_mul]
    have hpt : ∀ τ ∈ Icc (0 : ℝ) 1,
        (kVar z p * τ) ^ (-(1 / 2 : ℝ)) * (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ)) *
          ((max (xVar z p - 4 * z * p * (kVar z p * τ)) 0) ^ a * g (kVar z p * τ)) =
        kVar z p ^ (-(1 / 2 : ℝ)) * (xVar z p ^ a *
          (τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ a * (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ)) *
            g (kVar z p * τ))) := by
      intro τ hτ
      have hτ1 : 0 ≤ 1 - τ := by linarith [hτ.2]
      have e1 : xVar z p - 4 * z * p * (kVar z p * τ) = xVar z p * (1 - τ) := by
        linear_combination (-τ) * hk4
      rw [e1, max_eq_left (mul_nonneg hx.le hτ1), Real.mul_rpow hx.le hτ1,
        Real.mul_rpow hk0.le hτ.1]
      ring
    have hfin : ∫ τ in (0 : ℝ)..1, (kVar z p * τ) ^ (-(1 / 2 : ℝ)) *
          (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ)) *
          ((max (xVar z p - 4 * z * p * (kVar z p * τ)) 0) ^ a * g (kVar z p * τ)) =
        kVar z p ^ (-(1 / 2 : ℝ)) * (xVar z p ^ a *
          ∫ τ in (0 : ℝ)..1, τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ a *
            (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ)) * g (kVar z p * τ)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro τ hτ
      rw [Set.uIcc_of_le zero_le_one] at hτ
      simp only
      exact hpt τ hτ
    have hkey : √(kVar z p) = kVar z p * kVar z p ^ (-(1 / 2 : ℝ)) := by
      have h := Real.rpow_add hk0 1 (-(1 / 2 : ℝ))
      rw [Real.rpow_one] at h
      rw [Real.sqrt_eq_rpow, ← h]
      norm_num
    rw [hsplit, hA, hfin, hkey]
    ring
  · push_neg at hx
    have hk : kVar z p ≤ 0 := by
      unfold kVar
      exact div_nonpos_of_nonpos_of_nonneg hx (by positivity)
    rw [Real.sqrt_eq_zero'.mpr hk, zero_mul, zero_mul]
    have : ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
        ((max (xVar z p - 4 * z * p * t) 0) ^ a * g t) = ∫ t in (0 : ℝ)..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hmax : max (xVar z p - 4 * z * p * t) 0 = 0 := by
        apply max_eq_right
        have := mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * z * p) ht.1
        linarith
      simp only [hmax, Real.zero_rpow ha.ne', zero_mul, mul_zero]
    rw [this, intervalIntegral.integral_zero]

/-- Integrability of `τ^{-1/2}(1-τ)^{α/2}(1-kτ)^{-1/2}` on `[0, 1]` (`k < 1`, `α > 0`). -/
private theorem intervalIntegrable_limb_A {α k : ℝ} (hα : 0 < α) (hk : k < 1) :
    IntervalIntegrable (fun τ : ℝ => τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2) *
      (1 - k * τ) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
  have h := intervalIntegrable_eulerHyp_integrand (1 / 2) (b := 1 / 2) (c := α / 2 + 3 / 2)
    (x := k) (by norm_num) (by linarith) hk
  have hfun : (fun τ : ℝ => τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2) *
      (1 - k * τ) ^ (-(1 / 2 : ℝ))) = (fun τ : ℝ => τ ^ ((1 : ℝ) / 2 - 1) *
      (1 - τ) ^ (α / 2 + 3 / 2 - 1 / 2 - 1) * (1 - k * τ) ^ (-(1 / 2 : ℝ))) := by
    funext τ
    rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, show α / 2 + 3 / 2 - 1 / 2 - 1 = α / 2 by ring]
  rw [hfun]
  exact h

/-- Integrability of `τ^{1/2}(1-τ)^{α/2}(1-kτ)^{-1/2}` on `[0, 1]` (`k < 1`, `α > 0`). -/
private theorem intervalIntegrable_limb_B {α k : ℝ} (hα : 0 < α) (hk : k < 1) :
    IntervalIntegrable (fun τ : ℝ => τ ^ (1 / 2 : ℝ) * (1 - τ) ^ (α / 2) *
      (1 - k * τ) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
  have h := intervalIntegrable_eulerHyp_integrand (1 / 2) (b := 3 / 2) (c := α / 2 + 5 / 2)
    (x := k) (by norm_num) (by linarith) hk
  have hfun : (fun τ : ℝ => τ ^ (1 / 2 : ℝ) * (1 - τ) ^ (α / 2) *
      (1 - k * τ) ^ (-(1 / 2 : ℝ))) = (fun τ : ℝ => τ ^ ((3 : ℝ) / 2 - 1) *
      (1 - τ) ^ (α / 2 + 5 / 2 - 3 / 2 - 1) * (1 - k * τ) ^ (-(1 / 2 : ℝ))) := by
    funext τ
    rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num,
      show α / 2 + 5 / 2 - 3 / 2 - 1 = α / 2 by ring]
  rw [hfun]
  exact h

/-- `∫₀¹ τ^{-1/2}(1-τ)^{α/2}(1-kτ)^{-1/2} dτ = Β(1/2, α/2+1) ₂F₁(1/2, 1/2; (α+3)/2; k)`. -/
private theorem limb_int_A {α k : ℝ} (hα : 0 < α) (hk : |k| < 1) :
    ∫ τ in (0 : ℝ)..1, τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2) * (1 - k * τ) ^ (-(1 / 2 : ℝ)) =
      ProbabilityTheory.beta (1 / 2) (α / 2 + 1) * ₂F₁ (1 / 2 : ℝ) (1 / 2) ((α + 3) / 2) k := by
  have hβ : 0 < ProbabilityTheory.beta (1 / 2) (α / 2 + 1) := by
    unfold ProbabilityTheory.beta
    exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by norm_num))
      (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith))
  have he := euler_form (1 / 2) (1 / 2) ((α + 3) / 2) k (by norm_num) (by linarith) hk
  have hb : ProbabilityTheory.beta (1 / 2) ((α + 3) / 2 - 1 / 2) =
      ProbabilityTheory.beta (1 / 2) (α / 2 + 1) := by
    congr 1
    ring
  have hI : ∫ τ in (0 : ℝ)..1, τ ^ ((1 : ℝ) / 2 - 1) * (1 - τ) ^ ((α + 3) / 2 - 1 / 2 - 1) *
      (1 - k * τ) ^ (-(1 / 2 : ℝ)) =
      ∫ τ in (0 : ℝ)..1, τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2) * (1 - k * τ) ^ (-(1 / 2 : ℝ)) := by
    apply intervalIntegral.integral_congr
    intro τ _
    simp only
    rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, show (α + 3) / 2 - 1 / 2 - 1 = α / 2 by ring]
  rw [hb, hI] at he
  rw [he, ← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]

/-- `∫₀¹ τ^{1/2}(1-τ)^{α/2}(1-kτ)^{-1/2} dτ = Β(1/2, α/2+1)/(α+3) ₂F₁(1/2, 3/2; (α+5)/2; k)`. -/
private theorem limb_int_B {α k : ℝ} (hα : 0 < α) (hk : |k| < 1) :
    ∫ τ in (0 : ℝ)..1, τ ^ (1 / 2 : ℝ) * (1 - τ) ^ (α / 2) * (1 - k * τ) ^ (-(1 / 2 : ℝ)) =
      ProbabilityTheory.beta (1 / 2) (α / 2 + 1) / (α + 3) *
        ₂F₁ (1 / 2 : ℝ) (3 / 2) ((α + 5) / 2) k := by
  have hβ : 0 < ProbabilityTheory.beta (1 / 2) (α / 2 + 1) := by
    unfold ProbabilityTheory.beta
    exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by norm_num))
      (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith))
  have he := euler_form (1 / 2) (3 / 2) ((α + 5) / 2) k (by norm_num) (by linarith) hk
  have hb : ProbabilityTheory.beta (3 / 2) ((α + 5) / 2 - 3 / 2) =
      ProbabilityTheory.beta (1 / 2) (α / 2 + 1) / (α + 3) := by
    rw [show (α + 5) / 2 - 3 / 2 = α / 2 + 1 by ring,
      beta_three_halves (show (0 : ℝ) < α / 2 + 1 by linarith)]
    congr 1
    ring
  have hI : ∫ τ in (0 : ℝ)..1, τ ^ ((3 : ℝ) / 2 - 1) * (1 - τ) ^ ((α + 5) / 2 - 3 / 2 - 1) *
      (1 - k * τ) ^ (-(1 / 2 : ℝ)) =
      ∫ τ in (0 : ℝ)..1, τ ^ (1 / 2 : ℝ) * (1 - τ) ^ (α / 2) * (1 - k * τ) ^ (-(1 / 2 : ℝ)) := by
    apply intervalIntegral.integral_congr
    intro τ _
    simp only
    rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, show (α + 5) / 2 - 3 / 2 - 1 = α / 2 by ring]
  rw [hb, hI] at he
  have hne : ProbabilityTheory.beta (1 / 2) (α / 2 + 1) / (α + 3) ≠ 0 :=
    div_ne_zero hβ.ne' (by linarith)
  rw [he, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Limb rim integral: `∫₀^{2π} μ^α dφ = 2 √k x^{α/2} Β(1/2, α/2+1) ₂F₁(1/2, 1/2; (α+3)/2; k)`. -/
theorem rim_integral_limb {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hz : 0 < z) (h1 : 1 - p < z)
    (h2 : z < 1 + p) :
    ∫ φ in (0 : ℝ)..2 * π, muPow α (rimPt z p φ) =
      2 * xVar z p ^ (α / 2) * √(kVar z p) * ProbabilityTheory.beta (1 / 2) (α / 2 + 1) *
        ₂F₁ (1 / 2 : ℝ) (1 / 2) ((α + 3) / 2) (kVar z p) := by
  have hg : ContinuousOn (fun t : ℝ => (max (xVar z p - 4 * z * p * t) 0) ^ (α / 2)) (Icc 0 1) :=
    (((by fun_prop : Continuous fun t : ℝ => max (xVar z p - 4 * z * p * t) 0)).rpow_const
      (fun _ => Or.inr (by linarith))).continuousOn
  have hhalf := integral_half_angle_sub
    (fun t : ℝ => (max (xVar z p - 4 * z * p * t) 0) ^ (α / 2)) hg
  beta_reduce at hhalf
  have hls := limb_scaling (a := α / 2) (by linarith) hp hz h1 h2 (fun _ => (1 : ℝ))
    continuousOn_const
  beta_reduce at hls
  simp only [mul_one] at hls
  simp only [muPow_rimPt]
  rw [hhalf, hls]
  by_cases hk : 0 < kVar z p
  · have hk1 : kVar z p < 1 := by
      have hzp1 : 1 < z + p := by linarith
      have : xVar z p < 4 * z * p := by unfold xVar; nlinarith
      unfold kVar
      rw [div_lt_one (by positivity)]
      exact this
    rw [limb_int_A hα (abs_lt.mpr ⟨by linarith, hk1⟩)]
    ring
  · rw [Real.sqrt_eq_zero'.mpr (not_lt.mp hk)]
    ring

/-- Limb rim integral with `cos φ` (corrected factor `2k/(α + 3)`). -/
theorem rim_integral_cos_limb {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hz : 0 < z)
    (h1 : 1 - p < z) (h2 : z < 1 + p) :
    ∫ φ in (0 : ℝ)..2 * π, muPow α (rimPt z p φ) * Real.cos φ =
      2 * xVar z p ^ (α / 2) * √(kVar z p) * ProbabilityTheory.beta (1 / 2) (α / 2 + 1) *
        (2 * kVar z p / (α + 3) * ₂F₁ (1 / 2 : ℝ) (3 / 2) ((α + 5) / 2) (kVar z p) -
          ₂F₁ (1 / 2 : ℝ) (1 / 2) ((α + 3) / 2) (kVar z p)) := by
  have hg : ContinuousOn
      (fun t : ℝ => (2 * t - 1) * (max (xVar z p - 4 * z * p * t) 0) ^ (α / 2)) (Icc 0 1) :=
    ((by fun_prop : Continuous fun t : ℝ => 2 * t - 1).mul
      ((by fun_prop : Continuous fun t : ℝ => max (xVar z p - 4 * z * p * t) 0).rpow_const
        (fun _ => Or.inr (by linarith)))).continuousOn
  have hhalf := integral_half_angle_sub
    (fun t : ℝ => (2 * t - 1) * (max (xVar z p - 4 * z * p * t) 0) ^ (α / 2)) hg
  beta_reduce at hhalf
  have hcongr : ∫ φ in (0 : ℝ)..2 * π, muPow α (rimPt z p φ) * Real.cos φ =
      ∫ φ in (0 : ℝ)..2 * π, (2 * ((1 + Real.cos φ) / 2) - 1) *
        (max (xVar z p - 4 * z * p * ((1 + Real.cos φ) / 2)) 0) ^ (α / 2) := by
    apply intervalIntegral.integral_congr
    intro φ _
    simp only [muPow_rimPt]
    ring
  rw [hcongr, hhalf]
  have hswap : ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
      ((2 * t - 1) * (max (xVar z p - 4 * z * p * t) 0) ^ (α / 2)) =
      ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
      ((max (xVar z p - 4 * z * p * t) 0) ^ (α / 2) * (2 * t - 1)) := by
    apply intervalIntegral.integral_congr
    intro t _
    simp only
    ring
  rw [hswap]
  have hgc : ContinuousOn (fun t : ℝ => 2 * t - 1) (Icc 0 1) :=
    (by fun_prop : Continuous fun t : ℝ => 2 * t - 1).continuousOn
  have hls := limb_scaling (a := α / 2) (by linarith) hp hz h1 h2 (fun t : ℝ => 2 * t - 1) hgc
  beta_reduce at hls
  rw [hls]
  by_cases hk : 0 < kVar z p
  · have hk1 : kVar z p < 1 := by
      have hzp1 : 1 < z + p := by linarith
      have : xVar z p < 4 * z * p := by unfold xVar; nlinarith
      unfold kVar
      rw [div_lt_one (by positivity)]
      exact this
    have hsq : ∀ τ ∈ Icc (0 : ℝ) 1, τ ^ (1 / 2 : ℝ) = τ ^ (-(1 / 2 : ℝ)) * τ := by
      intro τ hτ
      conv_lhs => rw [show (1 / 2 : ℝ) = -(1 / 2) + 1 by norm_num]
      rw [Real.rpow_add' hτ.1 (by norm_num), Real.rpow_one]
    have habs : |kVar z p| < 1 := abs_lt.mpr ⟨by linarith, hk1⟩
    have hA := intervalIntegrable_limb_A hα hk1
    have hB := intervalIntegrable_limb_B hα hk1
    have hsplit : ∫ τ in (0 : ℝ)..1, τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2) *
        (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ)) * (2 * (kVar z p * τ) - 1) =
        2 * kVar z p * (∫ τ in (0 : ℝ)..1, τ ^ (1 / 2 : ℝ) * (1 - τ) ^ (α / 2) *
          (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ))) -
        ∫ τ in (0 : ℝ)..1, τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2) *
          (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ)) := by
      have h1' : ∫ τ in (0 : ℝ)..1, τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2) *
          (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ)) * (2 * (kVar z p * τ) - 1) =
          ∫ τ in (0 : ℝ)..1, (2 * kVar z p * (τ ^ (1 / 2 : ℝ) * (1 - τ) ^ (α / 2) *
            (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ))) -
            τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2) * (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ))) := by
        apply intervalIntegral.integral_congr
        intro τ hτ
        rw [Set.uIcc_of_le zero_le_one] at hτ
        simp only
        rw [hsq τ hτ]
        ring
      rw [h1', intervalIntegral.integral_sub (hB.const_mul _) hA,
        intervalIntegral.integral_const_mul]
    rw [hsplit, limb_int_A hα habs, limb_int_B hα habs]
    ring
  · rw [Real.sqrt_eq_zero'.mpr (not_lt.mp hk)]
    ring

/-! ### `P_α`: Eqs. (261)–(264) interior and (268)–(274) limb -/

/-- **Eq. (261)**: `∂P_α/∂p` inside the stellar disk. -/
theorem hasDerivAt_P_alpha_p_interior {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hz : 0 ≤ z)
    (hzp : z + p < 1) :
    HasDerivAt (fun q => P_alpha α z q)
      (2 * π * p * xVar z p ^ (α / 2) * ₂F₁ (-α / 2 : ℝ) (1 / 2) 1 (kappaVar z p)) p := by
  refine (hasDerivAt_P_alpha_p_rim hα z hp).congr_deriv ?_
  rw [rim_integral_interior hα hp hz hzp]
  ring

/-- **Eq. (264)**: `∂P_α/∂z` inside the stellar disk. -/
theorem hasDerivAt_P_alpha_z_interior {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hz : 0 ≤ z)
    (hzp : z + p < 1) :
    HasDerivAt (fun w => P_alpha α w p)
      (2 * π * p * xVar z p ^ (α / 2) *
        (₂F₁ (-α / 2 : ℝ) (3 / 2) 2 (kappaVar z p) -
          ₂F₁ (-α / 2 : ℝ) (1 / 2) 1 (kappaVar z p))) z := by
  refine (hasDerivAt_P_alpha_z_rim hα z hp).congr_deriv ?_
  rw [rim_integral_cos_interior hα hp hz hzp]
  ring

/-- **Eq. (268)**: `∂P_α/∂p` across the stellar limb. -/
theorem hasDerivAt_P_alpha_p_limb {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hz : 0 < z)
    (h1 : 1 - p < z) (h2 : z < 1 + p) :
    HasDerivAt (fun q => P_alpha α z q)
      (2 * p * xVar z p ^ (α / 2) * √(kVar z p) * ProbabilityTheory.beta (1 / 2) (α / 2 + 1) *
        ₂F₁ (1 / 2 : ℝ) (1 / 2) ((α + 3) / 2) (kVar z p)) p := by
  refine (hasDerivAt_P_alpha_p_rim hα z hp).congr_deriv ?_
  rw [rim_integral_limb hα hp hz h1 h2]
  ring

/-- **Eq. (274), corrected**: `∂P_α/∂z` across the stellar limb (factor `2k/(α + 3)`). -/
theorem hasDerivAt_P_alpha_z_limb {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hz : 0 < z)
    (h1 : 1 - p < z) (h2 : z < 1 + p) :
    HasDerivAt (fun w => P_alpha α w p)
      (2 * p * xVar z p ^ (α / 2) * √(kVar z p) * ProbabilityTheory.beta (1 / 2) (α / 2 + 1) *
        (2 * kVar z p / (α + 3) * ₂F₁ (1 / 2 : ℝ) (3 / 2) ((α + 5) / 2) (kVar z p) -
          ₂F₁ (1 / 2 : ℝ) (1 / 2) ((α + 3) / 2) (kVar z p))) z := by
  refine (hasDerivAt_P_alpha_z_rim hα z hp).congr_deriv ?_
  rw [rim_integral_cos_limb hα hp hz h1 h2]
  ring

/-! ### `D_α` inside the stellar disk -/

/-- `D_α = (π p²)⁻¹ P_α` whenever the occulter lies in the stellar disk. -/
private theorem D_alpha_eq_inv_mul_P_alpha {α w p : ℝ} (hw : |w| + p ≤ 1) :
    D_alpha α w p = (π * p ^ 2)⁻¹ * P_alpha α w p := by
  unfold D_alpha diskAvg P_alpha
  rw [occultedRegion_eq_occulterDisk hw]

/-- `∂D_α/∂z = (π p²)⁻¹ ∂P_α/∂z` while `|z| + p < 1`. -/
theorem hasDerivAt_D_alpha_z {α z p dP : ℝ} (hp : 0 < p) (hzp : |z| + p < 1)
    (hP : HasDerivAt (fun w => P_alpha α w p) dP z) :
    HasDerivAt (fun w => D_alpha α w p) ((π * p ^ 2)⁻¹ * dP) z := by
  have hc : HasDerivAt (fun w => (π * p ^ 2)⁻¹ * P_alpha α w p) ((π * p ^ 2)⁻¹ * dP) z :=
    hP.const_mul _
  have hev : ∀ᶠ w in nhds z, |w| + p < 1 :=
    ((by fun_prop : Continuous fun w : ℝ => |w| + p).tendsto z).eventually (gt_mem_nhds hzp)
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [hev] with w hw
  exact D_alpha_eq_inv_mul_P_alpha hw.le

/-- `∂D_α/∂p = (π p²)⁻¹ ∂P_α/∂p - 2 D_α / p` while `|z| + p < 1`. -/
theorem hasDerivAt_D_alpha_p {α z p dP : ℝ} (hp : 0 < p) (hzp : |z| + p < 1)
    (hP : HasDerivAt (fun q => P_alpha α z q) dP p) :
    HasDerivAt (fun q => D_alpha α z q) ((π * p ^ 2)⁻¹ * dP - 2 * D_alpha α z p / p) p := by
  have hinv : HasDerivAt (fun q : ℝ => (π * q ^ 2)⁻¹)
      (-(π * ((2 : ℕ) * p ^ (2 - 1))) / (π * p ^ 2) ^ 2) p :=
    ((hasDerivAt_pow 2 p).const_mul π).inv (by positivity)
  have hc := hinv.mul hP
  have hev : ∀ᶠ q in nhds p, |z| + q < 1 :=
    ((by fun_prop : Continuous fun q : ℝ => |z| + q).tendsto p).eventually (gt_mem_nhds hzp)
  have hmain : HasDerivAt (fun q => D_alpha α z q)
      (-(π * ((2 : ℕ) * p ^ (2 - 1))) / (π * p ^ 2) ^ 2 * P_alpha α z p +
        (π * p ^ 2)⁻¹ * dP) p := by
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [hev] with q hq
    exact D_alpha_eq_inv_mul_P_alpha hq.le
  refine hmain.congr_deriv ?_
  rw [D_alpha_eq_inv_mul_P_alpha hzp.le]
  have hp0 : p ≠ 0 := hp.ne'
  have hpi : π ≠ 0 := Real.pi_ne_zero
  norm_num
  field_simp
  ring

/-! ### `∂P_α/∂α` (Eq. 290) -/

/-- The surface elevation `μ = √(1 - r²)`. -/
def muVar (u : ℂ) : ℝ := √(1 - ‖u‖ ^ 2)

/-- On the stellar disk `μ^α = (1 - r²)^{α/2}`. -/
theorem muVar_rpow {α : ℝ} {u : ℂ} (hu : ‖u‖ ≤ 1) :
    muVar u ^ α = (1 - ‖u‖ ^ 2) ^ (α / 2) := by
  have h0 : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  unfold muVar
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h0]
  congr 1
  ring

/-- Pointwise derivative in the exponent of `y^{a/2}` for `y ≥ 0`, `a > 0`. -/
private theorem hasDerivAt_rpow_half_exp {y x : ℝ} (hy : 0 ≤ y) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => y ^ (t / 2)) (y ^ (x / 2) * Real.log y * (1 / 2)) x := by
  rcases hy.eq_or_lt with h0 | hpos
  · have hev : ∀ᶠ t in nhds x, y ^ (t / 2) = 0 := by
      filter_upwards [lt_mem_nhds hx] with t ht
      rw [← h0, Real.zero_rpow (by positivity)]
    have h := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
    refine h.congr_deriv ?_
    rw [← h0]
    simp
  · have hd : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x := (hasDerivAt_id' x).div_const 2
    exact (Real.hasStrictDerivAt_const_rpow hpos (x / 2)).hasDerivAt.comp x hd

/-- **Eq. (290)**: `∂P_α/∂α = ∫_{occulted} μ^α ln μ dA` for `α > 0`. -/
theorem hasDerivAt_P_alpha_alpha {α : ℝ} (hα : 0 < α) (z p : ℝ) :
    HasDerivAt (fun a => P_alpha a z p)
      (∫ u in occultedRegion z p, muVar u ^ α * Real.log (muVar u)) α := by
  have hScpt : IsCompact (occultedRegion z p) := by
    unfold occultedRegion stellarDisk occulterDisk
    exact (isCompact_closedBall _ _).inter_right Metric.isClosed_closedBall
  have hS : MeasurableSet (occultedRegion z p) := hScpt.isClosed.measurableSet
  have hSnorm : ∀ u ∈ occultedRegion z p, ‖u‖ ≤ 1 := fun u hu => by
    have := hu.1
    unfold stellarDisk at this
    exact mem_closedBall_zero_iff.mp this
  haveI : IsFiniteMeasure (volume.restrict (occultedRegion z p)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hScpt.measure_lt_top⟩
  have hint : ∫ u in occultedRegion z p, muVar u ^ α * Real.log (muVar u) =
      ∫ u in occultedRegion z p, (1 - ‖u‖ ^ 2) ^ (α / 2) * Real.log (1 - ‖u‖ ^ 2) * (1 / 2) := by
    apply setIntegral_congr_fun hS
    intro u hu
    have h0 : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u, hSnorm u hu]
    simp only
    rw [muVar_rpow (hSnorm u hu)]
    unfold muVar
    rw [Real.log_sqrt h0]
    ring
  rw [hint]
  have hmeasSq : Measurable fun u : ℂ => 1 - ‖u‖ ^ 2 :=
    measurable_const.sub ((continuous_norm.measurable).pow_const 2)
  have hF_meas : ∀ᶠ x in nhds α,
      AEStronglyMeasurable (fun u : ℂ => (1 - ‖u‖ ^ 2) ^ (x / 2))
        (volume.restrict (occultedRegion z p)) :=
    Filter.Eventually.of_forall fun x =>
      ((hmeasSq.pow_const (x / 2))).aestronglyMeasurable
  have hF_int : Integrable (fun u : ℂ => (1 - ‖u‖ ^ 2) ^ (α / 2))
      (volume.restrict (occultedRegion z p)) := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (hmeasSq.pow_const (α / 2)).aestronglyMeasurable
      (ae_restrict_of_forall_mem hS fun u hu => ?_)
    have h0 : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u, hSnorm u hu]
    have h1 : 1 - ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 _)]
    exact Real.rpow_le_one h0 h1 (by linarith)
  have hF'_meas : AEStronglyMeasurable
      (fun u : ℂ => (1 - ‖u‖ ^ 2) ^ (α / 2) * Real.log (1 - ‖u‖ ^ 2) * (1 / 2))
      (volume.restrict (occultedRegion z p)) :=
    (((hmeasSq.pow_const (α / 2)).mul (hmeasSq.log)).mul measurable_const).aestronglyMeasurable
  have h_bound : ∀ᵐ u ∂(volume.restrict (occultedRegion z p)), ∀ x ∈ Metric.ball α (α / 2),
      ‖(1 - ‖u‖ ^ 2) ^ (x / 2) * Real.log (1 - ‖u‖ ^ 2) * (1 / 2)‖ ≤ (fun _ : ℂ => 2 / α) u := by
    refine ae_restrict_of_forall_mem hS fun u hu x hx => ?_
    have h0 : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u, hSnorm u hu]
    have h1 : 1 - ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
    have hxa : α / 2 < x := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      linarith [hx.1]
    simp only
    rcases h0.eq_or_lt with hy | hy
    · rw [← hy, Real.zero_rpow (ne_of_gt (by linarith : (0 : ℝ) < x / 2))]
      simp only [zero_mul, norm_zero]
      positivity
    · have hpow : (1 - ‖u‖ ^ 2) ^ (x / 2) ≤ (1 - ‖u‖ ^ 2) ^ (α / 4) :=
        Real.rpow_le_rpow_of_exponent_ge hy h1 (by linarith)
      have hlog := Real.abs_log_mul_self_rpow_lt (1 - ‖u‖ ^ 2) (α / 4) hy h1 (by positivity)
      have hnorm : ‖(1 - ‖u‖ ^ 2) ^ (x / 2) * Real.log (1 - ‖u‖ ^ 2) * (1 / 2)‖ =
          (1 - ‖u‖ ^ 2) ^ (x / 2) * |Real.log (1 - ‖u‖ ^ 2)| * (1 / 2) := by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg h0 _),
          Real.norm_eq_abs, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      rw [hnorm]
      have hlog' : |Real.log (1 - ‖u‖ ^ 2)| * (1 - ‖u‖ ^ 2) ^ (α / 4) < 4 / α := by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg h0 _)] at hlog
        have : (1 : ℝ) / (α / 4) = 4 / α := by field_simp
        linarith
      have habs0 : 0 ≤ |Real.log (1 - ‖u‖ ^ 2)| := abs_nonneg _
      have h2 : |Real.log (1 - ‖u‖ ^ 2)| * (1 - ‖u‖ ^ 2) ^ (x / 2) ≤
          |Real.log (1 - ‖u‖ ^ 2)| * (1 - ‖u‖ ^ 2) ^ (α / 4) :=
        mul_le_mul_of_nonneg_left hpow habs0
      refine le_of_lt ?_
      calc (1 - ‖u‖ ^ 2) ^ (x / 2) * |Real.log (1 - ‖u‖ ^ 2)| * (1 / 2)
          = |Real.log (1 - ‖u‖ ^ 2)| * (1 - ‖u‖ ^ 2) ^ (x / 2) * (1 / 2) := by ring
        _ ≤ |Real.log (1 - ‖u‖ ^ 2)| * (1 - ‖u‖ ^ 2) ^ (α / 4) * (1 / 2) :=
          mul_le_mul_of_nonneg_right h2 (by norm_num)
        _ < 4 / α * (1 / 2) := mul_lt_mul_of_pos_right hlog' (by norm_num)
        _ = 2 / α := by ring
  have h_diff : ∀ᵐ u ∂(volume.restrict (occultedRegion z p)), ∀ x ∈ Metric.ball α (α / 2),
      HasDerivAt (fun x => (1 - ‖u‖ ^ 2) ^ (x / 2))
        ((1 - ‖u‖ ^ 2) ^ (x / 2) * Real.log (1 - ‖u‖ ^ 2) * (1 / 2)) x := by
    refine ae_restrict_of_forall_mem hS fun u hu x hx => ?_
    have h0 : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u, hSnorm u hu]
    have hxa : 0 < x := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      linarith [hx.1]
    exact hasDerivAt_rpow_half_exp h0 hxa
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (occultedRegion z p))
    (F := fun x u => (1 - ‖u‖ ^ 2) ^ (x / 2))
    (F' := fun x u => (1 - ‖u‖ ^ 2) ^ (x / 2) * Real.log (1 - ‖u‖ ^ 2) * (1 / 2))
    (x₀ := α) (bound := fun _ : ℂ => 2 / α) (s := Metric.ball α (α / 2))
    (Metric.ball_mem_nhds α (by positivity)) hF_meas hF_int hF'_meas h_bound
    (integrable_const _) h_diff
  exact key.2

/-! ### Transit flux, Eqs. (278)–(290) -/

section Flux

variable {ι : Type*} (s : Finset ι) (c α : ι → ℝ)

/-- **Eq. (278)**, `z`: `∂F/∂z = -F_⋆⁻¹ ∑ c_i ∂P_{α_i}/∂z`. -/
theorem hasDerivAt_transitFlux_z {z p : ℝ} (dP : ι → ℝ)
    (hP : ∀ i ∈ s, HasDerivAt (fun w => P_alpha (α i) w p) (dP i) z) :
    HasDerivAt (fun w => transitFlux s c α w p)
      (-(unoccultedFlux s c α)⁻¹ * ∑ i ∈ s, c i * dP i) z := by
  have hsum : HasDerivAt (fun w => ∑ i ∈ s, c i * P_alpha (α i) w p) (∑ i ∈ s, c i * dP i) z :=
    HasDerivAt.fun_sum (fun i hi => (hP i hi).const_mul (c i))
  have h := (hsum.const_mul (unoccultedFlux s c α)⁻¹).const_sub 1
  unfold transitFlux
  convert h using 1
  ring

/-- **Eq. (278)**, `p`: `∂F/∂p = -F_⋆⁻¹ ∑ c_i ∂P_{α_i}/∂p`. -/
theorem hasDerivAt_transitFlux_p {z p : ℝ} (dP : ι → ℝ)
    (hP : ∀ i ∈ s, HasDerivAt (fun q => P_alpha (α i) z q) (dP i) p) :
    HasDerivAt (fun q => transitFlux s c α z q)
      (-(unoccultedFlux s c α)⁻¹ * ∑ i ∈ s, c i * dP i) p := by
  have hsum : HasDerivAt (fun q => ∑ i ∈ s, c i * P_alpha (α i) z q) (∑ i ∈ s, c i * dP i) p :=
    HasDerivAt.fun_sum (fun i hi => (hP i hi).const_mul (c i))
  have h := (hsum.const_mul (unoccultedFlux s c α)⁻¹).const_sub 1
  unfold transitFlux
  convert h using 1
  ring

variable [DecidableEq ι]

/-- Derivative of `t ↦ ∑_j update c i t j * g j` (linear in the `i`-th entry). -/
private theorem hasDerivAt_sum_update_mul (g : ι → ℝ) (t0 : ℝ) {i : ι} (hi : i ∈ s) :
    HasDerivAt (fun t => ∑ j ∈ s, Function.update c i t j * g j) (g i) t0 := by
  have h : ∀ j ∈ s, HasDerivAt (fun t => Function.update c i t j * g j)
      (if j = i then g j else 0) t0 := by
    intro j _
    by_cases hji : j = i
    · subst hji
      have hf : (fun t => Function.update c j t j * g j) = fun t => t * g j := by
        funext t
        simp
      rw [hf, if_pos rfl]
      convert (hasDerivAt_id' t0).mul_const (g j) using 1
      ring
    · have hf : (fun t => Function.update c i t j * g j) = fun _ => c j * g j := by
        funext t
        simp [Function.update_apply, hji]
      rw [hf, if_neg hji]
      exact hasDerivAt_const t0 _
  convert HasDerivAt.fun_sum h using 1
  simp [hi]

/-- Derivative of `a ↦ ∑_j c j * P_α_j(update α i a)` in the `i`-th index. -/
private theorem hasDerivAt_sum_update_alpha (z p : ℝ) {i : ι} (hi : i ∈ s) {dPa : ℝ}
    (hP : HasDerivAt (fun a => P_alpha a z p) dPa (α i)) :
    HasDerivAt (fun a => ∑ j ∈ s, c j * P_alpha (Function.update α i a j) z p)
      (c i * dPa) (α i) := by
  have h : ∀ j ∈ s, HasDerivAt (fun a => c j * P_alpha (Function.update α i a j) z p)
      (if j = i then c j * dPa else 0) (α i) := by
    intro j _
    by_cases hji : j = i
    · subst hji
      have hf : (fun a => c j * P_alpha (Function.update α j a j) z p) =
          fun a => c j * P_alpha a z p := by
        funext a
        simp
      rw [hf, if_pos rfl]
      exact hP.const_mul (c j)
    · have hf : (fun a => c j * P_alpha (Function.update α i a j) z p) =
          fun _ => c j * P_alpha (α j) z p := by
        funext a
        simp [Function.update_apply, hji]
      rw [hf, if_neg hji]
      exact hasDerivAt_const _ _
  convert HasDerivAt.fun_sum h using 1
  simp [hi]

/-- Derivative of `a ↦ F_⋆(update α i a)` at `α i`. -/
private theorem hasDerivAt_unoccultedFlux_alpha {i : ι} (hi : i ∈ s) (hα2 : α i + 2 ≠ 0) :
    HasDerivAt (fun a => unoccultedFlux s c (Function.update α i a))
      (2 * π * (-(c i) / (α i + 2) ^ 2)) (α i) := by
  have h : ∀ j ∈ s, HasDerivAt (fun a => c j / (Function.update α i a j + 2))
      (if j = i then -(c j) / (α i + 2) ^ 2 else 0) (α i) := by
    intro j _
    by_cases hji : j = i
    · subst hji
      have hf : (fun a => c j / (Function.update α j a j + 2)) = fun a => c j / (a + 2) := by
        funext a
        simp
      rw [hf, if_pos rfl]
      have h2 : α j + 2 ≠ 0 := hα2
      convert (hasDerivAt_const (α j) (c j)).div ((hasDerivAt_id' (α j)).add_const 2) h2 using 1
      ring
    · have hf : (fun a => c j / (Function.update α i a j + 2)) =
          fun _ => c j / (α j + 2) := by
        funext a
        simp [Function.update_apply, hji]
      rw [hf, if_neg hji]
      exact hasDerivAt_const _ _
  have hfun : (fun a => unoccultedFlux s c (Function.update α i a)) =
      fun a => 2 * π * ∑ j ∈ s, c j / (Function.update α i a j + 2) := rfl
  rw [hfun]
  convert (HasDerivAt.fun_sum h).const_mul (2 * π) using 1
  simp [hi]

/-- **Eq. (281)**: `∂F/∂c_i = -F_⋆⁻¹ [P_{α_i} - (1 - F) 2π/(α_i + 2)]`. -/
theorem hasDerivAt_transitFlux_c {z p : ℝ} {i : ι} (hi : i ∈ s)
    (hF : unoccultedFlux s c α ≠ 0) :
    HasDerivAt (fun t => transitFlux s (Function.update c i t) α z p)
      (-(unoccultedFlux s c α)⁻¹ *
        (P_alpha (α i) z p - (1 - transitFlux s c α z p) * (2 * π / (α i + 2)))) (c i) := by
  have hN := hasDerivAt_sum_update_mul s c (fun j => P_alpha (α j) z p) (c i) hi
  have hD : HasDerivAt (fun t => unoccultedFlux s (Function.update c i t) α)
      (2 * π * (1 / (α i + 2))) (c i) := by
    have hfun : (fun t => unoccultedFlux s (Function.update c i t) α) =
        fun t => 2 * π * ∑ j ∈ s, Function.update c i t j * (1 / (α j + 2)) := by
      funext t
      unfold unoccultedFlux
      simp only [div_eq_mul_inv, one_mul]
    rw [hfun]
    exact (hasDerivAt_sum_update_mul s c (fun j => 1 / (α j + 2)) (c i) hi).const_mul (2 * π)
  have hne : unoccultedFlux s (Function.update c i (c i)) α ≠ 0 := by
    rw [Function.update_eq_self]
    exact hF
  have hfin := ((hD.inv hne).mul hN).const_sub 1
  have hT : 1 - transitFlux s c α z p =
      (unoccultedFlux s c α)⁻¹ * ∑ j ∈ s, c j * P_alpha (α j) z p := by
    unfold transitFlux
    ring
  refine (show HasDerivAt (fun t => transitFlux s (Function.update c i t) α z p) _ (c i)
    from hfin).congr_deriv ?_
  simp only [Function.update_eq_self, Pi.inv_apply]
  rw [hT]
  ring

/-- **Eq. (285)**: `∂F/∂α_i = -(c_i/F_⋆) [∂P_{α_i}/∂α_i + (1 - F) 2π/(α_i + 2)²]`. -/
theorem hasDerivAt_transitFlux_alpha {z p dPa : ℝ} {i : ι} (hi : i ∈ s)
    (hF : unoccultedFlux s c α ≠ 0) (hα2 : α i + 2 ≠ 0)
    (hP : HasDerivAt (fun a => P_alpha a z p) dPa (α i)) :
    HasDerivAt (fun a => transitFlux s c (Function.update α i a) z p)
      (-(c i / unoccultedFlux s c α) *
        (dPa + (1 - transitFlux s c α z p) * (2 * π / (α i + 2) ^ 2))) (α i) := by
  have hN := hasDerivAt_sum_update_alpha s c α z p hi hP
  have hD := hasDerivAt_unoccultedFlux_alpha s c α hi hα2
  have hne : unoccultedFlux s c (Function.update α i (α i)) ≠ 0 := by
    rw [Function.update_eq_self]
    exact hF
  have hfin := ((hD.inv hne).mul hN).const_sub 1
  have hT : 1 - transitFlux s c α z p =
      (unoccultedFlux s c α)⁻¹ * ∑ j ∈ s, c j * P_alpha (α j) z p := by
    unfold transitFlux
    ring
  refine (show HasDerivAt (fun a => transitFlux s c (Function.update α i a) z p) _ (α i)
    from hfin).congr_deriv ?_
  simp only [Function.update_eq_self, Pi.inv_apply]
  rw [hT]
  ring

end Flux

end Pizzetti.Exact
