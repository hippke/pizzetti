import Pizzetti.Defs
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Track 1 / Polar: sky-plane integrals in polar coordinates (Sect. 2.1, Eqs. 133–170)

Bridge between Lebesgue integrals over `occulterDisk z p` / `stellarDisk` on `ℂ` and iterated
integrals in polar coordinates `(ρ, φ)` about the occulter centre `(z, 0)`.

Mathlib's `Complex.integral_comp_polarCoord_symm` uses the angular range `(-π, π)`; we provide
both the `(-π, π)` form and the `(0, 2π)` form (by `2π`-periodicity).

Main results:
* `setIntegral_occulterDisk_polar` : `∫_{ρ ≤ p} f dA = ∫₀ᵖ ∫₀^{2π} ρ f(z + ρ e^{iφ}) dφ dρ`.
* `unoccultedFlux_eq_integral` : `F_⋆ = ∫_{disk} ∑ c_i (1 - r²)^{α_i/2} dA` (Eq. 135).
* `P_alpha_eq_pi_mul_sq_mul_D_alpha` : `P_α = π p² D_α` when `z + p ≤ 1`.
* `transitFlux_eq_interior` : Eq. (169).

Blueprint: `plans/track1.md`, section "Polar.lean".
-/

noncomputable section

open MeasureTheory Real Finset

namespace Pizzetti.Interior

/-- Sky-plane point with polar coordinates `(ρ, φ)` about the occulter centre `(z, 0)`:
`z + ρ (cos φ + i sin φ)`. Matches `z + Complex.polarCoord.symm (ρ, φ)`. -/
def polarPt (z ρ φ : ℝ) : ℂ := (z : ℂ) + ρ * (Real.cos φ + Real.sin φ * Complex.I)

/-! ### Elementary geometry -/

theorem polarPt_eq_add_polarCoord_symm (z : ℝ) (q : ℝ × ℝ) :
    polarPt z q.1 q.2 = (z : ℂ) + Complex.polarCoord.symm q := by
  simp [polarPt, Complex.polarCoord_symm_apply]

theorem continuous_polarPt (z : ℝ) : Continuous fun q : ℝ × ℝ => polarPt z q.1 q.2 := by
  unfold polarPt
  fun_prop

theorem polarPt_add_two_pi (z ρ φ : ℝ) : polarPt z ρ (φ + 2 * π) = polarPt z ρ φ := by
  simp [polarPt, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `r² = z² + 2 z ρ cos φ + ρ²` (Sect. 5.1). -/
theorem norm_polarPt_sq (z ρ φ : ℝ) :
    ‖polarPt z ρ φ‖ ^ 2 = z ^ 2 + 2 * z * ρ * Real.cos φ + ρ ^ 2 := by
  have h : polarPt z ρ φ =
      ((z + ρ * Real.cos φ : ℝ) : ℂ) + ((ρ * Real.sin φ : ℝ) : ℂ) * Complex.I := by
    unfold polarPt
    push_cast
    ring
  rw [h, Complex.sq_norm, Complex.normSq_add_mul_I]
  linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq φ

theorem epsDisk_polarPt (z ρ φ : ℝ) : epsDisk z (polarPt z ρ φ) = epsPolar z ρ φ := by
  unfold epsDisk epsPolar
  rw [norm_polarPt_sq]
  ring

theorem mem_occulterDisk_iff (z p : ℝ) (u : ℂ) : u ∈ occulterDisk z p ↔ ‖u - z‖ ≤ p := by
  unfold occulterDisk
  rw [Metric.mem_closedBall, dist_eq_norm]

theorem measurableSet_occulterDisk (z p : ℝ) : MeasurableSet (occulterDisk z p) :=
  measurableSet_closedBall

theorem isCompact_occulterDisk (z p : ℝ) : IsCompact (occulterDisk z p) :=
  isCompact_closedBall _ _

theorem occulterDisk_subset_stellarDisk {z p : ℝ} (hz : 0 ≤ z) (h : z + p ≤ 1) :
    occulterDisk z p ⊆ stellarDisk := by
  have hd : dist (z : ℂ) 0 = z := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz]
  unfold occulterDisk stellarDisk
  apply Metric.closedBall_subset_closedBall'
  rw [hd]
  linarith

theorem occultedRegion_eq_occulterDisk {z p : ℝ} (hz : 0 ≤ z) (h : z + p ≤ 1) :
    occultedRegion z p = occulterDisk z p :=
  Set.inter_eq_right.mpr (occulterDisk_subset_stellarDisk hz h)

theorem stellarDisk_eq_occulterDisk : stellarDisk = occulterDisk 0 1 := by
  simp [stellarDisk, occulterDisk]

/-- Area of the occulter: `π p²`. -/
theorem volume_real_occulterDisk (z : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    volume.real (occulterDisk z p) = Real.pi * p ^ 2 := by
  simp [measureReal_def, occulterDisk, Complex.volume_closedBall, ENNReal.toReal_ofReal hp]
  ring

theorem volume_occulterDisk_lt_top (z p : ℝ) : volume (occulterDisk z p) < ⊤ :=
  (isCompact_occulterDisk z p).measure_lt_top

theorem integrableOn_occulterDisk_of_continuous (z p : ℝ) {f : ℂ → ℝ} (hf : Continuous f) :
    IntegrableOn f (occulterDisk z p) :=
  hf.continuousOn.integrableOn_compact (isCompact_occulterDisk z p)

theorem continuous_one_sub_norm_sq_rpow {α : ℝ} (hα : 0 ≤ α) :
    Continuous fun u : ℂ => (1 - ‖u‖ ^ 2) ^ (α / 2) :=
  (Real.continuous_rpow_const (div_nonneg hα zero_le_two)).comp (by fun_prop)

theorem continuous_epsDisk_pow (z : ℝ) (m : ℕ) : Continuous fun u : ℂ => epsDisk z u ^ m := by
  unfold epsDisk
  fun_prop

/-! ### Change of variables -/

/-- Translation `u = z + w` (no hypotheses). -/
theorem setIntegral_occulterDisk_translate (z p : ℝ) (f : ℂ → ℝ) :
    ∫ u in occulterDisk z p, f u = ∫ w in Metric.closedBall (0 : ℂ) p, f (z + w) := by
  rw [occulterDisk, ← integral_indicator measurableSet_closedBall,
    ← integral_indicator measurableSet_closedBall,
    ← integral_add_left_eq_self (μ := (volume : Measure ℂ))
      ((Metric.closedBall (z : ℂ) p).indicator f) (z : ℂ)]
  congr 1; ext w
  simp only [Set.indicator, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero]

/-- Polar coordinates on a centred closed ball (no integrability hypotheses). -/
theorem setIntegral_closedBall_zero_polar (p : ℝ) (f : ℂ → ℝ) :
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

/-- Polar coordinates about the occulter centre, as a product-set integral (no hypotheses). -/
theorem setIntegral_occulterDisk_polar_prod (z p : ℝ) (f : ℂ → ℝ) :
    ∫ u in occulterDisk z p, f u =
      ∫ q in Set.Ioc 0 p ×ˢ Set.Ioo (-π) π, q.1 * f (polarPt z q.1 q.2) := by
  rw [setIntegral_occulterDisk_translate, setIntegral_closedBall_zero_polar]
  congr 1
  funext q
  simp [polarPt_eq_add_polarCoord_symm]

/-- Polar coordinates about the occulter centre, iterated, angle in `(-π, π)`. -/
theorem setIntegral_occulterDisk_polar_Ioo (z : ℝ) {p : ℝ} (hp : 0 ≤ p) {f : ℂ → ℝ}
    (hf : Continuous f) :
    ∫ u in occulterDisk z p, f u = ∫ ρ in (0 : ℝ)..p, ∫ φ in (-π)..π, ρ * f (polarPt z ρ φ) := by
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  have hcont : Continuous fun q : ℝ × ℝ => q.1 * f (polarPt z q.1 q.2) :=
    continuous_fst.mul (hf.comp (continuous_polarPt z))
  have hint : IntegrableOn (fun q : ℝ × ℝ => q.1 * f (polarPt z q.1 q.2))
      (Set.Ioc 0 p ×ˢ Set.Ioo (-π) π) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hcont.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := 0) (b := p)).prod (isCompact_Icc (a := -π) (b := π)))).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioo_subset_Icc_self)
  rw [setIntegral_occulterDisk_polar_prod, Measure.volume_eq_prod, setIntegral_prod _ hint,
    intervalIntegral.integral_of_le hp]
  simp only [intervalIntegral.integral_of_le hpi, integral_Ioc_eq_integral_Ioo]

/-- Polar coordinates about the occulter centre, iterated, angle in `(0, 2π)`. -/
theorem setIntegral_occulterDisk_polar (z : ℝ) {p : ℝ} (hp : 0 ≤ p) {f : ℂ → ℝ}
    (hf : Continuous f) :
    ∫ u in occulterDisk z p, f u =
      ∫ ρ in (0 : ℝ)..p, ∫ φ in (0 : ℝ)..(2 * π), ρ * f (polarPt z ρ φ) := by
  rw [setIntegral_occulterDisk_polar_Ioo z hp hf]
  refine intervalIntegral.integral_congr fun ρ _ => ?_
  have hper : Function.Periodic (fun φ => ρ * f (polarPt z ρ φ)) (2 * π) :=
    fun φ => by simp only [polarPt_add_two_pi]
  have h := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, show (0:ℝ) + 2 * π = 2 * π by ring] at h
  exact h

/-- Disk average in polar coordinates (Eq. 165 with `dA = ρ dρ dφ`). -/
theorem diskAvg_eq_polar (z : ℝ) {p : ℝ} (hp : 0 ≤ p) {f : ℂ → ℝ} (hf : Continuous f) :
    diskAvg z p f =
      (Real.pi * p ^ 2)⁻¹ * ∫ ρ in (0 : ℝ)..p, ∫ φ in (0 : ℝ)..(2 * π), ρ * f (polarPt z ρ φ) := by
  unfold diskAvg
  rw [setIntegral_occulterDisk_polar z hp hf]

/-! ### Unocculted flux (Eq. 135) -/

/-- Radial integral `∫₀¹ ρ (1 - ρ²)^{α/2} dρ = 1 / (α + 2)`. -/
theorem integral_rho_mul_one_sub_sq_rpow {α : ℝ} (hα : 0 ≤ α) :
    ∫ ρ in (0 : ℝ)..1, ρ * (1 - ρ ^ 2) ^ (α / 2) = 1 / (α + 2) := by
  have hpos : 0 < α + 2 := by linarith
  have hne : α + 2 ≠ 0 := hpos.ne'
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun ρ : ℝ => -(1 - ρ ^ 2) ^ (α / 2 + 1) / (α + 2))
        (x * (1 - x ^ 2) ^ (α / 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun ρ : ℝ => 1 - ρ ^ 2) (-(2 * x)) x :=
      ((hasDerivAt_pow 2 x).const_sub 1).congr_deriv (by norm_num)
    refine (((h1.rpow_const (Or.inr (by linarith))).neg).div_const (α + 2)).congr_deriv ?_
    rw [show α / 2 + 1 - 1 = α / 2 by ring]
    field_simp
  have hcont : Continuous fun ρ : ℝ => ρ * (1 - ρ ^ 2) ^ (α / 2) :=
    continuous_id.mul ((Real.continuous_rpow_const (div_nonneg hα zero_le_two)).comp
      (by fun_prop))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  have hne' : α / 2 + 1 ≠ 0 := (by linarith : (0:ℝ) < α / 2 + 1).ne'
  norm_num [Real.zero_rpow hne']
  ring

/-- `∫_{r ≤ 1} (1 - r²)^{α/2} dA = 2π / (α + 2)`. -/
theorem integral_stellarDisk_rpow {α : ℝ} (hα : 0 ≤ α) :
    ∫ u in stellarDisk, (1 - ‖u‖ ^ 2) ^ (α / 2) = 2 * π / (α + 2) := by
  have hinner : ∀ ρ : ℝ, ∫ φ in (0 : ℝ)..(2 * π), ρ * (1 - ‖polarPt 0 ρ φ‖ ^ 2) ^ (α / 2)
      = 2 * π * (ρ * (1 - ρ ^ 2) ^ (α / 2)) := by
    intro ρ
    have e : ∀ φ : ℝ, ρ * (1 - ‖polarPt 0 ρ φ‖ ^ 2) ^ (α / 2) = ρ * (1 - ρ ^ 2) ^ (α / 2) := by
      intro φ
      rw [norm_polarPt_sq]
      ring_nf
    simp only [e]
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul, sub_zero]
  rw [stellarDisk_eq_occulterDisk,
    setIntegral_occulterDisk_polar 0 zero_le_one (continuous_one_sub_norm_sq_rpow hα)]
  simp only [hinner]
  rw [intervalIntegral.integral_const_mul, integral_rho_mul_one_sub_sq_rpow hα]
  ring

/-- Eq. (135): `F_⋆ = ∫ I dA = 2π ∑ c_i / (α_i + 2)`. -/
theorem unoccultedFlux_eq_integral {ι : Type*} (s : Finset ι) (c α : ι → ℝ)
    (hα : ∀ i ∈ s, 0 ≤ α i) :
    unoccultedFlux s c α = ∫ u in stellarDisk, ∑ i ∈ s, c i * (1 - ‖u‖ ^ 2) ^ (α i / 2) := by
  have hint : ∀ i ∈ s, IntegrableOn (fun u : ℂ => c i * (1 - ‖u‖ ^ 2) ^ (α i / 2)) stellarDisk := by
    intro i hi
    rw [stellarDisk_eq_occulterDisk]
    exact integrableOn_occulterDisk_of_continuous 0 1
      (continuous_const.mul (continuous_one_sub_norm_sq_rpow (hα i hi)))
  unfold unoccultedFlux
  rw [integral_finsetSum (f := fun i u => c i * (1 - ‖u‖ ^ 2) ^ (α i / 2)) s hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_const_mul, integral_stellarDisk_rpow (hα i hi)]
  ring

/-! ### Interior flux (Eqs. 157–169) -/

/-- `P_α = π p² D_α` whenever the occulter lies inside the stellar disk (`z + p ≤ 1`). -/
theorem P_alpha_eq_pi_mul_sq_mul_D_alpha (α : ℝ) {z p : ℝ} (hz : 0 ≤ z) (hp : 0 < p)
    (h : z + p ≤ 1) : P_alpha α z p = Real.pi * p ^ 2 * D_alpha α z p := by
  have hp2 : Real.pi * p ^ 2 ≠ 0 := (mul_pos Real.pi_pos (pow_pos hp 2)).ne'
  unfold P_alpha D_alpha diskAvg
  rw [occultedRegion_eq_occulterDisk hz h, ← mul_assoc, mul_inv_cancel₀ hp2, one_mul]

/-- Eq. (169): interior transit flux `F = 1 - (p²/2) ∑ c_i D_{α_i} / ∑ c_i/(α_i + 2)`. -/
theorem transitFlux_eq_interior {ι : Type*} (s : Finset ι) (c α : ι → ℝ) {z p : ℝ}
    (hz : 0 ≤ z) (hp : 0 < p) (h : z + p ≤ 1) :
    transitFlux s c α z p =
      1 - p ^ 2 / 2 * (∑ i ∈ s, c i * D_alpha (α i) z p) / (∑ i ∈ s, c i / (α i + 2)) := by
  have key : ∑ i ∈ s, c i * P_alpha (α i) z p
      = Real.pi * p ^ 2 * ∑ i ∈ s, c i * D_alpha (α i) z p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [P_alpha_eq_pi_mul_sq_mul_D_alpha (α i) hz hp h]
    ring
  unfold transitFlux unoccultedFlux
  rw [key]
  by_cases hS : ∑ i ∈ s, c i / (α i + 2) = 0
  · rw [hS]
    simp
  · have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    field_simp

end Pizzetti.Interior
