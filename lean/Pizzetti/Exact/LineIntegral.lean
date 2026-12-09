import Pizzetti.Exact.Basic

/-!
# Line-integral forms of `P_α` and `D_α` (paper Sect. 2.3, Eqs. 193 and 197)

Route (see `plans/track3.md`, Part A): no Green's theorem and no winding numbers.

1. `P_alpha_eq_integral_muPow`: `P_α = ∫_{occulterDisk} muPow α` (clamped intensity).
2. Star-centred polar coordinates `u = r e^{iθ}` (`Complex.integral_comp_polarCoord_symm`):
   for `0 < p < z` the ray at angle `θ` meets the occulter in `r ∈ [r₋(θ), r₊(θ)]`, and
   `r ↦ -Hc α (r²)/(α+2)` is an antiderivative of `r ↦ r μ^α` (FTC). This gives the
   **θ-form** `P_alpha_eq_theta_integral`, valid for every `0 < p < z` (all regimes).
3. Substituting `s = r₊(θ)²`, `s = r₋(θ)²` on `(0, θ_max)` gives the unified algebraic form
   Eq. (197) with `s_max = min(s₊, 1)` (`P_alpha_eq_s_integral`), and its interior / limb cases.
4. Substituting `s = rimS z p φ` gives the smooth **φ-form**, from which Eq. (193) follows using
   `∫₀^{2π} (p + z cos φ)/r(φ)² dφ = 0` (FTC for `arg (z + p e^{iφ})`).
-/

noncomputable section

open MeasureTheory Real Set

namespace Pizzetti.Exact

/-! ### Step 1: clamped intensity, interior identification -/

/-- `P_α` is the integral of the clamped intensity over the full occulter disk. -/
theorem P_alpha_eq_integral_muPow {α : ℝ} (hα : 0 < α) (z p : ℝ) :
    P_alpha α z p = ∫ u in occulterDisk z p, muPow α u := by
  have hS : MeasurableSet stellarDisk := measurableSet_closedBall
  have hmu : ∀ u : ℂ,
      muPow α u = stellarDisk.indicator (fun u : ℂ => (1 - ‖u‖ ^ 2) ^ (α / 2)) u := by
    intro u
    by_cases hu : ‖u‖ ≤ 1
    · have hu' : u ∈ stellarDisk := by
        unfold stellarDisk
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hu
      rw [Set.indicator_of_mem hu']
      unfold muPow
      have h0 : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
      rw [max_eq_left h0]
    · have hu' : u ∉ stellarDisk := by
        unfold stellarDisk
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hu
      rw [Set.indicator_of_notMem hu']
      unfold muPow
      have h1 : 1 - ‖u‖ ^ 2 < 0 := by
        have := not_le.mp hu
        nlinarith
      rw [max_eq_right h1.le, Real.zero_rpow (ne_of_gt (half_pos hα))]
  have h2 : ∫ u in occulterDisk z p, muPow α u =
      ∫ u in occulterDisk z p, stellarDisk.indicator (fun u : ℂ => (1 - ‖u‖ ^ 2) ^ (α / 2)) u :=
    MeasureTheory.setIntegral_congr_fun measurableSet_closedBall (fun u _ => hmu u)
  unfold P_alpha occultedRegion
  rw [h2, MeasureTheory.setIntegral_indicator hS, Set.inter_comm]

/-- An occulter inside the stellar disk is entirely occulted. -/
theorem occultedRegion_eq_occulterDisk {z p : ℝ} (hzp : |z| + p ≤ 1) :
    occultedRegion z p = occulterDisk z p := by
  unfold occultedRegion
  apply Set.inter_eq_right.mpr
  intro u hu
  rw [occulterDisk, Metric.mem_closedBall, dist_eq_norm] at hu
  unfold stellarDisk
  rw [Metric.mem_closedBall, dist_zero_right]
  have h := norm_add_le (u - (z : ℂ)) (z : ℂ)
  rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h
  linarith

/-- Inside the stellar disk, `P_α = π p² D_α`. -/
theorem P_alpha_eq_pi_mul_sq_mul_D_alpha (α : ℝ) {z p : ℝ} (hp : 0 < p) (hzp : |z| + p ≤ 1) :
    P_alpha α z p = π * p ^ 2 * D_alpha α z p := by
  have hp0 : p ≠ 0 := hp.ne'
  unfold P_alpha D_alpha diskAvg
  rw [occultedRegion_eq_occulterDisk hzp]
  field_simp

/-! ### Step 2: star-centred polar coordinates (θ-form) -/

/-- Inner intersection radius `r₋(θ) = z cos θ - √(p² - z² sin² θ)` of the ray at angle `θ`. -/
def rMinus (z p θ : ℝ) : ℝ := z * Real.cos θ - √(p ^ 2 - z ^ 2 * Real.sin θ ^ 2)

/-- Outer intersection radius `r₊(θ) = z cos θ + √(p² - z² sin² θ)` of the ray at angle `θ`. -/
def rPlus (z p θ : ℝ) : ℝ := z * Real.cos θ + √(p ^ 2 - z ^ 2 * Real.sin θ ^ 2)

/-- Half-opening angle `θ_max = arcsin(p / z)` of the occulter seen from the stellar centre. -/
def thetaMax (z p : ℝ) : ℝ := Real.arcsin (p / z)

/-- `Hc α s = (max (1 - s) 0)^{α/2 + 1}`; `r ↦ -Hc α (r²)/(α + 2)` is a primitive of `r μ^α`. -/
def Hc (α s : ℝ) : ℝ := (max (1 - s) 0) ^ (α / 2 + 1)

/-- Polar section of the occulter: for `0 < p < z` and `r > 0`, the point `r e^{iθ}` lies in the
occulter iff the discriminant is nonnegative and `r₋(θ) ≤ r ≤ r₊(θ)`. -/
theorem polar_mem_occulterDisk_iff {z p : ℝ} (hp : 0 < p) (hpz : p < z) {r : ℝ} (hr : 0 < r)
    (θ : ℝ) :
    Complex.polarCoord.symm (r, θ) ∈ occulterDisk z p ↔
      z ^ 2 * Real.sin θ ^ 2 ≤ p ^ 2 ∧ rMinus z p θ ≤ r ∧ r ≤ rPlus z p θ := by
  have hd : dist (Complex.polarCoord.symm (r, θ)) (z : ℂ) ^ 2
      = (r - z * Real.cos θ) ^ 2 + z ^ 2 * Real.sin θ ^ 2 := by
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.polarCoord_symm_apply, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im]
    linear_combination (r ^ 2 - z ^ 2) * Real.sin_sq_add_cos_sq θ
  rw [occulterDisk, Metric.mem_closedBall, ← sq_le_sq₀ dist_nonneg hp.le, hd]
  unfold rMinus rPlus
  constructor
  · intro h
    have hD : z ^ 2 * Real.sin θ ^ 2 ≤ p ^ 2 := by nlinarith [sq_nonneg (r - z * Real.cos θ)]
    have hsq : (r - z * Real.cos θ) ^ 2 ≤ p ^ 2 - z ^ 2 * Real.sin θ ^ 2 := by linarith
    have habs := abs_le.mp (Real.abs_le_sqrt hsq)
    exact ⟨hD, by linarith [habs.1], by linarith [habs.2]⟩
  · rintro ⟨hD, h1, h2⟩
    have hs : 0 ≤ p ^ 2 - z ^ 2 * Real.sin θ ^ 2 := by linarith
    have hsq' : (√(p ^ 2 - z ^ 2 * Real.sin θ ^ 2)) ^ 2 = p ^ 2 - z ^ 2 * Real.sin θ ^ 2 :=
      Real.sq_sqrt hs
    have hle : |r - z * Real.cos θ| ≤ √(p ^ 2 - z ^ 2 * Real.sin θ ^ 2) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
    rw [sq_abs, hsq'] at hsq2
    linarith

/-- `z² sin² θ ≤ p²` with `θ ∈ (-π, π)` and a nonempty section forces `|θ| ≤ θ_max`. -/
theorem abs_le_thetaMax_of_section {z p : ℝ} (hp : 0 < p) (hpz : p < z) {θ : ℝ}
    (hθ : θ ∈ Ioo (-π) π) (hdisc : z ^ 2 * Real.sin θ ^ 2 ≤ p ^ 2) (hcos : 0 < rPlus z p θ) :
    |θ| ≤ thetaMax z p := by
  have hz : 0 < z := hp.trans hpz
  have h2 : p ^ 2 < z ^ 2 := by nlinarith
  have key : z ^ 2 * Real.sin θ ^ 2 + z ^ 2 * Real.cos θ ^ 2 = z ^ 2 := by
    rw [← mul_add, Real.sin_sq_add_cos_sq, mul_one]
  -- step 1: cos θ > 0 (otherwise √D ≤ -z cos θ and r₊ ≤ 0)
  have hcpos : 0 < Real.cos θ := by
    by_contra hc
    have hc' : Real.cos θ ≤ 0 := not_lt.mp hc
    have hD : p ^ 2 - z ^ 2 * Real.sin θ ^ 2 ≤ (-(z * Real.cos θ)) ^ 2 := by
      have : (-(z * Real.cos θ)) ^ 2 = z ^ 2 * Real.cos θ ^ 2 := by ring
      linarith
    have hs : √(p ^ 2 - z ^ 2 * Real.sin θ ^ 2) ≤ -(z * Real.cos θ) :=
      Real.sqrt_le_iff.mpr ⟨by nlinarith, hD⟩
    unfold rPlus at hcos
    linarith
  -- step 2: |θ| < π/2
  have hlt : |θ| < π / 2 := by
    by_contra h
    have h' : π / 2 ≤ |θ| := not_lt.mp h
    have hpi : |θ| < π := abs_lt.mpr hθ
    have := Real.cos_nonpos_of_pi_div_two_le_of_le h' (by linarith)
    rw [Real.cos_abs] at this
    linarith
  have hθ1 : -(π / 2) < θ := (abs_lt.mp hlt).1
  have hθ2 : θ < π / 2 := (abs_lt.mp hlt).2
  -- step 3: |sin θ| ≤ p / z
  have hsin2 : sin θ ^ 2 ≤ (p / z) ^ 2 := by
    rw [div_pow, le_div_iff₀ (pow_pos hz 2)]
    nlinarith
  have hsinabs : |Real.sin θ| ≤ p / z := abs_le_of_sq_le_sq hsin2 (div_nonneg hp.le hz.le)
  have hsle : Real.sin θ ≤ p / z := (abs_le.mp hsinabs).2
  have hsge : -(p / z) ≤ Real.sin θ := (abs_le.mp hsinabs).1
  -- step 4: θ = arcsin (sin θ) and arcsin monotone
  have e1 : Real.arcsin (Real.sin θ) = θ := Real.arcsin_sin hθ1.le hθ2.le
  have e2 : Real.arcsin (Real.sin (-θ)) = -θ :=
    Real.arcsin_sin (by linarith) (by linarith)
  rw [Real.sin_neg] at e2
  have m1 : Real.arcsin (Real.sin θ) ≤ Real.arcsin (p / z) := Real.arcsin_le_arcsin hsle
  have m2 : Real.arcsin (-Real.sin θ) ≤ Real.arcsin (p / z) :=
    Real.arcsin_le_arcsin (by linarith)
  unfold thetaMax
  rw [abs_le]
  constructor
  · linarith
  · linarith

/-- `0 < r₋(θ)` on `[-θ_max, θ_max]` when `0 < p < z` (`r₋ r₊ = z² - p²`, `r₋ + r₊ = 2 z cos θ`). -/
theorem rMinus_pos {z p : ℝ} (hp : 0 < p) (hpz : p < z) {θ : ℝ} (hθ : |θ| ≤ thetaMax z p) :
    0 < rMinus z p θ := by
  have hz : 0 < z := hp.trans hpz
  have hpz1 : p / z < 1 := (div_lt_one hz).mpr hpz
  have hlt : |θ| < π / 2 := lt_of_le_of_lt hθ (Real.arcsin_lt_pi_div_two.mpr hpz1)
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hlt)
  have hzc : 0 < z * Real.cos θ := mul_pos hz hcos
  have h2 : p ^ 2 < z ^ 2 := by nlinarith
  have key : z ^ 2 * Real.sin θ ^ 2 + z ^ 2 * Real.cos θ ^ 2 = z ^ 2 := by
    rw [← mul_add, Real.sin_sq_add_cos_sq, mul_one]
  have hsq : p ^ 2 - z ^ 2 * Real.sin θ ^ 2 < (z * Real.cos θ) ^ 2 := by
    have : (z * Real.cos θ) ^ 2 = z ^ 2 * Real.cos θ ^ 2 := by ring
    linarith
  have hlt' : √(p ^ 2 - z ^ 2 * Real.sin θ ^ 2) < z * Real.cos θ :=
    (Real.sqrt_lt' hzc).mpr hsq
  unfold rMinus
  linarith

/-- Derivative of `y ↦ (max y 0)^β` for `β > 1`, at every real `y` (also at the kink `y = 0`). -/
private theorem hasDerivAt_max_zero_rpow {β : ℝ} (hβ : 1 < β) (y : ℝ) :
    HasDerivAt (fun y : ℝ => (max y 0) ^ β) (β * (max y 0) ^ (β - 1)) y := by
  have hβ0 : β ≠ 0 := by linarith
  have hβ1 : β - 1 ≠ 0 := by linarith
  rcases lt_trichotomy y 0 with hy | hy | hy
  · -- locally zero
    have hloc : (fun y : ℝ => (max y 0) ^ β) =ᶠ[nhds y] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hy] with x hx
      rw [max_eq_right (le_of_lt hx), Real.zero_rpow hβ0]
    have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 y := hasDerivAt_const y 0
    rw [max_eq_right hy.le, Real.zero_rpow hβ1, mul_zero]
    exact h0.congr_of_eventuallyEq hloc
  · -- the kink
    subst hy
    have hpow : HasDerivAt (fun x : ℝ => x ^ β) 0 0 := by
      have h := Real.hasDerivAt_rpow_const (x := (0 : ℝ)) (p := β) (Or.inr hβ.le)
      rw [Real.zero_rpow hβ1, mul_zero] at h
      exact h
    have hpow_o : (fun x : ℝ => x ^ β) =o[nhds 0] (fun x : ℝ => x) := by
      have h := hasDerivAt_iff_isLittleO.mp hpow
      simpa [Real.zero_rpow hβ0] using h
    have hbig : (fun x : ℝ => (max x 0) ^ β) =O[nhds 0] (fun x : ℝ => x ^ β) := by
      apply Asymptotics.IsBigO.of_bound 1
      filter_upwards with x
      by_cases hx : 0 ≤ x
      · simp only [max_eq_left hx, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx β),
          le_refl]
      · have hx' : x ≤ 0 := le_of_lt (not_le.mp hx)
        rw [max_eq_right hx', Real.zero_rpow hβ0, norm_zero, one_mul]
        exact norm_nonneg _
    have hmain : (fun x : ℝ => (max x 0) ^ β) =o[nhds 0] (fun x : ℝ => x) :=
      hbig.trans_isLittleO hpow_o
    have hd : HasDerivAt (fun y : ℝ => (max y 0) ^ β) 0 0 := by
      rw [hasDerivAt_iff_isLittleO]
      simpa [max_self, Real.zero_rpow hβ0] using hmain
    rw [max_self, Real.zero_rpow hβ1, mul_zero]
    exact hd
  · -- locally x ^ β
    have hloc : (fun y : ℝ => (max y 0) ^ β) =ᶠ[nhds y] (fun y : ℝ => y ^ β) := by
      filter_upwards [Ioi_mem_nhds hy] with x hx
      rw [max_eq_left (le_of_lt hx)]
    have h := Real.hasDerivAt_rpow_const (x := y) (p := β) (Or.inl hy.ne')
    rw [max_eq_left hy.le]
    exact h.congr_of_eventuallyEq hloc

/-- The radial primitive: `d/dr [-Hc α (r²)/(α + 2)] = r μ^α(r)` for every real `r`. -/
theorem hasDerivAt_neg_Hc_sq {α : ℝ} (hα : 0 < α) (r : ℝ) :
    HasDerivAt (fun r : ℝ => -Hc α (r ^ 2) / (α + 2)) (r * muPow α (r : ℂ)) r := by
  have hβ : 1 < α / 2 + 1 := by linarith
  have hA := hasDerivAt_max_zero_rpow hβ (1 - r ^ 2)
  have hin : HasDerivAt (fun r : ℝ => 1 - r ^ 2) (-(2 * r)) r := by
    have h := ((hasDerivAt_pow 2 r).const_sub 1)
    convert h using 1
    simp
  have hc := hA.comp r hin
  have hfin := (hc.neg).div_const (α + 2)
  have hb1 : α / 2 + 1 - 1 = α / 2 := by ring
  have hmu : muPow α (r : ℂ) = (max (1 - r ^ 2) 0) ^ (α / 2) := by
    unfold muPow
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  convert hfin using 1
  · funext x
    rfl
  · rw [hmu, hb1]
    have h2 : α + 2 ≠ 0 := by linarith
    field_simp

/-! Helpers for the θ-form. -/

private theorem continuous_muPow_aux {α : ℝ} (hα : 0 < α) : Continuous (muPow α) := by
  unfold muPow
  exact ((continuous_const.sub (continuous_norm.pow 2)).max continuous_const).rpow_const
    (fun _ => Or.inr (half_pos hα).le)

private theorem muPow_nonneg_aux (α : ℝ) (u : ℂ) : 0 ≤ muPow α u :=
  Real.rpow_nonneg (le_max_right _ _) _

private theorem muPow_le_one_aux {α : ℝ} (hα : 0 < α) (u : ℂ) : muPow α u ≤ 1 := by
  unfold muPow
  exact Real.rpow_le_one (le_max_right _ _)
    (max_le (by linarith [sq_nonneg ‖u‖]) zero_le_one) (half_pos hα).le

private theorem abs_indicator_le_one_aux {α z p : ℝ} (hα : 0 < α) (u : ℂ) :
    |(occulterDisk z p).indicator (muPow α) u| ≤ 1 := by
  by_cases hu : u ∈ occulterDisk z p
  · rw [Set.indicator_of_mem hu, abs_of_nonneg (muPow_nonneg_aux α u)]
    exact muPow_le_one_aux hα u
  · rw [Set.indicator_of_notMem hu, abs_zero]
    exact zero_le_one

private theorem muPow_polar_aux (α r θ : ℝ) :
    muPow α (Complex.polarCoord.symm (r, θ)) = muPow α (r : ℂ) := by
  unfold muPow
  rw [Complex.norm_polarCoord_symm, Complex.norm_real, Real.norm_eq_abs]

private theorem norm_le_of_mem_occ_aux {z p : ℝ} (hz : 0 ≤ z) {u : ℂ}
    (hu : u ∈ occulterDisk z p) : ‖u‖ ≤ z + p := by
  rw [occulterDisk, Metric.mem_closedBall, dist_eq_norm] at hu
  have h := norm_add_le (u - (z : ℂ)) (z : ℂ)
  rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz] at h
  linarith

private theorem integrableOn_bdd_aux {F : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)} {M : ℝ}
    (hF : Measurable F) (hs : MeasurableSet s) (hfin : (volume.prod volume) s ≠ ⊤)
    (hbd : ∀ q ∈ s, ‖F q‖ ≤ M) : IntegrableOn F s (volume.prod volume) := by
  haveI : IsFiniteMeasure ((volume.prod volume).restrict s) :=
    isFiniteMeasure_restrict.mpr hfin
  exact Integrable.of_bound hF.aestronglyMeasurable M (ae_restrict_of_forall_mem hs hbd)

/-- `|z sin θ| ≤ p` on the section `|θ| ≤ θ_max`. -/
private theorem zsin_le_of_abs_le_thetaMax_aux {z p θ : ℝ} (hp : 0 < p) (hpz : p < z)
    (hθ : |θ| ≤ thetaMax z p) : z ^ 2 * Real.sin θ ^ 2 ≤ p ^ 2 := by
  have hz : 0 < z := hp.trans hpz
  have hθm : thetaMax z p < π / 2 := Real.arcsin_lt_pi_div_two.mpr ((div_lt_one hz).mpr hpz)
  have hsinθm : Real.sin (thetaMax z p) = p / z := by
    unfold thetaMax
    rw [Real.sin_arcsin]
    · have := div_pos hp hz
      linarith
    · exact (div_le_one hz).mpr hpz.le
  have hb := abs_le.mp hθ
  have hle1 : Real.sin θ ≤ Real.sin (thetaMax z p) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθm.le hb.2
  have hle2 : Real.sin (-θ) ≤ Real.sin (thetaMax z p) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθm.le (by linarith)
  rw [Real.sin_neg, hsinθm] at hle2
  rw [hsinθm] at hle1
  have habs : |Real.sin θ| ≤ p / z := abs_le.mpr ⟨by linarith, hle1⟩
  have hsq : Real.sin θ ^ 2 ≤ (p / z) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have h3 : z ^ 2 * Real.sin θ ^ 2 ≤ z ^ 2 * (p / z) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (sq_nonneg z)
  have hzz : z ^ 2 * (p / z) ^ 2 = p ^ 2 := by
    field_simp
  linarith

/-- Radial integral on a section `|θ| ≤ θ_max`: the FTC gives `(α+2)⁻¹ (Hc r₋² - Hc r₊²)`. -/
private theorem inner_eq_of_mem_aux {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hpz : p < z) {θ : ℝ}
    (hθ : |θ| ≤ thetaMax z p) :
    ∫ r in Ioi (0 : ℝ), r * (occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm (r, θ))
      = (α + 2)⁻¹ * (Hc α (rMinus z p θ ^ 2) - Hc α (rPlus z p θ ^ 2)) := by
  have hdisc := zsin_le_of_abs_le_thetaMax_aux hp hpz hθ
  have hrm : 0 < rMinus z p θ := rMinus_pos hp hpz hθ
  have hle : rMinus z p θ ≤ rPlus z p θ := by
    unfold rMinus rPlus
    have := Real.sqrt_nonneg (p ^ 2 - z ^ 2 * Real.sin θ ^ 2)
    linarith
  have hcongr : ∀ r ∈ Ioi (0 : ℝ),
      r * (occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm (r, θ))
        = (Icc (rMinus z p θ) (rPlus z p θ)).indicator (fun r : ℝ => r * muPow α (r : ℂ)) r := by
    intro r hr
    have hr' : (0 : ℝ) < r := hr
    by_cases hmem : r ∈ Icc (rMinus z p θ) (rPlus z p θ)
    · have hpm : Complex.polarCoord.symm (r, θ) ∈ occulterDisk z p :=
        (polar_mem_occulterDisk_iff hp hpz hr' θ).mpr ⟨hdisc, hmem.1, hmem.2⟩
      rw [Set.indicator_of_mem hpm, Set.indicator_of_mem hmem, muPow_polar_aux]
    · have hpm : Complex.polarCoord.symm (r, θ) ∉ occulterDisk z p := by
        intro h
        obtain ⟨_, h1, h2⟩ := (polar_mem_occulterDisk_iff hp hpz hr' θ).mp h
        exact hmem ⟨h1, h2⟩
      rw [Set.indicator_of_notMem hpm, Set.indicator_of_notMem hmem, mul_zero]
  have hint : IntervalIntegrable (fun r : ℝ => r * muPow α (r : ℂ)) volume
      (rMinus z p θ) (rPlus z p θ) :=
    (continuous_id.mul
      ((continuous_muPow_aux hα).comp Complex.continuous_ofReal)).intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r : ℝ => -Hc α (r ^ 2) / (α + 2)) (f' := fun r : ℝ => r * muPow α (r : ℂ))
    (fun x _ => hasDerivAt_neg_Hc_sq hα x) hint
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
    MeasureTheory.setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_right.mpr (show Icc (rMinus z p θ) (rPlus z p θ) ⊆ Ioi (0 : ℝ) from
      fun r hr => lt_of_lt_of_le hrm hr.1),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle, hFTC]
  ring

/-- Radial integral on `|θ| > θ_max` vanishes. -/
private theorem inner_eq_zero_of_not_mem_aux {α z p : ℝ} (hp : 0 < p) (hpz : p < z) {θ : ℝ}
    (hθπ : θ ∈ Ioo (-π) π) (hθ : thetaMax z p < |θ|) :
    ∫ r in Ioi (0 : ℝ), r * (occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm (r, θ))
      = 0 := by
  have hzero : ∀ r ∈ Ioi (0 : ℝ),
      r * (occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm (r, θ)) = 0 := by
    intro r hr
    have hr' : (0 : ℝ) < r := hr
    by_cases hmem : Complex.polarCoord.symm (r, θ) ∈ occulterDisk z p
    · obtain ⟨hdisc, _, h2⟩ := (polar_mem_occulterDisk_iff hp hpz hr' θ).mp hmem
      have hcos : 0 < rPlus z p θ := lt_of_lt_of_le hr' h2
      exact absurd (abs_le_thetaMax_of_section hp hpz hθπ hdisc hcos) (not_le.mpr hθ)
    · rw [Set.indicator_of_notMem hmem, mul_zero]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hzero]
  simp

/-- The integral over `(0, z+p]` equals the one over `(0, ∞)` (the integrand vanishes beyond
`z + p`). -/
private theorem inner_Ioc_eq_Ioi_aux {α z p : ℝ} (hp : 0 < p) (hpz : p < z) (θ : ℝ) :
    ∫ r in Ioc (0 : ℝ) (z + p),
        r * (occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm (r, θ))
      = ∫ r in Ioi (0 : ℝ),
        r * (occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm (r, θ)) := by
  have hz : 0 < z := hp.trans hpz
  symm
  apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
  · exact Ioc_subset_Ioi_self
  · intro r hr
    have hr' : z + p < r := by
      by_contra h
      exact hr.2 ⟨hr.1, not_lt.mp h⟩
    have hnot : Complex.polarCoord.symm (r, θ) ∉ occulterDisk z p := by
      intro hmem
      have h1 := norm_le_of_mem_occ_aux hz.le hmem
      rw [Complex.norm_polarCoord_symm] at h1
      have h2 : |r| ≤ z + p := h1
      have hr0 : (0 : ℝ) < r := hr.1
      rw [abs_of_pos hr0] at h2
      linarith
    show r * (occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm (r, θ)) = 0
    rw [Set.indicator_of_notMem hnot, mul_zero]

/-- **θ-form** of `P_α` for `0 < p < z` (all regimes). -/
theorem P_alpha_eq_theta_integral {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hpz : p < z) :
    P_alpha α z p =
      (α + 2)⁻¹ * ∫ θ in (-thetaMax z p)..thetaMax z p,
        (Hc α (rMinus z p θ ^ 2) - Hc α (rPlus z p θ ^ 2)) := by
  have hz : 0 < z := hp.trans hpz
  have hθm : thetaMax z p < π / 2 := Real.arcsin_lt_pi_div_two.mpr ((div_lt_one hz).mpr hpz)
  have hθm0 : 0 ≤ thetaMax z p := Real.arcsin_nonneg.mpr (div_nonneg hp.le hz.le)
  have hKm : MeasurableSet (occulterDisk z p) := measurableSet_closedBall
  have hpolar : Continuous (fun q : ℝ × ℝ => Complex.polarCoord.symm q) := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have hFmeas : Measurable (fun q : ℝ × ℝ => q.1 * (occulterDisk z p).indicator (muPow α)
      (Complex.polarCoord.symm q)) := by
    apply Measurable.mul measurable_fst
    exact (Measurable.indicator (continuous_muPow_aux hα).measurable hKm).comp
      hpolar.measurable
  -- Step 1: polar coordinates
  have hG_eq : P_alpha α z p = ∫ q in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      q.1 * (occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm q) := by
    rw [P_alpha_eq_integral_muPow hα z p, ← MeasureTheory.integral_indicator hKm,
      ← Complex.integral_comp_polarCoord_symm]
    show ∫ q in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
        q.1 • (occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm q) = _
    simp only [smul_eq_mul]
  -- Step 2: restrict to a rectangle of finite measure
  have hrect : ∫ q in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      q.1 * (occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm q)
      = ∫ q in Ioc (0 : ℝ) (z + p) ×ˢ Ioo (-π) π,
        q.1 * (occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm q) := by
    apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_Ioi.prod measurableSet_Ioo)
    · exact Set.prod_mono Ioc_subset_Ioi_self (subset_refl _)
    · rintro ⟨r, θ⟩ ⟨⟨hr, hθ⟩, hns⟩
      have hr' : z + p < r := by
        by_contra h
        exact hns ⟨⟨hr, not_lt.mp h⟩, hθ⟩
      have hnot : Complex.polarCoord.symm (r, θ) ∉ occulterDisk z p := by
        intro hmem
        have h1 := norm_le_of_mem_occ_aux hz.le hmem
        rw [Complex.norm_polarCoord_symm] at h1
        have h2 : |r| ≤ z + p := h1
        have hr0 : (0 : ℝ) < r := hr
        rw [abs_of_pos hr0] at h2
        linarith
      show r * (occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm (r, θ)) = 0
      rw [Set.indicator_of_notMem hnot, mul_zero]
  -- bounds for integrability on the finite rectangle
  have hbound : ∀ q : ℝ × ℝ, q.1 ∈ Ioc (0 : ℝ) (z + p) →
      ‖q.1 * (occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm q)‖ ≤ z + p := by
    intro q hq
    rw [Real.norm_eq_abs, abs_mul]
    have hind := abs_indicator_le_one_aux (z := z) (p := p) hα (Complex.polarCoord.symm q)
    have hq1 : |q.1| ≤ z + p := by
      rw [abs_of_pos hq.1]
      exact hq.2
    nlinarith [abs_nonneg q.1,
      abs_nonneg ((occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm q))]
  have hfin1 : (volume.prod volume) (Ioc (0 : ℝ) (z + p) ×ˢ Ioo (-π) π) ≠ ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_Ioo_lt_top.ne
  have hfin2 : (volume.prod volume) (Ioo (-π) π ×ˢ Ioc (0 : ℝ) (z + p)) ≠ ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne measure_Ioc_lt_top.ne
  have hswapInt : IntegrableOn
      (fun q : ℝ × ℝ => q.swap.1 * (occulterDisk z p).indicator (muPow α)
        (Complex.polarCoord.symm q.swap))
      (Ioo (-π) π ×ˢ Ioc (0 : ℝ) (z + p)) (volume.prod volume) :=
    integrableOn_bdd_aux (hFmeas.comp measurable_swap)
      (measurableSet_Ioo.prod measurableSet_Ioc) hfin2
      (fun q hq => hbound q.swap hq.2)
  -- Step 3: Fubini, θ outermost
  have hfub : ∫ q in Ioc (0 : ℝ) (z + p) ×ˢ Ioo (-π) π,
      q.1 * (occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm q)
      = ∫ θ in Ioo (-π) π, ∫ r in Ioc (0 : ℝ) (z + p),
        r * (occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm (r, θ)) := by
    rw [Measure.volume_eq_prod, ← MeasureTheory.setIntegral_prod_swap,
      MeasureTheory.setIntegral_prod _ hswapInt]
    rfl
  -- Step 4: collapse the θ-integral to `[-θ_max, θ_max]`
  have hsub : ∫ θ in Ioo (-π) π, ∫ r in Ioc (0 : ℝ) (z + p),
        r * (occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm (r, θ))
      = ∫ θ in Icc (-thetaMax z p) (thetaMax z p), ∫ r in Ioc (0 : ℝ) (z + p),
        r * (occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm (r, θ)) := by
    apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
    · intro θ hθ
      constructor
      · linarith [Real.pi_pos, hθ.1]
      · linarith [Real.pi_pos, hθ.2]
    · rintro θ ⟨hθπ, hθ⟩
      have hgt : thetaMax z p < |θ| := by
        by_contra h
        have h' : |θ| ≤ thetaMax z p := not_lt.mp h
        exact hθ ⟨(abs_le.mp h').1, (abs_le.mp h').2⟩
      show ∫ r in Ioc (0 : ℝ) (z + p),
        r * (occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm (r, θ)) = 0
      rw [inner_Ioc_eq_Ioi_aux hp hpz θ]
      exact inner_eq_zero_of_not_mem_aux hp hpz hθπ hgt
  have hcongr : ∀ θ ∈ Icc (-thetaMax z p) (thetaMax z p),
      ∫ r in Ioc (0 : ℝ) (z + p),
        r * (occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm (r, θ))
      = (α + 2)⁻¹ * (Hc α (rMinus z p θ ^ 2) - Hc α (rPlus z p θ ^ 2)) := by
    intro θ hθ
    rw [inner_Ioc_eq_Ioi_aux hp hpz θ]
    exact inner_eq_of_mem_aux hα hp hpz (abs_le.mpr ⟨hθ.1, hθ.2⟩)
  rw [hG_eq, hrect, hfub, hsub, MeasureTheory.setIntegral_congr_fun measurableSet_Icc hcongr,
    MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le (by linarith),
    MeasureTheory.integral_Icc_eq_integral_Ioc]

/-! ### Step 3: the algebraic one-dimensional form, Eq. (197) -/

/-- Integrand of Eq. (197) without the clamp: `(1-s)^{α/2+1} [1 + (p²-z²)/s] / √((s-s₋)(s₊-s))`. -/
def sKernel (α z p s : ℝ) : ℝ :=
  (1 - s) ^ (α / 2 + 1) * (1 + (p ^ 2 - z ^ 2) / s) /
    √((s - sMinus z p) * (sPlus z p - s))

/-- Image of an open interval under a continuous strictly decreasing map. -/
private theorem image_Ioo_of_strictAntiOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hanti : StrictAntiOn f (Icc a b)) :
    f '' Ioo a b = Ioo (f b) (f a) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hanti (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hab) hx.2,
      hanti (left_mem_Icc.mpr hab) (Ioo_subset_Icc_self hx) hx.1⟩
  · intro hy
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hab hcont (Ioo_subset_Icc_self hy)
    refine ⟨x, ⟨lt_of_le_of_ne hx.1 (fun h => ?_), lt_of_le_of_ne hx.2 (fun h => ?_)⟩, hfx⟩
    · rw [← h] at hfx
      linarith [hy.2]
    · rw [h] at hfx
      linarith [hy.1]

/-- Image of an open interval under a continuous strictly increasing map. -/
private theorem image_Ioo_of_strictMonoOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hmono : StrictMonoOn f (Icc a b)) :
    f '' Ioo a b = Ioo (f a) (f b) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hmono (left_mem_Icc.mpr hab) (Ioo_subset_Icc_self hx) hx.1,
      hmono (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hab) hx.2⟩
  · intro hy
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab hcont (Ioo_subset_Icc_self hy)
    refine ⟨x, ⟨lt_of_le_of_ne hx.1 (fun h => ?_), lt_of_le_of_ne hx.2 (fun h => ?_)⟩, hfx⟩
    · rw [← h] at hfx
      linarith [hy.1]
    · rw [h] at hfx
      linarith [hy.2]

/-- `sin θ_max = p / z`. -/
private theorem sin_thetaMax_aux {z p : ℝ} (hp : 0 < p) (hpz : p < z) :
    Real.sin (thetaMax z p) = p / z := by
  have hz : 0 < z := hp.trans hpz
  unfold thetaMax
  rw [Real.sin_arcsin]
  · linarith [div_pos hp hz]
  · exact (div_le_one hz).mpr hpz.le

/-- `r₊(0) = z + p`. -/
private theorem rPlus_zero_aux {z p : ℝ} (hp : 0 ≤ p) : rPlus z p 0 = z + p := by
  unfold rPlus
  rw [Real.cos_zero, Real.sin_zero]
  have h0 : p ^ 2 - z ^ 2 * (0 : ℝ) ^ 2 = p ^ 2 := by ring
  rw [h0, Real.sqrt_sq hp, mul_one]

/-- `r₋(0) = z - p`. -/
private theorem rMinus_zero_aux {z p : ℝ} (hp : 0 ≤ p) : rMinus z p 0 = z - p := by
  unfold rMinus
  rw [Real.cos_zero, Real.sin_zero]
  have h0 : p ^ 2 - z ^ 2 * (0 : ℝ) ^ 2 = p ^ 2 := by ring
  rw [h0, Real.sqrt_sq hp, mul_one]

/-- `r₊(θ_max)² = z² - p²`. -/
private theorem rPlus_thetaMax_sq_aux {z p : ℝ} (hp : 0 < p) (hpz : p < z) :
    rPlus z p (thetaMax z p) ^ 2 = z ^ 2 - p ^ 2 := by
  have hz : 0 < z := hp.trans hpz
  have hsin := sin_thetaMax_aux hp hpz
  have hcos : Real.cos (thetaMax z p) = √(1 - (p / z) ^ 2) := by
    unfold thetaMax
    exact Real.cos_arcsin _
  have hD : p ^ 2 - z ^ 2 * Real.sin (thetaMax z p) ^ 2 = 0 := by
    rw [hsin, div_pow]
    field_simp <;> ring
  have hle : (p / z) ^ 2 ≤ 1 := by
    have h1 : p / z ≤ 1 := (div_le_one hz).mpr hpz.le
    have h0 : 0 ≤ p / z := (div_pos hp hz).le
    nlinarith
  unfold rPlus
  rw [hD, Real.sqrt_zero, add_zero, hcos, mul_pow, Real.sq_sqrt (by linarith)]
  field_simp

/-- `r₋(θ_max)² = z² - p²`. -/
private theorem rMinus_thetaMax_sq_aux {z p : ℝ} (hp : 0 < p) (hpz : p < z) :
    rMinus z p (thetaMax z p) ^ 2 = z ^ 2 - p ^ 2 := by
  have hz : 0 < z := hp.trans hpz
  have hsin := sin_thetaMax_aux hp hpz
  have hcos : Real.cos (thetaMax z p) = √(1 - (p / z) ^ 2) := by
    unfold thetaMax
    exact Real.cos_arcsin _
  have hD : p ^ 2 - z ^ 2 * Real.sin (thetaMax z p) ^ 2 = 0 := by
    rw [hsin, div_pow]
    field_simp <;> ring
  have hle : (p / z) ^ 2 ≤ 1 := by
    have h1 : p / z ≤ 1 := (div_le_one hz).mpr hpz.le
    have h0 : 0 ≤ p / z := (div_pos hp hz).le
    nlinarith
  unfold rMinus
  rw [hD, Real.sqrt_zero, sub_zero, hcos, mul_pow, Real.sq_sqrt (by linarith)]
  field_simp

/-- The discriminant `p² - z² sin² θ` is positive on `(0, θ_max)`. -/
private theorem disc_pos_aux {z p θ : ℝ} (hp : 0 < p) (hpz : p < z) (h0 : 0 < θ)
    (hθ : θ < thetaMax z p) : 0 < p ^ 2 - z ^ 2 * Real.sin θ ^ 2 := by
  have hz : 0 < z := hp.trans hpz
  have hθm : thetaMax z p < π / 2 := Real.arcsin_lt_pi_div_two.mpr ((div_lt_one hz).mpr hpz)
  have hs : Real.sin θ < Real.sin (thetaMax z p) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hθm.le hθ
  rw [sin_thetaMax_aux hp hpz] at hs
  have hsin0 : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hzp : z * (p / z) = p := by field_simp
  have h1 : z * Real.sin θ < p := by
    have := mul_lt_mul_of_pos_left hs hz
    linarith
  nlinarith [mul_pos hz hsin0]

/-- Derivative of `θ ↦ r₊(θ)²` where the discriminant is positive. -/
private theorem hasDerivAt_rPlus_sq_aux {z p θ : ℝ} (hz : z ≠ 0)
    (hD : 0 < p ^ 2 - z ^ 2 * Real.sin θ ^ 2) :
    HasDerivAt (fun θ => rPlus z p θ ^ 2)
      (-(2 * z * Real.sin θ * rPlus z p θ ^ 2 / √(p ^ 2 - z ^ 2 * Real.sin θ ^ 2))) θ := by
  have hsin2 : HasDerivAt (fun θ => Real.sin θ ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
    have h := (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_sin θ)
    convert h using 1
    · funext x
      simp [sq]
    · ring
  have hD' : HasDerivAt (fun θ => p ^ 2 - z ^ 2 * Real.sin θ ^ 2)
      (-(z ^ 2 * (2 * Real.sin θ * Real.cos θ))) θ :=
    (hsin2.const_mul (z ^ 2)).const_sub (p ^ 2)
  have hsq := hD'.sqrt hD.ne'
  have hcos : HasDerivAt (fun θ => z * Real.cos θ) (-(z * Real.sin θ)) θ := by
    have h := (Real.hasDerivAt_cos θ).const_mul z
    convert h using 1
    ring
  have hR := hcos.add hsq
  have hRne : √(p ^ 2 - z ^ 2 * Real.sin θ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  refine (hR.pow 2).congr_deriv ?_
  unfold rPlus
  norm_num
  field_simp
  ring

/-- Derivative of `θ ↦ r₋(θ)²` where the discriminant is positive. -/
private theorem hasDerivAt_rMinus_sq_aux {z p θ : ℝ} (hz : z ≠ 0)
    (hD : 0 < p ^ 2 - z ^ 2 * Real.sin θ ^ 2) :
    HasDerivAt (fun θ => rMinus z p θ ^ 2)
      (2 * z * Real.sin θ * rMinus z p θ ^ 2 / √(p ^ 2 - z ^ 2 * Real.sin θ ^ 2)) θ := by
  have hsin2 : HasDerivAt (fun θ => Real.sin θ ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
    have h := (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_sin θ)
    convert h using 1
    · funext x
      simp [sq]
    · ring
  have hD' : HasDerivAt (fun θ => p ^ 2 - z ^ 2 * Real.sin θ ^ 2)
      (-(z ^ 2 * (2 * Real.sin θ * Real.cos θ))) θ :=
    (hsin2.const_mul (z ^ 2)).const_sub (p ^ 2)
  have hsq := hD'.sqrt hD.ne'
  have hcos : HasDerivAt (fun θ => z * Real.cos θ) (-(z * Real.sin θ)) θ := by
    have h := (Real.hasDerivAt_cos θ).const_mul z
    convert h using 1
    ring
  have hR := hcos.sub hsq
  have hRne : √(p ^ 2 - z ^ 2 * Real.sin θ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  refine (hR.pow 2).congr_deriv ?_
  unfold rMinus
  norm_num
  field_simp
  ring

/-- `θ_max < π`. -/
private theorem thetaMax_lt_pi_aux {z p : ℝ} (hp : 0 < p) (hpz : p < z) :
    thetaMax z p < π := by
  have hz : 0 < z := hp.trans hpz
  have hθm : thetaMax z p < π / 2 := Real.arcsin_lt_pi_div_two.mpr ((div_lt_one hz).mpr hpz)
  linarith [Real.pi_pos]

/-- `θ ↦ r₊(θ)²` is strictly decreasing on `[0, θ_max]`. -/
private theorem rPlus_sq_strictAntiOn_aux {z p : ℝ} (hp : 0 < p) (hpz : p < z) :
    StrictAntiOn (fun θ => rPlus z p θ ^ 2) (Icc 0 (thetaMax z p)) := by
  have hz : 0 < z := hp.trans hpz
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 (thetaMax z p))
  · apply Continuous.continuousOn
    unfold rPlus
    fun_prop
  · intro θ hθ
    rw [interior_Icc] at hθ
    have hD := disc_pos_aux hp hpz hθ.1 hθ.2
    rw [(hasDerivAt_rPlus_sq_aux hz.ne' hD).deriv]
    have hθabs : |θ| ≤ thetaMax z p := by
      rw [abs_of_pos hθ.1]
      exact hθ.2.le
    have hrm : 0 < rMinus z p θ := rMinus_pos hp hpz hθabs
    have hle' : rMinus z p θ ≤ rPlus z p θ := by
      unfold rMinus rPlus
      linarith [Real.sqrt_nonneg (p ^ 2 - z ^ 2 * Real.sin θ ^ 2)]
    have hrp : 0 < rPlus z p θ := lt_of_lt_of_le hrm hle'
    have hsin0 : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2, thetaMax_lt_pi_aux hp hpz])
    have hR : 0 < √(p ^ 2 - z ^ 2 * Real.sin θ ^ 2) := Real.sqrt_pos.mpr hD
    have hpos : 0 < 2 * z * Real.sin θ * rPlus z p θ ^ 2 / √(p ^ 2 - z ^ 2 * Real.sin θ ^ 2) :=
      div_pos (mul_pos (mul_pos (mul_pos two_pos hz) hsin0) (pow_pos hrp 2)) hR
    linarith

/-- `θ ↦ r₋(θ)²` is strictly increasing on `[0, θ_max]`. -/
private theorem rMinus_sq_strictMonoOn_aux {z p : ℝ} (hp : 0 < p) (hpz : p < z) :
    StrictMonoOn (fun θ => rMinus z p θ ^ 2) (Icc 0 (thetaMax z p)) := by
  have hz : 0 < z := hp.trans hpz
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 (thetaMax z p))
  · apply Continuous.continuousOn
    unfold rMinus
    fun_prop
  · intro θ hθ
    rw [interior_Icc] at hθ
    have hD := disc_pos_aux hp hpz hθ.1 hθ.2
    rw [(hasDerivAt_rMinus_sq_aux hz.ne' hD).deriv]
    have hθabs : |θ| ≤ thetaMax z p := by
      rw [abs_of_pos hθ.1]
      exact hθ.2.le
    have hrm : 0 < rMinus z p θ := rMinus_pos hp hpz hθabs
    have hsin0 : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2, thetaMax_lt_pi_aux hp hpz])
    have hR : 0 < √(p ^ 2 - z ^ 2 * Real.sin θ ^ 2) := Real.sqrt_pos.mpr hD
    exact div_pos (mul_pos (mul_pos (mul_pos two_pos hz) hsin0) (pow_pos hrm 2)) hR

/-- Algebra on the `r₊` branch (sympy-checked relations `R² = p² - z² s²`, `s² + c² = 1`). -/
private theorem alg_plus_aux (z p c s R : ℝ) (hR : R ^ 2 = p ^ 2 - z ^ 2 * s ^ 2)
    (hsc : s ^ 2 + c ^ 2 = 1) :
    ((z * c + R) ^ 2 - (z - p) ^ 2) * ((z + p) ^ 2 - (z * c + R) ^ 2)
      = (2 * z * (z * c + R) * s) ^ 2 := by
  linear_combination (-R ^ 2 - 4 * R * c * z - 6 * c ^ 2 * z ^ 2 + p ^ 2 - 3 * s ^ 2 * z ^ 2
      + 2 * z ^ 2) * hR + (z ^ 2 * (-4 * R * c * z - c ^ 2 * z ^ 2 - 4 * p ^ 2 + 3 * s ^ 2 * z ^ 2
      + z ^ 2)) * hsc

/-- Algebra on the `r₋` branch. -/
private theorem alg_minus_aux (z p c s R : ℝ) (hR : R ^ 2 = p ^ 2 - z ^ 2 * s ^ 2)
    (hsc : s ^ 2 + c ^ 2 = 1) :
    ((z * c - R) ^ 2 - (z - p) ^ 2) * ((z + p) ^ 2 - (z * c - R) ^ 2)
      = (2 * z * (z * c - R) * s) ^ 2 := by
  linear_combination (-R ^ 2 + 4 * R * c * z - 6 * c ^ 2 * z ^ 2 + p ^ 2 - 3 * s ^ 2 * z ^ 2
      + 2 * z ^ 2) * hR + (z ^ 2 * (4 * R * c * z - c ^ 2 * z ^ 2 - 4 * p ^ 2 + 3 * s ^ 2 * z ^ 2
      + z ^ 2)) * hsc

/-- `r₊² + (p² - z²) = 2 R r₊`. -/
private theorem alg_I1_plus_aux (z p c s R : ℝ) (hR : R ^ 2 = p ^ 2 - z ^ 2 * s ^ 2)
    (hsc : s ^ 2 + c ^ 2 = 1) :
    (z * c + R) ^ 2 + (p ^ 2 - z ^ 2) = 2 * R * (z * c + R) := by
  linear_combination (-1 : ℝ) * hR + z ^ 2 * hsc

/-- `r₋² + (p² - z²) = -2 R r₋`. -/
private theorem alg_I1_minus_aux (z p c s R : ℝ) (hR : R ^ 2 = p ^ 2 - z ^ 2 * s ^ 2)
    (hsc : s ^ 2 + c ^ 2 = 1) :
    (z * c - R) ^ 2 + (p ^ 2 - z ^ 2) = -(2 * R * (z * c - R)) := by
  linear_combination (-1 : ℝ) * hR + z ^ 2 * hsc

/-- `Hc α` is continuous for `α > 0`. -/
private theorem Hc_continuous_aux {α : ℝ} (hα : 0 < α) : Continuous (Hc α) := by
  unfold Hc
  exact ((continuous_const.sub continuous_id).max continuous_const).rpow_const
    (fun _ => Or.inr (by linarith))

/-- `Hc α s = (1 - s)^{α/2+1}` for `s ≤ 1`, and `Hc α s = 0` for `s ≥ 1`. -/
private theorem Hc_of_le_one_aux {α s : ℝ} (hs : s ≤ 1) : Hc α s = (1 - s) ^ (α / 2 + 1) := by
  unfold Hc
  rw [max_eq_left (by linarith)]

private theorem Hc_of_one_le_aux {α s : ℝ} (hα : 0 < α) (hs : 1 ≤ s) : Hc α s = 0 := by
  unfold Hc
  rw [max_eq_right (by linarith), Real.zero_rpow (by linarith)]

/-- The clamped kernel `Hc α s · (1 + (p² - z²)/s) / √((s - s₋)(s₊ - s))`, Eq. (197) before the
clamp `s ≤ 1` is applied. -/
private def GKer (α z p s : ℝ) : ℝ :=
  Hc α s * (1 + (p ^ 2 - z ^ 2) / s) / √((s - sMinus z p) * (sPlus z p - s))

/-- Pointwise identity on the `r₊` branch: `|σ₊'(θ)| · GKer(σ₊(θ)) = 2 Hc(σ₊(θ))`. -/
private theorem kernel_plus_aux {α z p θ : ℝ} (hp : 0 < p) (hpz : p < z)
    (hθ : θ ∈ Ioo (0 : ℝ) (thetaMax z p)) :
    (2 * z * Real.sin θ * rPlus z p θ ^ 2 / √(p ^ 2 - z ^ 2 * Real.sin θ ^ 2)) *
      GKer α z p (rPlus z p θ ^ 2) = 2 * Hc α (rPlus z p θ ^ 2) := by
  have hz : 0 < z := hp.trans hpz
  have hD := disc_pos_aux hp hpz hθ.1 hθ.2
  have hθabs : |θ| ≤ thetaMax z p := by
    rw [abs_of_pos hθ.1]
    exact hθ.2.le
  have hrm : 0 < rMinus z p θ := rMinus_pos hp hpz hθabs
  have hle' : rMinus z p θ ≤ rPlus z p θ := by
    unfold rMinus rPlus
    linarith [Real.sqrt_nonneg (p ^ 2 - z ^ 2 * Real.sin θ ^ 2)]
  have hrp : 0 < rPlus z p θ := lt_of_lt_of_le hrm hle'
  have hsin0 : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, thetaMax_lt_pi_aux hp hpz, hθ.2])
  have hR : 0 < √(p ^ 2 - z ^ 2 * Real.sin θ ^ 2) := Real.sqrt_pos.mpr hD
  have hR2 : √(p ^ 2 - z ^ 2 * Real.sin θ ^ 2) ^ 2 = p ^ 2 - z ^ 2 * Real.sin θ ^ 2 :=
    Real.sq_sqrt hD.le
  have hsc := Real.sin_sq_add_cos_sq θ
  have hrdef : rPlus z p θ = z * Real.cos θ + √(p ^ 2 - z ^ 2 * Real.sin θ ^ 2) := rfl
  have hprod : (rPlus z p θ ^ 2 - sMinus z p) * (sPlus z p - rPlus z p θ ^ 2)
      = (2 * z * rPlus z p θ * Real.sin θ) ^ 2 := by
    rw [hrdef]
    unfold sMinus sPlus
    exact alg_plus_aux z p (Real.cos θ) (Real.sin θ) _ hR2 hsc
  have hsqrt : √((rPlus z p θ ^ 2 - sMinus z p) * (sPlus z p - rPlus z p θ ^ 2))
      = 2 * z * rPlus z p θ * Real.sin θ := by
    rw [hprod]
    exact Real.sqrt_sq (mul_pos (mul_pos (mul_pos two_pos hz) hrp) hsin0).le
  have hI : rPlus z p θ ^ 2 + (p ^ 2 - z ^ 2)
      = 2 * √(p ^ 2 - z ^ 2 * Real.sin θ ^ 2) * rPlus z p θ := by
    rw [hrdef]
    exact alg_I1_plus_aux z p (Real.cos θ) (Real.sin θ) _ hR2 hsc
  have hr2 : rPlus z p θ ^ 2 ≠ 0 := (pow_pos hrp 2).ne'
  have hq : 1 + (p ^ 2 - z ^ 2) / rPlus z p θ ^ 2
      = 2 * √(p ^ 2 - z ^ 2 * Real.sin θ ^ 2) / rPlus z p θ := by
    have h1 : 1 + (p ^ 2 - z ^ 2) / rPlus z p θ ^ 2
        = (rPlus z p θ ^ 2 + (p ^ 2 - z ^ 2)) / rPlus z p θ ^ 2 := by
      field_simp
    rw [h1, hI]
    field_simp
  have hRne := hR.ne'
  have hrne := hrp.ne'
  have hzne := hz.ne'
  have hsne := hsin0.ne'
  unfold GKer
  rw [hsqrt, hq]
  field_simp

/-- Pointwise identity on the `r₋` branch: `|σ₋'(θ)| · GKer(σ₋(θ)) = -2 Hc(σ₋(θ))`. -/
private theorem kernel_minus_aux {α z p θ : ℝ} (hp : 0 < p) (hpz : p < z)
    (hθ : θ ∈ Ioo (0 : ℝ) (thetaMax z p)) :
    (2 * z * Real.sin θ * rMinus z p θ ^ 2 / √(p ^ 2 - z ^ 2 * Real.sin θ ^ 2)) *
      GKer α z p (rMinus z p θ ^ 2) = -2 * Hc α (rMinus z p θ ^ 2) := by
  have hz : 0 < z := hp.trans hpz
  have hD := disc_pos_aux hp hpz hθ.1 hθ.2
  have hθabs : |θ| ≤ thetaMax z p := by
    rw [abs_of_pos hθ.1]
    exact hθ.2.le
  have hrm : 0 < rMinus z p θ := rMinus_pos hp hpz hθabs
  have hsin0 : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, thetaMax_lt_pi_aux hp hpz, hθ.2])
  have hR : 0 < √(p ^ 2 - z ^ 2 * Real.sin θ ^ 2) := Real.sqrt_pos.mpr hD
  have hR2 : √(p ^ 2 - z ^ 2 * Real.sin θ ^ 2) ^ 2 = p ^ 2 - z ^ 2 * Real.sin θ ^ 2 :=
    Real.sq_sqrt hD.le
  have hsc := Real.sin_sq_add_cos_sq θ
  have hrdef : rMinus z p θ = z * Real.cos θ - √(p ^ 2 - z ^ 2 * Real.sin θ ^ 2) := rfl
  have hprod : (rMinus z p θ ^ 2 - sMinus z p) * (sPlus z p - rMinus z p θ ^ 2)
      = (2 * z * rMinus z p θ * Real.sin θ) ^ 2 := by
    rw [hrdef]
    unfold sMinus sPlus
    exact alg_minus_aux z p (Real.cos θ) (Real.sin θ) _ hR2 hsc
  have hsqrt : √((rMinus z p θ ^ 2 - sMinus z p) * (sPlus z p - rMinus z p θ ^ 2))
      = 2 * z * rMinus z p θ * Real.sin θ := by
    rw [hprod]
    exact Real.sqrt_sq (mul_pos (mul_pos (mul_pos two_pos hz) hrm) hsin0).le
  have hI : rMinus z p θ ^ 2 + (p ^ 2 - z ^ 2)
      = -(2 * √(p ^ 2 - z ^ 2 * Real.sin θ ^ 2) * rMinus z p θ) := by
    rw [hrdef]
    exact alg_I1_minus_aux z p (Real.cos θ) (Real.sin θ) _ hR2 hsc
  have hr2 : rMinus z p θ ^ 2 ≠ 0 := (pow_pos hrm 2).ne'
  have hq : 1 + (p ^ 2 - z ^ 2) / rMinus z p θ ^ 2
      = -(2 * √(p ^ 2 - z ^ 2 * Real.sin θ ^ 2)) / rMinus z p θ := by
    have h1 : 1 + (p ^ 2 - z ^ 2) / rMinus z p θ ^ 2
        = (rMinus z p θ ^ 2 + (p ^ 2 - z ^ 2)) / rMinus z p θ ^ 2 := by
      field_simp
    rw [h1, hI]
    field_simp
  have hRne := hR.ne'
  have hrne := hrm.ne'
  have hzne := hz.ne'
  have hsne := hsin0.ne'
  unfold GKer
  rw [hsqrt, hq]
  field_simp

/-- `GKer` vanishes for `s ≥ 1`. -/
private theorem GKer_of_one_le_aux {α z p s : ℝ} (hα : 0 < α) (hs : 1 ≤ s) :
    GKer α z p s = 0 := by
  unfold GKer
  rw [Hc_of_one_le_aux hα hs, zero_mul, zero_div]

private theorem sin_pos_Ioo_aux {z p θ : ℝ} (hp : 0 < p) (hpz : p < z)
    (hθ : θ ∈ Ioo (0 : ℝ) (thetaMax z p)) : 0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, thetaMax_lt_pi_aux hp hpz, hθ.2])

private theorem rMinus_pos_Ioo_aux {z p θ : ℝ} (hp : 0 < p) (hpz : p < z)
    (hθ : θ ∈ Ioo (0 : ℝ) (thetaMax z p)) : 0 < rMinus z p θ :=
  rMinus_pos hp hpz (by
    rw [abs_of_pos hθ.1]
    exact hθ.2.le)

private theorem rPlus_pos_Ioo_aux {z p θ : ℝ} (hp : 0 < p) (hpz : p < z)
    (hθ : θ ∈ Ioo (0 : ℝ) (thetaMax z p)) : 0 < rPlus z p θ :=
  lt_of_lt_of_le (rMinus_pos_Ioo_aux hp hpz hθ) (by
    unfold rMinus rPlus
    linarith [Real.sqrt_nonneg (p ^ 2 - z ^ 2 * Real.sin θ ^ 2)])

/-- `s₋ ≤ min(s₊, 1)` when `0 < p < z` and `z - p < 1`. -/
private theorem sMinus_le_min_aux {z p : ℝ} (hp : 0 < p) (hpz : p < z) (hz1 : z - p < 1) :
    sMinus z p ≤ min (sPlus z p) 1 := by
  apply le_min
  · unfold sMinus sPlus
    nlinarith [mul_pos (hp.trans hpz) hp]
  · unfold sMinus
    nlinarith

/-- **Eq. (197), unified**: for `0 < p < z` with overlap (`z - p < 1`), `s_max = min(s₊, 1)`. -/
theorem P_alpha_eq_s_integral {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hpz : p < z)
    (hz1 : z - p < 1) :
    P_alpha α z p = -(α + 2)⁻¹ * ∫ s in sMinus z p..min (sPlus z p) 1, sKernel α z p s := by
  have hz : 0 < z := hp.trans hpz
  have hz0 : z ≠ 0 := hz.ne'
  have hθm0 : 0 ≤ thetaMax z p := Real.arcsin_nonneg.mpr (div_nonneg hp.le hz.le)
  have hβ : 0 < α / 2 + 1 := by linarith
  have hcontP : Continuous (fun θ => rPlus z p θ ^ 2) := by
    unfold rPlus
    fun_prop
  have hcontM : Continuous (fun θ => rMinus z p θ ^ 2) := by
    unfold rMinus
    fun_prop
  have hIM : Continuous (fun θ => Hc α (rMinus z p θ ^ 2)) := (Hc_continuous_aux hα).comp hcontM
  have hIP : Continuous (fun θ => Hc α (rPlus z p θ ^ 2)) := (Hc_continuous_aux hα).comp hcontP
  have hHcont : Continuous (fun θ => Hc α (rMinus z p θ ^ 2) - Hc α (rPlus z p θ ^ 2)) :=
    hIM.sub hIP
  -- Step 1: symmetry θ ↦ -θ
  have hevM : ∀ θ, rMinus z p (-θ) = rMinus z p θ := by
    intro θ
    unfold rMinus
    rw [Real.cos_neg, Real.sin_neg, neg_sq]
  have hevP : ∀ θ, rPlus z p (-θ) = rPlus z p θ := by
    intro θ
    unfold rPlus
    rw [Real.cos_neg, Real.sin_neg, neg_sq]
  have hsym : ∫ θ in (-thetaMax z p)..thetaMax z p,
      (Hc α (rMinus z p θ ^ 2) - Hc α (rPlus z p θ ^ 2))
      = 2 * ∫ θ in (0 : ℝ)..thetaMax z p,
        (Hc α (rMinus z p θ ^ 2) - Hc α (rPlus z p θ ^ 2)) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hHcont.intervalIntegrable (μ := volume) (-thetaMax z p) 0)
      (hHcont.intervalIntegrable (μ := volume) 0 (thetaMax z p))
    have hneg := intervalIntegral.integral_comp_neg
      (f := fun θ => Hc α (rMinus z p θ ^ 2) - Hc α (rPlus z p θ ^ 2))
      (a := (0 : ℝ)) (b := thetaMax z p)
    simp only [hevM, hevP, neg_zero] at hneg
    rw [← hsplit, ← hneg]
    ring
  have hsplitH := intervalIntegral.integral_sub
    (hIM.intervalIntegrable (μ := volume) (0 : ℝ) (thetaMax z p))
    (hIP.intervalIntegrable (μ := volume) (0 : ℝ) (thetaMax z p))
  -- Step 2: the r₊ branch (Lebesgue substitution `s = r₊(θ)²`)
  have hanti := rPlus_sq_strictAntiOn_aux hp hpz
  have hcontIccP : ContinuousOn (fun θ => rPlus z p θ ^ 2) (Icc 0 (thetaMax z p)) :=
    hcontP.continuousOn
  have himgP := image_Ioo_of_strictAntiOn hθm0 hcontIccP hanti
  have h0P : rPlus z p 0 ^ 2 = sPlus z p := by
    rw [rPlus_zero_aux hp.le]
    rfl
  have hsetP : (fun θ => rPlus z p θ ^ 2) '' Ioo (0 : ℝ) (thetaMax z p)
      = Ioo (z ^ 2 - p ^ 2) (sPlus z p) := by
    rw [himgP, rPlus_thetaMax_sq_aux hp hpz, h0P]
  have hfP : ∀ θ ∈ Ioo (0 : ℝ) (thetaMax z p), HasDerivWithinAt (fun θ => rPlus z p θ ^ 2)
      (-(2 * z * Real.sin θ * rPlus z p θ ^ 2 / √(p ^ 2 - z ^ 2 * Real.sin θ ^ 2)))
      (Ioo 0 (thetaMax z p)) θ := fun θ hθ =>
    (hasDerivAt_rPlus_sq_aux hz0 (disc_pos_aux hp hpz hθ.1 hθ.2)).hasDerivWithinAt
  have hinjP : Set.InjOn (fun θ => rPlus z p θ ^ 2) (Ioo (0 : ℝ) (thetaMax z p)) :=
    hanti.injOn.mono Ioo_subset_Icc_self
  have hptP : ∀ θ ∈ Ioo (0 : ℝ) (thetaMax z p),
      |-(2 * z * Real.sin θ * rPlus z p θ ^ 2 / √(p ^ 2 - z ^ 2 * Real.sin θ ^ 2))| •
        GKer α z p (rPlus z p θ ^ 2) = 2 * Hc α (rPlus z p θ ^ 2) := by
    intro θ hθ
    have hsin0 := sin_pos_Ioo_aux hp hpz hθ
    have hrp := rPlus_pos_Ioo_aux hp hpz hθ
    have hR : 0 < √(p ^ 2 - z ^ 2 * Real.sin θ ^ 2) :=
      Real.sqrt_pos.mpr (disc_pos_aux hp hpz hθ.1 hθ.2)
    rw [smul_eq_mul, abs_neg,
      abs_of_pos (div_pos (mul_pos (mul_pos (mul_pos two_pos hz) hsin0) (pow_pos hrp 2)) hR)]
    exact kernel_plus_aux hp hpz hθ
  have hintP : IntegrableOn (GKer α z p) (Ioo (z ^ 2 - p ^ 2) (sPlus z p)) := by
    rw [← hsetP, MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioo hfP hinjP]
    exact ((continuous_const.mul hIP).integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun θ hθ => (hptP θ hθ).symm) measurableSet_Ioo
  have hAplus : ∫ s in Ioo (z ^ 2 - p ^ 2) (sPlus z p), GKer α z p s
      = 2 * ∫ θ in (0 : ℝ)..thetaMax z p, Hc α (rPlus z p θ ^ 2) := by
    rw [← hsetP, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hfP
      hinjP (GKer α z p), MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hptP,
      MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le hθm0,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  -- Step 3: the r₋ branch (Lebesgue substitution `s = r₋(θ)²`)
  have hmono := rMinus_sq_strictMonoOn_aux hp hpz
  have hcontIccM : ContinuousOn (fun θ => rMinus z p θ ^ 2) (Icc 0 (thetaMax z p)) :=
    hcontM.continuousOn
  have himgM := image_Ioo_of_strictMonoOn hθm0 hcontIccM hmono
  have h0M : rMinus z p 0 ^ 2 = sMinus z p := by
    rw [rMinus_zero_aux hp.le]
    rfl
  have hsetM : (fun θ => rMinus z p θ ^ 2) '' Ioo (0 : ℝ) (thetaMax z p)
      = Ioo (sMinus z p) (z ^ 2 - p ^ 2) := by
    rw [himgM, rMinus_thetaMax_sq_aux hp hpz, h0M]
  have hfM : ∀ θ ∈ Ioo (0 : ℝ) (thetaMax z p), HasDerivWithinAt (fun θ => rMinus z p θ ^ 2)
      (2 * z * Real.sin θ * rMinus z p θ ^ 2 / √(p ^ 2 - z ^ 2 * Real.sin θ ^ 2))
      (Ioo 0 (thetaMax z p)) θ := fun θ hθ =>
    (hasDerivAt_rMinus_sq_aux hz0 (disc_pos_aux hp hpz hθ.1 hθ.2)).hasDerivWithinAt
  have hinjM : Set.InjOn (fun θ => rMinus z p θ ^ 2) (Ioo (0 : ℝ) (thetaMax z p)) :=
    hmono.injOn.mono Ioo_subset_Icc_self
  have hptM : ∀ θ ∈ Ioo (0 : ℝ) (thetaMax z p),
      |2 * z * Real.sin θ * rMinus z p θ ^ 2 / √(p ^ 2 - z ^ 2 * Real.sin θ ^ 2)| •
        GKer α z p (rMinus z p θ ^ 2) = -2 * Hc α (rMinus z p θ ^ 2) := by
    intro θ hθ
    have hsin0 := sin_pos_Ioo_aux hp hpz hθ
    have hrm := rMinus_pos_Ioo_aux hp hpz hθ
    have hR : 0 < √(p ^ 2 - z ^ 2 * Real.sin θ ^ 2) :=
      Real.sqrt_pos.mpr (disc_pos_aux hp hpz hθ.1 hθ.2)
    rw [smul_eq_mul,
      abs_of_pos (div_pos (mul_pos (mul_pos (mul_pos two_pos hz) hsin0) (pow_pos hrm 2)) hR)]
    exact kernel_minus_aux hp hpz hθ
  have hintM : IntegrableOn (GKer α z p) (Ioo (sMinus z p) (z ^ 2 - p ^ 2)) := by
    rw [← hsetM, MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioo hfM hinjM]
    exact ((continuous_const.mul hIM).integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun θ hθ => (hptM θ hθ).symm) measurableSet_Ioo
  have hAminus : ∫ s in Ioo (sMinus z p) (z ^ 2 - p ^ 2), GKer α z p s
      = -2 * ∫ θ in (0 : ℝ)..thetaMax z p, Hc α (rMinus z p θ ^ 2) := by
    rw [← hsetM, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hfM
      hinjM (GKer α z p), MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hptM,
      MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le hθm0,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  -- Step 4: integrability and splitting at `s = z² - p²`
  have hab1 : sMinus z p ≤ z ^ 2 - p ^ 2 := by
    unfold sMinus
    nlinarith
  have hab2 : z ^ 2 - p ^ 2 ≤ sPlus z p := by
    unfold sPlus
    nlinarith [mul_pos hz hp]
  have hI1 : IntervalIntegrable (GKer α z p) volume (sMinus z p) (z ^ 2 - p ^ 2) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab1).mpr hintM
  have hI2 : IntervalIntegrable (GKer α z p) volume (z ^ 2 - p ^ 2) (sPlus z p) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab2).mpr hintP
  have hGint : IntervalIntegrable (GKer α z p) volume (sMinus z p) (sPlus z p) :=
    hI1.trans hI2
  have hsplitG : ∫ s in sMinus z p..sPlus z p, GKer α z p s
      = (∫ s in sMinus z p..(z ^ 2 - p ^ 2), GKer α z p s)
        + ∫ s in (z ^ 2 - p ^ 2)..sPlus z p, GKer α z p s :=
    (intervalIntegral.integral_add_adjacent_intervals hI1 hI2).symm
  have hIvA : ∫ s in sMinus z p..(z ^ 2 - p ^ 2), GKer α z p s
      = -2 * ∫ θ in (0 : ℝ)..thetaMax z p, Hc α (rMinus z p θ ^ 2) := by
    rw [intervalIntegral.integral_of_le hab1, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      hAminus]
  have hIvB : ∫ s in (z ^ 2 - p ^ 2)..sPlus z p, GKer α z p s
      = 2 * ∫ θ in (0 : ℝ)..thetaMax z p, Hc α (rPlus z p θ ^ 2) := by
    rw [intervalIntegral.integral_of_le hab2, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      hAplus]
  -- Step 5: the clamp `s ≤ 1` (`GKer = sKernel` below `1`, `GKer = 0` above `1`)
  have hsm := sMinus_le_min_aux hp hpz hz1
  have hEqK : Set.EqOn (sKernel α z p) (GKer α z p) (uIcc (sMinus z p) (min (sPlus z p) 1)) := by
    intro s hs
    rw [Set.uIcc_of_le hsm] at hs
    have hs1 : s ≤ 1 := le_trans hs.2 (min_le_right _ _)
    unfold sKernel GKer
    rw [Hc_of_le_one_aux hs1]
  have hE2 : ∫ s in sMinus z p..sPlus z p, GKer α z p s
      = ∫ s in sMinus z p..min (sPlus z p) 1, GKer α z p s := by
    by_cases h : sPlus z p ≤ 1
    · rw [min_eq_left h]
    · have h1 : (1 : ℝ) ≤ sPlus z p := le_of_lt (not_le.mp h)
      rw [min_eq_right (le_of_lt (not_le.mp h))]
      have hmem1 : (1 : ℝ) ∈ uIcc (sMinus z p) (sPlus z p) :=
        Set.mem_uIcc.mpr (Or.inl ⟨le_trans hsm (min_le_right _ _), h1⟩)
      have hsub1 : IntervalIntegrable (GKer α z p) volume (sMinus z p) 1 :=
        hGint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem1)
      have hsub2 : IntervalIntegrable (GKer α z p) volume 1 (sPlus z p) :=
        hGint.mono_set (Set.uIcc_subset_uIcc hmem1 Set.right_mem_uIcc)
      rw [← intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2]
      have hz2 : ∫ s in (1 : ℝ)..sPlus z p, GKer α z p s = 0 := by
        have hz' : EqOn (GKer α z p) (fun _ => (0 : ℝ)) (uIcc (1 : ℝ) (sPlus z p)) := by
          intro s hs
          rw [Set.uIcc_of_le h1] at hs
          exact GKer_of_one_le_aux hα hs.1
        rw [intervalIntegral.integral_congr hz']
        simp
      rw [hz2, add_zero]
  have hK : ∫ s in sMinus z p..min (sPlus z p) 1, sKernel α z p s
      = ∫ s in sMinus z p..sPlus z p, GKer α z p s :=
    (intervalIntegral.integral_congr hEqK).trans hE2.symm
  rw [P_alpha_eq_theta_integral hα hp hpz, hsym, hsplitH, hK, hsplitG, hIvA, hIvB]
  ring

/-- **Eq. (197), interior case** (`z + p ≤ 1`, `s_max = s₊`). -/
theorem P_alpha_eq_s_integral_interior {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hpz : p < z)
    (hzp : z + p ≤ 1) :
    P_alpha α z p = -(α + 2)⁻¹ * ∫ s in sMinus z p..sPlus z p, sKernel α z p s := by
  have hz1 : z - p < 1 := by linarith
  have hs1 : sPlus z p ≤ 1 := by
    unfold sPlus
    nlinarith [mul_nonneg (add_pos (hp.trans hpz) hp).le (sub_nonneg.mpr hzp)]
  rw [P_alpha_eq_s_integral hα hp hpz hz1, min_eq_left hs1]

/-- **Eq. (197), limb case** (`1 - p < z < 1 + p`, `s_max = 1`). -/
theorem P_alpha_eq_s_integral_limb {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hpz : p < z)
    (h1 : 1 - p < z) (h2 : z < 1 + p) :
    P_alpha α z p = -(α + 2)⁻¹ * ∫ s in sMinus z p..1, sKernel α z p s := by
  have hz1 : z - p < 1 := by linarith
  have hzp1 : 1 < z + p := by linarith
  have hs1 : 1 ≤ sPlus z p := by
    unfold sPlus
    nlinarith
  rw [P_alpha_eq_s_integral hα hp hpz hz1, min_eq_right hs1]

/-! ### Step 4: the φ-form and Eq. (193) -/

/-- Lower rim angle: `rimS z p φ ≤ 1 ⇔ φ ∈ [phiLo, π]` on `[0, π]`. It is `0` in the interior
(`Real.arccos` clamps arguments `≥ 1` to `0`). -/
def phiLo (z p : ℝ) : ℝ := Real.arccos ((1 - z ^ 2 - p ^ 2) / (2 * z * p))

theorem phiLo_eq_zero_of_interior {z p : ℝ} (hp : 0 < p) (hpz : p < z) (hzp : z + p ≤ 1) :
    phiLo z p = 0 := by
  have hz : 0 < z := hp.trans hpz
  have h2 : 0 < 2 * z * p := mul_pos (mul_pos two_pos hz) hp
  unfold phiLo
  rw [Real.arccos_eq_zero, le_div_iff₀ h2]
  nlinarith [mul_nonneg (add_pos hz hp).le (sub_nonneg.mpr hzp)]

/-- `s = rimS z p φ` on `(phiLo, π)` turns Eq. (197) into a smooth integral over the rim. -/
theorem s_integral_eq_phi_integral {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hpz : p < z)
    (hz1 : z - p < 1) :
    ∫ s in sMinus z p..min (sPlus z p) 1, sKernel α z p s =
      ∫ φ in phiLo z p..π,
        (1 - rimS z p φ) ^ (α / 2 + 1) * (1 + (p ^ 2 - z ^ 2) / rimS z p φ) := by
  have hz : 0 < z := hp.trans hpz
  have hz0 : 0 < 2 * z * p := mul_pos (mul_pos two_pos hz) hp
  have hlo0 : 0 ≤ phiLo z p := Real.arccos_nonneg _
  have hloπ : phiLo z p ≤ π := Real.arccos_le_pi _
  have hcont : ContinuousOn (rimS z p) (Icc (phiLo z p) π) := by
    apply Continuous.continuousOn
    unfold rimS
    fun_prop
  have hanti : StrictAntiOn (rimS z p) (Icc (phiLo z p) π) := by
    intro a ha b hb hab
    have ha0 : a ∈ Icc (0 : ℝ) π := ⟨le_trans hlo0 ha.1, ha.2⟩
    have hb0 : b ∈ Icc (0 : ℝ) π := ⟨le_trans hlo0 hb.1, hb.2⟩
    have hc := Real.strictAntiOn_cos ha0 hb0 hab
    unfold rimS
    nlinarith [mul_lt_mul_of_pos_left hc hz0]
  have hI : rimS z p '' Ioo (phiLo z p) π = Ioo (rimS z p π) (rimS z p (phiLo z p)) :=
    image_Ioo_of_strictAntiOn hloπ hcont hanti
  have hπ : rimS z p π = sMinus z p := by
    unfold rimS sMinus
    rw [Real.cos_pi]
    ring
  have hlo : rimS z p (phiLo z p) = min (sPlus z p) 1 := by
    by_cases hzp : z + p ≤ 1
    · rw [phiLo_eq_zero_of_interior hp hpz hzp]
      have hs1 : sPlus z p ≤ 1 := by
        unfold sPlus
        nlinarith
      rw [min_eq_left hs1]
      unfold rimS sPlus
      rw [Real.cos_zero]
      ring
    · have hs1 : 1 ≤ sPlus z p := by
        unfold sPlus
        nlinarith
      rw [min_eq_right hs1]
      have hc1 : -1 ≤ (1 - z ^ 2 - p ^ 2) / (2 * z * p) := by
        rw [le_div_iff₀ hz0]
        nlinarith
      have hc2 : (1 - z ^ 2 - p ^ 2) / (2 * z * p) ≤ 1 := by
        rw [div_le_iff₀ hz0]
        nlinarith
      unfold rimS phiLo
      rw [Real.cos_arccos hc1 hc2]
      field_simp
      ring
  have hImg : rimS z p '' Ioo (phiLo z p) π = Ioo (sMinus z p) (min (sPlus z p) 1) := by
    rw [hI, hπ, hlo]
  have hsm : sMinus z p ≤ min (sPlus z p) 1 := by
    apply le_min
    · unfold sMinus sPlus
      nlinarith [mul_pos hz hp]
    · unfold sMinus
      nlinarith
  have hderiv : ∀ φ ∈ Ioo (phiLo z p) π,
      HasDerivWithinAt (rimS z p) (-(2 * z * p * Real.sin φ)) (Ioo (phiLo z p) π) φ := by
    intro φ _
    apply HasDerivAt.hasDerivWithinAt
    have h := ((Real.hasDerivAt_cos φ).const_mul (2 * z * p)).const_add (z ^ 2 + p ^ 2)
    unfold rimS
    convert h using 1
    ring
  have hinj : Set.InjOn (rimS z p) (Ioo (phiLo z p) π) :=
    hanti.injOn.mono Ioo_subset_Icc_self
  rw [intervalIntegral.integral_of_le hsm, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hloπ, MeasureTheory.integral_Ioc_eq_integral_Ioo, ← hImg,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
  intro φ hφ
  dsimp only
  have hφ0 : 0 < φ := lt_of_le_of_lt hlo0 hφ.1
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφ.2
  have hprod : (rimS z p φ - sMinus z p) * (sPlus z p - rimS z p φ)
      = (2 * z * p * Real.sin φ) ^ 2 := by
    unfold rimS sMinus sPlus
    linear_combination (-4 * z ^ 2 * p ^ 2) * Real.sin_sq_add_cos_sq φ
  have hsq : √((rimS z p φ - sMinus z p) * (sPlus z p - rimS z p φ))
      = 2 * z * p * Real.sin φ := by
    rw [hprod]
    exact Real.sqrt_sq (mul_pos hz0 hsin).le
  have hRpos : 0 < rimS z p φ := by
    have hid : rimS z p φ = (z + p * Real.cos φ) ^ 2 + (p * Real.sin φ) ^ 2 := by
      unfold rimS
      linear_combination (-p ^ 2) * Real.sin_sq_add_cos_sq φ
    rw [hid]
    have := pow_pos (mul_pos hp hsin) 2
    nlinarith [sq_nonneg (z + p * Real.cos φ)]
  have hne : 2 * z * p * Real.sin φ ≠ 0 := (mul_pos hz0 hsin).ne'
  unfold sKernel
  rw [hsq, smul_eq_mul, abs_neg, abs_of_pos (mul_pos hz0 hsin)]
  have hRne : rimS z p φ ≠ 0 := hRpos.ne'
  field_simp

/-- **φ-form** of `P_α` (all regimes with `0 < p < z`, `z - p < 1`). -/
theorem P_alpha_eq_phi_integral {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hpz : p < z)
    (hz1 : z - p < 1) :
    P_alpha α z p = -(α + 2)⁻¹ * ∫ φ in phiLo z p..π,
        (1 - rimS z p φ) ^ (α / 2 + 1) * (1 + (p ^ 2 - z ^ 2) / rimS z p φ) := by
  rw [P_alpha_eq_s_integral hα hp hpz hz1, s_integral_eq_phi_integral hα hp hpz hz1]

/-- The radial field `u/|u|²` has zero flux through a circle not enclosing the origin:
`∫₀^{2π} (p + z cos φ)/r(φ)² dφ = 0` for `0 < p < z`. Proof: FTC with
`θ(φ) = arctan (p sin φ / (z + p cos φ))`, `θ'(φ) = p (p + z cos φ)/r(φ)²`. -/
theorem integral_rim_flux_eq_zero {z p : ℝ} (hp : 0 < p) (hpz : p < z) :
    ∫ φ in (0 : ℝ)..2 * π, (p + z * Real.cos φ) / rimS z p φ = 0 := by
  have hz : 0 < z := hp.trans hpz
  have hD : ∀ φ : ℝ, 0 < z + p * Real.cos φ := by
    intro φ
    have := Real.neg_one_le_cos φ
    nlinarith
  have hrS : ∀ φ : ℝ, rimS z p φ = (z + p * Real.cos φ) ^ 2 + (p * Real.sin φ) ^ 2 := by
    intro φ
    unfold rimS
    linear_combination (-p ^ 2) * Real.sin_sq_add_cos_sq φ
  have hrpos : ∀ φ : ℝ, 0 < rimS z p φ := by
    intro φ
    rw [hrS φ]
    have := pow_pos (hD φ) 2
    nlinarith [sq_nonneg (p * Real.sin φ)]
  have hF : ∀ φ ∈ uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun φ => Real.arctan (p * Real.sin φ / (z + p * Real.cos φ)))
        (p * (p + z * Real.cos φ) / rimS z p φ) φ := by
    intro φ _
    have hN : HasDerivAt (fun φ => p * Real.sin φ) (p * Real.cos φ) φ :=
      (Real.hasDerivAt_sin φ).const_mul p
    have hDd : HasDerivAt (fun φ => z + p * Real.cos φ) (-(p * Real.sin φ)) φ := by
      have := ((Real.hasDerivAt_cos φ).const_mul p).const_add z
      simpa using this
    have ha := (hN.div hDd (hD φ).ne').arctan
    have ha' : HasDerivAt (fun φ => Real.arctan (p * Real.sin φ / (z + p * Real.cos φ)))
        (1 / (1 + (p * Real.sin φ / (z + p * Real.cos φ)) ^ 2) *
          ((p * Real.cos φ * (z + p * Real.cos φ) - p * Real.sin φ * -(p * Real.sin φ))
            / (z + p * Real.cos φ) ^ 2)) φ := ha
    convert ha' using 1
    have hsc := Real.sin_sq_add_cos_sq φ
    have key : p * Real.cos φ * (z + p * Real.cos φ)
        - p * Real.sin φ * -(p * Real.sin φ) = p * (p + z * Real.cos φ) := by
      linear_combination p ^ 2 * hsc
    rw [key, hrS φ]
    have hDne : z + p * Real.cos φ ≠ 0 := (hD φ).ne'
    have hden : (z + p * Real.cos φ) ^ 2 + (p * Real.sin φ) ^ 2 ≠ 0 := by
      rw [← hrS φ]; exact (hrpos φ).ne'
    field_simp
  have hcont : Continuous (fun φ => p * (p + z * Real.cos φ) / rimS z p φ) := by
    have hnum : Continuous (fun φ : ℝ => p * (p + z * Real.cos φ)) := by fun_prop
    have hden : Continuous (fun φ : ℝ => rimS z p φ) := by
      unfold rimS; fun_prop
    exact hnum.div hden (fun φ => (hrpos φ).ne')
  have hint : IntervalIntegrable (fun φ => p * (p + z * Real.cos φ) / rimS z p φ) volume
      0 (2 * π) := hcont.intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ hφ => hF φ hφ) hint
  have hval : (fun φ => Real.arctan (p * Real.sin φ / (z + p * Real.cos φ))) (2 * π)
      - (fun φ => Real.arctan (p * Real.sin φ / (z + p * Real.cos φ))) 0 = 0 := by
    simp [Real.sin_two_pi]
  have hmul : ∫ φ in (0 : ℝ)..2 * π, p * (p + z * Real.cos φ) / rimS z p φ
      = p * ∫ φ in (0 : ℝ)..2 * π, (p + z * Real.cos φ) / rimS z p φ := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext φ
    ring
  rw [hmul] at hFTC
  have h0 : p * ∫ φ in (0 : ℝ)..2 * π, (p + z * Real.cos φ) / rimS z p φ = 0 :=
    hFTC.trans hval
  exact (mul_eq_zero.mp h0).resolve_left hp.ne'

/-- `r(φ)² = z² + p² + 2 z p cos φ` is positive for `0 < p < z`. -/
private theorem rimS_pos_aux {z p : ℝ} (hp : 0 < p) (hpz : p < z) (φ : ℝ) :
    0 < rimS z p φ := by
  unfold rimS
  nlinarith [Real.neg_one_le_cos φ, mul_pos (hp.trans hpz) hp,
    mul_pos (sub_pos.mpr hpz) (sub_pos.mpr hpz)]

/-- `r(φ)² + (p² - z²) = 2 p (p + z cos φ)`. -/
private theorem rimS_add_sq_sub_sq_aux (z p φ : ℝ) :
    rimS z p φ + (p ^ 2 - z ^ 2) = 2 * p * (p + z * Real.cos φ) := by
  unfold rimS
  ring

/-- Even reflection of a function of `cos φ` over a full period. -/
private theorem integral_comp_cos_two_pi_aux (F : ℝ → ℝ) (hF : ContinuousOn F (Icc (-1) 1)) :
    ∫ φ in (0 : ℝ)..2 * π, F (Real.cos φ) = 2 * ∫ φ in (0 : ℝ)..π, F (Real.cos φ) := by
  have hcosMaps : MapsTo Real.cos univ (Icc (-1) 1) := fun φ _ =>
    ⟨Real.neg_one_le_cos φ, Real.cos_le_one φ⟩
  have hcont : Continuous fun φ => F (Real.cos φ) :=
    continuousOn_univ.mp (hF.comp Real.continuous_cos.continuousOn hcosMaps)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 π) (hcont.intervalIntegrable (μ := volume) π (2 * π))
  have hrefl := intervalIntegral.integral_comp_sub_left (fun φ => F (Real.cos φ)) (a := 0)
    (b := π) (2 * π)
  have e1 : 2 * π - π = π := by ring
  have e2 : 2 * π - 0 = 2 * π := by ring
  simp only [Real.cos_two_pi_sub, e1, e2] at hrefl
  rw [← hsplit, ← hrefl]
  ring

/-- **Eq. (193)**: interior rim integral for `D_α` (`0 < p < z`, `z + p ≤ 1`). -/
theorem D_alpha_eq_rim_integral {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hpz : p < z)
    (hzp : z + p ≤ 1) :
    D_alpha α z p = (π * p)⁻¹ * ∫ φ in (0 : ℝ)..2 * π,
      (1 - (1 - rimS z p φ) ^ (α / 2 + 1)) / ((α + 2) * rimS z p φ) * (p + z * Real.cos φ) := by
  have hz : 0 < z := hp.trans hpz
  have hz1 : z - p < 1 := by linarith
  have hzabs : |z| + p ≤ 1 := by
    rw [abs_of_pos hz]
    exact hzp
  have hPD : P_alpha α z p = π * p ^ 2 * D_alpha α z p :=
    P_alpha_eq_pi_mul_sq_mul_D_alpha α hp hzabs
  have hP : P_alpha α z p = -(α + 2)⁻¹ * ∫ φ in (0 : ℝ)..π,
      (1 - rimS z p φ) ^ (α / 2 + 1) * (1 + (p ^ 2 - z ^ 2) / rimS z p φ) := by
    rw [P_alpha_eq_phi_integral hα hp hpz hz1, phiLo_eq_zero_of_interior hp hpz hzp]
  have hβ : 0 < α / 2 + 1 := by linarith
  have hα2 : α + 2 ≠ 0 := (by linarith : (0 : ℝ) < α + 2).ne'
  have hp0 : p ≠ 0 := hp.ne'
  have hRpos : ∀ φ, 0 < rimS z p φ := fun φ => rimS_pos_aux hp hpz φ
  have hRc : Continuous (fun φ => rimS z p φ) := by
    unfold rimS
    fun_prop
  -- `1 + (p² - z²)/r² = 2 p (p + z cos φ)/r²`
  have hqR : ∀ φ, 1 + (p ^ 2 - z ^ 2) / rimS z p φ
      = 2 * p * (p + z * Real.cos φ) / rimS z p φ := by
    intro φ
    have hR := (hRpos φ).ne'
    rw [← rimS_add_sq_sub_sq_aux z p φ]
    field_simp
  -- split the integrand
  have hT : ∀ φ, (1 - (1 - rimS z p φ) ^ (α / 2 + 1)) / ((α + 2) * rimS z p φ)
        * (p + z * Real.cos φ)
      = (1 / (2 * p * (α + 2))) * (1 + (p ^ 2 - z ^ 2) / rimS z p φ)
        - (1 / (2 * p * (α + 2))) * ((1 - rimS z p φ) ^ (α / 2 + 1)
          * (1 + (p ^ 2 - z ^ 2) / rimS z p φ)) := by
    intro φ
    have hR := (hRpos φ).ne'
    rw [hqR φ]
    field_simp
  have hint1 : IntervalIntegrable
      (fun φ => (1 / (2 * p * (α + 2))) * (1 + (p ^ 2 - z ^ 2) / rimS z p φ)) volume 0 (2 * π) := by
    apply Continuous.intervalIntegrable
    exact continuous_const.mul
      (continuous_const.add (continuous_const.div hRc (fun φ => (hRpos φ).ne')))
  have hint2 : IntervalIntegrable
      (fun φ => (1 / (2 * p * (α + 2))) * ((1 - rimS z p φ) ^ (α / 2 + 1)
        * (1 + (p ^ 2 - z ^ 2) / rimS z p φ))) volume 0 (2 * π) := by
    apply Continuous.intervalIntegrable
    exact continuous_const.mul
      ((((continuous_const.sub hRc)).rpow_const (fun _ => Or.inr hβ.le)).mul
        (continuous_const.add (continuous_const.div hRc (fun φ => (hRpos φ).ne'))))
  have hI : ∫ φ in (0 : ℝ)..2 * π,
      (1 - (1 - rimS z p φ) ^ (α / 2 + 1)) / ((α + 2) * rimS z p φ) * (p + z * Real.cos φ)
      = (∫ φ in (0 : ℝ)..2 * π, (1 / (2 * p * (α + 2))) * (1 + (p ^ 2 - z ^ 2) / rimS z p φ))
        - ∫ φ in (0 : ℝ)..2 * π, (1 / (2 * p * (α + 2))) * ((1 - rimS z p φ) ^ (α / 2 + 1)
          * (1 + (p ^ 2 - z ^ 2) / rimS z p φ)) := by
    rw [← intervalIntegral.integral_sub hint1 hint2]
    exact intervalIntegral.integral_congr (fun φ _ => hT φ)
  -- the `1 + q/r²` part vanishes by the rim flux identity
  have hq0 : ∫ φ in (0 : ℝ)..2 * π, (1 / (2 * p * (α + 2))) * (1 + (p ^ 2 - z ^ 2) / rimS z p φ)
      = 0 := by
    have hpt : ∀ φ, (1 / (2 * p * (α + 2))) * (1 + (p ^ 2 - z ^ 2) / rimS z p φ)
        = (1 / (α + 2)) * ((p + z * Real.cos φ) / rimS z p φ) := by
      intro φ
      have hR := (hRpos φ).ne'
      rw [hqR φ]
      field_simp
    rw [intervalIntegral.integral_congr (fun φ _ => hpt φ), intervalIntegral.integral_const_mul,
      integral_rim_flux_eq_zero hp hpz, mul_zero]
  -- the `(1 - r²)^{α/2+1}` part by the full-period reflection
  have hden : Continuous (fun c : ℝ => z ^ 2 + p ^ 2 + 2 * z * p * c) := by
    fun_prop
  have hFc : ContinuousOn (fun c : ℝ => (1 - (z ^ 2 + p ^ 2 + 2 * z * p * c)) ^ (α / 2 + 1)
      * (1 + (p ^ 2 - z ^ 2) / (z ^ 2 + p ^ 2 + 2 * z * p * c))) (Icc (-1) 1) := by
    apply ContinuousOn.mul
    · exact ((continuous_const.sub hden).rpow_const (fun _ => Or.inr hβ.le)).continuousOn
    · apply ContinuousOn.add continuousOn_const
      apply ContinuousOn.div continuousOn_const hden.continuousOn
      intro c hc
      apply ne_of_gt
      nlinarith [mul_nonneg (mul_pos hz hp).le (show (0 : ℝ) ≤ c + 1 by linarith [hc.1]),
        mul_pos (sub_pos.mpr hpz) (sub_pos.mpr hpz)]
  have hF2 : ∫ φ in (0 : ℝ)..2 * π,
      (1 - rimS z p φ) ^ (α / 2 + 1) * (1 + (p ^ 2 - z ^ 2) / rimS z p φ)
      = 2 * ∫ φ in (0 : ℝ)..π,
        (1 - rimS z p φ) ^ (α / 2 + 1) * (1 + (p ^ 2 - z ^ 2) / rimS z p φ) :=
    integral_comp_cos_two_pi_aux
      (fun c : ℝ => (1 - (z ^ 2 + p ^ 2 + 2 * z * p * c)) ^ (α / 2 + 1)
        * (1 + (p ^ 2 - z ^ 2) / (z ^ 2 + p ^ 2 + 2 * z * p * c))) hFc
  have hD : D_alpha α z p = P_alpha α z p / (π * p ^ 2) := by
    rw [hPD]
    field_simp
  rw [hI, hq0, intervalIntegral.integral_const_mul, hF2, hD, hP]
  field_simp
  ring

end Pizzetti.Exact
