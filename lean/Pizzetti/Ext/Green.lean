import Pizzetti.Ext.Defs
import Pizzetti.Exact.LineIntegral
import Pizzetti.Exact.Derivatives

/-!
# Item 12: Green's line integral when the stellar centre lies inside the occulter (`z ≤ p`)

Paper: `/astro/papers/pizzetti_transit/paper.tex`, Sect. 2.3 "Line-integral forms",
Eq. `eq:ref` (line 196) and Eq. `eq:P1d` (line 200); Sect. 4 (strategy, line ~362: Green's
quadrature is the fallback "for the rare samples with `z ≤ p` outside the interior-series
domain" and the reference for `p ≥ 0.3`). The existing Lean results
`Pizzetti.Exact.D_alpha_eq_rim_integral` (LineIntegral.lean:1345), `P_alpha_eq_s_integral`
(:929) and `P_alpha_eq_phi_integral` (:1243) need `p < z`.

For `z < p` the radial field `u G(|u|)/|u|²`, `G(r) = (1 - (1 - r²)^{α/2+1})/(α + 2)`, is still
smooth (`G(r)/r²` is a function of `r²`), so Eq. (`eq:ref`) holds unchanged, but the part
`(p + z cos φ)/r²` of the rim integrand now has flux `2π/p` (winding number 1) instead of `0`,
so every algebraic form picks up `+ 2π/(α + 2)` (for `α = 1` this is Mandel & Agol's
`(2/3) Θ(p - z)` times `π`). Checked numerically (mpmath, 2-D quadrature) for interior and limb
points with `z < p`, including `p > 1` and full coverage of the star.

* `integral_rim_flux_eq_two_pi_div`: `∫_0^{2π} (p + z cos φ)/r(φ)² dφ = 2π/p` for `0 ≤ z < p`.
* `P_alpha_eq_phi_integral_of_lt`: `P_α = 2π/(α+2) - (α+2)⁻¹ ∫_{φ_lo}^{π} ...` for `0 < z < p`
  (interior, limb and `z ≤ p - 1` alike).
* `P_alpha_eq_s_integral_interior_of_lt`, `P_alpha_eq_s_integral_limb_of_lt`: the `s`-forms.
* `D_alpha_eq_rim_integral_of_le`: Eq. (`eq:ref`) for `0 ≤ z ≤ p`, `z + p ≤ 1`.
-/

noncomputable section

open MeasureTheory Real Set

namespace Pizzetti.Ext

open Pizzetti.Exact
open Filter Topology

/-- Flux of `u/|u|²` through the occulter's rim when the origin is inside:
`∫_0^{2π} (p + z cos φ)/(z² + p² + 2zp cos φ) dφ = 2π/p` for `0 ≤ z < p`.

Proof plan: FTC as in `Pizzetti.Exact.integral_rim_flux_eq_zero` (LineIntegral.lean:1252)
with the primitive `F(φ) = (φ - arctan(z sin φ/(p + z cos φ)))/p` (the argument of
`z + p e^{iφ}` divided by `p`), smooth on all of `ℝ` because `p + z cos φ ≥ p - z > 0`:
`F' = (p + z cos φ)/rimS` (`Real.hasDerivAt_arctan`, `HasDerivAt.div`, `field_simp`, `ring`),
`intervalIntegral.integral_eq_sub_of_hasDerivAt`, `Real.sin_two_pi`, `Real.cos_two_pi`. -/
theorem integral_rim_flux_eq_two_pi_div {z p : ℝ} (hp : 0 < p) (hz : 0 ≤ z) (hzp : z < p) :
    ∫ φ in (0 : ℝ)..2 * π, (p + z * Real.cos φ) / rimS z p φ = 2 * π / p := by
  have hD : ∀ φ : ℝ, 0 < p + z * Real.cos φ := by
    intro φ
    have := Real.neg_one_le_cos φ
    nlinarith
  have hrS : ∀ φ : ℝ, rimS z p φ = (p + z * Real.cos φ) ^ 2 + (z * Real.sin φ) ^ 2 := by
    intro φ
    unfold rimS
    linear_combination (-z ^ 2) * Real.sin_sq_add_cos_sq φ
  have hF : ∀ φ ∈ uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun φ => φ - Real.arctan (z * Real.sin φ / (p + z * Real.cos φ)))
        (p * (p + z * Real.cos φ) / rimS z p φ) φ := by
    intro φ _
    have hN : HasDerivAt (fun φ => z * Real.sin φ) (z * Real.cos φ) φ :=
      (Real.hasDerivAt_sin φ).const_mul z
    have hDd : HasDerivAt (fun φ => p + z * Real.cos φ) (-(z * Real.sin φ)) φ := by
      have := ((Real.hasDerivAt_cos φ).const_mul z).const_add p
      simpa using this
    have ha := (hN.div hDd (hD φ).ne').arctan
    have h2 := (hasDerivAt_id φ).sub ha
    refine HasDerivAt.congr_deriv h2 ?_
    have hsc := Real.sin_sq_add_cos_sq φ
    have hDne := (hD φ).ne'
    rw [hrS φ]
    simp only [Pi.div_apply]
    field_simp
    ring
  have hcont : Continuous (fun φ => p * (p + z * Real.cos φ) / rimS z p φ) := by
    have hnum : Continuous (fun φ : ℝ => p * (p + z * Real.cos φ)) := by fun_prop
    have hden : Continuous (fun φ : ℝ => rimS z p φ) := by
      unfold rimS; fun_prop
    exact hnum.div hden (fun φ => by
      rw [hrS φ]
      have := pow_pos (hD φ) 2
      nlinarith [sq_nonneg (z * Real.sin φ)])
  have hint : IntervalIntegrable (fun φ => p * (p + z * Real.cos φ) / rimS z p φ) volume
      0 (2 * π) := hcont.intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ hφ => hF φ hφ) hint
  have hval2 : ∫ φ in (0 : ℝ)..2 * π, p * (p + z * Real.cos φ) / rimS z p φ = 2 * π := by
    rw [hFTC]
    simp [Real.sin_two_pi]
  have hmul : ∫ φ in (0 : ℝ)..2 * π, p * (p + z * Real.cos φ) / rimS z p φ
      = p * ∫ φ in (0 : ℝ)..2 * π, (p + z * Real.cos φ) / rimS z p φ := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext φ
    ring
  rw [hmul] at hval2
  rw [eq_div_iff hp.ne', mul_comm]
  exact hval2

/-! ### Origin-centred polar form for `0 ≤ z < p` (the stellar centre lies inside the occulter) -/

private theorem rimS_eq_aux (z p φ : ℝ) :
    rimS z p φ = (p + z * Real.cos φ) ^ 2 + (z * Real.sin φ) ^ 2 := by
  unfold rimS
  linear_combination (-z ^ 2) * Real.sin_sq_add_cos_sq φ

private theorem D_pos_aux {z p : ℝ} (hz : 0 ≤ z) (hzp : z < p) (φ : ℝ) :
    0 < p + z * Real.cos φ := by
  have h := Real.neg_one_le_cos φ
  nlinarith [mul_le_mul_of_nonneg_left h hz]

private theorem rimS_pos_aux2 {z p : ℝ} (hz : 0 ≤ z) (hzp : z < p) (φ : ℝ) :
    0 < rimS z p φ := by
  rw [rimS_eq_aux]
  have := pow_pos (D_pos_aux hz hzp φ) 2
  nlinarith [sq_nonneg (z * Real.sin φ)]

private theorem zsin_le_aux {z p θ : ℝ} (hz : 0 ≤ z) (hpz : z < p) :
    z ^ 2 * Real.sin θ ^ 2 ≤ p ^ 2 := by
  have h1 : z ^ 2 * Real.sin θ ^ 2 ≤ z ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg z) (Real.sin_sq_le_one θ)
  have h2 : z ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ hz hpz.le 2
  linarith

private theorem abs_zcos_le_sqrt_aux {z p θ : ℝ} (hz : 0 ≤ z) (hpz : z < p) :
    |z * Real.cos θ| ≤ √(p ^ 2 - z ^ 2 * Real.sin θ ^ 2) := by
  apply Real.abs_le_sqrt
  have h := Real.sin_sq_add_cos_sq θ
  have e : (z * Real.cos θ) ^ 2 = z ^ 2 - z ^ 2 * Real.sin θ ^ 2 := by
    linear_combination z ^ 2 * h
  have h2 : z ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ hz hpz.le 2
  rw [e]
  linarith

private theorem rPlus_nonneg_aux {z p θ : ℝ} (hz : 0 ≤ z) (hpz : z < p) :
    0 ≤ rPlus z p θ := by
  have h := (abs_le.mp (abs_zcos_le_sqrt_aux (θ := θ) hz hpz)).1
  unfold rPlus
  linarith

private theorem rMinus_nonpos_aux {z p θ : ℝ} (hz : 0 ≤ z) (hpz : z < p) :
    rMinus z p θ ≤ 0 := by
  have h := (abs_le.mp (abs_zcos_le_sqrt_aux (θ := θ) hz hpz)).2
  unfold rMinus
  linarith

/-- Polar section of the occulter for `0 ≤ z < p`: the same iff as `polar_mem_occulterDisk_iff`
(its proof does not use `p < z`). -/
private theorem polar_mem_aux {z p : ℝ} (hp : 0 < p) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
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

private theorem muPow_polar_aux2 (α r θ : ℝ) :
    muPow α (Complex.polarCoord.symm (r, θ)) = muPow α (r : ℂ) := by
  unfold muPow
  rw [Complex.norm_polarCoord_symm, Complex.norm_real, Real.norm_eq_abs]

private theorem norm_le_of_mem_occ_aux2 {z p : ℝ} (hz : 0 ≤ z) {u : ℂ}
    (hu : u ∈ occulterDisk z p) : ‖u‖ ≤ z + p := by
  rw [occulterDisk, Metric.mem_closedBall, dist_eq_norm] at hu
  have h := norm_add_le (u - (z : ℂ)) (z : ℂ)
  rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz] at h
  linarith

private theorem muPow_nonneg_aux2 (α : ℝ) (u : ℂ) : 0 ≤ muPow α u :=
  Real.rpow_nonneg (le_max_right _ _) _

private theorem muPow_le_one_aux2 {α : ℝ} (hα : 0 < α) (u : ℂ) : muPow α u ≤ 1 := by
  unfold muPow
  exact Real.rpow_le_one (le_max_right _ _)
    (max_le (by linarith [sq_nonneg ‖u‖]) zero_le_one) (half_pos hα).le

private theorem abs_indicator_le_one_aux2 {α z p : ℝ} (hα : 0 < α) (u : ℂ) :
    |(occulterDisk z p).indicator (muPow α) u| ≤ 1 := by
  by_cases hu : u ∈ occulterDisk z p
  · rw [Set.indicator_of_mem hu, abs_of_nonneg (muPow_nonneg_aux2 α u)]
    exact muPow_le_one_aux2 hα u
  · rw [Set.indicator_of_notMem hu, abs_zero]
    exact zero_le_one

private theorem integrableOn_bdd_aux2 {F : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)} {M : ℝ}
    (hF : Measurable F) (hs : MeasurableSet s) (hfin : (volume.prod volume) s ≠ ⊤)
    (hbd : ∀ q ∈ s, ‖F q‖ ≤ M) : IntegrableOn F s (volume.prod volume) := by
  haveI : IsFiniteMeasure ((volume.prod volume).restrict s) :=
    isFiniteMeasure_restrict.mpr hfin
  exact Integrable.of_bound hF.aestronglyMeasurable M (ae_restrict_of_forall_mem hs hbd)

private theorem inner_Ioc_eq_Ioi_aux2 {α z p : ℝ} (hz : 0 ≤ z) (θ : ℝ) :
    ∫ r in Ioc (0 : ℝ) (z + p),
        r * (occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm (r, θ))
      = ∫ r in Ioi (0 : ℝ),
        r * (occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm (r, θ)) := by
  symm
  apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
  · exact Ioc_subset_Ioi_self
  · intro r hr
    have hr' : z + p < r := by
      by_contra h
      exact hr.2 ⟨hr.1, not_lt.mp h⟩
    have hnot : Complex.polarCoord.symm (r, θ) ∉ occulterDisk z p := by
      intro hmem
      have h1 := norm_le_of_mem_occ_aux2 hz hmem
      rw [Complex.norm_polarCoord_symm] at h1
      have h2 : |r| ≤ z + p := h1
      have hr0 : (0 : ℝ) < r := hr.1
      rw [abs_of_pos hr0] at h2
      linarith
    show r * (occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm (r, θ)) = 0
    rw [Set.indicator_of_notMem hnot, mul_zero]

private theorem Hc_continuous_aux2 {α : ℝ} (hα : 0 < α) : Continuous (Hc α) := by
  unfold Hc
  exact ((continuous_const.sub continuous_id).max continuous_const).rpow_const
    (fun _ => Or.inr (by linarith))

private theorem Hc_of_le_one_aux2 {α s : ℝ} (hs : s ≤ 1) : Hc α s = (1 - s) ^ (α / 2 + 1) := by
  unfold Hc
  rw [max_eq_left (by linarith)]

private theorem Hc_of_one_le_aux2 {α s : ℝ} (hα : 0 < α) (hs : 1 ≤ s) : Hc α s = 0 := by
  unfold Hc
  rw [max_eq_right (by linarith), Real.zero_rpow (by linarith)]

/-- The polar integral of `r μ(r)` over the ray up to `r₊(θ)`: `(α+2)⁻¹ (1 - Hc(r₊²))`. -/
private theorem inner_lt_aux {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hz : 0 ≤ z) (hpz : z < p)
    (θ : ℝ) :
    ∫ r in Ioi (0 : ℝ),
        r * (occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm (r, θ))
      = (α + 2)⁻¹ * (1 - Hc α (rPlus z p θ ^ 2)) := by
  have hle : 0 ≤ rPlus z p θ := rPlus_nonneg_aux hz hpz
  have hcongr : ∀ r ∈ Ioi (0 : ℝ),
      r * (occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm (r, θ))
        = (Ioc (0 : ℝ) (rPlus z p θ)).indicator (fun r : ℝ => r * muPow α (r : ℂ)) r := by
    intro r hr
    have hr' : (0 : ℝ) < r := hr
    by_cases hmem : r ∈ Ioc (0 : ℝ) (rPlus z p θ)
    · have hpm : Complex.polarCoord.symm (r, θ) ∈ occulterDisk z p :=
        (polar_mem_aux hp hr' θ).mpr ⟨zsin_le_aux hz hpz,
          by linarith [rMinus_nonpos_aux hz hpz (θ := θ)], hmem.2⟩
      rw [Set.indicator_of_mem hpm, Set.indicator_of_mem hmem, muPow_polar_aux2]
    · have hpm : Complex.polarCoord.symm (r, θ) ∉ occulterDisk z p := by
        intro h
        obtain ⟨_, _, h2⟩ := (polar_mem_aux hp hr' θ).mp h
        exact hmem ⟨hr', h2⟩
      rw [Set.indicator_of_notMem hpm, Set.indicator_of_notMem hmem, mul_zero]
  have hint : IntervalIntegrable (fun r : ℝ => r * muPow α (r : ℂ)) volume 0 (rPlus z p θ) :=
    (continuous_id.mul
      ((continuous_muPow hα).comp Complex.continuous_ofReal)).intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r : ℝ => -Hc α (r ^ 2) / (α + 2)) (f' := fun r : ℝ => r * muPow α (r : ℂ))
    (fun x _ => hasDerivAt_neg_Hc_sq hα x) hint
  have h0 : Hc α (0 ^ 2) = 1 := by simp [Hc]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
    MeasureTheory.setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (show Ioc (0 : ℝ) (rPlus z p θ) ⊆ Ioi (0 : ℝ) from
      fun r hr => hr.1),
    ← intervalIntegral.integral_of_le hle, hFTC]
  rw [h0]
  ring

/-- Image of an open interval under a continuous strictly increasing map. -/
private theorem image_Ioo_of_strictMonoOn2 {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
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

/-- Image of an open interval under a continuous strictly decreasing map. -/
private theorem image_Ioo_of_strictAntiOn2 {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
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

/-- **θ-form** for `0 ≤ z < p`: the stellar centre lies in the occulter, so every ray from the
centre leaves it once, at `r₊(θ)`. -/
private theorem P_alpha_eq_theta_aux {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hz : 0 ≤ z)
    (hpz : z < p) :
    P_alpha α z p = (α + 2)⁻¹ * ∫ θ in (-π)..π, (1 - Hc α (rPlus z p θ ^ 2)) := by
  have hKm : MeasurableSet (occulterDisk z p) := measurableSet_closedBall
  have hpolar : Continuous (fun q : ℝ × ℝ => Complex.polarCoord.symm q) := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have hFmeas : Measurable (fun q : ℝ × ℝ => q.1 * (occulterDisk z p).indicator (muPow α)
      (Complex.polarCoord.symm q)) := by
    apply Measurable.mul measurable_fst
    exact (Measurable.indicator (continuous_muPow hα).measurable hKm).comp hpolar.measurable
  have hG_eq : P_alpha α z p = ∫ q in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      q.1 * (occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm q) := by
    rw [P_alpha_eq_integral_muPow hα z p, ← MeasureTheory.integral_indicator hKm,
      ← Complex.integral_comp_polarCoord_symm]
    show ∫ q in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
        q.1 • (occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm q) = _
    simp only [smul_eq_mul]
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
        have h1 := norm_le_of_mem_occ_aux2 hz hmem
        rw [Complex.norm_polarCoord_symm] at h1
        have h2 : |r| ≤ z + p := h1
        have hr0 : (0 : ℝ) < r := hr
        rw [abs_of_pos hr0] at h2
        linarith
      show r * (occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm (r, θ)) = 0
      rw [Set.indicator_of_notMem hnot, mul_zero]
  have hbound : ∀ q : ℝ × ℝ, q.1 ∈ Ioc (0 : ℝ) (z + p) →
      ‖q.1 * (occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm q)‖ ≤ z + p := by
    intro q hq
    rw [Real.norm_eq_abs, abs_mul]
    have hind := abs_indicator_le_one_aux2 (z := z) (p := p) hα (Complex.polarCoord.symm q)
    have hq1 : |q.1| ≤ z + p := by
      rw [abs_of_pos hq.1]
      exact hq.2
    nlinarith [abs_nonneg q.1, mul_nonneg (abs_nonneg q.1) (sub_nonneg.mpr hind)]
  have hfin2 : (volume.prod volume) (Ioo (-π) π ×ˢ Ioc (0 : ℝ) (z + p)) ≠ ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne measure_Ioc_lt_top.ne
  have hswapInt : IntegrableOn
      (fun q : ℝ × ℝ => q.swap.1 * (occulterDisk z p).indicator (muPow α)
        (Complex.polarCoord.symm q.swap))
      (Ioo (-π) π ×ˢ Ioc (0 : ℝ) (z + p)) (volume.prod volume) :=
    integrableOn_bdd_aux2 (hFmeas.comp measurable_swap)
      (measurableSet_Ioo.prod measurableSet_Ioc) hfin2
      (fun q hq => hbound q.swap hq.2)
  have hfub : ∫ q in Ioc (0 : ℝ) (z + p) ×ˢ Ioo (-π) π,
      q.1 * (occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm q)
      = ∫ θ in Ioo (-π) π, ∫ r in Ioc (0 : ℝ) (z + p),
        r * (occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm (r, θ)) := by
    rw [Measure.volume_eq_prod, ← MeasureTheory.setIntegral_prod_swap,
      MeasureTheory.setIntegral_prod _ hswapInt]
    rfl
  have hcongr : ∀ θ ∈ Ioo (-π) π,
      ∫ r in Ioc (0 : ℝ) (z + p),
        r * (occulterDisk z p).indicator (muPow α) (Complex.polarCoord.symm (r, θ))
      = (α + 2)⁻¹ * (1 - Hc α (rPlus z p θ ^ 2)) := by
    intro θ _
    rw [inner_Ioc_eq_Ioi_aux2 (α := α) hz θ]
    exact inner_lt_aux hα hp hz hpz θ
  rw [hG_eq, hrect, hfub, MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
    MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- The rim angle `θ(φ) = φ - arctan(z sin φ/(p + z cos φ))`: `arg(z + p e^{iφ})` as a continuous
lift; strictly increasing for `0 ≤ z < p`, with `θ(±π) = ±π`. -/
private def thetaMap (z p φ : ℝ) : ℝ := φ - Real.arctan (z * Real.sin φ / (p + z * Real.cos φ))

private theorem thetaMap_hasDerivAt_aux {z p : ℝ} (hz : 0 ≤ z) (hzp : z < p) (φ : ℝ) :
    HasDerivAt (thetaMap z p) (p * (p + z * Real.cos φ) / rimS z p φ) φ := by
  have hD := D_pos_aux hz hzp φ
  have hN : HasDerivAt (fun φ => z * Real.sin φ) (z * Real.cos φ) φ :=
    (Real.hasDerivAt_sin φ).const_mul z
  have hDd : HasDerivAt (fun φ => p + z * Real.cos φ) (-(z * Real.sin φ)) φ := by
    have := ((Real.hasDerivAt_cos φ).const_mul z).const_add p
    simpa using this
  have ha := (hN.div hDd hD.ne').arctan
  have h2 := (hasDerivAt_id φ).sub ha
  show HasDerivAt (fun φ => φ - Real.arctan (z * Real.sin φ / (p + z * Real.cos φ)))
    (p * (p + z * Real.cos φ) / rimS z p φ) φ
  refine HasDerivAt.congr_deriv h2 ?_
  simp only [Pi.div_apply]
  rw [rimS_eq_aux]
  field_simp
  ring

/-- Algebra of the rim angle: with `C = cos θ`, `S = sin θ`, `R > 0`, `R² = rimS`, `C R = p c + z`,
`S R = p s`, one has `z C + √(p² - z² S²) = R`, i.e. `r₊(θ) = R`. -/
private theorem rPlus_of_cs_aux {p z c s C S R : ℝ} (hp : 0 < p) (hsc : s ^ 2 + c ^ 2 = 1)
    (hR2 : R ^ 2 = z ^ 2 + p ^ 2 + 2 * z * p * c) (hR0 : 0 < R)
    (hC : C * R = p * c + z) (hS : S * R = p * s) (hD : 0 < p + z * c) :
    z * C + √(p ^ 2 - z ^ 2 * S ^ 2) = R := by
  have hS2 : (S * R) ^ 2 = (p * s) ^ 2 := by rw [hS]
  have key : (p ^ 2 - z ^ 2 * S ^ 2) * R ^ 2 = (p * (p + z * c)) ^ 2 := by
    linear_combination p ^ 2 * hR2 - z ^ 2 * hS2 - p ^ 2 * z ^ 2 * hsc
  have hsq : √(p ^ 2 - z ^ 2 * S ^ 2) = p * (p + z * c) / R := by
    rw [show p ^ 2 - z ^ 2 * S ^ 2 = (p * (p + z * c) / R) ^ 2 by
      rw [div_pow, eq_div_iff (pow_ne_zero 2 hR0.ne')]
      exact key]
    exact Real.sqrt_sq (div_nonneg (mul_nonneg hp.le hD.le) hR0.le)
  rw [hsq]
  field_simp
  linear_combination z * hC - hR2

private theorem rPlus_thetaMap_aux {z p : ℝ} (hp : 0 < p) (hz : 0 ≤ z) (hzp : z < p) (φ : ℝ) :
    rPlus z p (thetaMap z p φ) ^ 2 = rimS z p φ := by
  have hD := D_pos_aux hz hzp φ
  have hsc := Real.sin_sq_add_cos_sq φ
  obtain ⟨x, hx⟩ : ∃ x, x = z * Real.sin φ / (p + z * Real.cos φ) := ⟨_, rfl⟩
  have hDne : p + z * Real.cos φ ≠ 0 := hD.ne'
  have hxD : x * (p + z * Real.cos φ) = z * Real.sin φ := by
    rw [hx]
    field_simp
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = √(1 + x ^ 2) := ⟨_, rfl⟩
  have hQ2 : Q ^ 2 = 1 + x ^ 2 := by
    rw [hQ]
    exact Real.sq_sqrt (by positivity)
  have hQpos : 0 < Q := by
    rw [hQ]
    exact Real.sqrt_pos.mpr (by positivity)
  have hQne : Q ≠ 0 := hQpos.ne'
  have hcosA : Real.cos (thetaMap z p φ) = Real.cos φ * (1 / Q) + Real.sin φ * (x / Q) := by
    unfold thetaMap
    rw [← hx, Real.cos_sub, Real.cos_arctan, Real.sin_arctan, ← hQ]
  have hsinA : Real.sin (thetaMap z p φ) = Real.sin φ * (1 / Q) - Real.cos φ * (x / Q) := by
    unfold thetaMap
    rw [← hx, Real.sin_sub, Real.cos_arctan, Real.sin_arctan, ← hQ]
  have hR0 : 0 < Q * (p + z * Real.cos φ) := mul_pos hQpos hD
  have hR2 : (Q * (p + z * Real.cos φ)) ^ 2 = z ^ 2 + p ^ 2 + 2 * z * p * Real.cos φ := by
    rw [mul_pow, hQ2]
    have h3 : (x * (p + z * Real.cos φ)) ^ 2 = (z * Real.sin φ) ^ 2 := by rw [hxD]
    linear_combination h3 + z ^ 2 * hsc
  have hC : Real.cos (thetaMap z p φ) * (Q * (p + z * Real.cos φ))
      = p * Real.cos φ + z := by
    have e : Real.cos (thetaMap z p φ) * (Q * (p + z * Real.cos φ))
        = (Real.cos φ + Real.sin φ * x) * (p + z * Real.cos φ) := by
      rw [hcosA]
      field_simp
    rw [e]
    linear_combination Real.sin φ * hxD + z * hsc
  have hS : Real.sin (thetaMap z p φ) * (Q * (p + z * Real.cos φ))
      = p * Real.sin φ := by
    have e : Real.sin (thetaMap z p φ) * (Q * (p + z * Real.cos φ))
        = (Real.sin φ - Real.cos φ * x) * (p + z * Real.cos φ) := by
      rw [hsinA]
      field_simp
    rw [e]
    linear_combination (-Real.cos φ) * hxD
  have hrP : rPlus z p (thetaMap z p φ) = Q * (p + z * Real.cos φ) := by
    unfold rPlus
    exact rPlus_of_cs_aux hp hsc hR2 hR0 hC hS hD
  rw [hrP, hR2]
  unfold rimS
  rfl

/-- Substitution `θ = θ(φ)` in the θ-form. -/
private theorem theta_subst_aux {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hz : 0 ≤ z)
    (hzp : z < p) :
    ∫ θ in (-π)..π, (1 - Hc α (rPlus z p θ ^ 2))
      = ∫ φ in (-π)..π, (p * (p + z * Real.cos φ) / rimS z p φ) * (1 - Hc α (rimS z p φ)) := by
  have hcont : Continuous (thetaMap z p) :=
    continuous_iff_continuousAt.2 fun x => (thetaMap_hasDerivAt_aux hz hzp x).continuousAt
  have hmono : StrictMono (thetaMap z p) := by
    apply strictMono_of_deriv_pos
    intro x
    rw [(thetaMap_hasDerivAt_aux hz hzp x).deriv]
    exact div_pos (mul_pos hp (D_pos_aux hz hzp x)) (rimS_pos_aux2 hz hzp x)
  have hpi : thetaMap z p π = π := by
    unfold thetaMap
    simp
  have hmpi : thetaMap z p (-π) = -π := by
    unfold thetaMap
    simp
  have himg : thetaMap z p '' Ioo (-π) π = Ioo (-π) π := by
    rw [image_Ioo_of_strictMonoOn2 (by linarith [Real.pi_pos]) hcont.continuousOn
      (hmono.strictMonoOn _), hmpi, hpi]
  have key := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (f := thetaMap z p)
    (s := Ioo (-π) π) (f' := fun φ => p * (p + z * Real.cos φ) / rimS z p φ)
    (g := fun θ => 1 - Hc α (rPlus z p θ ^ 2)) measurableSet_Ioo
    (fun x _ => (thetaMap_hasDerivAt_aux hz hzp x).hasDerivWithinAt) hmono.injective.injOn
  rw [himg] at key
  have hIoo : ∫ θ in Ioo (-π) π, (1 - Hc α (rPlus z p θ ^ 2))
      = ∫ φ in Ioo (-π) π, (p * (p + z * Real.cos φ) / rimS z p φ) * (1 - Hc α (rimS z p φ)) := by
    rw [key]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
    intro φ _
    have hw : 0 < p * (p + z * Real.cos φ) / rimS z p φ :=
      div_pos (mul_pos hp (D_pos_aux hz hzp φ)) (rimS_pos_aux2 hz hzp φ)
    simp only [smul_eq_mul]
    rw [abs_of_pos hw, rPlus_thetaMap_aux hp hz hzp φ]
  have h := (by linarith [Real.pi_pos] : -π ≤ π)
  simp only [intervalIntegral.integral_of_le h, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact hIoo

/-- Even integrals over `[-π, π]`. -/
private theorem even_integral_aux {F : ℝ → ℝ} (hF : Continuous F) (hE : ∀ x, F (-x) = F x) :
    ∫ x in (-π)..π, F x = 2 * ∫ x in (0 : ℝ)..π, F x := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ := volume) (-π) 0) (hF.intervalIntegrable (μ := volume) 0 π)
  have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := π) F
  simp only [hE, neg_zero] at h1
  rw [← hsplit, ← h1]
  ring

/-- `∫_{-π}^{π} p(p + z cos φ)/r² dφ = 2π` (flux lemma plus periodicity). -/
private theorem w_integral_aux {z p : ℝ} (hp : 0 < p) (hz : 0 ≤ z) (hzp : z < p) :
    ∫ φ in (-π)..π, p * (p + z * Real.cos φ) / rimS z p φ = 2 * π := by
  have hper : Function.Periodic (fun φ => p * (p + z * Real.cos φ) / rimS z p φ) (2 * π) := by
    intro x
    simp only [rimS, Real.cos_add_two_pi]
  have h := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at h
  rw [h]
  simp only [mul_div_assoc]
  rw [intervalIntegral.integral_const_mul, integral_rim_flux_eq_two_pi_div hp hz hzp]
  have := hp.ne'
  field_simp

/-- The `Hc`-part of the θ-form, split into `2π` minus an integral over `[0, π]`. -/
private theorem split_aux {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hz : 0 ≤ z) (hzp : z < p) :
    ∫ φ in (-π)..π, (p * (p + z * Real.cos φ) / rimS z p φ) * (1 - Hc α (rimS z p φ))
      = 2 * π - 2 * ∫ φ in (0 : ℝ)..π,
          (p * (p + z * Real.cos φ) / rimS z p φ) * Hc α (rimS z p φ) := by
  have hRc : Continuous (fun φ => rimS z p φ) := by
    unfold rimS
    fun_prop
  have hwc : Continuous (fun φ => p * (p + z * Real.cos φ) / rimS z p φ) :=
    (by fun_prop : Continuous (fun φ : ℝ => p * (p + z * Real.cos φ))).div hRc
      (fun φ => (rimS_pos_aux2 hz hzp φ).ne')
  have hHc : Continuous (fun φ => Hc α (rimS z p φ)) := (Hc_continuous_aux2 hα).comp hRc
  have hF : Continuous (fun φ => (p * (p + z * Real.cos φ) / rimS z p φ) * Hc α (rimS z p φ)) :=
    hwc.mul hHc
  have hE : ∀ x, (p * (p + z * Real.cos (-x)) / rimS z p (-x)) * Hc α (rimS z p (-x))
      = (p * (p + z * Real.cos x) / rimS z p x) * Hc α (rimS z p x) := by
    intro x
    simp only [rimS, Real.cos_neg]
  have e1 : ∫ φ in (-π)..π, (p * (p + z * Real.cos φ) / rimS z p φ) * (1 - Hc α (rimS z p φ))
      = (∫ φ in (-π)..π, p * (p + z * Real.cos φ) / rimS z p φ)
        - ∫ φ in (-π)..π, (p * (p + z * Real.cos φ) / rimS z p φ) * Hc α (rimS z p φ) := by
    rw [← intervalIntegral.integral_sub (hwc.intervalIntegrable _ _) (hF.intervalIntegrable _ _)]
    congr 1
    ext φ
    ring
  rw [e1, w_integral_aux hp hz hzp, even_integral_aux hF hE]

/-- Cut at the rim angle: the `Hc` integral over `[0, π]` is the integral over `[φ_lo, π]`. -/
private theorem cut_aux {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hz : 0 < z) (hzp : z < p) :
    ∫ φ in (0 : ℝ)..π, Hc α (rimS z p φ) * (1 + (p ^ 2 - z ^ 2) / rimS z p φ)
      = ∫ φ in phiLo z p..π,
        (1 - rimS z p φ) ^ (α / 2 + 1) * (1 + (p ^ 2 - z ^ 2) / rimS z p φ) := by
  have h2zp : 0 < 2 * z * p := by positivity
  have h2ne : 2 * z * p ≠ 0 := h2zp.ne'
  have hkey : ∀ φ, rimS z p φ - 1
      = 2 * z * p * (Real.cos φ - (1 - z ^ 2 - p ^ 2) / (2 * z * p)) := by
    intro φ
    unfold rimS
    field_simp
    ring
  have hge : ∀ φ, (1 - z ^ 2 - p ^ 2) / (2 * z * p) ≤ Real.cos φ → 1 ≤ rimS z p φ := by
    intro φ h
    have := mul_nonneg h2zp.le (sub_nonneg.mpr h)
    linarith [hkey φ]
  have hle : ∀ φ, Real.cos φ ≤ (1 - z ^ 2 - p ^ 2) / (2 * z * p) → rimS z p φ ≤ 1 := by
    intro φ h
    have := mul_nonneg h2zp.le (sub_nonneg.mpr h)
    linarith [hkey φ]
  have hRc : Continuous (fun φ => rimS z p φ) := by
    unfold rimS
    fun_prop
  have hGc : Continuous (fun φ => 1 + (p ^ 2 - z ^ 2) / rimS z p φ) :=
    continuous_const.add (continuous_const.div hRc (fun φ => (rimS_pos_aux2 hz.le hzp φ).ne'))
  have hHGc : Continuous (fun φ => Hc α (rimS z p φ) * (1 + (p ^ 2 - z ^ 2) / rimS z p φ)) :=
    ((Hc_continuous_aux2 hα).comp hRc).mul hGc
  have hTGc : Continuous (fun φ => (1 - rimS z p φ) ^ (α / 2 + 1)
      * (1 + (p ^ 2 - z ^ 2) / rimS z p φ)) :=
    ((continuous_const.sub hRc).rpow_const (fun _ => Or.inr (by linarith))).mul hGc
  rcases lt_or_ge 1 ((1 - z ^ 2 - p ^ 2) / (2 * z * p)) with h1 | h1
  · -- interior: `φ_lo = 0`, every `r ≤ 1`
    have hlo : phiLo z p = 0 := by
      unfold phiLo
      exact Real.arccos_of_one_le h1.le
    rw [hlo]
    apply intervalIntegral.integral_congr
    intro φ hφ
    rw [uIcc_of_le Real.pi_pos.le] at hφ
    have hR : rimS z p φ ≤ 1 := hle φ (by linarith [Real.cos_le_one φ])
    simp only [Hc_of_le_one_aux2 hR]
  rcases lt_or_ge ((1 - z ^ 2 - p ^ 2) / (2 * z * p)) (-1) with h2 | h2
  · -- covered star: `φ_lo = π`, and `Hc` vanishes on `[0, π]`
    have hlo : phiLo z p = π := by
      unfold phiLo
      exact Real.arccos_of_le_neg_one h2.le
    rw [hlo, intervalIntegral.integral_same]
    have hz0 : ∫ φ in (0 : ℝ)..π, Hc α (rimS z p φ) * (1 + (p ^ 2 - z ^ 2) / rimS z p φ) = 0 := by
      have hEq : EqOn (fun φ => Hc α (rimS z p φ) * (1 + (p ^ 2 - z ^ 2) / rimS z p φ))
          (fun _ => 0) (uIcc 0 π) := by
        intro φ _
        have hR : 1 ≤ rimS z p φ := hge φ (by linarith [Real.neg_one_le_cos φ])
        simp only [Hc_of_one_le_aux2 hα hR, zero_mul]
      rw [intervalIntegral.integral_congr hEq]
      simp
    exact hz0
  -- generic case: `-1 ≤ c₀ ≤ 1`, `φ_lo = arccos c₀ ∈ [0, π]`
  obtain ⟨L, hL⟩ : ∃ L, L = phiLo z p := ⟨_, rfl⟩
  rw [← hL]
  have hcosL : Real.cos L = (1 - z ^ 2 - p ^ 2) / (2 * z * p) := by
    rw [hL]
    unfold phiLo
    exact Real.cos_arccos h2 h1
  have hL0 : 0 ≤ L := by
    rw [hL]
    unfold phiLo
    exact Real.arccos_nonneg _
  have hLπ : L ≤ π := by
    rw [hL]
    unfold phiLo
    exact Real.arccos_le_pi _
  have hA : ∫ φ in (0 : ℝ)..L, Hc α (rimS z p φ) * (1 + (p ^ 2 - z ^ 2) / rimS z p φ) = 0 := by
    have hEq : EqOn (fun φ => Hc α (rimS z p φ) * (1 + (p ^ 2 - z ^ 2) / rimS z p φ))
        (fun _ => 0) (uIcc 0 L) := by
      intro φ hφ
      rw [uIcc_of_le hL0] at hφ
      have hcs : Real.cos L ≤ Real.cos φ :=
        Real.cos_le_cos_of_nonneg_of_le_pi hφ.1 hLπ hφ.2
      have hR : 1 ≤ rimS z p φ := hge φ (by linarith)
      simp only [Hc_of_one_le_aux2 hα hR, zero_mul]
    rw [intervalIntegral.integral_congr hEq]
    simp
  have hB : ∫ φ in L..π, Hc α (rimS z p φ) * (1 + (p ^ 2 - z ^ 2) / rimS z p φ)
      = ∫ φ in L..π, (1 - rimS z p φ) ^ (α / 2 + 1)
        * (1 + (p ^ 2 - z ^ 2) / rimS z p φ) := by
    apply intervalIntegral.integral_congr
    intro φ hφ
    rw [uIcc_of_le hLπ] at hφ
    have hcs : Real.cos φ ≤ Real.cos L := Real.cos_le_cos_of_nonneg_of_le_pi hL0 hφ.2 hφ.1
    have hR : rimS z p φ ≤ 1 := hle φ (by linarith)
    simp only [Hc_of_le_one_aux2 hR]
  rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := L) (c := π)
    (hHGc.intervalIntegrable _ _) (hHGc.intervalIntegrable _ _), hA, zero_add]
  exact hB

/-- **φ-form** of `P_α` for `0 < z < p` (all regimes: interior, limb and full coverage). -/
theorem P_alpha_eq_phi_integral_of_lt {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hz : 0 < z)
    (hzp : z < p) :
    P_alpha α z p = 2 * π / (α + 2) - (α + 2)⁻¹ * ∫ φ in phiLo z p..π,
        (1 - rimS z p φ) ^ (α / 2 + 1) * (1 + (p ^ 2 - z ^ 2) / rimS z p φ) := by
  have hz0 : 0 ≤ z := hz.le
  have hG : ∀ φ, 2 * (p * (p + z * Real.cos φ) / rimS z p φ)
      = 1 + (p ^ 2 - z ^ 2) / rimS z p φ := by
    intro φ
    have hR := (rimS_pos_aux2 hz0 hzp φ).ne'
    field_simp
    unfold rimS
    ring
  have h2 : ∫ φ in (0 : ℝ)..π, Hc α (rimS z p φ) * (1 + (p ^ 2 - z ^ 2) / rimS z p φ)
      = 2 * ∫ φ in (0 : ℝ)..π,
          (p * (p + z * Real.cos φ) / rimS z p φ) * Hc α (rimS z p φ) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext φ
    rw [← hG φ]
    ring
  rw [P_alpha_eq_theta_aux hα hp hz0 hzp, theta_subst_aux hα hp hz0 hzp,
    split_aux hα hp hz0 hzp, ← cut_aux hα hp hz hzp, h2]
  ring

/-- `φ_lo = 0` in the interior (`0 < z < p`, `z + p ≤ 1`). -/
private theorem phiLo_eq_zero_aux {z p : ℝ} (hz : 0 < z) (hp : 0 < p) (hzp : z < p)
    (hsum : z + p ≤ 1) : phiLo z p = 0 := by
  have h2 : 0 < 2 * z * p := mul_pos (mul_pos two_pos hz) hp
  unfold phiLo
  apply Real.arccos_of_one_le
  rw [le_div_iff₀ h2]
  nlinarith [mul_nonneg (sub_nonneg.mpr hsum) (add_pos hz hp).le]

/-- Substitution `s = rimS z p φ` (Eq. (197) to the φ-form) for `0 < z < p`, `p - z ≤ 1`. -/
private theorem s_integral_eq_phi_aux {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hz : 0 < z)
    (hzp : z < p) (hz1 : p - z ≤ 1) :
    ∫ s in sMinus z p..min (sPlus z p) 1, sKernel α z p s =
      ∫ φ in phiLo z p..π,
        (1 - rimS z p φ) ^ (α / 2 + 1) * (1 + (p ^ 2 - z ^ 2) / rimS z p φ) := by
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
    image_Ioo_of_strictAntiOn2 hloπ hcont hanti
  have hπ : rimS z p π = sMinus z p := by
    unfold rimS sMinus
    rw [Real.cos_pi]
    ring
  have hlo : rimS z p (phiLo z p) = min (sPlus z p) 1 := by
    by_cases hzp' : z + p ≤ 1
    · rw [phiLo_eq_zero_aux hz hp hzp hzp']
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
      nlinarith [mul_nonneg (sub_nonneg.mpr hzp.le) (by linarith : (0 : ℝ) ≤ 1 - (p - z))]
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
  have hRpos : 0 < rimS z p φ := rimS_pos_aux2 hz.le hzp φ
  have hne : 2 * z * p * Real.sin φ ≠ 0 := (mul_pos hz0 hsin).ne'
  unfold sKernel
  rw [hsq, smul_eq_mul, abs_neg, abs_of_pos (mul_pos hz0 hsin)]
  have hRne : rimS z p φ ≠ 0 := hRpos.ne'
  field_simp

/-- **Eq. (`eq:P1d`) for `0 < z < p`, interior** (`z + p ≤ 1`, `s_max = s₊`): the algebraic
form with the extra `2π/(α+2)`. -/
theorem P_alpha_eq_s_integral_interior_of_lt {α z p : ℝ} (hα : 0 < α) (hp : 0 < p)
    (hz : 0 < z) (hzp : z < p) (h1 : z + p ≤ 1) :
    P_alpha α z p = 2 * π / (α + 2) -
      (α + 2)⁻¹ * ∫ s in sMinus z p..sPlus z p, sKernel α z p s := by
  have hs := s_integral_eq_phi_aux hα hp hz hzp (by linarith)
  have hsP : sPlus z p ≤ 1 := by
    unfold sPlus
    nlinarith
  rw [min_eq_left hsP] at hs
  rw [P_alpha_eq_phi_integral_of_lt hα hp hz hzp, hs]

/-- **Eq. (`eq:P1d`) for `0 < z < p`, limb** (`1 - p < z`, so `s_max = 1`). Covers both the
partly occulted limb (`p - z ≤ 1`) and the fully covered star (`p - z > 1`, where the integral
vanishes because `sKernel = 0` on `[1, s₋]`). -/
theorem P_alpha_eq_s_integral_limb_of_lt {α z p : ℝ} (hα : 0 < α) (hp : 0 < p)
    (hz : 0 < z) (hzp : z < p) (h1 : 1 - p < z) :
    P_alpha α z p = 2 * π / (α + 2) -
      (α + 2)⁻¹ * ∫ s in sMinus z p..1, sKernel α z p s := by
  rcases le_or_gt (p - z) 1 with hpz1 | hpz1
  · have hs := s_integral_eq_phi_aux hα hp hz hzp hpz1
    have hsP : 1 ≤ sPlus z p := by
      unfold sPlus
      nlinarith
    rw [min_eq_right hsP] at hs
    rw [P_alpha_eq_phi_integral_of_lt hα hp hz hzp, hs]
  · have hz0 : 0 < 2 * z * p := mul_pos (mul_pos two_pos hz) hp
    have hc : (1 - z ^ 2 - p ^ 2) / (2 * z * p) ≤ -1 := by
      rw [div_le_iff₀ hz0]
      nlinarith
    have hlo : phiLo z p = π := by
      unfold phiLo
      exact Real.arccos_of_le_neg_one hc
    have hgt : 1 < sMinus z p := by
      unfold sMinus
      nlinarith
    have hsm : sMinus z p ≤ sPlus z p := by
      unfold sMinus sPlus
      nlinarith [mul_pos hz hp]
    have hEq : EqOn (sKernel α z p) (fun _ => 0) (uIcc (sMinus z p) 1) := by
      intro s hs
      have hsle : s ≤ sMinus z p := by
        rcases Set.mem_uIcc.mp hs with h | h
        · linarith [h.1, h.2]
        · exact h.2
      have hprod : (s - sMinus z p) * (sPlus z p - s) ≤ 0 := by
        nlinarith
      unfold sKernel
      rw [Real.sqrt_eq_zero_of_nonpos hprod, div_zero]
    have hzero : ∫ s in sMinus z p..1, sKernel α z p s = 0 := by
      rw [intervalIntegral.integral_congr hEq]
      simp
    rw [P_alpha_eq_phi_integral_of_lt hα hp hz hzp, hlo, intervalIntegral.integral_same, hzero]

/-- `∫_0^{2π} g(cos φ) dφ = 2 ∫_0^π g(cos φ) dφ` (even reflection over a period). -/
private theorem integral_comp_cos_two_pi_aux2 (F : ℝ → ℝ) (hF : ContinuousOn F (Icc (-1) 1)) :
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

/-- `∫_0^b r μ(r) dr = (1 - Hc(b²))/(α+2)` for `b ≥ 0`. -/
private theorem radial_FTC_aux {α : ℝ} (hα : 0 < α) {b : ℝ} :
    ∫ r in (0 : ℝ)..b, r * muPow α (r : ℂ) = (α + 2)⁻¹ * (1 - Hc α (b ^ 2)) := by
  have hint : IntervalIntegrable (fun r : ℝ => r * muPow α (r : ℂ)) volume 0 b :=
    (continuous_id.mul ((continuous_muPow hα).comp Complex.continuous_ofReal)).intervalIntegrable
      _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r : ℝ => -Hc α (r ^ 2) / (α + 2)) (f' := fun r : ℝ => r * muPow α (r : ℂ))
    (fun x _ => hasDerivAt_neg_Hc_sq hα x) hint]
  have h0 : Hc α (0 ^ 2) = 1 := by simp [Hc]
  simp only [h0]
  ring

/-- Interior rim formula for `D_α` (`0 < z < p`, `z + p ≤ 1`), from the φ-form of `P_α`. -/
private theorem D_alpha_rim_interior_aux {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hz : 0 < z)
    (hzp : z < p) (hsum : z + p ≤ 1) :
    D_alpha α z p = (π * p)⁻¹ * ∫ φ in (0 : ℝ)..2 * π,
      (1 - (1 - rimS z p φ) ^ (α / 2 + 1)) / ((α + 2) * rimS z p φ) * (p + z * Real.cos φ) := by
  have hzabs : |z| + p ≤ 1 := by
    rw [abs_of_pos hz]
    exact hsum
  have hPD : P_alpha α z p = π * p ^ 2 * D_alpha α z p :=
    P_alpha_eq_pi_mul_sq_mul_D_alpha α hp hzabs
  have hP : P_alpha α z p = 2 * π / (α + 2) - (α + 2)⁻¹ * ∫ φ in (0 : ℝ)..π,
      (1 - rimS z p φ) ^ (α / 2 + 1) * (1 + (p ^ 2 - z ^ 2) / rimS z p φ) := by
    rw [P_alpha_eq_phi_integral_of_lt hα hp hz hzp, phiLo_eq_zero_aux hz hp hzp hsum]
  have hβ : 0 < α / 2 + 1 := by linarith
  have hα2 : α + 2 ≠ 0 := (by linarith : (0 : ℝ) < α + 2).ne'
  have hp0 : p ≠ 0 := hp.ne'
  have hRpos : ∀ φ, 0 < rimS z p φ := fun φ => rimS_pos_aux2 hz.le hzp φ
  have hRc : Continuous (fun φ => rimS z p φ) := by
    unfold rimS
    fun_prop
  have hqR : ∀ φ, 1 + (p ^ 2 - z ^ 2) / rimS z p φ
      = 2 * p * (p + z * Real.cos φ) / rimS z p φ := by
    intro φ
    have hR := (hRpos φ).ne'
    field_simp
    unfold rimS
    ring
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
  have hpt : ∀ φ, (1 / (2 * p * (α + 2))) * (1 + (p ^ 2 - z ^ 2) / rimS z p φ)
      = (1 / (α + 2)) * ((p + z * Real.cos φ) / rimS z p φ) := by
    intro φ
    have hR := (hRpos φ).ne'
    rw [hqR φ]
    field_simp
  have hq0 : ∫ φ in (0 : ℝ)..2 * π, (1 / (2 * p * (α + 2))) * (1 + (p ^ 2 - z ^ 2) / rimS z p φ)
      = (1 / (α + 2)) * (2 * π / p) := by
    rw [intervalIntegral.integral_congr (fun φ _ => hpt φ), intervalIntegral.integral_const_mul,
      integral_rim_flux_eq_two_pi_div hp hz.le hzp]
  have hFc : ContinuousOn (fun c : ℝ => (1 - (z ^ 2 + p ^ 2 + 2 * z * p * c)) ^ (α / 2 + 1)
      * (1 + (p ^ 2 - z ^ 2) / (z ^ 2 + p ^ 2 + 2 * z * p * c))) (Icc (-1) 1) := by
    apply ContinuousOn.mul
    · exact ((continuous_const.sub (continuous_const.add (continuous_const.mul continuous_id))
        ).rpow_const (fun _ => Or.inr hβ.le)).continuousOn
    · apply ContinuousOn.add continuousOn_const
      apply ContinuousOn.div continuousOn_const
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      intro c hc
      have hc1 : (0 : ℝ) ≤ c + 1 := by linarith [hc.1]
      have hpos : 0 < z ^ 2 + p ^ 2 + 2 * z * p * c := by
        nlinarith [mul_nonneg (mul_pos hz hp).le hc1, mul_pos (sub_pos.mpr hzp) (sub_pos.mpr hzp)]
      exact hpos.ne'
  have hF2 : ∫ φ in (0 : ℝ)..2 * π,
      (1 - rimS z p φ) ^ (α / 2 + 1) * (1 + (p ^ 2 - z ^ 2) / rimS z p φ)
      = 2 * ∫ φ in (0 : ℝ)..π,
        (1 - rimS z p φ) ^ (α / 2 + 1) * (1 + (p ^ 2 - z ^ 2) / rimS z p φ) :=
    integral_comp_cos_two_pi_aux2
      (fun c : ℝ => (1 - (z ^ 2 + p ^ 2 + 2 * z * p * c)) ^ (α / 2 + 1)
        * (1 + (p ^ 2 - z ^ 2) / (z ^ 2 + p ^ 2 + 2 * z * p * c))) hFc
  have hF2' : ∫ φ in (0 : ℝ)..2 * π, (1 / (2 * p * (α + 2))) * ((1 - rimS z p φ) ^ (α / 2 + 1)
        * (1 + (p ^ 2 - z ^ 2) / rimS z p φ))
      = (1 / (2 * p * (α + 2))) * (2 * ∫ φ in (0 : ℝ)..π,
          (1 - rimS z p φ) ^ (α / 2 + 1) * (1 + (p ^ 2 - z ^ 2) / rimS z p φ)) := by
    rw [intervalIntegral.integral_const_mul, hF2]
  have hD : D_alpha α z p = P_alpha α z p / (π * p ^ 2) := by
    rw [hPD]
    field_simp
  rw [hI, hq0, hF2', hD, hP]
  field_simp

/-- Rim formula for `D_α` at the stellar centre `z = 0` (`p ≤ 1`): the disk is centred on the
star, so the polar integral is explicit. -/
private theorem D_alpha_rim_zero_aux {α p : ℝ} (hα : 0 < α) (hp : 0 < p) (hp1 : p ≤ 1) :
    D_alpha α 0 p = (π * p)⁻¹ * ∫ φ in (0 : ℝ)..2 * π,
      (1 - (1 - rimS 0 p φ) ^ (α / 2 + 1)) / ((α + 2) * rimS 0 p φ) * (p + 0 * Real.cos φ) := by
  have hmu : ∀ ρ φ : ℝ, muPow α (rimPt 0 ρ φ) = muPow α (ρ : ℂ) := by
    intro ρ φ
    unfold muPow
    have h : ‖rimPt 0 ρ φ‖ ^ 2 = ‖(ρ : ℂ)‖ ^ 2 := by
      rw [norm_rimPt_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      unfold rimS
      ring
    rw [h]
  have hD : D_alpha α 0 p = (π * p ^ 2)⁻¹ * ∫ u in occulterDisk 0 p, muPow α u := by
    unfold D_alpha diskAvg
    congr 1
    apply MeasureTheory.setIntegral_congr_fun measurableSet_closedBall
    intro u hu
    have hu1 : ‖u‖ ≤ 1 := by
      have h := norm_le_of_mem_occ_aux2 (le_refl (0 : ℝ)) hu
      rw [zero_add] at h
      linarith
    exact (muPow_of_norm_le hu1).symm
  have hA := radial_FTC_aux (α := α) (b := p) hα
  have hHc : Hc α (p ^ 2) = (1 - p ^ 2) ^ (α / 2 + 1) :=
    Hc_of_le_one_aux2 (by nlinarith)
  rw [hD, integral_occulterDisk_polar (continuous_muPow hα) 0 hp.le]
  simp only [hmu, hA]
  have hR0 : ∀ φ, rimS 0 p φ = p ^ 2 := by
    intro φ
    unfold rimS
    ring
  simp only [hR0, zero_mul, add_zero, intervalIntegral.integral_const, hHc]
  have hp0 : p ≠ 0 := hp.ne'
  have hα2 : α + 2 ≠ 0 := (by linarith : (0 : ℝ) < α + 2).ne'
  simp only [smul_eq_mul]
  field_simp
  ring

/-- `D_α = (π p²)⁻¹ ∫_{occulter} μ^α` when the occulter lies in the stellar disk (`0 ≤ z`). -/
private theorem D_alpha_eq_disk_aux {α z p : ℝ} (hα : 0 < α) (hz : 0 ≤ z) (hsum : z + p ≤ 1) :
    D_alpha α z p = (π * p ^ 2)⁻¹ * ∫ u in occulterDisk z p, muPow α u := by
  unfold D_alpha diskAvg
  congr 1
  apply MeasureTheory.setIntegral_congr_fun measurableSet_closedBall
  intro u hu
  have hu1 : ‖u‖ ≤ 1 := by
    have h := norm_le_of_mem_occ_aux2 hz hu
    linarith
  exact (muPow_of_norm_le hu1).symm

/-- `z ↦ ∫_{occulter(z,p)} μ^α` is continuous (occulter-centred polar form). -/
private theorem disk_muPow_continuous_aux {α p : ℝ} (hα : 0 < α) (hp : 0 ≤ p) :
    Continuous (fun z : ℝ => ∫ u in occulterDisk z p, muPow α u) := by
  have e : (fun z : ℝ => ∫ u in occulterDisk z p, muPow α u)
      = fun z => ∫ φ in (-π)..π, ∫ ρ in (0 : ℝ)..p, ρ * muPow α (rimPt z ρ φ) := by
    funext z
    exact integral_occulterDisk_polar (continuous_muPow hα) z hp
  rw [e]
  have hc1 : Continuous (fun x : (ℝ × ℝ) × ℝ => rimPt x.1.1 x.2 x.1.2) := by
    unfold rimPt
    fun_prop
  have hjoint : Continuous (fun x : (ℝ × ℝ) × ℝ => x.2 * muPow α (rimPt x.1.1 x.2 x.1.2)) :=
    continuous_snd.mul ((continuous_muPow hα).comp hc1)
  have hin : Continuous (fun x : ℝ × ℝ => ∫ t in (0 : ℝ)..p, t * muPow α (rimPt x.1 t x.2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 p
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hin (-π) π

/-- Bounds for `Q(R) = (1 - (1-R)^{α/2+1})/((α+2) R)` on `0 < R ≤ 1`. -/
private theorem Q_bound_aux {α R : ℝ} (hα : 0 < α) (hR : 0 < R) (hR1 : R ≤ 1) :
    0 ≤ (1 - (1 - R) ^ (α / 2 + 1)) / ((α + 2) * R) ∧
      (1 - (1 - R) ^ (α / 2 + 1)) / ((α + 2) * R) ≤ (α / 2 + 1) / (α + 2) := by
  have hβ1 : (1 : ℝ) ≤ α / 2 + 1 := by linarith
  have hup : (1 - R) ^ (α / 2 + 1) ≤ 1 :=
    Real.rpow_le_one (by linarith) (by linarith) (by linarith)
  have hlow : 1 + (α / 2 + 1) * (-R) ≤ (1 + -R) ^ (α / 2 + 1) :=
    one_add_mul_self_le_rpow_one_add (by linarith) hβ1
  have e : (1 : ℝ) + -R = 1 - R := by ring
  rw [e] at hlow
  have hpos : 0 < (α + 2) * R := mul_pos (by linarith) hR
  have h3 : 1 - (1 - R) ^ (α / 2 + 1) ≤ (α / 2 + 1) * R := by linarith
  constructor
  · apply div_nonneg _ hpos.le
    linarith
  · rw [div_le_div_iff₀ hpos (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ α + 2)]

/-- Rim formula at the limit `z = p` (`2p ≤ 1`), by the limit `z → p⁻` of the interior formula:
continuity of the disk integral and dominated convergence for the rim integral. -/
private theorem D_alpha_rim_equal_aux {α p : ℝ} (hα : 0 < α) (hp : 0 < p) (h1 : p + p ≤ 1) :
    D_alpha α p p = (π * p)⁻¹ * ∫ φ in (0 : ℝ)..2 * π,
      (1 - (1 - rimS p p φ) ^ (α / 2 + 1)) / ((α + 2) * rimS p p φ) * (p + p * Real.cos φ) := by
  have hβ0 : 0 ≤ α / 2 + 1 := by linarith
  have hTD : Tendsto (fun z => D_alpha α z p) (𝓝[<] p) (𝓝 (D_alpha α p p)) := by
    have h : Tendsto (fun z => (π * p ^ 2)⁻¹ * ∫ u in occulterDisk z p, muPow α u) (𝓝[<] p)
        (𝓝 ((π * p ^ 2)⁻¹ * ∫ u in occulterDisk p p, muPow α u)) :=
      (((disk_muPow_continuous_aux hα hp.le).tendsto p).const_mul ((π * p ^ 2)⁻¹)).mono_left
        (nhdsWithin_le_nhds (s := Set.Iio p))
    have hval : D_alpha α p p = (π * p ^ 2)⁻¹ * ∫ u in occulterDisk p p, muPow α u :=
      D_alpha_eq_disk_aux hα hp.le (by linarith)
    rw [hval]
    apply h.congr'
    filter_upwards [Ioo_mem_nhdsLT hp] with z hz
    exact (D_alpha_eq_disk_aux hα hz.1.le (by linarith [hz.2])).symm
  -- continuity of the rim integrand in φ for fixed `0 ≤ z < p`
  have hcontφ : ∀ z, 0 ≤ z → z < p → Continuous (fun φ => (1 - (1 - rimS z p φ) ^ (α / 2 + 1))
      / ((α + 2) * rimS z p φ) * (p + z * Real.cos φ)) := by
    intro z hz0 hzp
    have hR : Continuous (fun φ => rimS z p φ) := by
      unfold rimS
      fun_prop
    have hne : ∀ φ, (α + 2) * rimS z p φ ≠ 0 := fun φ =>
      (mul_pos (by linarith) (rimS_pos_aux2 hz0 hzp φ)).ne'
    exact ((continuous_const.sub ((continuous_const.sub hR).rpow_const
      (fun _ => Or.inr hβ0))).div (continuous_const.mul hR) hne).mul
      (continuous_const.add (continuous_const.mul Real.continuous_cos))
  have hT2 : Tendsto (fun z => ∫ φ in (0 : ℝ)..2 * π, (1 - (1 - rimS z p φ) ^ (α / 2 + 1))
      / ((α + 2) * rimS z p φ) * (p + z * Real.cos φ)) (𝓝[<] p)
      (𝓝 (∫ φ in (0 : ℝ)..2 * π, (1 - (1 - rimS p p φ) ^ (α / 2 + 1))
        / ((α + 2) * rimS p p φ) * (p + p * Real.cos φ))) := by
    have hae : ∀ᵐ φ ∂(volume : Measure ℝ), φ ∉ ({π} : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.mp Real.volume_singleton
    have hK : ∀ z, 0 < z → z < p → ∀ φ, ‖(1 - (1 - rimS z p φ) ^ (α / 2 + 1))
        / ((α + 2) * rimS z p φ) * (p + z * Real.cos φ)‖ ≤ (α / 2 + 1) / (α + 2) * (2 * p) := by
      intro z hz hzp φ
      have hR1 : rimS z p φ ≤ 1 := by
        unfold rimS
        nlinarith [Real.cos_le_one φ, mul_pos hz hp]
      have hQ := Q_bound_aux hα (rimS_pos_aux2 hz.le hzp φ) hR1
      have hc1 := Real.neg_one_le_cos φ
      have hc2 := Real.cos_le_one φ
      have hA : 0 ≤ p + z * Real.cos φ := by nlinarith
      have hB : p + z * Real.cos φ ≤ 2 * p := by nlinarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hQ.1, abs_of_nonneg hA]
      exact mul_le_mul hQ.2 hB hA (div_nonneg (by linarith) (by linarith))
    have h0 : (0 : ℝ) ≤ 2 * π := by positivity
    have hcosne : ∀ φ ∈ Ioc (0 : ℝ) (2 * π), φ ≠ π → 0 < 1 + Real.cos φ := by
      intro φ hφ hφπ
      have hc1 := Real.neg_one_le_cos φ
      rcases lt_or_eq_of_le hc1 with hlt | heq
      · linarith
      · exfalso
        obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.mp heq.symm
        have h1 : (0 : ℝ) < 1 + 2 * k := by nlinarith [Real.pi_pos, hφ.1]
        have h2 : (1 : ℝ) + 2 * k ≤ 2 := by nlinarith [Real.pi_pos, hφ.2]
        have h1' : (0 : ℤ) < 1 + 2 * k := by exact_mod_cast h1
        have h2' : (1 : ℤ) + 2 * k ≤ 2 := by exact_mod_cast h2
        have hk0 : k = 0 := by omega
        subst hk0
        apply hφπ
        simp at hk
        linarith
    have hpos_at : ∀ φ ∈ Ioc (0 : ℝ) (2 * π), φ ≠ π → 0 < rimS p p φ := by
      intro φ hφ hφπ
      have := hcosne φ hφ hφπ
      unfold rimS
      nlinarith [mul_pos (mul_pos hp hp) this]
    have hmeas : ∀ᶠ z in 𝓝[<] p, AEStronglyMeasurable (fun φ => (1 - (1 - rimS z p φ) ^ (α / 2 + 1))
        / ((α + 2) * rimS z p φ) * (p + z * Real.cos φ)) ((volume : Measure ℝ).restrict
          (Ioc (0 : ℝ) (2 * π))) := by
      filter_upwards [Ioo_mem_nhdsLT hp] with z hz
      exact (hcontφ z hz.1.le hz.2).aestronglyMeasurable
    have hbd : ∀ᶠ z in 𝓝[<] p, ∀ᵐ φ ∂((volume : Measure ℝ).restrict (Ioc (0 : ℝ) (2 * π))),
        ‖(1 - (1 - rimS z p φ) ^ (α / 2 + 1)) / ((α + 2) * rimS z p φ)
          * (p + z * Real.cos φ)‖ ≤ (α / 2 + 1) / (α + 2) * (2 * p) := by
      filter_upwards [Ioo_mem_nhdsLT hp] with z hz
      exact ae_of_all _ (fun φ => hK z hz.1 hz.2 φ)
    have hlim : ∀ᵐ φ ∂((volume : Measure ℝ).restrict (Ioc (0 : ℝ) (2 * π))),
        Tendsto (fun z => (1 - (1 - rimS z p φ) ^ (α / 2 + 1)) / ((α + 2) * rimS z p φ)
          * (p + z * Real.cos φ)) (𝓝[<] p)
          (𝓝 ((1 - (1 - rimS p p φ) ^ (α / 2 + 1)) / ((α + 2) * rimS p p φ)
            * (p + p * Real.cos φ))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae] with φ hφ hφπ
      have hne : φ ≠ π := by simpa using hφπ
      have hpos := hpos_at φ hφ hne
      have hR : ContinuousAt (fun z => rimS z p φ) p :=
        (by unfold rimS; fun_prop : Continuous (fun z => rimS z p φ)).continuousAt
      have hcontAt : ContinuousAt (fun z => (1 - (1 - rimS z p φ) ^ (α / 2 + 1))
          / ((α + 2) * rimS z p φ) * (p + z * Real.cos φ)) p :=
        ((continuousAt_const.sub ((continuousAt_const.sub hR).rpow_const
          (Or.inr hβ0))).div (continuousAt_const.mul hR)
            (mul_pos (by linarith) hpos).ne').mul
          (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
      exact hcontAt.tendsto.mono_left nhdsWithin_le_nhds
    have key := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) (2 * π))) (l := 𝓝[<] p)
      (F := fun z φ => (1 - (1 - rimS z p φ) ^ (α / 2 + 1)) / ((α + 2) * rimS z p φ)
        * (p + z * Real.cos φ))
      (f := fun φ => (1 - (1 - rimS p p φ) ^ (α / 2 + 1)) / ((α + 2) * rimS p p φ)
        * (p + p * Real.cos φ))
      (fun _ => (α / 2 + 1) / (α + 2) * (2 * p)) hmeas hbd (integrable_const _) hlim
    simpa only [intervalIntegral.integral_of_le h0] using key
  have hTR : Tendsto (fun z => D_alpha α z p) (𝓝[<] p) (𝓝 ((π * p)⁻¹ * ∫ φ in (0 : ℝ)..2 * π,
      (1 - (1 - rimS p p φ) ^ (α / 2 + 1)) / ((α + 2) * rimS p p φ) * (p + p * Real.cos φ))) := by
    apply (hT2.const_mul ((π * p)⁻¹)).congr'
    filter_upwards [Ioo_mem_nhdsLT hp] with z hz
    exact (D_alpha_rim_interior_aux hα hp hz.1 hz.2 (by linarith [hz.2])).symm
  exact tendsto_nhds_unique hTD hTR

/-- **Eq. (`eq:ref`) for `0 ≤ z ≤ p`** inside the stellar disk (`z + p ≤ 1`): the same rim
integral as for `z > p` (`Pizzetti.Exact.D_alpha_eq_rim_integral`). At `z = p` the integrand
is junk (`0/0 = 0`) only at `φ = π`.

Proof plan: for `0 < z < p` copy the proof of `Pizzetti.Exact.D_alpha_eq_rim_integral`
(LineIntegral.lean:1345-1438) with `integral_rim_flux_eq_two_pi_div` in place of
`integral_rim_flux_eq_zero` (the flux part now gives `2π/(α+2)`, matching
`P_alpha_eq_phi_integral_of_lt`). `z = 0`: `rimS 0 p φ = p²`, both sides are explicit
(`P_alpha_eq_pi_mul_sq_mul_D_alpha` and polar coordinates about the centre,
`Pizzetti.Exact.integral_occulterDisk_polar`). `z = p`: continuity in `z` of both sides
(dominated convergence, `intervalIntegral.continuousOn_primitive`-free:
`MeasureTheory.continuousAt_of_dominated` with the bound `(1 - (1 - s)^{β})/s ≤ β` for
`0 ≤ s ≤ 1`, and continuity of `D_alpha` in `z`), or the polar proof directly. -/
theorem D_alpha_eq_rim_integral_of_le {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hz : 0 ≤ z)
    (hzp : z ≤ p) (h1 : z + p ≤ 1) :
    D_alpha α z p = (π * p)⁻¹ * ∫ φ in (0 : ℝ)..2 * π,
      (1 - (1 - rimS z p φ) ^ (α / 2 + 1)) / ((α + 2) * rimS z p φ) * (p + z * Real.cos φ) := by
  rcases eq_or_lt_of_le hz with h0 | hzpos
  · subst h0
    exact D_alpha_rim_zero_aux hα hp (by linarith)
  · rcases eq_or_lt_of_le hzp with hzeq | hzlt
    · subst hzeq
      exact D_alpha_rim_equal_aux hα hp (by linarith)
    · exact D_alpha_rim_interior_aux hα hp hzpos hzlt h1

end Pizzetti.Ext
