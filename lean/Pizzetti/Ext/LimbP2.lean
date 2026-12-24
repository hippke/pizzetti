import Pizzetti.Ext.Lens

/-!
# Item 8 (part 2): the elementary closed form of `P_2` (Mandel & Agol's `λ^e - η^d`)

Paper: `/astro/papers/pizzetti_transit/paper.tex`, Sect. 2.2, lines 180–182 ("`P_2` is an
algebraic function of `z` and `p`"; `D_2 = 1 - z² - p²/2`). Mandel & Agol (2002), Sect. 4
(`η₁`, `η₂`): for the quadratic law the `μ²` coefficient enters through `η^d`, and
`P_2 = π (λ^e - η^d)` because `∫ r² dA = π η^d` over the occulted region. Code:
`src/pizzetti/_exact.py:88-115` (`limb_terms`, value `edx` `= η₁`), interior
`edx = k²/2 (k² + 2z²)` (`_exact.py:182, 228`).

* `integral_segment_normSq`: `∫ ‖u‖²` over a circular segment (closed form, checked
  numerically against quadrature).
* `P_alpha_two_interior`: `P_2 = π p² (1 - z² - p²/2) = π (p² - η₂)`.
* `P_alpha_two_limb`: on the limb `|1 - p| < z < 1 + p`, `P_2 = π (λ^e - η₁)`.
* `codeEdx_eq_maEta1`: the code's factored `edx` equals `η₁` on the limb.
-/

noncomputable section

open MeasureTheory Real Set

namespace Pizzetti.Ext

def limbp2_Y (r t : ℝ) : ℝ := √(r ^ 2 - t ^ 2)

lemma limbp2_hasDerivAt_Y {r t : ℝ} (_hr : 0 < r) (ht : |t| < r) :
    HasDerivAt (fun t => limbp2_Y r t) (-t / limbp2_Y r t) t := by
  have ht2 : t ^ 2 < r ^ 2 := by
    have := mul_self_lt_mul_self (abs_nonneg t) ht
    nlinarith [sq_abs t]
  have hpos : 0 < r ^ 2 - t ^ 2 := by linarith
  have h := ((hasDerivAt_pow 2 t).const_sub (r ^ 2)).sqrt hpos.ne'
  refine h.congr_deriv ?_
  unfold limbp2_Y
  norm_num
  ring

lemma limbp2_hasDerivAt_arc {r t : ℝ} (hr : 0 < r) (ht : |t| < r) :
    HasDerivAt (fun t => arcsin (t / r)) (1 / limbp2_Y r t) t := by
  have ht2 : t ^ 2 < r ^ 2 := by
    have := mul_self_lt_mul_self (abs_nonneg t) ht
    nlinarith [sq_abs t]
  have hpos : 0 < r ^ 2 - t ^ 2 := by linarith
  have hs : 0 < limbp2_Y r t := Real.sqrt_pos.2 hpos
  have h1 : -1 < t / r := by
    rw [lt_div_iff₀ hr]; linarith [neg_abs_le t]
  have h2 : t / r < 1 := by
    rw [div_lt_iff₀ hr]; linarith [le_abs_self t]
  have hsq : √(1 - (t / r) ^ 2) = limbp2_Y r t / r := by
    unfold limbp2_Y
    rw [show 1 - (t / r) ^ 2 = (r ^ 2 - t ^ 2) / r ^ 2 by field_simp,
      Real.sqrt_div' _ (sq_nonneg r), Real.sqrt_sq hr.le]
  have hd := (hasDerivAt_id' t).div_const r
  have h := (hasDerivAt_arcsin h1.ne' h2.ne).comp t hd
  refine h.congr_deriv ?_
  rw [hsq]
  field_simp

lemma limbp2_hasDerivAt_G {r t : ℝ} (hr : 0 < r) (ht : |t| < r) :
    HasDerivAt (fun t => r ^ 4 / 2 * arcsin (t / r) +
      t * limbp2_Y r t * (r ^ 2 + 2 * t ^ 2) / 6)
      (2 * t ^ 2 * limbp2_Y r t + 2 / 3 * limbp2_Y r t ^ 3) t := by
  have ht2 : t ^ 2 < r ^ 2 := by
    have := mul_self_lt_mul_self (abs_nonneg t) ht
    nlinarith [sq_abs t]
  have hpos : 0 < r ^ 2 - t ^ 2 := by linarith
  have hs : 0 < limbp2_Y r t := Real.sqrt_pos.2 hpos
  have hY : limbp2_Y r t ^ 2 = r ^ 2 - t ^ 2 := Real.sq_sqrt hpos.le
  have hA := ((limbp2_hasDerivAt_arc hr ht).const_mul (r ^ 4 / 2))
  have hC : HasDerivAt (fun y : ℝ => r ^ 2 + 2 * y ^ 2) (2 * (↑(2:ℕ) * t ^ (2 - 1))) t :=
    ((hasDerivAt_pow 2 t).const_mul 2).const_add (r ^ 2)
  have hP := (hasDerivAt_id' t).mul (limbp2_hasDerivAt_Y hr ht)
  have hR := (hP.mul hC).div_const 6
  have h := hA.add hR
  refine h.congr_deriv ?_
  norm_num
  field_simp
  linear_combination (-24 * limbp2_Y r t ^ 2 - 18 * r ^ 2 - 12 * t ^ 2) * hY


lemma limbp2_hasDerivAt_A {r t : ℝ} (hr : 0 < r) (ht : |t| < r) :
    HasDerivAt (fun t => t * limbp2_Y r t + r ^ 2 * arcsin (t / r)) (2 * limbp2_Y r t) t := by
  have ht2 : t ^ 2 < r ^ 2 := by
    have := mul_self_lt_mul_self (abs_nonneg t) ht
    nlinarith [sq_abs t]
  have hpos : 0 < r ^ 2 - t ^ 2 := by linarith
  have hs : 0 < limbp2_Y r t := Real.sqrt_pos.2 hpos
  have hY : limbp2_Y r t ^ 2 = r ^ 2 - t ^ 2 := Real.sq_sqrt hpos.le
  have h := ((hasDerivAt_id' t).mul (limbp2_hasDerivAt_Y hr ht)).add
    ((limbp2_hasDerivAt_arc hr ht).const_mul (r ^ 2))
  refine h.congr_deriv ?_
  field_simp
  linear_combination (-1 : ℝ) * hY

lemma limbp2_hasDerivAt_P {r t : ℝ} (hr : 0 < r) (ht : |t| < r) :
    HasDerivAt (fun t => limbp2_Y r t ^ 3) (-(3 * t * limbp2_Y r t)) t := by
  have ht2 : t ^ 2 < r ^ 2 := by
    have := mul_self_lt_mul_self (abs_nonneg t) ht
    nlinarith [sq_abs t]
  have hpos : 0 < r ^ 2 - t ^ 2 := by linarith
  have hs : 0 < limbp2_Y r t := Real.sqrt_pos.2 hpos
  have h := (limbp2_hasDerivAt_Y hr ht).pow 3
  refine h.congr_deriv ?_
  norm_num
  field_simp

/-- Antiderivative of `2 (c+t)² Y(t) + (2/3) Y(t)³` (`Y(t) = √(r² - t²)`). -/
def limbp2_Q (c r t : ℝ) : ℝ :=
  c ^ 2 * (t * limbp2_Y r t + r ^ 2 * arcsin (t / r)) - 4 * c / 3 * limbp2_Y r t ^ 3 +
    (r ^ 4 / 2 * arcsin (t / r) + t * limbp2_Y r t * (r ^ 2 + 2 * t ^ 2) / 6)

lemma limbp2_hasDerivAt_Q (c : ℝ) {r t : ℝ} (hr : 0 < r) (ht : |t| < r) :
    HasDerivAt (fun t => limbp2_Q c r t)
      (2 * (c + t) ^ 2 * limbp2_Y r t + 2 / 3 * limbp2_Y r t ^ 3) t := by
  have h := (((limbp2_hasDerivAt_A hr ht).const_mul (c ^ 2)).sub
    ((limbp2_hasDerivAt_P hr ht).const_mul (4 * c / 3))).add (limbp2_hasDerivAt_G hr ht)
  refine h.congr_deriv ?_
  ring

lemma limbp2_continuous_Q (c r : ℝ) : Continuous (fun t => limbp2_Q c r t) := by
  unfold limbp2_Q limbp2_Y
  fun_prop

lemma limbp2_integral_Phi (c r a b : ℝ) (hr : 0 < r) (ha : -r ≤ a) (hab : a ≤ b) (hb : b ≤ r) :
    ∫ t in a..b, 2 * (c + t) ^ 2 * limbp2_Y r t + 2 / 3 * limbp2_Y r t ^ 3 =
      limbp2_Q c r b - limbp2_Q c r a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
  · exact (limbp2_continuous_Q c r).continuousOn
  · intro t ht
    apply limbp2_hasDerivAt_Q c hr
    rw [abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  · apply Continuous.intervalIntegrable
    unfold limbp2_Y
    fun_prop

/-- Shape of the integrand in the original variable `x = c + t`. -/
def limbp2_H (c r x : ℝ) : ℝ := 2 * x ^ 2 * limbp2_Y r (x - c) + 2 / 3 * limbp2_Y r (x - c) ^ 3

lemma limbp2_H_zero {c r x : ℝ} (hr : 0 ≤ r) (h : r ≤ |x - c|) : limbp2_H c r x = 0 := by
  have h2 : r ^ 2 ≤ (x - c) ^ 2 := by
    have := mul_self_le_mul_self hr h
    nlinarith [sq_abs (x - c)]
  have : limbp2_Y r (x - c) = 0 := Real.sqrt_eq_zero'.2 (by linarith)
  unfold limbp2_H
  rw [this]
  ring

lemma limbp2_int_H (c r a b : ℝ) (hr : 0 < r) (ha : -r ≤ a) (hab : a ≤ b) (hb : b ≤ r) :
    ∫ x in (c + a)..(c + b), limbp2_H c r x = limbp2_Q c r b - limbp2_Q c r a := by
  rw [← limbp2_integral_Phi c r a b hr ha hab hb, ← intervalIntegral.integral_comp_add_left]
  congr 1
  funext t
  unfold limbp2_H
  simp only [add_sub_cancel_left]


lemma limbp2_inner (c r x : ℝ) (hr : 0 < r) :
    ∫ y, Set.indicator {y : ℝ | (x - c) ^ 2 + y ^ 2 ≤ r ^ 2} (fun y => x ^ 2 + y ^ 2) y =
      limbp2_H c r x := by
  unfold limbp2_H
  by_cases h : (x - c) ^ 2 ≤ r ^ 2
  · have hY0 : 0 ≤ limbp2_Y r (x - c) := Real.sqrt_nonneg _
    have hY2 : limbp2_Y r (x - c) ^ 2 = r ^ 2 - (x - c) ^ 2 := Real.sq_sqrt (by linarith)
    have hset : {y : ℝ | (x - c) ^ 2 + y ^ 2 ≤ r ^ 2} =
        Icc (-limbp2_Y r (x - c)) (limbp2_Y r (x - c)) := by
      ext y
      simp only [mem_setOf_eq, mem_Icc]
      constructor
      · intro hy
        exact abs_le_of_sq_le_sq' (by linarith) hY0
      · rintro ⟨h1, h2⟩
        nlinarith [sq_le_sq' h1 h2]
    rw [hset, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -limbp2_Y r (x - c) ≤ limbp2_Y r (x - c)),
      intervalIntegral.integral_add intervalIntegrable_const
        (by apply Continuous.intervalIntegrable; fun_prop)]
    simp only [intervalIntegral.integral_const, integral_pow, smul_eq_mul]
    ring
  · have hset : {y : ℝ | (x - c) ^ 2 + y ^ 2 ≤ r ^ 2} = ∅ := by
      ext y
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
      nlinarith [sq_nonneg y]
    have hY : limbp2_Y r (x - c) = 0 := Real.sqrt_eq_zero'.2 (by linarith)
    rw [hset, hY]
    simp

/-- The planar set `{(x, y) : (x - c)² + y² ≤ r², x ∈ T}` (in `ℝ × ℝ`). -/
def limbp2_S (c r : ℝ) (T : Set ℝ) : Set (ℝ × ℝ) := {q | (q.1 - c) ^ 2 + q.2 ^ 2 ≤ r ^ 2 ∧ q.1 ∈ T}

lemma limbp2_measurableS (c r : ℝ) {T : Set ℝ} (hT : MeasurableSet T) :
    MeasurableSet (limbp2_S c r T) := by
  have : limbp2_S c r T = {q : ℝ × ℝ | (q.1 - c) ^ 2 + q.2 ^ 2 ≤ r ^ 2} ∩ (Prod.fst ⁻¹' T) := rfl
  rw [this]
  exact (measurableSet_le (by fun_prop) (by fun_prop)).inter (measurable_fst hT)

lemma limbp2_main (c r : ℝ) (hr : 0 < r) (T : Set ℝ) (hT : MeasurableSet T) :
    ∫ q in limbp2_S c r T, (q.1 ^ 2 + q.2 ^ 2) = ∫ x in T, limbp2_H c r x := by
  have hSm := limbp2_measurableS c r hT
  have hK : IsCompact (Icc (c - r) (c + r) ×ˢ Icc (-r) r) := isCompact_Icc.prod isCompact_Icc
  have hsub : limbp2_S c r T ⊆ Icc (c - r) (c + r) ×ˢ Icc (-r) r := by
    rintro ⟨x, y⟩ ⟨h1, _⟩
    have hx : (x - c) ^ 2 ≤ r ^ 2 := by simp only at h1; nlinarith [sq_nonneg y]
    have hy : y ^ 2 ≤ r ^ 2 := by simp only at h1; nlinarith [sq_nonneg (x - c)]
    obtain ⟨hx1, hx2⟩ := abs_le_of_sq_le_sq' hx hr.le
    obtain ⟨hy1, hy2⟩ := abs_le_of_sq_le_sq' hy hr.le
    exact ⟨⟨by linarith, by linarith⟩, ⟨hy1, hy2⟩⟩
  have hfc : Continuous (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) := by fun_prop
  have hint : Integrable ((limbp2_S c r T).indicator (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2))
      (volume.prod volume) := by
    rw [integrable_indicator_iff hSm]
    exact ((hfc.continuousOn (s := _)).integrableOn_compact (μ := volume.prod volume) hK).mono_set
      hsub
  rw [← integral_indicator hSm, Measure.volume_eq_prod ℝ ℝ, integral_prod _ hint,
    ← integral_indicator hT]
  congr 1
  funext x
  by_cases hx : x ∈ T
  · rw [indicator_of_mem hx]
    have hpt : ∀ y : ℝ, (limbp2_S c r T).indicator (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) (x, y) =
        Set.indicator {y : ℝ | (x - c) ^ 2 + y ^ 2 ≤ r ^ 2} (fun y => x ^ 2 + y ^ 2) y := by
      intro y
      by_cases hy : (x - c) ^ 2 + y ^ 2 ≤ r ^ 2
      · simp [Set.indicator_apply, limbp2_S, hx, hy]
      · simp [Set.indicator_apply, limbp2_S, hx, hy]
    simp only [hpt]
    exact limbp2_inner c r x hr
  · rw [indicator_of_notMem hx]
    have hpt : ∀ y : ℝ,
        (limbp2_S c r T).indicator (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) (x, y) = 0 := by
      intro y
      simp [Set.indicator_apply, limbp2_S, hx]
    simp only [hpt, integral_zero]

lemma limbp2_norm_mem (c r : ℝ) (hr : 0 ≤ r) (u : ℂ) :
    u ∈ Metric.closedBall (c : ℂ) r ↔ (u.re - c) ^ 2 + u.im ^ 2 ≤ r ^ 2 := by
  rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr, Complex.sq_norm,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  constructor <;> intro h <;> nlinarith [h]

lemma limbp2_Ioi_int (c r s : ℝ) (hr : 0 < r) (hs : |s| ≤ r) :
    ∫ x in Ioi (c + s), limbp2_H c r x = ∫ x in (c + s)..(c + r), limbp2_H c r x := by
  have hsr : s ≤ r := (abs_le.1 hs).2
  rw [intervalIntegral.integral_of_le (by linarith)]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
  congr 1
  funext x
  by_cases h1 : c + s < x
  · by_cases h2 : x ≤ c + r
    · simp [Set.indicator_apply, h1, h2]
    · have h0 : limbp2_H c r x = 0 :=
        limbp2_H_zero hr.le (le_abs.2 (Or.inl (by linarith)))
      simp [Set.indicator_apply, h1, h2, h0]
  · simp [Set.indicator_apply, h1]

lemma limbp2_Iic_int (c r s : ℝ) (hr : 0 < r) (hs : |s| ≤ r) :
    ∫ x in Iic (c - s), limbp2_H c r x = ∫ x in (c + -r)..(c + -s), limbp2_H c r x := by
  have hsr : -s ≥ -r := by linarith [(abs_le.1 hs).2, (abs_le.1 hs).1]
  have hle : c + -r ≤ c + -s := by linarith
  rw [intervalIntegral.integral_of_le hle]
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioc]
  congr 1
  funext x
  by_cases h1 : x ≤ c - s
  · by_cases h2 : c + -r < x
    · have h3 : c + -s = c - s := by ring
      simp [Set.indicator_apply, h1, h2, h3]
    · have h0 : limbp2_H c r x = 0 :=
        limbp2_H_zero hr.le (le_abs.2 (Or.inr (by linarith)))
      have h3 : c + -s = c - s := by ring
      simp [Set.indicator_apply, h1, h2, h0, h3]
  · have h3 : c + -s = c - s := by ring
    simp [Set.indicator_apply, h1, h3]

lemma limbp2_rpow32 {x : ℝ} (hx : 0 ≤ x) : x ^ ((3 : ℝ) / 2) = √x ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  norm_num

lemma limbp2_Y_self (r : ℝ) : limbp2_Y r r = 0 := by
  unfold limbp2_Y
  simp

lemma limbp2_arc_self (r : ℝ) (hr : 0 < r) : arcsin (r / r) = π / 2 := by
  rw [div_self hr.ne', arcsin_one]


/-- `∫ ‖u‖²` over the segment of `|u - c| ≤ r` right of `Re u = c + s` (`|s| ≤ r`):
with `A = r² arccos(s/r) - s√(r² - s²)` (area), `M₁ = (2/3)(r² - s²)^{3/2}` (first moment of
`Re u - c`), `S₂ = (r⁴/2) arccos(s/r) - s √(r² - s²)(r² + 2s²)/6` (polar moment about the
centre): `∫ ‖u‖² = S₂ + 2c M₁ + c² A`.

Proof plan: as `Pizzetti.Ext.volume_segment_right`, Fubini over `x ∈ (c+s, c+r)`
(`Complex.volume_preserving_equiv_real_prod`, `MeasureTheory.integral_prod`,
`MeasureTheory.setIntegral_prod`), inner integral
`∫_{-Y}^{Y} (x² + y²) dy = 2 x² Y + (2/3) Y³` (`integral_pow`, `integral_id`), outer
antiderivative (with `x' = x - c`) `(r⁴/2) arcsin(x'/r) + x'√(r² - x'²)(r² + 2x'²)/6` for the
polar part plus `-(2/3)(r² - x'²)^{3/2}` for `x'` and the segment area primitive
(`intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `Real.hasDerivAt_arcsin`,
`Real.hasDerivAt_sqrt`, `Real.arccos_eq_pi_div_two_sub_arcsin`). -/
theorem integral_segment_normSq (c : ℝ) {r s : ℝ} (hr : 0 < r) (hs : |s| ≤ r) :
    ∫ u in {u : ℂ | u ∈ Metric.closedBall (c : ℂ) r ∧ c + s < u.re}, ‖u‖ ^ 2 =
      (r ^ 4 / 2 * Real.arccos (s / r) -
          s * Real.sqrt (r ^ 2 - s ^ 2) * (r ^ 2 + 2 * s ^ 2) / 6) +
        2 * c * (2 / 3 * (r ^ 2 - s ^ 2) ^ ((3 : ℝ) / 2)) +
        c ^ 2 * (r ^ 2 * Real.arccos (s / r) - s * Real.sqrt (r ^ 2 - s ^ 2)) := by
  have hset : {u : ℂ | u ∈ Metric.closedBall (c : ℂ) r ∧ c + s < u.re} =
      Complex.measurableEquivRealProd ⁻¹' limbp2_S c r (Ioi (c + s)) := by
    ext u
    simp only [mem_setOf_eq, mem_preimage, limbp2_S, mem_Ioi, limbp2_norm_mem c r hr.le,
      Complex.measurableEquivRealProd_apply]
  have hSm : MeasurableSet (Complex.measurableEquivRealProd ⁻¹' limbp2_S c r (Ioi (c + s))) :=
    (limbp2_measurableS c r measurableSet_Ioi).preimage Complex.measurableEquivRealProd.measurable
  have key : ∫ u in Complex.measurableEquivRealProd ⁻¹' limbp2_S c r (Ioi (c + s)), ‖u‖ ^ 2 =
      ∫ u in Complex.measurableEquivRealProd ⁻¹' limbp2_S c r (Ioi (c + s)),
        (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) (Complex.measurableEquivRealProd u) :=
    setIntegral_congr_fun hSm (fun u _ => by
      simp only [Complex.measurableEquivRealProd_apply, Complex.sq_norm, Complex.normSq_apply]
      ring)
  have hs2 : s ^ 2 ≤ r ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg s) hs
    nlinarith [sq_abs s]
  rw [hset, key, Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) _,
    limbp2_main c r hr _ measurableSet_Ioi,
    limbp2_Ioi_int c r s hr hs,
    limbp2_int_H c r s r hr (abs_le.1 hs).1 (abs_le.1 hs).2 le_rfl]
  unfold limbp2_Q
  rw [limbp2_Y_self r, limbp2_arc_self r hr, Real.arccos_eq_pi_div_two_sub_arcsin (s / r),
    limbp2_rpow32 (sub_nonneg.2 hs2)]
  unfold limbp2_Y
  ring

/-- Left segment (mirror image): `∫ ‖u‖²` over the part of `|u - c| ≤ r` with `Re u ≤ c - s`
is `S₂ - 2c M₁ + c² A`.

Proof plan: reflection `u ↦ 2c - conj u` composed with `integral_segment_normSq`
(the integrand becomes `‖2c - conj u‖²`; expand `‖2c - v‖² = ‖v‖² - 4c Re v + 4c²` and use
the segment area and first moment), or redo the proof with `x ∈ (c - r, c - s)`. -/
theorem integral_segment_normSq_left (c : ℝ) {r s : ℝ} (hr : 0 < r) (hs : |s| ≤ r) :
    ∫ u in {u : ℂ | u ∈ Metric.closedBall (c : ℂ) r ∧ u.re ≤ c - s}, ‖u‖ ^ 2 =
      (r ^ 4 / 2 * Real.arccos (s / r) -
          s * Real.sqrt (r ^ 2 - s ^ 2) * (r ^ 2 + 2 * s ^ 2) / 6) -
        2 * c * (2 / 3 * (r ^ 2 - s ^ 2) ^ ((3 : ℝ) / 2)) +
        c ^ 2 * (r ^ 2 * Real.arccos (s / r) - s * Real.sqrt (r ^ 2 - s ^ 2)) := by
  have hset : {u : ℂ | u ∈ Metric.closedBall (c : ℂ) r ∧ u.re ≤ c - s} =
      Complex.measurableEquivRealProd ⁻¹' limbp2_S c r (Iic (c - s)) := by
    ext u
    simp only [mem_setOf_eq, mem_preimage, limbp2_S, mem_Iic, limbp2_norm_mem c r hr.le,
      Complex.measurableEquivRealProd_apply]
  have hSm : MeasurableSet (Complex.measurableEquivRealProd ⁻¹' limbp2_S c r (Iic (c - s))) :=
    (limbp2_measurableS c r measurableSet_Iic).preimage
      Complex.measurableEquivRealProd.measurable
  have key : ∫ u in Complex.measurableEquivRealProd ⁻¹' limbp2_S c r (Iic (c - s)), ‖u‖ ^ 2 =
      ∫ u in Complex.measurableEquivRealProd ⁻¹' limbp2_S c r (Iic (c - s)),
        (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) (Complex.measurableEquivRealProd u) :=
    setIntegral_congr_fun hSm (fun u _ => by
      simp only [Complex.measurableEquivRealProd_apply, Complex.sq_norm, Complex.normSq_apply]
      ring)
  have hs2 : s ^ 2 ≤ r ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg s) hs
    nlinarith [sq_abs s]
  rw [hset, key, Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) _,
    limbp2_main c r hr _ measurableSet_Iic,
    limbp2_Iic_int c r s hr hs,
    limbp2_int_H c r (-r) (-s) hr le_rfl (by linarith [(abs_le.1 hs).2])
      (by linarith [(abs_le.1 hs).1])]
  have h1 : limbp2_Y r (-r) = 0 := by unfold limbp2_Y; simp
  have h2 : arcsin (-r / r) = -(π / 2) := by
    rw [neg_div, div_self hr.ne', arcsin_neg, arcsin_one]
  have h3 : arcsin (-s / r) = -arcsin (s / r) := by rw [neg_div, arcsin_neg]
  have h4 : limbp2_Y r (-s) = √(r ^ 2 - s ^ 2) := by unfold limbp2_Y; rw [neg_sq]
  unfold limbp2_Q
  rw [h1, h2, h3, h4, Real.arccos_eq_pi_div_two_sub_arcsin (s / r),
    limbp2_rpow32 (sub_nonneg.2 hs2)]
  ring


/-- Polynomial identity behind `P_2`: the limb integrals of `‖u‖²` combine to
`κ₁/2 + η₂ κ₀ - (1 + 5p² + z²)/4 · z h` with `h = √(1 - x₀²)`. -/
lemma limbp2_alg (z p x h k0 k1 : ℝ) (hh : h ^ 2 = 1 - x ^ 2)
    (hxe : x * (2 * z) = 1 + z ^ 2 - p ^ 2) :
    (p ^ 4 / 2 * k0 - (z - x) * h * (p ^ 2 + 2 * (z - x) ^ 2) / 6) - 2 * z * (2 / 3 * h ^ 3) +
      z ^ 2 * (p ^ 2 * k0 - (z - x) * h) + (1 ^ 4 / 2 * k1 - x * h * (1 ^ 2 + 2 * x ^ 2) / 6) =
      k1 / 2 + p ^ 2 * (p ^ 2 + 2 * z ^ 2) / 2 * k0 - (1 + 5 * p ^ 2 + z ^ 2) / 4 * z * h := by
  linear_combination (-4 * h * z / 3) * hh + (h * (2 * x + 13 * z) / 12) * hxe

/-- Interior: `P_2 = π p² (1 - z² - p²/2) = π (λ^e - η₂)` with `λ^e = p²` (Mandel & Agol,
Cases III–X; paper line 180 `D_2 = 1 - z² - p²/2`).

Proof plan: `Pizzetti.Exact.P_alpha_eq_pi_mul_sq_mul_D_alpha 2 hp h`,
`Pizzetti.Interior.D_alpha_two hz (by linarith) hp`, `unfold maEta2`, `ring`. -/
theorem P_alpha_two_interior {z p : ℝ} (hp : 0 < p) (hz : 0 ≤ z) (h : z + p ≤ 1) :
    P_alpha 2 z p = π * (p ^ 2 - maEta2 z p) := by
  have hz1 : z < 1 := by linarith
  rw [Pizzetti.Interior.P_alpha_eq_pi_mul_sq_mul_D_alpha 2 hz hp h,
    Pizzetti.Interior.D_alpha_two hz hz1 hp]
  unfold maEta2
  ring

/-- **Limb closed form of `P_2`** (Mandel & Agol 2002, Sect. 4, Cases II, VII, VIII):
for `|1 - p| < z < 1 + p`, `P_2 = π (λ^e - η₁)`.

Proof plan: `P_alpha 2 z p = ∫_{occulted} (1 - ‖u‖²)` (`Real.rpow_one` after `2/2 = 1`);
`= P_0 - ∫_{occulted} ‖u‖²` (`MeasureTheory.integral_sub`, integrability on the compact
region: `ContinuousOn.integrableOn_compact`, `IsCompact.inter`); `P_alpha_zero_limb` for `P_0`;
`occultedRegion_split` and `MeasureTheory.setIntegral_union` for `∫ ‖u‖²`;
`integral_segment_normSq_left z` with `s = d = (z² + p² - 1)/(2z)` and
`integral_segment_normSq 0` with `s = x₀ = (1 + z² - p²)/(2z)` (as in `P_alpha_zero_limb`);
then the algebra: with `h := √(1 - x₀²) = √(p² - d²)`, `p sin κ₀ = h`, `sin κ₁ = h`,
`(1 - a)(b - 1) = 4 z² h²`; collect into `π λ^e - π η₁` (`unfold maLambdaE maEta1 maEta2`,
`Real.rpow_natCast`-free form `(h²)^{3/2} = h³` via `Real.sqrt_eq_rpow`/`Real.rpow_mul`,
`field_simp`, `ring`). Numerically checked at 5 limb points incl. `z < p` and `p > 1`. -/
theorem P_alpha_two_limb {z p : ℝ} (hp : 0 < p) (h1 : |1 - p| < z) (h2 : z < 1 + p) :
    P_alpha 2 z p = π * (maLambdaE z p - maEta1 z p) := by
  have hz : 0 < z := lt_of_le_of_lt (abs_nonneg _) h1
  have hlo : -z < 1 - p := (abs_lt.1 h1).1
  have hhi : 1 - p < z := (abs_lt.1 h1).2
  have hsplit := occultedRegion_split hz hp.le
  have hP0 := P_alpha_zero_limb hp h1 h2
  have hocc : IsCompact (occultedRegion z p) :=
    (isCompact_closedBall (0 : ℂ) 1).inter_right Metric.isClosed_closedBall
  have hq : IntegrableOn (fun u : ℂ => ‖u‖ ^ 2) (occultedRegion z p) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact hocc
  have hc : IntegrableOn (fun _ : ℂ => (1 : ℝ)) (occultedRegion z p) :=
    (continuous_const.continuousOn).integrableOn_compact hocc
  have hP2 : P_alpha 2 z p = P_alpha 0 z p - ∫ u in occultedRegion z p, ‖u‖ ^ 2 := by
    have e2 : ∀ u : ℂ, (1 - ‖u‖ ^ 2) ^ ((2 : ℝ) / 2) = 1 - ‖u‖ ^ 2 := fun u => by
      rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    have e0 : ∀ u : ℂ, (1 - ‖u‖ ^ 2) ^ ((0 : ℝ) / 2) = 1 := fun u => by
      rw [zero_div, Real.rpow_zero]
    unfold P_alpha
    simp only [e2, e0]
    rw [integral_sub hc hq]
  have h2z : (0 : ℝ) < 2 * z := by linarith
  set x₀ : ℝ := (1 + z ^ 2 - p ^ 2) / (2 * z) with hx₀def
  have hxe : x₀ * (2 * z) = 1 + z ^ 2 - p ^ 2 := by
    rw [hx₀def]; field_simp
  have hx0le : x₀ ≤ 1 := by
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 + p - z) (by linarith : (0 : ℝ) < z - 1 + p)]
  have hx0ge : -1 ≤ x₀ := by
    nlinarith [mul_pos (by linarith : (0 : ℝ) < z + 1 - p) (by linarith : (0 : ℝ) < z + 1 + p)]
  have hd1 : |z - x₀| ≤ p := by
    rw [abs_le]
    constructor
    · nlinarith [mul_pos (by linarith : (0 : ℝ) < z + p - 1) (by linarith : (0 : ℝ) < z + p + 1)]
    · nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - z + p) (by linarith : (0 : ℝ) < 1 + z - p)]
  have hsub1 : occulterDisk z p ∩ {u : ℂ | u.re ≤ x₀} ⊆ occultedRegion z p := by
    rw [hsplit]; exact Set.subset_union_left
  have hsub2 : stellarDisk ∩ {u : ℂ | x₀ < u.re} ⊆ occultedRegion z p := by
    rw [hsplit]; exact Set.subset_union_right
  have hdisj : Disjoint (occulterDisk z p ∩ {u : ℂ | u.re ≤ x₀})
      (stellarDisk ∩ {u : ℂ | x₀ < u.re}) :=
    Set.disjoint_left.2 (fun u hu1 hu2 =>
      absurd (show u.re ≤ x₀ from hu1.2) (not_le.2 (show x₀ < u.re from hu2.2)))
  have hRmeas : MeasurableSet (stellarDisk ∩ {u : ℂ | x₀ < u.re}) :=
    (Metric.isClosed_closedBall : IsClosed (Metric.closedBall (0 : ℂ) 1)).measurableSet.inter
      (measurableSet_Ioi.preimage Complex.measurable_re)
  have hI : ∫ u in occultedRegion z p, ‖u‖ ^ 2 =
      (∫ u in occulterDisk z p ∩ {u : ℂ | u.re ≤ x₀}, ‖u‖ ^ 2) +
        ∫ u in stellarDisk ∩ {u : ℂ | x₀ < u.re}, ‖u‖ ^ 2 := by
    rw [hsplit, setIntegral_union hdisj hRmeas (hq.mono_set hsub1) (hq.mono_set hsub2)]
  have hLset : occulterDisk z p ∩ {u : ℂ | u.re ≤ x₀} =
      {u : ℂ | u ∈ Metric.closedBall (z : ℂ) p ∧ u.re ≤ z - (z - x₀)} := by
    ext u
    simp only [occulterDisk, Set.mem_inter_iff, Set.mem_setOf_eq, sub_sub_cancel]
  have hRset : stellarDisk ∩ {u : ℂ | x₀ < u.re} =
      {u : ℂ | u ∈ Metric.closedBall ((0 : ℝ) : ℂ) 1 ∧ (0 : ℝ) + x₀ < u.re} := by
    ext u
    simp only [stellarDisk, Set.mem_inter_iff, Set.mem_setOf_eq, Complex.ofReal_zero, zero_add]
  rw [hP2, hI, hLset, hRset, integral_segment_normSq_left z hp hd1,
    integral_segment_normSq 0 one_pos (abs_le.2 ⟨hx0ge, hx0le⟩), hP0]
  unfold maLambdaE maEta1 maEta2
  rw [if_neg (not_lt.2 h2.le), if_pos h1]
  have hk0 : Real.arccos ((z - x₀) / p) = kap0 z p := by
    unfold kap0; congr 1; rw [hx₀def]; field_simp; ring
  have hk1 : Real.arccos (x₀ / 1) = kap1 z p := by
    rw [div_one]; unfold kap1; congr 1; rw [hx₀def]; ring
  have hnn1 : 0 ≤ 1 - x₀ ^ 2 := by nlinarith
  have hsq : √(1 - x₀ ^ 2) ^ 2 = 1 - x₀ ^ 2 := Real.sq_sqrt hnn1
  have hsq0 : 0 ≤ √(1 - x₀ ^ 2) := Real.sqrt_nonneg _
  have hnn2 : 0 ≤ p ^ 2 - (z - x₀) ^ 2 := by
    have : p ^ 2 - (z - x₀) ^ 2 = 1 - x₀ ^ 2 := by linear_combination hxe
    linarith
  have hs1 : √(p ^ 2 - (z - x₀) ^ 2) = √(1 - x₀ ^ 2) := by
    congr 1; linear_combination hxe
  have hs2 : √((1 : ℝ) ^ 2 - x₀ ^ 2) = √(1 - x₀ ^ 2) := by rw [one_pow]
  have hrp : (p ^ 2 - (z - x₀) ^ 2) ^ ((3 : ℝ) / 2) = √(1 - x₀ ^ 2) ^ 3 := by
    rw [limbp2_rpow32 hnn2, hs1]
  have hXe : (4 * z ^ 2 - (1 + z ^ 2 - p ^ 2) ^ 2) / 4 = (z * √(1 - x₀ ^ 2)) ^ 2 := by
    linear_combination (-z ^ 2) * hsq + ((z * x₀ + (1 + z ^ 2 - p ^ 2) / 2) / 2) * hxe
  have hsX : √((4 * z ^ 2 - (1 + z ^ 2 - p ^ 2) ^ 2) / 4) = z * √(1 - x₀ ^ 2) := by
    rw [hXe, Real.sqrt_sq (mul_nonneg hz.le hsq0)]
  have hK : (1 - (z - p) ^ 2) * ((z + p) ^ 2 - 1) = (2 * (z * √(1 - x₀ ^ 2))) ^ 2 := by
    linear_combination (-4 * z ^ 2) * hsq + (-p ^ 2 + 2 * x₀ * z + z ^ 2 + 1) * hxe
  have hKs : √((1 - (z - p) ^ 2) * ((z + p) ^ 2 - 1)) = 2 * (z * √(1 - x₀ ^ 2)) := by
    rw [hK, Real.sqrt_sq (mul_nonneg (by norm_num) (mul_nonneg hz.le hsq0))]
  rw [hk0, hk1, hs1, hs2, hrp, hsX, hKs]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hRHS : π * ((p ^ 2 * kap0 z p + kap1 z p - z * √(1 - x₀ ^ 2)) / π -
      (2 * π)⁻¹ * (kap1 z p + 2 * (p ^ 2 / 2 * (p ^ 2 + 2 * z ^ 2)) * kap0 z p -
        (1 + 5 * p ^ 2 + z ^ 2) / 4 * (2 * (z * √(1 - x₀ ^ 2))))) =
      (p ^ 2 * kap0 z p + kap1 z p - z * √(1 - x₀ ^ 2)) -
        (kap1 z p + 2 * (p ^ 2 / 2 * (p ^ 2 + 2 * z ^ 2)) * kap0 z p -
          (1 + 5 * p ^ 2 + z ^ 2) / 4 * (2 * (z * √(1 - x₀ ^ 2)))) / 2 := by
    field_simp
  have key := limbp2_alg z p x₀ (√(1 - x₀ ^ 2)) (kap0 z p) (kap1 z p) hsq hxe
  linear_combination (-1 : ℝ) * hRHS - key

/-- **Code `edx`** (`_exact.py:114`): on the limb
`(2π)⁻¹ (κ₁ + k²(k² + 2z²) κ₀ - (1 + 5k² + z²)/4 · √(f₁f₂f₃f₄)) = η₁`.

Proof plan: `unfold codeEdx maEta1 maEta2 codeKiteSq`; `2 η₂ = p²(p² + 2z²)` (`ring`);
`f₁ f₂ f₃ f₄ = (1 - (z-p)²)((z+p)² - 1) ≥ 0` (`ring`, `nlinarith`), `max_eq_left`; `ring`. -/
theorem codeEdx_eq_maEta1 {z p : ℝ} (hp : 0 < p) (h1 : |1 - p| < z) (h2 : z < 1 + p) :
    codeEdx z p = maEta1 z p := by
  have hK : codeKiteSq z p = (1 - (z - p) ^ 2) * ((z + p) ^ 2 - 1) := by
    unfold codeKiteSq; ring
  have hf1 : 0 < 1 - z + p := by linarith [abs_lt.1 h1]
  have hf2 : 0 < 1 + z - p := by linarith [abs_lt.1 h1]
  have hf3 : 0 < z + p - 1 := by linarith [abs_lt.1 h1]
  have hpos : 0 ≤ (1 - (z - p) ^ 2) * ((z + p) ^ 2 - 1) := by
    have e : (1 - (z - p) ^ 2) * ((z + p) ^ 2 - 1) =
        ((1 - z + p) * (1 + z - p)) * ((z + p - 1) * (z + p + 1)) := by ring
    rw [e]
    exact mul_nonneg (mul_nonneg hf1.le hf2.le) (mul_nonneg hf3.le (by linarith))
  unfold codeEdx maEta1 maEta2
  rw [hK, max_eq_left hpos]
  norm_num
  ring

end Pizzetti.Ext
