import Pizzetti.Ext.Defs
import Pizzetti.Exact.Derivatives
import Pizzetti.Interior.Poly
import Pizzetti.Interior.Polar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Item 8 (part 1): `P_0` is the lens area (Mandel & Agol's `λ^e`)

Paper: `/astro/papers/pizzetti_transit/paper.tex`, Sect. 2.2 "Integer values of α", lines
180–182 ("During limb crossing, `P_0` is the area of the asymmetric lens formed by two
intersecting circles"); supplement `docs/proofs/supplement.tex` line 175. Mandel & Agol (2002),
Eq. (1) (`λ^e`). Code: `src/pizzetti/_exact.py:88-115` (`limb_terms`, value `lex`), used by
`exact_point`/`exact_batch` (`_exact.py:165-234`).

The Lean `P_alpha 0 z p` is the area of `stellarDisk ∩ occulterDisk z p` (`x ^ 0 = 1`).

* `occultedRegion_split`: the radical line `Re u = x₀ = (1 + z² - p²)/(2z)` splits the
  occulted region into the part of the occulter left of `x₀` and the part of the star right
  of `x₀`.
* `volume_segment_right`, `volume_segment_left`: area of a circular segment,
  `r² arccos(s/r) - s √(r² - s²)`.
* `P_alpha_zero_limb`: on the limb `|1 - p| < z < 1 + p`,
  `P_0 = p² κ₀ + κ₁ - √((4z² - (1 + z² - p²)²)/4)` (Mandel & Agol Eq. 1).
* `P_alpha_zero_eq_pi_maLambdaE`: `P_0 = π λ^e(p, z)` for all `z ≥ 0`, `p > 0` (all four cases).
* `codeLex_eq_maLambdaE`: the code's factored form `lex` equals `λ^e` on the limb.
-/

noncomputable section

open MeasureTheory Real Set

namespace Pizzetti.Ext

/-! ### Helper lemmas (prefix `lens_`) -/

lemma lens_norm_sq_sub (c : ℝ) (u : ℂ) : ‖u - (c : ℂ)‖ ^ 2 = (u.re - c) ^ 2 + u.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  ring

lemma lens_mem_closedBall {c r : ℝ} (hr : 0 ≤ r) (u : ℂ) :
    u ∈ Metric.closedBall (c : ℂ) r ↔ (u.re - c) ^ 2 + u.im ^ 2 ≤ r ^ 2 := by
  rw [Metric.mem_closedBall, dist_eq_norm, ← lens_norm_sq_sub]
  constructor
  · intro h
    nlinarith [norm_nonneg (u - (c : ℂ))]
  · intro h
    nlinarith [norm_nonneg (u - (c : ℂ))]

/-- Vertical fibre of the disk `(x - c)² + y² ≤ r²` over `x`. -/
lemma lens_slice_vol (c r x : ℝ) :
    volume {y : ℝ | (x - c) ^ 2 + y ^ 2 ≤ r ^ 2} =
      ENNReal.ofReal (2 * Real.sqrt (r ^ 2 - (x - c) ^ 2)) := by
  by_cases h : (x - c) ^ 2 ≤ r ^ 2
  · have hq : 0 ≤ r ^ 2 - (x - c) ^ 2 := by linarith
    have hs0 := Real.sqrt_nonneg (r ^ 2 - (x - c) ^ 2)
    have hsq := Real.sq_sqrt hq
    have hset : {y : ℝ | (x - c) ^ 2 + y ^ 2 ≤ r ^ 2} =
        Icc (-Real.sqrt (r ^ 2 - (x - c) ^ 2)) (Real.sqrt (r ^ 2 - (x - c) ^ 2)) := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_Icc]
      constructor
      · intro hy
        exact abs_le.mp (Real.abs_le_sqrt (by linarith : y ^ 2 ≤ r ^ 2 - (x - c) ^ 2))
      · rintro ⟨h1, h2⟩
        nlinarith
    rw [hset, Real.volume_Icc]
    congr 1
    ring
  · have h' : r ^ 2 < (x - c) ^ 2 := not_le.mp h
    have hq : r ^ 2 - (x - c) ^ 2 ≤ 0 := by linarith
    have hset : {y : ℝ | (x - c) ^ 2 + y ^ 2 ≤ r ^ 2} = ∅ := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      nlinarith [sq_nonneg y]
    rw [hset, measure_empty, Real.sqrt_eq_zero'.mpr hq, mul_zero, ENNReal.ofReal_zero]

lemma lens_T_measurable (c r : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    MeasurableSet {p : ℝ × ℝ | (p.1 - c) ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ p.1 ∈ A} :=
  have h1 : Measurable fun p : ℝ × ℝ => (p.1 - c) ^ 2 + p.2 ^ 2 := by fun_prop
  have h2 : Measurable fun _ : ℝ × ℝ => r ^ 2 := measurable_const
  (measurableSet_le h1 h2).inter (measurable_fst hA)

/-- The disk `(x-c)² + y² ≤ r²` restricted to `x ∈ A` has area `∫_A 2 √(r² - (x-c)²)`. -/
lemma lens_region_integral (c r : ℝ) {A : Set ℝ} (hA : MeasurableSet A)
    (hAb : A ⊆ Icc (c - r) (c + r)) :
    volume.real {p : ℝ × ℝ | (p.1 - c) ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ p.1 ∈ A} =
      ∫ x in A, 2 * Real.sqrt (r ^ 2 - (x - c) ^ 2) := by
  have hcont : Continuous fun x : ℝ => 2 * Real.sqrt (r ^ 2 - (x - c) ^ 2) := by fun_prop
  have hint : IntegrableOn (fun x : ℝ => 2 * Real.sqrt (r ^ 2 - (x - c) ^ 2)) A :=
    (hcont.integrableOn_Icc).mono_set hAb
  have hnn : 0 ≤ᵐ[volume.restrict A] fun x : ℝ => 2 * Real.sqrt (r ^ 2 - (x - c) ^ 2) :=
    ae_of_all _ fun x => by positivity
  have hT := lens_T_measurable c r hA
  have hfib : ∀ x : ℝ,
      volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | (p.1 - c) ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ p.1 ∈ A}) =
        A.indicator (fun x => ENNReal.ofReal (2 * Real.sqrt (r ^ 2 - (x - c) ^ 2))) x := by
    intro x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | (p.1 - c) ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ p.1 ∈ A} =
          {y : ℝ | (x - c) ^ 2 + y ^ 2 ≤ r ^ 2} := by
        ext y
        simp [hx]
      rw [hpre, lens_slice_vol]
    · rw [Set.indicator_of_notMem hx]
      have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | (p.1 - c) ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ p.1 ∈ A} = ∅ := by
        ext y
        simp [hx]
      rw [hpre, measure_empty]
  rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_apply hT, lintegral_congr hfib,
    lintegral_indicator hA, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (integral_nonneg fun x => by positivity)]

/-- Antiderivative of `2 √(r² - (x-c)²)`: `F(x) = (x-c)√(r²-(x-c)²) + r² arcsin((x-c)/r)`. -/
lemma lens_ftc (c r a b : ℝ) (hr : 0 < r) (hab : a ≤ b) (ha : c - r ≤ a) (hb : b ≤ c + r) :
    ∫ x in a..b, 2 * Real.sqrt (r ^ 2 - (x - c) ^ 2) =
      ((b - c) * Real.sqrt (r ^ 2 - (b - c) ^ 2) + r ^ 2 * Real.arcsin ((b - c) / r)) -
        ((a - c) * Real.sqrt (r ^ 2 - (a - c) ^ 2) + r ^ 2 * Real.arcsin ((a - c) / r)) := by
  have hr' : r ≠ 0 := hr.ne'
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
  · apply Continuous.continuousOn
    fun_prop
  · intro x hx
    have hx1 : -r < x - c := by linarith [hx.1]
    have hx2 : x - c < r := by linarith [hx.2]
    have hq : 0 < r ^ 2 - (x - c) ^ 2 := by nlinarith
    have hw0 : 0 < Real.sqrt (r ^ 2 - (x - c) ^ 2) := Real.sqrt_pos.mpr hq
    have hwsq : Real.sqrt (r ^ 2 - (x - c) ^ 2) ^ 2 = r ^ 2 - (x - c) ^ 2 := Real.sq_sqrt hq.le
    set w := Real.sqrt (r ^ 2 - (x - c) ^ 2) with hw
    have hw' : w ≠ 0 := hw0.ne'
    have hu : (x - c) / r ∈ Ioo (-1 : ℝ) 1 := by
      constructor
      · rw [lt_div_iff₀ hr]; linarith
      · rw [div_lt_iff₀ hr]; linarith
    have h1 : HasDerivAt (fun y : ℝ => y - c) 1 x := (hasDerivAt_id x).sub_const c
    have h2 : HasDerivAt (fun y : ℝ => r ^ 2 - (y - c) ^ 2) (-(2 * (x - c))) x := by
      have := (h1.pow 2).const_sub (r ^ 2)
      convert this using 1
      simp
    have h3 : HasDerivAt (fun y : ℝ => Real.sqrt (r ^ 2 - (y - c) ^ 2))
        (-(2 * (x - c)) / (2 * w)) x := h2.sqrt hq.ne'
    have h4 : HasDerivAt (fun y : ℝ => (y - c) * Real.sqrt (r ^ 2 - (y - c) ^ 2))
        (1 * w + (x - c) * (-(2 * (x - c)) / (2 * w))) x := h1.mul h3
    have h5 : HasDerivAt (fun y : ℝ => Real.arcsin ((y - c) / r))
        (1 / Real.sqrt (1 - ((x - c) / r) ^ 2) * (1 / r)) x :=
      HasDerivAt.comp x (h₂ := Real.arcsin) (Real.hasDerivAt_arcsin hu.1.ne' hu.2.ne)
        (h1.div_const r)
    have hsqrt1 : Real.sqrt (1 - ((x - c) / r) ^ 2) = w / r := by
      have e : 1 - ((x - c) / r) ^ 2 = (w / r) ^ 2 := by
        rw [div_pow w r 2, hwsq]
        field_simp
      rw [e, Real.sqrt_sq (div_nonneg hw0.le hr.le)]
    have e1 : r ^ 2 * (1 / (w / r) * (1 / r)) = r ^ 2 / w := by
      field_simp
    have e2 : (x - c) * (-(2 * (x - c)) / (2 * w)) = -((x - c) ^ 2 / w) := by
      field_simp
    have e3 : r ^ 2 / w - (x - c) ^ 2 / w = w := by
      rw [← sub_div, ← hwsq, pow_two, mul_div_assoc, div_self hw', mul_one]
    have key : 2 * w = (1 * w + (x - c) * (-(2 * (x - c)) / (2 * w))) +
        r ^ 2 * (1 / Real.sqrt (1 - ((x - c) / r) ^ 2) * (1 / r)) := by
      rw [hsqrt1, e1, e2]
      linarith [e3]
    exact (h4.add (h5.const_mul (r ^ 2))).congr_deriv key.symm
  · exact (by fun_prop : Continuous fun x : ℝ =>
      2 * Real.sqrt (r ^ 2 - (x - c) ^ 2)).intervalIntegrable _ _

/-! ### Mandel–Agol lens area: radical-line splitting -/

/-- The radical line splits the occulted region (valid for `0 ≤ p`). -/
lemma lens_occ_split {z p : ℝ} (hz : 0 < z) (hp : 0 ≤ p) :
    occultedRegion z p =
      (occulterDisk z p ∩ {u : ℂ | u.re ≤ (1 + z ^ 2 - p ^ 2) / (2 * z)}) ∪
        (stellarDisk ∩ {u : ℂ | (1 + z ^ 2 - p ^ 2) / (2 * z) < u.re}) := by
  ext u
  have hA : ‖u‖ ^ 2 = u.re * u.re + u.im * u.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hB : ‖u - (z : ℂ)‖ ^ 2 = (u.re - z) * (u.re - z) + u.im * u.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  have hx : 2 * z * ((1 + z ^ 2 - p ^ 2) / (2 * z)) = 1 + z ^ 2 - p ^ 2 := by
    field_simp
  have key : 2 * z * (u.re - (1 + z ^ 2 - p ^ 2) / (2 * z)) =
      (‖u‖ ^ 2 - 1) - (‖u - (z : ℂ)‖ ^ 2 - p ^ 2) := by
    rw [hA, hB, mul_sub, hx]
    ring
  have hS : u ∈ stellarDisk ↔ ‖u‖ ≤ 1 := by
    simp [stellarDisk]
  have hO : u ∈ occulterDisk z p ↔ ‖u - (z : ℂ)‖ ≤ p := by
    simp [occulterDisk, dist_eq_norm]
  simp only [occultedRegion, Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq, hS, hO]
  have ha0 := norm_nonneg u
  have hb0 := norm_nonneg (u - (z : ℂ))
  constructor
  · rintro ⟨ha, hb⟩
    by_cases hxx : u.re ≤ (1 + z ^ 2 - p ^ 2) / (2 * z)
    · exact Or.inl ⟨hb, hxx⟩
    · exact Or.inr ⟨ha, not_le.mp hxx⟩
  · rintro (⟨hb, hxx⟩ | ⟨ha, hxx⟩)
    · have hb2 : ‖u - (z : ℂ)‖ ^ 2 ≤ p ^ 2 := by nlinarith
      have hxz : 2 * z * (u.re - (1 + z ^ 2 - p ^ 2) / (2 * z)) ≤ 0 := by
        nlinarith [mul_nonneg hz.le (sub_nonneg.mpr hxx)]
      have ha2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith
      exact ⟨by nlinarith, hb⟩
    · have hxz : 0 < 2 * z * (u.re - (1 + z ^ 2 - p ^ 2) / (2 * z)) := by
        apply mul_pos (by positivity)
        linarith
      have ha2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith
      have hb2 : ‖u - (z : ℂ)‖ ^ 2 < p ^ 2 := by nlinarith
      exact ⟨ha, by nlinarith⟩

/-- Area of the circular segment of the disk `|u - c| ≤ r` to the right of `Re u = c + s`.

Proof plan: transport to `ℝ × ℝ` with `Complex.volume_preserving_equiv_real_prod`
(`MeasurePreserving.measureReal_preimage`); the set is `regionBetween (-Y) Y (Ioc (c+s) (c+r))`
up to a null set, `Y x = √(r² - (x - c)²)`; `volume_regionBetween_eq_integral` (root namespace)
gives `∫_{c+s}^{c+r} 2 √(r² - (x - c)²) dx`; antiderivative
`(x - c) √(r² - (x-c)²) + r² arcsin((x - c)/r)` via
`intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le` (continuity on `[s, r]`, derivative
on `(s, r)`: `Real.hasDerivAt_arcsin`, `Real.hasDerivAt_sqrt`), and
`Real.arccos_eq_pi_div_two_sub_arcsin`. -/
theorem volume_segment_right (c : ℝ) {r s : ℝ} (hr : 0 < r) (hs : |s| ≤ r) :
    volume.real {u : ℂ | u ∈ Metric.closedBall (c : ℂ) r ∧ c + s < u.re} =
      r ^ 2 * Real.arccos (s / r) - s * Real.sqrt (r ^ 2 - s ^ 2) := by
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  have hset : {u : ℂ | u ∈ Metric.closedBall (c : ℂ) r ∧ c + s < u.re} =
      Complex.measurableEquivRealProd ⁻¹'
        {p : ℝ × ℝ | (p.1 - c) ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ p.1 ∈ Ioc (c + s) (c + r)} := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Complex.measurableEquivRealProd_apply,
      Set.mem_Ioc]
    rw [lens_mem_closedBall hr.le]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2, by nlinarith [sq_nonneg u.im]⟩
    · rintro ⟨h1, h2, _⟩
      exact ⟨h1, h2⟩
  have hAb : Ioc (c + s) (c + r) ⊆ Icc (c - r) (c + r) := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have hT := lens_T_measurable c r (measurableSet_Ioc (a := c + s) (b := c + r))
  rw [hset, measureReal_def, Complex.volume_preserving_equiv_real_prod.measure_preimage
    hT.nullMeasurableSet, ← measureReal_def]
  rw [lens_region_integral c r measurableSet_Ioc hAb,
    ← intervalIntegral.integral_of_le (by linarith : c + s ≤ c + r),
    lens_ftc c r (c + s) (c + r) hr (by linarith) (by linarith) le_rfl]
  have e1 : c + r - c = r := by ring
  have e2 : c + s - c = s := by ring
  rw [e1, e2, sub_self, Real.sqrt_zero, mul_zero, zero_add, div_self hr.ne', Real.arcsin_one,
    Real.arccos_eq_pi_div_two_sub_arcsin]
  ring

/-- Area of the segment to the left of `Re u = c - s` (mirror image of
`volume_segment_right`).

Proof plan: the reflection `u ↦ 2c - conj u` (an isometry of `ℂ` preserving `volume`,
`LinearIsometryEquiv.measurePreserving` composed with a translation,
`measure_preimage_add`) maps it onto the right segment up to the null line `Re u = c + s`
(`MeasureTheory.measure_union_null`, `Complex.volume` of a line is `0`: `Real.volume_singleton`
after `Complex.volume_preserving_equiv_real_prod`); or redo the proof of
`volume_segment_right` with `Ico`. -/
theorem volume_segment_left (c : ℝ) {r s : ℝ} (hr : 0 < r) (hs : |s| ≤ r) :
    volume.real {u : ℂ | u ∈ Metric.closedBall (c : ℂ) r ∧ u.re ≤ c - s} =
      r ^ 2 * Real.arccos (s / r) - s * Real.sqrt (r ^ 2 - s ^ 2) := by
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  have hset : {u : ℂ | u ∈ Metric.closedBall (c : ℂ) r ∧ u.re ≤ c - s} =
      Complex.measurableEquivRealProd ⁻¹'
        {p : ℝ × ℝ | (p.1 - c) ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ p.1 ∈ Icc (c - r) (c - s)} := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Complex.measurableEquivRealProd_apply,
      Set.mem_Icc]
    rw [lens_mem_closedBall hr.le]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by nlinarith [sq_nonneg u.im], h2⟩
    · rintro ⟨h1, _, h2⟩
      exact ⟨h1, h2⟩
  have hAb : Icc (c - r) (c - s) ⊆ Icc (c - r) (c + r) := Icc_subset_Icc le_rfl (by linarith)
  have hT := lens_T_measurable c r (measurableSet_Icc (a := c - r) (b := c - s))
  rw [hset, measureReal_def, Complex.volume_preserving_equiv_real_prod.measure_preimage
    hT.nullMeasurableSet, ← measureReal_def]
  rw [lens_region_integral c r measurableSet_Icc hAb, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : c - r ≤ c - s),
    lens_ftc c r (c - r) (c - s) hr (by linarith) le_rfl (by linarith)]
  have e1 : c - s - c = -s := by ring
  have e2 : c - r - c = -r := by ring
  rw [e1, e2]
  simp only [neg_sq, neg_div, Real.arcsin_neg, sub_self, Real.sqrt_zero, mul_zero, zero_add,
    div_self hr.ne', Real.arcsin_one, Real.arccos_eq_pi_div_two_sub_arcsin]
  ring

/-- Area of the lens equals the occulted-region volume. -/
theorem P_alpha_zero_eq_volume (z p : ℝ) :
    P_alpha 0 z p = volume.real (occultedRegion z p) := by
  simp [P_alpha, MeasureTheory.setIntegral_const, measureReal_def]

/-- Interior: `P_0 = π p²` (`λ^e = p²` for `z ≤ 1 - p`).

Proof plan: `P_alpha_zero_eq_volume`, `Pizzetti.Exact.occultedRegion_eq_occulterDisk h`,
`Pizzetti.Interior.volume_real_occulterDisk z hp.le`. -/
theorem P_alpha_zero_interior {z p : ℝ} (hp : 0 < p) (h : |z| + p ≤ 1) :
    P_alpha 0 z p = π * p ^ 2 := by
  rw [P_alpha_zero_eq_volume, Pizzetti.Exact.occultedRegion_eq_occulterDisk h,
    Pizzetti.Interior.volume_real_occulterDisk z hp.le]

/-- The radical line splits the lens: for `z > 0`, with `x₀ = (1 + z² - p²)/(2z)`,
`star ∩ occulter = (occulter ∩ {Re u ≤ x₀}) ∪ (star ∩ {x₀ < Re u})`.

Proof plan: `ext u`; write `‖u‖² = u.re² + u.im²` (`Complex.sq_norm`, `Complex.normSq_apply`)
and `‖u - z‖² = (u.re - z)² + u.im²`; the identity `‖u‖² - 1 - (‖u - z‖² - p²) =
2 z (u.re - x₀)` shows: left of the line, occulter ⊆ star; right of it, star ⊆ occulter
(`Metric.mem_closedBall`, `dist_eq_norm`, `sq_le_sq'`/`pow_le_pow_left₀`, `nlinarith`).

NOTE (audit 2026-12-24): as frozen this statement is FALSE for `p < 0` (then `closedBall z p`
is empty while the right-hand side is not; counterexample `z = 1`, `p = -1`, `u = 9/10`).
The true statement needs `(hp : 0 ≤ p)`; with it the proof is `lens_occ_split hz hp`. -/
theorem occultedRegion_split {z p : ℝ} (hz : 0 < z) (hp : 0 ≤ p) :
    occultedRegion z p =
      (occulterDisk z p ∩ {u : ℂ | u.re ≤ (1 + z ^ 2 - p ^ 2) / (2 * z)}) ∪
        (stellarDisk ∩ {u : ℂ | (1 + z ^ 2 - p ^ 2) / (2 * z) < u.re}) := by
  exact lens_occ_split hz hp

/-- Lens area on the closed limb `|1 - p| ≤ z ≤ 1 + p`, `z > 0` (covers `z = 1 + p`, where the
region degenerates to a point and both sides vanish). Proof: radical-line split, two segment
areas, and the algebraic identity `d √(p² - d²) + x₀ √(1 - x₀²) = √(4z² - (1+z²-p²)²)/2`
with `d + x₀ = z`. -/
lemma lens_limb_closed {z p : ℝ} (hp : 0 < p) (hz : 0 < z) (h1 : |1 - p| ≤ z) (h2 : z ≤ 1 + p) :
    P_alpha 0 z p = p ^ 2 * kap0 z p + kap1 z p -
      Real.sqrt ((4 * z ^ 2 - (1 + z ^ 2 - p ^ 2) ^ 2) / 4) := by
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, x₀ = (1 + z ^ 2 - p ^ 2) / (2 * z) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (z ^ 2 + p ^ 2 - 1) / (2 * z) := ⟨_, rfl⟩
  have hdx : d + x₀ = z := by
    rw [hd, hx₀]
    field_simp
    ring
  have hd_abs : |d| ≤ p := by
    rw [abs_le, hd]
    constructor
    · rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ z + p - 1) (by linarith : (0:ℝ) ≤ z + p + 1)]
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - (z - p)) (by linarith : (0:ℝ) ≤ 1 + (z - p))]
  have hx_abs : |x₀| ≤ 1 := by
    rw [abs_le, hx₀]
    constructor
    · rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ z + 1 - p) (by linarith : (0:ℝ) ≤ z + 1 + p)]
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ p - z + 1) (by linarith : (0:ℝ) ≤ p + z - 1)]
  rw [P_alpha_zero_eq_volume, lens_occ_split hz hp.le, ← hx₀]
  have hdisj : Disjoint (occulterDisk z p ∩ {u : ℂ | u.re ≤ x₀})
      (stellarDisk ∩ {u : ℂ | x₀ < u.re}) :=
    Set.disjoint_left.mpr fun u h1 h2 =>
      not_le.mpr (show x₀ < u.re from h2.2) (show u.re ≤ x₀ from h1.2)
  have hS : MeasurableSet stellarDisk := measurableSet_closedBall
  have hmeas : MeasurableSet (stellarDisk ∩ {u : ℂ | x₀ < u.re}) :=
    hS.inter (measurableSet_lt measurable_const Complex.measurable_re)
  have hfin1 : volume (occulterDisk z p ∩ {u : ℂ | u.re ≤ x₀}) ≠ ⊤ :=
    ne_top_of_le_ne_top (Pizzetti.Interior.volume_occulterDisk_lt_top z p).ne
      (measure_mono Set.inter_subset_left)
  have hfin2 : volume (stellarDisk ∩ {u : ℂ | x₀ < u.re}) ≠ ⊤ := by
    have := Pizzetti.Interior.volume_occulterDisk_lt_top 0 1
    rw [← Pizzetti.Interior.stellarDisk_eq_occulterDisk] at this
    exact ne_top_of_le_ne_top this.ne (measure_mono Set.inter_subset_left)
  rw [measureReal_union hdisj hmeas hfin1 hfin2]
  have e1 : occulterDisk z p ∩ {u : ℂ | u.re ≤ x₀} =
      {u : ℂ | u ∈ Metric.closedBall (z : ℂ) p ∧ u.re ≤ z - d} := by
    rw [show z - d = x₀ by linarith]
    ext u
    simp [occulterDisk]
  have e2 : stellarDisk ∩ {u : ℂ | x₀ < u.re} =
      {u : ℂ | u ∈ Metric.closedBall ((0 : ℝ) : ℂ) 1 ∧ (0 : ℝ) + x₀ < u.re} := by
    ext u
    simp [stellarDisk]
  rw [e1, e2, volume_segment_left z hp hd_abs, volume_segment_right 0 one_pos hx_abs]
  simp only [one_pow, div_one, one_mul]
  have hA1 : Real.arccos (d / p) = kap0 z p := by
    unfold kap0
    congr 1
    rw [hd]
    field_simp
    ring
  have hA2 : Real.arccos x₀ = kap1 z p := by
    unfold kap1
    congr 1
    rw [hx₀]
    ring
  have hA3 : Real.sqrt (p ^ 2 - d ^ 2) =
      Real.sqrt (4 * z ^ 2 - (1 + z ^ 2 - p ^ 2) ^ 2) / (2 * z) := by
    have h' : p ^ 2 - d ^ 2 = (4 * z ^ 2 - (1 + z ^ 2 - p ^ 2) ^ 2) / (2 * z) ^ 2 := by
      rw [hd]
      field_simp
      ring
    rw [h', Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
  have hA4 : Real.sqrt (1 - x₀ ^ 2) =
      Real.sqrt (4 * z ^ 2 - (1 + z ^ 2 - p ^ 2) ^ 2) / (2 * z) := by
    have h' : 1 - x₀ ^ 2 = (4 * z ^ 2 - (1 + z ^ 2 - p ^ 2) ^ 2) / (2 * z) ^ 2 := by
      rw [hx₀]
      field_simp
      ring
    rw [h', Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
  have hA5 : Real.sqrt ((4 * z ^ 2 - (1 + z ^ 2 - p ^ 2) ^ 2) / 4) =
      Real.sqrt (4 * z ^ 2 - (1 + z ^ 2 - p ^ 2) ^ 2) / 2 := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), h4]
  have hsum : d * (Real.sqrt (4 * z ^ 2 - (1 + z ^ 2 - p ^ 2) ^ 2) / (2 * z)) +
      x₀ * (Real.sqrt (4 * z ^ 2 - (1 + z ^ 2 - p ^ 2) ^ 2) / (2 * z)) =
      Real.sqrt (4 * z ^ 2 - (1 + z ^ 2 - p ^ 2) ^ 2) / 2 := by
    rw [← add_mul, hdx]
    field_simp
  rw [hA1, hA2, hA3, hA4, hA5]
  linear_combination -hsum

/-- **Lens area** (Mandel & Agol 2002, Eq. 1, case `|1 - p| < z ≤ 1 + p`; paper line 182):
on the limb `P_0 = p² κ₀ + κ₁ - √((4z² - (1 + z² - p²)²)/4)`. Includes `z ≤ p` (`p > 1/2`) and
`p > 1`.

Proof plan: `lens_limb_closed` (the strict inequalities imply the closed ones). -/
theorem P_alpha_zero_limb {z p : ℝ} (hp : 0 < p) (h1 : |1 - p| < z) (h2 : z < 1 + p) :
    P_alpha 0 z p = p ^ 2 * kap0 z p + kap1 z p -
      Real.sqrt ((4 * z ^ 2 - (1 + z ^ 2 - p ^ 2) ^ 2) / 4) := by
  exact lens_limb_closed hp (lt_of_le_of_lt (abs_nonneg _) h1) h1.le h2.le

/-- **`P_0 = π λ^e`** (Mandel & Agol 2002, Eq. 1) in all four cases, `z ≥ 0`, `p > 0`.

Proof plan: `unfold maLambdaE`, `split_ifs`.
(i) `1 + p < z`: the disks are disjoint (`Metric.closedBall_disjoint_closedBall`,
`dist` of centres `= z > 1 + p`), so `occultedRegion = ∅`.
(ii) `|1 - p| < z ≤ 1 + p`: `P_alpha_zero_limb` for `z < 1 + p`; at `z = 1 + p` both sides
are `0` (the region is the single point `1`: `measure_singleton`-type argument, or
`volume_segment_*` with `s = r`), and `κ₀ = κ₁ = 0`, the root vanishes.
(iii) `z ≤ 1 - p`: `P_alpha_zero_interior` (`|z| = z`).
(iv) otherwise `z ≤ p - 1`: the star lies in the occulter, area `π`
(`Set.inter_eq_left`, `Pizzetti.Interior.stellarDisk_eq_occulterDisk`,
`Pizzetti.Interior.volume_real_occulterDisk 0 zero_le_one`), `field_simp`. -/
theorem P_alpha_zero_eq_pi_maLambdaE {z p : ℝ} (hp : 0 < p) (hz : 0 ≤ z) :
    P_alpha 0 z p = π * maLambdaE z p := by
  unfold maLambdaE
  split_ifs with h0 h1 h2
  · have hE : occultedRegion z p = ∅ := by
      ext u
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hu1, hu2⟩
      have hn1 : ‖u‖ ≤ 1 := by simpa [stellarDisk] using hu1
      have hn2 : ‖u - (z : ℂ)‖ ≤ p := by simpa [occulterDisk, dist_eq_norm] using hu2
      have h3 := norm_sub_le u (u - (z : ℂ))
      rw [sub_sub_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz] at h3
      linarith
    rw [P_alpha_zero_eq_volume, hE]
    simp
  · rw [lens_limb_closed hp (lt_of_le_of_lt (abs_nonneg _) h1) h1.le (not_lt.mp h0)]
    field_simp
  · rw [P_alpha_zero_interior (z := z) hp (by rw [abs_of_nonneg hz]; linarith)]
  · have hzp : z ≤ p - 1 := by
      have h1' := not_lt.mp h1
      have h2' := not_le.mp h2
      rcases abs_cases (1 - p) with ⟨habs, _⟩ | ⟨habs, _⟩
      · rw [habs] at h1'
        linarith
      · rw [habs] at h1'
        linarith
    have hE : occultedRegion z p = stellarDisk := by
      unfold occultedRegion
      apply Set.inter_eq_left.mpr
      intro u hu
      have hn : ‖u‖ ≤ 1 := by simpa [stellarDisk] using hu
      simp only [occulterDisk, Metric.mem_closedBall, dist_eq_norm]
      have h3 := norm_sub_le u (z : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz] at h3
      linarith
    rw [P_alpha_zero_eq_volume, hE, Pizzetti.Interior.stellarDisk_eq_occulterDisk,
      Pizzetti.Interior.volume_real_occulterDisk 0 zero_le_one]
    simp

/-- **Code `lex`** (`_exact.py:88-115`): on the limb the factored form
`(k² κ₀ + κ₁ - ½ √(f₁ f₂ f₃ f₄))/π` equals `λ^e`.

Proof plan: `unfold codeLex maLambdaE codeKiteSq`; the `if`s reduce by `h1`, `h2`
(`if_neg`, `if_pos`); `f₁ f₂ f₃ f₄ = 4z² - (1 + z² - p²)² ≥ 0` (`ring`, `nlinarith` from the
limb inequalities), `max_eq_left`; `½ √X = √(X/4)` (`Real.sqrt_div'`, `Real.sqrt_eq_iff`,
`norm_num`); `ring`. -/
theorem codeLex_eq_maLambdaE {z p : ℝ} (hp : 0 < p) (h1 : |1 - p| < z) (h2 : z < 1 + p) :
    codeLex z p = maLambdaE z p := by
  have hk : codeKiteSq z p = 4 * z ^ 2 - (1 + z ^ 2 - p ^ 2) ^ 2 := by
    unfold codeKiteSq
    ring
  have hnn : 0 ≤ codeKiteSq z p := by
    obtain ⟨h1a, h1b⟩ := abs_lt.mp h1
    unfold codeKiteSq
    refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_ <;> linarith
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hsq : Real.sqrt (max (codeKiteSq z p) 0) =
      2 * Real.sqrt ((4 * z ^ 2 - (1 + z ^ 2 - p ^ 2) ^ 2) / 4) := by
    rw [max_eq_left hnn, hk, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), h4]
    ring
  unfold codeLex
  rw [maLambdaE, if_neg (not_lt.mpr h2.le), if_pos h1, hsq]
  norm_num
  ring

end Pizzetti.Ext
