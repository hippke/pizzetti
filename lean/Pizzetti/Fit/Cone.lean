import Mathlib
import Pizzetti.Fit.Defs

/-!
# The Bernstein cone of the quadratic law and the endpoint criterion (audit items 11, 15b)

Fit paper `/astro/papers/pizzetti_fit/paper.tex`:
* Sect. 3.2 (`sec:cone`), lines 227-257: Bernstein basis properties (lines 238-240),
  Eq. (`bern`) (lines 243-246), Eq. (`slope`) (lines 251-254), the equivalence
  "physical ⟺ `0 ≤ c_0 ≤ c_1 ≤ c_2`", Eq. (`cone`) (line 257), Kipping's triangle (lines 262-264).
* Sect. 3.6.1 (endpoint criterion), lines 459-473, Eq. (`endpoint`) (line 469).
* Sect. 3.6.2: square-root law (lines 489-496), logarithmic law (lines 497-500): for the log law
  `dI/dμ → ±∞` at `μ = 0`, so the criterion is stated in limit form (slopes on `(0,1]`).
* Sect. 3.6.3 (`sec:nonlinear`), lines 518-526 (item 15, inner cone): ordered degree-`N`
  Bernstein coefficients give a positive, monotone profile, and the inner cones are nested in `N`
  (degree elevation).

Physicality (paper lines 207-209): (A) `I > 0` on `[0,1]` and (B) `dI/dμ ≥ 0`. The paper uses the
closed cone `𝒞` (its interior/closure); we state both the closed form (`I ≥ 0`) and the strict
form (`I > 0` ⟺ `c_0 > 0`).
-/

noncomputable section

open Real Set Polynomial

namespace Pizzetti.Fit

/-- Helper: `bernI` written as `c_0 + (c_1 - c_0) B_1 + (c_2 - c_0) μ²` with `B_1 = 2μ(1-μ)`. -/
theorem cone_bernI_eq (c0 c1 c2 μ : ℝ) :
    bernI c0 c1 c2 μ = c0 + (c1 - c0) * (2 * μ * (1 - μ)) + (c2 - c0) * μ ^ 2 := by
  unfold bernI
  ring

/-! ### Basis properties and Eq. (bern) -/

/-- `bernI` is the Bernstein combination of `bernBasis`. -/
theorem bernI_eq_sum (c0 c1 c2 μ : ℝ) :
    bernI c0 c1 c2 μ = c0 * bernBasis 0 μ + c1 * bernBasis 1 μ + c2 * bernBasis 2 μ := by
  simp [bernI, bernBasis] <;> ring

/-- Property (ii) (line 239): the basis sums to one. Proof plan: `simp [bernBasis]; ring`. -/
theorem bernBasis_sum (μ : ℝ) : ∑ k : Fin 3, bernBasis k μ = 1 := by
  simp [Fin.sum_univ_three, bernBasis] <;> ring

/-- Property (i) (line 239): non-negative on `[0,1]`. Proof plan: `fin_cases k`, `simp [bernBasis]`,
`positivity`/`mul_nonneg` with `1 - μ ≥ 0`. -/
theorem bernBasis_nonneg (k : Fin 3) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) : 0 ≤ bernBasis k μ := by
  fin_cases k
  · show 0 ≤ (1 - μ) ^ 2
    exact sq_nonneg _
  · show 0 ≤ 2 * μ * (1 - μ)
    exact mul_nonneg (mul_nonneg (by norm_num) hμ.1) (sub_nonneg.2 hμ.2)
  · show 0 ≤ μ ^ 2
    exact sq_nonneg _

/-- Property (iv) (line 240): each basis polynomial integrates to `1/3` over `[0,1]`.
Proof plan: `fin_cases k`, `simp [bernBasis]`, expand, `integral_pow`, `integral_id`,
`intervalIntegral.integral_add/sub/const_mul`; `norm_num`. -/
theorem integral_bernBasis (k : Fin 3) : ∫ μ in (0 : ℝ)..1, bernBasis k μ = 1 / 3 := by
  fin_cases k
  · show ∫ μ in (0:ℝ)..1, (1 - μ) ^ 2 = 1 / 3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => -(1 - x) ^ 3 / 3)]
    · norm_num
    · intro x _
      have h := (((hasDerivAt_id' x).const_sub 1).pow 3).neg.div_const 3
      convert h using 1
      norm_num <;> ring
    · exact (by fun_prop : Continuous fun μ : ℝ => (1 - μ) ^ 2).intervalIntegrable _ _
  · show ∫ μ in (0:ℝ)..1, 2 * μ * (1 - μ) = 1 / 3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => x ^ 2 - 2 / 3 * x ^ 3)]
    · norm_num
    · intro x _
      have h := (hasDerivAt_pow 2 x).sub ((hasDerivAt_pow 3 x).const_mul (2 / 3))
      convert h using 1
      norm_num <;> ring
    · exact (by fun_prop : Continuous fun μ : ℝ => 2 * μ * (1 - μ)).intervalIntegrable _ _
  · show ∫ μ in (0:ℝ)..1, μ ^ 2 = 1 / 3
    rw [integral_pow]
    norm_num

/-- Eq. (`bern`) (lines 243-246): with `c_0 = I(1)(1-u_1-u_2)`, `c_1 = I(1)(1-u_1/2)`,
`c_2 = I(1)` the Bernstein form is `I(1)·[1 - u_1(1-μ) - u_2(1-μ)²]` (Eq. `quad`, line 205).
Proof plan: `unfold bernI; ring`. -/
theorem bernI_quadratic (I1 u1 u2 μ : ℝ) :
    bernI (I1 * (1 - u1 - u2)) (I1 * (1 - u1 / 2)) I1 μ =
      I1 * (1 - u1 * (1 - μ) - u2 * (1 - μ) ^ 2) := by
  unfold bernI
  ring

/-- Eq. (`slope`) (lines 251-254): `dI/dμ = 2(c_1 - c_0)(1-μ) + 2(c_2 - c_1)μ`.
Proof plan: `unfold bernI`; build with `HasDerivAt.add/mul/pow/const_mul` from `hasDerivAt_id`,
then `convert ... using 1; ring`. -/
theorem hasDerivAt_bernI (c0 c1 c2 μ : ℝ) :
    HasDerivAt (bernI c0 c1 c2) (2 * (c1 - c0) * (1 - μ) + 2 * (c2 - c1) * μ) μ := by
  show HasDerivAt (fun x : ℝ => c0 * (1 - x) ^ 2 + c1 * (2 * x * (1 - x)) + c2 * x ^ 2) _ μ
  have h1 := (((hasDerivAt_id' μ).const_sub 1).pow 2).const_mul c0
  have h2 := (((hasDerivAt_id' μ).const_mul 2).mul ((hasDerivAt_id' μ).const_sub 1)).const_mul c1
  have h3 := ((hasDerivAt_id' μ).pow 2).const_mul c2
  have h := (h1.add h2).add h3
  convert h using 1
  norm_num
  ring

/-! ### Physical ⟺ cone (Eq. cone) -/

/-- Eq. (`cone`), closed form (lines 255-257): non-negative and non-decreasing on `[0,1]` iff
`0 ≤ c_0 ≤ c_1 ≤ c_2`.
Proof plan: rewrite `deriv` with `(hasDerivAt_bernI ..).deriv`. (→) evaluate at `μ = 0`
(`bernI .. 0 = c0`, slope `2(c1-c0)`) and `μ = 1` (slope `2(c2-c1)`). (←) the slope is a convex
combination of non-negative numbers; `bernI` is a sum of non-negative terms (`bernBasis_nonneg`). -/
theorem physical_iff_cone (c0 c1 c2 : ℝ) :
    ((∀ μ ∈ Icc (0 : ℝ) 1, 0 ≤ bernI c0 c1 c2 μ) ∧
      (∀ μ ∈ Icc (0 : ℝ) 1, 0 ≤ deriv (bernI c0 c1 c2) μ)) ↔
      (0 ≤ c0 ∧ c0 ≤ c1 ∧ c1 ≤ c2) := by
  constructor
  · rintro ⟨hI, hd⟩
    have h0 := hI 0 ⟨le_rfl, zero_le_one⟩
    have hd0 := hd 0 ⟨le_rfl, zero_le_one⟩
    have hd1 := hd 1 ⟨zero_le_one, le_rfl⟩
    rw [(hasDerivAt_bernI c0 c1 c2 0).deriv] at hd0
    rw [(hasDerivAt_bernI c0 c1 c2 1).deriv] at hd1
    have hb0 : bernI c0 c1 c2 0 = c0 := by simp [bernI]
    rw [hb0] at h0
    refine ⟨h0, ?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h1, h2⟩
    constructor
    · intro μ hμ
      have e := cone_bernI_eq c0 c1 c2 μ
      have hA := mul_nonneg (sub_nonneg.2 h1)
        (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hμ.1) (sub_nonneg.2 hμ.2))
      have hB := mul_nonneg (sub_nonneg.2 (h1.trans h2)) (sq_nonneg μ)
      linarith
    · intro μ hμ
      rw [(hasDerivAt_bernI c0 c1 c2 μ).deriv]
      have hA := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hμ.2)
      have hB := mul_nonneg (sub_nonneg.2 h2) hμ.1
      linarith

/-- Strict form (conditions (A), (B) of lines 207-209 with `I > 0`): iff `0 < c_0 ≤ c_1 ≤ c_2`.
Proof plan: as `physical_iff_cone`; for (←) `bernI ≥ c0·((1-μ)² + 2μ(1-μ) + μ²) = c0 > 0` using
`c0 ≤ c1 ≤ c2` and `bernBasis_nonneg`, `bernBasis_sum`. -/
theorem physical_strict_iff (c0 c1 c2 : ℝ) :
    ((∀ μ ∈ Icc (0 : ℝ) 1, 0 < bernI c0 c1 c2 μ) ∧
      (∀ μ ∈ Icc (0 : ℝ) 1, 0 ≤ deriv (bernI c0 c1 c2) μ)) ↔
      (0 < c0 ∧ c0 ≤ c1 ∧ c1 ≤ c2) := by
  constructor
  · rintro ⟨hI, hd⟩
    have h0 := hI 0 ⟨le_rfl, zero_le_one⟩
    have hd0 := hd 0 ⟨le_rfl, zero_le_one⟩
    have hd1 := hd 1 ⟨zero_le_one, le_rfl⟩
    rw [(hasDerivAt_bernI c0 c1 c2 0).deriv] at hd0
    rw [(hasDerivAt_bernI c0 c1 c2 1).deriv] at hd1
    have hb0 : bernI c0 c1 c2 0 = c0 := by simp [bernI]
    rw [hb0] at h0
    refine ⟨h0, ?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h1, h2⟩
    constructor
    · intro μ hμ
      have e := cone_bernI_eq c0 c1 c2 μ
      have hA := mul_nonneg (sub_nonneg.2 h1)
        (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hμ.1) (sub_nonneg.2 hμ.2))
      have hB := mul_nonneg (sub_nonneg.2 (h1.trans h2)) (sq_nonneg μ)
      linarith
    · intro μ hμ
      rw [(hasDerivAt_bernI c0 c1 c2 μ).deriv]
      have hA := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hμ.2)
      have hB := mul_nonneg (sub_nonneg.2 h2) hμ.1
      linarith

/-- Kipping's triangle (lines 210-213, 262-264): for `I(1) > 0`, the cone ordering of the
coefficients of Eq. (`bern`) is `u_1 + u_2 ≤ 1`, `u_1 + 2u_2 ≥ 0`, `u_1 ≥ 0`.
Proof plan: three linear equivalences after dividing by `I1 > 0` (`mul_le_mul_left`, `nlinarith`).
-/
theorem cone_iff_kipping (I1 u1 u2 : ℝ) (hI : 0 < I1) :
    (0 ≤ I1 * (1 - u1 - u2) ∧ I1 * (1 - u1 - u2) ≤ I1 * (1 - u1 / 2) ∧ I1 * (1 - u1 / 2) ≤ I1) ↔
      (u1 + u2 ≤ 1 ∧ 0 ≤ u1 + 2 * u2 ∧ 0 ≤ u1) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · have := (mul_nonneg_iff_of_pos_left hI).1 h1
      linarith
    · have := le_of_mul_le_mul_left h2 hI
      linarith
    · by_contra hc
      push_neg at hc
      nlinarith [mul_pos hI (neg_pos.2 hc)]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨mul_nonneg hI.le (by linarith), mul_le_mul_of_nonneg_left (by linarith) hI.le, ?_⟩
    have := mul_le_mul_of_nonneg_left (show 1 - u1 / 2 ≤ 1 by linarith) hI.le
    linarith

/-- `𝒞` is a convex cone (lines 258-260): closed under addition and non-negative scaling.
Proof plan: unfold `cone`; `PiLp.add_apply`, `PiLp.smul_apply`; `linarith`,
`mul_le_mul_of_nonneg_left`. -/
theorem cone_add_smul {c d : EuclideanSpace ℝ (Fin 3)} (hc : c ∈ cone) (hd : d ∈ cone)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : s • c + t • d ∈ cone := by
  simp only [cone, Set.mem_setOf_eq] at hc hd ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  obtain ⟨hc0, hc1, hc2⟩ := hc
  obtain ⟨hd0, hd1, hd2⟩ := hd
  exact ⟨add_nonneg (mul_nonneg hs hc0) (mul_nonneg ht hd0),
    add_le_add (mul_le_mul_of_nonneg_left hc1 hs) (mul_le_mul_of_nonneg_left hd1 ht),
    add_le_add (mul_le_mul_of_nonneg_left hc2 hs) (mul_le_mul_of_nonneg_left hd2 ht)⟩

/-! ### Endpoint criterion (Sect. 3.6.1, Eq. endpoint) -/

/-- Eq. (`endpoint`) (lines 463-470): if the slope `I'` is monotone (in either direction) on
`[0,1]`, then `I ≥ 0` and `I' ≥ 0` on `[0,1]` iff `I(0) ≥ 0`, `I'(0) ≥ 0`, `I'(1) ≥ 0`.
Proof plan: (→) evaluate. (←) a monotone or antitone `I'` lies above `min (I' 0) (I' 1)` on
`[0,1]`; then `monotoneOn_of_hasDerivWithinAt_nonneg` (convex `Icc`,
`HasDerivWithinAt.continuousOn`,
interior `Ioo` via `interior_Icc`) gives `I 0 ≤ I s`. -/
theorem endpoint_criterion {I I' : ℝ → ℝ}
    (hI : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt I (I' s) (Icc 0 1) s)
    (hmono : MonotoneOn I' (Icc 0 1) ∨ AntitoneOn I' (Icc 0 1)) :
    ((∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ I s) ∧ (∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ I' s)) ↔
      (0 ≤ I 0 ∧ 0 ≤ I' 0 ∧ 0 ≤ I' 1) := by
  constructor
  · rintro ⟨hI0, hI'0⟩
    exact ⟨hI0 0 ⟨le_rfl, zero_le_one⟩, hI'0 0 ⟨le_rfl, zero_le_one⟩,
      hI'0 1 ⟨zero_le_one, le_rfl⟩⟩
  · rintro ⟨h0, h0', h1'⟩
    have hpos : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ I' s := by
      intro s hs
      rcases hmono with hm | ha
      · exact h0'.trans (hm ⟨le_rfl, zero_le_one⟩ hs hs.1)
      · exact h1'.trans (ha hs ⟨zero_le_one, le_rfl⟩ hs.2)
    refine ⟨?_, hpos⟩
    have hderiv : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt I (I' s) s := by
      intro s hs
      exact (hI s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hmon : MonotoneOn I (Icc 0 1) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) (f' := I')
      · intro s hs
        exact (hI s hs).continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        exact (hderiv s hs).hasDerivWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        exact hpos s ⟨hs.1.le, hs.2.le⟩
    intro s hs
    exact h0.trans (hmon ⟨le_rfl, zero_le_one⟩ hs hs.1)

/-! ### Square-root law (lines 489-496) -/

/-- The square-root law `I/I(1) = 1 - c(1-μ) - d(1-√μ)` (Table 1, line 425; line 490). -/
def sqrtLaw (c d μ : ℝ) : ℝ :=
  1 - c * (1 - μ) - d * (1 - √μ)

/-- Line 493: in `s = √μ` the law is the Bernstein quadratic with control points
`(1-c-d, 1-c-d/2, 1)`. Proof plan: `Real.sqrt_sq hs`, `unfold sqrtLaw bernI; ring`. -/
theorem sqrtLaw_sq_eq_bernI (c d : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    sqrtLaw c d (s ^ 2) = bernI (1 - c - d) (1 - c - d / 2) 1 s := by
  unfold sqrtLaw
  rw [Real.sqrt_sq hs]
  unfold bernI
  ring

/-- The square-root law is physical (`I ≥ 0` on `[0,1]`, `dI/dμ ≥ 0` on `(0,1]`; at `μ = 0` the
slope is infinite) iff `c + d ≤ 1`, `d ≥ 0`, `2c + d ≥ 0` (lines 494-496, Kipping 2013 Sect. 4.2).
Proof plan: `deriv (sqrtLaw c d) μ = c + d / (2√μ)` for `μ > 0` (`Real.hasDerivAt_sqrt`).
(→) `μ = 0`: `1 - c - d ≥ 0`; `μ = 1`: `c + d/2 ≥ 0`; if `d < 0` the slope at
`μ = (d/(4(|c|+1)))²` is negative. (←) slope `≥ c + d/2 ≥ 0` since `√μ ≤ 1`; positivity from
`sqrtLaw_sq_eq_bernI` with `μ = (√μ)²` and `physical_iff_cone`. -/
theorem sqrtLaw_physical_iff (c d : ℝ) :
    ((∀ μ ∈ Icc (0 : ℝ) 1, 0 ≤ sqrtLaw c d μ) ∧
      (∀ μ ∈ Ioc (0 : ℝ) 1, 0 ≤ deriv (sqrtLaw c d) μ)) ↔
      (c + d ≤ 1 ∧ 0 ≤ d ∧ 0 ≤ 2 * c + d) := by
  have hD : ∀ μ : ℝ, 0 < μ → HasDerivAt (sqrtLaw c d) (c + d / (2 * √μ)) μ := by
    intro μ hμ
    have h1 : HasDerivAt (fun x : ℝ => 1 - c * (1 - x)) c μ := by
      have h := (((hasDerivAt_id' μ).const_sub 1).const_mul c).const_sub 1
      convert h using 1
      ring
    have h2 : HasDerivAt (fun x : ℝ => d * (1 - √x)) (-(d * (1 / (2 * √μ)))) μ := by
      have h := ((Real.hasDerivAt_sqrt hμ.ne').const_sub 1).const_mul d
      convert h using 1
      ring
    have h := h1.sub h2
    show HasDerivAt (fun x : ℝ => 1 - c * (1 - x) - d * (1 - √x)) _ μ
    convert h using 1
    ring
  constructor
  · rintro ⟨hA, hB⟩
    have h0 : c + d ≤ 1 := by
      have h := hA 0 ⟨le_rfl, zero_le_one⟩
      simp [sqrtLaw] at h
      linarith
    have hd1 := hB 1 ⟨zero_lt_one, le_rfl⟩
    rw [(hD 1 zero_lt_one).deriv, Real.sqrt_one, mul_one] at hd1
    have hd0 : 0 ≤ d := by
      by_contra hneg
      push_neg at hneg
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min 1 (-d / (2 * (|c| + 1))) := ⟨_, rfl⟩
      have hpos : 0 < -d / (2 * (|c| + 1)) := div_pos (by linarith) (by positivity)
      have ht0 : 0 < t := by rw [ht]; exact lt_min one_pos hpos
      have ht1 : t ≤ 1 := by rw [ht]; exact min_le_left _ _
      have ht2 : t ≤ -d / (2 * (|c| + 1)) := by rw [ht]; exact min_le_right _ _
      have ht3 : t * (2 * (|c| + 1)) ≤ -d := by
        rwa [le_div_iff₀ (by positivity)] at ht2
      have hμpos : 0 < t ^ 2 := pow_pos ht0 2
      have hμle : t ^ 2 ≤ 1 := by nlinarith
      have hsl := hB (t ^ 2) ⟨hμpos, hμle⟩
      rw [(hD (t ^ 2) hμpos).deriv, Real.sqrt_sq ht0.le] at hsl
      have hneg2 : c + d / (2 * t) < 0 := by
        rw [add_div' _ _ _ (by linarith)]
        refine div_neg_of_neg_of_pos ?_ (by linarith)
        nlinarith [mul_nonneg (sub_nonneg.2 (le_abs_self c)) ht0.le]
      linarith
    exact ⟨by linarith, hd0, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    constructor
    · intro μ hμ
      have hs : √μ ∈ Icc (0 : ℝ) 1 :=
        ⟨Real.sqrt_nonneg μ, (Real.sqrt_le_sqrt hμ.2).trans_eq Real.sqrt_one⟩
      have key := sqrtLaw_sq_eq_bernI c d (Real.sqrt_nonneg μ)
      rw [Real.sq_sqrt hμ.1] at key
      rw [key]
      exact ((physical_iff_cone (1 - c - d) (1 - c - d / 2) 1).2
        ⟨by linarith, by linarith, by linarith⟩).1 (√μ) hs
    · intro μ hμ
      rw [(hD μ hμ.1).deriv]
      have hs1 : √μ ≤ 1 := (Real.sqrt_le_sqrt hμ.2).trans_eq Real.sqrt_one
      have hs0 : 0 < √μ := Real.sqrt_pos.2 hμ.1
      have hsne : √μ ≠ 0 := hs0.ne'
      have hq : 0 ≤ d / (2 * √μ) := div_nonneg h2 (by positivity)
      have e : d / (2 * √μ) * (2 * √μ) = d := by field_simp
      have hle : d / 2 ≤ d / (2 * √μ) := by
        nlinarith [mul_nonneg hq (sub_nonneg.2 hs1), e]
      linarith

/-! ### Logarithmic law (lines 497-500) -/

/-- The logarithmic law `I/I(1) = 1 - u_1(1-μ) - u_2 μ ln μ` (line 426, line 497); at `μ = 0`
Mathlib's `log 0 = 0` gives the continuous value `1 - u_1`. -/
def logLaw (u1 u2 μ : ℝ) : ℝ :=
  1 - u1 * (1 - μ) - u2 * (μ * Real.log μ)

/-- Line 498: the slope `u_1 - u_2(1 + ln μ)` for `μ > 0`. Proof plan:
`Real.hasDerivAt_mul_log (ne_of_gt hμ)`, `HasDerivAt.const_mul`, `.const_sub`; `ring`. -/
theorem hasDerivAt_logLaw (u1 u2 : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    HasDerivAt (logLaw u1 u2) (u1 - u2 * (1 + Real.log μ)) μ := by
  have h1 : HasDerivAt (fun x : ℝ => u1 * (1 - x)) (-u1) μ := by
    have h := ((hasDerivAt_id' μ).const_sub 1).const_mul u1
    convert h using 1
    ring
  have h2 := (Real.hasDerivAt_mul_log hμ.ne').const_mul u2
  have h := (h1.const_sub 1).sub h2
  show HasDerivAt (fun x : ℝ => 1 - u1 * (1 - x) - u2 * (x * Real.log x)) _ μ
  convert h using 1
  ring

/-- Lines 498-500: the log law is physical (`I ≥ 0` on `[0,1]`, slope `≥ 0` on `(0,1]`, the limit
form of Eq. `endpoint`, since `dI/dμ → ±∞` at `μ = 0`) iff `0 ≤ u_2 ≤ u_1 ≤ 1`.
Proof plan: (→) `μ = 0` gives `u1 ≤ 1` (`Real.log_zero`); `μ = 1`: `u1 - u2 ≥ 0`; if `u2 < 0`,
`Real.tendsto_log_nhdsGT_zero` gives `μ ∈ (0,1]` with `log μ < (u1 - u2)/u2`, slope `< 0`.
(←) slope `≥ u1 - u2 ≥ 0` (`Real.log_nonpos`); `logLaw` continuous on `[0,1]`
(`Real.continuous_mul_log`), so `monotoneOn_of_deriv_nonneg` on `Icc 0 1` gives
`logLaw μ ≥ logLaw 0 = 1 - u1 ≥ 0`. -/
theorem logLaw_physical_iff (u1 u2 : ℝ) :
    ((∀ μ ∈ Icc (0 : ℝ) 1, 0 ≤ logLaw u1 u2 μ) ∧
      (∀ μ ∈ Ioc (0 : ℝ) 1, 0 ≤ deriv (logLaw u1 u2) μ)) ↔
      (0 ≤ u2 ∧ u2 ≤ u1 ∧ u1 ≤ 1) := by
  constructor
  · rintro ⟨hA, hB⟩
    have hu1 : u1 ≤ 1 := by
      have h := hA 0 ⟨le_rfl, zero_le_one⟩
      simp [logLaw] at h
      linarith
    have hu : u2 ≤ u1 := by
      have h := hB 1 ⟨zero_lt_one, le_rfl⟩
      rw [(hasDerivAt_logLaw u1 u2 zero_lt_one).deriv] at h
      simp at h
      linarith
    have hu0 : 0 ≤ u2 := by
      by_contra hneg
      push_neg at hneg
      obtain ⟨K, hK⟩ : ∃ K : ℝ, K = |u1| / (-u2) + 2 := ⟨_, rfl⟩
      have hapos : 0 < -u2 := by linarith
      have hKnn : 0 ≤ K := by
        rw [hK]
        have := div_nonneg (abs_nonneg u1) hapos.le
        linarith
      have hμ : Real.exp (-K) ∈ Ioc (0:ℝ) 1 :=
        ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith)⟩
      have h := hB _ hμ
      rw [(hasDerivAt_logLaw u1 u2 hμ.1).deriv, Real.log_exp] at h
      have hu2 : u2 ≠ 0 := hneg.ne
      have hKa : (-u2) * K = |u1| + 2 * (-u2) := by
        rw [hK]
        field_simp <;> ring
      nlinarith [le_abs_self u1]
    exact ⟨hu0, hu, hu1⟩
  · rintro ⟨h0, h1, h2⟩
    have hu1 : 0 ≤ u1 := by linarith
    constructor
    · intro μ hμ
      have hlog : Real.log μ ≤ 0 := Real.log_nonpos hμ.1 hμ.2
      have hm : μ * Real.log μ ≤ 0 := by nlinarith [mul_nonneg hμ.1 (neg_nonneg.2 hlog)]
      have e1 := mul_nonneg h0 (neg_nonneg.2 hm)
      have e2 := mul_nonneg hu1 hμ.1
      unfold logLaw
      nlinarith
    · intro μ hμ
      have hlog : Real.log μ ≤ 0 := Real.log_nonpos hμ.1.le hμ.2
      rw [(hasDerivAt_logLaw u1 u2 hμ.1).deriv]
      have e1 := mul_nonneg h0 (neg_nonneg.2 hlog)
      linarith

/-! ### Inner cone of degree `N` (Sect. 3.6.3, item 15) -/

/-- The degree-`N` Bernstein polynomial `∑_{k ≤ N} c_k binom(N,k) s^k (1-s)^{N-k}` in `s = √μ`
(lines 520-522), via Mathlib's `bernsteinPolynomial`. -/
def bernsteinPoly (N : ℕ) (c : ℕ → ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range (N + 1), c k • bernsteinPolynomial ℝ N k

/-- Helper: summation by parts for the Bernstein derivative identity. -/
theorem cone_sbp_aux (M : ℕ) (a B : ℕ → ℝ[X]) (hB : B (M + 1) = 0) :
    ∑ k ∈ Finset.range (M + 1), a (k + 1) * (B k - B (k + 1)) - a 0 * B 0
      = ∑ k ∈ Finset.range (M + 1), (a (k + 1) - a k) * B k := by
  have h1 : ∑ k ∈ Finset.range (M + 1), a k * B k
      = ∑ k ∈ Finset.range M, a (k + 1) * B (k + 1) + a 0 * B 0 :=
    Finset.sum_range_succ' (fun k => a k * B k) M
  have h2 : ∑ k ∈ Finset.range (M + 1), a (k + 1) * B (k + 1)
      = ∑ k ∈ Finset.range M, a (k + 1) * B (k + 1) := by
    rw [Finset.sum_range_succ, hB, mul_zero, add_zero]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  linear_combination h1 - h2

/-- Helper: the Bernstein polynomials are non-negative on `[0,1]`. -/
theorem cone_bern_eval_nonneg (N k : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ (bernsteinPolynomial ℝ N k).eval s := by
  unfold bernsteinPolynomial
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_natCast]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs.1 _))
    (pow_nonneg (sub_nonneg.2 hs.2) _)

/-- Helper: derivative of the degree-`(M+1)` Bernstein combination as a sum of differences. -/
theorem cone_deriv_key (M : ℕ) (c : ℕ → ℝ) :
    derivative (bernsteinPoly (M + 1) c) = ((M + 1 : ℕ) : ℝ[X]) *
      ∑ k ∈ Finset.range (M + 1), C (c (k + 1) - c k) * bernsteinPolynomial ℝ M k := by
  have hB0 : bernsteinPolynomial ℝ M (M + 1) = 0 :=
    bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_succ_self M)
  have hs : ∑ k ∈ Finset.range (M + 1),
        C (c (k + 1)) * (bernsteinPolynomial ℝ M k - bernsteinPolynomial ℝ M (k + 1))
        - C (c 0) * bernsteinPolynomial ℝ M 0
      = ∑ k ∈ Finset.range (M + 1),
        (C (c (k + 1)) - C (c k)) * bernsteinPolynomial ℝ M k :=
    cone_sbp_aux M (fun k => C (c k)) (fun k => bernsteinPolynomial ℝ M k) hB0
  have hfac : ∑ k ∈ Finset.range (M + 1), C (c (k + 1)) *
        (((M + 1 : ℕ) : ℝ[X]) * (bernsteinPolynomial ℝ M k - bernsteinPolynomial ℝ M (k + 1)))
      = ((M + 1 : ℕ) : ℝ[X]) * ∑ k ∈ Finset.range (M + 1),
        C (c (k + 1)) * (bernsteinPolynomial ℝ M k - bernsteinPolynomial ℝ M (k + 1)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  unfold bernsteinPoly
  simp only [Polynomial.derivative_sum, Polynomial.derivative_smul]
  simp only [Polynomial.smul_eq_C_mul, Polynomial.C_sub]
  rw [Finset.sum_range_succ' _ (M + 1)]
  simp only [bernsteinPolynomial.derivative_succ, bernsteinPolynomial.derivative_zero,
    Nat.add_sub_cancel]
  linear_combination hfac + ((M + 1 : ℕ) : ℝ[X]) * hs

/-- Helper: degree elevation of a single Bernstein polynomial. -/
theorem cone_elev_basis (N k : ℕ) (hk : k ≤ N) :
    bernsteinPolynomial ℝ N k =
      (1 - (k : ℝ) / ((N : ℝ) + 1)) • bernsteinPolynomial ℝ (N + 1) k
        + (((k : ℝ) + 1) / ((N : ℝ) + 1)) • bernsteinPolynomial ℝ (N + 1) (k + 1) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hN' : (N : ℝ) + 1 ≠ 0 := hN.ne'
  have h1 : ((N.choose k : ℕ) : ℝ) * ((N : ℝ) + 1)
      = (((N + 1).choose k : ℕ) : ℝ) * ((N : ℝ) + 1 - k) := by
    have h := congrArg (fun m : ℕ => (m : ℝ)) (Nat.choose_mul_succ_eq N k)
    push_cast [Nat.cast_sub (show k ≤ N + 1 by omega)] at h
    linear_combination h
  have h2 : ((N : ℝ) + 1) * ((N.choose k : ℕ) : ℝ)
      = (((N + 1).choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) := by
    have h := congrArg (fun m : ℕ => (m : ℝ)) (Nat.add_one_mul_choose_eq N k)
    push_cast at h
    linear_combination h
  have e1 : (1 - (k : ℝ) / ((N : ℝ) + 1)) * (((N + 1).choose k : ℕ) : ℝ)
      = ((N.choose k : ℕ) : ℝ) := by
    have : (1 - (k : ℝ) / ((N : ℝ) + 1)) = ((N : ℝ) + 1 - k) / ((N : ℝ) + 1) := by
      rw [sub_div, div_self hN']
    rw [this, div_mul_eq_mul_div, div_eq_iff hN']
    linear_combination -h1
  have e2 : (((k : ℝ) + 1) / ((N : ℝ) + 1)) * (((N + 1).choose (k + 1) : ℕ) : ℝ)
      = ((N.choose k : ℕ) : ℝ) := by
    rw [div_mul_eq_mul_div, div_eq_iff hN']
    linear_combination -h2
  have hA : ((N.choose k : ℕ) : ℝ[X])
      = C (1 - (k : ℝ) / ((N : ℝ) + 1)) * (((N + 1).choose k : ℕ) : ℝ[X]) := by
    have := congrArg C e1
    simp only [map_mul, map_natCast] at this
    exact this.symm
  have hB : ((N.choose k : ℕ) : ℝ[X])
      = C (((k : ℝ) + 1) / ((N : ℝ) + 1)) * (((N + 1).choose (k + 1) : ℕ) : ℝ[X]) := by
    have := congrArg C e2
    simp only [map_mul, map_natCast] at this
    exact this.symm
  unfold bernsteinPolynomial
  rw [show N + 1 - k = (N - k) + 1 by omega, show N + 1 - (k + 1) = N - k by omega]
  simp only [Polynomial.smul_eq_C_mul]
  linear_combination (X ^ k * (1 - X) ^ (N - k) * (1 - X)) * hA
    + (X ^ (k + 1) * (1 - X) ^ (N - k)) * hB

/-- Line 522: ordered coefficients `0 ≤ c_0 ≤ … ≤ c_N` give a non-negative profile on `[0,1]`.
Proof plan: every `c k ≥ c 0 ≥ 0` (induction); `bernsteinPolynomial` evaluates non-negatively on
`[0,1]` (`Polynomial.eval_smul`, `bernsteinPolynomial` = `choose • X^k • (1-X)^(N-k)`). -/
theorem bernsteinPoly_nonneg (N : ℕ) (c : ℕ → ℝ) (h0 : 0 ≤ c 0)
    (hmono : ∀ k < N, c k ≤ c (k + 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ (bernsteinPoly N c).eval s := by
  have hc : ∀ k, k ≤ N → 0 ≤ c k := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ j ih => intro hj; exact le_trans (ih (by omega)) (hmono j (by omega))
  unfold bernsteinPoly
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_nonneg
  intro k hk
  rw [Finset.mem_range] at hk
  rw [Polynomial.eval_smul, smul_eq_mul]
  exact mul_nonneg (hc k (by omega)) (cone_bern_eval_nonneg N k hs)

/-- Line 522: ordered coefficients give a non-decreasing profile: the derivative is
`N ∑_{k<N} (c_{k+1} - c_k) b_{N-1,k} ≥ 0` on `[0,1]`.
Proof plan: `bernsteinPolynomial.derivative_succ`, `bernsteinPolynomial.derivative_zero`; sum by
parts
(`Finset.sum_range_succ`, `Finset.sum_range_succ'`), then non-negativity as above. -/
theorem bernsteinPoly_derivative_nonneg (N : ℕ) (c : ℕ → ℝ)
    (hmono : ∀ k < N, c k ≤ c (k + 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ (derivative (bernsteinPoly N c)).eval s := by
  cases N with
  | zero => simp [bernsteinPoly, bernsteinPolynomial]
  | succ M =>
    rw [cone_deriv_key M c, Polynomial.eval_mul, Polynomial.eval_natCast,
      Polynomial.eval_finsetSum]
    apply mul_nonneg (Nat.cast_nonneg _)
    apply Finset.sum_nonneg
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_nonneg (sub_nonneg.2 (hmono k (by omega))) (cone_bern_eval_nonneg M k hs)

/-- Degree elevation: the coefficients of the same polynomial in the degree-`(N+1)` basis,
`e_k = (k/(N+1)) c_{k-1} + (1 - k/(N+1)) c_k` (Farouki 2012; paper line 523, reference
`Farouki2012`). For `k = 0` the first term vanishes. -/
def elevate (N : ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  (k / (N + 1) : ℝ) * c (k - 1) + (1 - k / (N + 1) : ℝ) * c k

/-- Degree elevation does not change the polynomial. Proof plan: the identity
`b_{N,k} = ((N+1-k)/(N+1)) b_{N+1,k} + ((k+1)/(N+1)) b_{N+1,k+1}` (prove from the definition
`bernsteinPolynomial = choose • X^ν * (1-X)^(n-ν)` multiplying by `X + (1 - X) = 1`), then
reindex the sums. -/
theorem bernsteinPoly_elevate (N : ℕ) (c : ℕ → ℝ) :
    bernsteinPoly (N + 1) (elevate N c) = bernsteinPoly N c := by
  unfold bernsteinPoly elevate
  simp only [add_smul, Finset.sum_add_distrib]
  have hN' : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [Finset.sum_range_succ' (fun k : ℕ => (((k : ℝ) / ((N : ℝ) + 1)) * c (k - 1)) •
      bernsteinPolynomial ℝ (N + 1) k) (N + 1),
    Finset.sum_range_succ (fun k : ℕ => (((1 : ℝ) - (k : ℝ) / ((N : ℝ) + 1)) * c k) •
      bernsteinPolynomial ℝ (N + 1) k) (N + 1)]
  simp only [Nat.cast_zero, zero_div, zero_mul, zero_smul, zero_add, Nat.add_sub_cancel,
    Nat.cast_add, Nat.cast_one, div_self hN', sub_self, add_zero]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [cone_elev_basis N k (by omega)]
  module

/-- The inner cones are nested (line 523): ordered degree-`N` coefficients have ordered
degree-`(N+1)` elevations. Proof plan: `e_{k+1} - e_k = (k/(N+1))(c_k - c_{k-1})
+ (1 - (k+1)/(N+1))(c_{k+1} - c_k)` (`ring`), both coefficients `≥ 0` for `k ≤ N`; at `k = N` the
second coefficient is `0` (so `c (N+1)` is irrelevant). -/
theorem elevate_ordered (N : ℕ) (c : ℕ → ℝ) (h0 : 0 ≤ c 0)
    (hmono : ∀ k < N, c k ≤ c (k + 1)) :
    0 ≤ elevate N c 0 ∧ ∀ k < N + 1, elevate N c k ≤ elevate N c (k + 1) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  refine ⟨?_, ?_⟩
  · simp [elevate, h0]
  · intro k hk
    have hdiff : elevate N c (k + 1) - elevate N c k
        = ((k : ℝ) / ((N : ℝ) + 1)) * (c k - c (k - 1))
          + (1 - ((k : ℝ) + 1) / ((N : ℝ) + 1)) * (c (k + 1) - c k) := by
      unfold elevate
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring
    have t1 : 0 ≤ ((k : ℝ) / ((N : ℝ) + 1)) * (c k - c (k - 1)) := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h
        simp
      · apply mul_nonneg (by positivity)
        have := hmono (k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega] at this
        exact sub_nonneg.2 this
    have t2 : 0 ≤ (1 - ((k : ℝ) + 1) / ((N : ℝ) + 1)) * (c (k + 1) - c k) := by
      rcases Nat.lt_or_ge k N with hkN | hkN
      · apply mul_nonneg
        · rw [sub_nonneg, div_le_one hN]
          have : (k : ℝ) ≤ N := by exact_mod_cast (by omega : k ≤ N)
          linarith
        · exact sub_nonneg.2 (hmono k hkN)
      · have hkN' : (k : ℝ) = N := by exact_mod_cast (by omega : k = N)
        rw [hkN', div_self hN.ne', sub_self, zero_mul]
    linarith

end Pizzetti.Fit
