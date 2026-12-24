import Pizzetti.Ext.Defs
import Pizzetti.Limb.Bridge

/-!
# Item 14: explicit constant in the Bartky trapezoid error bound, and the code's finite rule

Paper: `/astro/papers/pizzetti_transit/paper.tex`, Sect. 6.2 (`sec:trap`), lines 525–535
(fixed-node rule, "discretisation error decays exponentially as `exp(-π²/h)`", pole residues
subtracted, `h = 0.2`, 55–70 nodes). Code: `src/pizzetti/_trap.py:41-52` (`H = 0.2`, `step`:
`0.2/0.17/0.14`, `TAIL = 1e-16`, `P_MAX = 0.3`), `_length` (`_trap.py:81-85`), `blocked_cross`
(`_trap.py:118-172`). Existing Lean: `Pizzetti.Limb.bartky_trapezoid_error`
(Limb/Bartky.lean:1208) proves `∃ C` on compact `x`-ranges, for the bi-infinite sum.

This package is the **partial result** of item 14: an explicit `C = bartkyLineConst α a' x₁ Q₀`
for a fixed compact range `x ∈ [x₁, x₂] ⊂ (0, 1)` (any line height `a'` beyond the poles), plus
the explicit tail of the code's finite half-line sum, combined into an explicit error bound
for the code's limb value `blocked_cross`. A bound uniform in `z` up to first contact
(`x → 0`, where the poles approach `Im β = π/2`) is not attempted: with this method the
constant grows like `x^{-1/2}` there (see `SKELETON_REPORT_L.md`).

Numerical check of `bartkyLineConst` (mpmath): `∫ |F(t ± i a')| dt / bartkyLineConst ≤ 0.39`
over `α ∈ [-2.5, 8]`, `x ∈ [0.05, 0.99]`, `u ∈ [0, 1]`, `q ∈ {-0.5, 0.2}`, three heights `a'`;
the two pointwise inequalities below are sharp (minimum ratio `1.0`).
-/

noncomputable section

open MeasureTheory Real Set Complex

namespace Pizzetti.Ext

open Pizzetti.Limb

/-! Helpers (local to this file). -/

/-- `cosh (a + b i) = cosh a cos b + i sinh a sin b`. -/
private lemma bkx_cosh_eq (a b : ℝ) :
    Complex.cosh ((a : ℂ) + (b : ℂ) * Complex.I) =
      ((Real.cosh a * Real.cos b : ℝ) : ℂ) + ((Real.sinh a * Real.sin b : ℝ) : ℂ) * Complex.I := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  push_cast
  ring

/-- `sinh (a + b i) = sinh a cos b + i cosh a sin b`. -/
private lemma bkx_sinh_eq (a b : ℝ) :
    Complex.sinh ((a : ℂ) + (b : ℂ) * Complex.I) =
      ((Real.sinh a * Real.cos b : ℝ) : ℂ) + ((Real.cosh a * Real.sin b : ℝ) : ℂ) * Complex.I := by
  rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  push_cast
  ring

/-- Real part of `cosh (a + b i)`. -/
private lemma bkx_cosh_re (a b : ℝ) :
    (Complex.cosh ((a : ℂ) + (b : ℂ) * Complex.I)).re = Real.cosh a * Real.cos b := by
  rw [bkx_cosh_eq]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- Polynomial core of the `|1 + u sinh²|` bound, with `S = sinh² t`, `d = cos² a'`. -/
private lemma bkx_poly1 {S u d : ℝ} (hS : 0 ≤ S) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) :
    d ^ 2 ≤ (1 + u * (S * d - (1 + S) * (1 - d))) ^ 2 +
      4 * u ^ 2 * (S * d) * ((1 + S) * (1 - d)) := by
  have hid : (1 + u * (S * d - (1 + S) * (1 - d))) ^ 2 +
      4 * u ^ 2 * (S * d) * ((1 + S) * (1 - d)) =
      (((2 * d - 1) + u * (1 - d)) + u * S) ^ 2 + 4 * d * (1 - d) * (1 - u) := by ring
  rw [hid]
  have hd1' : 0 ≤ 1 - d := by linarith
  have hu1' : 0 ≤ 1 - u := by linarith
  rcases le_or_gt 0 ((2 * d - 1) + u * (1 - d)) with hL | hL
  · have hsq : ((2 * d - 1) + u * (1 - d)) ^ 2 ≤
        (((2 * d - 1) + u * (1 - d)) + u * S) ^ 2 := by
      have h0 : 0 ≤ u * S := mul_nonneg hu0 hS
      nlinarith
    have hg : 0 ≤ (1 - d) * (1 - u) * ((1 + d) - (1 - d) * u) := by
      apply mul_nonneg (mul_nonneg hd1' hu1')
      nlinarith
    have hgid : ((2 * d - 1) + u * (1 - d)) ^ 2 + 4 * d * (1 - d) * (1 - u) - d ^ 2 =
        (1 - d) * (1 - u) * ((1 + d) - (1 - d) * u) := by ring
    nlinarith
  · have h1 : d ≤ (1 - d) * (1 - u) := by nlinarith
    nlinarith [mul_nonneg hd0 (sub_nonneg.mpr h1), sq_nonneg (((2 * d - 1) + u * (1 - d)) + u * S)]

/-- Polynomial core of the `|cosh² - x|` bound, with `S = sinh² t`, `d = cos² a'`. -/
private lemma bkx_poly2 {S d x : ℝ} (hS : 0 ≤ S) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) :
    (x - d) ^ 2 ≤ ((1 + S) * d - S * (1 - d) - x) ^ 2 + 4 * ((1 + S) * d) * (S * (1 - d)) := by
  have hid : ((1 + S) * d - S * (1 - d) - x) ^ 2 + 4 * ((1 + S) * d) * (S * (1 - d)) -
      (x - d) ^ 2 = S ^ 2 + S * (2 * d * (1 - x) + 2 * x * (1 - d)) := by ring
  have hK : 0 ≤ 2 * d * (1 - x) + 2 * x * (1 - d) := by
    have h1 : 0 ≤ 1 - x := by linarith
    have h2 : 0 ≤ 1 - d := by linarith
    have h3 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hd0) h1
    have h4 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hx0) h2
    linarith
  nlinarith [mul_nonneg hS hK, sq_nonneg S]

/-- `exp |t| / 2 ≤ cosh t`. -/
private lemma bkx_cosh_ge_exp (t : ℝ) : Real.exp |t| / 2 ≤ Real.cosh t := by
  rw [Real.cosh_eq]
  rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; linarith [Real.exp_pos (-t)]
  · rw [h]; linarith [Real.exp_pos t]

/-- `cosh^{-s} t ≤ 2^s exp(-s |t|)`. -/
private lemma bkx_cosh_rpow_le {s t : ℝ} (hs : 0 < s) :
    Real.cosh t ^ (-s) ≤ 2 ^ s * Real.exp (-s * |t|) := by
  have hpos : 0 < Real.exp |t| / 2 := by positivity
  have h1 : Real.cosh t ^ (-s) ≤ (Real.exp |t| / 2) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos hpos (bkx_cosh_ge_exp t) (by linarith)
  have h2 : (Real.exp |t| / 2) ^ (-s) = 2 ^ s * Real.exp (-s * |t|) := by
    rw [Real.div_rpow (Real.exp_nonneg _) (by norm_num), ← Real.exp_mul,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul, mul_comm |t| (-s)]
    ring
  rw [h2] at h1
  exact h1

/-- `t ↦ exp(-s |t|)` is integrable on `ℝ` for `s > 0`. -/
private lemma bkx_integrable_exp_abs {s : ℝ} (hs : 0 < s) :
    MeasureTheory.Integrable (fun t : ℝ => Real.exp (-s * |t|)) := by
  have h1 : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-s * |t|)) (Set.Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0).congr_fun (fun t ht => ?_)
      measurableSet_Ioi
    have ht' : (0:ℝ) < t := ht
    show Real.exp (-s * t) = Real.exp (-s * |t|)
    rw [abs_of_pos ht']
  have h2 : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-s * |t|)) (Set.Iic 0) := by
    refine (integrableOn_exp_mul_Iic hs 0).congr_fun (fun t ht => ?_) measurableSet_Iic
    have ht' : t ≤ 0 := ht
    show Real.exp (s * t) = Real.exp (-s * |t|)
    rw [abs_of_nonpos ht']
    congr 1
    ring
  rw [← MeasureTheory.integrableOn_univ, ← Set.Iic_union_Ioi (a := (0:ℝ))]
  exact h2.union h1

/-- `∫_ℝ exp(-s |t|) dt = 2 / s` for `s > 0`. -/
private lemma bkx_integral_exp_abs {s : ℝ} (hs : 0 < s) :
    ∫ t : ℝ, Real.exp (-s * |t|) = 2 / s := by
  have h := integral_comp_abs (f := fun x : ℝ => Real.exp (-s * x))
  rw [h, integral_exp_mul_Ioi (by linarith : -s < 0) 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp

/-- `|1 + u sinh²(t + i a')| ≥ cos² a'` for `u ∈ [0, 1]`, `|a'| < π/2`, `t ∈ ℝ`.

Proof plan: with `X = cosh 2t ≥ 1`, `c = cos 2a'`, `s = sin 2a'`:
`|1 + u sinh² β|² = (1 - u/2 + u c X/2)² + (u s/2)² (X² - 1)` (`Complex.sinh_add`, `Complex.
cosh_mul_I`, `Complex.sq_norm`, `Complex.normSq_apply`, `Real.cosh_sq`, `Real.cos_sq`), a
quadratic in `X` whose minimum over `X ≥ 1` is `≥ cos⁴ a'`: if `c ≥ 0` or the vertex
`(2 - u)|c|/u < 1` the minimum is at `X = 1` (value `(1 - u sin² a')² ≥ cos⁴ a'`), otherwise it is
`s²(1 - u) ≥ (1 - |c|)² = 4 cos⁴ a'`; `nlinarith`, then `Real.sqrt_le_sqrt`/`abs_le_of_sq_le`. -/
theorem norm_one_add_mul_sinh_sq_ge {u a' : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ha : |a'| < π / 2)
    (t : ℝ) :
    Real.cos a' ^ 2 ≤ ‖1 + (u : ℂ) * Complex.sinh ((t : ℂ) + a' * I) ^ 2‖ := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Real.sinh t * Real.cos a' := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Real.cosh t * Real.sin a' := ⟨_, rfl⟩
  have hz : Complex.sinh ((t : ℂ) + a' * Complex.I) = (A : ℂ) + (B : ℂ) * Complex.I := by
    rw [bkx_sinh_eq, hA, hB]
  have hW : 1 + (u : ℂ) * Complex.sinh ((t : ℂ) + a' * Complex.I) ^ 2 =
      ((1 + u * (A ^ 2 - B ^ 2) : ℝ) : ℂ) + ((2 * u * A * B : ℝ) : ℂ) * Complex.I := by
    rw [hz]
    push_cast
    linear_combination ((u : ℂ) * (B : ℂ) ^ 2) * Complex.I_sq
  have hnorm : ‖1 + (u : ℂ) * Complex.sinh ((t : ℂ) + a' * Complex.I) ^ 2‖ ^ 2 =
      (1 + u * (A ^ 2 - B ^ 2)) ^ 2 + (2 * u * A * B) ^ 2 := by
    rw [hW, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hA2 : A ^ 2 = Real.sinh t ^ 2 * Real.cos a' ^ 2 := by rw [hA]; ring
  have hB2 : B ^ 2 = (1 + Real.sinh t ^ 2) * (1 - Real.cos a' ^ 2) := by
    rw [hB, mul_pow, Real.cosh_sq, Real.sin_sq]
    ring
  have key := bkx_poly1 (sq_nonneg (Real.sinh t)) hu0 hu1 (sq_nonneg (Real.cos a'))
    (Real.cos_sq_le_one a')
  have hsq : (Real.cos a' ^ 2) ^ 2 ≤
      ‖1 + (u : ℂ) * Complex.sinh ((t : ℂ) + a' * Complex.I) ^ 2‖ ^ 2 := by
    rw [hnorm, show (2 * u * A * B) ^ 2 = 4 * u ^ 2 * A ^ 2 * B ^ 2 by ring, hA2, hB2]
    exact key
  have hn := norm_nonneg (1 + (u : ℂ) * Complex.sinh ((t : ℂ) + a' * Complex.I) ^ 2)
  nlinarith [sq_nonneg (Real.cos a' ^ 2)]

/-- `|cosh²(t + i a') - x| ≥ x - cos² a'` (minimum at `t = 0`).

Proof plan: `|cosh² β - x|² = (X² + 2 c d X + d² - s²)/4` with `X = cosh 2t`, `c = cos 2a'`,
`s = sin 2a'`, `d = 1 - 2x`; since `|c d| ≤ 1` (here `0 ≤ x ≤ 1` is needed: for `x = 2`,
`a' = π/6` the claim fails) the minimum over `X ≥ 1` is at `X = 1`, value
`(c + d)²/4 = (cos² a' - x)²`; `nlinarith`. -/
theorem norm_cosh_sq_sub_ge {x a' : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (t : ℝ) :
    x - Real.cos a' ^ 2 ≤ ‖Complex.cosh ((t : ℂ) + a' * I) ^ 2 - x‖ := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = Real.cosh t * Real.cos a' := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Real.sinh t * Real.sin a' := ⟨_, rfl⟩
  have hz : Complex.cosh ((t : ℂ) + a' * Complex.I) = (C : ℂ) + (D : ℂ) * Complex.I := by
    rw [bkx_cosh_eq, hC, hD]
  have hW : Complex.cosh ((t : ℂ) + a' * Complex.I) ^ 2 - x =
      ((C ^ 2 - D ^ 2 - x : ℝ) : ℂ) + ((2 * C * D : ℝ) : ℂ) * Complex.I := by
    rw [hz]
    push_cast
    linear_combination ((D : ℂ) ^ 2) * Complex.I_sq
  have hnorm : ‖Complex.cosh ((t : ℂ) + a' * Complex.I) ^ 2 - x‖ ^ 2 =
      (C ^ 2 - D ^ 2 - x) ^ 2 + (2 * C * D) ^ 2 := by
    rw [hW, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hC2 : C ^ 2 = (1 + Real.sinh t ^ 2) * Real.cos a' ^ 2 := by
    rw [hC, mul_pow, Real.cosh_sq]
    ring
  have hD2 : D ^ 2 = Real.sinh t ^ 2 * (1 - Real.cos a' ^ 2) := by
    rw [hD, mul_pow, Real.sin_sq]
  have key := bkx_poly2 (sq_nonneg (Real.sinh t)) hx0 hx1 (sq_nonneg (Real.cos a'))
    (Real.cos_sq_le_one a')
  have hsq : (x - Real.cos a' ^ 2) ^ 2 ≤
      ‖Complex.cosh ((t : ℂ) + a' * Complex.I) ^ 2 - x‖ ^ 2 := by
    rw [hnorm, show (2 * C * D) ^ 2 = 4 * C ^ 2 * D ^ 2 by ring, hC2, hD2]
    exact key
  have hn := norm_nonneg (Complex.cosh ((t : ℂ) + a' * Complex.I) ^ 2 - x)
  nlinarith [sq_nonneg (x - Real.cos a' ^ 2)]

/-- `|cosh(t + i a')| ≥ cos a' · cosh t` for `|a'| ≤ π/2`.

Proof plan: `|cosh β|² = sinh² t + cos² a' ≥ cos² a' (sinh² t + 1) = cos² a' cosh² t`
(`Complex.cosh_add`, `Complex.cosh_mul_I`, `Complex.sinh_mul_I`, `Complex.sq_norm`,
`Real.cosh_sq'`, `Real.cos_sq_le_one`); `Real.cos_nonneg_of_mem_Icc`, `abs_le_abs`/`sq_le_sq'`. -/
theorem norm_cosh_ge {a' : ℝ} (ha : |a'| ≤ π / 2) (t : ℝ) :
    Real.cos a' * Real.cosh t ≤ ‖Complex.cosh ((t : ℂ) + a' * I)‖ := by
  have h1 := Complex.abs_re_le_norm (Complex.cosh ((t : ℂ) + a' * Complex.I))
  rw [bkx_cosh_re] at h1
  calc Real.cos a' * Real.cosh t = Real.cosh t * Real.cos a' := by ring
    _ ≤ |Real.cosh t * Real.cos a'| := le_abs_self _
    _ ≤ _ := h1

/-- **Explicit line bound**: for `-3 < α`, `0 < a' < π/2`, `cos² a' < x₁ ≤ x < 1`,
`u ∈ [0, 1]`, `|q| ≤ Q₀` and `σ = ± a'`:
`∫_ℝ ‖F(t + i σ)‖ dt ≤ bartkyLineConst α a' x₁ Q₀`.

Proof plan: pointwise
`‖F(t + iσ)‖ ≤ (cos a')^{-(α+4)} cosh(t)^{-(α+3)} (1 + Q₀ (2 + cos² a'/(x₁ - cos² a')))` from
`Complex.norm_cpow_real`-type identities for the principal powers
(`‖w ^ (r : ℂ)‖ = ‖w‖ ^ r` for real `r`, `Complex.norm_cpow_eq_rpow_re_of_pos` / `of_nonzero`),
`norm_cosh_ge`, `norm_one_add_mul_sinh_sq_ge`, `norm_cosh_sq_sub_ge`, and
`cosh²/(cosh² - x) = 1 + x/(cosh² - x)`, `x/(x - c²) ≤ 1 + c²/(x₁ - c²)`
(`Real.cos (-a') = Real.cos a'` for `σ = -a'`); then
`cosh t^{-(α+3)} ≤ 2^{α+3} e^{-(α+3)|t|}` (`Real.cosh_eq`, `exp |t| / 2 ≤ cosh t`,
`Real.rpow_le_rpow_of_nonpos`) and
`∫_ℝ e^{-c|t|} = 2/c` (`integral_exp_neg_abs`-type: `integral_comp_abs`,
`integral_exp_neg_Ioi`); `MeasureTheory.integral_mono_of_nonneg`. -/
theorem integral_norm_bartkyIntegrandC_le {α a' x₁ x u q Q₀ σ : ℝ} (hα : -3 < α)
    (ha0 : 0 < a') (ha1 : a' < π / 2) (hx₁ : Real.cos a' ^ 2 < x₁) (hx : x₁ ≤ x) (hx1 : x < 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hq : |q| ≤ Q₀) (hσ : |σ| = a') :
    ∫ t : ℝ, ‖bartkyIntegrandC α q u x ((t : ℂ) + σ * I)‖ ≤ bartkyLineConst α a' x₁ Q₀ := by
  have hσc : Real.cos σ = Real.cos a' := by rw [← hσ, Real.cos_abs]
  have hσ' : |σ| < π / 2 := by rw [hσ]; exact ha1
  have hc : 0 < Real.cos a' := by
    rw [← hσc]
    exact Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp hσ').1, (abs_lt.mp hσ').2⟩
  have hx0 : 0 < x := lt_of_le_of_lt (sq_nonneg _) (lt_of_lt_of_le hx₁ hx)
  have hxd : 0 < x - Real.cos a' ^ 2 := by linarith
  have hxd1 : 0 < x₁ - Real.cos a' ^ 2 := by linarith
  have hQ0 : 0 ≤ Q₀ := le_trans (abs_nonneg q) hq
  have hbd : 0 ≤ Real.cos a' ^ 2 / (x₁ - Real.cos a' ^ 2) := div_nonneg (sq_nonneg _) hxd1.le
  have hM0 : 0 ≤ 1 + Q₀ * (2 + Real.cos a' ^ 2 / (x₁ - Real.cos a' ^ 2)) := by
    have := mul_nonneg hQ0 (by linarith : (0:ℝ) ≤ 2 + Real.cos a' ^ 2 / (x₁ - Real.cos a' ^ 2))
    linarith
  have hs : 0 < α + 3 := by linarith
  -- pointwise bound on the factors
  have hpt : ∀ t : ℝ, ‖bartkyIntegrandC α q u x ((t : ℂ) + σ * I)‖ ≤
      (Real.cos a' ^ (-(α + 4)) * (1 + Q₀ * (2 + Real.cos a' ^ 2 / (x₁ - Real.cos a' ^ 2))) *
        2 ^ (α + 3)) * Real.exp (-(α + 3) * |t|) := by
    intro t
    have hA : ‖Complex.cosh ((t : ℂ) + σ * I) ^ (-((α : ℂ) + 3))‖ ≤
        Real.cos a' ^ (-(α + 3)) * Real.cosh t ^ (-(α + 3)) := by
      rw [show -((α : ℂ) + 3) = ((-(α + 3) : ℝ) : ℂ) by push_cast; ring, norm_cpow_real]
      have hm : Real.cos σ * Real.cosh t ≤ ‖Complex.cosh ((t : ℂ) + σ * I)‖ :=
        norm_cosh_ge hσ'.le t
      rw [hσc] at hm
      calc ‖Complex.cosh ((t : ℂ) + σ * I)‖ ^ (-(α + 3))
          ≤ (Real.cos a' * Real.cosh t) ^ (-(α + 3)) :=
            Real.rpow_le_rpow_of_nonpos (mul_pos hc (Real.cosh_pos t)) hm (by linarith)
        _ = Real.cos a' ^ (-(α + 3)) * Real.cosh t ^ (-(α + 3)) :=
            Real.mul_rpow hc.le (Real.cosh_pos t).le
    have hB : ‖(1 + (u : ℂ) * Complex.sinh ((t : ℂ) + σ * I) ^ 2) ^ (-(1 / 2 : ℂ))‖ ≤
        Real.cos a' ^ (-1 : ℝ) := by
      rw [show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring, norm_cpow_real]
      have h1 := norm_one_add_mul_sinh_sq_ge hu0 hu1 hσ' t
      rw [hσc] at h1
      calc ‖1 + (u : ℂ) * Complex.sinh ((t : ℂ) + σ * I) ^ 2‖ ^ (-(1 / 2 : ℝ))
          ≤ (Real.cos a' ^ 2) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (pow_pos hc 2) h1 (by norm_num)
        _ = Real.cos a' ^ (-1 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
            norm_num
    have hC : ‖1 + (q : ℂ) * Complex.cosh ((t : ℂ) + σ * I) ^ 2 /
        (Complex.cosh ((t : ℂ) + σ * I) ^ 2 - (x : ℂ))‖ ≤
        1 + Q₀ * (2 + Real.cos a' ^ 2 / (x₁ - Real.cos a' ^ 2)) := by
      have hw := norm_cosh_sq_sub_ge (a' := σ) hx0.le hx1.le t
      rw [hσc] at hw
      have hne : Complex.cosh ((t : ℂ) + σ * I) ^ 2 - (x : ℂ) ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hw
        linarith
      have hg : (q : ℂ) * Complex.cosh ((t : ℂ) + σ * I) ^ 2 /
          (Complex.cosh ((t : ℂ) + σ * I) ^ 2 - (x : ℂ))
          = (q : ℂ) * (1 + (x : ℂ) / (Complex.cosh ((t : ℂ) + σ * I) ^ 2 - (x : ℂ))) := by
        field_simp
        ring
      have hgn : ‖1 + (x : ℂ) / (Complex.cosh ((t : ℂ) + σ * I) ^ 2 - (x : ℂ))‖ ≤
          1 + x / (x - Real.cos a' ^ 2) := by
        calc ‖1 + (x : ℂ) / (Complex.cosh ((t : ℂ) + σ * I) ^ 2 - (x : ℂ))‖
            ≤ ‖(1 : ℂ)‖ + ‖(x : ℂ) / (Complex.cosh ((t : ℂ) + σ * I) ^ 2 - (x : ℂ))‖ :=
              norm_add_le _ _
          _ = 1 + x / ‖Complex.cosh ((t : ℂ) + σ * I) ^ 2 - (x : ℂ)‖ := by
              rw [norm_one, norm_div, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg hx0.le]
          _ ≤ 1 + x / (x - Real.cos a' ^ 2) := by
              linarith [div_le_div_of_nonneg_left hx0.le hxd hw]
      have hxe : x / (x - Real.cos a' ^ 2) ≤ 1 + Real.cos a' ^ 2 / (x₁ - Real.cos a' ^ 2) := by
        have e : x / (x - Real.cos a' ^ 2) = 1 + Real.cos a' ^ 2 / (x - Real.cos a' ^ 2) := by
          field_simp
          ring
        rw [e]
        have : Real.cos a' ^ 2 / (x - Real.cos a' ^ 2) ≤
            Real.cos a' ^ 2 / (x₁ - Real.cos a' ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hxd1 (by linarith)
        linarith
      have hgb : ‖1 + (x : ℂ) / (Complex.cosh ((t : ℂ) + σ * I) ^ 2 - (x : ℂ))‖ ≤
          2 + Real.cos a' ^ 2 / (x₁ - Real.cos a' ^ 2) := by linarith
      rw [hg]
      calc ‖1 + (q : ℂ) * (1 + (x : ℂ) / (Complex.cosh ((t : ℂ) + σ * I) ^ 2 - (x : ℂ)))‖
          ≤ ‖(1 : ℂ)‖ + ‖(q : ℂ) * (1 + (x : ℂ) / (Complex.cosh ((t : ℂ) + σ * I) ^ 2 -
              (x : ℂ)))‖ := norm_add_le _ _
        _ = 1 + |q| * ‖1 + (x : ℂ) / (Complex.cosh ((t : ℂ) + σ * I) ^ 2 - (x : ℂ))‖ := by
              rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 1 + Q₀ * (2 + Real.cos a' ^ 2 / (x₁ - Real.cos a' ^ 2)) := by
              have := mul_le_mul hq hgb (norm_nonneg _) hQ0
              linarith
    have hT := bkx_cosh_rpow_le (s := α + 3) (t := t) hs
    have hcc : Real.cos a' ^ (-(α + 3)) * Real.cos a' ^ (-1 : ℝ) =
        Real.cos a' ^ (-(α + 4)) := by
      rw [← Real.rpow_add hc]
      congr 1
      ring
    have hK0 : 0 ≤ Real.cos a' ^ (-(α + 4)) * (1 + Q₀ * (2 + Real.cos a' ^ 2 /
        (x₁ - Real.cos a' ^ 2))) := mul_nonneg (Real.rpow_nonneg hc.le _) hM0
    calc ‖bartkyIntegrandC α q u x ((t : ℂ) + σ * I)‖
        = ‖Complex.cosh ((t : ℂ) + σ * I) ^ (-((α : ℂ) + 3))‖ *
            ‖(1 + (u : ℂ) * Complex.sinh ((t : ℂ) + σ * I) ^ 2) ^ (-(1 / 2 : ℂ))‖ *
            ‖1 + (q : ℂ) * Complex.cosh ((t : ℂ) + σ * I) ^ 2 /
              (Complex.cosh ((t : ℂ) + σ * I) ^ 2 - (x : ℂ))‖ := by
          unfold bartkyIntegrandC
          rw [norm_mul, norm_mul]
      _ ≤ (Real.cos a' ^ (-(α + 3)) * Real.cosh t ^ (-(α + 3))) *
            Real.cos a' ^ (-1 : ℝ) * (1 + Q₀ * (2 + Real.cos a' ^ 2 / (x₁ - Real.cos a' ^ 2))) := by
          apply mul_le_mul (mul_le_mul hA hB (norm_nonneg _) (by positivity))
            hC (norm_nonneg _)
          exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hc.le _)
            (Real.rpow_nonneg (Real.cosh_pos t).le _)) (Real.rpow_nonneg hc.le _)
      _ = (Real.cos a' ^ (-(α + 4)) * (1 + Q₀ * (2 + Real.cos a' ^ 2 /
            (x₁ - Real.cos a' ^ 2)))) * Real.cosh t ^ (-(α + 3)) := by
          rw [← hcc]
          ring
      _ ≤ (Real.cos a' ^ (-(α + 4)) * (1 + Q₀ * (2 + Real.cos a' ^ 2 /
            (x₁ - Real.cos a' ^ 2)))) * (2 ^ (α + 3) * Real.exp (-(α + 3) * |t|)) :=
          mul_le_mul_of_nonneg_left hT hK0
      _ = (Real.cos a' ^ (-(α + 4)) * (1 + Q₀ * (2 + Real.cos a' ^ 2 /
            (x₁ - Real.cos a' ^ 2))) * 2 ^ (α + 3)) * Real.exp (-(α + 3) * |t|) := by
          ring
  -- integrate
  have hint := (bkx_integrable_exp_abs hs).const_mul
    (Real.cos a' ^ (-(α + 4)) * (1 + Q₀ * (2 + Real.cos a' ^ 2 / (x₁ - Real.cos a' ^ 2))) *
        2 ^ (α + 3))
  calc ∫ t : ℝ, ‖bartkyIntegrandC α q u x ((t : ℂ) + σ * I)‖
      ≤ ∫ t : ℝ, (Real.cos a' ^ (-(α + 4)) * (1 + Q₀ * (2 + Real.cos a' ^ 2 /
            (x₁ - Real.cos a' ^ 2))) * 2 ^ (α + 3)) * Real.exp (-(α + 3) * |t|) :=
        MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => norm_nonneg _)
          hint (Filter.Eventually.of_forall hpt)
    _ = (Real.cos a' ^ (-(α + 4)) * (1 + Q₀ * (2 + Real.cos a' ^ 2 /
            (x₁ - Real.cos a' ^ 2))) * 2 ^ (α + 3)) * (2 / (α + 3)) := by
          rw [MeasureTheory.integral_const_mul, bkx_integral_exp_abs hs]
    _ = bartkyLineConst α a' x₁ Q₀ := by
          have h2 : (2 : ℝ) ^ (α + 4) = 2 ^ (α + 3) * 2 := by
            rw [show α + 4 = (α + 3) + 1 by ring, Real.rpow_add (by norm_num), Real.rpow_one]
          unfold bartkyLineConst
          rw [h2]
          ring

/-- Exponential decay is dominated by the inverse square. -/
private lemma bkx_exp_neg_mul_le_pow {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 ≤ t → Real.exp (-c * t) ≤ K * (1 + t) ^ (-2 : ℝ) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min 1 (c / 2) := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact lt_min one_pos (by positivity)
  have hm1 : m ≤ 1 := hm ▸ min_le_left _ _
  have hm2 : m ≤ c / 2 := hm ▸ min_le_right _ _
  refine ⟨(m ^ 2)⁻¹, by positivity, fun t ht => ?_⟩
  have h1 : m * (1 + t) ≤ Real.exp (c * t / 2) := by
    have := Real.add_one_le_exp (c * t / 2)
    nlinarith
  rw [Real.rpow_neg (by positivity), Real.rpow_two, ← mul_inv, neg_mul, Real.exp_neg]
  apply inv_anti₀ (by positivity)
  calc m ^ 2 * (1 + t) ^ 2 = (m * (1 + t)) ^ 2 := by ring
    _ ≤ Real.exp (c * t / 2) ^ 2 := by gcongr
    _ = Real.exp (c * t) := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring

/-- Polynomial decay `(1 + |Re β|)^{-2}` on closed sub-strips, uniformly in the parameters. -/
private lemma bkx_exists_pow {α : ℝ} (hα : -3 < α) {a' : ℝ}
    (ha' : a' < π / 2) {x₁ x₂ Q₀ : ℝ} (hx₁ : 0 < x₁) (hx₂ : x₂ < 1) :
    ∃ B : ℝ, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc x₁ x₂, ∀ q : ℝ, |q| ≤ Q₀ →
      ∀ β : ℂ, |β.im| ≤ a' → 1 ≤ |β.re| →
        ‖bartkyIntegrandC α q u x β‖ ≤ B * (1 + |β.re|) ^ (-2 : ℝ) := by
  obtain ⟨C, hC⟩ := norm_bartkyIntegrandC_le hα ha' (Q₀ := Q₀) hx₁ hx₂
  obtain ⟨K, hK0, hK⟩ := bkx_exp_neg_mul_le_pow (show 0 < α + 3 by linarith)
  refine ⟨max C 0 * K, fun u hu x hx q hq β hb ha => ?_⟩
  calc ‖bartkyIntegrandC α q u x β‖ ≤ C * Real.exp (-(α + 3) * |β.re|) := hC u hu x hx q hq β hb ha
    _ ≤ max C 0 * Real.exp (-(α + 3) * |β.re|) := by
        gcongr; exact le_max_left _ _
    _ ≤ max C 0 * (K * (1 + |β.re|) ^ (-2 : ℝ)) := by
        gcongr; exact hK _ (abs_nonneg _)
    _ = max C 0 * K * (1 + |β.re|) ^ (-2 : ℝ) := by ring



/-- `bartkyPoleHeight` is antitone in `x`. -/
private lemma bkx_poleHeight_le {x₁ x : ℝ} (h : x₁ ≤ x) :
    bartkyPoleHeight x ≤ bartkyPoleHeight x₁ :=
  Real.arccos_le_arccos (Real.sqrt_le_sqrt h)

/-- Pole correction at `+ i θ` and `- i θ` with the residues `∓ i Q`: both equal `2π Q/(E - 1)`. -/
private lemma bkx_pc_pos (h θ Q : ℝ) (hh : 0 < h) (hθ : 0 < θ) :
    poleCorrection h ((θ : ℂ) * Complex.I) (-Complex.I * Q) =
      ((2 * π * Q / (Real.exp (2 * π * θ / h) - 1) : ℝ) : ℂ) := by
  have hE : 1 < Real.exp (2 * π * θ / h) := Real.one_lt_exp_iff.mpr (by positivity)
  have hexp : Complex.exp (2 * π * Complex.I * ((θ : ℂ) * Complex.I) / h) =
      ((Real.exp (2 * π * θ / h))⁻¹ : ℝ) := by
    rw [show (2 * π * Complex.I * ((θ : ℂ) * Complex.I) / h : ℂ) =
      ((-(2 * π * θ / h) : ℝ) : ℂ) by
        push_cast; linear_combination (2 * (π : ℂ) * θ / h) * Complex.I_sq,
      ← Complex.ofReal_exp, Real.exp_neg]
  unfold poleCorrection
  simp only [show 0 < (((θ : ℂ) * Complex.I)).im by simpa using hθ, ↓reduceIte]
  rw [hexp]
  have e1 : (2 * π * Complex.I * (-Complex.I * Q) : ℂ) = ((2 * π * Q : ℝ) : ℂ) := by
    push_cast; linear_combination (-(2 * (π : ℂ) * Q)) * Complex.I_sq
  rw [e1]
  have hne : (1 : ℝ) - (Real.exp (2 * π * θ / h))⁻¹ ≠ 0 := by
    have : (Real.exp (2 * π * θ / h))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hE
    linarith
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  congr 1
  have h1 : Real.exp (2 * π * θ / h) - 1 ≠ 0 := by linarith
  have h2 : Real.exp (2 * π * θ / h) ≠ 0 := by positivity
  field_simp

private lemma bkx_pc_neg (h θ Q : ℝ) (hh : 0 < h) (hθ : 0 < θ) :
    poleCorrection h (-((θ : ℂ) * Complex.I)) (Complex.I * Q) =
      ((2 * π * Q / (Real.exp (2 * π * θ / h) - 1) : ℝ) : ℂ) := by
  have hE : 1 < Real.exp (2 * π * θ / h) := Real.one_lt_exp_iff.mpr (by positivity)
  have hexp : Complex.exp (-2 * π * Complex.I * (-((θ : ℂ) * Complex.I)) / h) =
      ((Real.exp (2 * π * θ / h))⁻¹ : ℝ) := by
    rw [show (-2 * π * Complex.I * (-((θ : ℂ) * Complex.I)) / h : ℂ) =
      ((-(2 * π * θ / h) : ℝ) : ℂ) by
        push_cast; linear_combination (2 * (π : ℂ) * θ / h) * Complex.I_sq,
      ← Complex.ofReal_exp, Real.exp_neg]
  unfold poleCorrection
  simp only [show ¬ 0 < ((-((θ : ℂ) * Complex.I))).im by simpa using hθ.le, ↓reduceIte]
  rw [hexp]
  have e1 : (2 * π * Complex.I * (Complex.I * Q) : ℂ) = ((-(2 * π * Q) : ℝ) : ℂ) := by
    push_cast; linear_combination (2 * (π : ℂ) * Q) * Complex.I_sq
  rw [e1]
  have hne : (1 : ℝ) - (Real.exp (2 * π * θ / h))⁻¹ ≠ 0 := by
    have : (Real.exp (2 * π * θ / h))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hE
    linarith
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    ← Complex.ofReal_neg]
  congr 1
  have h1 : Real.exp (2 * π * θ / h) - 1 ≠ 0 := by linarith
  have h2 : Real.exp (2 * π * θ / h) ≠ 0 := by positivity
  field_simp

/-- **Bartky trapezoid error with an explicit constant** (strengthens
`Pizzetti.Limb.bartky_trapezoid_error`, same hypotheses, `C = bartkyLineConst α a' x₁ Q₀`).

Proof plan: copy the proof of `Pizzetti.Limb.bartky_trapezoid_error` (Bartky.lean:1208-1310)
and replace the existential `M` of `exists_integral_norm_bartkyIntegrandC_le` by
`integral_norm_bartkyIntegrandC_le` (`cos² a' < x₁` from `bartkyPoleHeight x₁ < a'`:
`Real.arccos_lt_iff`-type, `Real.cos_lt_cos_of_nonneg_of_le_pi`, `Real.cos_arccos`,
`Real.sq_sqrt`). The private helpers of Bartky.lean (`poleCorrection_pos_eq`, ...) must be
re-proved locally or the public lemmas used. -/
theorem bartky_trapezoid_error_explicit {α : ℝ} (hα : -3 < α) {x₁ x₂ Q₀ a' : ℝ} (hx₁ : 0 < x₁)
    (hx₁₂ : x₁ ≤ x₂) (hx₂ : x₂ < 1) (ha'₁ : bartkyPoleHeight x₁ < a') (ha'₂ : a' < π / 2) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc x₁ x₂, ∀ q : ℝ, |q| ≤ Q₀ → ∀ h : ℝ, 0 < h →
      |h / 2 * ∑' n : ℤ, bartkyIntegrand α q u x (n * h) - K_bartky α q u x -
          bartkyPoleCorrection α q u x h| ≤
        bartkyLineConst α a' x₁ Q₀ / (Real.exp (2 * π * a' / h) - 1) := by
  have ha'0 : 0 < a' := lt_of_le_of_lt (Real.arccos_nonneg _) ha'₁
  have hcos : Real.cos a' ^ 2 < x₁ := by
    have hsx1 : Real.sqrt x₁ ≤ 1 := by
      have := Real.sqrt_le_sqrt (le_of_lt (lt_of_le_of_lt hx₁₂ hx₂))
      rwa [Real.sqrt_one] at this
    have h1 : Real.cos a' < Real.cos (bartkyPoleHeight x₁) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) (by linarith [Real.pi_pos]) ha'₁
    rw [bartkyPoleHeight, Real.cos_arccos (by linarith [Real.sqrt_nonneg x₁]) hsx1]
      at h1
    have hc0 : 0 ≤ Real.cos a' :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ha'₂.le⟩
    have hsq := Real.sq_sqrt hx₁.le
    nlinarith [Real.sqrt_nonneg x₁]
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, bartkyLineConst α a' x₁ Q₀ = M := ⟨_, rfl⟩
  rw [hMdef]
  have hM : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc x₁ x₂, ∀ q : ℝ, |q| ≤ Q₀ →
      ∀ s : ℝ, |s| = a' →
        ∫ t : ℝ, ‖bartkyIntegrandC α q u x ((t : ℂ) + (s : ℂ) * Complex.I)‖ ≤ M := by
    intro u hu x hx q hq s hs
    rw [← hMdef]
    exact integral_norm_bartkyIntegrandC_le hα ha'0 ha'₂ hcos hx.1
      (lt_of_le_of_lt hx.2 hx₂) hu.1 hu.2 hq hs
  intro u hu x hx q hq h hh
  obtain ⟨hu0, hu1⟩ := hu
  have hx0 : 0 < x := lt_of_lt_of_le hx₁ hx.1
  have hx1 : x < 1 := lt_of_le_of_lt hx.2 hx₂
  have hsx1 : Real.sqrt x < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt hx0.le hx1
  have hθ : bartkyPoleHeight x ≤ bartkyPoleHeight x₁ := bkx_poleHeight_le hx.1
  have hθ0 : 0 < bartkyPoleHeight x := Real.arccos_pos.mpr hsx1
  have hθ2 : bartkyPoleHeight x < π / 2 := Real.arccos_lt_pi_div_two.mpr (Real.sqrt_pos.mpr hx0)
  obtain ⟨gp, hgp1, hgp2, hgp3⟩ := bartkyIntegrandC_simplePole_pos α q hu0 hu1 hx0 hx1
  obtain ⟨gn, hgn1, hgn2, hgn3⟩ := bartkyIntegrandC_simplePole_neg α q hu0 hu1 hx0 hx1
  set θ := bartkyPoleHeight x with hθdef
  set Q := bartkyResidueConst α q u x with hQ
  set f := bartkyIntegrandC α q u x with hf
  have hpim : (((θ : ℂ) * Complex.I)).im = θ := by simp
  have hnim : ((-((θ : ℂ) * Complex.I))).im = -θ := by simp
  have hne : ((θ : ℂ) * Complex.I) ≠ -((θ : ℂ) * Complex.I) := by
    intro h'
    have := congrArg Complex.im h'
    rw [hpim, hnim] at this
    linarith
  set r : ℂ → ℂ := fun p => if p = (θ : ℂ) * Complex.I then -Complex.I * Q else Complex.I * Q
    with hr
  have hrp : r ((θ : ℂ) * Complex.I) = -Complex.I * Q := by simp [hr]
  have hrn : r (-((θ : ℂ) * Complex.I)) = Complex.I * Q := by
    simp [hr, Ne.symm hne]
  have hP : ∀ p ∈ ({(θ : ℂ) * Complex.I, -((θ : ℂ) * Complex.I)} : Finset ℂ),
      p.im ≠ 0 ∧ |p.im| < π / 2 := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · rw [hpim]; exact ⟨hθ0.ne', by rw [abs_of_pos hθ0]; exact hθ2⟩
    · rw [Finset.mem_singleton.mp hp, hnim]
      exact ⟨by linarith, by rw [abs_neg, abs_of_pos hθ0]; exact hθ2⟩
  have hdiff : DifferentiableOn ℂ f (strip (π / 2) \
      (({(θ : ℂ) * Complex.I, -((θ : ℂ) * Complex.I)} : Finset ℂ) : Set ℂ)) := by
    have := differentiableOn_bartkyIntegrandC α q hu0 hu1 hx0 hx1
    simpa using this
  have hpole : ∀ p ∈ ({(θ : ℂ) * Complex.I, -((θ : ℂ) * Complex.I)} : Finset ℂ),
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ g p = r p ∧
        ∀ᶠ z in nhdsWithin p {p}ᶜ, f z = g z / (z - p) := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨gp, hgp1, by rw [hgp2, hrp], hgp3⟩
    · rw [Finset.mem_singleton.mp hp]
      refine ⟨gn, hgn1, by rw [hgn2, hrn], ?_⟩
      filter_upwards [hgn3] with z hz
      rw [hz, sub_neg_eq_add]
  have hdec : ∀ a'' < π / 2, ∃ C b R : ℝ, 1 < b ∧ ∀ z : ℂ, |z.im| ≤ a'' → R ≤ |z.re| →
      ‖f z‖ ≤ C * (1 + |z.re|) ^ (-b) := by
    intro a'' ha''
    obtain ⟨B, hB⟩ := bkx_exists_pow (Q₀ := Q₀) hα ha'' hx₁ hx₂
    exact ⟨B, 2, 1, by norm_num, fun z hz hR => hB u ⟨hu0, hu1⟩ x hx q hq z hz hR⟩
  have hsP : ∀ p ∈ ({(θ : ℂ) * Complex.I, -((θ : ℂ) * Complex.I)} : Finset ℂ), |p.im| < a' := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · rw [hpim, abs_of_pos hθ0]; linarith
    · rw [Finset.mem_singleton.mp hp, hnim, abs_neg, abs_of_pos hθ0]; linarith
  have key := norm_trapezoidSum_sub_integral_sub_poleCorrection_le_of_height
    (f := f) (a := π / 2) (M := M) (h := h) (s := a') (P := {(θ : ℂ) * Complex.I,
      -((θ : ℂ) * Complex.I)}) (r := r) (by positivity) hh hP hdiff hpole hdec ha'0 ha'₂ hsP
    (hM u ⟨hu0, hu1⟩ x hx q hq a' (abs_of_pos ha'0))
    (hM u ⟨hu0, hu1⟩ x hx q hq (-a') (by rw [abs_neg, abs_of_pos ha'0]))
  rw [Finset.sum_pair hne, hrp, hrn, bkx_pc_pos h θ Q hh hθ0,
    bkx_pc_neg h θ Q hh hθ0] at key
  have hS : trapezoidSum f h = ((h * ∑' n : ℤ, bartkyIntegrand α q u x (n * h) : ℝ) : ℂ) := by
    unfold trapezoidSum
    rw [Complex.ofReal_mul, Complex.ofReal_tsum]
    congr 1
    refine tsum_congr fun n => ?_
    exact bartkyIntegrandC_ofReal α q hu0 hx1 _
  have hI : (∫ t : ℝ, f t) = ((2 * K_bartky α q u x : ℝ) : ℂ) := by
    have : ∀ t : ℝ, f t = ((bartkyIntegrand α q u x t : ℝ) : ℂ) :=
      fun t => bartkyIntegrandC_ofReal α q hu0 hx1 t
    simp_rw [this]
    rw [integral_complex_ofReal, K_bartky_eq_half_integral]
    congr 1
    ring
  have hPC : (bartkyPoleCorrection α q u x h) = 2 * π * Q / (Real.exp (2 * π * θ / h) - 1) := rfl
  rw [hS, hI] at key
  have hcomb : (((h * ∑' n : ℤ, bartkyIntegrand α q u x (n * h) : ℝ) : ℂ) -
      ((2 * K_bartky α q u x : ℝ) : ℂ) -
      (((2 * π * Q / (Real.exp (2 * π * θ / h) - 1) : ℝ) : ℂ) +
        ((2 * π * Q / (Real.exp (2 * π * θ / h) - 1) : ℝ) : ℂ))) =
      ((2 * (h / 2 * ∑' n : ℤ, bartkyIntegrand α q u x (n * h) - K_bartky α q u x -
        bartkyPoleCorrection α q u x h) : ℝ) : ℂ) := by
    rw [hPC]; push_cast; ring
  rw [hcomb, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two] at key
  have hD : 0 < Real.exp (2 * π * a' / h) - 1 := by
    have : 1 < Real.exp (2 * π * a' / h) := Real.one_lt_exp_iff.mpr (by positivity)
    linarith
  have : 2 * |h / 2 * ∑' n : ℤ, bartkyIntegrand α q u x (n * h) - K_bartky α q u x -
      bartkyPoleCorrection α q u x h| ≤ 2 * (M / (Real.exp (2 * π * a' / h) - 1)) := by
    rw [← mul_div_assoc]; exact key
  linarith

/-- **Tail of the code's finite half-line rule**: for `N ≥ 1`,
`|Σ_{n<N} w_n f(nh) - (h/2) Σ_{n∈ℤ} f(nh)| ≤ bartkyTailConst α x₂ Q₀ h N`, `w₀ = h/2`, `w_n = h`
(`_trap.py:66-67`), `f = bartkyIntegrand α q u x` (even), `u ≥ 0`, `0 < x ≤ x₂ < 1`, `|q| ≤ Q₀`.

Proof plan: evenness (`Pizzetti.Limb.bartkyIntegrand_neg`) and
`tsum_of_nat_of_neg_add_one` give `(h/2) Σ_ℤ f(nh) = (h/2) f 0 + h Σ_{n≥1} f(nh)`; the
difference is `h Σ_{n ≥ N} f(nh)` (`Summable.sum_add_tsum_nat_add`); pointwise
`|f β| ≤ 2^{α+3} e^{-(α+3)β} (1 + Q₀/(1 - x₂))` for `β ≥ 0` (`1/√(1 + u sinh²) ≤ 1`,
`cosh²/(cosh² - x) ≤ 1/(1 - x)` as `cosh² ≥ 1`, `exp β/2 ≤ cosh β`); geometric series
`Σ_{n≥N} e^{-(α+3)nh} = e^{-(α+3)Nh}/(1 - e^{-(α+3)h})` (`tsum_geometric_of_lt_one`,
`summable_geometric_of_lt_one`, `Summable.of_norm_bounded`). -/
theorem abs_codeSum_sub_tsum_le {α u x x₂ q Q₀ h : ℝ} (hα : -3 < α) (hu : 0 ≤ u) (hx0 : 0 < x)
    (hx : x ≤ x₂) (hx₂ : x₂ < 1) (hq : |q| ≤ Q₀) (hh : 0 < h) {N : ℕ} (hN : 1 ≤ N) :
    |∑ n ∈ Finset.range N, codeWeight h n * bartkyIntegrand α q u x (n * h) -
        h / 2 * ∑' n : ℤ, bartkyIntegrand α q u x (n * h)| ≤ bartkyTailConst α x₂ Q₀ h N := by
  have hs : 0 < α + 3 := by linarith
  have hx2 : 0 < 1 - x₂ := by linarith
  have hQ0 : 0 ≤ Q₀ := le_trans (abs_nonneg q) hq
  have hdiv0 : 0 ≤ Q₀ / (1 - x₂) := div_nonneg hQ0 hx2.le
  -- pointwise bound on the integrand for `β ≥ 0`
  have hpt : ∀ β : ℝ, 0 ≤ β → |bartkyIntegrand α q u x β| ≤
      2 ^ (α + 3) * (1 + Q₀ / (1 - x₂)) * Real.exp (-(α + 3) * β) := by
    intro β hβ
    have hch := Real.cosh_pos β
    have hcs : 1 ≤ Real.cosh β ^ 2 := by
      rw [Real.cosh_sq]
      nlinarith [sq_nonneg (Real.sinh β)]
    have hden : 0 < Real.cosh β ^ 2 - x := by linarith
    have hg0 : 0 ≤ Real.cosh β ^ 2 / (Real.cosh β ^ 2 - x) := div_nonneg (sq_nonneg _) hden.le
    have hg1 : Real.cosh β ^ 2 / (Real.cosh β ^ 2 - x) ≤ 1 / (1 - x₂) := by
      rw [div_le_div_iff₀ hden hx2]
      nlinarith [mul_nonneg (sub_nonneg.mpr hcs) (by linarith : (0:ℝ) ≤ x₂)]
    have hsq : 1 ≤ Real.sqrt (1 + u * Real.sinh β ^ 2) := by
      rw [Real.one_le_sqrt]
      nlinarith [mul_nonneg hu (sq_nonneg (Real.sinh β))]
    have hB : 1 / Real.sqrt (1 + u * Real.sinh β ^ 2) ≤ 1 :=
      (div_le_one (by linarith)).mpr hsq
    have hB0' : 0 ≤ 1 / Real.sqrt (1 + u * Real.sinh β ^ 2) := by positivity
    have hq1 : |1 + q * (Real.cosh β ^ 2 / (Real.cosh β ^ 2 - x))| ≤ 1 + Q₀ / (1 - x₂) := by
      have h1 := mul_le_mul hq hg1 hg0 hQ0
      have h2 := abs_add_le (1 : ℝ) (q * (Real.cosh β ^ 2 / (Real.cosh β ^ 2 - x)))
      rw [abs_one, abs_mul, abs_of_nonneg hg0] at h2
      have h3 : Q₀ * (1 / (1 - x₂)) = Q₀ / (1 - x₂) := by ring
      linarith
    have hcpow := bkx_cosh_rpow_le (s := α + 3) (t := β) hs
    rw [abs_of_nonneg hβ] at hcpow
    have hcpow0 : 0 ≤ Real.cosh β ^ (-(α + 3)) := Real.rpow_nonneg hch.le _
    have hF : bartkyIntegrand α q u x β = Real.cosh β ^ (-(α + 3)) *
        (1 / Real.sqrt (1 + u * Real.sinh β ^ 2)) *
        (1 + q * (Real.cosh β ^ 2 / (Real.cosh β ^ 2 - x))) := by
      unfold bartkyIntegrand
      ring
    rw [hF, abs_mul, abs_mul, abs_of_nonneg hcpow0, abs_of_nonneg hB0']
    calc Real.cosh β ^ (-(α + 3)) * (1 / Real.sqrt (1 + u * Real.sinh β ^ 2)) *
          |1 + q * (Real.cosh β ^ 2 / (Real.cosh β ^ 2 - x))|
        ≤ Real.cosh β ^ (-(α + 3)) * 1 * (1 + Q₀ / (1 - x₂)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hB hcpow0) hq1 (abs_nonneg _)
          exact mul_nonneg hcpow0 zero_le_one
      _ ≤ 2 ^ (α + 3) * Real.exp (-(α + 3) * β) * (1 + Q₀ / (1 - x₂)) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right hcpow (by linarith)
      _ = 2 ^ (α + 3) * (1 + Q₀ / (1 - x₂)) * Real.exp (-(α + 3) * β) := by ring
  have hr0 : 0 < Real.exp (-(α + 3) * h) := Real.exp_pos _
  have hr1 : Real.exp (-(α + 3) * h) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hs hh])
  -- geometric bound on the nodes
  have hGb : ∀ n : ℕ, ‖bartkyIntegrand α q u x ((n : ℝ) * h)‖ ≤
      2 ^ (α + 3) * (1 + Q₀ / (1 - x₂)) * Real.exp (-(α + 3) * h) ^ n := by
    intro n
    rw [Real.norm_eq_abs]
    refine (hpt _ (mul_nonneg (Nat.cast_nonneg n) hh.le)).trans (le_of_eq ?_)
    rw [← Real.exp_natCast_mul, show -(α + 3) * ((n : ℝ) * h) = (n : ℝ) * (-(α + 3) * h) by ring]
  have hSG : Summable (fun n : ℕ => bartkyIntegrand α q u x ((n : ℝ) * h)) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0.le hr1).mul_left _) hGb
  -- evenness: the negative half of the ℤ-sum is the positive one shifted by one
  have hevn : ∀ n : ℕ, bartkyIntegrand α q u x (((-((n : ℤ) + 1) : ℤ) : ℝ) * h) =
      bartkyIntegrand α q u x (((n + 1 : ℕ) : ℝ) * h) := by
    intro n
    rw [show (((-((n : ℤ) + 1) : ℤ) : ℝ) * h) = -(((n + 1 : ℕ) : ℝ) * h) by push_cast; ring,
      bartkyIntegrand_neg]
  have hS1 : Summable (fun n : ℕ => bartkyIntegrand α q u x (((n : ℤ) : ℝ) * h)) := by
    simpa only [Int.cast_natCast] using hSG
  have hS2 : Summable (fun n : ℕ => bartkyIntegrand α q u x (((-((n : ℤ) + 1) : ℤ) : ℝ) * h)) :=
    ((summable_nat_add_iff 1).mpr hSG).congr (fun n => (hevn n).symm)
  have hZ : ∑' n : ℤ, bartkyIntegrand α q u x ((n : ℝ) * h) =
      (∑' n : ℕ, bartkyIntegrand α q u x ((n : ℝ) * h)) +
        ∑' n : ℕ, bartkyIntegrand α q u x (((n + 1 : ℕ) : ℝ) * h) := by
    have e1 : ∑' n : ℕ, bartkyIntegrand α q u x (((n : ℤ) : ℝ) * h) =
        ∑' n : ℕ, bartkyIntegrand α q u x ((n : ℝ) * h) :=
      tsum_congr (fun n => by rw [Int.cast_natCast])
    have e2 : ∑' n : ℕ, bartkyIntegrand α q u x (((-((n : ℤ) + 1) : ℤ) : ℝ) * h) =
        ∑' n : ℕ, bartkyIntegrand α q u x (((n + 1 : ℕ) : ℝ) * h) :=
      tsum_congr hevn
    rw [tsum_of_nat_of_neg_add_one
      (f := fun n : ℤ => bartkyIntegrand α q u x ((n : ℝ) * h)) hS1 hS2, e1, e2]
  have hA0 := hSG.tsum_eq_zero_add
  have hZ' : ∑' n : ℤ, bartkyIntegrand α q u x ((n : ℝ) * h) =
      2 * (∑' n : ℕ, bartkyIntegrand α q u x ((n : ℝ) * h)) -
        bartkyIntegrand α q u x (((0 : ℕ) : ℝ) * h) := by
    rw [hZ]
    linarith
  -- the code's sum is a weighted sum with the half weight at `n = 0`
  have hcw : ∀ M : ℕ, 1 ≤ M →
      ∑ n ∈ Finset.range M, codeWeight h n * bartkyIntegrand α q u x ((n : ℝ) * h) =
        h * ∑ n ∈ Finset.range M, bartkyIntegrand α q u x ((n : ℝ) * h) -
          h / 2 * bartkyIntegrand α q u x (((0 : ℕ) : ℝ) * h) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => norm_num [codeWeight]; ring
    | succ k hk ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, codeWeight, if_neg (by omega)]
      ring
  have hsplit := hSG.sum_add_tsum_nat_add N
  have hbd : ‖∑' i : ℕ, bartkyIntegrand α q u x (((i + N : ℕ) : ℝ) * h)‖ ≤
      2 ^ (α + 3) * (1 + Q₀ / (1 - x₂)) * Real.exp (-(α + 3) * h) ^ N *
        (1 - Real.exp (-(α + 3) * h))⁻¹ := by
    apply tsum_of_norm_bounded
      ((hasSum_geometric_of_lt_one hr0.le hr1).mul_left
        (2 ^ (α + 3) * (1 + Q₀ / (1 - x₂)) * Real.exp (-(α + 3) * h) ^ N))
    intro i
    refine (hGb (i + N)).trans (le_of_eq ?_)
    rw [pow_add]
    ring
  have hrN : Real.exp (-(α + 3) * N * h) = Real.exp (-(α + 3) * h) ^ N := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  have hD : ∑ n ∈ Finset.range N, codeWeight h n * bartkyIntegrand α q u x ((n : ℝ) * h) -
      h / 2 * ∑' n : ℤ, bartkyIntegrand α q u x ((n : ℝ) * h) =
      -(h * ∑' i : ℕ, bartkyIntegrand α q u x (((i + N : ℕ) : ℝ) * h)) := by
    rw [hZ', hcw N hN]
    linear_combination h * hsplit
  rw [hD, abs_neg, abs_mul, abs_of_pos hh, ← Real.norm_eq_abs]
  calc h * ‖∑' i : ℕ, bartkyIntegrand α q u x (((i + N : ℕ) : ℝ) * h)‖
      ≤ h * (2 ^ (α + 3) * (1 + Q₀ / (1 - x₂)) * Real.exp (-(α + 3) * h) ^ N *
          (1 - Real.exp (-(α + 3) * h))⁻¹) := mul_le_mul_of_nonneg_left hbd hh.le
    _ = bartkyTailConst α x₂ Q₀ h N := by
        unfold bartkyTailConst
        rw [hrN]
        ring

/-- The code's pole term is the Lean pole correction times `x^{α/2+1}`
(`_trap.py:166-171` vs `Pizzetti.Limb.bartkyPoleCorrection`).

Proof plan: `unfold codeCrossCorr bartkyPoleCorrection bartkyResidueConst`;
`x^{α/2+1} x^{-(α+2)/2} = 1` (`Real.rpow_add`, `ring_nf` on the exponent); `e/(1 - e) =
1/(exp(2πθ₀/h) - 1)` with `e = exp(-2πθ₀/h)` (`Real.exp_neg`, `field_simp`; `θ₀ > 0` as
`x < 1`). -/
theorem codeCrossCorr_eq {α q u x h : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (hh : 0 < h) :
    codeCrossCorr q u x (1 - x) h = x ^ (α / 2 + 1) * bartkyPoleCorrection α q u x h := by
  unfold codeCrossCorr bartkyPoleCorrection bartkyResidueConst bartkyPoleHeight
  have hsx : Real.sqrt x < 1 := by
    rw [Real.sqrt_lt' one_pos]
    simpa using hx1
  have hθpos : 0 < Real.arccos (Real.sqrt x) := Real.arccos_pos.mpr hsx
  have hE : 1 < Real.exp (2 * π * Real.arccos (Real.sqrt x) / h) :=
    Real.one_lt_exp_iff.mpr (by positivity)
  have hE0 : Real.exp (2 * π * Real.arccos (Real.sqrt x) / h) ≠ 0 := (Real.exp_pos _).ne'
  have hE1 : Real.exp (2 * π * Real.arccos (Real.sqrt x) / h) - 1 ≠ 0 := by linarith
  have hS : 0 < Real.sqrt ((1 - x) * (1 - u * (1 - x))) := by
    apply Real.sqrt_pos.mpr
    apply mul_pos (by linarith)
    nlinarith
  have hxpow : x ^ (α / 2 + 1) * x ^ (-(α + 2) / 2) = 1 := by
    rw [← Real.rpow_add hx0, show α / 2 + 1 + -(α + 2) / 2 = 0 by ring, Real.rpow_zero]
  have hexp : Real.exp (-2 * π * Real.arccos (Real.sqrt x) / h) /
      (1 - Real.exp (-2 * π * Real.arccos (Real.sqrt x) / h)) =
      1 / (Real.exp (2 * π * Real.arccos (Real.sqrt x) / h) - 1) := by
    rw [show -2 * π * Real.arccos (Real.sqrt x) / h =
      -(2 * π * Real.arccos (Real.sqrt x) / h) by ring, Real.exp_neg]
    have h3 : (1 : ℝ) - (Real.exp (2 * π * Real.arccos (Real.sqrt x) / h))⁻¹ ≠ 0 := by
      rw [sub_ne_zero]
      intro h4
      have : (Real.exp (2 * π * Real.arccos (Real.sqrt x) / h))⁻¹ < 1 :=
        inv_lt_one_of_one_lt₀ hE
      linarith
    field_simp
  rw [mul_div_assoc, hexp]
  have key : x ^ (α / 2 + 1) * (2 * π * (q * x ^ (-(α + 2) / 2) /
      (2 * Real.sqrt ((1 - x) * (1 - u * (1 - x))))) /
      (Real.exp (2 * π * Real.arccos (Real.sqrt x) / h) - 1)) =
      (x ^ (α / 2 + 1) * x ^ (-(α + 2) / 2)) *
      (π * q / Real.sqrt ((1 - x) * (1 - u * (1 - x))) /
        (Real.exp (2 * π * Real.arccos (Real.sqrt x) / h) - 1)) := by
    field_simp
  rw [key, hxpow, one_mul, mul_one_div]

/-- **Explicit error of the code's limb value** `blocked_cross` (one exponent, `N ≥ 1` nodes)
on the limb `0 < p < z`, `1 - p < z < 1 + p`, for `x = 1 - (z - p)² ∈ [x₁, x₂]`,
`|p² - z²| ≤ Q₀` and a line height `θ₀(x₁) < a' < π/2`:
`|codeCrossP - P_α| ≤ (2√k x^{α/2+1}/(α+2)) (C_line/(e^{2πa'/h} - 1) + C_tail(h, N))`.

Proof plan: identify the code's variables (`x = xVar z p`, `kk = kVar z p`,
`kc2 = max (yVar z p) 0 = yVar z p ∈ [0, 1]` on the limb, `c₀ = p² - z²`, `om = 1 - x`: `ring`,
`max_eq_left`); `codeCrossSum α c₀ kc2 x h N = Σ_{n<N} w_n bartkyIntegrand ...` (`unfold`,
`Finset.sum_congr`, `ring`); `codeCrossCorr_eq`; `Pizzetti.P_alpha_eq_K_bartky` (Bridge.lean:32);
then `|Φ (S_N - PC) - Φ K| = |Φ| |S_N - PC - K|`, triangle inequality with
`abs_codeSum_sub_tsum_le` and `bartky_trapezoid_error_explicit`. -/
theorem abs_codeCrossP_sub_P_alpha_le {α z p x₁ x₂ Q₀ a' h : ℝ} (hα : 0 < α) (hp : 0 < p)
    (hpz : p < z) (h1 : 1 - p < z) (h2 : z < 1 + p) (hx₁ : 0 < x₁) (hx1 : x₁ ≤ xVar z p)
    (hx2 : xVar z p ≤ x₂) (hx₂ : x₂ < 1) (hq : |p ^ 2 - z ^ 2| ≤ Q₀)
    (ha'₁ : bartkyPoleHeight x₁ < a') (ha'₂ : a' < π / 2) (hh : 0 < h) {N : ℕ} (hN : 1 ≤ N) :
    |codeCrossP α z p h N - P_alpha α z p| ≤
      2 * Real.sqrt (kVar z p) * xVar z p ^ (α / 2 + 1) / (α + 2) *
        (bartkyLineConst α a' x₁ Q₀ / (Real.exp (2 * π * a' / h) - 1) +
          bartkyTailConst α x₂ Q₀ h N) := by
  have hz : 0 < z := hp.trans hpz
  have hx0 : 0 < xVar z p := lt_of_lt_of_le hx₁ hx1
  have hx1' : xVar z p < 1 := lt_of_le_of_lt hx2 hx₂
  have hx₁₂ : x₁ ≤ x₂ := hx1.trans hx2
  have hzp4 : 0 < 4 * z * p := by positivity
  have hk0 : 0 ≤ kVar z p := by
    unfold kVar
    exact div_nonneg hx0.le hzp4.le
  have hk1 : kVar z p ≤ 1 := by
    unfold kVar
    rw [div_le_one hzp4]
    unfold xVar
    nlinarith [mul_pos (by linarith : (0:ℝ) < z + p - 1) (by linarith : (0:ℝ) < z + p + 1)]
  have hy0 : 0 ≤ yVar z p := by
    unfold yVar
    linarith
  have hy1 : yVar z p ≤ 1 := by
    unfold yVar
    linarith
  have hkc : max (((z - 1) + p) * (z + p + 1) / (4 * z * p)) 0 = yVar z p := by
    have e : ((z - 1) + p) * (z + p + 1) / (4 * z * p) = yVar z p := by
      unfold yVar kVar xVar
      field_simp
      ring
    rw [e, max_eq_left hy0]
  -- the code's variables are the Lean ones
  have hcc : codeCrossP α z p h N = Real.sqrt (kVar z p) *
      (-2 / (α + 2) * xVar z p ^ (α / 2 + 1) *
        codeCrossSum α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) h N -
      -2 / (α + 2) * codeCrossCorr (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) (1 - xVar z p) h) := by
    dsimp only [codeCrossP]
    rw [hkc, show ((1 - z) + p) * ((1 + z) - p) = xVar z p by unfold xVar; ring,
      show (p - z) * (p + z) = p ^ 2 - z ^ 2 by ring,
      show (z - p) * (z - p) = 1 - xVar z p by unfold xVar; ring]
    rfl
  have hSum : codeCrossSum α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) h N =
      ∑ n ∈ Finset.range N, codeWeight h n *
        bartkyIntegrand α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) ((n : ℝ) * h) := by
    unfold codeCrossSum
    refine Finset.sum_congr rfl (fun n _ => ?_)
    unfold bartkyIntegrand
    ring
  have hcorr := codeCrossCorr_eq (α := α) (q := p ^ 2 - z ^ 2) (u := yVar z p)
    (x := xVar z p) (h := h) hx0 hx1' hy0 hy1 hh
  have hP := P_alpha_eq_K_bartky hα hp hpz h1 h2
  have hα3 : -3 < α := by linarith
  have hB := bartky_trapezoid_error_explicit hα3 hx₁ hx₁₂ hx₂ ha'₁ ha'₂ (yVar z p) ⟨hy0, hy1⟩
    (xVar z p) ⟨hx1, hx2⟩ (p ^ 2 - z ^ 2) hq h hh
  have hT := abs_codeSum_sub_tsum_le hα3 hy0 hx0 hx2 hx₂ hq hh hN
  rw [← hSum] at hT
  have htri : |codeCrossSum α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) h N -
      bartkyPoleCorrection α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) h -
      K_bartky α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p)| ≤
      bartkyTailConst α x₂ (Q₀) h N + bartkyLineConst α a' x₁ Q₀ /
        (Real.exp (2 * π * a' / h) - 1) := by
    have e : codeCrossSum α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) h N -
        bartkyPoleCorrection α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) h -
        K_bartky α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) =
        (codeCrossSum α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) h N -
          h / 2 * ∑' n : ℤ, bartkyIntegrand α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) (n * h)) +
        (h / 2 * ∑' n : ℤ, bartkyIntegrand α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) (n * h) -
          K_bartky α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) -
          bartkyPoleCorrection α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) h) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add hT hB)
  have hX0 : 0 ≤ xVar z p ^ (α / 2 + 1) := Real.rpow_nonneg hx0.le _
  have hpos : 0 ≤ Real.sqrt (kVar z p) * (2 / (α + 2)) * xVar z p ^ (α / 2 + 1) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity)) hX0
  have expr : Real.sqrt (kVar z p) *
      (-2 / (α + 2) * xVar z p ^ (α / 2 + 1) *
        codeCrossSum α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) h N -
      -2 / (α + 2) * (xVar z p ^ (α / 2 + 1) *
        bartkyPoleCorrection α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) h)) -
      -(2 * Real.sqrt (kVar z p) * xVar z p ^ (α / 2 + 1) / (α + 2)) *
        K_bartky α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) =
      -(Real.sqrt (kVar z p) * (2 / (α + 2)) * xVar z p ^ (α / 2 + 1)) *
        (codeCrossSum α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) h N -
          bartkyPoleCorrection α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) h -
          K_bartky α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p)) := by
    ring
  rw [hcc, hcorr, hP, expr, abs_mul, abs_neg, abs_of_nonneg hpos]
  calc Real.sqrt (kVar z p) * (2 / (α + 2)) * xVar z p ^ (α / 2 + 1) *
        |codeCrossSum α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) h N -
          bartkyPoleCorrection α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) h -
          K_bartky α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p)|
      ≤ Real.sqrt (kVar z p) * (2 / (α + 2)) * xVar z p ^ (α / 2 + 1) *
          (bartkyTailConst α x₂ Q₀ h N + bartkyLineConst α a' x₁ Q₀ /
            (Real.exp (2 * π * a' / h) - 1)) :=
        mul_le_mul_of_nonneg_left htri hpos
    _ = 2 * Real.sqrt (kVar z p) * xVar z p ^ (α / 2 + 1) / (α + 2) *
          (bartkyLineConst α a' x₁ Q₀ / (Real.exp (2 * π * a' / h) - 1) +
            bartkyTailConst α x₂ Q₀ h N) := by
        ring

end Pizzetti.Ext
