import Pizzetti.Ext.Green
import Pizzetti.Exact.Derivatives
import Pizzetti.Interior.Poly

/-!
# Item 8 (part 3): the Mandel–Agol relation `p² D₁ = λ_d + (2/3) Θ(p - z)`

Paper: `/astro/papers/pizzetti_transit/paper.tex`, Sect. 2.2, lines 184–188 ("In the notation
of Mandel & Agol (2002), this quantity is related to `λ_d` via `p² D₁ = λ_d + (2/3) Θ(p - z)`").
Mandel & Agol (2002, ApJ 580, L171), Sect. 4 and Table 1: inside the stellar disk
`λ_d = λ₂` (Cases III, IX: `0 < z < 1 - p`, `z ≠ p`) and `λ_d = λ₆` (Case X, `z = 0`).
Code: `src/pizzetti/_exact.py:165-198` (`exact_point`, `ldx` = `λ_d + (2/3) Θ(k - z)` via
Bulirsch's `cel`; Agol, Luger & Foreman-Mackey 2020 form). The relation is checked here for the
paper's `D₁` (an interior quantity); the cases `z = p` (Case V, `λ₄`) and the limb (`λ₁`) are not
part of the paper's statement and are left out (see `SKELETON_REPORT_L.md`).

Numerical check (mpmath, 25 digits, `P₁` by 2-D quadrature): `P₁/π = λ₂ + (2/3)Θ(p - z)` at
`(z, p) = (0.3, 0.1), (0.05, 0.1), (0.5, 0.3), (0.2, 0.6), (0.85, 0.1)` to `≤ 2·10⁻²⁶`.

Route: `P₁ = -(1/3) ∫_{s₋}^{s₊} sKernel` (+ `2π/3` for `z < p`, `Pizzetti.Ext.Green`);
`s = s₋ + 4zp sin² θ` turns this into `2(1 - a)^{3/2} ∫_0^{π/2} Δ³ (1 + (q/a)/(1 - n sin² θ))`,
`Δ = √(1 - m sin² θ)`, `m = 4zp/(1 - a) = k⁻²`, `n = (a - b)/a`; then the reductions
`∫ Δ³ = (2(2 - m) E - (1 - m) K)/3` and `∫ Δ³/(1 - n sin²) = (m/n) E + (1 - m/n)(m/n) K
+ (1 - m/n)² Π(n)`.
-/

noncomputable section

open MeasureTheory Real Set

namespace Pizzetti.Ext

open Pizzetti.Exact

/-- Pointwise form of the substitution `s = (z - p)² + 4zp sin²θ` (`s₊ - s₋ = 4zp`) on
`(0, π/2)`: `|8zp sinθ cosθ| sKernel 1 z p s = 2 (1 - (z-p)²)^{3/2} (1 - m sin²θ)^{3/2}
(1 + (q/a)/(1 - n sin²θ))`, with `m = 4zp/(1 - a)`, `n = (a - b)/a`, `q = p² - z²`. -/
private theorem theta_subst_pt {z p θ : ℝ} (hp : 0 < p) (hz : 0 < z) (h1 : z + p < 1)
    (hzp : z ≠ p) (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) :
    |8 * z * p * Real.sin θ * Real.cos θ| •
        sKernel 1 z p ((z - p) ^ 2 + 4 * z * p * Real.sin θ ^ 2) =
      2 * (1 - (z - p) ^ 2) ^ ((3 : ℝ) / 2) *
        ((1 - 4 * z * p / (1 - (z - p) ^ 2) * Real.sin θ ^ 2) ^ ((3 : ℝ) / 2) *
          (1 + (p ^ 2 - z ^ 2) / (z - p) ^ 2 /
            (1 - ((z - p) ^ 2 - (z + p) ^ 2) / (z - p) ^ 2 * Real.sin θ ^ 2))) := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ1⟩
  have hsc := Real.sin_sq_add_cos_sq θ
  have hzp' : z - p ≠ 0 := sub_ne_zero.mpr hzp
  have ha : 0 < (z - p) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hzp'))
  have h4 : 0 < 4 * z * p := mul_pos (mul_pos (by norm_num) hz) hp
  have hA : 0 < 1 - (z - p) ^ 2 := by
    have h1' : 0 < 1 - (z - p) := by linarith
    have h2' : 0 < 1 + (z - p) := by linarith
    nlinarith [mul_pos h1' h2']
  have hAm : 4 * z * p < 1 - (z - p) ^ 2 := by
    have hs' : 0 < z + p := by linarith
    nlinarith [mul_pos hs' (show (0 : ℝ) < 1 - (z + p) by linarith)]
  have hm : 4 * z * p / (1 - (z - p) ^ 2) * Real.sin θ ^ 2 < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hA]
    nlinarith [mul_le_mul_of_nonneg_left (Real.sin_sq_le_one θ) h4.le]
  have hD1 : 0 < 1 - 4 * z * p / (1 - (z - p) ^ 2) * Real.sin θ ^ 2 := by linarith
  have hbase : 1 - ((z - p) ^ 2 + 4 * z * p * Real.sin θ ^ 2) =
      (1 - (z - p) ^ 2) * (1 - 4 * z * p / (1 - (z - p) ^ 2) * Real.sin θ ^ 2) := by
    field_simp
    ring
  have hpow : (1 - ((z - p) ^ 2 + 4 * z * p * Real.sin θ ^ 2)) ^ ((1 : ℝ) / 2 + 1) =
      (1 - (z - p) ^ 2) ^ ((3 : ℝ) / 2) *
        (1 - 4 * z * p / (1 - (z - p) ^ 2) * Real.sin θ ^ 2) ^ ((3 : ℝ) / 2) := by
    rw [hbase, Real.mul_rpow hA.le hD1.le, show ((1 : ℝ) / 2 + 1) = (3 : ℝ) / 2 by norm_num]
  have hf_eq : (z - p) ^ 2 + 4 * z * p * Real.sin θ ^ 2 =
      (z - p) ^ 2 * (1 - ((z - p) ^ 2 - (z + p) ^ 2) / (z - p) ^ 2 * Real.sin θ ^ 2) := by
    field_simp
    ring
  have hq : (p ^ 2 - z ^ 2) / ((z - p) ^ 2 + 4 * z * p * Real.sin θ ^ 2) =
      (p ^ 2 - z ^ 2) / (z - p) ^ 2 /
        (1 - ((z - p) ^ 2 - (z + p) ^ 2) / (z - p) ^ 2 * Real.sin θ ^ 2) := by
    rw [hf_eq, div_div]
  have hpos : 0 < 4 * z * p * Real.sin θ * Real.cos θ := mul_pos (mul_pos h4 hs) hc
  have hsq : Real.sqrt (((z - p) ^ 2 + 4 * z * p * Real.sin θ ^ 2 - (z - p) ^ 2) *
      ((z + p) ^ 2 - ((z - p) ^ 2 + 4 * z * p * Real.sin θ ^ 2))) =
      4 * z * p * Real.sin θ * Real.cos θ := by
    rw [show ((z - p) ^ 2 + 4 * z * p * Real.sin θ ^ 2 - (z - p) ^ 2) *
        ((z + p) ^ 2 - ((z - p) ^ 2 + 4 * z * p * Real.sin θ ^ 2)) =
        (4 * z * p * Real.sin θ * Real.cos θ) ^ 2 by
          linear_combination (-16 * z ^ 2 * p ^ 2 * Real.sin θ ^ 2) * hsc]
    exact Real.sqrt_sq hpos.le
  have hsKernel : sKernel 1 z p ((z - p) ^ 2 + 4 * z * p * Real.sin θ ^ 2) =
      (1 - (z - p) ^ 2) ^ ((3 : ℝ) / 2) *
        (1 - 4 * z * p / (1 - (z - p) ^ 2) * Real.sin θ ^ 2) ^ ((3 : ℝ) / 2) *
        (1 + (p ^ 2 - z ^ 2) / (z - p) ^ 2 /
          (1 - ((z - p) ^ 2 - (z + p) ^ 2) / (z - p) ^ 2 * Real.sin θ ^ 2)) /
        (4 * z * p * Real.sin θ * Real.cos θ) := by
    unfold sKernel sMinus sPlus
    rw [hsq, hpow, hq]
  have habs : |8 * z * p * Real.sin θ * Real.cos θ| = 8 * z * p * Real.sin θ * Real.cos θ :=
    abs_of_pos (by linarith)
  rw [habs, smul_eq_mul, hsKernel]
  field_simp
  ring

/-- Substitution `s = s₋ + 4zp sin² θ` in the interior `s`-integral at `α = 1`
(`a = (z-p)²`, `b = (z+p)²`, `q = p² - z²`, `m = 4zp/(1-a)`, `n = (a - b)/a`).

Proof plan: `intervalIntegral.integral_comp_mul_deriv'`-type substitution with
`g θ = s₋ + 4zp sin² θ` on `[0, π/2]` (`g' = 8zp sin θ cos θ`); on `(0, π/2)`:
`(s - s₋)(s₊ - s) = (4zp)² sin² θ cos² θ`, so `g'/√(...) = 2`; `1 - g θ = (1 - a)(1 - m sin² θ)`,
`(1 - g θ)^{3/2} = (1 - a)^{3/2} (1 - m sin² θ)^{3/2}` (`Real.mul_rpow`), `1/g θ =
(1/a)/(1 - n sin² θ)`. The endpoint singularities of `sKernel` are integrable; work on
`[ε, π/2 - ε]` and pass to the limit, or reuse the substitution machinery of
`Pizzetti.Limb.P1dLimb_eq_K_legendre` (Bartky.lean:226). -/
theorem s_integral_one_eq_theta_integral {z p : ℝ} (hp : 0 < p) (hz : 0 < z) (hzp : z ≠ p)
    (h1 : z + p < 1) :
    ∫ s in sMinus z p..sPlus z p, sKernel 1 z p s =
      2 * (1 - (z - p) ^ 2) ^ ((3 : ℝ) / 2) * ∫ θ in (0 : ℝ)..(π / 2),
        (1 - 4 * z * p / (1 - (z - p) ^ 2) * Real.sin θ ^ 2) ^ ((3 : ℝ) / 2) *
          (1 + (p ^ 2 - z ^ 2) / (z - p) ^ 2 /
            (1 - ((z - p) ^ 2 - (z + p) ^ 2) / (z - p) ^ 2 * Real.sin θ ^ 2)) := by
  have hzp' : z - p ≠ 0 := sub_ne_zero.mpr hzp
  have ha : 0 < (z - p) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hzp'))
  have h4 : 0 < 4 * z * p := mul_pos (mul_pos (by norm_num) hz) hp
  have hab : sMinus z p ≤ sPlus z p := by
    unfold sMinus sPlus
    nlinarith
  have hpi := Real.pi_pos
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun θ => (z - p) ^ 2 + 4 * z * p * Real.sin θ ^ 2 :=
    ⟨_, rfl⟩
  have hfc : Continuous f := by
    rw [hf]
    fun_prop
  have hf0 : f 0 = sMinus z p := by
    rw [hf]
    simp [sMinus]
  have hf1 : f (π / 2) = sPlus z p := by
    rw [hf]
    simp [sPlus]
    ring
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) (π / 2),
      HasDerivWithinAt f (8 * z * p * Real.sin x * Real.cos x) (Ioo 0 (π / 2)) x := by
    intro x _
    rw [hf]
    have h := (((Real.hasDerivAt_sin x).pow 2).const_mul (4 * z * p)).const_add ((z - p) ^ 2)
    refine (h.hasDerivWithinAt).congr_deriv ?_
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    ring
  have hinj : Set.InjOn f (Ioo 0 (π / 2)) := by
    intro x hx y hy hxy
    rw [hf] at hxy
    simp only at hxy
    have h1 : Real.sin x ^ 2 = Real.sin y ^ 2 :=
      mul_left_cancel₀ h4.ne' (by linarith)
    have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2])
    have hsy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2])
    have h2 : Real.sin x = Real.sin y := by
      have h3 : (Real.sin x - Real.sin y) * (Real.sin x + Real.sin y) = 0 := by
        linear_combination h1
      rcases mul_eq_zero.mp h3 with h | h
      · linarith
      · linarith
    exact Real.injOn_sin ⟨by linarith [hx.1], hx.2.le⟩ ⟨by linarith [hy.1], hy.2.le⟩ h2
  have himg : f '' Ioo 0 (π / 2) = Ioo (sMinus z p) (sPlus z p) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2])
      have hcx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], hx.2⟩
      have hsc := Real.sin_sq_add_cos_sq x
      have key : 4 * z * p * Real.cos x ^ 2 = 4 * z * p - 4 * z * p * Real.sin x ^ 2 := by
        linear_combination (4 * z * p) * hsc
      have hpc : 0 < 4 * z * p * Real.cos x ^ 2 := mul_pos h4 (pow_pos hcx 2)
      have hps : 0 < 4 * z * p * Real.sin x ^ 2 := mul_pos h4 (pow_pos hsx 2)
      rw [hf, Set.mem_Ioo]
      simp only [sMinus, sPlus]
      constructor <;> nlinarith
    · intro y hy
      have hcont : ContinuousOn f (Icc 0 (π / 2)) := hfc.continuousOn
      have hiv := intermediate_value_Ioo (by linarith : (0 : ℝ) ≤ π / 2) hcont
      rw [hf0, hf1] at hiv
      exact hiv hy
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv
    hinj (sKernel 1 z p)
  rw [himg] at hcov
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo, hcov,
    intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ π / 2),
    MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
  simp only [hf]
  exact theta_subst_pt hp hz h1 hzp hθ


/-- `∫_0^{π/2} (1 - k² sin² θ)^{3/2} dθ = (2(2 - k²) E(k) - (1 - k²) K(k))/3` for `0 ≤ k < 1`.

Proof plan: with `Δ² = 1 - k² sin² θ` use the identity
`k² · d/dθ (sin θ cos θ Δ) = 3 Δ³ - 2(2 - k²) Δ + (1 - k²)/Δ` (check by `field_simp; ring`
after `Real.sin_sq_add_cos_sq`), integrate over `[0, π/2]` (boundary terms vanish:
`Real.sin_zero`, `Real.cos_pi_div_two`) with `intervalIntegral.integral_eq_sub_of_hasDerivAt`
and `intervalIntegral.integral_add`/`integral_sub` (continuity: `Δ > 0` as `k < 1`); the case
`k = 0` directly. Unfold `ellK`, `ellE`. -/
theorem integral_delta_cube {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    ∫ θ in (0 : ℝ)..(π / 2), (1 - k ^ 2 * Real.sin θ ^ 2) ^ ((3 : ℝ) / 2) =
      (2 * (2 - k ^ 2) * ellE k - (1 - k ^ 2) * ellK k) / 3 := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hpos : ∀ θ : ℝ, 0 < 1 - k ^ 2 * Real.sin θ ^ 2 := by
    intro θ
    have h1 := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one θ) (sq_nonneg k)
    linarith
  have hpow : ∀ θ : ℝ, (1 - k ^ 2 * Real.sin θ ^ 2) ^ ((3 : ℝ) / 2) =
      Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ^ 3 := by
    intro θ
    rw [Real.sqrt_eq_rpow, show ((3 : ℝ) / 2) = ((1 : ℝ) / 2) * ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_mul (hpos θ).le, Real.rpow_natCast]
  have hderiv : ∀ θ : ℝ, HasDerivAt
      (fun θ => k ^ 2 * (Real.sin θ * Real.cos θ * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)))
      (3 * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ^ 3 -
        2 * (2 - k ^ 2) * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) +
        (1 - k ^ 2) * (1 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))) θ := by
    intro θ
    have hA : HasDerivAt (fun θ => 1 - k ^ 2 * Real.sin θ ^ 2)
        (-(2 * k ^ 2 * Real.sin θ * Real.cos θ)) θ := by
      have h := (((Real.hasDerivAt_sin θ).pow 2).const_mul (k ^ 2)).const_sub 1
      convert h using 1
      simp
      ring
    have hS := hA.sqrt (hpos θ).ne'
    have hG := (((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).mul hS).const_mul (k ^ 2)
    refine hG.congr_deriv ?_
    simp only [Pi.mul_apply]
    have hS2 := Real.sq_sqrt (hpos θ).le
    have hSp : 0 < Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := Real.sqrt_pos.mpr (hpos θ)
    have hsc := Real.sin_sq_add_cos_sq θ
    set S := Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) with hSdef
    set s := Real.sin θ
    set c := Real.cos θ
    field_simp
    linear_combination (k ^ 2 * (1 - 2 * s ^ 2) - 6 * (1 - k ^ 2 * s ^ 2) + 4 - 2 * k ^ 2 -
      3 * (S ^ 2 - (1 - k ^ 2 * s ^ 2)) + k ^ 2 * (c ^ 2 + s ^ 2 - 1)) * hS2 +
      (k ^ 2 - 2 * k ^ 4 * s ^ 2) * hsc
  have hcS : Continuous fun θ : ℝ => Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := by fun_prop
  have hSne : ∀ θ : ℝ, Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ≠ 0 := fun θ =>
    (Real.sqrt_pos.mpr (hpos θ)).ne'
  have hc0 : Continuous fun θ : ℝ => 3 * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ^ 3 := by
    fun_prop
  have hc1 : Continuous fun θ : ℝ => 2 * (2 - k ^ 2) * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := by
    fun_prop
  have hc2 : Continuous fun θ : ℝ => (1 - k ^ 2) * (1 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)) :=
    continuous_const.mul (continuous_const.div hcS hSne)
  have hint : IntervalIntegrable (fun θ : ℝ => 3 * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ^ 3 -
      2 * (2 - k ^ 2) * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) +
      (1 - k ^ 2) * (1 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))) volume 0 (π / 2) :=
    ((hc0.sub hc1).add hc2).intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ) hint
  have hsplit : ∫ θ in (0 : ℝ)..(π / 2), (3 * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ^ 3 -
      2 * (2 - k ^ 2) * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) +
      (1 - k ^ 2) * (1 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))) =
      3 * (∫ θ in (0 : ℝ)..(π / 2), Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ^ 3) -
      2 * (2 - k ^ 2) * (∫ θ in (0 : ℝ)..(π / 2), Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)) +
      (1 - k ^ 2) * (∫ θ in (0 : ℝ)..(π / 2), 1 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)) := by
    have i0 : IntervalIntegrable (fun θ : ℝ => 3 * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ^ 3)
        volume 0 (π / 2) := hc0.intervalIntegrable _ _
    have i1 : IntervalIntegrable
        (fun θ : ℝ => 2 * (2 - k ^ 2) * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)) volume 0 (π / 2) :=
      hc1.intervalIntegrable _ _
    have i2 : IntervalIntegrable
        (fun θ : ℝ => (1 - k ^ 2) * (1 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)))
      volume 0 (π / 2) :=
      hc2.intervalIntegrable _ _
    have i01 : IntervalIntegrable (fun θ : ℝ => 3 * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ^ 3 -
        2 * (2 - k ^ 2) * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)) volume 0 (π / 2) := i0.sub i1
    rw [intervalIntegral.integral_add i01 i2, intervalIntegral.integral_sub i0 i1]
    simp only [intervalIntegral.integral_const_mul]
  have hL : ∫ θ in (0 : ℝ)..(π / 2), (1 - k ^ 2 * Real.sin θ ^ 2) ^ ((3 : ℝ) / 2) =
      ∫ θ in (0 : ℝ)..(π / 2), Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ^ 3 :=
    intervalIntegral.integral_congr (fun θ _ => hpow θ)
  have hz : ∫ θ in (0 : ℝ)..(π / 2), (3 * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ^ 3 -
      2 * (2 - k ^ 2) * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) +
      (1 - k ^ 2) * (1 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))) = 0 := by
    rw [hFTC]
    simp
  rw [hsplit] at hz
  rw [hL]
  unfold ellE ellK
  linear_combination hz / 3


/-- Pointwise partial fractions: `Δ³/D = (k²/n) Δ + (1 - k²/n)(k²/n)/Δ + (1 - k²/n)²/(D Δ)`
for `D = 1 - n s²`, `Δ² = 1 - k² s²` (`Δ = S`, `s = sin θ`). -/
private theorem maLambda_delta_cube_div_pt (k n s S : ℝ) (hn : n < 0)
    (hS2 : S ^ 2 = 1 - k ^ 2 * s ^ 2) (hSp : 0 < S) (hD : 0 < 1 - n * s ^ 2) :
    S ^ 3 / (1 - n * s ^ 2) = (k ^ 2 / n) * S + ((1 - k ^ 2 / n) * (k ^ 2 / n)) * (1 / S)
      + (1 - k ^ 2 / n) ^ 2 * (1 / ((1 - n * s ^ 2) * S)) := by
  have hn0 : n ≠ 0 := hn.ne
  have hD0 : (1 - n * s ^ 2) ≠ 0 := hD.ne'
  have hS0 : S ≠ 0 := hSp.ne'
  field_simp
  linear_combination (2 * (1 - k ^ 2 * s ^ 2) * n ^ 2 - (1 - n * s ^ 2) * k ^ 2 * n +
    n ^ 2 * (S ^ 2 - (1 - k ^ 2 * s ^ 2))) * hS2

/-- `∫_0^{π/2} (1 - k² sin² θ)^{3/2}/(1 - n sin² θ) dθ = (m/n) E + (1 - m/n)(m/n) K
+ (1 - m/n)² Π(n, k)`, `m = k²`, for `0 ≤ k < 1`, `n < 0`.

Proof plan: pointwise algebra, no integration by parts: with `D = 1 - n sin² θ > 0`,
`Δ² = (m/n) D + (1 - m/n)`, hence `Δ³/D = (m/n) Δ + (1 - m/n)(m/n)/Δ + (1 - m/n)²/(D Δ)`
(`Real.rpow_natCast`, `Real.sqrt_eq_rpow`, `field_simp`, `ring`); then
`intervalIntegral.integral_add`, `intervalIntegral.integral_const_mul` (all integrands
continuous on `[0, π/2]`). -/
theorem integral_delta_cube_div {k n : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (hn : n < 0) :
    ∫ θ in (0 : ℝ)..(π / 2),
        (1 - k ^ 2 * Real.sin θ ^ 2) ^ ((3 : ℝ) / 2) / (1 - n * Real.sin θ ^ 2) =
      k ^ 2 / n * ellE k + (1 - k ^ 2 / n) * (k ^ 2 / n) * ellK k +
        (1 - k ^ 2 / n) ^ 2 * ellPi n k := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hpos : ∀ θ : ℝ, 0 < 1 - k ^ 2 * Real.sin θ ^ 2 := by
    intro θ
    have h1 := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one θ) (sq_nonneg k)
    linarith
  have hDpos : ∀ θ : ℝ, 0 < 1 - n * Real.sin θ ^ 2 := by
    intro θ
    nlinarith [mul_nonneg (neg_nonneg.mpr hn.le) (sq_nonneg (Real.sin θ))]
  have hpt : ∀ θ : ℝ, (1 - k ^ 2 * Real.sin θ ^ 2) ^ ((3 : ℝ) / 2) / (1 - n * Real.sin θ ^ 2) =
      (k ^ 2 / n) * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) +
        ((1 - k ^ 2 / n) * (k ^ 2 / n)) * (1 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)) +
        (1 - k ^ 2 / n) ^ 2 *
          (1 / ((1 - n * Real.sin θ ^ 2) * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))) := by
    intro θ
    have hp3 : (1 - k ^ 2 * Real.sin θ ^ 2) ^ ((3 : ℝ) / 2) =
        Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ^ 3 := by
      rw [Real.sqrt_eq_rpow, show ((3 : ℝ) / 2) = ((1 : ℝ) / 2) * ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_mul (hpos θ).le, Real.rpow_natCast]
    rw [hp3]
    exact maLambda_delta_cube_div_pt k n (Real.sin θ) _ hn (Real.sq_sqrt (hpos θ).le)
      (Real.sqrt_pos.mpr (hpos θ)) (hDpos θ)
  have hcS : Continuous fun θ : ℝ => Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := by fun_prop
  have hSne : ∀ θ : ℝ, Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ≠ 0 := fun θ =>
    (Real.sqrt_pos.mpr (hpos θ)).ne'
  have hcD : Continuous fun θ : ℝ => 1 - n * Real.sin θ ^ 2 := by fun_prop
  have hDne : ∀ θ : ℝ, 1 - n * Real.sin θ ^ 2 ≠ 0 := fun θ => (hDpos θ).ne'
  have c0 : Continuous fun θ : ℝ => (k ^ 2 / n) * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) :=
    continuous_const.mul hcS
  have c1 : Continuous fun θ : ℝ =>
      ((1 - k ^ 2 / n) * (k ^ 2 / n)) * (1 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)) :=
    continuous_const.mul (continuous_const.div hcS hSne)
  have c2 : Continuous fun θ : ℝ =>
      (1 - k ^ 2 / n) ^ 2 *
        (1 / ((1 - n * Real.sin θ ^ 2) * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))) :=
    continuous_const.mul (continuous_const.div (hcD.mul hcS)
      (fun θ => mul_ne_zero (hDne θ) (hSne θ)))
  have i0 : IntervalIntegrable (fun θ : ℝ => (k ^ 2 / n) * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))
      volume 0 (π / 2) := c0.intervalIntegrable _ _
  have i1 : IntervalIntegrable (fun θ : ℝ =>
      ((1 - k ^ 2 / n) * (k ^ 2 / n)) * (1 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)))
      volume 0 (π / 2) := c1.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ : ℝ =>
      (1 - k ^ 2 / n) ^ 2 *
        (1 / ((1 - n * Real.sin θ ^ 2) * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))))
      volume 0 (π / 2) := c2.intervalIntegrable _ _
  have i01 : IntervalIntegrable (fun θ : ℝ =>
      (k ^ 2 / n) * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) +
        ((1 - k ^ 2 / n) * (k ^ 2 / n)) * (1 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)))
      volume 0 (π / 2) := i0.add i1
  have hI : ∫ θ in (0 : ℝ)..(π / 2), (1 - k ^ 2 * Real.sin θ ^ 2) ^ ((3 : ℝ) / 2) /
      (1 - n * Real.sin θ ^ 2) =
      ∫ θ in (0 : ℝ)..(π / 2), ((k ^ 2 / n) * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) +
        ((1 - k ^ 2 / n) * (k ^ 2 / n)) * (1 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)) +
        (1 - k ^ 2 / n) ^ 2 *
          (1 / ((1 - n * Real.sin θ ^ 2) * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)))) :=
    intervalIntegral.integral_congr (fun θ _ => hpt θ)
  rw [hI, intervalIntegral.integral_add i01 i2, intervalIntegral.integral_add i0 i1]
  simp only [intervalIntegral.integral_const_mul]
  unfold ellE ellK ellPi
  rfl


/-- The interior `s`-integral at `α = 1` in Mandel & Agol's form:
`-(1/3) ∫_{s₋}^{s₊} sKernel 1 = π λ₂` (`0 < z`, `z ≠ p`, `z + p < 1`).

Proof plan: `s_integral_one_eq_theta_integral`, split the bracket
(`intervalIntegral.integral_add`, `integral_const_mul`), `integral_delta_cube` and
`integral_delta_cube_div` with `k = √m = (√((1-a)/(4zp)))⁻¹` (`Real.sqrt_inv`,
`Real.sq_sqrt`; `m < 1` iff `z + p < 1`: `1 - a - 4zp = 1 - b > 0`) and `n = (a - b)/a < 0`;
then `unfold maLambda2` and close the algebra with `1 - m = (1 - b)/(1 - a)`,
`1 - m/n = (1 - b)·a/((1-a)(a - b))`-type identities: `field_simp`, `ring`
(`(1 - a)^{3/2} = (1 - a) √(1 - a)`, `Real.rpow_natCast`, `Real.sqrt_eq_rpow`). -/
theorem s_integral_one_eq_maLambda2 {z p : ℝ} (hp : 0 < p) (hz : 0 < z) (hzp : z ≠ p)
    (h1 : z + p < 1) :
    -(1 / 3 : ℝ) * ∫ s in sMinus z p..sPlus z p, sKernel 1 z p s = π * maLambda2 z p := by
  have hzp' : z - p ≠ 0 := sub_ne_zero.mpr hzp
  have ha : 0 < (z - p) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hzp'))
  have h4 : 0 < 4 * z * p := mul_pos (mul_pos (by norm_num) hz) hp
  have hA : 0 < 1 - (z - p) ^ 2 := by
    have h1' : 0 < 1 - (z - p) := by linarith
    have h2' : 0 < 1 + (z - p) := by linarith
    nlinarith [mul_pos h1' h2']
  have hAm : 4 * z * p < 1 - (z - p) ^ 2 := by
    have hs : 0 < z + p := by linarith
    nlinarith [mul_pos hs (show (0 : ℝ) < 1 - (z + p) by linarith)]
  have hn : ((z - p) ^ 2 - (z + p) ^ 2) / (z - p) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by nlinarith) ha
  have hκ2 : (Real.sqrt ((1 - (z - p) ^ 2) / (4 * z * p)))⁻¹ ^ 2 =
      4 * z * p / (1 - (z - p) ^ 2) := by
    rw [inv_pow, Real.sq_sqrt (div_nonneg hA.le h4.le), inv_div]
  have hκ0 : 0 ≤ (Real.sqrt ((1 - (z - p) ^ 2) / (4 * z * p)))⁻¹ :=
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hm1 : 4 * z * p / (1 - (z - p) ^ 2) < 1 := (div_lt_one hA).mpr hAm
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = (Real.sqrt ((1 - (z - p) ^ 2) / (4 * z * p)))⁻¹ := ⟨_, rfl⟩
  rw [← hκdef] at hκ2 hκ0
  have hκsq : κ ^ 2 < 1 := by rw [hκ2]; exact hm1
  have hκ1 : κ < 1 := by nlinarith
  rw [s_integral_one_eq_theta_integral hp hz hzp h1, ← hκ2]
  obtain ⟨n, hndef⟩ : ∃ n, n = ((z - p) ^ 2 - (z + p) ^ 2) / (z - p) ^ 2 := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = (p ^ 2 - z ^ 2) / (z - p) ^ 2 := ⟨_, rfl⟩
  rw [← hndef] at hn ⊢
  rw [← hcdef]
  have hD : ∀ θ : ℝ, 0 < 1 - n * Real.sin θ ^ 2 := fun θ => by
    nlinarith [mul_nonneg (neg_nonneg.mpr hn.le) (sq_nonneg (Real.sin θ))]
  have hposκ : ∀ θ : ℝ, 0 < 1 - κ ^ 2 * Real.sin θ ^ 2 := fun θ => by
    have h1' := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one θ) (sq_nonneg κ)
    linarith
  have hcF : Continuous fun θ : ℝ => (1 - κ ^ 2 * Real.sin θ ^ 2) ^ ((3 : ℝ) / 2) :=
    (by fun_prop : Continuous fun θ : ℝ => 1 - κ ^ 2 * Real.sin θ ^ 2).rpow_const
      (fun θ => Or.inl (hposκ θ).ne')
  have hcD : Continuous fun θ : ℝ => 1 - n * Real.sin θ ^ 2 := by fun_prop
  have hcFD : Continuous fun θ : ℝ =>
      (1 - κ ^ 2 * Real.sin θ ^ 2) ^ ((3 : ℝ) / 2) / (1 - n * Real.sin θ ^ 2) :=
    hcF.div hcD (fun θ => (hD θ).ne')
  have hsplit : ∫ θ in (0 : ℝ)..(π / 2), (1 - κ ^ 2 * Real.sin θ ^ 2) ^ ((3 : ℝ) / 2) *
      (1 + c / (1 - n * Real.sin θ ^ 2)) =
      (∫ θ in (0 : ℝ)..(π / 2), (1 - κ ^ 2 * Real.sin θ ^ 2) ^ ((3 : ℝ) / 2)) +
      c * ∫ θ in (0 : ℝ)..(π / 2),
        (1 - κ ^ 2 * Real.sin θ ^ 2) ^ ((3 : ℝ) / 2) / (1 - n * Real.sin θ ^ 2) := by
    have e : ∫ θ in (0 : ℝ)..(π / 2), (1 - κ ^ 2 * Real.sin θ ^ 2) ^ ((3 : ℝ) / 2) *
        (1 + c / (1 - n * Real.sin θ ^ 2)) = ∫ θ in (0 : ℝ)..(π / 2),
        ((1 - κ ^ 2 * Real.sin θ ^ 2) ^ ((3 : ℝ) / 2) +
          c * ((1 - κ ^ 2 * Real.sin θ ^ 2) ^ ((3 : ℝ) / 2) / (1 - n * Real.sin θ ^ 2))) :=
      intervalIntegral.integral_congr (fun θ _ => by ring)
    rw [e, intervalIntegral.integral_add (hcF.intervalIntegrable _ _)
      ((hcFD.const_mul c).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  rw [hsplit, integral_delta_cube hκ0 hκ1, integral_delta_cube_div hκ0 hκ1 hn]
  have hA32 : (1 - (z - p) ^ 2) ^ ((3 : ℝ) / 2) =
      (1 - (z - p) ^ 2) * Real.sqrt (1 - (z - p) ^ 2) := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hA,
      Real.rpow_one]
  have hr2 : Real.sqrt (1 - (z - p) ^ 2) ^ 2 = 1 - (z - p) ^ 2 := Real.sq_sqrt hA.le
  rw [hκ2, hA32]
  unfold maLambda2
  dsimp only
  rw [← hκdef, ← hndef, ← hcdef]
  subst hndef hcdef
  generalize Real.sqrt (1 - (z - p) ^ 2) = r at hr2 ⊢
  generalize ellE κ = E
  generalize ellK κ = K
  generalize ellPi (((z - p) ^ 2 - (z + p) ^ 2) / (z - p) ^ 2) κ = P
  have hab : (z - p) ^ 2 - (z + p) ^ 2 ≠ 0 := by
    have e : (z - p) ^ 2 - (z + p) ^ 2 = -(4 * z * p) := by ring
    rw [e]
    exact neg_ne_zero.mpr h4.ne'
  have hr0 : r ≠ 0 := by
    rintro rfl
    norm_num at hr2
    linarith
  have hA0 : 1 - (z - p) ^ 2 ≠ 0 := hA.ne'
  have hz0 : z ≠ 0 := hz.ne'
  have hp0 : p ≠ 0 := hp.ne'
  field_simp
  linear_combination (-(9 * ((z - p) ^ 2 * (1 - (z - p) ^ 2) *
      (2 * (2 * (1 - (z - p) ^ 2) - z * p * 4) * E - (1 - (z - p) ^ 2 - z * p * 4) * K) *
        ((z - p) ^ 2 - (z + p) ^ 2) ^ 2 +
    3 * (p ^ 2 - z ^ 2) *
      (z * p * (z - p) ^ 2 * 4 *
          ((1 - (z - p) ^ 2) * E * ((z - p) ^ 2 - (z + p) ^ 2) +
            K * ((1 - (z - p) ^ 2) * ((z - p) ^ 2 - (z + p) ^ 2) - z * p * (z - p) ^ 2 * 4)) +
        ((1 - (z - p) ^ 2) * ((z - p) ^ 2 - (z + p) ^ 2) - z * p * (z - p) ^ 2 * 4) ^ 2 * P))))
    * hr2

/-- **Mandel & Agol, Case III** (`p < z < 1 - p`): `p² D₁ = λ₂`.

Proof plan: `Pizzetti.Exact.P_alpha_eq_pi_mul_sq_mul_D_alpha 1` (`|z| + p ≤ 1`),
`Pizzetti.Exact.P_alpha_eq_s_integral_interior (by norm_num) hp hpz h1.le` (note
`(1 + 2)⁻¹ = 1/3`), `s_integral_one_eq_maLambda2`; cancel `π` (`Real.pi_pos`). -/
theorem sq_mul_D_alpha_one_of_gt {z p : ℝ} (hp : 0 < p) (hpz : p < z) (h1 : z + p < 1) :
    p ^ 2 * D_alpha 1 z p = maLambda2 z p := by
  have hz : 0 < z := hp.trans hpz
  have hPD := Pizzetti.Exact.P_alpha_eq_pi_mul_sq_mul_D_alpha 1 hp
    (by rw [abs_of_pos hz]; linarith)
  have hPS := Pizzetti.Exact.P_alpha_eq_s_integral_interior (α := 1) (by norm_num) hp hpz h1.le
  have hL := s_integral_one_eq_maLambda2 hp hz (ne_of_gt hpz) h1
  have e1 : π * p ^ 2 * D_alpha 1 z p = π * maLambda2 z p := by
    rw [← hPD, hPS]
    linear_combination hL
  refine mul_left_cancel₀ Real.pi_pos.ne' ?_
  rw [← mul_assoc]
  exact e1


/-- **Mandel & Agol, Case IX** (`0 < z < p`, `z + p < 1`): `p² D₁ = λ₂ + 2/3`.

Proof plan: as `sq_mul_D_alpha_one_of_gt` with
`Pizzetti.Ext.P_alpha_eq_s_integral_interior_of_lt` (the `2π/3` term gives `2/3`). -/
theorem sq_mul_D_alpha_one_of_lt {z p : ℝ} (hz : 0 < z) (hzp : z < p) (h1 : z + p < 1) :
    p ^ 2 * D_alpha 1 z p = maLambda2 z p + 2 / 3 := by
  have hp : 0 < p := hz.trans hzp
  have hPD := Pizzetti.Exact.P_alpha_eq_pi_mul_sq_mul_D_alpha 1 hp
    (by rw [abs_of_pos hz]; linarith)
  have hPS := P_alpha_eq_s_integral_interior_of_lt (α := 1) (by norm_num) hp hz hzp h1.le
  have hL := s_integral_one_eq_maLambda2 hp hz (ne_of_lt hzp) h1
  have e1 : π * p ^ 2 * D_alpha 1 z p = π * (maLambda2 z p + 2 / 3) := by
    rw [← hPD, hPS]
    linear_combination hL
  refine mul_left_cancel₀ Real.pi_pos.ne' ?_
  rw [← mul_assoc]
  exact e1


/-- **Mandel & Agol, Case X** (`z = 0`, `0 < p ≤ 1`): `p² D₁ = λ₆ + 2/3`
`= (2/3)(1 - (1 - p²)^{3/2})`.

Proof plan: `unfold D_alpha diskAvg`, polar coordinates about the centre
(`Pizzetti.Exact.integral_occulterDisk_polar` with `f u = (1 - ‖u‖²)^{1/2}`, continuous for
`‖u‖ ≤ 1` only: use `Pizzetti.Exact.muPow 1` and `muPow_of_norm_le` on the disk, which lies in
the star as `p ≤ 1`); `∫_0^p ρ √(1 - ρ²) dρ = (1 - (1 - p²)^{3/2})/3`
(`integral_eq_sub_of_hasDerivAt` with `-(1 - ρ²)^{3/2}/3`, `Real.hasDerivAt_rpow_const`);
`unfold maLambda6`, `field_simp`. -/
theorem sq_mul_D_alpha_one_center {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    p ^ 2 * D_alpha 1 0 p = maLambda6 p + 2 / 3 := by
  have hdisk : ∫ u in occulterDisk 0 p, (1 - ‖u‖ ^ 2) ^ ((1 : ℝ) / 2) =
      ∫ u in occulterDisk 0 p, Pizzetti.Exact.muPow 1 u := by
    refine MeasureTheory.setIntegral_congr_fun
      (by unfold occulterDisk; exact measurableSet_closedBall) (fun u hu => ?_)
    have hn : ‖u‖ ≤ 1 := by
      have h0 : dist u ((0 : ℝ) : ℂ) ≤ p := Metric.mem_closedBall.mp hu
      have h2 : ‖u‖ ≤ p := by simpa using h0
      linarith
    show (1 - ‖u‖ ^ 2) ^ ((1 : ℝ) / 2) = Pizzetti.Exact.muPow 1 u
    rw [Pizzetti.Exact.muPow_of_norm_le hn]
  have hcont : Continuous (Pizzetti.Exact.muPow 1) := Pizzetti.Exact.continuous_muPow one_pos
  have hpolar := Pizzetti.Exact.integral_occulterDisk_polar hcont 0 hp.le
  have hnorm : ∀ ρ φ : ℝ, 0 ≤ ρ → ‖Pizzetti.Exact.rimPt 0 ρ φ‖ = ρ := by
    intro ρ φ hρ
    have h2 : ‖Pizzetti.Exact.rimPt 0 ρ φ‖ ^ 2 = ρ ^ 2 := by
      rw [Pizzetti.Exact.norm_rimPt_sq]
      unfold Pizzetti.Exact.rimS
      ring
    have hn0 := norm_nonneg (Pizzetti.Exact.rimPt 0 ρ φ)
    nlinarith
  have hinner : ∀ φ : ℝ, ∫ ρ in (0 : ℝ)..p, ρ * Pizzetti.Exact.muPow 1 (Pizzetti.Exact.rimPt 0 ρ φ)
      = ∫ ρ in (0 : ℝ)..p, ρ * (1 - ρ ^ 2) ^ ((1 : ℝ) / 2) := by
    intro φ
    refine intervalIntegral.integral_congr (fun ρ hρ => ?_)
    rw [Set.uIcc_of_le hp.le] at hρ
    have hρ0 : 0 ≤ ρ := hρ.1
    have hρ1 : ρ ≤ 1 := hρ.2.trans hp1
    show ρ * Pizzetti.Exact.muPow 1 (Pizzetti.Exact.rimPt 0 ρ φ) = ρ * (1 - ρ ^ 2) ^ ((1 : ℝ) / 2)
    rw [Pizzetti.Exact.muPow_of_norm_le (by rw [hnorm ρ φ hρ0]; exact hρ1), hnorm ρ φ hρ0]
  have hFTC : ∫ ρ in (0 : ℝ)..p, ρ * (1 - ρ ^ 2) ^ ((1 : ℝ) / 2) =
      (1 - (1 - p ^ 2) ^ ((3 : ℝ) / 2)) / 3 := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) p,
        HasDerivAt (fun ρ : ℝ => -(1 / 3 : ℝ) * (1 - ρ ^ 2) ^ ((3 : ℝ) / 2))
        (x * (1 - x ^ 2) ^ ((1 : ℝ) / 2)) x := by
      intro x _
      have h1 : HasDerivAt (fun ρ : ℝ => 1 - ρ ^ 2) (-(2 * x)) x := by
        have h := ((hasDerivAt_id' x).pow 2).const_sub 1
        convert h using 1; norm_num
      have h2 := (h1.rpow_const (p := (3 : ℝ) / 2) (Or.inr (by norm_num))).const_mul (-(1 / 3 : ℝ))
      convert h2 using 1
      rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num]
      ring
    have hint : IntervalIntegrable (fun x : ℝ => x * (1 - x ^ 2) ^ ((1 : ℝ) / 2))
        MeasureTheory.volume 0 p :=
      (continuous_id.mul ((by fun_prop : Continuous fun x : ℝ => 1 - x ^ 2).rpow_const
        (fun _ => Or.inr (by norm_num)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    norm_num
    ring
  unfold D_alpha diskAvg
  dsimp only
  rw [hdisk, hpolar]
  simp only [hinner]
  rw [intervalIntegral.integral_const, hFTC]
  unfold maLambda6
  simp only [smul_eq_mul]
  field_simp
  ring


/-- **The paper's relation** (lines 186–188) for every interior separation `0 < z < 1 - p`,
`z ≠ p`: `p² D₁ = λ_d + (2/3) Θ(p - z)` with `λ_d = λ₂`.

Proof plan: `rcases lt_or_gt_of_ne hzp`; `sq_mul_D_alpha_one_of_lt` / `_of_gt`, `if_pos`/
`if_neg`, `ring`. -/
theorem sq_mul_D_alpha_one_eq_maLambda {z p : ℝ} (hp : 0 < p) (hz : 0 < z) (hzp : z ≠ p)
    (h1 : z + p < 1) :
    p ^ 2 * D_alpha 1 z p = maLambda2 z p + 2 / 3 * (if z < p then 1 else 0) := by
  rcases lt_or_gt_of_ne hzp with h | h
  · simp only [h, ↓reduceIte, mul_one]
    exact sq_mul_D_alpha_one_of_lt hz h h1
  · simp only [not_lt.mpr h.le, ↓reduceIte, mul_zero, add_zero]
    exact sq_mul_D_alpha_one_of_gt hp h h1


end Pizzetti.Ext
