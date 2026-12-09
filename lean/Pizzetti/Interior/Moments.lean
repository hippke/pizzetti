import Pizzetti.Interior.Polar
import Mathlib.Data.Nat.Choose.Central

/-!
# Track 1 / Moments: disk moments `⟨ε^m⟩` (Lemma 1, Eqs. 387–388)

* Radial integral `∫₀ᵖ ρ^{n+1} dρ = p^{n+2} / (n + 2)`.
* Angular integral `(2π)⁻¹ ∫₀^{2π} cos^l φ dφ` = `C(l, l/2) 2^{-l}` (even `l`), `0` (odd `l`).
* **Lemma 1** (`diskMoment_eq`): `⟨ε^m⟩ = v^m ∑_{l even ≤ m} G_{m,l} z^l p^{2m-l}`.
* Non-negativity `0 ≤ ⟨ε^m⟩` for `0 ≤ z < 1`, `0 < p`.

Blueprint: `plans/track1.md`, section "Moments.lean".
-/

noncomputable section

open MeasureTheory Real Finset

namespace Pizzetti.Interior

/-! ### Radial and angular integrals -/

/-- Radial integral `∫₀ᵖ ρ^{n+1} dρ = p^{n+2} / (n + 2)`. -/
theorem integral_rho_pow (n : ℕ) (p : ℝ) :
    ∫ ρ in (0 : ℝ)..p, ρ ^ (n + 1) = p ^ (n + 2) / ((n : ℝ) + 2) := by
  rw [integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]
  push_cast
  ring_nf

/-- Reduction formula on a full period: `I_{n+2} = (n+1)/(n+2) · I_n`. -/
theorem integral_cos_pow_two_pi_succ_succ (n : ℕ) :
    ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ ^ (n + 2) =
      ((n : ℝ) + 1) / ((n : ℝ) + 2) * ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ ^ n := by
  rw [integral_cos_pow]
  simp [Real.sin_two_pi]

/-- Odd powers of `cos` integrate to `0` over a period. -/
theorem integral_cos_pow_two_pi_odd (k : ℕ) :
    ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ ^ (2 * k + 1) = 0 := by
  induction k with
  | zero => simp [integral_cos, Real.sin_two_pi]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, integral_cos_pow_two_pi_succ_succ, ih,
      mul_zero]

/-- Even powers: `∫₀^{2π} cos^{2k} φ dφ = 2π C(2k, k) / 4^k`. -/
theorem integral_cos_pow_two_pi_even (k : ℕ) :
    ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ ^ (2 * k) =
      2 * π * (Nat.choose (2 * k) k : ℝ) / 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : 2 * (k + 1) = 2 * k + 2 := by ring
    have hc : (k + 1) * Nat.choose (2 * k + 2) (k + 1) =
        2 * (2 * k + 1) * Nat.choose (2 * k) k := by
      have h := Nat.succ_mul_centralBinom_succ k
      rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
      rw [show 2 * k + 2 = 2 * (k + 1) by ring]
      exact h
    have hc' : ((k : ℝ) + 1) * (Nat.choose (2 * k + 2) (k + 1) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by
      exact_mod_cast hc
    have hC1 : (Nat.choose (2 * k + 2) (k + 1) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) / ((k : ℝ) + 1) := by
      rw [eq_div_iff (by positivity)]
      linear_combination hc'
    rw [e, integral_cos_pow_two_pi_succ_succ, ih, hC1]
    push_cast
    field_simp
    ring

/-- Full-period angular integral of `cos^l φ` (form used by `integral_occulter_epsDisk_pow`). -/
theorem integral_cos_pow_two_pi (l : ℕ) :
    ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ ^ l =
      if Even l then 2 * π * (Nat.choose l (l / 2) : ℝ) * ((2 : ℝ) ^ l)⁻¹ else 0 := by
  rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : k + k = 2 * k := by ring
    have hd : 2 * k / 2 = k := by omega
    have he : Even (k + k) := ⟨k, rfl⟩
    simp only [hk, hd]
    rw [integral_cos_pow_two_pi_even, pow_mul]
    norm_num
    ring
  · have ho : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
    simp only [ho, ↓reduceIte]
    exact integral_cos_pow_two_pi_odd k

/-- Angular average of `cos^l φ` (proof of Lemma 1). -/
theorem angularAvg_cos_pow (l : ℕ) :
    (2 * π)⁻¹ * ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ ^ l =
      if Even l then (Nat.choose l (l / 2) : ℝ) * ((2 : ℝ) ^ l)⁻¹ else 0 := by
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  rw [integral_cos_pow_two_pi]
  split_ifs with h
  · field_simp
  · simp

/-! ### Binomial expansion of `ε^m` in polar coordinates -/

/-- `ρ ε^m = v^m ∑_{l ≤ m} C(m,l) 2^l z^l cos^l φ ρ^{2m-l+1}` (proof of Lemma 1). -/
theorem rho_mul_epsPolar_pow (z ρ φ : ℝ) (m : ℕ) :
    ρ * epsPolar z ρ φ ^ m =
      vVar z ^ m * ∑ l ∈ range (m + 1),
        (Nat.choose m l : ℝ) * 2 ^ l * z ^ l * ρ ^ (2 * m - l + 1) * Real.cos φ ^ l := by
  have hv : epsPolar z ρ φ = (2 * z * ρ * Real.cos φ + ρ ^ 2) * vVar z := by
    unfold epsPolar
    rw [div_eq_mul_inv]
    rfl
  rw [hv, mul_pow, add_pow, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hl' : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl'
  have e1 : 2 * (l + d) - l + 1 = l + 2 * d + 1 := by omega
  have e2 : l + d - l = d := by omega
  rw [e1, e2]
  ring

/-- Separated polar integral of one monomial. -/
theorem integral_polar_monomial (a p : ℝ) (n l : ℕ) :
    ∫ ρ in (0 : ℝ)..p, ∫ φ in (0 : ℝ)..(2 * π), a * ρ ^ (n + 1) * Real.cos φ ^ l =
      a * (p ^ (n + 2) / ((n : ℝ) + 2)) * ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ ^ l := by
  have h1 : ∀ ρ : ℝ, ∫ φ in (0 : ℝ)..(2 * π), a * ρ ^ (n + 1) * Real.cos φ ^ l =
      (a * ρ ^ (n + 1)) * ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ ^ l :=
    fun ρ => intervalIntegral.integral_const_mul _ _
  simp_rw [h1]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_rho_pow]

/-- Real cast of the radial exponent: `(2m - l : ℕ) = 2m - l` for `l ≤ m`. -/
theorem cast_two_mul_sub {m l : ℕ} (hl : l ≤ m) :
    ((2 * m - l : ℕ) : ℝ) = 2 * (m : ℝ) - (l : ℝ) := by
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

/-- Integral form of Lemma 1: `∫_{ρ ≤ p} ε^m dA = π p² v^m ∑_{l even} G_{m,l} z^l p^{2m-l}`. -/
theorem integral_occulter_epsDisk_pow (z : ℝ) {p : ℝ} (hp : 0 ≤ p) (m : ℕ) :
    ∫ u in occulterDisk z p, epsDisk z u ^ m =
      Real.pi * p ^ 2 * (vVar z ^ m *
        ∑ l ∈ (range (m + 1)).filter Even, Gcoeff m l * z ^ l * p ^ (2 * m - l)) := by
  have hinner : ∀ ρ : ℝ, (∫ φ in (0 : ℝ)..(2 * π), vVar z ^ m *
      ∑ l ∈ range (m + 1), (Nat.choose m l : ℝ) * 2 ^ l * z ^ l * ρ ^ (2 * m - l + 1) *
        Real.cos φ ^ l) =
      vVar z ^ m * ∑ l ∈ range (m + 1),
        (Nat.choose m l : ℝ) * 2 ^ l * z ^ l * ρ ^ (2 * m - l + 1) *
          ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ ^ l := by
    intro ρ
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · congr 1
      apply Finset.sum_congr rfl
      intro l _
      rw [intervalIntegral.integral_const_mul]
    · intro l _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hterm : ∀ l ∈ range (m + 1),
      (∫ ρ in (0 : ℝ)..p, (Nat.choose m l : ℝ) * 2 ^ l * z ^ l * ρ ^ (2 * m - l + 1) *
          ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ ^ l) =
        (Nat.choose m l : ℝ) * 2 ^ l * z ^ l * (p ^ (2 * m - l + 2) / (((2 * m - l : ℕ) : ℝ) + 2)) *
          ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ ^ l := by
    intro l _
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_rho_pow]
  have houter : (∫ ρ in (0 : ℝ)..p, vVar z ^ m * ∑ l ∈ range (m + 1),
        (Nat.choose m l : ℝ) * 2 ^ l * z ^ l * ρ ^ (2 * m - l + 1) *
          ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ ^ l) =
      vVar z ^ m * ∑ l ∈ range (m + 1),
        (Nat.choose m l : ℝ) * 2 ^ l * z ^ l * (p ^ (2 * m - l + 2) / (((2 * m - l : ℕ) : ℝ) + 2)) *
          ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ ^ l := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · congr 1
      apply Finset.sum_congr rfl
      intro l hl
      exact hterm l hl
    · intro l _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hsum : ∑ l ∈ range (m + 1),
        (Nat.choose m l : ℝ) * 2 ^ l * z ^ l * (p ^ (2 * m - l + 2) / (((2 * m - l : ℕ) : ℝ) + 2)) *
          ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ ^ l =
      Real.pi * p ^ 2 * ∑ l ∈ (range (m + 1)).filter Even,
        Gcoeff m l * z ^ l * p ^ (2 * m - l) := by
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    have hl' : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [integral_cos_pow_two_pi l]
    split_ifs with hE
    · rw [cast_two_mul_sub hl', pow_add]
      unfold Gcoeff
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hlm : (l : ℝ) ≤ m := by exact_mod_cast hl'
      have hD : (2 * (m : ℝ) - (l : ℝ) + 2) ≠ 0 := (by linarith : (0 : ℝ) < _).ne'
      field_simp
    · simp
  rw [setIntegral_occulterDisk_polar z hp (continuous_epsDisk_pow z m)]
  simp_rw [epsDisk_polarPt, rho_mul_epsPolar_pow, hinner]
  rw [houter, hsum]
  ring

/-! ### Lemma 1 -/

/-- **Lemma 1** (`lem:moments`, Eqs. 387–388):
`⟨ε^m⟩ = v^m ∑_{l = 0, l even}^{m} G_{m,l} z^l p^{2m-l}`. Holds for every real `z`. -/
theorem diskMoment_eq (z : ℝ) {p : ℝ} (hp : 0 < p) (m : ℕ) :
    diskMoment z p m =
      vVar z ^ m * ∑ l ∈ (range (m + 1)).filter Even, Gcoeff m l * z ^ l * p ^ (2 * m - l) := by
  have hpi : Real.pi * p ^ 2 ≠ 0 := mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hp.ne')
  simp only [diskMoment, diskAvg]
  rw [integral_occulter_epsDisk_pow z hp.le m]
  field_simp

theorem Gcoeff_pos {m l : ℕ} (hl : l ≤ m) : 0 < Gcoeff m l := by
  unfold Gcoeff
  have hlm : (l : ℝ) ≤ m := by exact_mod_cast hl
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : (0 : ℝ) < Nat.choose m l := Nat.cast_pos.mpr (Nat.choose_pos hl)
  have h2 : (0 : ℝ) < Nat.choose l (l / 2) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self l 2))
  have h3 : (0 : ℝ) < 2 / (2 * (m : ℝ) - (l : ℝ) + 2) := div_pos two_pos (by linarith)
  exact mul_pos (mul_pos h1 h2) h3

theorem vVar_pos {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) : 0 < vVar z := by
  unfold vVar
  apply inv_pos.mpr
  nlinarith [mul_pos (sub_pos.2 hz1) (by linarith : (0 : ℝ) < 1 + z)]

/-- **Lemma 1**, non-negativity: `⟨ε^m⟩ ≥ 0` for `0 ≤ z < 1`, `p > 0`. -/
theorem diskMoment_nonneg {z p : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) (hp : 0 < p) (m : ℕ) :
    0 ≤ diskMoment z p m := by
  rw [diskMoment_eq z hp m]
  apply mul_nonneg (pow_nonneg (vVar_pos hz hz1).le m)
  apply Finset.sum_nonneg
  intro l hl
  have hl' : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hl).1)
  exact mul_nonneg (mul_nonneg (Gcoeff_pos hl').le (pow_nonneg hz l)) (pow_nonneg hp.le _)

/-- Strict positivity (the `l = 0` term `G_{m,0} p^{2m}` is positive). -/
theorem diskMoment_pos {z p : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) (hp : 0 < p) (m : ℕ) :
    0 < diskMoment z p m := by
  rw [diskMoment_eq z hp m]
  apply mul_pos (pow_pos (vVar_pos hz hz1) m)
  apply Finset.sum_pos'
  · intro l hl
    have hl' : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hl).1)
    exact mul_nonneg (mul_nonneg (Gcoeff_pos hl').le (pow_nonneg hz l)) (pow_nonneg hp.le _)
  · refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos m), ⟨0, rfl⟩⟩, ?_⟩
    rw [pow_zero, mul_one]
    exact mul_pos (Gcoeff_pos (Nat.zero_le m)) (pow_pos hp _)

theorem diskMoment_zero (z : ℝ) {p : ℝ} (hp : 0 < p) : diskMoment z p 0 = 1 := by
  rw [diskMoment_eq z hp 0]
  norm_num [Finset.sum_filter, Gcoeff]

/-- `⟨ε⟩ = v p² / 2`. -/
theorem diskMoment_one (z : ℝ) {p : ℝ} (hp : 0 < p) : diskMoment z p 1 = vVar z * p ^ 2 / 2 := by
  rw [diskMoment_eq z hp 1]
  have hs : ∑ l ∈ (range (1 + 1)).filter Even, Gcoeff 1 l * z ^ l * p ^ (2 * 1 - l) =
      p ^ 2 / 2 := by
    have h1 : ¬ Even 1 := by decide
    norm_num [Finset.sum_filter, Finset.sum_range_succ, Gcoeff, h1]
    ring
  rw [hs]
  ring

/-- `⟨ε²⟩ = v² (p⁴/3 + z² p²)`. -/
theorem diskMoment_two (z : ℝ) {p : ℝ} (hp : 0 < p) :
    diskMoment z p 2 = vVar z ^ 2 * (p ^ 4 / 3 + z ^ 2 * p ^ 2) := by
  rw [diskMoment_eq z hp 2]
  have hs : ∑ l ∈ (range (2 + 1)).filter Even, Gcoeff 2 l * z ^ l * p ^ (2 * 2 - l) =
      p ^ 4 / 3 + z ^ 2 * p ^ 2 := by
    have h1 : ¬ Even 1 := by decide
    norm_num [Finset.sum_filter, Finset.sum_range_succ, Gcoeff, Nat.choose, h1]
    ring
  rw [hs]

/-- `⟨ε³⟩ = v³ (p⁶/4 + 2 z² p⁴)`. -/
theorem diskMoment_three (z : ℝ) {p : ℝ} (hp : 0 < p) :
    diskMoment z p 3 = vVar z ^ 3 * (p ^ 6 / 4 + 2 * z ^ 2 * p ^ 4) := by
  rw [diskMoment_eq z hp 3]
  have hs : ∑ l ∈ (range (3 + 1)).filter Even, Gcoeff 3 l * z ^ l * p ^ (2 * 3 - l) =
      p ^ 6 / 4 + 2 * z ^ 2 * p ^ 4 := by
    have h1 : ¬ Even 1 := by decide
    have h3 : ¬ Even 3 := by decide
    norm_num [Finset.sum_filter, Finset.sum_range_succ, Gcoeff, Nat.choose, h1, h3]
    ring
  rw [hs]

end Pizzetti.Interior
