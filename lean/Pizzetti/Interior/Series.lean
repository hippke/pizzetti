import Pizzetti.Interior.Moments
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Track 1 / Series: the interior series (Theorem 1, Eqs. 372–412)

* `abs_epsDisk_le` : `|ε| ≤ ε_max` on the occulter (Eq. 376).
* `epsMax_lt_one_iff` : `ε_max < 1 ↔ z + p < 1`.
* Properties of `β_m(α)`: recursion/ratio (Eq. 412), even-integer termination,
  `β_m < 0` for `0 < α < 2`, uniform sign `(-1)^⌈α/2⌉` for `m > α/2` (Eq. 411).
* **Theorem 1** (`D_alpha_eq_tsum`, Eq. 400) with absolute convergence.

Theorem 1 is stated for `0 ≤ α` (the paper has `α > 0`; `α = 0` is the trivial case `D_0 = 1`).

Blueprint: `plans/track1.md`, section "Series.lean".
-/

noncomputable section

open MeasureTheory Real Finset Filter Topology

namespace Pizzetti.Interior

/-! ### The variables `w`, `v`, `ε` -/

theorem wVar_pos {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) : 0 < wVar z := by
  unfold wVar
  nlinarith

theorem vVar_eq_inv (z : ℝ) : vVar z = (wVar z)⁻¹ := rfl

theorem wVar_mul_vVar {z : ℝ} (hw : wVar z ≠ 0) : wVar z * vVar z = 1 := by
  rw [vVar_eq_inv]
  exact mul_inv_cancel₀ hw

/-- Eq. (372): `1 - r² = w (1 - ε)`. -/
theorem one_sub_norm_sq_eq {z : ℝ} (hw : wVar z ≠ 0) (u : ℂ) :
    1 - ‖u‖ ^ 2 = wVar z * (1 - epsDisk z u) := by
  unfold epsDisk
  field_simp
  unfold wVar
  ring

theorem epsMax_nonneg {z p : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) (hp : 0 ≤ p) : 0 ≤ epsMax z p := by
  unfold epsMax
  refine div_nonneg ?_ (wVar_pos hz hz1).le
  nlinarith [mul_nonneg hz hp, sq_nonneg p]

/-- Eq. (376): `|ε| ≤ ε_max` on the occulting disk. -/
theorem abs_epsDisk_le {z p : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) {u : ℂ}
    (hu : u ∈ occulterDisk z p) : |epsDisk z u| ≤ epsMax z p := by
  have hd : ‖u - z‖ ≤ p := (mem_occulterDisk_iff z p u).1 hu
  have hw : 0 < wVar z := wVar_pos hz hz1
  have hp : 0 ≤ p := le_trans (norm_nonneg _) hd
  have hsq : ‖u‖ ^ 2 - z ^ 2 = 2 * z * (u - z).re + ‖u - z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hre : |(u - z).re| ≤ p := (Complex.abs_re_le_norm _).trans hd
  obtain ⟨hre1, hre2⟩ := abs_le.1 hre
  have hn2 : ‖u - z‖ ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
  have hn0 : 0 ≤ ‖u - z‖ ^ 2 := sq_nonneg _
  have hX : |2 * z * (u - z).re + ‖u - z‖ ^ 2| ≤ 2 * z * p + p ^ 2 := by
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg hz (by linarith : (0 : ℝ) ≤ (u - z).re + p), sq_nonneg p]
    · nlinarith [mul_nonneg hz (sub_nonneg.2 hre2), sq_nonneg p]
  unfold epsDisk epsMax
  rw [abs_div, abs_of_pos hw, hsq]
  exact div_le_div_of_nonneg_right hX hw.le

/-- `ε_max < 1 ↔ z + p < 1` (Sect. 5.1). -/
theorem epsMax_lt_one_iff {z p : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) (hp : 0 ≤ p) :
    epsMax z p < 1 ↔ z + p < 1 := by
  have hw : 0 < wVar z := wVar_pos hz hz1
  unfold epsMax
  rw [div_lt_one hw]
  unfold wVar
  constructor
  · intro h
    nlinarith [mul_nonneg hz hp]
  · intro h
    nlinarith [mul_nonneg hz hp]

/-- Convenience form of `epsMax_lt_one_iff` under the standing hypotheses of Theorem 1. -/
theorem epsMax_lt_one {z p : ℝ} (hz : 0 ≤ z) (hp : 0 ≤ p) (h : z + p < 1) : epsMax z p < 1 :=
  (epsMax_lt_one_iff hz (by linarith) hp).2 h

/-- `|ε(u)| < 1` on the occulter when `z + p < 1`. -/
theorem abs_epsDisk_lt_one {z p : ℝ} (hz : 0 ≤ z) (hp : 0 ≤ p) (h : z + p < 1) {u : ℂ}
    (hu : u ∈ occulterDisk z p) : |epsDisk z u| < 1 :=
  (abs_epsDisk_le hz (by linarith) hu).trans_lt (epsMax_lt_one hz hp h)

/-- `|⟨ε^m⟩| ≤ ε_max^m`. -/
theorem abs_diskMoment_le {z p : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) (hp : 0 < p) (m : ℕ) :
    |diskMoment z p m| ≤ epsMax z p ^ m := by
  have hpi : 0 < Real.pi * p ^ 2 := mul_pos Real.pi_pos (pow_pos hp 2)
  have hC : ∀ u ∈ occulterDisk z p, ‖epsDisk z u ^ m‖ ≤ epsMax z p ^ m := by
    intro u hu
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_epsDisk_le hz hz1 hu) m
  have hI : ‖∫ u in occulterDisk z p, epsDisk z u ^ m‖ ≤
      epsMax z p ^ m * (Real.pi * p ^ 2) := by
    have h : ‖∫ u in occulterDisk z p, epsDisk z u ^ m‖ ≤
        epsMax z p ^ m * volume.real (occulterDisk z p) :=
      norm_setIntegral_le_of_norm_le_const (volume_occulterDisk_lt_top z p) hC
    rwa [volume_real_occulterDisk z hp.le] at h
  simp only [diskMoment, diskAvg]
  rw [abs_mul, abs_of_pos (inv_pos.2 hpi)]
  have hkey : (Real.pi * p ^ 2)⁻¹ * (epsMax z p ^ m * (Real.pi * p ^ 2)) = epsMax z p ^ m := by
    field_simp
  calc (Real.pi * p ^ 2)⁻¹ * |∫ u in occulterDisk z p, epsDisk z u ^ m|
      ≤ (Real.pi * p ^ 2)⁻¹ * (epsMax z p ^ m * (Real.pi * p ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (inv_pos.2 hpi).le
        rw [← Real.norm_eq_abs]
        exact hI
    _ = epsMax z p ^ m := hkey

/-! ### The coefficients `β_m(α)` (Eqs. 380, 411–412) -/

@[simp] theorem betaCoeff_zero (α : ℝ) : betaCoeff α 0 = 1 := by
  simp [betaCoeff]

theorem betaCoeff_one (α : ℝ) : betaCoeff α 1 = -(α / 2) := by
  simp [betaCoeff]

/-- Recursion `β_{m+1} = β_m (m - α/2)/(m + 1)`, the source of Eq. (412). -/
theorem betaCoeff_succ (α : ℝ) (m : ℕ) :
    betaCoeff α (m + 1) = betaCoeff α m * (((m : ℝ) - α / 2) / ((m : ℝ) + 1)) := by
  unfold betaCoeff
  rw [Finset.prod_range_succ, Nat.factorial_succ, pow_succ]
  push_cast
  have h1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((m.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- `β_m(α) = (-1)^m C(α/2, m)` with Mathlib's generalized binomial `Ring.choose`. -/
theorem betaCoeff_eq_choose (α : ℝ) (m : ℕ) :
    betaCoeff α m = (-1 : ℝ) ^ m * Ring.choose (α / 2) m := by
  rw [Ring.choose_eq_smul, ← Polynomial.aeval_eq_smeval, Polynomial.aeval_def,
    Polynomial.eval₂_eq_eval_map, descPochhammer_map, descPochhammer_eval_eq_prod_range,
    betaCoeff, smul_eq_mul]
  ring

/-- Even-integer termination: `β_m(2n) = 0` for `m > n`. -/
theorem betaCoeff_two_mul_eq_zero {n m : ℕ} (h : n < m) : betaCoeff (2 * n) m = 0 := by
  unfold betaCoeff
  have hz : ∏ i ∈ Finset.range m, (2 * (n : ℝ) / 2 - (i : ℝ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.2 h) (by
      show (2 * (n : ℝ)) / 2 - (n : ℝ) = 0
      ring)
  rw [hz]
  simp

/-- If `α` is not an even integer, no `β_m(α)` vanishes. -/
theorem betaCoeff_ne_zero {α : ℝ} (hev : ∀ n : ℕ, α ≠ 2 * n) (m : ℕ) : betaCoeff α m ≠ 0 := by
  unfold betaCoeff
  have hP : ∏ i ∈ Finset.range m, (α / 2 - (i : ℝ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _ hi
    have hi' : α / 2 - (i : ℝ) = 0 := hi
    exact hev i (by linarith)
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hP)
    (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m))

/-- Theorem 1, sign claim: `β_m(α) < 0` for `0 < α < 2`, `m ≥ 1`. -/
theorem betaCoeff_neg {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {m : ℕ} (hm : 1 ≤ m) :
    betaCoeff α m < 0 := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [betaCoeff_one]
    linarith
  | succ k hk ih =>
    rw [betaCoeff_succ]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1 : (0 : ℝ) < ((k : ℝ) - α / 2) / ((k : ℝ) + 1) := by
      apply div_pos
      · linarith
      · positivity
    exact mul_neg_of_neg_of_pos ih h1

/-- Eq. (411): `sgn β_m = (-1)^⌈α/2⌉` for `m > α/2` (`α` not an even integer). -/
theorem sign_mul_betaCoeff_pos {α : ℝ} (hα : 0 < α) (hev : ∀ n : ℕ, α ≠ 2 * n) {m : ℕ}
    (hm : α / 2 < m) : 0 < (-1 : ℝ) ^ ⌈α / 2⌉₊ * betaCoeff α m := by
  -- `hα` is not needed: the argument only uses `hev` and `hm`.
  have _hα_unused := hα
  have hgt : ∀ j : ℕ, ⌈α / 2⌉₊ ≤ j → α / 2 < j := by
    intro j hj
    have h1 : α / 2 ≤ (j : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hj)
    refine lt_of_le_of_ne h1 (fun h2 => hev j ?_)
    linarith
  have hbase : 0 < (-1 : ℝ) ^ ⌈α / 2⌉₊ * betaCoeff α ⌈α / 2⌉₊ := by
    unfold betaCoeff
    have hP : 0 < ∏ i ∈ Finset.range ⌈α / 2⌉₊, (α / 2 - (i : ℝ)) := by
      apply Finset.prod_pos
      intro i hi
      have hik : (i : ℝ) < α / 2 := Nat.lt_ceil.1 (Finset.mem_range.1 hi)
      linarith
    have hsq : (-1 : ℝ) ^ ⌈α / 2⌉₊ * (-1 : ℝ) ^ ⌈α / 2⌉₊ = 1 := by
      rw [← pow_add]
      exact Even.neg_one_pow ⟨⌈α / 2⌉₊, rfl⟩
    have hfac : (0 : ℝ) < ((⌈α / 2⌉₊).factorial : ℝ) := by positivity
    have hrw : (-1 : ℝ) ^ ⌈α / 2⌉₊ * (((-1 : ℝ) ^ ⌈α / 2⌉₊ *
        (∏ i ∈ Finset.range ⌈α / 2⌉₊, (α / 2 - (i : ℝ)))) / ((⌈α / 2⌉₊).factorial : ℝ)) =
        ((-1 : ℝ) ^ ⌈α / 2⌉₊ * (-1 : ℝ) ^ ⌈α / 2⌉₊) *
          (∏ i ∈ Finset.range ⌈α / 2⌉₊, (α / 2 - (i : ℝ))) / ((⌈α / 2⌉₊).factorial : ℝ) := by
      ring
    rw [hrw, hsq, one_mul]
    exact div_pos hP hfac
  have key : ∀ j : ℕ, ⌈α / 2⌉₊ ≤ j → 0 < (-1 : ℝ) ^ ⌈α / 2⌉₊ * betaCoeff α j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact hbase
    | succ i hi ih =>
      rw [betaCoeff_succ, ← mul_assoc]
      apply mul_pos ih
      apply div_pos
      · linarith [hgt i hi]
      · positivity
  exact key m (Nat.ceil_le.2 hm.le)

theorem sign_mul_betaCoeff_eq_abs {α : ℝ} (hα : 0 < α) (hev : ∀ n : ℕ, α ≠ 2 * n) {m : ℕ}
    (hm : α / 2 < m) : (-1 : ℝ) ^ ⌈α / 2⌉₊ * betaCoeff α m = |betaCoeff α m| := by
  have hpos := sign_mul_betaCoeff_pos hα hev hm
  have habs : |(-1 : ℝ) ^ ⌈α / 2⌉₊ * betaCoeff α m| = |betaCoeff α m| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [← habs, abs_of_pos hpos]

/-- Eq. (412): `|β_{m+1}| / |β_m| = (m - α/2)/(m + 1)` for `m > α/2`. -/
theorem abs_betaCoeff_succ_div {α : ℝ} {m : ℕ} (hm : α / 2 < m) (hβ : betaCoeff α m ≠ 0) :
    |betaCoeff α (m + 1)| / |betaCoeff α m| = ((m : ℝ) - α / 2) / ((m : ℝ) + 1) := by
  have hβ' : |betaCoeff α m| ≠ 0 := abs_ne_zero.2 hβ
  have hr : 0 ≤ ((m : ℝ) - α / 2) / ((m : ℝ) + 1) :=
    div_nonneg (by linarith) (by positivity)
  rw [betaCoeff_succ, abs_mul, abs_of_nonneg hr]
  exact mul_div_cancel_left₀ _ hβ'

/-- Eq. (412), ratio `< 1`: `|β_m|` is non-increasing for `m ≥ α/2`. -/
theorem abs_betaCoeff_succ_le {α : ℝ} (hα : 0 ≤ α) {m : ℕ} (hm : α / 2 ≤ m) :
    |betaCoeff α (m + 1)| ≤ |betaCoeff α m| := by
  have hr0 : 0 ≤ ((m : ℝ) - α / 2) / ((m : ℝ) + 1) :=
    div_nonneg (by linarith) (by positivity)
  have hr1 : ((m : ℝ) - α / 2) / ((m : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).2 (by linarith)
  rw [betaCoeff_succ, abs_mul, abs_of_nonneg hr0]
  exact mul_le_of_le_one_right (abs_nonneg _) hr1

theorem abs_betaCoeff_le_of_le {α : ℝ} (hα : 0 ≤ α) {m n : ℕ} (hm : α / 2 ≤ m) (hmn : m ≤ n) :
    |betaCoeff α n| ≤ |betaCoeff α m| := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    exact le_trans (abs_betaCoeff_succ_le hα (hm.trans (Nat.cast_le.2 hi))) ih

/-! ### Binomial series -/

/-- Binomial series `(1 - x)^{α/2} = ∑ β_m x^m` for `|x| < 1` (from Mathlib's
`Real.one_add_rpow_hasFPowerSeriesOnBall_zero`). -/
theorem hasSum_betaCoeff_mul_pow (α : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun m => betaCoeff α m * x ^ m) ((1 - x) ^ (α / 2)) := by
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := α / 2)).hasSum
    (y := -x) (by simpa [eNorm_eq_nnNorm, ← NNReal.coe_lt_coe] using hx)
  simp only [zero_add, binomialSeries_apply, List.ofFn_const, List.prod_replicate,
    smul_eq_mul] at h
  convert h using 1
  ext m; rw [betaCoeff_eq_choose, neg_pow]; ring

/-- `∑ |β_m| r^m < ∞` for `0 ≤ r < 1` (ratio test with Eq. 412). -/
theorem summable_abs_betaCoeff_mul_pow {α : ℝ} (hα : 0 ≤ α) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) : Summable fun m => |betaCoeff α m| * r ^ m := by
  refine summable_of_ratio_norm_eventually_le hr1 ?_
  refine Filter.eventually_atTop.2 ⟨⌈α / 2⌉₊, fun n hn => ?_⟩
  have hn' : α / 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h1 : |betaCoeff α (n + 1)| ≤ |betaCoeff α n| := abs_betaCoeff_succ_le hα hn'
  have hnn1 : 0 ≤ |betaCoeff α (n + 1)| * r ^ (n + 1) :=
    mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _)
  have hnn2 : 0 ≤ |betaCoeff α n| * r ^ n := mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _)
  show ‖|betaCoeff α (n + 1)| * r ^ (n + 1)‖ ≤ r * ‖|betaCoeff α n| * r ^ n‖
  rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2, pow_succ]
  have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (pow_nonneg hr0 n) hr0)
  nlinarith [h2]

/-- Pointwise expansion on the occulter:
`(1 - r²)^{α/2} = ∑_m w^{α/2} β_m ε^m`. -/
theorem hasSum_rpow_on_occulter (α : ℝ) {z p : ℝ} (hz : 0 ≤ z) (hp : 0 ≤ p) (h : z + p < 1)
    {u : ℂ} (hu : u ∈ occulterDisk z p) :
    HasSum (fun m => (wVar z) ^ (α / 2) * (betaCoeff α m * epsDisk z u ^ m))
      ((1 - ‖u‖ ^ 2) ^ (α / 2)) := by
  have hz1 : z < 1 := by linarith
  have hw : 0 < wVar z := wVar_pos hz hz1
  have hε : |epsDisk z u| < 1 := abs_epsDisk_lt_one hz hp h hu
  have hε1 : epsDisk z u < 1 := lt_of_le_of_lt (le_abs_self _) hε
  have hy : 0 ≤ 1 - epsDisk z u := by linarith
  rw [one_sub_norm_sq_eq hw.ne' u, Real.mul_rpow hw.le hy]
  exact (hasSum_betaCoeff_mul_pow α hε).mul_left (wVar z ^ (α / 2))

/-! ### Theorem 1 -/

/-- Theorem 1, absolute convergence: `∑ |β_m ⟨ε^m⟩| < ∞`. -/
theorem summable_norm_betaCoeff_mul_diskMoment {α : ℝ} (hα : 0 ≤ α) {z p : ℝ} (hz : 0 ≤ z)
    (hp : 0 < p) (h : z + p < 1) :
    Summable fun m => ‖betaCoeff α m * diskMoment z p m‖ := by
  have hz1 : z < 1 := by linarith
  refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_)
    (summable_abs_betaCoeff_mul_pow hα (epsMax_nonneg hz hz1 hp.le) (epsMax_lt_one hz hp.le h))
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_diskMoment_le hz hz1 hp m) (abs_nonneg _)

/-- Theorem 1 in `HasSum` form: `∑_m w^{α/2} β_m ⟨ε^m⟩ = D_α`. -/
theorem hasSum_D_alpha {α : ℝ} (hα : 0 ≤ α) {z p : ℝ} (hz : 0 ≤ z) (hp : 0 < p)
    (h : z + p < 1) :
    HasSum (fun m => (wVar z) ^ (α / 2) * (betaCoeff α m * diskMoment z p m)) (D_alpha α z p) := by
  have hz1 : z < 1 := by linarith
  have hw : 0 < wVar z := wVar_pos hz hz1
  have hW : 0 ≤ wVar z ^ (α / 2) := Real.rpow_nonneg hw.le _
  have hε0 : 0 ≤ epsMax z p := epsMax_nonneg hz hz1 hp.le
  have hε1 : epsMax z p < 1 := epsMax_lt_one hz hp.le h
  have hpi : 0 < Real.pi * p ^ 2 := mul_pos Real.pi_pos (pow_pos hp 2)
  -- pointwise bound of the summands on the occulter
  have hbd : ∀ m : ℕ, ∀ u ∈ occulterDisk z p,
      ‖wVar z ^ (α / 2) * (betaCoeff α m * epsDisk z u ^ m)‖ ≤
        wVar z ^ (α / 2) * (|betaCoeff α m| * epsMax z p ^ m) := by
    intro m u hu
    have hpow : |epsDisk z u| ^ m ≤ epsMax z p ^ m :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_epsDisk_le hz hz1 hu) m
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hW, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)) hW
  -- each summand is integrable on the occulter
  have hF_int : ∀ m : ℕ, Integrable
      (fun u : ℂ => wVar z ^ (α / 2) * (betaCoeff α m * epsDisk z u ^ m))
      (volume.restrict (occulterDisk z p)) := by
    intro m
    have hc : Continuous (fun u : ℂ => wVar z ^ (α / 2) * (betaCoeff α m * epsDisk z u ^ m)) :=
      continuous_const.mul (continuous_const.mul (continuous_epsDisk_pow z m))
    exact integrableOn_occulterDisk_of_continuous z p hc
  -- the integrals of the norms are summable
  have hF_sum : Summable fun m : ℕ =>
      ∫ u, ‖wVar z ^ (α / 2) * (betaCoeff α m * epsDisk z u ^ m)‖
        ∂(volume.restrict (occulterDisk z p)) := by
    have hbound : ∀ m : ℕ,
        ∫ u, ‖wVar z ^ (α / 2) * (betaCoeff α m * epsDisk z u ^ m)‖
          ∂(volume.restrict (occulterDisk z p)) ≤
          (wVar z ^ (α / 2) * (|betaCoeff α m| * epsMax z p ^ m)) * (Real.pi * p ^ 2) := by
      intro m
      have hI0 : 0 ≤ ∫ u in occulterDisk z p,
          ‖wVar z ^ (α / 2) * (betaCoeff α m * epsDisk z u ^ m)‖ :=
        integral_nonneg fun u => norm_nonneg _
      have h1 : ‖∫ u in occulterDisk z p,
            ‖wVar z ^ (α / 2) * (betaCoeff α m * epsDisk z u ^ m)‖‖ ≤
          (wVar z ^ (α / 2) * (|betaCoeff α m| * epsMax z p ^ m)) *
            volume.real (occulterDisk z p) :=
        norm_setIntegral_le_of_norm_le_const (volume_occulterDisk_lt_top z p)
          (fun u hu => by
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact hbd m u hu)
      rw [volume_real_occulterDisk z hp.le, Real.norm_of_nonneg hI0] at h1
      exact h1
    have hsum0 : Summable fun m : ℕ =>
        (wVar z ^ (α / 2) * (|betaCoeff α m| * epsMax z p ^ m)) * (Real.pi * p ^ 2) :=
      ((summable_abs_betaCoeff_mul_pow hα hε0 hε1).mul_left (wVar z ^ (α / 2))).mul_right
        (Real.pi * p ^ 2)
    exact Summable.of_nonneg_of_le (fun m => integral_nonneg fun u => norm_nonneg _) hbound hsum0
  -- termwise integration
  have hsum := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hint : ∫ u in occulterDisk z p, (∑' m : ℕ,
      wVar z ^ (α / 2) * (betaCoeff α m * epsDisk z u ^ m)) =
      ∫ u in occulterDisk z p, (1 - ‖u‖ ^ 2) ^ (α / 2) :=
    setIntegral_congr_fun (measurableSet_occulterDisk z p)
      (fun u hu => (hasSum_rpow_on_occulter α hz hp.le h hu).tsum_eq)
  rw [hint] at hsum
  have hfin := hsum.mul_left (Real.pi * p ^ 2)⁻¹
  have hD : D_alpha α z p = (Real.pi * p ^ 2)⁻¹ * ∫ u in occulterDisk z p, (1 - ‖u‖ ^ 2) ^ (α / 2) :=
    rfl
  have hfun : (fun m : ℕ => wVar z ^ (α / 2) * (betaCoeff α m * diskMoment z p m)) =
      fun m : ℕ => (Real.pi * p ^ 2)⁻¹ *
        ∫ u in occulterDisk z p, wVar z ^ (α / 2) * (betaCoeff α m * epsDisk z u ^ m) := by
    funext m
    simp only [diskMoment, diskAvg, MeasureTheory.integral_const_mul]
    ring
  rw [hD, hfun]
  exact hfin

/-- **Theorem 1** (`thm:series`, Eq. 400):
`D_α(z, p) = w^{α/2} ∑_{m ≥ 0} β_m(α) ⟨ε^m⟩` for `z ≥ 0`, `p > 0`, `z + p < 1`, `α ≥ 0`. -/
theorem D_alpha_eq_tsum {α : ℝ} (hα : 0 ≤ α) {z p : ℝ} (hz : 0 ≤ z) (hp : 0 < p)
    (h : z + p < 1) :
    D_alpha α z p = (wVar z) ^ (α / 2) * ∑' m, betaCoeff α m * diskMoment z p m := by
  rw [← (hasSum_D_alpha hα hz hp h).tsum_eq, tsum_mul_left]

/-- `D_α = lim_{M → ∞} S_M` (Sect. 5.2). -/
theorem tendsto_S_M {α : ℝ} (hα : 0 ≤ α) {z p : ℝ} (hz : 0 ≤ z) (hp : 0 < p) (h : z + p < 1) :
    Tendsto (fun M => S_M α z p M) atTop (𝓝 (D_alpha α z p)) := by
  have h1 := (hasSum_D_alpha hα hz hp h).tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  refine h1.congr (fun M => ?_)
  simp only [Function.comp_apply, S_M, Finset.mul_sum]

/-- Even-integer termination: for `α = 2n` the series stops at `m = n`, so `S_M = D_{2n}`
for every `M ≥ n`. -/
theorem D_alpha_eq_S_M_of_even {n M : ℕ} (hnM : n ≤ M) {z p : ℝ} (hz : 0 ≤ z) (hp : 0 < p)
    (h : z + p < 1) : D_alpha (2 * n) z p = S_M (2 * n) z p M := by
  have hα : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
  have hD := hasSum_D_alpha hα hz hp h
  have hfin : HasSum
      (fun m => (wVar z) ^ ((2 * (n : ℝ)) / 2) *
        (betaCoeff (2 * (n : ℝ)) m * diskMoment z p m))
      (∑ m ∈ Finset.range (M + 1), (wVar z) ^ ((2 * (n : ℝ)) / 2) *
        (betaCoeff (2 * (n : ℝ)) m * diskMoment z p m)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro m hm
    rw [Finset.mem_range] at hm
    simp only [betaCoeff_two_mul_eq_zero (n := n) (m := m) (by omega), zero_mul, mul_zero]
  rw [hD.unique hfin]
  unfold S_M
  rw [Finset.mul_sum]

end Pizzetti.Interior
