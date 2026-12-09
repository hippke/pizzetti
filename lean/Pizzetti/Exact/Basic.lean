import Pizzetti.Defs
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Probability.Distributions.Beta
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Track 3 shared helpers: rim geometry, clamped intensity, real Euler integral for `₂F₁`

Helpers shared by `Pizzetti.Exact.LineIntegral`, `Pizzetti.Exact.AppellF1` and
`Pizzetti.Exact.Derivatives` (see `plans/track3.md`).

* `muPow α u = (max (1 - ‖u‖²) 0) ^ (α/2)` is the intensity `μ^α` extended by `0` outside the
  stellar disk. For `α > 0` it is continuous on all of `ℂ`, and
  `P_alpha α z p = ∫ u in occulterDisk z p, muPow α u` (no regime split needed).
* `rimPt z p φ = z + p e^{iφ}` and `rimS z p φ = ‖rimPt z p φ‖² = z² + p² + 2 z p cos φ`.
* `eulerHyp a b c x` is the real Euler integral of DLMF 15.6.1, normalised by `Β(b, c - b)`;
  `ordinaryHypergeometric_eq_eulerHyp` identifies it with Mathlib's real `₂F₁` on `|x| < 1`
  via TauCeti's `Complex.regularizedGaussHGFun_eq_eulerIntegral`.
* `integral_half_angle_sub` is the substitution `t = cos²(φ/2) = (1 + cos φ)/2` that turns every
  rim integral into a Beta-weighted integral over `[0, 1]`.
-/

noncomputable section

open MeasureTheory Real Set

namespace Pizzetti.Exact

/-! ### Clamped intensity and rim geometry -/

/-- The intensity `μ^α = (1 - r²)^{α/2}`, clamped to `0` outside the stellar disk. -/
def muPow (α : ℝ) (u : ℂ) : ℝ := (max (1 - ‖u‖ ^ 2) 0) ^ (α / 2)

/-- The point `z + p e^{iφ}` on the rim of the occulter (occulter-centred angle `φ`). -/
def rimPt (z p φ : ℝ) : ℂ := (z : ℂ) + (p : ℂ) * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I)

/-- `r(φ)² = z² + p² + 2 z p cos φ` on the occulter rim (Sect. 2.3). -/
def rimS (z p φ : ℝ) : ℝ := z ^ 2 + p ^ 2 + 2 * z * p * Real.cos φ

theorem continuous_muPow {α : ℝ} (hα : 0 < α) : Continuous (muPow α) := by
  unfold muPow
  refine Continuous.rpow_const ?_ (fun _ => Or.inr (by linarith))
  exact (continuous_const.sub (continuous_norm.pow 2)).max continuous_const

theorem muPow_of_norm_le {α : ℝ} {u : ℂ} (hu : ‖u‖ ≤ 1) :
    muPow α u = (1 - ‖u‖ ^ 2) ^ (α / 2) := by
  unfold muPow
  have h0 : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  rw [max_eq_left h0]

theorem muPow_of_one_lt_norm {α : ℝ} (hα : 0 < α) {u : ℂ} (hu : 1 < ‖u‖) : muPow α u = 0 := by
  unfold muPow
  have h0 : 1 - ‖u‖ ^ 2 < 0 := by nlinarith [norm_nonneg u]
  rw [max_eq_right h0.le, Real.zero_rpow (div_pos hα two_pos).ne']

theorem muPow_nonneg (α : ℝ) (u : ℂ) : 0 ≤ muPow α u := by
  unfold muPow
  exact Real.rpow_nonneg (le_max_right _ _) _

theorem muPow_le_one {α : ℝ} (hα : 0 ≤ α) (u : ℂ) : muPow α u ≤ 1 := by
  unfold muPow
  exact Real.rpow_le_one (le_max_right _ _)
    (max_le (by nlinarith [sq_nonneg ‖u‖]) zero_le_one) (div_nonneg hα two_pos.le)

theorem norm_rimPt_sq (z p φ : ℝ) : ‖rimPt z p φ‖ ^ 2 = rimS z p φ := by
  have h := Real.sin_sq_add_cos_sq φ
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [rimPt, rimS, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  linear_combination p ^ 2 * h

/-- `1 - r² = x - 4 z p cos²(φ/2)`, written with `cos²(φ/2) = (1 + cos φ)/2`. -/
theorem one_sub_rimS (z p φ : ℝ) :
    1 - rimS z p φ = xVar z p - 4 * z * p * ((1 + Real.cos φ) / 2) := by
  unfold rimS xVar
  ring

/-- `r² - z² + p² = 2 p (p + z cos φ)` on the rim. -/
theorem rimS_add_sq_sub_sq (z p φ : ℝ) :
    rimS z p φ + (p ^ 2 - z ^ 2) = 2 * p * (p + z * Real.cos φ) := by
  unfold rimS
  ring

/-- For `0 < p < z` the rim never meets the stellar centre: `(z - p)² ≤ r(φ)²`. -/
theorem sMinus_le_rimS {z p : ℝ} (hp : 0 ≤ p) (hz : 0 ≤ z) (φ : ℝ) :
    sMinus z p ≤ rimS z p φ := by
  unfold sMinus rimS
  have h : 0 ≤ z * p * (1 + Real.cos φ) :=
    mul_nonneg (mul_nonneg hz hp) (by linarith [Real.neg_one_le_cos φ])
  nlinarith [h]

theorem rimS_le_sPlus {z p : ℝ} (hp : 0 ≤ p) (hz : 0 ≤ z) (φ : ℝ) :
    rimS z p φ ≤ sPlus z p := by
  unfold sPlus rimS
  have h : 0 ≤ z * p * (1 - Real.cos φ) :=
    mul_nonneg (mul_nonneg hz hp) (by linarith [Real.cos_le_one φ])
  nlinarith [h]

/-! ### Real Euler integral for the Gauss function -/

/-- Casting the rising factorial polynomial evaluated at a real point to `ℂ`. -/
private lemma ascPochhammer_eval_ofReal_cast (n : ℕ) (a : ℝ) :
    (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (a : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    push_cast
    rw [ih]

/-- Positivity of `1 - x t` on `[0, 1]` when `x < 1`. -/
private lemma one_sub_mul_pos {x t : ℝ} (hx : x < 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < 1 - x * t := by
  rcases le_total 0 x with h | h
  · nlinarith [mul_nonneg h (sub_nonneg.mpr ht.2)]
  · nlinarith [mul_nonneg (neg_nonneg.mpr h) ht.1]

/-- Real Euler integral (DLMF 15.6.1), normalised so that it equals `₂F₁(a, b; c; x)` when
`0 < b < c` and `|x| < 1`. -/
def eulerHyp (a b c x : ℝ) : ℝ :=
  (ProbabilityTheory.beta b (c - b))⁻¹ *
    ∫ t in (0 : ℝ)..1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a)

/-- The real Gauss function is the restriction of the complex one. -/
theorem ofReal_ordinaryHypergeometric (a b c x : ℝ) :
    ((₂F₁ a b c x : ℝ) : ℂ) = ₂F₁ (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) := by
  simp only [ordinaryHypergeometric_eq_tsum]
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  simp only [smul_eq_mul]
  push_cast
  simp only [ascPochhammer_eval_ofReal_cast]

/-- **Euler's integral, real form.** Bridge from TauCeti's
`Complex.regularizedGaussHGFun_eq_eulerIntegral`. -/
theorem ordinaryHypergeometric_eq_eulerHyp (a : ℝ) {b c x : ℝ} (hb : 0 < b) (hbc : b < c)
    (hx : |x| < 1) : ₂F₁ a b c x = eulerHyp a b c x := by
  have hc0 : 0 < c := by linarith
  have hcb : 0 < c - b := by linarith
  have hx1 : x < 1 := (abs_lt.mp hx).2
  have hint : (∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ ((b : ℂ) - 1) * (1 - (t : ℂ)) ^ ((c : ℂ) - b - 1) *
      (1 - (x : ℂ) * (t : ℂ)) ^ (-(a : ℂ))) =
      ((∫ t in (0 : ℝ)..1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have h0 : 0 ≤ t := ht.1
    have h2 : 0 ≤ 1 - t := by linarith [ht.2]
    have h1 : 0 ≤ 1 - x * t := (one_sub_mul_pos hx1 ht).le
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_neg,
      Complex.ofReal_cpow h0, Complex.ofReal_cpow h2, Complex.ofReal_cpow h1]
  have hcb' : (c : ℂ) - b = ((c - b : ℝ) : ℂ) := by push_cast; ring
  have hcC : ∀ k : ℕ, (c : ℂ) ≠ -(k : ℂ) := by
    intro k h
    have h2 : c = -(k : ℝ) := by exact_mod_cast h
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  have hdiv := Complex.ordinaryHypergeometric_div_Gamma_eq (a := (a : ℂ)) (b := (b : ℂ))
    (c := (c : ℂ)) (z := (x : ℂ)) hcC
  have hreg := Complex.regularizedGaussHGFun_eq_eulerIntegral (a : ℂ) (b := (b : ℂ))
    (c := (c : ℂ)) (z := (x : ℂ)) (by simpa using hb) (by simpa using hbc) (by simpa using hx)
  rw [Complex.eulerIntegral_def, hint, ← hdiv, hcb'] at hreg
  simp only [Complex.Gamma_ofReal] at hreg
  apply Complex.ofReal_injective
  rw [ofReal_ordinaryHypergeometric]
  unfold eulerHyp
  rw [ProbabilityTheory.beta, show b + (c - b) = c by ring]
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div]
  rw [inv_div]
  rw [div_eq_iff (by exact_mod_cast (Real.Gamma_pos_of_pos hc0).ne' : (Real.Gamma c : ℂ) ≠ 0)]
    at hreg
  rw [hreg]
  ring

/-- Interval integrability of the real Euler integrand for `0 < b < c` and `x < 1`. -/
theorem intervalIntegrable_eulerHyp_integrand (a : ℝ) {b c x : ℝ} (hb : 0 < b) (hbc : b < c)
    (hx : x < 1) :
    IntervalIntegrable (fun t : ℝ => t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a))
      volume 0 1 := by
  have hcb : 0 < c - b := by linarith
  have hβ := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := b) (b := c - b) hb hcb
    (u := 0) (v := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  refine hβ.mul_continuousOn ?_
  refine ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl ?_
  exact (one_sub_mul_pos hx ht).ne'

/-! ### Half-angle substitution -/

/-- `1 ± cos x > 0` whenever `sin x > 0`. -/
private lemma one_pm_cos_pos {x : ℝ} (hs : 0 < Real.sin x) :
    0 < 1 + Real.cos x ∧ 0 < 1 - Real.cos x := by
  have h := Real.sin_sq_add_cos_sq x
  have h1 := Real.cos_le_one x
  have h2 := Real.neg_one_le_cos x
  constructor
  · nlinarith [mul_pos hs hs]
  · nlinarith [mul_pos hs hs]

/-- The Jacobian `|dt/dφ|` of the substitution `t = (1 + cos φ)/2` cancels the Beta weight. -/
private lemma halfAngle_jac (x : ℝ) (hs : 0 < Real.sin x) :
    |-(Real.sin x) / 2| * (((1 + Real.cos x) / 2) ^ (-(1 / 2 : ℝ)) *
      (1 - (1 + Real.cos x) / 2) ^ (-(1 / 2 : ℝ))) = 1 := by
  obtain ⟨hc1, hc2⟩ := one_pm_cos_pos hs
  have hu : 0 ≤ (1 + Real.cos x) / 2 := by linarith
  have hv : 0 ≤ 1 - (1 + Real.cos x) / 2 := by linarith
  have hsq : (1 + Real.cos x) / 2 * (1 - (1 + Real.cos x) / 2) = (Real.sin x / 2) ^ 2 := by
    linear_combination (-1 / 4 : ℝ) * Real.sin_sq_add_cos_sq x
  have h3 : ((Real.sin x / 2) ^ 2) ^ (-(1 / 2 : ℝ)) = (Real.sin x / 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hs.le (by norm_num)),
      ← Real.rpow_neg_one]
    norm_num
  rw [← Real.mul_rpow hu hv, hsq, h3, abs_of_neg (by linarith : -(Real.sin x) / 2 < 0)]
  have hne : Real.sin x ≠ 0 := hs.ne'
  field_simp

/-- Even integrands of `cos φ` over a full period, for continuous `h`: `∫₀^{2π} = 2 ∫₀^π`. -/
private lemma integral_comp_cos_two_pi_aux (h : ℝ → ℝ) (hh : Continuous h) :
    ∫ φ in (0 : ℝ)..2 * π, h (Real.cos φ) = 2 * ∫ φ in (0 : ℝ)..π, h (Real.cos φ) := by
  have hc : Continuous fun φ => h (Real.cos φ) := hh.comp Real.continuous_cos
  have hsplit : (∫ φ in (0 : ℝ)..2 * π, h (Real.cos φ)) =
      (∫ φ in (0 : ℝ)..π, h (Real.cos φ)) + ∫ φ in π..2 * π, h (Real.cos φ) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 π)
      (hc.intervalIntegrable π (2 * π))]
  have hrefl : (∫ φ in π..2 * π, h (Real.cos φ)) = ∫ φ in (0 : ℝ)..π, h (Real.cos φ) := by
    have e := intervalIntegral.integral_comp_sub_left (fun φ => h (Real.cos φ)) (2 * π)
      (a := π) (b := 2 * π)
    rw [show 2 * π - 2 * π = 0 by ring, show 2 * π - π = π by ring] at e
    simp only [Real.cos_two_pi_sub] at e
    exact e
  rw [hsplit, hrefl]
  ring

/-- Half-period form of the half-angle substitution (Lebesgue change of variables). -/
private lemma halfAngle_half_aux (g : ℝ → ℝ) :
    ∫ φ in (0 : ℝ)..π, g ((1 + Real.cos φ) / 2) =
      ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) * g t := by
  have hinj : Set.InjOn (fun φ : ℝ => (1 + Real.cos φ) / 2) (Ioo 0 π) := by
    intro x hx y hy hxy
    have hxy' : (1 + Real.cos x) / 2 = (1 + Real.cos y) / 2 := hxy
    have hc : Real.cos x = Real.cos y := by linarith
    exact Real.injOn_cos (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hc
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) π,
      HasDerivWithinAt (fun φ : ℝ => (1 + Real.cos φ) / 2) (-(Real.sin x) / 2) (Ioo 0 π) x := by
    intro x _
    apply HasDerivAt.hasDerivWithinAt
    exact ((Real.hasDerivAt_cos x).const_add 1).div_const 2
  have himg : (fun φ : ℝ => (1 + Real.cos φ) / 2) '' Ioo 0 π = Ioo 0 1 := by
    ext t
    constructor
    · rintro ⟨φ, ⟨hφ0, hφπ⟩, rfl⟩
      have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
      obtain ⟨hc1, hc2⟩ := one_pm_cos_pos hs
      show 0 < (1 + Real.cos φ) / 2 ∧ (1 + Real.cos φ) / 2 < 1
      constructor <;> linarith
    · rintro ⟨ht0, ht1⟩
      refine ⟨Real.arccos (2 * t - 1),
        ⟨Real.arccos_pos.mpr (by linarith), Real.arccos_lt_pi.mpr (by linarith)⟩, ?_⟩
      show (1 + Real.cos (Real.arccos (2 * t - 1))) / 2 = t
      rw [Real.cos_arccos (by linarith) (by linarith)]
      ring
  have hpt : ∀ x ∈ Ioo (0 : ℝ) π, |-(Real.sin x) / 2| *
      ((((1 + Real.cos x) / 2) ^ (-(1 / 2 : ℝ)) * (1 - (1 + Real.cos x) / 2) ^ (-(1 / 2 : ℝ))) *
        g ((1 + Real.cos x) / 2)) = g ((1 + Real.cos x) / 2) := by
    intro x hx
    have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
    rw [← mul_assoc, halfAngle_jac x hs, one_mul]
  have key := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) * g t)
  rw [himg] at key
  have hL : ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) * g t =
      ∫ t in Ioo (0 : ℝ) 1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) * g t := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hR : ∫ φ in (0 : ℝ)..π, g ((1 + Real.cos φ) / 2) =
      ∫ φ in Ioo (0 : ℝ) π, g ((1 + Real.cos φ) / 2) := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  rw [hL, hR]
  exact (setIntegral_congr_fun measurableSet_Ioo (fun x hx => (hpt x hx).symm)).trans key.symm

/-- **Half-angle substitution** `t = (1 + cos φ)/2 = cos²(φ/2)`:
`∫₀^{2π} g(cos²(φ/2)) dφ = 2 ∫₀¹ t^{-1/2} (1 - t)^{-1/2} g(t) dt` for `g` continuous on `[0, 1]`. -/
theorem integral_half_angle_sub (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 1)) :
    ∫ φ in (0 : ℝ)..2 * π, g ((1 + Real.cos φ) / 2) =
      2 * ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) * g t := by
  have hmem : ∀ φ : ℝ, (1 + Real.cos φ) / 2 ∈ Icc (0 : ℝ) 1 := fun φ =>
    ⟨by linarith [Real.neg_one_le_cos φ], by linarith [Real.cos_le_one φ]⟩
  have hk_eq : ∀ φ : ℝ, max 0 (min 1 ((1 + Real.cos φ) / 2)) = (1 + Real.cos φ) / 2 :=
    fun φ => by rw [min_eq_right (hmem φ).2, max_eq_right (hmem φ).1]
  have hk : Continuous fun c : ℝ => g (max 0 (min 1 ((1 + c) / 2))) :=
    ContinuousOn.comp_continuous hg (by fun_prop)
      (fun c => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
  have h := integral_comp_cos_two_pi_aux _ hk
  simp only [hk_eq] at h
  rw [h, halfAngle_half_aux g]

/-- The same substitution on a half-period: `∫₀^π g(cos²(φ/2)) dφ = ∫₀¹ t^{-1/2}(1-t)^{-1/2} g`. -/
theorem integral_half_angle_sub_half (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 1)) :
    ∫ φ in (0 : ℝ)..π, g ((1 + Real.cos φ) / 2) =
      ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) * g t :=
  halfAngle_half_aux g

/-- Even integrands of `cos φ` over a full period: `∫₀^{2π} = 2 ∫₀^π`. -/
theorem integral_comp_cos_two_pi (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ φ in (0 : ℝ)..2 * π, g (Real.cos φ) = 2 * ∫ φ in (0 : ℝ)..π, g (Real.cos φ) :=
  integral_comp_cos_two_pi_aux g hg

/-- Periodicity: rim integrals over `[-π, π]` and `[0, 2π]` agree. -/
theorem integral_neg_pi_pi_eq_zero_two_pi (f : ℝ → ℝ) (hf : Function.Periodic f (2 * π)) :
    ∫ φ in (-π)..π, f φ = ∫ φ in (0 : ℝ)..2 * π, f φ := by
  have h := hf.intervalIntegral_add_eq (-π) 0
  rw [zero_add, show -π + 2 * π = π by ring] at h
  exact h

end Pizzetti.Exact
