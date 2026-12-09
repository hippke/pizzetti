import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Pizzetti.Defs
import Pizzetti.Limb.Trapezoid

/-!
# Bartky's substitution and the fixed-node rule for the limb integral (paper Sect. 6.2)

Track 4, part 3. Starting from the one-dimensional limb integral (paper Eq. 197 with
`s_max = 1`), stated here as `P1dLimb`:

* `1 - s = x cos² ϑ` gives the Legendre-type form `K_legendre` on `ϑ ∈ [0, π/2]` (Eq. 526,
  first line of Eq. J);
* `tan ϑ = sinh β` (Gudermannian `ϑ = gd β = arctan (sinh β)`) gives the half-line form
  `K_bartky` of `Pizzetti.Defs` (Eq. 528);
* together: `P1dLimb = -(2 √k x^{α/2+1} / (α + 2)) K_bartky α (p² - z²) y x` (Eq. 525).

The bridge `P1dLimb α z p = P_alpha α z p` on the limb is Track 3's business and is not
imported here.

Then the complexified integrand `bartkyIntegrandC` is holomorphic on `|Im β| < π/2` except for
simple poles at `β = ± i arccos √x` (where `cosh² β = x`), with residues
`∓ i q x^{-(α+2)/2} / (2 √((1 - x)(1 - u (1 - x))))`; combined with
`Pizzetti.Limb.norm_trapezoidSum_sub_integral_sub_poleCorrection_le` this gives the paper's
fixed-node rule with closed-form pole correction and exponentially small remainder, uniformly in
`u = y ∈ [0, 1]`.
-/

noncomputable section

open Real MeasureTheory Filter Set
open scoped Topology

namespace Pizzetti.Limb

/-! ### Real integrands and the three forms of the limb integral -/

/-- The one-dimensional limb integral, paper Eq. (197) with `s_max = 1`:
`-(α + 2)⁻¹ ∫_{s_-}^{1} (1 - s)^{α/2+1} (1 + (p² - z²)/s) / √((s - s_-)(s_+ - s)) ds`. -/
def P1dLimb (α z p : ℝ) : ℝ :=
  -(1 / (α + 2)) * ∫ s in sMinus z p..1,
    (1 - s) ^ (α / 2 + 1) * (1 + (p ^ 2 - z ^ 2) / s) /
      Real.sqrt ((s - sMinus z p) * (sPlus z p - s))

/-- Legendre-type form (paper Eq. 526, first line of Eq. J), written with `u = 1 - k`:
`∫_0^{π/2} cos^{α+3} ϑ / √(1 - (1 - u) sin² ϑ) · (1 + q / (1 - w cos² ϑ)) dϑ`. -/
def K_legendre (α q u w : ℝ) : ℝ :=
  ∫ ϑ in (0 : ℝ)..(π / 2),
    Real.cos ϑ ^ (α + 3) / Real.sqrt (1 - (1 - u) * Real.sin ϑ ^ 2) *
      (1 + q / (1 - w * Real.cos ϑ ^ 2))

/-- The real Bartky integrand (paper Eq. 528); `K_bartky` is its integral over `(0, ∞)`. -/
def bartkyIntegrand (α q u w β : ℝ) : ℝ :=
  (Real.cosh β) ^ (-(α + 3)) / Real.sqrt (1 + u * (Real.sinh β) ^ 2) *
    (1 + q * (Real.cosh β) ^ 2 / ((Real.cosh β) ^ 2 - w))

theorem K_bartky_eq_integral_bartkyIntegrand (α q u w : ℝ) :
    K_bartky α q u w = ∫ β in Set.Ioi (0 : ℝ), bartkyIntegrand α q u w β := rfl

/-- The Gudermannian `gd β = arctan (sinh β)`, i.e. `tan ϑ = sinh β`. -/
def gd (β : ℝ) : ℝ := Real.arctan (Real.sinh β)

/-! ### Step B1: elementary facts about the Gudermannian -/

theorem cos_gd (β : ℝ) : Real.cos (gd β) = (Real.cosh β)⁻¹ := by
  have h : 1 + Real.sinh β ^ 2 = Real.cosh β ^ 2 := by rw [Real.cosh_sq]; ring
  rw [gd, Real.cos_arctan, h, Real.sqrt_sq (Real.cosh_pos β).le, one_div]

theorem sin_gd (β : ℝ) : Real.sin (gd β) = Real.tanh β := by
  have h : 1 + Real.sinh β ^ 2 = Real.cosh β ^ 2 := by rw [Real.cosh_sq]; ring
  rw [gd, Real.sin_arctan, h, Real.sqrt_sq (Real.cosh_pos β).le, Real.tanh_eq_sinh_div_cosh]

theorem hasDerivAt_gd (β : ℝ) : HasDerivAt gd (Real.cosh β)⁻¹ β := by
  have h : 1 + Real.sinh β ^ 2 = Real.cosh β ^ 2 := by rw [Real.cosh_sq]; ring
  have h1 : HasDerivAt gd (1 / (1 + Real.sinh β ^ 2) * Real.cosh β) β :=
    (Real.hasDerivAt_arctan _).comp β (Real.hasDerivAt_sinh β)
  have hc := Real.cosh_pos β
  refine h1.congr_deriv ?_
  rw [h]
  field_simp

theorem gd_image_Ioi : gd '' Set.Ioi 0 = Set.Ioo 0 (π / 2) := by
  ext ϑ
  constructor
  · rintro ⟨β, hβ, rfl⟩
    have hs : 0 < Real.sinh β := Real.sinh_pos_iff.mpr hβ
    have h0 : Real.arctan 0 < Real.arctan (Real.sinh β) := Real.arctan_strictMono hs
    rw [Real.arctan_zero] at h0
    exact ⟨h0, Real.arctan_lt_pi_div_two _⟩
  · rintro ⟨h1, h2⟩
    refine ⟨Real.arsinh (Real.tan ϑ), ?_, ?_⟩
    · exact Real.arsinh_pos_iff.mpr (Real.tan_pos_of_pos_of_lt_pi_div_two h1 h2)
    · unfold gd
      rw [Real.sinh_arsinh, Real.arctan_tan (by linarith [Real.pi_pos]) h2]

theorem injOn_gd : Set.InjOn gd (Set.Ioi 0) :=
  (Real.arctan_strictMono.comp Real.sinh_strictMono).injective.injOn

/-- `1 - (1 - u) sin² (gd β) = (1 + u sinh² β) / cosh² β`. -/
theorem one_sub_mul_sin_gd_sq (u β : ℝ) :
    1 - (1 - u) * Real.sin (gd β) ^ 2 = (1 + u * Real.sinh β ^ 2) / Real.cosh β ^ 2 := by
  have hc := Real.cosh_pos β
  have h : Real.cosh β ^ 2 = Real.sinh β ^ 2 + 1 := Real.cosh_sq β
  rw [sin_gd, Real.tanh_eq_sinh_div_cosh, div_pow, eq_div_iff (pow_ne_zero 2 hc.ne'), sub_mul,
    one_mul, mul_div_assoc', div_mul_cancel₀ _ (pow_ne_zero 2 hc.ne'), h]
  ring

/-- The Legendre integrand pulled back by `gd` and multiplied by `gd' = 1 / cosh` is the Bartky
integrand, pointwise for all real `u`, `w`: for `1 + u sinh² β < 0` both sides are `0` because
`Real.sqrt` vanishes on negative numbers, and `q / (1 - w / c) = q c / (c - w)` also holds when
`c = w` (both sides are `0`). -/
theorem legendreIntegrand_gd_mul_deriv (α q u w β : ℝ) :
    (Real.cosh β)⁻¹ * (Real.cos (gd β) ^ (α + 3) /
      Real.sqrt (1 - (1 - u) * Real.sin (gd β) ^ 2) *
        (1 + q / (1 - w * Real.cos (gd β) ^ 2))) = bartkyIntegrand α q u w β := by
  have hc := Real.cosh_pos β
  have hs : Real.sqrt (1 - (1 - u) * Real.sin (gd β) ^ 2) =
      Real.sqrt (1 + u * Real.sinh β ^ 2) / Real.cosh β := by
    rw [one_sub_mul_sin_gd_sq, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hc.le]
  have hbr : 1 + q / (1 - w * Real.cos (gd β) ^ 2) =
      1 + q * Real.cosh β ^ 2 / (Real.cosh β ^ 2 - w) := by
    rw [cos_gd, show 1 - w * (Real.cosh β)⁻¹ ^ 2 = (Real.cosh β ^ 2 - w) / Real.cosh β ^ 2 by
      field_simp, div_div_eq_mul_div]
  have hpow : Real.cos (gd β) ^ (α + 3) = Real.cosh β ^ (-(α + 3)) := by
    rw [cos_gd, Real.inv_rpow hc.le, Real.rpow_neg hc.le]
  unfold bartkyIntegrand
  rw [hs, hbr, hpow]
  rcases eq_or_ne (Real.sqrt (1 + u * Real.sinh β ^ 2)) 0 with h0 | h0
  · simp [h0]
  · field_simp

/-! ### Step B2: Eq. (526) ⟹ Eq. (528) -/

/-- **Bartky substitution** `tan ϑ = sinh β`: the Legendre form equals the half-line form. -/
theorem K_legendre_eq_K_bartky (α q u w : ℝ) :
    K_legendre α q u w = K_bartky α q u w := by
  unfold K_legendre
  rw [K_bartky_eq_integral_bartkyIntegrand, intervalIntegral.integral_of_le (by positivity),
    MeasureTheory.integral_Ioc_eq_integral_Ioo, ← gd_image_Ioi,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun β _ => (hasDerivAt_gd β).hasDerivWithinAt) injOn_gd]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun β _ => ?_)
  simp only [smul_eq_mul]
  rw [abs_of_pos (inv_pos.mpr (Real.cosh_pos β))]
  exact legendreIntegrand_gd_mul_deriv α q u w β

/-! ### Step B3: Eq. (197) ⟹ Eq. (526) ⟹ Eq. (525) -/

/-- Pointwise form of the substitution `s = 1 - x cos² ϑ` in Eq. (197). -/
theorem P1dIntegrand_subst (α z p : ℝ) (hp : 0 < p) (hz : 0 < z) (hx : 0 < xVar z p)
    {ϑ : ℝ} (hϑ : ϑ ∈ Set.Ioo 0 (π / 2)) :
    (1 - (1 - xVar z p * Real.cos ϑ ^ 2)) ^ (α / 2 + 1) *
        (1 + (p ^ 2 - z ^ 2) / (1 - xVar z p * Real.cos ϑ ^ 2)) /
        Real.sqrt (((1 - xVar z p * Real.cos ϑ ^ 2) - sMinus z p) *
          (sPlus z p - (1 - xVar z p * Real.cos ϑ ^ 2))) *
        (2 * xVar z p * Real.cos ϑ * Real.sin ϑ) =
      2 * Real.sqrt (kVar z p) * xVar z p ^ (α / 2 + 1) *
        (Real.cos ϑ ^ (α + 3) / Real.sqrt (1 - kVar z p * Real.sin ϑ ^ 2) *
          (1 + (p ^ 2 - z ^ 2) / (1 - xVar z p * Real.cos ϑ ^ 2))) := by
  obtain ⟨hϑ0, hϑ1⟩ := hϑ
  have hc : 0 < Real.cos ϑ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hϑ1⟩
  have hs : 0 < Real.sin ϑ := Real.sin_pos_of_pos_of_lt_pi hϑ0 (by linarith [Real.pi_pos])
  have hsc : Real.sin ϑ ^ 2 + Real.cos ϑ ^ 2 = 1 := Real.sin_sq_add_cos_sq ϑ
  have hx4 : 0 < 4 * z * p := mul_pos (mul_pos (by norm_num) hz) hp
  have hsM : sMinus z p = 1 - xVar z p := by unfold sMinus xVar; ring
  have hsP : sPlus z p = 1 - xVar z p + 4 * z * p := by unfold sPlus xVar; ring
  have hkzp : 4 * z * p * kVar z p = xVar z p := by
    unfold kVar
    field_simp
  have e1 : 1 - (1 - xVar z p * Real.cos ϑ ^ 2) = xVar z p * Real.cos ϑ ^ 2 := by ring
  have e2 : (1 - xVar z p * Real.cos ϑ ^ 2) - sMinus z p = xVar z p * Real.sin ϑ ^ 2 := by
    rw [hsM]
    linear_combination (-xVar z p) * hsc
  have e3 : sPlus z p - (1 - xVar z p * Real.cos ϑ ^ 2) =
      4 * z * p * (1 - kVar z p * Real.sin ϑ ^ 2) := by
    rw [hsP]
    linear_combination xVar z p * hsc + Real.sin ϑ ^ 2 * hkzp
  rw [e1, e2, e3]
  by_cases hD : 0 < 1 - kVar z p * Real.sin ϑ ^ 2
  · have hxc : (xVar z p * Real.cos ϑ ^ 2) ^ (α / 2 + 1) =
        xVar z p ^ (α / 2 + 1) * Real.cos ϑ ^ (α + 2) := by
      rw [Real.mul_rpow hx.le (sq_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul hc.le,
        show ((2 : ℕ) : ℝ) * (α / 2 + 1) = α + 2 by push_cast; ring]
    have hc3 : Real.cos ϑ ^ (α + 3) = Real.cos ϑ ^ (α + 2) * Real.cos ϑ := by
      rw [show α + 3 = (α + 2) + 1 by ring, Real.rpow_add hc, Real.rpow_one]
    have hsq : Real.sqrt (xVar z p * Real.sin ϑ ^ 2 * (4 * z * p * (1 - kVar z p * Real.sin ϑ ^ 2)))
        = Real.sin ϑ * Real.sqrt (xVar z p) * Real.sqrt (4 * z * p) *
            Real.sqrt (1 - kVar z p * Real.sin ϑ ^ 2) := by
      rw [show xVar z p * Real.sin ϑ ^ 2 * (4 * z * p * (1 - kVar z p * Real.sin ϑ ^ 2)) =
          (Real.sin ϑ * Real.sqrt (xVar z p) * Real.sqrt (4 * z * p) *
            Real.sqrt (1 - kVar z p * Real.sin ϑ ^ 2)) ^ 2 by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hx4.le,
          Real.sq_sqrt hD.le]
        ring]
      exact Real.sqrt_sq (mul_nonneg (mul_nonneg (mul_nonneg hs.le (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    have hsk : Real.sqrt (kVar z p) = Real.sqrt (xVar z p) / Real.sqrt (4 * z * p) := by
      rw [show kVar z p = xVar z p / (4 * z * p) from rfl, Real.sqrt_div' _ hx4.le]
    rw [hxc, hc3, hsq, hsk]
    have hsx : Real.sqrt (xVar z p) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    have hs4 : Real.sqrt (4 * z * p) ≠ 0 := (Real.sqrt_pos.mpr hx4).ne'
    have hsD : Real.sqrt (1 - kVar z p * Real.sin ϑ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
    have hsn : Real.sin ϑ ≠ 0 := hs.ne'
    have hcn : Real.cos ϑ ≠ 0 := hc.ne'
    field_simp
    rw [Real.sq_sqrt hx.le]
    ring
  · have hD' : 1 - kVar z p * Real.sin ϑ ^ 2 ≤ 0 := not_lt.mp hD
    have h0 : Real.sqrt (1 - kVar z p * Real.sin ϑ ^ 2) = 0 := Real.sqrt_eq_zero'.mpr hD'
    have h1 : Real.sqrt (xVar z p * Real.sin ϑ ^ 2 * (4 * z * p * (1 - kVar z p * Real.sin ϑ ^ 2)))
        = 0 :=
      Real.sqrt_eq_zero'.mpr (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hx.le (sq_nonneg _))
        (mul_nonpos_of_nonneg_of_nonpos hx4.le hD'))
    simp [h0, h1]

/-- **Eq. (197) ⟹ Eq. (526).** On the limb (`1 - p < z < 1 + p`, `0 < x`), the substitution
`1 - s = x cos² ϑ` turns the one-dimensional integral into the Legendre form. -/
theorem P1dLimb_eq_K_legendre {α z p : ℝ} (hα : -2 < α) (hp : 0 < p) (hz : 0 < z)
    (hz1 : 1 - p < z) (hz2 : z < 1 + p) (hx : 0 < xVar z p) :
    P1dLimb α z p = -(2 * Real.sqrt (kVar z p) * xVar z p ^ (α / 2 + 1) / (α + 2)) *
      K_legendre α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) := by
  have hc0 : ∀ ϑ ∈ Set.Ioo (0 : ℝ) (π / 2), 0 < Real.cos ϑ := fun ϑ hϑ =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hϑ.1, Real.pi_pos], hϑ.2⟩
  have hs0 : ∀ ϑ ∈ Set.Ioo (0 : ℝ) (π / 2), 0 < Real.sin ϑ := fun ϑ hϑ =>
    Real.sin_pos_of_pos_of_lt_pi hϑ.1 (by linarith [hϑ.2, Real.pi_pos])
  have hsM : sMinus z p = 1 - xVar z p := by unfold sMinus xVar; ring
  have hsMle : sMinus z p ≤ 1 := by rw [hsM]; linarith
  have hd : ∀ ϑ : ℝ, HasDerivAt (fun ϑ => 1 - xVar z p * Real.cos ϑ ^ 2)
      (2 * xVar z p * Real.cos ϑ * Real.sin ϑ) ϑ := by
    intro ϑ
    have h := (((Real.hasDerivAt_cos ϑ).pow 2).const_mul (xVar z p)).const_sub 1
    convert h using 1
    norm_num
    ring
  have hcont : ContinuousOn (fun ϑ => 1 - xVar z p * Real.cos ϑ ^ 2) (Set.Icc 0 (π / 2)) := by
    fun_prop
  have himg : (fun ϑ => 1 - xVar z p * Real.cos ϑ ^ 2) '' Set.Ioo 0 (π / 2) =
      Set.Ioo (sMinus z p) 1 := by
    ext s
    constructor
    · rintro ⟨ϑ, hϑ, rfl⟩
      have hc := hc0 ϑ hϑ
      have hsn := hs0 ϑ hϑ
      have hsc := Real.sin_sq_add_cos_sq ϑ
      have hc2 : Real.cos ϑ ^ 2 < 1 := by nlinarith
      have hc2p : 0 < Real.cos ϑ ^ 2 := pow_pos hc 2
      have h1 := mul_lt_mul_of_pos_left hc2 hx
      have h2 := mul_pos hx hc2p
      rw [hsM]
      dsimp only
      constructor <;> linarith
    · intro hs
      rw [Set.mem_Ioo, hsM] at hs
      have hmem : s ∈ Set.Ioo ((fun ϑ => 1 - xVar z p * Real.cos ϑ ^ 2) 0)
          ((fun ϑ => 1 - xVar z p * Real.cos ϑ ^ 2) (π / 2)) := by
        simp only [Real.cos_zero, Real.cos_pi_div_two]
        constructor <;> linarith [hs.1, hs.2]
      obtain ⟨ϑ, hϑ, hϑs⟩ := intermediate_value_Ioo (by positivity : (0 : ℝ) ≤ π / 2) hcont hmem
      exact ⟨ϑ, hϑ, hϑs⟩
  have hinj : Set.InjOn (fun ϑ => 1 - xVar z p * Real.cos ϑ ^ 2) (Set.Ioo 0 (π / 2)) := by
    intro a ha b hb hab
    dsimp only at hab
    have hcos2 : Real.cos a ^ 2 = Real.cos b ^ 2 := by
      have h0 : xVar z p * (Real.cos a ^ 2 - Real.cos b ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h hx.ne'
      · linarith
    have hcos : Real.cos a = Real.cos b :=
      (pow_left_inj₀ (hc0 a ha).le (hc0 b hb).le two_ne_zero).mp hcos2
    exact Real.injOn_cos ⟨ha.1.le, by linarith [ha.2, Real.pi_pos]⟩
      ⟨hb.1.le, by linarith [hb.2, Real.pi_pos]⟩ hcos
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Set.Ioo (0 : ℝ) (π / 2)) (f := fun ϑ => 1 - xVar z p * Real.cos ϑ ^ 2)
    (f' := fun ϑ => 2 * xVar z p * Real.cos ϑ * Real.sin ϑ) measurableSet_Ioo
    (fun ϑ _ => (hd ϑ).hasDerivWithinAt) hinj
    (fun s => (1 - s) ^ (α / 2 + 1) * (1 + (p ^ 2 - z ^ 2) / s) /
      Real.sqrt ((s - sMinus z p) * (sPlus z p - s)))
  rw [himg] at hchg
  have hA1 : ∫ s in sMinus z p..1, (1 - s) ^ (α / 2 + 1) * (1 + (p ^ 2 - z ^ 2) / s) /
      Real.sqrt ((s - sMinus z p) * (sPlus z p - s)) =
      ∫ s in Set.Ioo (sMinus z p) 1, (1 - s) ^ (α / 2 + 1) * (1 + (p ^ 2 - z ^ 2) / s) /
      Real.sqrt ((s - sMinus z p) * (sPlus z p - s)) := by
    rw [intervalIntegral.integral_of_le hsMle, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hA2 : ∫ ϑ in (0 : ℝ)..(π / 2),
      ((1 - (1 - xVar z p * Real.cos ϑ ^ 2)) ^ (α / 2 + 1) *
        (1 + (p ^ 2 - z ^ 2) / (1 - xVar z p * Real.cos ϑ ^ 2)) /
        Real.sqrt (((1 - xVar z p * Real.cos ϑ ^ 2) - sMinus z p) *
          (sPlus z p - (1 - xVar z p * Real.cos ϑ ^ 2))) *
        (2 * xVar z p * Real.cos ϑ * Real.sin ϑ)) =
      ∫ ϑ in Set.Ioo (0 : ℝ) (π / 2), |2 * xVar z p * Real.cos ϑ * Real.sin ϑ| •
        ((1 - (1 - xVar z p * Real.cos ϑ ^ 2)) ^ (α / 2 + 1) *
        (1 + (p ^ 2 - z ^ 2) / (1 - xVar z p * Real.cos ϑ ^ 2)) /
        Real.sqrt (((1 - xVar z p * Real.cos ϑ ^ 2) - sMinus z p) *
          (sPlus z p - (1 - xVar z p * Real.cos ϑ ^ 2)))) := by
    rw [intervalIntegral.integral_of_le (by positivity), MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun ϑ hϑ => ?_)
    rw [smul_eq_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (hx.le)) (hc0 ϑ hϑ).le) (hs0 ϑ hϑ).le), mul_comm]
  have hB : ∫ ϑ in (0 : ℝ)..(π / 2),
      ((1 - (1 - xVar z p * Real.cos ϑ ^ 2)) ^ (α / 2 + 1) *
        (1 + (p ^ 2 - z ^ 2) / (1 - xVar z p * Real.cos ϑ ^ 2)) /
        Real.sqrt (((1 - xVar z p * Real.cos ϑ ^ 2) - sMinus z p) *
          (sPlus z p - (1 - xVar z p * Real.cos ϑ ^ 2))) *
        (2 * xVar z p * Real.cos ϑ * Real.sin ϑ)) =
      ∫ ϑ in (0 : ℝ)..(π / 2), 2 * Real.sqrt (kVar z p) * xVar z p ^ (α / 2 + 1) *
        (Real.cos ϑ ^ (α + 3) / Real.sqrt (1 - kVar z p * Real.sin ϑ ^ 2) *
          (1 + (p ^ 2 - z ^ 2) / (1 - xVar z p * Real.cos ϑ ^ 2))) := by
    rw [intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_of_le (by positivity), MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
      (fun ϑ hϑ => P1dIntegrand_subst α z p hp hz hx hϑ)
  rw [intervalIntegral.integral_const_mul] at hB
  have hy : 1 - yVar z p = kVar z p := by unfold yVar; ring
  have hall : ∫ s in sMinus z p..1, (1 - s) ^ (α / 2 + 1) * (1 + (p ^ 2 - z ^ 2) / s) /
      Real.sqrt ((s - sMinus z p) * (sPlus z p - s)) =
      2 * Real.sqrt (kVar z p) * xVar z p ^ (α / 2 + 1) *
        ∫ ϑ in (0 : ℝ)..(π / 2), (Real.cos ϑ ^ (α + 3) /
          Real.sqrt (1 - kVar z p * Real.sin ϑ ^ 2) *
          (1 + (p ^ 2 - z ^ 2) / (1 - xVar z p * Real.cos ϑ ^ 2))) := by
    rw [hA1, hchg, ← hA2, hB]
  unfold P1dLimb K_legendre
  rw [hy, hall]
  ring

/-- **Paper Eq. (525)/(J).** The limb integral in Bartky's half-line form:
`P = -(2 √k x^{α/2+1} / (α + 2)) K(y; x)`. -/
theorem P1dLimb_eq_K_bartky {α z p : ℝ} (hα : -2 < α) (hp : 0 < p) (hz : 0 < z)
    (hz1 : 1 - p < z) (hz2 : z < 1 + p) (hx : 0 < xVar z p) :
    P1dLimb α z p = -(2 * Real.sqrt (kVar z p) * xVar z p ^ (α / 2 + 1) / (α + 2)) *
      K_bartky α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) := by
  rw [P1dLimb_eq_K_legendre hα hp hz hz1 hz2 hx, K_legendre_eq_K_bartky]

/-! ### Step B4: evenness, the full-line integral -/

theorem bartkyIntegrand_neg (α q u w β : ℝ) :
    bartkyIntegrand α q u w (-β) = bartkyIntegrand α q u w β := by
  unfold bartkyIntegrand
  rw [Real.cosh_neg, Real.sinh_neg, neg_sq]

/-- `K = ½ ∫_ℝ` (the integrand is even). -/
theorem K_bartky_eq_half_integral (α q u w : ℝ) :
    K_bartky α q u w = (1 / 2) * ∫ β : ℝ, bartkyIntegrand α q u w β := by
  have hfun : (fun β : ℝ => bartkyIntegrand α q u w |β|) = bartkyIntegrand α q u w := by
    funext β
    rcases le_total 0 β with hβ | hβ
    · rw [abs_of_nonneg hβ]
    · rw [abs_of_nonpos hβ, bartkyIntegrand_neg]
  have h := integral_comp_abs (f := bartkyIntegrand α q u w)
  rw [hfun] at h
  rw [K_bartky_eq_integral_bartkyIntegrand, h]
  ring

/-! ### Step B5: the complexified integrand on the strip `|Im β| < π/2` -/

/-- Complexified Bartky integrand with principal powers:
`cosh β ^ (-(α+3)) (1 + u sinh² β)^(-1/2) (1 + q cosh² β / (cosh² β - w))`. -/
def bartkyIntegrandC (α q : ℝ) (u w β : ℂ) : ℂ :=
  Complex.cosh β ^ (-((α : ℂ) + 3)) * (1 + u * Complex.sinh β ^ 2) ^ (-(1 / 2 : ℂ)) *
    (1 + q * Complex.cosh β ^ 2 / (Complex.cosh β ^ 2 - w))

/-- Pole height `θ₀ = arccos √x`; the poles are at `β = ± i θ₀`. -/
def bartkyPoleHeight (x : ℝ) : ℝ := Real.arccos (Real.sqrt x)

/-- The constant `Q = q x^{-(α+2)/2} / (2 √((1 - x)(1 - u (1 - x))))`; the residues at
`± i θ₀` are `∓ i Q`. -/
def bartkyResidueConst (α q u x : ℝ) : ℝ :=
  q * x ^ (-(α + 2) / 2) / (2 * Real.sqrt ((1 - x) * (1 - u * (1 - x))))

/-- Real and imaginary parts of `cosh (a + b i)`. -/
private lemma cosh_re_im_aux (a b : ℝ) :
    (Complex.cosh (a + b * Complex.I)).re = Real.cosh a * Real.cos b ∧
      (Complex.cosh (a + b * Complex.I)).im = Real.sinh a * Real.sin b := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  constructor
  · simp only [Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · simp only [Complex.mul_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

/-- Real and imaginary parts of `cosh β`. -/
private lemma cosh_re_im (β : ℂ) :
    (Complex.cosh β).re = Real.cosh β.re * Real.cos β.im ∧
      (Complex.cosh β).im = Real.sinh β.re * Real.sin β.im := by
  have h := cosh_re_im_aux β.re β.im
  rwa [Complex.re_add_im] at h

/-- On the real axis the complex integrand is the real one (for `0 ≤ u`, `w < 1`). -/
theorem bartkyIntegrandC_ofReal (α q : ℝ) {u w : ℝ} (hu : 0 ≤ u) (hw : w < 1) (β : ℝ) :
    bartkyIntegrandC α q u w β = bartkyIntegrand α q u w β := by
  have hc : 0 < Real.cosh β := Real.cosh_pos β
  have hs : 0 < 1 + u * Real.sinh β ^ 2 := by nlinarith [sq_nonneg (Real.sinh β)]
  unfold bartkyIntegrandC bartkyIntegrand
  rw [← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  have ex1 : -((α : ℂ) + 3) = ((-(α + 3) : ℝ) : ℂ) := by push_cast; ring
  have ex2 : (-(1 / 2 : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) := by push_cast; ring
  have hy : ((1 + u * Real.sinh β ^ 2 : ℝ) : ℂ) = 1 + (u : ℂ) * (Real.sinh β : ℂ) ^ 2 := by
    push_cast; ring
  have e3 : (1 + u * Real.sinh β ^ 2) ^ (-(1 / 2) : ℝ) = (Real.sqrt (1 + u * Real.sinh β ^ 2))⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hs.le]
  rw [← hy, ex1, ex2, ← Complex.ofReal_cpow hc.le, ← Complex.ofReal_cpow hs.le, e3]
  push_cast
  ring

/-- `Re cosh β > 0` on the strip. -/
private lemma re_cosh_pos {β : ℂ} (hβ : β ∈ strip (π / 2)) : 0 < (Complex.cosh β).re := by
  have hb : |β.im| < π / 2 := hβ
  have hcos : 0 < Real.cos β.im := Real.cos_pos_of_mem_Ioo (abs_lt.mp hb)
  rw [(cosh_re_im β).1]
  exact mul_pos (Real.cosh_pos _) hcos

/-- `cosh β` lies in the slit plane on the strip (`Re cosh β = cosh (Re β) cos (Im β) > 0`). -/
theorem cosh_mem_slitPlane {β : ℂ} (hβ : β ∈ strip (π / 2)) :
    Complex.cosh β ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (re_cosh_pos hβ))

/-- For `0 ≤ u ≤ 1`, `1 + u sinh² β = (1 - u) + u cosh² β` lies in the slit plane on the strip
(use `Complex.starConvex_one_slitPlane` and `cosh² β ∈ slitPlane`). -/
theorem one_add_mul_sinh_sq_mem_slitPlane {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {β : ℂ}
    (hβ : β ∈ strip (π / 2)) : 1 + (u : ℂ) * Complex.sinh β ^ 2 ∈ Complex.slitPlane := by
  have hA := re_cosh_pos hβ
  have hc2 : Complex.cosh β ^ 2 ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases hB : (Complex.cosh β).im = 0
    · left
      rw [sq, Complex.mul_re, hB]
      nlinarith
    · right
      rw [sq, Complex.mul_im]
      intro h
      apply mul_ne_zero (mul_ne_zero two_ne_zero hA.ne') hB
      linear_combination h
  have hsl := Complex.starConvex_one_slitPlane hc2 (by linarith : (0 : ℝ) ≤ 1 - u) hu0
    (by ring : (1 - u) + u = 1)
  have key : 1 + (u : ℂ) * Complex.sinh β ^ 2 =
      (1 - u : ℝ) • (1 : ℂ) + u • Complex.cosh β ^ 2 := by
    rw [Complex.real_smul, Complex.real_smul, Complex.cosh_sq]
    push_cast
    ring
  rw [key]
  exact hsl

/-- The only solutions of `cosh² β = x` (`0 < x < 1`) in the strip are `β = ± i arccos √x`. -/
theorem cosh_sq_eq_iff {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {β : ℂ} (hβ : β ∈ strip (π / 2)) :
    Complex.cosh β ^ 2 = x ↔
      β = bartkyPoleHeight x * Complex.I ∨ β = -(bartkyPoleHeight x * Complex.I) := by
  have hb : |β.im| < π / 2 := hβ
  have hsx0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx1 : Real.sqrt x < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt hx0.le hx1
  have hcosθ : Real.cos (bartkyPoleHeight x) = Real.sqrt x :=
    Real.cos_arccos (by linarith) hsx1.le
  have hθ0 : 0 ≤ bartkyPoleHeight x := Real.arccos_nonneg _
  have hθπ : bartkyPoleHeight x ≤ π := Real.arccos_le_pi _
  constructor
  · intro h
    have hfac : (Complex.cosh β - (Real.sqrt x : ℂ)) * (Complex.cosh β + (Real.sqrt x : ℂ)) = 0 := by
      have hs2 : ((Real.sqrt x : ℝ) : ℂ) ^ 2 = (x : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt hx0.le]
      linear_combination h - hs2
    rcases mul_eq_zero.mp hfac with h1 | h1
    swap
    · exfalso
      have hre := congrArg Complex.re h1
      rw [Complex.add_re, Complex.ofReal_re, (cosh_re_im β).1] at hre
      simp only [Complex.zero_re] at hre
      have hp := re_cosh_pos hβ
      rw [(cosh_re_im β).1] at hp
      nlinarith [Real.cos_le_one β.im, Real.cosh_pos β.re]
    have hc : Complex.cosh β = (Real.sqrt x : ℂ) := sub_eq_zero.mp h1
    have hre : Real.cosh β.re * Real.cos β.im = Real.sqrt x := by
      have := congrArg Complex.re hc
      rw [(cosh_re_im β).1, Complex.ofReal_re] at this
      exact this
    have him : Real.sinh β.re * Real.sin β.im = 0 := by
      have := congrArg Complex.im hc
      rw [(cosh_re_im β).2, Complex.ofReal_im] at this
      exact this
    rcases mul_eq_zero.mp him with hsh | hsn
    · have ha : β.re = 0 := Real.sinh_eq_zero.mp hsh
      rw [ha, Real.cosh_zero, one_mul] at hre
      have hcb : Real.cos |β.im| = Real.cos (bartkyPoleHeight x) := by
        rw [Real.cos_abs, hre, hcosθ]
      have habs : |β.im| = bartkyPoleHeight x :=
        Real.injOn_cos ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩ ⟨hθ0, hθπ⟩ hcb
      rcases (abs_eq hθ0).mp habs with hb' | hb'
      · left
        apply Complex.ext <;> simp [ha, hb']
      · right
        apply Complex.ext <;> simp [ha, hb']
    · have hb0 : β.im = 0 :=
        (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [abs_lt.mp hb]) (by linarith [abs_lt.mp hb])).mp
          hsn
      rw [hb0, Real.cos_zero, mul_one] at hre
      have := Real.one_le_cosh β.re
      linarith
  · rintro (h | h)
    · rw [h, Complex.cosh_mul_I, ← Complex.ofReal_cos, hcosθ, ← Complex.ofReal_pow,
        Real.sq_sqrt hx0.le]
    · rw [h, Complex.cosh_neg, Complex.cosh_mul_I, ← Complex.ofReal_cos, hcosθ,
        ← Complex.ofReal_pow, Real.sq_sqrt hx0.le]

/-- **Strip analyticity** of the Bartky integrand away from its two poles, for every modulus
`k = 1 - u ∈ [0, 1]`: the branch points of `(1 + u sinh² β)^{-1/2}` and of `cosh^{-(α+3)} β` lie on
`|Im β| = π/2`. -/
theorem differentiableOn_bartkyIntegrandC (α q : ℝ) {u x : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    DifferentiableOn ℂ (bartkyIntegrandC α q u x)
      (strip (π / 2) \ {(bartkyPoleHeight x : ℂ) * Complex.I,
        -((bartkyPoleHeight x : ℂ) * Complex.I)}) := by
  intro β hβ
  have hβs : β ∈ strip (π / 2) := hβ.1
  have hβp := hβ.2
  have hne : Complex.cosh β ^ 2 - (x : ℂ) ≠ 0 := by
    intro h
    have h' : Complex.cosh β ^ 2 = x := sub_eq_zero.mp h
    rcases (cosh_sq_eq_iff hx0 hx1 hβs).mp h' with h1 | h1
    · exact hβp (Or.inl h1)
    · exact hβp (Or.inr h1)
  apply DifferentiableAt.differentiableWithinAt
  have hcosh : DifferentiableAt ℂ Complex.cosh β := Complex.differentiable_cosh β
  have hsinh : DifferentiableAt ℂ Complex.sinh β := Complex.differentiable_sinh β
  have h1 : DifferentiableAt ℂ (fun β => Complex.cosh β ^ (-((α : ℂ) + 3))) β :=
    DifferentiableAt.cpow hcosh (differentiableAt_const _) (cosh_mem_slitPlane hβs)
  have h2 : DifferentiableAt ℂ (fun β => (1 + (u : ℂ) * Complex.sinh β ^ 2) ^ (-(1 / 2 : ℂ))) β :=
    DifferentiableAt.cpow ((differentiableAt_const _).add
      ((differentiableAt_const _).mul (hsinh.pow 2)))
      (differentiableAt_const _) (one_add_mul_sinh_sq_mem_slitPlane hu0 hu1 hβs)
  have h3 : DifferentiableAt ℂ
      (fun β => 1 + (q : ℂ) * Complex.cosh β ^ 2 / (Complex.cosh β ^ 2 - (x : ℂ))) β :=
    (differentiableAt_const _).add (((differentiableAt_const _).mul (hcosh.pow 2)).div
      ((hcosh.pow 2).sub (differentiableAt_const _)) hne)
  unfold bartkyIntegrandC
  exact (h1.mul h2).mul h3

/-- **Simple pole at `+ i θ₀`** with residue `-i Q`. -/
theorem bartkyIntegrandC_simplePole_pos (α q : ℝ) {u x : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (bartkyPoleHeight x * Complex.I) ∧
      g (bartkyPoleHeight x * Complex.I) = -Complex.I * bartkyResidueConst α q u x ∧
      ∀ᶠ β in 𝓝[≠] ((bartkyPoleHeight x : ℂ) * Complex.I),
        bartkyIntegrandC α q u x β = g β / (β - bartkyPoleHeight x * Complex.I) := by
  have hsx0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx1 : Real.sqrt x < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt hx0.le hx1
  have hcosθ : Real.cos (bartkyPoleHeight x) = Real.sqrt x :=
    Real.cos_arccos (by linarith) hsx1.le
  have hθpos : 0 < bartkyPoleHeight x := Real.arccos_pos.mpr hsx1
  have hθlt : bartkyPoleHeight x < π / 2 := Real.arccos_lt_pi_div_two.mpr hsx0
  have hR : 0 < 1 - u * (1 - x) := by nlinarith
  obtain ⟨p, hp⟩ : ∃ p : ℂ, p = (bartkyPoleHeight x : ℂ) * Complex.I := ⟨_, rfl⟩
  rw [← hp]
  have hpim : p.im = bartkyPoleHeight x := by rw [hp]; simp
  have hpstrip : p ∈ strip (π / 2) := by
    show |p.im| < π / 2
    rw [hpim, abs_of_pos hθpos]
    exact hθlt
  have hcp : Complex.cosh p = (Real.sqrt x : ℂ) := by
    rw [hp, Complex.cosh_mul_I, ← Complex.ofReal_cos, hcosθ]
  have hcp2 : Complex.cosh p ^ 2 = (x : ℂ) := by
    rw [hcp, ← Complex.ofReal_pow, Real.sq_sqrt hx0.le]
  have hsp : Complex.sinh p = (Real.sqrt (1 - x) : ℂ) * Complex.I := by
    rw [hp, Complex.sinh_mul_I, ← Complex.ofReal_sin]
    unfold bartkyPoleHeight
    rw [Real.sin_arccos, Real.sq_sqrt hx0.le]
  obtain ⟨E, hE⟩ : ∃ E : ℂ → ℂ, E = dslope (fun β => Complex.cosh β ^ 2 - (x : ℂ)) p :=
    ⟨_, rfl⟩
  have hDE : ∀ β : ℂ, Complex.cosh β ^ 2 - (x : ℂ) = (β - p) * E β := by
    intro β
    rw [hE]
    by_cases hβ : β = p
    · rw [hβ, sub_self, zero_mul, hcp2, sub_self]
    · rw [dslope_of_ne _ hβ, slope_def_field]
      rw [hcp2, sub_self]
      field_simp [sub_ne_zero.mpr hβ]
      ring
  have hEan : AnalyticAt ℂ E p := by
    rw [hE]
    exact AnalyticAt.dslope (by fun_prop) p
  have hEp : E p = 2 * (Real.sqrt x : ℂ) * ((Real.sqrt (1 - x) : ℂ) * Complex.I) := by
    rw [hE, dslope_same]
    have h2 : HasDerivAt (fun y => Complex.cosh y * Complex.cosh y - (x : ℂ))
        (Complex.sinh p * Complex.cosh p + Complex.cosh p * Complex.sinh p) p :=
      ((Complex.hasDerivAt_cosh p).mul (Complex.hasDerivAt_cosh p)).sub_const (x : ℂ)
    have hfun : (fun β => Complex.cosh β ^ 2 - (x : ℂ)) =
        fun y => Complex.cosh y * Complex.cosh y - (x : ℂ) := by
      funext β
      ring
    rw [hfun, h2.deriv, hcp, hsp]
    ring
  have hEne : E p ≠ 0 := by
    rw [hEp]
    refine mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hsx0.ne'))
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hx1)).ne')
        Complex.I_ne_zero)
  obtain ⟨A, hA⟩ : ∃ A : ℂ → ℂ, A = fun β => Complex.cosh β ^ (-((α : ℂ) + 3)) *
      (1 + (u : ℂ) * Complex.sinh β ^ 2) ^ (-(1 / 2 : ℂ)) := ⟨_, rfl⟩
  have hfA : ∀ β, bartkyIntegrandC α q u x β =
      A β * (1 + (q : ℂ) * Complex.cosh β ^ 2 / (Complex.cosh β ^ 2 - (x : ℂ))) := by
    intro β
    rw [hA]
    unfold bartkyIntegrandC
    ring
  have hAan : AnalyticAt ℂ A p := by
    rw [hA]
    exact (AnalyticAt.cpow Complex.analyticAt_cosh analyticAt_const
        (cosh_mem_slitPlane hpstrip)).mul
      (AnalyticAt.cpow (by fun_prop) analyticAt_const
        (one_add_mul_sinh_sq_mem_slitPlane hu0 hu1 hpstrip))
  have hAp : A p = ((Real.sqrt x) ^ (-(α + 3)) * (1 - u * (1 - x)) ^ (-(1 / 2 : ℝ)) : ℝ) := by
    rw [hA]
    dsimp only
    rw [hcp, hsp]
    have e1 : (1 + (u : ℂ) * ((Real.sqrt (1 - x) : ℂ) * Complex.I) ^ 2) =
        ((1 - u * (1 - x) : ℝ) : ℂ) := by
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (sub_pos.mpr hx1).le]
      push_cast
      ring
    have ex1 : -((α : ℂ) + 3) = ((-(α + 3) : ℝ) : ℂ) := by push_cast; ring
    have ex2 : (-(1 / 2 : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [e1, ex1, ex2, ← Complex.ofReal_cpow hsx0.le, ← Complex.ofReal_cpow hR.le,
      Complex.ofReal_mul]
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = fun β => (β - p) * A β +
      A β * ((q : ℂ) * Complex.cosh β ^ 2) / E β := ⟨_, rfl⟩
  have hgan : AnalyticAt ℂ g p := by
    rw [hg]
    exact ((by fun_prop : AnalyticAt ℂ (fun β : ℂ => β - p) p).mul hAan).add
      ((hAan.mul (by fun_prop)).div hEan hEne)
  have hgv : g (p) = -Complex.I * bartkyResidueConst α q u x := by
    have hR' : (1 - u * (1 - x)) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 - u * (1 - x)))⁻¹ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hR.le]
    have hkey : (Real.sqrt x) ^ (-(α + 3)) * x = x ^ (-((α + 2) / 2)) * Real.sqrt x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
      have h1 : x ^ ((1 / 2 : ℝ) * (-(α + 3))) * x = x ^ ((1 / 2 : ℝ) * (-(α + 3)) + 1) := by
        rw [Real.rpow_add hx0, Real.rpow_one]
      rw [h1, show (1 / 2 : ℝ) * (-(α + 3)) + 1 = -((α + 2) / 2) + 1 / 2 by ring,
        Real.rpow_add hx0]
    have hreal : (Real.sqrt x) ^ (-(α + 3)) * (1 - u * (1 - x)) ^ (-(1 / 2 : ℝ)) * (q * x) =
        2 * Real.sqrt x * Real.sqrt (1 - x) * bartkyResidueConst α q u x := by
      rw [bartkyResidueConst, hR', Real.sqrt_mul (sub_pos.mpr hx1).le]
      have hsR : Real.sqrt (1 - u * (1 - x)) ≠ 0 := (Real.sqrt_pos.mpr hR).ne'
      have hs1 : Real.sqrt (1 - x) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hx1)).ne'
      have hsx : Real.sqrt x ≠ 0 := hsx0.ne'
      field_simp
      linear_combination q * hkey
    have hden : (2 * (Real.sqrt x : ℂ) * ((Real.sqrt (1 - x) : ℂ) * Complex.I)) ≠ 0 := by
      rw [← hEp]
      exact hEne
    rw [hg]
    dsimp only
    rw [sub_self, zero_mul, zero_add, hAp, hEp, hcp2, div_eq_iff hden]
    have hc : (((Real.sqrt x) ^ (-(α + 3)) * (1 - u * (1 - x)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((q : ℂ) * (x : ℂ)) =
        ((2 * Real.sqrt x * Real.sqrt (1 - x) * bartkyResidueConst α q u x : ℝ) : ℂ) := by
      rw [← hreal]
      push_cast
      ring
    rw [hc]
    push_cast
    linear_combination (2 * (Real.sqrt x : ℂ) * (Real.sqrt (1 - x) : ℂ) *
      (bartkyResidueConst α q u x : ℂ)) * Complex.I_sq
  refine ⟨g, hgan, hgv, ?_⟩
  refine eventually_nhdsWithin_of_forall (fun β hβ => ?_)
  have hβ' : β ≠ p := hβ
  rw [hfA β, hg]
  dsimp only
  rw [hDE β]
  by_cases hEβ : E β = 0
  · rw [hEβ]
    simp [sub_ne_zero.mpr hβ']
  · field_simp [sub_ne_zero.mpr hβ', hEβ]

/-- The complexified integrand is even. -/
private lemma bartkyIntegrandC_neg_arg (α q : ℝ) (u w β : ℂ) :
    bartkyIntegrandC α q u w (-β) = bartkyIntegrandC α q u w β := by
  unfold bartkyIntegrandC
  rw [Complex.cosh_neg, Complex.sinh_neg, neg_sq]

/-- **Simple pole at `- i θ₀`** with residue `+i Q`. -/
theorem bartkyIntegrandC_simplePole_neg (α q : ℝ) {u x : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (-(bartkyPoleHeight x * Complex.I)) ∧
      g (-(bartkyPoleHeight x * Complex.I)) = Complex.I * bartkyResidueConst α q u x ∧
      ∀ᶠ β in 𝓝[≠] (-((bartkyPoleHeight x : ℂ) * Complex.I)),
        bartkyIntegrandC α q u x β = g β / (β + bartkyPoleHeight x * Complex.I) := by
  obtain ⟨g, hga, hgv, hgev⟩ := bartkyIntegrandC_simplePole_pos α q hu0 hu1 hx0 hx1
  refine ⟨fun β => -g (-β), ?_, ?_, ?_⟩
  · have h1 : AnalyticAt ℂ g (-(-((bartkyPoleHeight x : ℂ) * Complex.I))) := by
      rw [neg_neg]
      exact hga
    have hcomp : AnalyticAt ℂ (fun β => g (-β)) (-((bartkyPoleHeight x : ℂ) * Complex.I)) :=
      h1.comp (by fun_prop)
    exact hcomp.neg
  · show -g (-(-((bartkyPoleHeight x : ℂ) * Complex.I))) = Complex.I * bartkyResidueConst α q u x
    rw [neg_neg, hgv]
    ring
  · have ht : Filter.Tendsto (fun β : ℂ => -β) (𝓝[≠] (-((bartkyPoleHeight x : ℂ) * Complex.I)))
        (𝓝[≠] ((bartkyPoleHeight x : ℂ) * Complex.I)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have h := (continuous_neg.tendsto (-((bartkyPoleHeight x : ℂ) * Complex.I)))
        rw [neg_neg] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with β hβ
        exact fun h => hβ (Set.mem_singleton_iff.mpr (neg_eq_iff_eq_neg.mp h))
    filter_upwards [ht.eventually hgev] with β hβ
    show bartkyIntegrandC α q u x β = -g (-β) / (β + bartkyPoleHeight x * Complex.I)
    rw [← bartkyIntegrandC_neg_arg α q u x β, hβ]
    rw [show -β - (bartkyPoleHeight x : ℂ) * Complex.I =
      -(β + bartkyPoleHeight x * Complex.I) by ring, div_neg, neg_div]

/-- `‖cosh β‖² = cosh² (Re β) cos² (Im β) + sinh² (Re β) sin² (Im β)`. -/
private lemma norm_cosh_sq_eq (β : ℂ) :
    ‖Complex.cosh β‖ ^ 2 = Real.cosh β.re ^ 2 * Real.cos β.im ^ 2 +
      Real.sinh β.re ^ 2 * Real.sin β.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, (cosh_re_im β).1, (cosh_re_im β).2]
  ring

/-- `Re (cosh² β) = cosh² (Re β) cos² (Im β) - sinh² (Re β) sin² (Im β)`. -/
private lemma re_cosh_sq_eq (β : ℂ) :
    (Complex.cosh β ^ 2).re = Real.cosh β.re ^ 2 * Real.cos β.im ^ 2 -
      Real.sinh β.re ^ 2 * Real.sin β.im ^ 2 := by
  rw [sq, Complex.mul_re, (cosh_re_im β).1, (cosh_re_im β).2]
  ring

/-- On `|Im β| ≤ a''`: `Re (cosh² β) ≥ cos(2a'') ‖cosh² β‖`. -/
private lemma re_cosh_sq_ge {a'' : ℝ} (ha0 : 0 < a'') (ha1 : a'' < π / 2) {β : ℂ}
    (hb : |β.im| ≤ a'') :
    Real.cos (2 * a'') * ‖Complex.cosh β ^ 2‖ ≤ (Complex.cosh β ^ 2).re := by
  have hcb : Real.cos a'' ≤ Real.cos β.im := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg β.im)
      (by linarith [Real.pi_pos]) hb
    rwa [Real.cos_abs] at h
  have hca : 0 ≤ Real.cos a'' :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hc2 : Real.cos a'' ^ 2 ≤ Real.cos β.im ^ 2 := by nlinarith
  have hA1 : Real.cos a'' ^ 2 ≤ 1 := by
    have := Real.sin_sq_add_cos_sq a''
    nlinarith [sq_nonneg (Real.sin a'')]
  rw [norm_pow, norm_cosh_sq_eq, re_cosh_sq_eq, Real.cos_two_mul, Real.cosh_sq, Real.sin_sq]
  nlinarith [mul_nonneg (sq_nonneg (Real.cos β.im)) (sub_nonneg.mpr hA1),
    mul_nonneg (sq_nonneg (Real.sinh β.re)) (sub_nonneg.mpr hc2)]

/-- `sinh (1.16) ≤ sinh 1`, i.e. `sinh 1 ≥ 1.16`. -/
private lemma sinh_one_ge : (1.16 : ℝ) ≤ Real.sinh 1 := by
  rw [Real.sinh_eq]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_neg_one_lt_d9
  norm_num at *
  linarith

/-- `sinh |a| = |sinh a|`. -/
private lemma sinh_abs_eq (a : ℝ) : Real.sinh |a| = |Real.sinh a| := by
  rcases abs_cases a with ⟨h, ha⟩ | ⟨h, ha⟩
  · rw [h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr ha)]
  · rw [h, Real.sinh_neg, abs_of_nonpos (Real.sinh_nonpos_iff.mpr ha.le)]

/-- For `1 ≤ |a|`: `1.16² ≤ sinh² a`. -/
private lemma sinh_sq_ge_of {a : ℝ} (ha : 1 ≤ |a|) : (1.16 : ℝ) ^ 2 ≤ Real.sinh a ^ 2 := by
  have h1 : Real.sinh 1 ≤ Real.sinh |a| := Real.sinh_le_sinh.mpr ha
  have h2 : Real.sinh a ^ 2 = Real.sinh |a| ^ 2 := by
    rw [sinh_abs_eq, sq_abs]
  have h4 : (1.16 : ℝ) ≤ Real.sinh |a| := le_trans sinh_one_ge h1
  rw [h2]
  nlinarith

/-- `|sinh (Re β)| ≤ ‖cosh β‖`. -/
private lemma abs_sinh_le_norm_cosh (β : ℂ) : |Real.sinh β.re| ≤ ‖Complex.cosh β‖ := by
  have h := norm_cosh_sq_eq β
  have hsc := Real.sin_sq_add_cos_sq β.im
  have hch := Real.cosh_sq β.re
  have hs : Real.sinh β.re ^ 2 ≤ ‖Complex.cosh β‖ ^ 2 := by
    rw [h]
    nlinarith [mul_nonneg (sq_nonneg (Real.cos β.im)) (sq_nonneg 1)]
  nlinarith [sq_abs (Real.sinh β.re), norm_nonneg (Complex.cosh β), abs_nonneg (Real.sinh β.re)]

/-- For `1 ≤ |Re β|`: `4/3 ≤ ‖cosh² β‖`. -/
private lemma four_thirds_le_norm_cosh_sq {β : ℂ} (ha : 1 ≤ |β.re|) :
    (4 / 3 : ℝ) ≤ ‖Complex.cosh β ^ 2‖ := by
  have h1 := abs_sinh_le_norm_cosh β
  have h2 := sinh_sq_ge_of ha
  have h3 : |Real.sinh β.re| ^ 2 = Real.sinh β.re ^ 2 := sq_abs _
  rw [norm_pow]
  nlinarith [abs_nonneg (Real.sinh β.re), norm_nonneg (Complex.cosh β)]

/-- Lower bound for `‖cosh β‖^(-(α+3))`-type decay: `‖cosh β ^ (-(α+3))‖ ≤ (1/4)^(-(α+3)) e^{-(α+3)|Re β|}`. -/
private lemma norm_cosh_rpow_le (α : ℝ) (hα : -3 < α) {β : ℂ} (ha : 1 ≤ |β.re|) :
    ‖Complex.cosh β ^ (-((α : ℂ) + 3))‖ ≤
      (1 / 4 : ℝ) ^ (-(α + 3)) * Real.exp (-(α + 3) * |β.re|) := by
  rw [show -((α : ℂ) + 3) = ((-(α + 3) : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real]
  have hlow : Real.exp |β.re| / 4 ≤ ‖Complex.cosh β‖ := by
    have he : 2 ≤ Real.exp |β.re| :=
      le_trans (by linarith [Real.exp_one_gt_d9]) (Real.exp_le_exp.mpr ha)
    have hn : Real.exp (-|β.re|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg β.re])
    have hsh : Real.exp |β.re| / 4 ≤ Real.sinh |β.re| := by
      rw [Real.sinh_eq]
      linarith
    have hsh2 : Real.sinh |β.re| ≤ ‖Complex.cosh β‖ := by
      rw [sinh_abs_eq]
      exact abs_sinh_le_norm_cosh β
    linarith
  have hpos : 0 < Real.exp |β.re| / 4 := by positivity
  have hc : -(α + 3) ≤ 0 := by linarith
  calc ‖Complex.cosh β‖ ^ (-(α + 3)) ≤ (Real.exp |β.re| / 4) ^ (-(α + 3)) :=
        Real.rpow_le_rpow_of_nonpos hpos hlow hc
    _ = (1 / 4 : ℝ) ^ (-(α + 3)) * Real.exp (-(α + 3) * |β.re|) := by
        rw [show Real.exp |β.re| / 4 = Real.exp |β.re| * (1 / 4) by ring,
          Real.mul_rpow (Real.exp_pos _).le (by norm_num), ← Real.exp_mul,
          show |β.re| * (-(α + 3)) = -(α + 3) * |β.re| by ring]
        ring

/-- Lower bound `‖1 + u sinh² β‖ ≥ √((1 - |cos 2a''|)/2)` on the strip `|Im β| ≤ a''` for
`|Re β| ≥ 1` and `u ∈ [0, 1]`. -/
private lemma norm_one_add_mul_sinh_sq_ge {a'' : ℝ} (ha0 : 0 < a'') (ha1 : a'' < π / 2)
    (hγ : |Real.cos (2 * a'')| < 1) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {β : ℂ}
    (ha : 1 ≤ |β.re|) (hb : |β.im| ≤ a'') :
    Real.sqrt ((1 - |Real.cos (2 * a'')|) / 2) ≤ ‖1 + (u : ℂ) * Complex.sinh β ^ 2‖ := by
  have hsinh : Complex.sinh β ^ 2 = Complex.cosh β ^ 2 - 1 := by
    rw [Complex.cosh_sq]
    ring
  have hz : 1 + (u : ℂ) * Complex.sinh β ^ 2 =
      ((1 - u : ℝ) : ℂ) + (u : ℂ) * Complex.cosh β ^ 2 := by
    rw [hsinh]
    push_cast
    ring
  rw [hz]
  set w := Complex.cosh β ^ 2 with hw
  set γ := Real.cos (2 * a'') with hγdef
  have hre : (((1 - u : ℝ) : ℂ) + (u : ℂ) * w).re = (1 - u) + u * w.re := by simp
  have him : (((1 - u : ℝ) : ℂ) + (u : ℂ) * w).im = u * w.im := by simp
  have hnz : ‖((1 - u : ℝ) : ℂ) + (u : ℂ) * w‖ ^ 2 =
      (((1 - u : ℝ) : ℂ) + (u : ℂ) * w).re ^ 2 + (((1 - u : ℝ) : ℂ) + (u : ℂ) * w).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hwn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hρ : γ * ‖w‖ ≤ w.re := re_cosh_sq_ge ha0 ha1 hb
  have hR1 : 1 ≤ ‖w‖ := by
    have := four_thirds_le_norm_cosh_sq ha
    rw [hw]
    linarith
  set R := ‖w‖ with hRdef
  set ρ := w.re with hρdef
  set m := w.im with hmdef
  set s := 1 - u with hs
  have hst : 0 ≤ (1 - u) * u := mul_nonneg (by linarith) hu0
  have hR0 : 0 ≤ R := by linarith
  have key : (1 - |γ|) / 2 ≤ ‖((1 - u : ℝ) : ℂ) + (u : ℂ) * w‖ ^ 2 := by
    rw [hnz, hre, him]
    have e : ((1 - u) + u * ρ) ^ 2 + (u * m) ^ 2 =
        (1 - u) ^ 2 + 2 * ((1 - u) * u) * ρ + u ^ 2 * R ^ 2 := by
      linear_combination (-u ^ 2) * hwn
    rw [e]
    have hγa : -|γ| ≤ γ := neg_abs_le γ
    have hγb : |γ| ≤ 1 := hγ.le
    have h2 : 2 * ((1 - u) * u) * (γ * R) ≤ 2 * ((1 - u) * u) * ρ :=
      mul_le_mul_of_nonneg_left hρ (by linarith)
    have h3 : -|γ| * (2 * ((1 - u) * u) * R) ≤ 2 * ((1 - u) * u) * (γ * R) := by
      have : 0 ≤ 2 * ((1 - u) * u) * R := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hγa this]
    have h4 : 2 * ((1 - u) * u) * R ≤ (1 - u) ^ 2 + u ^ 2 * R ^ 2 := by
      nlinarith [sq_nonneg ((1 - u) - u * R)]
    have hR2 : 1 ≤ R ^ 2 := by nlinarith
    have h5 : u ^ 2 ≤ u ^ 2 * R ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hR2 (sq_nonneg u)]
    have h6 : 1 / 2 ≤ (1 - u) ^ 2 + u ^ 2 := by nlinarith [sq_nonneg (2 * u - 1)]
    have h7 : 0 ≤ |γ| := abs_nonneg γ
    nlinarith [mul_le_mul_of_nonneg_left h4 h7, mul_le_mul_of_nonneg_left
      (show (1 / 2 : ℝ) ≤ (1 - u) ^ 2 + u ^ 2 from h6) (show 0 ≤ 1 - |γ| by linarith),
      mul_le_mul_of_nonneg_left h5 (show 0 ≤ 1 - |γ| by linarith)]
  calc Real.sqrt ((1 - |γ|) / 2)
      ≤ Real.sqrt (‖((1 - u : ℝ) : ℂ) + (u : ℂ) * w‖ ^ 2) := Real.sqrt_le_sqrt key
    _ = ‖((1 - u : ℝ) : ℂ) + (u : ℂ) * w‖ := Real.sqrt_sq (norm_nonneg _)

/-- The bracket `1 + q cosh² β / (cosh² β - x)` is bounded for `|Re β| ≥ 1`. -/
private lemma norm_bracket_le {Q₀ q x : ℝ} (hQ0 : 0 ≤ Q₀) (hq : |q| ≤ Q₀) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (β : ℂ) (hw : (4 / 3 : ℝ) ≤ ‖Complex.cosh β ^ 2‖) :
    ‖1 + (q : ℂ) * Complex.cosh β ^ 2 / (Complex.cosh β ^ 2 - (x : ℂ))‖ ≤ 1 + 4 * Q₀ := by
  set w := Complex.cosh β ^ 2 with hwdef
  have h1 := norm_sub_norm_le w (x : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0] at h1
  have hwx : ‖w‖ ≤ 4 * ‖w - (x : ℂ)‖ := by linarith
  have hpos : 0 < ‖w - (x : ℂ)‖ := by linarith
  calc ‖1 + (q : ℂ) * w / (w - (x : ℂ))‖
      ≤ ‖(1 : ℂ)‖ + ‖(q : ℂ) * w / (w - (x : ℂ))‖ := norm_add_le _ _
    _ = 1 + |q| * ‖w‖ / ‖w - (x : ℂ)‖ := by
        rw [norm_one, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 1 + 4 * Q₀ := by
        have hq' : |q| * ‖w‖ ≤ Q₀ * (4 * ‖w - (x : ℂ)‖) :=
          le_trans (mul_le_mul_of_nonneg_right hq (norm_nonneg w))
            (mul_le_mul_of_nonneg_left hwx hQ0)
        have : |q| * ‖w‖ / ‖w - (x : ℂ)‖ ≤ 4 * Q₀ := by
          rw [div_le_iff₀ hpos]
          nlinarith
        linarith

/-- **Uniform exponential decay** on closed sub-strips, uniformly in `u ∈ [0, 1]`,
`x ∈ [x₁, x₂] ⊂ (0, 1)` and `|q| ≤ Q₀`, away from a neighbourhood of the poles (`|Re β| ≥ 1`). -/
theorem norm_bartkyIntegrandC_le {α : ℝ} (hα : -3 < α) {a' : ℝ} (ha' : a' < π / 2)
    {x₁ x₂ Q₀ : ℝ} (hx₁ : 0 < x₁) (hx₂ : x₂ < 1) :
    ∃ C : ℝ, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc x₁ x₂, ∀ q : ℝ, |q| ≤ Q₀ →
      ∀ β : ℂ, |β.im| ≤ a' → 1 ≤ |β.re| →
        ‖bartkyIntegrandC α q u x β‖ ≤ C * Real.exp (-(α + 3) * |β.re|) := by
  obtain ⟨a'', ha''⟩ : ∃ a'', a'' = (max a' 0 + π / 2) / 2 := ⟨_, rfl⟩
  have hm0 : 0 ≤ max a' 0 := le_max_right _ _
  have ha0 : 0 < a'' := by rw [ha'']; linarith [Real.pi_pos]
  have ha1 : a'' < π / 2 := by
    rw [ha'']
    have : max a' 0 < π / 2 := max_lt ha' (by linarith [Real.pi_pos])
    linarith
  have haa : a' ≤ a'' := by
    rw [ha'']
    linarith [le_max_left a' 0, Real.pi_pos]
  have hγ1 : |Real.cos (2 * a'')| < 1 := by
    rw [Real.cos_two_mul, abs_lt]
    have hca : 0 < Real.cos a'' := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ha1⟩
    have hca1 : Real.cos a'' < 1 := by
      have := Real.sin_sq_add_cos_sq a''
      have hs : 0 < Real.sin a'' := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith [Real.pi_pos])
      nlinarith
    constructor <;> nlinarith
  have hδpos : 0 < Real.sqrt ((1 - |Real.cos (2 * a'')|) / 2) :=
    Real.sqrt_pos.mpr (by linarith)
  refine ⟨(1 / 4 : ℝ) ^ (-(α + 3)) * Real.sqrt ((1 - |Real.cos (2 * a'')|) / 2) ^ (-(1 / 2 : ℝ)) *
    (1 + 4 * Q₀), ?_⟩
  intro u hu x hx q hq β hb ha
  obtain ⟨hu0, hu1⟩ := hu
  obtain ⟨hx1, hx2⟩ := hx
  have hb' : |β.im| ≤ a'' := le_trans hb haa
  have hQ0 : 0 ≤ Q₀ := le_trans (abs_nonneg q) hq
  have hx0 : 0 ≤ x := le_trans hx₁.le hx1
  have hfac : bartkyIntegrandC α q u x β =
      Complex.cosh β ^ (-((α : ℂ) + 3)) *
        (1 + (u : ℂ) * Complex.sinh β ^ 2) ^ (-(1 / 2 : ℂ)) *
        (1 + (q : ℂ) * Complex.cosh β ^ 2 / (Complex.cosh β ^ 2 - (x : ℂ))) := rfl
  rw [hfac, norm_mul, norm_mul]
  have hA := norm_cosh_rpow_le α hα ha
  have hB : ‖(1 + (u : ℂ) * Complex.sinh β ^ 2) ^ (-(1 / 2 : ℂ))‖ ≤
      Real.sqrt ((1 - |Real.cos (2 * a'')|) / 2) ^ (-(1 / 2 : ℝ)) := by
    rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_real]
    exact Real.rpow_le_rpow_of_nonpos hδpos
      (norm_one_add_mul_sinh_sq_ge ha0 ha1 hγ1 hu0 hu1 ha hb') (by norm_num)
  have hC := norm_bracket_le hQ0 hq hx0 (le_trans hx2 hx₂.le) β (four_thirds_le_norm_cosh_sq ha)
  have hδnn : (0 : ℝ) ≤ Real.sqrt ((1 - |Real.cos (2 * a'')|) / 2) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg hδpos.le _
  calc ‖Complex.cosh β ^ (-((α : ℂ) + 3))‖ * ‖(1 + (u : ℂ) * Complex.sinh β ^ 2) ^ (-(1 / 2 : ℂ))‖ *
        ‖1 + (q : ℂ) * Complex.cosh β ^ 2 / (Complex.cosh β ^ 2 - (x : ℂ))‖
      ≤ ((1 / 4 : ℝ) ^ (-(α + 3)) * Real.exp (-(α + 3) * |β.re|)) *
          Real.sqrt ((1 - |Real.cos (2 * a'')|) / 2) ^ (-(1 / 2 : ℝ)) * (1 + 4 * Q₀) := by
        apply mul_le_mul (mul_le_mul hA hB (norm_nonneg _) (by positivity)) hC (norm_nonneg _)
        positivity
    _ = ((1 / 4 : ℝ) ^ (-(α + 3)) * Real.sqrt ((1 - |Real.cos (2 * a'')|) / 2) ^ (-(1 / 2 : ℝ)) *
          (1 + 4 * Q₀)) * Real.exp (-(α + 3) * |β.re|) := by ring

/-! ### Step B6: the fixed-node rule with closed-form pole correction -/

/-- Pole correction of the half-line rule: `2π Q / (exp (2π θ₀ / h) - 1)`. -/
def bartkyPoleCorrection (α q u x h : ℝ) : ℝ :=
  2 * π * bartkyResidueConst α q u x / (Real.exp (2 * π * bartkyPoleHeight x / h) - 1)

/-- Exponential decay is dominated by the inverse square. -/
private lemma exp_neg_mul_le_pow {c : ℝ} (hc : 0 < c) :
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
private lemma exists_norm_bartkyIntegrandC_le_pow {α : ℝ} (hα : -3 < α) {a' : ℝ}
    (ha' : a' < π / 2) {x₁ x₂ Q₀ : ℝ} (hx₁ : 0 < x₁) (hx₂ : x₂ < 1) :
    ∃ B : ℝ, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc x₁ x₂, ∀ q : ℝ, |q| ≤ Q₀ →
      ∀ β : ℂ, |β.im| ≤ a' → 1 ≤ |β.re| →
        ‖bartkyIntegrandC α q u x β‖ ≤ B * (1 + |β.re|) ^ (-2 : ℝ) := by
  obtain ⟨C, hC⟩ := norm_bartkyIntegrandC_le hα ha' (Q₀ := Q₀) hx₁ hx₂
  obtain ⟨K, hK0, hK⟩ := exp_neg_mul_le_pow (show 0 < α + 3 by linarith)
  refine ⟨max C 0 * K, fun u hu x hx q hq β hb ha => ?_⟩
  calc ‖bartkyIntegrandC α q u x β‖ ≤ C * Real.exp (-(α + 3) * |β.re|) := hC u hu x hx q hq β hb ha
    _ ≤ max C 0 * Real.exp (-(α + 3) * |β.re|) := by
        gcongr; exact le_max_left _ _
    _ ≤ max C 0 * (K * (1 + |β.re|) ^ (-2 : ℝ)) := by
        gcongr; exact hK _ (abs_nonneg _)
    _ = max C 0 * K * (1 + |β.re|) ^ (-2 : ℝ) := by ring


/-- `bartkyPoleHeight` is antitone in `x`. -/
private lemma bartkyPoleHeight_le {x₁ x : ℝ} (h : x₁ ≤ x) :
    bartkyPoleHeight x ≤ bartkyPoleHeight x₁ :=
  Real.arccos_le_arccos (Real.sqrt_le_sqrt h)

/-- Compactness bound: on the line `Im β = s` beyond all poles, over `|Re β| ≤ 1`. -/
private lemma exists_norm_bartkyIntegrandC_le_compact (α : ℝ) {x₁ x₂ Q₀ s : ℝ} (hx₁ : 0 < x₁)
    (hx₂ : x₂ < 1) (hs₁ : bartkyPoleHeight x₁ < |s|) (hs₂ : |s| < π / 2) :
    ∃ C : ℝ, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc x₁ x₂, ∀ q : ℝ, |q| ≤ Q₀ →
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖bartkyIntegrandC α q u x ((t : ℂ) + (s : ℂ) * Complex.I)‖ ≤ C := by
  set K : Set (ℝ × ℝ × ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc x₁ x₂ ×ˢ Set.Icc (-Q₀) Q₀ ×ˢ
    Set.Icc (-1 : ℝ) 1 with hK
  have hKc : IsCompact K :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  set F : ℝ × ℝ × ℝ × ℝ → ℂ := fun p =>
    bartkyIntegrandC α p.2.2.1 (p.1 : ℂ) (p.2.1 : ℂ) ((p.2.2.2 : ℂ) + (s : ℂ) * Complex.I) with hF
  have hβc : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => ((p.2.2.2 : ℂ) + (s : ℂ) * Complex.I)) := by
    fun_prop
  have hcont : ContinuousOn F K := by
    intro p hp
    obtain ⟨hu, hx, hq, ht⟩ := hp
    have hx0 : 0 < p.2.1 := lt_of_lt_of_le hx₁ hx.1
    have hx1 : p.2.1 < 1 := lt_of_le_of_lt hx.2 hx₂
    have hβs : ((p.2.2.2 : ℂ) + (s : ℂ) * Complex.I) ∈ strip (π / 2) := by
      show |(((p.2.2.2 : ℂ) + (s : ℂ) * Complex.I)).im| < π / 2
      simpa using hs₂
    have hne : Complex.cosh ((p.2.2.2 : ℂ) + (s : ℂ) * Complex.I) ^ 2 - (p.2.1 : ℂ) ≠ 0 := by
      intro h
      have h' := sub_eq_zero.mp h
      have hθ := bartkyPoleHeight_le hx.1
      rcases (cosh_sq_eq_iff hx0 hx1 hβs).mp h' with h1 | h1
      · have := congrArg Complex.im h1
        simp at this
        rw [this, abs_of_nonneg (show 0 ≤ bartkyPoleHeight p.2.1 from Real.arccos_nonneg _)]
          at hs₁
        linarith
      · have := congrArg Complex.im h1
        simp at this
        rw [this, abs_neg,
          abs_of_nonneg (show 0 ≤ bartkyPoleHeight p.2.1 from Real.arccos_nonneg _)] at hs₁
        linarith
    have hcosh : Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
        Complex.cosh ((p.2.2.2 : ℂ) + (s : ℂ) * Complex.I)) :=
      Complex.continuous_cosh.comp hβc
    have hsinh : Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
        Complex.sinh ((p.2.2.2 : ℂ) + (s : ℂ) * Complex.I)) :=
      Complex.continuous_sinh.comp hβc
    have hu' : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => (p.1 : ℂ)) := by fun_prop
    have hx' : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => (p.2.1 : ℂ)) := by fun_prop
    have hq' : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => (p.2.2.1 : ℂ)) := by fun_prop
    apply ContinuousAt.continuousWithinAt
    have h1 : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ =>
        Complex.cosh ((p.2.2.2 : ℂ) + (s : ℂ) * Complex.I) ^ (-((α : ℂ) + 3))) p :=
      ContinuousAt.cpow hcosh.continuousAt continuousAt_const (cosh_mem_slitPlane hβs)
    have h2 : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ =>
        (1 + (p.1 : ℂ) * Complex.sinh ((p.2.2.2 : ℂ) + (s : ℂ) * Complex.I) ^ 2) ^
          (-(1 / 2 : ℂ))) p :=
      ContinuousAt.cpow (continuous_const.add (hu'.mul (hsinh.pow 2))).continuousAt
        continuousAt_const (one_add_mul_sinh_sq_mem_slitPlane hu.1 hu.2 hβs)
    have hnum : Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
        (p.2.2.1 : ℂ) * Complex.cosh ((p.2.2.2 : ℂ) + (s : ℂ) * Complex.I) ^ 2) :=
      hq'.mul (hcosh.pow 2)
    have hden : Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
        Complex.cosh ((p.2.2.2 : ℂ) + (s : ℂ) * Complex.I) ^ 2 - (p.2.1 : ℂ)) :=
      (hcosh.pow 2).sub hx'
    have h3 : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ =>
        1 + (p.2.2.1 : ℂ) * Complex.cosh ((p.2.2.2 : ℂ) + (s : ℂ) * Complex.I) ^ 2 /
          (Complex.cosh ((p.2.2.2 : ℂ) + (s : ℂ) * Complex.I) ^ 2 - (p.2.1 : ℂ))) p :=
      ContinuousAt.add (continuousAt_const)
        (ContinuousAt.div (f := fun p : ℝ × ℝ × ℝ × ℝ =>
          (p.2.2.1 : ℂ) * Complex.cosh ((p.2.2.2 : ℂ) + (s : ℂ) * Complex.I) ^ 2)
          (g := fun p : ℝ × ℝ × ℝ × ℝ =>
            Complex.cosh ((p.2.2.2 : ℂ) + (s : ℂ) * Complex.I) ^ 2 - (p.2.1 : ℂ))
          hnum.continuousAt hden.continuousAt hne)
    exact (h1.mul h2).mul h3
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hcont
  exact ⟨C, fun u hu x hx q hq t ht =>
    hC (u, x, q, t) ⟨hu, hx, abs_le.mp hq, ht⟩⟩


private lemma integrable_one_add_abs_rpow_neg_two :
    Integrable (fun t : ℝ => (1 + |t|) ^ (-2 : ℝ)) := by
  have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2)
    (by simp)
  simpa [Real.norm_eq_abs] using this

/-- Uniform `L¹` bound on the two lines `Im β = ± a'` beyond all poles. -/
private lemma exists_integral_norm_bartkyIntegrandC_le {α : ℝ} (hα : -3 < α) {x₁ x₂ Q₀ a' : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : x₂ < 1) (ha'₁ : bartkyPoleHeight x₁ < a') (ha'₂ : a' < π / 2) :
    ∃ M : ℝ, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc x₁ x₂, ∀ q : ℝ, |q| ≤ Q₀ →
      ∀ s : ℝ, |s| = a' →
        ∫ t : ℝ, ‖bartkyIntegrandC α q u x ((t : ℂ) + (s : ℂ) * Complex.I)‖ ≤ M := by
  have ha'0 : 0 < a' := lt_of_le_of_lt (Real.arccos_nonneg _) ha'₁
  obtain ⟨B, hB⟩ := exists_norm_bartkyIntegrandC_le_pow (Q₀ := Q₀) hα ha'₂ hx₁ hx₂
  obtain ⟨Cp, hCp⟩ := exists_norm_bartkyIntegrandC_le_compact (Q₀ := Q₀) α hx₁ hx₂
    (s := a') (by rw [abs_of_pos ha'0]; exact ha'₁) (by rw [abs_of_pos ha'0]; exact ha'₂)
  obtain ⟨Cm, hCm⟩ := exists_norm_bartkyIntegrandC_le_compact (Q₀ := Q₀) α hx₁ hx₂
    (s := -a') (by rw [abs_neg, abs_of_pos ha'0]; exact ha'₁)
    (by rw [abs_neg, abs_of_pos ha'0]; exact ha'₂)
  set C0 : ℝ := max (max Cp Cm) 0 with hC0
  have hC0nn : 0 ≤ C0 := le_max_right _ _
  set D : ℝ := max B 0 + 4 * C0 with hD
  have hDnn : 0 ≤ D := by positivity
  refine ⟨D * ∫ t : ℝ, (1 + |t|) ^ (-2 : ℝ), ?_⟩
  intro u hu x hx q hq s hs
  have hpt : ∀ t : ℝ, ‖bartkyIntegrandC α q u x ((t : ℂ) + (s : ℂ) * Complex.I)‖ ≤
      D * (1 + |t|) ^ (-2 : ℝ) := by
    intro t
    have hpos : 0 < (1 + |t|) ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    by_cases ht : |t| ≤ 1
    · have hs' : s = a' ∨ s = -a' := abs_eq (le_of_lt ha'0) |>.mp hs
      have hbd : ‖bartkyIntegrandC α q u x ((t : ℂ) + (s : ℂ) * Complex.I)‖ ≤ C0 := by
        rcases hs' with rfl | rfl
        · exact le_trans (hCp u hu x hx q hq t (abs_le.mp ht |> fun h => ⟨h.1, h.2⟩))
            (le_trans (le_max_left _ _) (le_max_left _ _))
        · exact le_trans (hCm u hu x hx q hq t (abs_le.mp ht |> fun h => ⟨h.1, h.2⟩))
            (le_trans (le_max_right _ _) (le_max_left _ _))
      have h4 : (1 / 4 : ℝ) ≤ (1 + |t|) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_two]
        have h2 : (1 + |t|) ^ 2 ≤ 4 := by nlinarith [abs_nonneg t]
        rw [one_div]
        exact inv_anti₀ (by positivity) h2
      calc _ ≤ C0 := hbd
        _ ≤ 4 * C0 * (1 + |t|) ^ (-2 : ℝ) := by nlinarith
        _ ≤ D * (1 + |t|) ^ (-2 : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ hpos.le
            rw [hD]; linarith [le_max_right B 0]
    · have hge : 1 ≤ |t| := le_of_lt (not_le.mp ht)
      have := hB u hu x hx q hq ((t : ℂ) + (s : ℂ) * Complex.I) (by simp [hs]) (by simpa using hge)
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im] at this
      calc _ ≤ B * (1 + |t|) ^ (-2 : ℝ) := by simpa using this
        _ ≤ max B 0 * (1 + |t|) ^ (-2 : ℝ) := by
            apply mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le
        _ ≤ D * (1 + |t|) ^ (-2 : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ hpos.le
            rw [hD]; linarith
  calc ∫ t : ℝ, ‖bartkyIntegrandC α q u x ((t : ℂ) + (s : ℂ) * Complex.I)‖
      ≤ ∫ t : ℝ, D * (1 + |t|) ^ (-2 : ℝ) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => norm_nonneg _)
          (integrable_one_add_abs_rpow_neg_two.const_mul D) (Filter.Eventually.of_forall hpt)
    _ = D * ∫ t : ℝ, (1 + |t|) ^ (-2 : ℝ) := integral_const_mul _ _


/-- Pole correction at `+ i θ` and `- i θ` with the residues `∓ i Q`: both equal `2π Q/(E - 1)`. -/
private lemma poleCorrection_pos_eq (h θ Q : ℝ) (hh : 0 < h) (hθ : 0 < θ) :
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

private lemma poleCorrection_neg_eq (h θ Q : ℝ) (hh : 0 < h) (hθ : 0 < θ) :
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

/-- **Fixed-node rule for the limb integral** (paper Sect. 6.2): for every `a' < π/2` beyond the
poles, the pole-corrected trapezoid rule `(h/2) ∑_{n ∈ ℤ} f(n h)` on the fixed nodes `β_n = n h`
reproduces `K(u; x)` up to `O(exp (-2π a' / h))`, uniformly in `u = y ∈ [0, 1]`,
`x ∈ [x₁, x₂]` and `|q| ≤ Q₀` (hence uniformly in `z` along the limb). -/
theorem bartky_trapezoid_error {α : ℝ} (hα : -3 < α) {x₁ x₂ Q₀ a' : ℝ} (hx₁ : 0 < x₁)
    (hx₁₂ : x₁ ≤ x₂) (hx₂ : x₂ < 1) (ha'₁ : bartkyPoleHeight x₁ < a') (ha'₂ : a' < π / 2) :
    ∃ C : ℝ, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc x₁ x₂, ∀ q : ℝ, |q| ≤ Q₀ → ∀ h : ℝ, 0 < h →
      |h / 2 * ∑' n : ℤ, bartkyIntegrand α q u x (n * h) - K_bartky α q u x -
          bartkyPoleCorrection α q u x h| ≤ C / (Real.exp (2 * π * a' / h) - 1) := by
  have _hx₁₂ := hx₁₂
  have ha'0 : 0 < a' := lt_of_le_of_lt (Real.arccos_nonneg _) ha'₁
  obtain ⟨M, hM⟩ := exists_integral_norm_bartkyIntegrandC_le (Q₀ := Q₀) hα hx₁ hx₂ ha'₁ ha'₂
  refine ⟨M, fun u hu x hx q hq h hh => ?_⟩
  obtain ⟨hu0, hu1⟩ := hu
  have hx0 : 0 < x := lt_of_lt_of_le hx₁ hx.1
  have hx1 : x < 1 := lt_of_le_of_lt hx.2 hx₂
  have hsx1 : Real.sqrt x < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt hx0.le hx1
  have hθ : bartkyPoleHeight x ≤ bartkyPoleHeight x₁ := bartkyPoleHeight_le hx.1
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
        ∀ᶠ z in 𝓝[≠] p, f z = g z / (z - p) := by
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
    obtain ⟨B, hB⟩ := exists_norm_bartkyIntegrandC_le_pow (Q₀ := Q₀) hα ha'' hx₁ hx₂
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
  rw [Finset.sum_pair hne, hrp, hrn, poleCorrection_pos_eq h θ Q hh hθ0,
    poleCorrection_neg_eq h θ Q hh hθ0] at key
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

end Pizzetti.Limb
