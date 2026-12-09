import Mathlib
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.GaussSummation
import Pizzetti.Defs

/-!
# Track 5, part 1: the `j`-series and its remainder (Supplement Lemma 1, `lem:jrem`)

Supplement Sect. S4.1–S4.2 (`docs/proofs/supplement.tex`, Eqs. `eq:Pt`, `eq:HG`, `eq:Ej`).

Throughout `γ = α / 2` is the half-exponent, so that `P_alpha (2 * γ) z p` of `Pizzetti.Defs` is
the blocked integral `P_γ` of the supplement.

* `Hreal γ j k = ∫₀¹ t^{-1/2} (1-t)^{γ+1+j} (1-kt)^{-1/2} dt` and
  `Greal γ j κ = π⁻¹ ∫₀¹ t^{-1/2} (1-t)^{-1/2} (1-κt)^{γ+1+j} dt` (Eq. `eq:HG`), real-valued.
* `Hfun`, `Gfun`: the same functions on `ℂ`, defined from TauCeti's `Complex.eulerIntegral`, so
  that they are holomorphic off the cut `[1, ∞)` (used by the Cauchy estimates).
* `PlimbSeries`, `PlimbTrunc J`, `PintSeries`, `PintTrunc J`: `P_γ = Π ∑_j c_j 𝓕_j` and its
  partial sum `P_{γ,J}` through `j = J`.  The identification `P_alpha (2γ) z p = PlimbSeries …`
  (resp. `PintSeries`) is proved in Track 4 and enters Track 5 only as a hypothesis (`hrep`).
* Lemma 1 (`jRem_limb`, `jRem_int`): `|P_γ - P_{γ,J}| ≤ E^{(j)}_γ` (Eq. `eq:Ej`).
* Gauss's sum for `H_{J+1}(1)` (`Hreal_one`, `Hfun_one`, `hypergeometric_half_half_one`).

Proof briefs: `plans/track5.md`, items `J1`–`J30`.
-/

noncomputable section

open MeasureTheory Finset

namespace Pizzetti.Contact

/-! ### The integral families `H_j`, `G_j` -/

/-- Real `H_j(k) = ∫₀¹ t^{-1/2} (1-t)^{γ+1+j} (1-kt)^{-1/2} dt` (Eq. `eq:HG`). -/
def Hreal (γ : ℝ) (j : ℕ) (k : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (γ + 1 + (j : ℝ)) * (1 - k * t) ^ (-(1 / 2 : ℝ))

/-- Real `G_j(κ) = π⁻¹ ∫₀¹ t^{-1/2} (1-t)^{-1/2} (1-κt)^{γ+1+j} dt` (Eq. `eq:HG`). -/
def Greal (γ : ℝ) (j : ℕ) (κ : ℝ) : ℝ :=
  Real.pi⁻¹ * ∫ t in (0 : ℝ)..1,
    t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - κ * t) ^ (γ + 1 + (j : ℝ))

/-- Complex `H_j(k) = Γ(1/2) Γ(γ+2+j) · eulerIntegral (1/2) (1/2) (γ+5/2+j) k`
`= B(1/2, γ+2+j) ₂F₁(1/2, 1/2; γ+5/2+j; k)`. -/
def Hfun (γ : ℝ) (j : ℕ) (k : ℂ) : ℂ :=
  Complex.Gamma (1 / 2) * Complex.Gamma ((γ : ℂ) + 2 + (j : ℂ)) *
    Complex.eulerIntegral (1 / 2) (1 / 2) ((γ : ℂ) + 5 / 2 + (j : ℂ)) k

/-- Complex `G_j(κ) = eulerIntegral (-(γ+1+j)) (1/2) 1 κ = ₂F₁(-γ-1-j, 1/2; 1; κ)`. -/
def Gfun (γ : ℝ) (j : ℕ) (κ : ℂ) : ℂ :=
  Complex.eulerIntegral (-((γ : ℂ) + 1 + (j : ℂ))) (1 / 2) 1 κ

/-! ### Private helpers -/

private lemma norm_cpow_half_sub_one {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ ((1 / 2 : ℂ) - 1)‖ = t ^ (-(1 / 2 : ℝ)) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]
  congr 1
  norm_num

private lemma ofReal_beta_integrand {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ((t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
      (t : ℂ) ^ ((1 / 2 : ℂ) - 1) * (1 - (t : ℂ)) ^ ((1 / 2 : ℂ) - 1) := by
  have e : (1 / 2 : ℂ) - 1 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [Complex.ofReal_mul, Complex.ofReal_cpow h0, Complex.ofReal_cpow (by linarith : (0 : ℝ) ≤ 1 - t), e]
  push_cast
  rfl

private lemma gamma_half_mul : Complex.Gamma (1 / 2) * Complex.Gamma (1 / 2) = (Real.pi : ℂ) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [Complex.Gamma_one_half_eq, ← Complex.cpow_add _ _ hπ]
  norm_num

private lemma re_gamma_arg_pos {γ : ℝ} (hγ : -1 < γ) (j : ℕ) :
    0 < ((γ : ℂ) + 2 + (j : ℂ)).re := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have e : ((γ : ℂ) + 2 + (j : ℂ)).re = γ + 2 + j := by simp
  rw [e]
  linarith

/-! ### Integrability helpers -/

/-- `t^{-1/2} (1-t)^{-1/2}` is integrable on `[0, 1]` (Beta weight `B(1/2, 1/2)`). -/
theorem intervalIntegrable_beta_half :
    IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
  have h := Complex.betaIntegral_convergent (u := (1 / 2 : ℂ)) (v := (1 / 2 : ℂ)) (by norm_num) (by norm_num)
  have hae : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by rw [ae_iff]; simp
  refine IntervalIntegrable.mono_fun' h.norm (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_uIoc] with t ht1 ht2
  rw [Set.uIoc_of_le zero_le_one] at ht2
  obtain ⟨h0, h1⟩ := ht2
  have hpos : 0 < 1 - t := by have := lt_of_le_of_ne h1 ht1; linarith
  have hnn : 0 ≤ t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg h0.le _) (Real.rpow_nonneg hpos.le _)
  show ‖t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ))‖ ≤
    ‖(t : ℂ) ^ ((1 / 2 : ℂ) - 1) * (1 - (t : ℂ)) ^ ((1 / 2 : ℂ) - 1)‖
  have e : (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
  rw [Real.norm_of_nonneg hnn, norm_mul, e, norm_cpow_half_sub_one h0, norm_cpow_half_sub_one hpos]

/-- `∫₀¹ t^{-1/2} (1-t)^{-1/2} dt = π`. -/
theorem integral_beta_half :
    ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) = Real.pi := by
  have hcongr : (∫ t in (0 : ℝ)..1, ((t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) =
      ∫ t in (0 : ℝ)..1, (t : ℂ) ^ ((1 / 2 : ℂ) - 1) * (1 - (t : ℂ)) ^ ((1 / 2 : ℂ) - 1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact ofReal_beta_integrand ht.1 ht.2
  have hc : ((∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
      (Real.pi : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, hcongr]
    change Complex.betaIntegral (1 / 2) (1 / 2) = _
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by norm_num),
      show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, Complex.Gamma_one, div_one, gamma_half_mul]
  exact_mod_cast hc

/-- The `H_j` integrand is integrable for `k ≤ 1`. -/
theorem intervalIntegrable_Hintegrand {γ : ℝ} (hγ : -1 < γ) (j : ℕ) {k : ℝ} (hk : k ≤ 1) :
    IntervalIntegrable (fun t : ℝ =>
      t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (γ + 1 + (j : ℝ)) * (1 - k * t) ^ (-(1 / 2 : ℝ)))
      volume 0 1 := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  refine IntervalIntegrable.mono_fun' intervalIntegrable_beta_half
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  have hae : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_uIoc] with t ht1 ht2
  rw [Set.uIoc_of_le zero_le_one] at ht2
  obtain ⟨h0, h1⟩ := ht2
  have hpos : 0 < 1 - t := by have := lt_of_le_of_ne h1 ht1; linarith
  have hA : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg h0.le _
  have hB : (1 - t) ^ (γ + 1 + (j : ℝ)) ≤ 1 :=
    Real.rpow_le_one hpos.le (by linarith) (by linarith)
  have hB0 : 0 ≤ (1 - t) ^ (γ + 1 + (j : ℝ)) := Real.rpow_nonneg hpos.le _
  have hC : (1 - k * t) ^ (-(1 / 2 : ℝ)) ≤ (1 - t) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hpos (by nlinarith) (by norm_num)
  have hC0 : 0 ≤ (1 - k * t) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by nlinarith) _
  have hF0 : 0 ≤ t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (γ + 1 + (j : ℝ)) * (1 - k * t) ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (mul_nonneg hA hB0) hC0
  show ‖t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (γ + 1 + (j : ℝ)) * (1 - k * t) ^ (-(1 / 2 : ℝ))‖ ≤
    t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ))
  rw [Real.norm_of_nonneg hF0]
  exact mul_le_mul (mul_le_of_le_one_right hA hB) hC hC0 hA

/-- The `G_j` integrand is integrable for `0 ≤ κ ≤ 1`. -/
theorem intervalIntegrable_Gintegrand {γ : ℝ} (hγ : -1 < γ) (j : ℕ) {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    IntervalIntegrable (fun t : ℝ =>
      t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - κ * t) ^ (γ + 1 + (j : ℝ)))
      volume 0 1 := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  refine IntervalIntegrable.mono_fun' intervalIntegrable_beta_half
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  have hae : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_uIoc] with t ht1 ht2
  rw [Set.uIoc_of_le zero_le_one] at ht2
  obtain ⟨h0, h1⟩ := ht2
  have hb0 : 0 ≤ 1 - κ * t := by nlinarith
  have hb1 : 1 - κ * t ≤ 1 := by nlinarith
  have hG : 0 ≤ t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg h0.le _) (Real.rpow_nonneg (by linarith) _)
  have hC : (1 - κ * t) ^ (γ + 1 + (j : ℝ)) ≤ 1 := Real.rpow_le_one hb0 hb1 (by linarith)
  have hC0 : 0 ≤ (1 - κ * t) ^ (γ + 1 + (j : ℝ)) := Real.rpow_nonneg hb0 _
  show ‖t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - κ * t) ^ (γ + 1 + (j : ℝ))‖ ≤
    t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ))
  rw [Real.norm_of_nonneg (mul_nonneg hG hC0)]
  exact mul_le_of_le_one_right hG hC

/-! ### Bridges between the real and complex families -/

/-- On real `k ≤ 1` the complex `Hfun` is the real integral `Hreal`. -/
theorem Hfun_ofReal {γ : ℝ} (hγ : -1 < γ) (j : ℕ) {k : ℝ} (hk : k ≤ 1) :
    Hfun γ j k = (Hreal γ j k : ℂ) := by
  have hG1 : Complex.Gamma (1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hG2 : Complex.Gamma ((γ : ℂ) + 2 + (j : ℂ)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (re_gamma_arg_pos hγ j)
  have hint : (∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ ((1 / 2 : ℂ) - 1) *
      (1 - (t : ℂ)) ^ ((γ : ℂ) + 5 / 2 + (j : ℂ) - 1 / 2 - 1) *
        (1 - (k : ℂ) * (t : ℂ)) ^ (-(1 / 2 : ℂ))) =
      ((∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (γ + 1 + (j : ℝ)) *
        (1 - k * t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    obtain ⟨h0, h1⟩ := ht
    have hb : (0 : ℝ) ≤ 1 - k * t := by nlinarith
    have e1 : (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) := by norm_num
    have e2 : (γ : ℂ) + 5 / 2 + (j : ℂ) - 1 / 2 - 1 = (γ : ℂ) + 1 + (j : ℂ) := by ring
    show (t : ℂ) ^ ((1 / 2 : ℂ) - 1) * (1 - (t : ℂ)) ^ ((γ : ℂ) + 5 / 2 + (j : ℂ) - 1 / 2 - 1) *
        (1 - (k : ℂ) * (t : ℂ)) ^ (-(1 / 2 : ℂ)) =
      ((t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (γ + 1 + (j : ℝ)) * (1 - k * t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    rw [e2, e1, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_cpow h0,
      Complex.ofReal_cpow (by linarith : (0 : ℝ) ≤ 1 - t), Complex.ofReal_cpow hb]
    push_cast
    rfl
  unfold Hfun Hreal
  rw [Complex.eulerIntegral_def, hint]
  have hc : (γ : ℂ) + 5 / 2 + (j : ℂ) - 1 / 2 = (γ : ℂ) + 2 + (j : ℂ) := by ring
  rw [hc]
  exact mul_inv_cancel_left₀ (mul_ne_zero hG1 hG2) _

/-- On real `κ ≤ 1` the complex `Gfun` is the real integral `Greal`. -/
theorem Gfun_ofReal {γ : ℝ} (hγ : -1 < γ) (j : ℕ) {κ : ℝ} (hκ : κ ≤ 1) :
    Gfun γ j κ = (Greal γ j κ : ℂ) := by
  have hint : (∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ ((1 / 2 : ℂ) - 1) *
      (1 - (t : ℂ)) ^ ((1 : ℂ) - 1 / 2 - 1) *
        (1 - (κ : ℂ) * (t : ℂ)) ^ (-(-((γ : ℂ) + 1 + (j : ℂ))))) =
      ((∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
        (1 - κ * t) ^ (γ + 1 + (j : ℝ)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    obtain ⟨h0, h1⟩ := ht
    have hb : (0 : ℝ) ≤ 1 - κ * t := by nlinarith
    have e1 : (1 : ℂ) - 1 / 2 - 1 = -(1 / 2 : ℂ) := by norm_num
    have e2 : -(-((γ : ℂ) + 1 + (j : ℂ))) = (γ : ℂ) + 1 + (j : ℂ) := by ring
    have e3 : (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) := by norm_num
    show (t : ℂ) ^ ((1 / 2 : ℂ) - 1) * (1 - (t : ℂ)) ^ ((1 : ℂ) - 1 / 2 - 1) *
        (1 - (κ : ℂ) * (t : ℂ)) ^ (-(-((γ : ℂ) + 1 + (j : ℂ)))) =
      ((t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - κ * t) ^ (γ + 1 + (j : ℝ)) : ℝ) : ℂ)
    rw [e1, e2, e3, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_cpow h0,
      Complex.ofReal_cpow (by linarith : (0 : ℝ) ≤ 1 - t), Complex.ofReal_cpow hb]
    push_cast
    ring
  unfold Gfun Greal
  rw [Complex.eulerIntegral_def, hint, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num, gamma_half_mul,
    Complex.ofReal_mul, Complex.ofReal_inv]

/-- Euler's integral (DLMF 15.6.1): `H_j(k) = B(1/2, γ+2+j) ₂F₁(1/2, 1/2; γ+5/2+j; k)`
on the open unit disk. -/
theorem Hfun_eq_beta_mul_hypergeometric {γ : ℝ} (hγ : -1 < γ) (j : ℕ) {k : ℂ} (hk : ‖k‖ < 1) :
    Hfun γ j k = Complex.betaIntegral (1 / 2) ((γ : ℂ) + 2 + (j : ℂ)) *
      ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2) ((γ : ℂ) + 5 / 2 + (j : ℂ)) k := by
  have hc_re : 0 < ((γ : ℂ) + 5 / 2 + (j : ℂ)).re := by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have e : ((γ : ℂ) + 5 / 2 + (j : ℂ)).re = γ + 5 / 2 + j := by simp
    rw [e]; linarith
  have h12 : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  have hbc : (1 / 2 : ℂ).re < ((γ : ℂ) + 5 / 2 + (j : ℂ)).re := by
    have e : ((γ : ℂ) + 5 / 2 + (j : ℂ)).re = γ + 5 / 2 + j := by simp
    rw [h12, e]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hne : ∀ n : ℕ, ((γ : ℂ) + 5 / 2 + (j : ℂ)) ≠ -(n : ℂ) := by
    intro n h
    have h1 := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at h1
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 := Complex.regularizedGaussHGFun_eq_eulerIntegral (1 / 2 : ℂ) (b := 1 / 2)
    (c := (γ : ℂ) + 5 / 2 + (j : ℂ)) (z := k) (by rw [h12]; norm_num) hbc hk
  have h2 := Complex.ordinaryHypergeometric_div_Gamma_eq (a := 1 / 2) (b := 1 / 2)
    (c := (γ : ℂ) + 5 / 2 + (j : ℂ)) (z := k) hne
  have hE : Complex.eulerIntegral (1 / 2) (1 / 2) ((γ : ℂ) + 5 / 2 + (j : ℂ)) k =
      ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2) ((γ : ℂ) + 5 / 2 + (j : ℂ)) k /
        Complex.Gamma ((γ : ℂ) + 5 / 2 + (j : ℂ)) := by
    rw [← h1]
    exact h2.symm
  unfold Hfun
  rw [hE, Complex.betaIntegral_eq_Gamma_mul_div _ _ (by rw [h12]; norm_num)
    (re_gamma_arg_pos hγ j), show (1 / 2 : ℂ) + ((γ : ℂ) + 2 + (j : ℂ)) = (γ : ℂ) + 5 / 2 + (j : ℂ) by ring]
  ring

/-- Euler's integral (DLMF 15.6.1): `G_j(κ) = ₂F₁(-γ-1-j, 1/2; 1; κ)` on the open unit disk. -/
theorem Gfun_eq_hypergeometric (γ : ℝ) (j : ℕ) {κ : ℂ} (hκ : ‖κ‖ < 1) :
    Gfun γ j κ = ordinaryHypergeometric (-((γ : ℂ) + 1 + (j : ℂ))) (1 / 2 : ℂ) 1 κ := by
  have hc : ∀ n : ℕ, (1 : ℂ) ≠ -(n : ℂ) := by
    intro n h
    have h1 := congrArg Complex.re h
    simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at h1
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 := Complex.regularizedGaussHGFun_eq_eulerIntegral (-((γ : ℂ) + 1 + (j : ℂ))) (b := 1 / 2)
    (c := 1) (z := κ) (by norm_num) (by norm_num) hκ
  have h2 := Complex.ordinaryHypergeometric_div_Gamma_eq (a := -((γ : ℂ) + 1 + (j : ℂ)))
    (b := 1 / 2) (c := 1) (z := κ) hc
  unfold Gfun
  rw [← h1, ← h2, Complex.Gamma_one, div_one]

/-! ### Gauss's sum at `k = 1` -/

/-- Gauss's sum (DLMF 15.4.20, via TauCeti `Complex.ordinaryHypergeometric_one`):
`₂F₁(1/2, 1/2; c; 1) = Γ(c) Γ(c - 1) / Γ(c - 1/2)²` for `Re c > 1`. -/
theorem hypergeometric_half_half_one {c : ℂ} (hc : 1 < c.re) :
    ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2) c 1 =
      Complex.Gamma c * Complex.Gamma (c - 1) / (Complex.Gamma (c - 1 / 2) ^ 2) := by
  have hne : ∀ k : ℕ, c ≠ -(k : ℂ) := by
    intro k h
    have h1 := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at h1
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hre : 0 < (c - 1 / 2 - 1 / 2).re := by
    have e : (c - 1 / 2 - 1 / 2).re = c.re - 1 := by norm_num; ring
    rw [e]; linarith
  rw [Complex.ordinaryHypergeometric_one hne hre, show c - 1 / 2 - 1 / 2 = c - 1 by ring, sq]

/-- `H_j(1) = Γ(1/2) Γ(γ+3/2+j) / Γ(γ+2+j)` (complex form, via TauCeti
`Complex.eulerIntegral_one`). -/
theorem Hfun_one {γ : ℝ} (hγ : -1 < γ) (j : ℕ) :
    Hfun γ j 1 = Complex.Gamma (1 / 2) * Complex.Gamma ((γ : ℂ) + 3 / 2 + (j : ℂ)) /
      Complex.Gamma ((γ : ℂ) + 2 + (j : ℂ)) := by
  have hG := Complex.Gamma_ne_zero_of_re_pos (re_gamma_arg_pos hγ j)
  have hc : ((1 / 2 : ℂ) + 1 / 2).re < ((γ : ℂ) + 5 / 2 + (j : ℂ)).re := by
    have e1 : ((1 / 2 : ℂ) + 1 / 2).re = 1 := by norm_num
    have e2 : ((γ : ℂ) + 5 / 2 + (j : ℂ)).re = γ + 5 / 2 + j := by simp
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rw [e1, e2]; linarith
  unfold Hfun
  rw [Complex.eulerIntegral_one (by norm_num) hc,
    show (γ : ℂ) + 5 / 2 + (j : ℂ) - 1 / 2 - 1 / 2 = (γ : ℂ) + 3 / 2 + (j : ℂ) by ring,
    show (γ : ℂ) + 5 / 2 + (j : ℂ) - 1 / 2 = (γ : ℂ) + 2 + (j : ℂ) by ring]
  field_simp

/-- `H_j(1) = √π Γ(γ+3/2+j) / Γ(γ+2+j)` (real form). -/
theorem Hreal_one {γ : ℝ} (hγ : -1 < γ) (j : ℕ) :
    Hreal γ j 1 = Real.sqrt Real.pi * Real.Gamma (γ + 3 / 2 + (j : ℝ)) /
      Real.Gamma (γ + 2 + (j : ℝ)) := by
  have h := Hfun_ofReal hγ j (k := 1) (by norm_num)
  rw [Complex.ofReal_one] at h
  have hG : Complex.Gamma (1 / 2) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.Gamma_ofReal, Real.Gamma_one_half_eq]
  have e1 : Complex.Gamma ((γ : ℂ) + 3 / 2 + (j : ℂ)) =
      ((Real.Gamma (γ + 3 / 2 + (j : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; ring_nf
  have e2 : Complex.Gamma ((γ : ℂ) + 2 + (j : ℂ)) =
      ((Real.Gamma (γ + 2 + (j : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; ring_nf
  have hH := Hfun_one hγ j
  have hR : (Hreal γ j 1 : ℂ) = ((Real.sqrt Real.pi * Real.Gamma (γ + 3 / 2 + (j : ℝ)) /
      Real.Gamma (γ + 2 + (j : ℝ)) : ℝ) : ℂ) := by
    rw [← h, hH, hG, e1, e2]
    push_cast
    rfl
  exact Complex.ofReal_injective hR

/-! ### Positivity and monotonicity (proof of Lemma 1) -/

theorem Hreal_nonneg {γ : ℝ} (j : ℕ) {k : ℝ} (hk : k ≤ 1) : 0 ≤ Hreal γ j k := by
  unfold Hreal
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t ht
  obtain ⟨h0, h1⟩ := ht
  have hb : 0 ≤ 1 - k * t := by nlinarith
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg h0 _) (Real.rpow_nonneg (by linarith) _))
    (Real.rpow_nonneg hb _)

/-- `H_j` does not increase with `j`. -/
theorem Hreal_succ_le {γ : ℝ} (hγ : -1 < γ) (j : ℕ) {k : ℝ} (hk : k ≤ 1) :
    Hreal γ (j + 1) k ≤ Hreal γ j k := by
  unfold Hreal
  apply intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_Hintegrand hγ (j + 1) hk) (intervalIntegrable_Hintegrand hγ j hk)
  intro t ht
  obtain ⟨h0, h1⟩ := ht
  have hA : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg h0 _
  have hC : 0 ≤ (1 - k * t) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by nlinarith) _
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hP : (1 - t) ^ (γ + 1 + ((j + 1 : ℕ) : ℝ)) ≤ (1 - t) ^ (γ + 1 + (j : ℝ)) := by
    push_cast
    exact Real.rpow_le_rpow_of_exponent_ge' (by linarith) (by linarith) (by linarith) (by linarith)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP hA) hC

theorem Hreal_antitone {γ : ℝ} (hγ : -1 < γ) {k : ℝ} (hk : k ≤ 1) :
    Antitone (fun j => Hreal γ j k) :=
  antitone_nat_of_succ_le (fun j => Hreal_succ_le hγ j hk)

/-- `H_j` is nondecreasing in `k ≤ 1`. -/
theorem Hreal_mono_k {γ : ℝ} (hγ : -1 < γ) (j : ℕ) {k k' : ℝ} (hkk : k ≤ k') (hk' : k' ≤ 1) :
    Hreal γ j k ≤ Hreal γ j k' := by
  unfold Hreal
  have hae : ∀ᵐ t : ℝ ∂volume, t ≠ 0 ∧ t ≠ 1 :=
    (by rw [ae_iff]; simp : ∀ᵐ t : ℝ ∂volume, t ≠ 0).and (by rw [ae_iff]; simp : ∀ᵐ t : ℝ ∂volume, t ≠ 1)
  refine intervalIntegral.integral_mono_ae_restrict zero_le_one
    (intervalIntegrable_Hintegrand hγ j (le_trans hkk hk')) (intervalIntegrable_Hintegrand hγ j hk') ?_
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Icc] with t ht1 ht2
  obtain ⟨h0, h1⟩ := ht2
  have hpos : 0 < t := lt_of_le_of_ne h0 (Ne.symm ht1.1)
  have hlt : t < 1 := lt_of_le_of_ne h1 ht1.2
  have hpos1 : 0 < 1 - k' * t := by nlinarith
  have hC : (1 - k * t) ^ (-(1 / 2 : ℝ)) ≤ (1 - k' * t) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hpos1 (by nlinarith) (by norm_num)
  have hA : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg h0 _
  have hB : 0 ≤ (1 - t) ^ (γ + 1 + (j : ℝ)) := Real.rpow_nonneg (by linarith) _
  show t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (γ + 1 + (j : ℝ)) * (1 - k * t) ^ (-(1 / 2 : ℝ)) ≤
    t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (γ + 1 + (j : ℝ)) * (1 - k' * t) ^ (-(1 / 2 : ℝ))
  exact mul_le_mul_of_nonneg_left hC (mul_nonneg hA hB)

theorem Greal_nonneg (γ : ℝ) (j : ℕ) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    0 ≤ Greal γ j κ := by
  unfold Greal
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg zero_le_one fun t ht => ?_)
  obtain ⟨h0, h1⟩ := ht
  have hb : 0 ≤ 1 - κ * t := by nlinarith
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg h0 _) (Real.rpow_nonneg (by linarith) _))
    (Real.rpow_nonneg hb _)

/-- `G_j(κ) ≤ 1` for `0 ≤ κ ≤ 1`. -/
theorem Greal_le_one {γ : ℝ} (hγ : -1 < γ) (j : ℕ) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    Greal γ j κ ≤ 1 := by
  have hI : (∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
      (1 - κ * t) ^ (γ + 1 + (j : ℝ))) ≤ Real.pi := by
    rw [← integral_beta_half]
    apply intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_Gintegrand hγ j hκ0 hκ1)
      intervalIntegrable_beta_half
    intro t ht
    obtain ⟨h0, h1⟩ := ht
    have hA : 0 ≤ t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg h0 _) (Real.rpow_nonneg (by linarith) _)
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hC : (1 - κ * t) ^ (γ + 1 + (j : ℝ)) ≤ 1 :=
      Real.rpow_le_one (by nlinarith) (by nlinarith) (by linarith)
    exact mul_le_of_le_one_right hA hC
  unfold Greal
  calc _ ≤ Real.pi⁻¹ * Real.pi := mul_le_mul_of_nonneg_left hI (by positivity)
    _ = 1 := inv_mul_cancel₀ Real.pi_pos.ne'

theorem Greal_succ_le {γ : ℝ} (hγ : -1 < γ) (j : ℕ) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    Greal γ (j + 1) κ ≤ Greal γ j κ := by
  unfold Greal
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_Gintegrand hγ (j + 1) hκ0 hκ1) (intervalIntegrable_Gintegrand hγ j hκ0 hκ1)
  intro t ht
  obtain ⟨h0, h1⟩ := ht
  have hA : 0 ≤ t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg h0 _) (Real.rpow_nonneg (by linarith) _)
  have hb0 : 0 ≤ 1 - κ * t := by nlinarith
  have hb1 : 1 - κ * t ≤ 1 := by nlinarith
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hP : (1 - κ * t) ^ (γ + 1 + ((j + 1 : ℕ) : ℝ)) ≤ (1 - κ * t) ^ (γ + 1 + (j : ℝ)) := by
    push_cast
    exact Real.rpow_le_rpow_of_exponent_ge' hb0 hb1 (by linarith) (by linarith)
  exact mul_le_mul_of_nonneg_left hP hA

theorem Greal_antitone {γ : ℝ} (hγ : -1 < γ) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    Antitone (fun j => Greal γ j κ) :=
  antitone_nat_of_succ_le (fun j => Greal_succ_le hγ j hκ0 hκ1)

/-! ### Endpoint monotonicity in `z` -/

/-- `x = 1 - (z - p)²` decreases with `z ≥ p`. -/
theorem xVar_anti {p z₁ z₂ : ℝ} (h₁ : p ≤ z₁) (h₁₂ : z₁ ≤ z₂) : xVar z₂ p ≤ xVar z₁ p := by
  unfold xVar
  nlinarith [mul_nonneg (sub_nonneg.2 h₁₂) (by linarith : (0 : ℝ) ≤ z₁ + z₂ - 2 * p)]

/-- `k = x / (4zp)` decreases with `z` on `p < z < 1 + p`. -/
theorem kVar_anti {p z₁ z₂ : ℝ} (hp : 0 < p) (h₁ : p < z₁) (h₁₂ : z₁ ≤ z₂) (h₂ : z₂ < 1 + p) :
    kVar z₂ p ≤ kVar z₁ p := by
  have hx2 : 0 < xVar z₂ p := by
    unfold xVar
    have a : 0 < z₂ - p := by linarith
    have b : z₂ - p < 1 := by linarith
    nlinarith [mul_pos a (sub_pos.2 b)]
  have hx12 : xVar z₂ p ≤ xVar z₁ p := xVar_anti h₁.le h₁₂
  have hz1 : 0 < z₁ := by linarith
  have hz2 : 0 < z₂ := by linarith
  have hden1 : 0 < 4 * z₁ * p := mul_pos (mul_pos (by norm_num) hz1) hp
  have hden12 : 4 * z₁ * p ≤ 4 * z₂ * p := by nlinarith
  unfold kVar
  calc xVar z₂ p / (4 * z₂ * p) ≤ xVar z₂ p / (4 * z₁ * p) :=
        div_le_div_of_nonneg_left hx2.le hden1 hden12
    _ ≤ xVar z₁ p / (4 * z₁ * p) := div_le_div_of_nonneg_right hx12 hden1.le

theorem xVar_pos {p z : ℝ} (h₁ : p < z) (h₂ : z < 1 + p) : 0 < xVar z p := by
  unfold xVar
  have a : 0 < z - p := by linarith
  have b : z - p < 1 := by linarith
  nlinarith [mul_pos a (sub_pos.2 b)]

theorem xVar_lt_one {p z : ℝ} (h₁ : p < z) : xVar z p < 1 := by
  unfold xVar
  have : 0 < (z - p) ^ 2 := pow_pos (sub_pos.2 h₁) 2
  linarith

theorem abs_zetaCoeff_succ {p z : ℝ} (hx : 0 ≤ xVar z p) (j : ℕ) :
    |zetaCoeff z p (j + 1)| = |z ^ 2 - p ^ 2| * xVar z p ^ (j + 1) := by
  show |(p ^ 2 - z ^ 2) * xVar z p ^ (j + 1)| = _
  rw [abs_mul, abs_of_nonneg (pow_nonneg hx _), abs_sub_comm]

/-! ### The series `P_γ` and its partial sums -/

/-- Limb prefactor `Π = -x^{γ+1} √k / (2(γ+1))`. -/
def PiLimb (γ z p : ℝ) : ℝ :=
  -(xVar z p ^ (γ + 1) * Real.sqrt (kVar z p)) / (2 * (γ + 1))

/-- Interior prefactor `Π = -x^{γ+1} / (2(γ+1))`. -/
def PiInt (γ z p : ℝ) : ℝ := -(xVar z p ^ (γ + 1)) / (2 * (γ + 1))

/-- `P_γ = Π ∑_j c_j H_j(k)` across the limb (Eq. `eq:ingress`). -/
def PlimbSeries (γ z p : ℝ) : ℝ :=
  PiLimb γ z p * ∑' j, zetaCoeff z p j * Hreal γ j (kVar z p)

/-- `P_{γ,J}` across the limb. -/
def PlimbTrunc (γ z p : ℝ) (J : ℕ) : ℝ :=
  PiLimb γ z p * ∑ j ∈ range (J + 1), zetaCoeff z p j * Hreal γ j (kVar z p)

/-- `P_γ = Π ∑_j c_j π G_j(κ)` inside the disk (Eq. `eq:interiorhyp`). -/
def PintSeries (γ z p : ℝ) : ℝ :=
  PiInt γ z p * ∑' j, zetaCoeff z p j * (Real.pi * Greal γ j (kappaVar z p))

/-- `P_{γ,J}` inside the disk. -/
def PintTrunc (γ z p : ℝ) (J : ℕ) : ℝ :=
  PiInt γ z p * ∑ j ∈ range (J + 1), zetaCoeff z p j * (Real.pi * Greal γ j (kappaVar z p))

/-- `E^{(j)}_γ` across the limb (Eq. `eq:Ej`), with `x̄`, `Q̄`, `k̄` the piece-endpoint values. -/
def EjLimb (γ xbar Qbar kbar : ℝ) (J : ℕ) : ℝ :=
  xbar ^ (γ + 1) * Qbar * xbar ^ (J + 1) / (2 * (γ + 1) * (1 - xbar)) *
    (Real.sqrt kbar * Hreal γ (J + 1) kbar)

/-- `E^{(j)}_γ` inside the disk (Eq. `eq:Ej`). -/
def EjInt (γ xbar Qbar : ℝ) (J : ℕ) : ℝ :=
  xbar ^ (γ + 1) * Qbar * xbar ^ (J + 1) / (2 * (γ + 1) * (1 - xbar)) * Real.pi

/-! ### Lemma 1 -/

/-- Generic geometric tail: if `|c_j| ≤ Q x^j` for `j ≥ 1` and `F` is nonnegative and antitone,
then `∑ c_j F_j` converges and its remainder after `j = J` is at most
`Q F_{J+1} x^{J+1} / (1 - x)`. -/
theorem abs_tsum_sub_partial_le {c F : ℕ → ℝ} {Q x : ℝ} (J : ℕ) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hc : ∀ j, 1 ≤ j → |c j| ≤ Q * x ^ j) (hF0 : ∀ j, 0 ≤ F j) (hF : Antitone F) :
    Summable (fun j => c j * F j) ∧
      |∑' j, c j * F j - ∑ j ∈ range (J + 1), c j * F j| ≤
        Q * F (J + 1) * x ^ (J + 1) / (1 - x) := by
  have hQ : ∀ j, 1 ≤ j → |c j| ≤ |Q| * x ^ j := fun j hj =>
    (hc j hj).trans (mul_le_mul_of_nonneg_right (le_abs_self Q) (pow_nonneg hx0 j))
  have hsum : Summable (fun j => c j * F j) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hx0 hx1).mul_left (|Q| * F 0 * x)) ?_
    intro n
    have hn : 1 ≤ n + 1 := Nat.le_add_left 1 n
    show ‖c (n + 1) * F (n + 1)‖ ≤ |Q| * F 0 * x * x ^ n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF0 _)]
    calc |c (n + 1)| * F (n + 1) ≤ (|Q| * x ^ (n + 1)) * F 0 :=
          mul_le_mul (hQ _ hn) (hF (Nat.zero_le _)) (hF0 _) (mul_nonneg (abs_nonneg Q) (pow_nonneg hx0 _))
      _ = |Q| * F 0 * x * x ^ n := by ring
  refine ⟨hsum, ?_⟩
  have hsplit : ∑' i, c i * F i - ∑ j ∈ range (J + 1), c j * F j =
      ∑' i, c (i + (J + 1)) * F (i + (J + 1)) := by
    rw [← hsum.sum_add_tsum_nat_add (J + 1)]
    ring
  rw [hsplit]
  have hgeo : HasSum (fun i : ℕ => |Q| * F (J + 1) * x ^ (J + 1) * x ^ i)
      (|Q| * F (J + 1) * x ^ (J + 1) * (1 - x)⁻¹) :=
    (hasSum_geometric_of_lt_one hx0 hx1).mul_left _
  have hbound : ‖∑' i, c (i + (J + 1)) * F (i + (J + 1))‖ ≤
      |Q| * F (J + 1) * x ^ (J + 1) * (1 - x)⁻¹ := by
    refine tsum_of_norm_bounded hgeo (fun i => ?_)
    have hm : 1 ≤ i + (J + 1) := by omega
    have hFm : F (i + (J + 1)) ≤ F (J + 1) := hF (Nat.le_add_left _ _)
    have hx : x ^ (i + (J + 1)) = x ^ (J + 1) * x ^ i := by rw [add_comm, pow_add]
    show ‖c (i + (J + 1)) * F (i + (J + 1))‖ ≤ |Q| * F (J + 1) * x ^ (J + 1) * x ^ i
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF0 _)]
    calc |c (i + (J + 1))| * F (i + (J + 1)) ≤ (|Q| * x ^ (i + (J + 1))) * F (J + 1) :=
          mul_le_mul (hQ _ hm) hFm (hF0 _) (mul_nonneg (abs_nonneg Q) (pow_nonneg hx0 _))
      _ = |Q| * F (J + 1) * x ^ (J + 1) * x ^ i := by rw [hx]; ring
  rw [Real.norm_eq_abs] at hbound
  by_cases hQ0 : 0 ≤ Q
  · rw [abs_of_nonneg hQ0] at hbound
    rw [div_eq_mul_inv]
    exact hbound
  · have hQneg : Q < 0 := not_le.mp hQ0
    have hx : x = 0 := by
      rcases eq_or_lt_of_le hx0 with h | h
      · exact h.symm
      · exfalso
        have h1 := hc 1 le_rfl
        have h2 := abs_nonneg (c 1)
        rw [pow_one] at h1
        have := mul_neg_of_neg_of_pos hQneg h
        linarith
    subst hx
    rw [abs_of_neg hQneg] at hbound
    simpa using hbound

/-- The `j`-series across the limb converges. -/
theorem summable_limb {γ p z : ℝ} (hγ : -1 < γ) (hp : 0 < p) (hz : p < z) (hz1 : z ≤ 1 + p)
    (hk1 : kVar z p ≤ 1) :
    Summable (fun j => zetaCoeff z p j * Hreal γ j (kVar z p)) := by
  have hx0 : 0 ≤ xVar z p := by unfold xVar; nlinarith
  have hx1 : xVar z p < 1 := xVar_lt_one hz
  refine (abs_tsum_sub_partial_le (c := zetaCoeff z p) (F := fun j => Hreal γ j (kVar z p))
    (Q := |z ^ 2 - p ^ 2|) (x := xVar z p) 0 hx0 hx1 ?_ ?_ ?_).1
  · intro j hj
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rw [abs_zetaCoeff_succ hx0 m]
  · intro j
    exact Hreal_nonneg j hk1
  · intro a b hab
    exact Hreal_antitone hγ hk1 hab

/-- The `j`-series inside the disk converges. -/
theorem summable_int {γ p z : ℝ} (hγ : -1 < γ) (hp : 0 < p) (hz : p < z) (hz1 : z ≤ 1 + p)
    (hκ1 : kappaVar z p ≤ 1) :
    Summable (fun j => zetaCoeff z p j * (Real.pi * Greal γ j (kappaVar z p))) := by
  have hx0 : 0 ≤ xVar z p := by unfold xVar; nlinarith
  have hx1 : xVar z p < 1 := xVar_lt_one hz
  have hκ0 : 0 ≤ kappaVar z p := by
    unfold kappaVar
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hp.le) hx0
  refine (abs_tsum_sub_partial_le (c := zetaCoeff z p)
    (F := fun j => Real.pi * Greal γ j (kappaVar z p))
    (Q := |z ^ 2 - p ^ 2|) (x := xVar z p) 0 hx0 hx1 ?_ ?_ ?_).1
  · intro j hj
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rw [abs_zetaCoeff_succ hx0 m]
  · intro j
    exact mul_nonneg Real.pi_pos.le (Greal_nonneg γ j hκ0 hκ1)
  · intro a b hab
    exact mul_le_mul_of_nonneg_left (Greal_antitone hγ hκ0 hκ1 hab) Real.pi_pos.le

/-- **Supplement Lemma 1 (limb).** On a piece `z₋ ≤ z ≤ z₊` with `p < z₋` and `k ≤ k̄ ≤ 1`,
`|P_γ - P_{γ,J}| ≤ E^{(j)}_γ` with `x̄ = 1 - (z₋ - p)²`, `Q̄ = z₊² - p²`.
At first contact `z = 1 + p` both sides of the difference vanish (`x = 0`). -/
theorem jRem_limb {γ p z zm zp kbar : ℝ} (J : ℕ) (hγ : -1 < γ) (hp : 0 < p) (hzm : p < zm)
    (hzm_le : zm ≤ z) (hz_le : z ≤ zp) (hz1 : z ≤ 1 + p) (hk : kVar z p ≤ kbar)
    (hkbar : kbar ≤ 1) :
    |PlimbSeries γ z p - PlimbTrunc γ z p J| ≤ EjLimb γ (xVar zm p) (zp ^ 2 - p ^ 2) kbar J := by
  have hz : p < z := lt_of_lt_of_le hzm hzm_le
  have hx0 : 0 ≤ xVar z p := by unfold xVar; nlinarith
  have hx1 : xVar z p < 1 := xVar_lt_one hz
  have hxbar0 : 0 ≤ xVar zm p := by unfold xVar; nlinarith
  have hxbar1 : xVar zm p < 1 := xVar_lt_one hzm
  have hxle : xVar z p ≤ xVar zm p := xVar_anti hzm.le hzm_le
  have hk1 : kVar z p ≤ 1 := le_trans hk hkbar
  have hk0 : 0 ≤ kVar z p := div_nonneg hx0 (by nlinarith)
  have hQ0 : 0 ≤ zp ^ 2 - p ^ 2 := by nlinarith
  have hc : ∀ j, 1 ≤ j → |zetaCoeff z p j| ≤ (zp ^ 2 - p ^ 2) * xVar z p ^ j := by
    intro j hj
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rw [abs_zetaCoeff_succ hx0 m]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx0 _)
    have hzp2 : z ^ 2 ≤ zp ^ 2 := by nlinarith
    have hp2 : p ^ 2 < z ^ 2 := by nlinarith
    exact abs_le.2 ⟨by nlinarith, by linarith⟩
  have htail := (abs_tsum_sub_partial_le (c := zetaCoeff z p)
    (F := fun j => Hreal γ j (kVar z p)) (Q := zp ^ 2 - p ^ 2) (x := xVar z p) J hx0 hx1 hc
    (fun j => Hreal_nonneg j hk1) (Hreal_antitone hγ hk1)).2
  beta_reduce at htail
  have hdiff : PlimbSeries γ z p - PlimbTrunc γ z p J = PiLimb γ z p *
      (∑' j, zetaCoeff z p j * Hreal γ j (kVar z p) -
        ∑ j ∈ range (J + 1), zetaCoeff z p j * Hreal γ j (kVar z p)) := by
    unfold PlimbSeries PlimbTrunc; ring
  have hPi : |PiLimb γ z p| = xVar z p ^ (γ + 1) * Real.sqrt (kVar z p) / (2 * (γ + 1)) := by
    unfold PiLimb
    rw [abs_div, abs_neg, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx0 _) (Real.sqrt_nonneg _)),
      abs_of_pos (by linarith : (0 : ℝ) < 2 * (γ + 1))]
  rw [hdiff, abs_mul, hPi]
  unfold EjLimb
  set T := ∑' j, zetaCoeff z p j * Hreal γ j (kVar z p) -
    ∑ j ∈ range (J + 1), zetaCoeff z p j * Hreal γ j (kVar z p) with hT
  have hA0 : 0 ≤ xVar z p ^ (γ + 1) * Real.sqrt (kVar z p) / (2 * (γ + 1)) :=
    div_nonneg (mul_nonneg (Real.rpow_nonneg hx0 _) (Real.sqrt_nonneg _)) (by linarith)
  have h1 := mul_le_mul_of_nonneg_left htail hA0
  refine h1.trans ?_
  have hpref : (0 : ℝ) ≤ 1 / (2 * (γ + 1)) := by
    apply div_nonneg zero_le_one; linarith
  have ha : xVar z p ^ (γ + 1) ≤ xVar zm p ^ (γ + 1) :=
    Real.rpow_le_rpow hx0 hxle (by linarith)
  have hb : Real.sqrt (kVar z p) ≤ Real.sqrt kbar := Real.sqrt_le_sqrt hk
  have hc' : Hreal γ (J + 1) (kVar z p) ≤ Hreal γ (J + 1) kbar := Hreal_mono_k hγ (J + 1) hk hkbar
  have hc0 : 0 ≤ Hreal γ (J + 1) (kVar z p) := Hreal_nonneg (J + 1) hk1
  have hd : xVar z p ^ (J + 1) / (1 - xVar z p) ≤ xVar zm p ^ (J + 1) / (1 - xVar zm p) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hpow : xVar z p ^ (J + 1) ≤ xVar zm p ^ (J + 1) := pow_le_pow_left₀ hx0 hxle _
    have h2 : xVar zm p ^ (J + 1) * (1 - xVar zm p) ≤ xVar zm p ^ (J + 1) * (1 - xVar z p) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hxbar0 _)
    have h3 : xVar z p ^ (J + 1) * (1 - xVar zm p) ≤ xVar zm p ^ (J + 1) * (1 - xVar zm p) :=
      mul_le_mul_of_nonneg_right hpow (by linarith)
    linarith
  have hd0 : 0 ≤ xVar z p ^ (J + 1) / (1 - xVar z p) :=
    div_nonneg (pow_nonneg hx0 _) (by linarith)
  have hdb0 : 0 ≤ xVar zm p ^ (J + 1) / (1 - xVar zm p) :=
    div_nonneg (pow_nonneg hxbar0 _) (by linarith)
  have hsqb0 : 0 ≤ Real.sqrt kbar := Real.sqrt_nonneg _
  have hHb0 : 0 ≤ Hreal γ (J + 1) kbar := le_trans hc0 hc'
  have hxb0 : 0 ≤ xVar zm p ^ (γ + 1) := Real.rpow_nonneg hxbar0 _
  have hsq0 : 0 ≤ Real.sqrt (kVar z p) := Real.sqrt_nonneg _
  have key : 1 / (2 * (γ + 1)) * xVar z p ^ (γ + 1) * Real.sqrt (kVar z p) * (zp ^ 2 - p ^ 2) *
      Hreal γ (J + 1) (kVar z p) * (xVar z p ^ (J + 1) / (1 - xVar z p)) ≤
      1 / (2 * (γ + 1)) * xVar zm p ^ (γ + 1) * Real.sqrt kbar * (zp ^ 2 - p ^ 2) *
      Hreal γ (J + 1) kbar * (xVar zm p ^ (J + 1) / (1 - xVar zm p)) := by
    have s1 : 1 / (2 * (γ + 1)) * xVar z p ^ (γ + 1) ≤ 1 / (2 * (γ + 1)) * xVar zm p ^ (γ + 1) :=
      mul_le_mul_of_nonneg_left ha hpref
    have s2 : 1 / (2 * (γ + 1)) * xVar z p ^ (γ + 1) * Real.sqrt (kVar z p) ≤
        1 / (2 * (γ + 1)) * xVar zm p ^ (γ + 1) * Real.sqrt kbar :=
      mul_le_mul s1 hb hsq0 (mul_nonneg hpref hxb0)
    have s3 : 1 / (2 * (γ + 1)) * xVar z p ^ (γ + 1) * Real.sqrt (kVar z p) * (zp ^ 2 - p ^ 2) ≤
        1 / (2 * (γ + 1)) * xVar zm p ^ (γ + 1) * Real.sqrt kbar * (zp ^ 2 - p ^ 2) :=
      mul_le_mul_of_nonneg_right s2 hQ0
    have s4 : 1 / (2 * (γ + 1)) * xVar z p ^ (γ + 1) * Real.sqrt (kVar z p) * (zp ^ 2 - p ^ 2) *
        Hreal γ (J + 1) (kVar z p) ≤
        1 / (2 * (γ + 1)) * xVar zm p ^ (γ + 1) * Real.sqrt kbar * (zp ^ 2 - p ^ 2) *
          Hreal γ (J + 1) kbar :=
      mul_le_mul s3 hc' hc0 (mul_nonneg (mul_nonneg (mul_nonneg hpref hxb0) hsqb0) hQ0)
    exact mul_le_mul s4 hd hd0 (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hpref hxb0) hsqb0)
      hQ0) hHb0)
  have e1 : xVar z p ^ (γ + 1) * Real.sqrt (kVar z p) / (2 * (γ + 1)) *
      (((zp ^ 2 - p ^ 2) * Hreal γ (J + 1) (kVar z p)) * xVar z p ^ (J + 1) / (1 - xVar z p)) =
      1 / (2 * (γ + 1)) * xVar z p ^ (γ + 1) * Real.sqrt (kVar z p) * (zp ^ 2 - p ^ 2) *
      Hreal γ (J + 1) (kVar z p) * (xVar z p ^ (J + 1) / (1 - xVar z p)) := by
    ring
  have hu : (2 * (γ + 1)) ≠ 0 := (by linarith : (0 : ℝ) < 2 * (γ + 1)).ne'
  have hv : (1 - xVar zm p) ≠ 0 := (by linarith : (0 : ℝ) < 1 - xVar zm p).ne'
  have e2 : xVar zm p ^ (γ + 1) * (zp ^ 2 - p ^ 2) * xVar zm p ^ (J + 1) /
      (2 * (γ + 1) * (1 - xVar zm p)) * (Real.sqrt kbar * Hreal γ (J + 1) kbar) =
      1 / (2 * (γ + 1)) * xVar zm p ^ (γ + 1) * Real.sqrt kbar * (zp ^ 2 - p ^ 2) *
      Hreal γ (J + 1) kbar * (xVar zm p ^ (J + 1) / (1 - xVar zm p)) := by
    field_simp
  rw [e1, e2]
  exact key

/-- **Supplement Lemma 1 (inside the disk).** -/
theorem jRem_int {γ p z zm zp : ℝ} (J : ℕ) (hγ : -1 < γ) (hp : 0 < p) (hzm : p < zm)
    (hzm_le : zm ≤ z) (hz_le : z ≤ zp) (hz1 : z ≤ 1 + p) (hκ1 : kappaVar z p ≤ 1) :
    |PintSeries γ z p - PintTrunc γ z p J| ≤ EjInt γ (xVar zm p) (zp ^ 2 - p ^ 2) J := by
  have hz : p < z := lt_of_lt_of_le hzm hzm_le
  have hx0 : 0 ≤ xVar z p := by unfold xVar; nlinarith
  have hx1 : xVar z p < 1 := xVar_lt_one hz
  have hxbar0 : 0 ≤ xVar zm p := by unfold xVar; nlinarith
  have hxbar1 : xVar zm p < 1 := xVar_lt_one hzm
  have hxle : xVar z p ≤ xVar zm p := xVar_anti hzm.le hzm_le
  have hκ0 : 0 ≤ kappaVar z p := by
    unfold kappaVar
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hp.le) hx0
  have hQ0 : 0 ≤ zp ^ 2 - p ^ 2 := by nlinarith
  have hc : ∀ j, 1 ≤ j → |zetaCoeff z p j| ≤ (zp ^ 2 - p ^ 2) * xVar z p ^ j := by
    intro j hj
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rw [abs_zetaCoeff_succ hx0 m]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx0 _)
    have hzp2 : z ^ 2 ≤ zp ^ 2 := by nlinarith
    have hp2 : p ^ 2 < z ^ 2 := by nlinarith
    exact abs_le.2 ⟨by nlinarith, by linarith⟩
  have hF0 : ∀ j, 0 ≤ Real.pi * Greal γ j (kappaVar z p) := fun j =>
    mul_nonneg Real.pi_pos.le (Greal_nonneg γ j hκ0 hκ1)
  have hF : Antitone (fun j => Real.pi * Greal γ j (kappaVar z p)) := fun a b hab =>
    mul_le_mul_of_nonneg_left (Greal_antitone hγ hκ0 hκ1 hab) Real.pi_pos.le
  have htail := (abs_tsum_sub_partial_le (c := zetaCoeff z p)
    (F := fun j => Real.pi * Greal γ j (kappaVar z p)) (Q := zp ^ 2 - p ^ 2) (x := xVar z p) J
    hx0 hx1 hc hF0 hF).2
  beta_reduce at htail
  have hFJ : Real.pi * Greal γ (J + 1) (kappaVar z p) ≤ Real.pi :=
    mul_le_of_le_one_right Real.pi_pos.le (Greal_le_one hγ (J + 1) hκ0 hκ1)
  have hFJ0 : 0 ≤ Real.pi * Greal γ (J + 1) (kappaVar z p) := hF0 (J + 1)
  have hdiff : PintSeries γ z p - PintTrunc γ z p J = PiInt γ z p *
      (∑' j, zetaCoeff z p j * (Real.pi * Greal γ j (kappaVar z p)) -
        ∑ j ∈ range (J + 1), zetaCoeff z p j * (Real.pi * Greal γ j (kappaVar z p))) := by
    unfold PintSeries PintTrunc; ring
  have hPi : |PiInt γ z p| = xVar z p ^ (γ + 1) / (2 * (γ + 1)) := by
    unfold PiInt
    rw [abs_div, abs_neg, abs_of_nonneg (Real.rpow_nonneg hx0 _),
      abs_of_pos (by linarith : (0 : ℝ) < 2 * (γ + 1))]
  rw [hdiff, abs_mul, hPi]
  unfold EjInt
  have hA0 : 0 ≤ xVar z p ^ (γ + 1) / (2 * (γ + 1)) :=
    div_nonneg (Real.rpow_nonneg hx0 _) (by linarith)
  refine (mul_le_mul_of_nonneg_left htail hA0).trans ?_
  have hu : (2 * (γ + 1)) ≠ 0 := (by linarith : (0 : ℝ) < 2 * (γ + 1)).ne'
  have hv : (1 - xVar zm p) ≠ 0 := (by linarith : (0 : ℝ) < 1 - xVar zm p).ne'
  have hv' : (1 - xVar z p) ≠ 0 := (by linarith : (0 : ℝ) < 1 - xVar z p).ne'
  have hpref : (0 : ℝ) ≤ 1 / (2 * (γ + 1)) := by
    apply div_nonneg zero_le_one; linarith
  have ha : xVar z p ^ (γ + 1) ≤ xVar zm p ^ (γ + 1) :=
    Real.rpow_le_rpow hx0 hxle (by linarith)
  have hxb0 : 0 ≤ xVar zm p ^ (γ + 1) := Real.rpow_nonneg hxbar0 _
  have hd : xVar z p ^ (J + 1) / (1 - xVar z p) ≤ xVar zm p ^ (J + 1) / (1 - xVar zm p) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hpow : xVar z p ^ (J + 1) ≤ xVar zm p ^ (J + 1) := pow_le_pow_left₀ hx0 hxle _
    have h2 : xVar zm p ^ (J + 1) * (1 - xVar zm p) ≤ xVar zm p ^ (J + 1) * (1 - xVar z p) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hxbar0 _)
    have h3 : xVar z p ^ (J + 1) * (1 - xVar zm p) ≤ xVar zm p ^ (J + 1) * (1 - xVar zm p) :=
      mul_le_mul_of_nonneg_right hpow (by linarith)
    linarith
  have hd0 : 0 ≤ xVar z p ^ (J + 1) / (1 - xVar z p) :=
    div_nonneg (pow_nonneg hx0 _) (by linarith)
  have hdb0 : 0 ≤ xVar zm p ^ (J + 1) / (1 - xVar zm p) :=
    div_nonneg (pow_nonneg hxbar0 _) (by linarith)
  have hs1 : 0 ≤ Real.pi := Real.pi_pos.le
  have key : 1 / (2 * (γ + 1)) * xVar z p ^ (γ + 1) * (zp ^ 2 - p ^ 2) *
      (Real.pi * Greal γ (J + 1) (kappaVar z p)) * (xVar z p ^ (J + 1) / (1 - xVar z p)) ≤
      1 / (2 * (γ + 1)) * xVar zm p ^ (γ + 1) * (zp ^ 2 - p ^ 2) * Real.pi *
        (xVar zm p ^ (J + 1) / (1 - xVar zm p)) := by
    have s1 : 1 / (2 * (γ + 1)) * xVar z p ^ (γ + 1) ≤
        1 / (2 * (γ + 1)) * xVar zm p ^ (γ + 1) := mul_le_mul_of_nonneg_left ha hpref
    have s2 : 1 / (2 * (γ + 1)) * xVar z p ^ (γ + 1) * (zp ^ 2 - p ^ 2) ≤
        1 / (2 * (γ + 1)) * xVar zm p ^ (γ + 1) * (zp ^ 2 - p ^ 2) :=
      mul_le_mul_of_nonneg_right s1 hQ0
    have s3 : 1 / (2 * (γ + 1)) * xVar z p ^ (γ + 1) * (zp ^ 2 - p ^ 2) *
        (Real.pi * Greal γ (J + 1) (kappaVar z p)) ≤
        1 / (2 * (γ + 1)) * xVar zm p ^ (γ + 1) * (zp ^ 2 - p ^ 2) * Real.pi :=
      mul_le_mul s2 hFJ hFJ0 (mul_nonneg (mul_nonneg hpref hxb0) hQ0)
    exact mul_le_mul s3 hd hd0 (mul_nonneg (mul_nonneg (mul_nonneg hpref hxb0) hQ0) hs1)
  have e1 : xVar z p ^ (γ + 1) / (2 * (γ + 1)) *
      ((zp ^ 2 - p ^ 2) * (Real.pi * Greal γ (J + 1) (kappaVar z p)) * xVar z p ^ (J + 1) /
        (1 - xVar z p)) =
      1 / (2 * (γ + 1)) * xVar z p ^ (γ + 1) * (zp ^ 2 - p ^ 2) *
        (Real.pi * Greal γ (J + 1) (kappaVar z p)) * (xVar z p ^ (J + 1) / (1 - xVar z p)) := by
    field_simp
  have e2 : xVar zm p ^ (γ + 1) * (zp ^ 2 - p ^ 2) * xVar zm p ^ (J + 1) /
      (2 * (γ + 1) * (1 - xVar zm p)) * Real.pi =
      1 / (2 * (γ + 1)) * xVar zm p ^ (γ + 1) * (zp ^ 2 - p ^ 2) * Real.pi *
        (xVar zm p ^ (J + 1) / (1 - xVar zm p)) := by
    field_simp
  rw [e1, e2]
  exact key

/-- Closed form of `E^{(j)}_γ` at `k̄ = 1` (Gauss's sum). -/
theorem EjLimb_one {γ : ℝ} (hγ : -1 < γ) (xbar Qbar : ℝ) (J : ℕ) :
    EjLimb γ xbar Qbar 1 J =
      xbar ^ (γ + 1) * Qbar * xbar ^ (J + 1) / (2 * (γ + 1) * (1 - xbar)) *
        (Real.sqrt Real.pi * Real.Gamma (γ + 3 / 2 + ((J + 1 : ℕ) : ℝ)) /
          Real.Gamma (γ + 2 + ((J + 1 : ℕ) : ℝ))) := by
  unfold EjLimb
  rw [Real.sqrt_one, one_mul, Hreal_one hγ]

end Pizzetti.Contact
