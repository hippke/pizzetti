import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.MellinBarnes
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Barnes.Contour
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Connection formulas for `₂F₁` at unit argument (paper Sect. 6.1, Eq. 514)

Track 4, part 1. We write `y = 1 - z` for the distance from the unit argument and
`ν = c - a - b` for the parameter excess.

* **DLMF 15.8.4** (non-integer `ν`), the paper's Eq. (514):
  `₂F₁(a, b; c; 1 - y) = Γ(c)Γ(ν)/(Γ(c-a)Γ(c-b)) ₂F₁(a, b; 1 - ν; y)
                        + y^ν Γ(c)Γ(-ν)/(Γ(a)Γ(b)) ₂F₁(c - a, c - b; 1 + ν; y)`.
* **DLMF 15.8.10** (integer `ν = m`): a polynomial of degree `m - 1` in `y` plus
  `y^m` times a power series containing `log y` and digamma values.
* **DLMF 15.8.1** (Euler's transformation), needed by `Pizzetti.Limb.Decomposition`.

Both connection formulas are proved (see `plans/track4.md`, Part C) by shifting the line of
the Mellin–Barnes integral `Complex.ordinaryHypergeometric_eq_mellinBarnes_one_sub`
(DLMF 15.6.7, Tau Ceti) to the right across the poles `s = n` of `Γ(-s)` and `s = ν + n` of
`Γ(ν - s)`, using `TauCeti.Contour.integral_vertical_sub_eq_two_pi_mul_sum_residue`.

All statements are over `ℂ` with Mathlib's `ordinaryHypergeometric` (notation `₂F₁`), whose
value outside the unit disk is junk, hence the hypotheses `‖y‖ < 1` and `‖1 - y‖ < 1`
(the "lens"; it contains the real interval `(0, 1)` and forces `0 < y.re`).
-/

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Nat Topology Real

namespace Pizzetti.Limb

/-! ### The Mellin–Barnes integrand of DLMF 15.6.7 in the variable `y = 1 - z` -/

/-- Integrand `Γ(a + s) Γ(b + s) Γ(c - a - b - s) Γ(-s) y^s` of DLMF 15.6.7 with `y = 1 - z`. -/
def mbIntegrand (a b c y s : ℂ) : ℂ :=
  Gamma (a + s) * Gamma (b + s) * Gamma (c - a - b - s) * Gamma (-s) * y ^ s

/-- Coefficient `Γ(c) Γ(ν) / (Γ(c - a) Γ(c - b))` of the regular series in DLMF 15.8.4. -/
def connRegCoeff (a b c : ℂ) : ℂ :=
  Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b))

/-- Coefficient `Γ(c) Γ(-ν) / (Γ(a) Γ(b))` of the singular series in DLMF 15.8.4. -/
def connSingCoeff (a b c : ℂ) : ℂ :=
  Gamma c * Gamma (-(c - a - b)) / (Gamma a * Gamma b)

/-- Regular part `Γ(c)Γ(ν)/(Γ(c-a)Γ(c-b)) ₂F₁(a, b; 1 - ν; y)` of DLMF 15.8.4. -/
def connReg (a b c y : ℂ) : ℂ :=
  connRegCoeff a b c * ordinaryHypergeometric a b (1 - (c - a - b)) y

/-- Singular series `Γ(c)Γ(-ν)/(Γ(a)Γ(b)) ₂F₁(c - a, c - b; 1 + ν; y)` of DLMF 15.8.4
(to be multiplied by `y ^ ν`). -/
def connSing (a b c y : ℂ) : ℂ :=
  connSingCoeff a b c * ordinaryHypergeometric (c - a) (c - b) (1 + (c - a - b)) y

/-! ### Step C1: Mellin–Barnes representation in the variable `y` -/

/-- **C1.** Tau Ceti's DLMF 15.6.7 rewritten with `z = 1 - y`. -/
theorem ordinaryHypergeometric_one_sub_eq_mellinBarnes (a b c : ℂ) {y : ℂ} (hy : ‖1 - y‖ < 1)
    {σ : ℝ} (hσ : σ < 0) (hσc : σ < (c - a - b).re) (haσ : -a.re < σ) (hbσ : -b.re < σ) :
    ordinaryHypergeometric a b c (1 - y) =
      Gamma c * (2 * π * Gamma a * Gamma b * Gamma (c - a) * Gamma (c - b))⁻¹ *
        ∫ t : ℝ, mbIntegrand a b c y (σ + t * I) := by
  have h := Complex.ordinaryHypergeometric_eq_mellinBarnes_one_sub a b c (z := 1 - y) hy hσ hσc
    haσ hbσ
  rw [sub_sub_cancel] at h
  simp only [mbIntegrand]
  exact h

/-! ### Step C2: Gamma and Pochhammer bookkeeping -/

/-- **C2a.** `Γ(a + n) = Γ(a) (a)ₙ` away from the poles. -/
theorem Gamma_add_natCast_eq (a : ℂ) (ha : ∀ k : ℕ, a ≠ -k) (n : ℕ) :
    Gamma (a + n) = Gamma a * (ascPochhammer ℂ n).eval a := by
  have h := Complex.Gamma_add_nat_div_Gamma_eq (n := n) a ha
  rw [div_eq_iff (Complex.Gamma_ne_zero ha)] at h
  rw [h]
  ring

/-- **C2b.** `Γ(ν - n) = Γ(ν) (-1)ⁿ / (1 - ν)ₙ` for non-integer `ν`. -/
theorem Gamma_sub_natCast_eq (ν : ℂ) (hν : ∀ k : ℤ, ν ≠ k) (n : ℕ) :
    Gamma (ν - n) = Gamma ν * (-1) ^ n / (ascPochhammer ℂ n).eval (1 - ν) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hP : (ascPochhammer ℂ n).eval (1 - ν) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨k, _, hk⟩
      apply hν ((k : ℤ) + 1)
      push_cast
      linear_combination -hk
    have hu : ν - ((n + 1 : ℕ) : ℂ) ≠ 0 := by
      intro h
      apply hν ((n + 1 : ℕ) : ℤ)
      push_cast at h ⊢
      linear_combination h
    have h2 : Gamma (ν - n) = (ν - ((n + 1 : ℕ) : ℂ)) * Gamma (ν - ((n + 1 : ℕ) : ℂ)) := by
      have h := Complex.Gamma_add_one (ν - ((n + 1 : ℕ) : ℂ)) hu
      have e : ν - ((n + 1 : ℕ) : ℂ) + 1 = ν - (n : ℂ) := by push_cast; ring
      rw [e] at h
      exact h
    rw [ih] at h2
    have hG : Gamma (ν - ((n + 1 : ℕ) : ℂ)) = Gamma ν * (-1) ^ n / (ascPochhammer ℂ n).eval (1 - ν)
        / (ν - ((n + 1 : ℕ) : ℂ)) := by
      rw [eq_div_iff hu, h2]
      ring
    rw [hG, ascPochhammer_succ_eval, pow_succ]
    have hq' : (1 - ν + (n : ℂ)) = -(ν - ((n + 1 : ℕ) : ℂ)) := by push_cast; ring
    rw [hq']
    field_simp

/-- **C2c.** Non-integer `ν` keeps `1 ± ν` away from the poles of `Γ`, so the two series of
DLMF 15.8.4 have radius of convergence one. -/
theorem one_sub_ne_neg_natCast_of_ne_intCast {ν : ℂ} (hν : ∀ k : ℤ, ν ≠ k) (n : ℕ) :
    1 - ν ≠ -n ∧ 1 + ν ≠ -n := by
  constructor
  · intro h
    apply hν ((n : ℤ) + 1)
    push_cast
    linear_combination -h
  · intro h
    apply hν (-((n : ℤ) + 1))
    push_cast
    linear_combination h

/-! ### Step C3: residues of the Mellin–Barnes integrand -/

/-- A point with positive real part is not a nonpositive integer. -/
private lemma ne_neg_natCast_of_re_pos {x : ℂ} (hx : 0 < x.re) (m : ℕ) : x ≠ -(m : ℂ) := by
  intro h
  have h' := congrArg Complex.re h
  simp at h'
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

/-- `Γ` is analytic at points with positive real part. -/
private lemma analyticAt_Gamma_of_re_pos {x : ℂ} (hx : 0 < x.re) : AnalyticAt ℂ Gamma x :=
  analyticAt_Gamma (ne_neg_natCast_of_re_pos hx)

/-- `w ↦ y ^ w` is analytic on `ℂ` when `y ≠ 0`. -/
private lemma analyticAt_const_cpow_of_ne {y : ℂ} (hy : y ≠ 0) (s : ℂ) :
    AnalyticAt ℂ (fun w : ℂ => y ^ w) s := by
  have e : (fun w : ℂ => y ^ w) = fun w => Complex.exp (Complex.log y * w) :=
    funext fun w => cpow_def_of_ne_zero hy w
  rw [e]
  exact (analyticAt_const.mul analyticAt_id).cexp

private lemma neg_one_pow_mul_self (n : ℕ) : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by
  rw [← mul_pow]
  norm_num

/-- Residue of `s ↦ Γ(-s) G(s)` at a point `n` where `G` is analytic. -/
private lemma residue_gamma_neg_mul {G : ℂ → ℂ} (n : ℕ) (hG : AnalyticAt ℂ G n) :
    TauCeti.Contour.residue (fun s => Gamma (-s) * G s) n = -((-1) ^ n / n !) * G n := by
  have hF : (fun s => Gamma (-s) * G s) = fun s => (fun w => Gamma w * G (-w)) (-1 * s) := by
    funext s
    simp only [neg_one_mul, neg_neg]
  have hA : AnalyticAt ℂ (fun w => G (-w)) (-(n : ℂ)) :=
    hG.comp_of_eq analyticAt_id.neg (neg_neg _)
  have key := Complex.residue_Gamma_mul_neg_nat n hA
  simp only [neg_neg] at key
  rw [hF, TauCeti.Contour.residue_comp_const_mul (fun w => Gamma w * G (-w)) (-1) n,
    show (-1 : ℂ) * n = -(n : ℂ) by ring, key]
  ring

/-- Residue of `s ↦ Γ(ν - s) G(s)` at the point `ν + n`, where `G` is analytic. -/
private lemma residue_gamma_sub_mul {G : ℂ → ℂ} (ν : ℂ) (n : ℕ)
    (hG : AnalyticAt ℂ G (ν + n)) :
    TauCeti.Contour.residue (fun s => Gamma (ν - s) * G s) (ν + n) =
      -((-1) ^ n / n !) * G (ν + n) := by
  have hG' : AnalyticAt ℂ (fun z => G (z + ν)) n :=
    hG.comp_of_eq (analyticAt_id.add analyticAt_const) (add_comm _ _)
  have key : TauCeti.Contour.residue (fun s => Gamma (-s) * G (s + ν)) n =
      -((-1) ^ n / n !) * G (n + ν) :=
    residue_gamma_neg_mul (G := fun z => G (z + ν)) n hG'
  have hH : (fun s => Gamma (ν - s) * G s) =
      fun s => (fun z => Gamma (-z) * G (z + ν)) (s + -ν) := by
    funext s
    show Gamma (ν - s) * G s = Gamma (-(s + -ν)) * G (s + -ν + ν)
    rw [show -(s + -ν) = ν - s by ring, show s + -ν + ν = s by ring]
  rw [hH, TauCeti.Contour.residue_comp_add_const (fun z => Gamma (-z) * G (z + ν)) (-ν) (ν + n),
    show ν + n + -ν = (n : ℂ) by ring, key, add_comm (n : ℂ) ν]

/-- **C3a.** Residue at the simple pole `s = n` of `Γ(-s)`. -/
theorem residue_mbIntegrand_natCast {a b c y : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hν : ∀ k : ℤ, c - a - b ≠ k) (hy : y ≠ 0) (n : ℕ) :
    TauCeti.Contour.residue (mbIntegrand a b c y) n =
      -((-1) ^ n / n !) *
        (Gamma (a + n) * Gamma (b + n) * Gamma (c - a - b - n) * y ^ (n : ℂ)) := by
  have pa : 0 < (a + (n : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have pb : 0 < (b + (n : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h1 : AnalyticAt ℂ (fun s : ℂ => Gamma (a + s)) n :=
    (analyticAt_Gamma_of_re_pos pa).comp_of_eq (analyticAt_const.add analyticAt_id) rfl
  have h2 : AnalyticAt ℂ (fun s : ℂ => Gamma (b + s)) n :=
    (analyticAt_Gamma_of_re_pos pb).comp_of_eq (analyticAt_const.add analyticAt_id) rfl
  have hn : ∀ m : ℕ, c - a - b - (n : ℂ) ≠ -(m : ℂ) := by
    intro m h
    apply hν ((n : ℤ) - m)
    push_cast
    linear_combination h
  have h3 : AnalyticAt ℂ (fun s : ℂ => Gamma (c - a - b - s)) n :=
    (analyticAt_Gamma hn).comp_of_eq (analyticAt_const.sub analyticAt_id) rfl
  have h4 : AnalyticAt ℂ (fun s : ℂ => y ^ s) n := analyticAt_const_cpow_of_ne hy n
  have hA : AnalyticAt ℂ
      (fun s : ℂ => Gamma (a + s) * Gamma (b + s) * Gamma (c - a - b - s) * y ^ s)
      n := ((h1.mul h2).mul h3).mul h4
  have hm : mbIntegrand a b c y =
      fun s => Gamma (-s) * (Gamma (a + s) * Gamma (b + s) * Gamma (c - a - b - s) * y ^ s) := by
    funext s
    simp only [mbIntegrand]
    ring
  rw [hm, residue_gamma_neg_mul n hA]

/-- **C3b.** Residue at the simple pole `s = ν + n` of `Γ(ν - s)`, `ν = c - a - b`. The hypothesis
`0 < Re ν` is needed: otherwise `Γ(a + s)` or `Γ(b + s)` can have a pole at `s = ν + n` (double
pole) and the formula is false, since Lean's `Γ` vanishes at the poles of the right-hand side. -/
theorem residue_mbIntegrand_excess_add_natCast {a b c y : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hνpos : 0 < (c - a - b).re) (hν : ∀ k : ℤ, c - a - b ≠ k) (hy : y ≠ 0) (n : ℕ) :
    TauCeti.Contour.residue (mbIntegrand a b c y) (c - a - b + n) =
      -((-1) ^ n / n !) * (Gamma (c - b + n) * Gamma (c - a + n) * Gamma (-(c - a - b) - n) *
        y ^ (c - a - b + n)) := by
  have pa : 0 < (a + (c - a - b + n)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have pb : 0 < (b + (c - a - b + n)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h1 : AnalyticAt ℂ (fun s : ℂ => Gamma (a + s)) (c - a - b + n) :=
    (analyticAt_Gamma_of_re_pos pa).comp_of_eq (analyticAt_const.add analyticAt_id) rfl
  have h2 : AnalyticAt ℂ (fun s : ℂ => Gamma (b + s)) (c - a - b + n) :=
    (analyticAt_Gamma_of_re_pos pb).comp_of_eq (analyticAt_const.add analyticAt_id) rfl
  have hn : ∀ m : ℕ, -(c - a - b + (n : ℂ)) ≠ -(m : ℂ) := by
    intro m h
    apply hν ((m : ℤ) - n)
    push_cast
    linear_combination -h
  have h3 : AnalyticAt ℂ (fun s : ℂ => Gamma (-s)) (c - a - b + n) :=
    (analyticAt_Gamma hn).comp_of_eq analyticAt_id.neg rfl
  have h4 : AnalyticAt ℂ (fun s : ℂ => y ^ s) (c - a - b + n) :=
    analyticAt_const_cpow_of_ne hy _
  have hA : AnalyticAt ℂ (fun s : ℂ => Gamma (a + s) * Gamma (b + s) * Gamma (-s) * y ^ s)
      (c - a - b + n) := ((h1.mul h2).mul h3).mul h4
  have hm : mbIntegrand a b c y =
      fun s => Gamma (c - a - b - s) * (Gamma (a + s) * Gamma (b + s) * Gamma (-s) * y ^ s) := by
    funext s
    simp only [mbIntegrand]
    ring
  rw [hm, residue_gamma_sub_mul (c - a - b) n hA]
  rw [show a + (c - a - b + n) = c - b + n by ring, show b + (c - a - b + n) = c - a + n by ring,
    show -(c - a - b + (n : ℂ)) = -(c - a - b) - n by ring]

/-- **C3c.** The residues at `s = n` sum to the regular series. -/
theorem hasSum_neg_residue_mbIntegrand_natCast {a b c y : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hν : ∀ k : ℤ, c - a - b ≠ k) (hy0 : y ≠ 0) (hy : ‖y‖ < 1) :
    HasSum (fun n : ℕ => -TauCeti.Contour.residue (mbIntegrand a b c y) n)
      (Gamma a * Gamma b * Gamma (c - a - b) *
        ordinaryHypergeometric a b (1 - (c - a - b)) y) := by
  have ha' : ∀ k : ℕ, a ≠ -(k : ℂ) := ne_neg_natCast_of_re_pos ha
  have hb' : ∀ k : ℕ, b ≠ -(k : ℂ) := ne_neg_natCast_of_re_pos hb
  have h := (TauCeti.hasSum_ordinaryHypergeometric (x := y) a b (1 - (c - a - b)) hy).mul_left
    (Gamma a * Gamma b * Gamma (c - a - b))
  convert h using 1
  funext n
  rw [residue_mbIntegrand_natCast ha hb hν hy0 n, Gamma_add_natCast_eq a ha' n,
    Gamma_add_natCast_eq b hb' n, Gamma_sub_natCast_eq (c - a - b) hν n, cpow_natCast]
  simp only [ordinaryHypergeometricCoefficient, smul_eq_mul]
  linear_combination (Gamma a * Gamma b * Gamma (c - a - b) *
    ((n ! : ℂ)⁻¹ * (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b *
      ((ascPochhammer ℂ n).eval (1 - (c - a - b)))⁻¹) * y ^ n) * neg_one_pow_mul_self n

/-- **C3d.** The residues at `s = ν + n` sum to `y ^ ν` times the singular series. -/
theorem hasSum_neg_residue_mbIntegrand_excess_add_natCast {a b c y : ℂ} (ha : 0 < a.re)
    (hb : 0 < b.re) (hνpos : 0 < (c - a - b).re) (hν : ∀ k : ℤ, c - a - b ≠ k) (hy0 : y ≠ 0)
    (hy : ‖y‖ < 1) (hyc : y ∈ slitPlane) :
    HasSum (fun n : ℕ => -TauCeti.Contour.residue (mbIntegrand a b c y) (c - a - b + n))
      (Gamma (c - a) * Gamma (c - b) * Gamma (-(c - a - b)) * y ^ (c - a - b) *
        ordinaryHypergeometric (c - a) (c - b) (1 + (c - a - b)) y) := by
  have hcb : ∀ k : ℕ, c - b ≠ -(k : ℂ) := by
    refine ne_neg_natCast_of_re_pos ?_
    rw [show c - b = a + (c - a - b) by ring, Complex.add_re]
    linarith
  have hca : ∀ k : ℕ, c - a ≠ -(k : ℂ) := by
    refine ne_neg_natCast_of_re_pos ?_
    rw [show c - a = b + (c - a - b) by ring, Complex.add_re]
    linarith
  have hν' : ∀ k : ℤ, -(c - a - b) ≠ k := fun k h => hν (-k) (by push_cast; linear_combination -h)
  have h := (TauCeti.hasSum_ordinaryHypergeometric (x := y) (c - a) (c - b) (1 + (c - a - b))
    hy).mul_left (Gamma (c - a) * Gamma (c - b) * Gamma (-(c - a - b)) * y ^ (c - a - b))
  convert h using 1
  funext n
  rw [residue_mbIntegrand_excess_add_natCast ha hb hνpos hν hy0 n,
    Gamma_add_natCast_eq (c - b) hcb n,
    Gamma_add_natCast_eq (c - a) hca n, Gamma_sub_natCast_eq (-(c - a - b)) hν' n, sub_neg_eq_add,
    cpow_add _ _ hy0, cpow_natCast]
  simp only [ordinaryHypergeometricCoefficient, smul_eq_mul]
  linear_combination (Gamma (c - a) * Gamma (c - b) * Gamma (-(c - a - b)) * y ^ (c - a - b) *
    ((n ! : ℂ)⁻¹ * (ascPochhammer ℂ n).eval (c - a) * (ascPochhammer ℂ n).eval (c - b) *
      ((ascPochhammer ℂ n).eval (1 + (c - a - b)))⁻¹) * y ^ n) * neg_one_pow_mul_self n

/-! ### Step C4: the shifted lines and the vanishing tail -/

/-! #### Helpers for C4a: Beta-integral bound for Gamma ratios -/

/-- `‖(x)ₖ‖ ≤ (‖x‖ + k)^k`. -/
private lemma norm_ascPochhammer_eval_le (x : ℂ) (k : ℕ) :
    ‖(ascPochhammer ℂ k).eval x‖ ≤ (‖x‖ + k) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, norm_mul]
    have h1 : ‖x + (k : ℂ)‖ ≤ ‖x‖ + k := by
      calc ‖x + (k : ℂ)‖ ≤ ‖x‖ + ‖(k : ℂ)‖ := norm_add_le _ _
        _ = ‖x‖ + k := by simp
    have h0 : 0 ≤ ‖x‖ + k := by positivity
    calc ‖(ascPochhammer ℂ k).eval x‖ * ‖x + (k : ℂ)‖ ≤ (‖x‖ + k) ^ k * (‖x‖ + k) :=
          mul_le_mul ih h1 (norm_nonneg _) (by positivity)
      _ = (‖x‖ + k) ^ (k + 1) := by ring
      _ ≤ (‖x‖ + ((k + 1 : ℕ) : ℝ)) ^ (k + 1) := by
          apply pow_le_pow_left₀ h0
          push_cast; linarith

/-- Beta-integral bound: `Γ(u + s)` is controlled by `Γ(u + s + c)` for `Re s ≥ 0`. -/
private lemma exists_norm_Gamma_le_mul {u c : ℂ} (hu : 0 < u.re) (hc : 0 < c.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 0 ≤ s.re → ‖Gamma (u + s)‖ ≤ C * ‖Gamma (u + s + c)‖ := by
  have hcv := Complex.betaIntegral_convergent hu hc
  have hGc : Gamma c ≠ 0 := Gamma_ne_zero_of_re_pos hc
  have hGcn : 0 < ‖Gamma c‖ := norm_pos_iff.2 hGc
  refine ⟨(∫ x : ℝ in (0 : ℝ)..1, ‖(x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (c - 1)‖) / ‖Gamma c‖,
    ?_, fun s hs => ?_⟩
  · apply div_nonneg _ hGcn.le
    exact intervalIntegral.integral_nonneg zero_le_one (fun _ _ => norm_nonneg _)
  have hus : 0 < (u + s).re := by simp; linarith
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral hus hc
  have hbeta : ‖Complex.betaIntegral (u + s) c‖ ≤
      ∫ x : ℝ in (0 : ℝ)..1, ‖(x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (c - 1)‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one ?_ hcv.norm ?_
    · exact (Complex.betaIntegral_convergent hus hc).norm
    · intro x hx
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hx0 : 0 < x := hx.1
      have hx1 : x ≤ 1 := hx.2.le
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      apply Real.rpow_le_rpow_of_exponent_ge hx0 hx1
      simp; linarith
  have h2 : ‖Gamma (u + s)‖ * ‖Gamma c‖ =
      ‖Gamma (u + s + c)‖ * ‖Complex.betaIntegral (u + s) c‖ := by
    rw [← norm_mul, ← norm_mul, h]
  rw [div_mul_eq_mul_div, le_div_iff₀ hGcn]
  calc ‖Gamma (u + s)‖ * ‖Gamma c‖ = ‖Gamma (u + s + c)‖ * ‖Complex.betaIntegral (u + s) c‖ := h2
    _ ≤ ‖Gamma (u + s + c)‖ * ∫ x : ℝ in (0 : ℝ)..1,
          ‖(x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (c - 1)‖ :=
        mul_le_mul_of_nonneg_left hbeta (norm_nonneg _)
    _ = _ := by ring

/-- Polynomially bounded ratio `‖Γ(b + s)‖ ≤ C (1 + ‖s‖)^k ‖Γ(w + s)‖` for `Re s ≥ 0`. -/
private lemma exists_norm_Gamma_le_poly {b w : ℂ} (hb : 0 < b.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ s : ℂ, 0 ≤ s.re → (∀ n : ℕ, w + s ≠ -(n : ℂ)) →
      ‖Gamma (b + s)‖ ≤ C * (1 + ‖s‖) ^ k * ‖Gamma (w + s)‖ := by
  set k0 : ℕ := ⌈b.re - w.re⌉₊ + 1 with hk0
  have hk0' : b.re - w.re < k0 := by
    have := Nat.le_ceil (b.re - w.re)
    rw [hk0]; push_cast; linarith
  have hc : 0 < (w + (k0 : ℂ) - b).re := by simp; linarith
  obtain ⟨C0, hC0, hB⟩ := exists_norm_Gamma_le_mul hb hc
  refine ⟨C0 * (‖w‖ + k0 + 1) ^ k0, by positivity, k0, fun s hs hw => ?_⟩
  have h1 := hB s hs
  have e : b + s + (w + (k0 : ℂ) - b) = (w + s) + k0 := by ring
  rw [e, Gamma_add_natCast_eq (w + s) hw k0, norm_mul] at h1
  have h2 := norm_ascPochhammer_eval_le (w + s) k0
  have h3 : ‖w + s‖ + k0 ≤ (‖w‖ + k0 + 1) * (1 + ‖s‖) := by
    have := norm_add_le w s
    nlinarith [norm_nonneg w, norm_nonneg s, (Nat.cast_nonneg k0 : (0 : ℝ) ≤ k0)]
  have h4 : ‖(ascPochhammer ℂ k0).eval (w + s)‖ ≤ ((‖w‖ + k0 + 1) * (1 + ‖s‖)) ^ k0 :=
    h2.trans (pow_le_pow_left₀ (by positivity) h3 k0)
  calc ‖Gamma (b + s)‖ ≤ C0 * (‖Gamma (w + s)‖ * ‖(ascPochhammer ℂ k0).eval (w + s)‖) := h1
    _ ≤ C0 * (‖Gamma (w + s)‖ * (((‖w‖ + k0 + 1) * (1 + ‖s‖)) ^ k0)) := by
        gcongr
    _ = C0 * (‖w‖ + k0 + 1) ^ k0 * (1 + ‖s‖) ^ k0 * ‖Gamma (w + s)‖ := by
        rw [mul_pow]; ring

private lemma abs_sin_mul_cosh_le_norm_sin (x y : ℝ) :
    |Real.sin x| * Real.cosh y ≤ ‖Complex.sin ((x : ℂ) + y * I)‖ := by
  have h : (Complex.sin ((x : ℂ) + y * I)).re = Real.sin x * Real.cosh y := by
    rw [Complex.sin_add_mul_I]
    simp [← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sinh]
  calc |Real.sin x| * Real.cosh y = |Real.sin x * Real.cosh y| := by
        rw [abs_mul, abs_of_pos (Real.cosh_pos y)]
    _ = |(Complex.sin ((x : ℂ) + y * I)).re| := by rw [h]
    _ ≤ _ := Complex.abs_re_le_norm _

private lemma exp_abs_div_two_le_cosh (y : ℝ) : Real.exp |y| / 2 ≤ Real.cosh y := by
  rw [Real.cosh_eq]
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-y)]
  · rw [abs_of_nonpos h]; linarith [Real.exp_pos y]

private lemma exists_sin_lower_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (N : ℕ) (t : ℝ),
      κ * Real.exp (π * |t|) ≤ ‖Complex.sin (π * (((N : ℝ) : ℂ) + θ + t * I))‖ := by
  have hs : 0 < Real.sin (π * θ) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by nlinarith [Real.pi_pos])
  refine ⟨Real.sin (π * θ) / 2, by positivity, fun N t => ?_⟩
  have e : (π : ℂ) * (((N : ℝ) : ℂ) + θ + t * I) = ((π * ((N : ℝ) + θ) : ℝ) : ℂ) +
      ((π * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [e]
  refine le_trans ?_ (abs_sin_mul_cosh_le_norm_sin _ _)
  have h1 : |Real.sin (π * ((N : ℝ) + θ))| = Real.sin (π * θ) := by
    rw [show π * ((N : ℝ) + θ) = π * θ + N * π by ring, Real.sin_add_nat_mul_pi, abs_mul,
      abs_of_pos hs]
    simp
  rw [h1]
  have h2 := exp_abs_div_two_le_cosh (π * t)
  rw [abs_mul, abs_of_pos Real.pi_pos] at h2
  nlinarith [h2]

private lemma exists_sin_lower_nu {ν : ℂ} {θ : ℝ} (hθν : ∀ k : ℤ, ν.re ≠ θ + k) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (N : ℕ) (t : ℝ),
      κ * Real.exp (π * |t|) ≤ ‖Complex.sin (π * (ν - (((N : ℝ) : ℂ) + θ + t * I)))‖ := by
  have hne : Real.sin (π * (ν.re - θ)) ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h
    apply hθν n
    have : (n : ℝ) * π = π * (ν.re - θ) := hn
    have hpi := Real.pi_pos
    nlinarith
  have hκ : 0 < |Real.sin (π * (ν.re - θ))| := abs_pos.2 hne
  refine ⟨|Real.sin (π * (ν.re - θ))| * Real.exp (-(π * |ν.im|)) / 2, by positivity,
    fun N t => ?_⟩
  have e : (π : ℂ) * (ν - (((N : ℝ) : ℂ) + θ + t * I)) =
      ((π * (ν.re - ((N : ℝ) + θ)) : ℝ) : ℂ) + ((π * (ν.im - t) : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [e]
  refine le_trans ?_ (abs_sin_mul_cosh_le_norm_sin _ _)
  have h1 : |Real.sin (π * (ν.re - ((N : ℝ) + θ)))| = |Real.sin (π * (ν.re - θ))| := by
    rw [show π * (ν.re - ((N : ℝ) + θ)) = π * (ν.re - θ) - N * π by ring,
      Real.sin_sub_nat_mul_pi, abs_mul]
    simp
  rw [h1]
  have h2 := exp_abs_div_two_le_cosh (π * (ν.im - t))
  have h3 : Real.exp (π * |t|) * Real.exp (-(π * |ν.im|)) ≤ Real.exp |π * (ν.im - t)| := by
    rw [← Real.exp_add, abs_mul, abs_of_pos Real.pi_pos]
    apply Real.exp_le_exp.mpr
    have : |t| ≤ |ν.im - t| + |ν.im| := by
      calc |t| = |ν.im - (ν.im - t)| := by ring_nf
        _ ≤ |ν.im| + |ν.im - t| := abs_sub _ _
        _ = _ := by ring
    nlinarith [Real.pi_pos]
  have h4 : |Real.sin (π * (ν.re - θ))| * (Real.exp (π * |t|) * Real.exp (-(π * |ν.im|)) / 2) ≤
      |Real.sin (π * (ν.re - θ))| * Real.cosh (π * (ν.im - t)) :=
    mul_le_mul_of_nonneg_left (by linarith) hκ.le
  calc _ = |Real.sin (π * (ν.re - θ))| * (Real.exp (π * |t|) * Real.exp (-(π * |ν.im|)) / 2) := by
        ring
    _ ≤ _ := h4

/-- Uniform bound for the integrand on the lines `Re s = N + θ`, without the hypothesis that
`c - a - b` is a non-integer (only that no pole lies on the lines). -/
private theorem exists_norm_mbIntegrand_le_gen {a b c y : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hθν : ∀ k : ℤ, (c - a - b).re ≠ θ + k) (hy0 : y ≠ 0) (hyre : 0 < y.re) :
    ∃ C K : ℝ, ∀ N : ℕ, ∀ t : ℝ,
      ‖mbIntegrand a b c y ((N : ℝ) + θ + t * I)‖ ≤
        C * (1 + N + |t|) ^ K * Real.exp (-π * |t|) * ‖y‖ ^ ((N : ℝ) + θ) := by
  set ν : ℂ := c - a - b with hν
  obtain ⟨C1, hC1, k1, h1⟩ := exists_norm_Gamma_le_poly (b := a) (w := 1) ha
  obtain ⟨C2, hC2, k2, h2⟩ := exists_norm_Gamma_le_poly (b := b) (w := 1 - ν) hb
  obtain ⟨κ1, hκ1, hs1⟩ := exists_sin_lower_one hθ0 hθ1
  obtain ⟨κ2, hκ2, hs2⟩ := exists_sin_lower_nu (ν := ν) hθν
  have hpi : 0 < π := Real.pi_pos
  refine ⟨C1 * C2 * π ^ 2 / (κ1 * κ2) * 2 ^ (k1 + k2), ((k1 + k2 : ℕ) : ℝ), fun N t => ?_⟩
  set s : ℂ := ((N : ℝ) : ℂ) + θ + t * I with hs
  have hsre : s.re = N + θ := by simp [hs]
  have hsim : s.im = t := by simp [hs]
  have hs0 : 0 ≤ s.re := by rw [hsre]; positivity
  have hw1 : ∀ n : ℕ, 1 + s ≠ -(n : ℂ) := by
    intro n h
    have := congrArg Complex.re h
    simp [hsre] at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hw2 : ∀ n : ℕ, 1 - ν + s ≠ -(n : ℂ) := by
    intro n h
    have := congrArg Complex.re h
    simp [hsre] at this
    apply hθν ((1 + N + n : ℕ) : ℤ)
    push_cast
    linarith
  have hG1 := h1 s hs0 hw1
  have hG2 := h2 s hs0 hw2
  -- reflection formulas
  have r1 := Complex.Gamma_mul_Gamma_one_sub (-s)
  have r2 := Complex.Gamma_mul_Gamma_one_sub (ν - s)
  rw [show (1 : ℂ) - -s = 1 + s by ring] at r1
  rw [show (1 : ℂ) - (ν - s) = 1 - ν + s by ring] at r2
  have n1 : ‖Gamma (-s)‖ * ‖Gamma (1 + s)‖ = π / ‖Complex.sin (π * -s)‖ := by
    rw [← norm_mul, r1, norm_div]; simp [abs_of_pos hpi]
  have n2 : ‖Gamma (ν - s)‖ * ‖Gamma (1 - ν + s)‖ = π / ‖Complex.sin (π * (ν - s))‖ := by
    rw [← norm_mul, r2, norm_div]; simp [abs_of_pos hpi]
  have hsin1 : κ1 * Real.exp (π * |t|) ≤ ‖Complex.sin (π * -s)‖ := by
    have := hs1 N t
    rw [mul_neg, Complex.sin_neg, norm_neg]
    exact this
  have hsin2 : κ2 * Real.exp (π * |t|) ≤ ‖Complex.sin (π * (ν - s))‖ := hs2 N t
  have hE : 0 < Real.exp (π * |t|) := Real.exp_pos _
  set E := Real.exp (π * |t|) with hEdef
  set X1 := ‖Complex.sin (π * -s)‖ with hX1
  set X2 := ‖Complex.sin (π * (ν - s))‖ with hX2
  have hX1pos : 0 < X1 := lt_of_lt_of_le (by positivity) hsin1
  have hX2pos : 0 < X2 := lt_of_lt_of_le (by positivity) hsin2
  -- the power factor
  have hY : ‖y ^ s‖ ≤ ‖y‖ ^ ((N : ℝ) + θ) * Real.exp (π / 2 * |t|) := by
    rw [Complex.norm_cpow_of_ne_zero hy0, hsre, hsim, div_eq_mul_inv, ← Real.exp_neg]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have harg : |y.arg| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hyre.le
    have : |y.arg * t| ≤ π / 2 * |t| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right harg (abs_nonneg t)
    linarith [neg_abs_le (y.arg * t)]
  -- the polynomial factor
  have hP : (1 + ‖s‖) ≤ 2 * (1 + N + |t|) := by
    have : ‖s‖ ≤ N + 1 + |t| := by
      have h := Complex.norm_le_abs_re_add_abs_im s
      rw [hsre, hsim, abs_of_nonneg (by positivity)] at h
      linarith
    linarith [abs_nonneg t, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hmb : mbIntegrand a b c y s =
      Gamma (a + s) * Gamma (b + s) * Gamma (ν - s) * Gamma (-s) * y ^ s := rfl
  have hP1 : (0 : ℝ) ≤ (1 + ‖s‖) ^ k1 := by positivity
  have hP2 : (0 : ℝ) ≤ (1 + ‖s‖) ^ k2 := by positivity
  have hstepA : ‖mbIntegrand a b c y s‖ ≤
      (C1 * (1 + ‖s‖) ^ k1 * ‖Gamma (1 + s)‖) * (C2 * (1 + ‖s‖) ^ k2 * ‖Gamma (1 - ν + s)‖) *
        ‖Gamma (ν - s)‖ * ‖Gamma (-s)‖ * ‖y ^ s‖ := by
    rw [hmb, norm_mul, norm_mul, norm_mul, norm_mul]
    gcongr
  have hstepB : (C1 * (1 + ‖s‖) ^ k1 * ‖Gamma (1 + s)‖) *
      (C2 * (1 + ‖s‖) ^ k2 * ‖Gamma (1 - ν + s)‖) *
        ‖Gamma (ν - s)‖ * ‖Gamma (-s)‖ * ‖y ^ s‖ =
      C1 * C2 * (1 + ‖s‖) ^ (k1 + k2) * ‖y ^ s‖ * ((π / X1) * (π / X2)) := by
    rw [← n1, ← n2, pow_add]; ring
  have hq1 : π / X1 ≤ π / (κ1 * E) :=
    div_le_div_of_nonneg_left hpi.le (by positivity) hsin1
  have hq2 : π / X2 ≤ π / (κ2 * E) :=
    div_le_div_of_nonneg_left hpi.le (by positivity) hsin2
  have hq : (π / X1) * (π / X2) ≤ (π / (κ1 * E)) * (π / (κ2 * E)) :=
    mul_le_mul hq1 hq2 (by positivity) (by positivity)
  have hpoly : (1 + ‖s‖) ^ (k1 + k2) ≤ 2 ^ (k1 + k2) * (1 + N + |t|) ^ (k1 + k2) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hP _
  have hexp : E⁻¹ * E⁻¹ * Real.exp (π / 2 * |t|) ≤ Real.exp (-π * |t|) := by
    rw [hEdef, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [abs_nonneg t, Real.pi_pos, mul_nonneg hpi.le (abs_nonneg t)]
  have hrpow : (1 + (N : ℝ) + |t|) ^ (((k1 + k2 : ℕ)) : ℝ) = (1 + N + |t|) ^ (k1 + k2) :=
    Real.rpow_natCast _ _
  rw [hrpow]
  refine hstepA.trans (hstepB.le.trans ?_)
  set Q : ℝ := (1 + N + |t|) ^ (k1 + k2) with hQ
  set R : ℝ := ‖y‖ ^ ((N : ℝ) + θ) with hR
  set W : ℝ := Real.exp (π / 2 * |t|) with hW
  have hQ0 : 0 ≤ Q := by positivity
  have hR0 : 0 ≤ R := by positivity
  have hW0 : 0 < W := Real.exp_pos _
  have h1 : C1 * C2 * (1 + ‖s‖) ^ (k1 + k2) * ‖y ^ s‖ * ((π / X1) * (π / X2)) ≤
      C1 * C2 * (2 ^ (k1 + k2) * Q) * (R * W) * ((π / (κ1 * E)) * (π / (κ2 * E))) := by
    have hA : C1 * C2 * (1 + ‖s‖) ^ (k1 + k2) * ‖y ^ s‖ ≤
        C1 * C2 * (2 ^ (k1 + k2) * Q) * (R * W) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hpoly (by positivity)) hY (norm_nonneg _)
        (by positivity)
    exact mul_le_mul hA hq (by positivity) (by positivity)
  have h2 : C1 * C2 * (2 ^ (k1 + k2) * Q) * (R * W) * ((π / (κ1 * E)) * (π / (κ2 * E))) =
      C1 * C2 * π ^ 2 / (κ1 * κ2) * 2 ^ (k1 + k2) * Q * R * (E⁻¹ * E⁻¹ * W) := by
    field_simp
  have h3 : C1 * C2 * π ^ 2 / (κ1 * κ2) * 2 ^ (k1 + k2) * Q * R * (E⁻¹ * E⁻¹ * W) ≤
      C1 * C2 * π ^ 2 / (κ1 * κ2) * 2 ^ (k1 + k2) * Q * R * Real.exp (-π * |t|) :=
    mul_le_mul_of_nonneg_left hexp (by positivity)
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := h3
    _ = _ := by ring

/-- **C4a.** Uniform bound for the integrand on the lines `Re s = N + θ`, which avoid all poles
when `θ ∈ (0, 1)` and `θ ≢ Re ν (mod 1)`. Proof: reflection formula for `Γ(-s)` and `Γ(ν - s)`
plus Stirling in a right sector (Tau Ceti `abs_log_norm_Gamma_sub_stirling_le`); see the plan. -/
theorem exists_norm_mbIntegrand_le {a b c y : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hν : ∀ k : ℤ, c - a - b ≠ k) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hθν : ∀ k : ℤ, (c - a - b).re ≠ θ + k) (hy0 : y ≠ 0) (hyre : 0 < y.re) :
    ∃ C K : ℝ, ∀ N : ℕ, ∀ t : ℝ,
      ‖mbIntegrand a b c y ((N : ℝ) + θ + t * I)‖ ≤
        C * (1 + N + |t|) ^ K * Real.exp (-π * |t|) * ‖y‖ ^ ((N : ℝ) + θ) :=
  exists_norm_mbIntegrand_le_gen ha hb hθ0 hθ1 hθν hy0 hyre

/-- The line integrals on `Re s = N + θ` tend to zero when `‖y‖ < 1` (no non-integrality
hypothesis on `c - a - b`, only that the lines avoid its poles). -/
private theorem tendsto_integral_mbIntegrand_line_gen {a b c y : ℂ} (ha : 0 < a.re)
    (hb : 0 < b.re) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hθν : ∀ k : ℤ, (c - a - b).re ≠ θ + k) (hy0 : y ≠ 0) (hyre : 0 < y.re) (hy : ‖y‖ < 1) :
    Tendsto (fun N : ℕ => ∫ t : ℝ, mbIntegrand a b c y ((N : ℝ) + θ + t * I)) atTop (𝓝 0) := by
  obtain ⟨C, K, hbd⟩ := exists_norm_mbIntegrand_le_gen ha hb hθ0 hθ1 hθν hy0 hyre
  set k : ℕ := ⌈max K 0⌉₊ with hk_def
  have hKk : K ≤ (k : ℝ) := le_trans (le_max_left K 0) (Nat.le_ceil _)
  set C' : ℝ := max C 0 with hC'_def
  have hC'0 : 0 ≤ C' := le_max_right C 0
  have hr0 : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have hyc1 : |‖y‖| < 1 := by
    rw [abs_of_nonneg (norm_nonneg y)]
    exact hy
  have hJint : MeasureTheory.Integrable
      (fun t : ℝ => (1 + |t|) ^ (k : ℝ) * Real.exp (-(π * |t|))) :=
    TauCeti.integrable_one_add_abs_rpow_mul_exp_neg_mul_abs (k : ℝ) Real.pi_pos
  set J : ℝ := ∫ t : ℝ, (1 + |t|) ^ (k : ℝ) * Real.exp (-(π * |t|)) with hJ_def
  have hpt : ∀ (N : ℕ) (t : ℝ), ‖mbIntegrand a b c y ((N : ℝ) + θ + t * I)‖ ≤
      C' * ((1 + (N : ℝ)) ^ k * ‖y‖ ^ ((N : ℝ) + θ)) *
        ((1 + |t|) ^ (k : ℝ) * Real.exp (-(π * |t|))) := by
    intro N t
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hA : 0 ≤ (1 + (N : ℝ) + |t|) ^ K * Real.exp (-(π * |t|)) * ‖y‖ ^ ((N : ℝ) + θ) := by
      positivity
    have hB : (1 + (N : ℝ) + |t|) ^ K ≤ (1 + (N : ℝ)) ^ k * (1 + |t|) ^ (k : ℝ) := by
      calc (1 + (N : ℝ) + |t|) ^ K ≤ (1 + (N : ℝ) + |t|) ^ (k : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) hKk
        _ = (1 + (N : ℝ) + |t|) ^ k := Real.rpow_natCast _ _
        _ ≤ ((1 + (N : ℝ)) * (1 + |t|)) ^ k :=
            pow_le_pow_left₀ (by positivity)
              (by nlinarith [abs_nonneg t, mul_nonneg hN0 (abs_nonneg t)]) k
        _ = (1 + (N : ℝ)) ^ k * (1 + |t|) ^ k := mul_pow _ _ _
        _ = (1 + (N : ℝ)) ^ k * (1 + |t|) ^ (k : ℝ) := by rw [Real.rpow_natCast]
    have hE : 0 ≤ Real.exp (-(π * |t|)) := (Real.exp_pos _).le
    have hR : 0 ≤ ‖y‖ ^ ((N : ℝ) + θ) := by positivity
    have h1 : ‖mbIntegrand a b c y ((N : ℝ) + θ + t * I)‖ ≤
        C * ((1 + (N : ℝ) + |t|) ^ K * Real.exp (-(π * |t|)) * ‖y‖ ^ ((N : ℝ) + θ)) := by
      have := hbd N t
      rw [neg_mul] at this
      linarith
    have hX : (1 + (N : ℝ) + |t|) ^ K * Real.exp (-(π * |t|)) * ‖y‖ ^ ((N : ℝ) + θ) ≤
        (1 + (N : ℝ)) ^ k * (1 + |t|) ^ (k : ℝ) * Real.exp (-(π * |t|)) * ‖y‖ ^ ((N : ℝ) + θ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB hE) hR
    calc ‖mbIntegrand a b c y ((N : ℝ) + θ + t * I)‖
        ≤ C * ((1 + (N : ℝ) + |t|) ^ K * Real.exp (-(π * |t|)) * ‖y‖ ^ ((N : ℝ) + θ)) := h1
      _ ≤ C' * ((1 + (N : ℝ) + |t|) ^ K * Real.exp (-(π * |t|)) * ‖y‖ ^ ((N : ℝ) + θ)) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) hA
      _ ≤ C' * ((1 + (N : ℝ)) ^ k * (1 + |t|) ^ (k : ℝ) * Real.exp (-(π * |t|)) *
            ‖y‖ ^ ((N : ℝ) + θ)) := mul_le_mul_of_nonneg_left hX hC'0
      _ = C' * ((1 + (N : ℝ)) ^ k * ‖y‖ ^ ((N : ℝ) + θ)) *
            ((1 + |t|) ^ (k : ℝ) * Real.exp (-(π * |t|))) := by ring
  have hint : ∀ N : ℕ, ‖∫ t : ℝ, mbIntegrand a b c y ((N : ℝ) + θ + t * I)‖ ≤
      C' * J * ((1 + (N : ℝ)) ^ k * ‖y‖ ^ ((N : ℝ) + θ)) := by
    intro N
    have hg : MeasureTheory.Integrable
        (fun t : ℝ => C' * ((1 + (N : ℝ)) ^ k * ‖y‖ ^ ((N : ℝ) + θ)) *
        ((1 + |t|) ^ (k : ℝ) * Real.exp (-(π * |t|)))) := hJint.const_mul _
    calc ‖∫ t : ℝ, mbIntegrand a b c y ((N : ℝ) + θ + t * I)‖
        ≤ ∫ t : ℝ, C' * ((1 + (N : ℝ)) ^ k * ‖y‖ ^ ((N : ℝ) + θ)) *
            ((1 + |t|) ^ (k : ℝ) * Real.exp (-(π * |t|))) :=
          MeasureTheory.norm_integral_le_of_norm_le hg (MeasureTheory.ae_of_all _ (hpt N))
      _ = C' * J * ((1 + (N : ℝ)) ^ k * ‖y‖ ^ ((N : ℝ) + θ)) := by
          rw [MeasureTheory.integral_const_mul]
          ring
  have hlim : Tendsto (fun N : ℕ => (1 + (N : ℝ)) ^ k * ‖y‖ ^ N) atTop (𝓝 0) := by
    have h2 : Tendsto (fun N : ℕ => (2 : ℝ) ^ k * ((N : ℝ) ^ k * ‖y‖ ^ N)) atTop (𝓝 0) := by
      have := (tendsto_pow_const_mul_const_pow_of_abs_lt_one k hyc1).const_mul ((2 : ℝ) ^ k)
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ h2
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hN' : (1 + (N : ℝ)) ≤ 2 * N := by linarith
    have hpow : (1 + (N : ℝ)) ^ k ≤ (2 * N) ^ k := pow_le_pow_left₀ (by positivity) hN' k
    calc (1 + (N : ℝ)) ^ k * ‖y‖ ^ N ≤ (2 * N) ^ k * ‖y‖ ^ N :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (2 : ℝ) ^ k * ((N : ℝ) ^ k * ‖y‖ ^ N) := by rw [mul_pow]; ring
  have hfin : Tendsto (fun N : ℕ => C' * J * ((1 + (N : ℝ)) ^ k * ‖y‖ ^ ((N : ℝ) + θ)))
      atTop (𝓝 0) := by
    have e : (fun N : ℕ => C' * J * ((1 + (N : ℝ)) ^ k * ‖y‖ ^ ((N : ℝ) + θ))) =
        fun N : ℕ => (C' * J * ‖y‖ ^ θ) * ((1 + (N : ℝ)) ^ k * ‖y‖ ^ N) := by
      funext N
      rw [Real.rpow_add hr0, Real.rpow_natCast]
      ring
    rw [e]
    simpa using hlim.const_mul (C' * J * ‖y‖ ^ θ)
  exact squeeze_zero_norm hint hfin

/-- **C4b.** The line integrals on `Re s = N + θ` tend to zero when `‖y‖ < 1`. -/
theorem tendsto_integral_mbIntegrand_line {a b c y : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hν : ∀ k : ℤ, c - a - b ≠ k) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hθν : ∀ k : ℤ, (c - a - b).re ≠ θ + k) (hy0 : y ≠ 0) (hyre : 0 < y.re) (hy : ‖y‖ < 1) :
    Tendsto (fun N : ℕ => ∫ t : ℝ, mbIntegrand a b c y ((N : ℝ) + θ + t * I)) atTop (𝓝 0) :=
  tendsto_integral_mbIntegrand_line_gen ha hb hθ0 hθ1 hθν hy0 hyre hy

/-! #### Helpers for C4c: shifting the line across a finite set of poles -/

private lemma differentiableAt_mbIntegrand {a b c y : ℂ} (hy0 : y ≠ 0) {s : ℂ}
    (ha : ∀ n : ℕ, a + s ≠ -(n : ℂ)) (hb : ∀ n : ℕ, b + s ≠ -(n : ℂ))
    (hc : ∀ n : ℕ, c - a - b - s ≠ -(n : ℂ)) (hs : ∀ n : ℕ, -s ≠ -(n : ℂ)) :
    DifferentiableAt ℂ (mbIntegrand a b c y) s := by
  have hGa := (differentiableAt_Gamma _ ha).comp s (differentiableAt_id.const_add a)
  have hGb := (differentiableAt_Gamma _ hb).comp s (differentiableAt_id.const_add b)
  have hGc := (differentiableAt_Gamma _ hc).comp s (differentiableAt_id.const_sub (c - a - b))
  have hGs := (differentiableAt_Gamma _ hs).comp s differentiableAt_id.neg
  have hpow := differentiableAt_id.const_cpow (x := s) (c := y) (.inl hy0)
  exact ((((hGa.mul hGb).mul hGc).mul hGs).mul hpow)

private lemma meromorphicAt_mbIntegrand (a b c : ℂ) {y : ℂ} (hy0 : y ≠ 0) (s : ℂ) :
    MeromorphicAt (mbIntegrand a b c y) s := by
  have hG (f : ℂ → ℂ) (hf : AnalyticAt ℂ f s) :
      MeromorphicAt (fun t ↦ Gamma (f t)) s :=
    (Meromorphic.Gamma (f s)).comp_analyticAt hf
  have hpow : MeromorphicAt (fun t : ℂ => y ^ t) s :=
    (analyticAt_const_cpow_of_ne hy0 s).meromorphicAt
  exact ((((hG _ (by fun_prop)).mul (hG _ (by fun_prop))).mul (hG _ (by fun_prop))).mul
    (hG _ (by fun_prop))).mul hpow

/-- Stirling bound for the integrand on the part `|Im s| ≥ T₀` of a vertical strip. -/
private lemma exists_norm_mbIntegrand_strip_le (a b c : ℂ) {y : ℂ} (hy0 : y ≠ 0) (A B : ℝ) :
    ∃ C K T₀ : ℝ, ∀ x ∈ Icc A B, ∀ T : ℝ, T₀ ≤ |T| →
      ‖mbIntegrand a b c y (x + T * I)‖ ≤
        C * ((1 + |T|) ^ K * Real.exp (-((2 * π - |arg y|) * |T|))) := by
  obtain ⟨Ca, hCa, Ka, Ta, ha⟩ := TauCeti.exists_norm_Gamma_add_vertical_strip_le a A B
  obtain ⟨Cb, hCb, Kb, Tb, hb⟩ := TauCeti.exists_norm_Gamma_add_vertical_strip_le b A B
  obtain ⟨Cc, hCc, Kc, Tc, hc⟩ :=
    TauCeti.exists_norm_Gamma_add_vertical_strip_le (c - a - b) (-B) (-A)
  obtain ⟨Cs, hCs, Ks, Ts, hs⟩ := TauCeti.exists_norm_Gamma_add_vertical_strip_le 0 (-B) (-A)
  obtain ⟨Cz, hzb⟩ := TauCeti.exists_norm_cpow_strip_le hy0 A B
  refine ⟨Ca * Cb * Cc * Cs * Cz, Ka + Kb + Kc + Ks, max (max Ta Tb) (max Tc Ts),
    fun x hx T hT ↦ ?_⟩
  have h3 := hc (-x) ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩ (-T)
    (by rw [abs_neg]; exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT)
  rw [show (c - a - b) + (((-x : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * I) = c - a - b - ((x : ℂ) + T * I) by
    push_cast; ring, abs_neg] at h3
  have h4 := hs (-x) ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩ (-T)
    (by rw [abs_neg]; exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT)
  rw [show (0 : ℂ) + (((-x : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * I) = -((x : ℂ) + T * I) by
    push_cast; ring, abs_neg] at h4
  have h1 := ha x hx T (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT)
  have h2 := hb x hx T (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT)
  have h5 := hzb x hx T
  unfold mbIntegrand
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  calc ‖Gamma (a + (x + T * I))‖ * ‖Gamma (b + (x + T * I))‖ *
        ‖Gamma (c - a - b - (x + T * I))‖ * ‖Gamma (-(x + T * I))‖ * ‖y ^ ((x : ℂ) + T * I)‖
      ≤ (Ca * (1 + |T|) ^ Ka * Real.exp (-(π * |T| / 2))) *
          (Cb * (1 + |T|) ^ Kb * Real.exp (-(π * |T| / 2))) *
          (Cc * (1 + |T|) ^ Kc * Real.exp (-(π * |T| / 2))) *
          (Cs * (1 + |T|) ^ Ks * Real.exp (-(π * |T| / 2))) *
          (Cz * Real.exp (|arg y| * |T|)) := by
        gcongr
    _ = Ca * Cb * Cc * Cs * Cz * (((1 + |T|) ^ Ka * (1 + |T|) ^ Kb * (1 + |T|) ^ Kc *
          (1 + |T|) ^ Ks) * (Real.exp (-(π * |T| / 2)) * Real.exp (-(π * |T| / 2)) *
          Real.exp (-(π * |T| / 2)) * Real.exp (-(π * |T| / 2)) * Real.exp (|arg y| * |T|))) := by
        ring
    _ = Ca * Cb * Cc * Cs * Cz * ((1 + |T|) ^ (Ka + Kb + Kc + Ks) *
          Real.exp (-((2 * π - |arg y|) * |T|))) := by
        rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity),
          ← Real.rpow_add (by positivity), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
          ← Real.exp_add]
        ring_nf

private lemma integrable_mbIntegrand_right_line {a b c y : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hθν : ∀ k : ℤ, (c - a - b).re ≠ θ + k) (hy0 : y ≠ 0) (hyre : 0 < y.re) (N : ℕ) :
    MeasureTheory.Integrable (fun t : ℝ => mbIntegrand a b c y ((N : ℝ) + θ + t * I)) := by
  obtain ⟨C, K, hbd⟩ := exists_norm_mbIntegrand_le_gen ha hb hθ0 hθ1 hθν hy0 hyre
  set k : ℕ := ⌈max K 0⌉₊ with hk_def
  have hKk : K ≤ (k : ℝ) := le_trans (le_max_left K 0) (Nat.le_ceil _)
  set C' : ℝ := max C 0 with hC'_def
  have hC'0 : 0 ≤ C' := le_max_right C 0
  have hJint : MeasureTheory.Integrable
      (fun t : ℝ => (1 + |t|) ^ (k : ℝ) * Real.exp (-(π * |t|))) :=
    TauCeti.integrable_one_add_abs_rpow_mul_exp_neg_mul_abs (k : ℝ) Real.pi_pos
  have hpt : ∀ t : ℝ, ‖mbIntegrand a b c y ((N : ℝ) + θ + t * I)‖ ≤
      C' * ((1 + (N : ℝ)) ^ k * ‖y‖ ^ ((N : ℝ) + θ)) *
        ((1 + |t|) ^ (k : ℝ) * Real.exp (-(π * |t|))) := by
    intro t
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hA : 0 ≤ (1 + (N : ℝ) + |t|) ^ K * Real.exp (-(π * |t|)) * ‖y‖ ^ ((N : ℝ) + θ) := by
      positivity
    have hB : (1 + (N : ℝ) + |t|) ^ K ≤ (1 + (N : ℝ)) ^ k * (1 + |t|) ^ (k : ℝ) := by
      calc (1 + (N : ℝ) + |t|) ^ K ≤ (1 + (N : ℝ) + |t|) ^ (k : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) hKk
        _ = (1 + (N : ℝ) + |t|) ^ k := Real.rpow_natCast _ _
        _ ≤ ((1 + (N : ℝ)) * (1 + |t|)) ^ k :=
            pow_le_pow_left₀ (by positivity)
              (by nlinarith [abs_nonneg t, mul_nonneg hN0 (abs_nonneg t)]) k
        _ = (1 + (N : ℝ)) ^ k * (1 + |t|) ^ k := mul_pow _ _ _
        _ = (1 + (N : ℝ)) ^ k * (1 + |t|) ^ (k : ℝ) := by rw [Real.rpow_natCast]
    have hE : 0 ≤ Real.exp (-(π * |t|)) := (Real.exp_pos _).le
    have hR : 0 ≤ ‖y‖ ^ ((N : ℝ) + θ) := by positivity
    have h1 : ‖mbIntegrand a b c y ((N : ℝ) + θ + t * I)‖ ≤
        C * ((1 + (N : ℝ) + |t|) ^ K * Real.exp (-(π * |t|)) * ‖y‖ ^ ((N : ℝ) + θ)) := by
      have := hbd N t
      rw [neg_mul] at this
      linarith
    have hX : (1 + (N : ℝ) + |t|) ^ K * Real.exp (-(π * |t|)) * ‖y‖ ^ ((N : ℝ) + θ) ≤
        (1 + (N : ℝ)) ^ k * (1 + |t|) ^ (k : ℝ) * Real.exp (-(π * |t|)) * ‖y‖ ^ ((N : ℝ) + θ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB hE) hR
    calc ‖mbIntegrand a b c y ((N : ℝ) + θ + t * I)‖
        ≤ C * ((1 + (N : ℝ) + |t|) ^ K * Real.exp (-(π * |t|)) * ‖y‖ ^ ((N : ℝ) + θ)) := h1
      _ ≤ C' * ((1 + (N : ℝ) + |t|) ^ K * Real.exp (-(π * |t|)) * ‖y‖ ^ ((N : ℝ) + θ)) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) hA
      _ ≤ C' * ((1 + (N : ℝ)) ^ k * (1 + |t|) ^ (k : ℝ) * Real.exp (-(π * |t|)) *
            ‖y‖ ^ ((N : ℝ) + θ)) := mul_le_mul_of_nonneg_left hX hC'0
      _ = C' * ((1 + (N : ℝ)) ^ k * ‖y‖ ^ ((N : ℝ) + θ)) *
            ((1 + |t|) ^ (k : ℝ) * Real.exp (-(π * |t|))) := by ring
  have hcont : Continuous fun t : ℝ => mbIntegrand a b c y ((N : ℝ) + θ + t * I) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hdiff : DifferentiableAt ℂ (mbIntegrand a b c y) (((N : ℝ) : ℂ) + θ + t * I) := by
      apply differentiableAt_mbIntegrand hy0
      · intro n h
        have := congrArg Complex.re h
        simp at this
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      · intro n h
        have := congrArg Complex.re h
        simp at this
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      · intro n h
        have := congrArg Complex.re h
        simp at this
        have e : (c - a - b).re = c.re - a.re - b.re := by simp
        apply hθν ((N : ℤ) - n)
        push_cast
        linarith
      · intro n h
        have := congrArg Complex.re h
        simp at this
        have hn : (n : ℝ) = N + θ := by linarith
        have h1 : (N : ℝ) < n := by linarith
        have h2 : (n : ℝ) < N + 1 := by linarith
        have h1' : N < n := by exact_mod_cast h1
        have h2' : n < N + 1 := by exact_mod_cast h2
        omega
    have hc0 : Continuous fun t : ℝ => ((N : ℝ) : ℂ) + θ + t * I := by fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => ((N : ℝ) : ℂ) + θ + t * I) (x := t)
      hdiff.continuousAt hc0.continuousAt
  exact (hJint.const_mul (C' * ((1 + (N : ℝ)) ^ k * ‖y‖ ^ ((N : ℝ) + θ)))).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall hpt)

private lemma integrable_mbIntegrand_left_line {a b c y : ℂ} {σ : ℝ} (hσ : σ < 0)
    (haσ : -a.re < σ) (hbσ : -b.re < σ) (hσν : σ < (c - a - b).re) :
    MeasureTheory.Integrable (fun t : ℝ => mbIntegrand a b c y (σ + t * I)) := by
  have h := Complex.integrable_Gamma_mul_Gamma_mul_Gamma_mul_Gamma_mul_one_sub_cpow
    (a := a) (b := b) (c := c) (1 - y) (σ := σ)
    (fun n hn => by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    (fun n hn => by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    (fun n hn => by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    (fun n hn => by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  simpa only [sub_sub_cancel, mbIntegrand] using h

private theorem integral_mbIntegrand_shift_lines {a b c y : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hy0 : y ≠ 0) (hyre : 0 < y.re) {σ : ℝ} (hσ : σ < 0) (haσ : -a.re < σ) (hbσ : -b.re < σ)
    (hσν : σ < (c - a - b).re) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hθν : ∀ k : ℤ, (c - a - b).re ≠ θ + k) (N : ℕ) (P : Finset ℂ)
    (hP : ∀ p ∈ P, σ < p.re ∧ p.re < N + θ)
    (hcover : ∀ s : ℂ, σ ≤ s.re → s.re ≤ N + θ →
      ((∃ n : ℕ, s = n) ∨ ∃ n : ℕ, s = (c - a - b) + n) → s ∈ P) :
    (∫ t : ℝ, mbIntegrand a b c y ((N : ℝ) + θ + t * I)) -
      ∫ t : ℝ, mbIntegrand a b c y (σ + t * I) =
        2 * π * ∑ p ∈ P, TauCeti.Contour.residue (mbIntegrand a b c y) p := by
  have hdc : σ ≤ (N : ℝ) + θ := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hdiff : ∀ s : ℂ, σ ≤ s.re → s.re ≤ N + θ → s ∉ P →
      DifferentiableAt ℂ (mbIntegrand a b c y) s := by
    intro s h1 h2 hsP
    apply differentiableAt_mbIntegrand hy0
    · intro n h
      have := congrArg Complex.re h
      simp at this
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · intro n h
      have := congrArg Complex.re h
      simp at this
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · intro n h
      apply hsP
      apply hcover s h1 h2
      right
      exact ⟨n, by linear_combination -h⟩
    · intro n h
      apply hsP
      apply hcover s h1 h2
      left
      exact ⟨n, by linear_combination -h⟩
  obtain ⟨C, K, T₀, hbd⟩ := exists_norm_mbIntegrand_strip_le a b c hy0 σ ((N : ℝ) + θ)
  have harg : |arg y| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hyre.le
  have hε : 0 < 2 * π - |arg y| := by linarith [Real.pi_pos]
  have hlim : Filter.Tendsto
      (fun T : ℝ => C * ((1 + |T|) ^ K * Real.exp (-((2 * π - |arg y|) * |T|))))
      Filter.atTop (nhds 0) := by
    have := (TauCeti.tendsto_one_add_abs_rpow_mul_exp_neg_mul_abs K hε).const_mul C
    rw [mul_zero] at this
    exact this.mono_left atTop_le_cocompact
  have hmain := TauCeti.Contour.integral_vertical_sub_eq_two_pi_mul_sum_residue_of_norm_le
    (mbIntegrand a b c y) (c := (N : ℝ) + θ) (d := σ) hdc P hP
    (fun s hs => (hdiff s hs.1.1 hs.1.2 hs.2).continuousAt.continuousWithinAt)
    (fun s hs => (hdiff s hs.1.1.le hs.1.2.le hs.2).differentiableWithinAt)
    (fun p _ => meromorphicAt_mbIntegrand a b c hy0 p)
    (by
      have := integrable_mbIntegrand_right_line ha hb hθ0 hθ1 hθν hy0 hyre N
      simpa only [Complex.ofReal_add] using this)
    (integrable_mbIntegrand_left_line hσ haσ hbσ hσν)
    (B := fun T => C * ((1 + |T|) ^ K * Real.exp (-((2 * π - |arg y|) * |T|)))) hlim
    (by
      filter_upwards [Filter.eventually_ge_atTop (max T₀ 0)] with T hT x hx
      have hT0 : 0 ≤ T := le_trans (le_max_right _ _) hT
      have hTa : T₀ ≤ |T| := by
        rw [abs_of_nonneg hT0]; exact le_trans (le_max_left _ _) hT
      refine ⟨hbd x hx T hTa, ?_⟩
      have := hbd x hx (-T) (by rw [abs_neg]; exact hTa)
      rw [abs_neg] at this
      convert this using 3
      push_cast; ring)
  simpa only [Complex.ofReal_add] using hmain

/-- A fractional offset `θ ∈ (0, 1)` with `ρ ≢ θ (mod 1)`. -/
private lemma exists_theta_avoid (ρ : ℝ) : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ k : ℤ, ρ ≠ θ + k := by
  by_cases h : ∃ k : ℤ, ρ = 1 / 3 + k
  · obtain ⟨k0, hk0⟩ := h
    refine ⟨2 / 3, by norm_num, by norm_num, fun k hk => ?_⟩
    have h1 : ((3 * (k - k0) : ℤ) : ℝ) = -1 := by push_cast; linarith
    have h2 : (3 * (k - k0) : ℤ) = -1 := by exact_mod_cast h1
    omega
  · push Not at h
    exact ⟨1 / 3, by norm_num, by norm_num, h⟩

/-- **C4c.** Closing the contour to the right: the separating-line integral is minus `2π` times
the sum of all residues to its right. -/
theorem integral_mbIntegrand_eq_neg_tsum_residue {a b c y : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hνpos : 0 < (c - a - b).re) (hν : ∀ k : ℤ, c - a - b ≠ k) (hy0 : y ≠ 0) (hyre : 0 < y.re)
    (hy : ‖y‖ < 1) {σ : ℝ} (hσ : σ < 0) (haσ : -a.re < σ) (hbσ : -b.re < σ) :
    (2 * (π : ℂ))⁻¹ * ∫ t : ℝ, mbIntegrand a b c y (σ + t * I) =
      -((∑' n : ℕ, TauCeti.Contour.residue (mbIntegrand a b c y) n) +
        ∑' n : ℕ, TauCeti.Contour.residue (mbIntegrand a b c y) (c - a - b + n)) := by
  obtain ⟨θ, hθ0, hθ1, hθν⟩ := exists_theta_avoid (c - a - b).re
  have hσν : σ < (c - a - b).re := by linarith
  set F := mbIntegrand a b c y with hF
  set P : ℕ → Finset ℂ := fun N =>
    (Finset.range (N + 1)).image (fun n : ℕ => (n : ℂ)) ∪
      (Finset.range ⌈(N : ℝ) + θ - (c - a - b).re⌉₊).image (fun n : ℕ => (c - a - b) + n)
    with hPdef
  have hP : ∀ N : ℕ, ∀ p ∈ P N, σ < p.re ∧ p.re < N + θ := by
    intro N p hp
    simp only [hPdef, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hp
    rcases hp with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
    · have : (n : ℝ) < N + 1 := by exact_mod_cast hn
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hnN : (n : ℝ) ≤ N := by
        have : n ≤ N := by omega
        exact_mod_cast this
      simp only [Complex.natCast_re]
      constructor <;> linarith
    · have h1 := (Nat.lt_ceil.mp hn)
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      simp only [Complex.add_re, Complex.natCast_re]
      constructor <;> linarith
  have hcover : ∀ N : ℕ, ∀ s : ℂ, σ ≤ s.re → s.re ≤ N + θ →
      ((∃ n : ℕ, s = n) ∨ ∃ n : ℕ, s = (c - a - b) + n) → s ∈ P N := by
    intro N s h1 h2 hs
    simp only [hPdef, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    rcases hs with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · left
      refine ⟨n, ?_, rfl⟩
      simp only [Complex.natCast_re] at h2
      have : (n : ℝ) < N + 1 := by linarith
      exact_mod_cast this
    · right
      refine ⟨n, ?_, rfl⟩
      apply Nat.lt_ceil.mpr
      simp only [Complex.add_re, Complex.natCast_re] at h2
      have hne : (c - a - b).re + n ≠ N + θ := by
        intro h
        apply hθν ((N : ℤ) - n)
        push_cast
        linarith
      have := lt_of_le_of_ne h2 hne
      linarith
  have hshift := fun N : ℕ => integral_mbIntegrand_shift_lines ha hb hy0 hyre hσ haσ hbσ hσν hθ0 hθ1
    hθν N (P N) (hP N) (hcover N)
  have htail := tendsto_integral_mbIntegrand_line ha hb hν hθ0 hθ1 hθν hy0 hyre hy
  have hpi : (2 * (π : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hlim : Tendsto (fun N : ℕ => ∑ p ∈ P N, TauCeti.Contour.residue F p) atTop
      (𝓝 ((2 * (π : ℂ))⁻¹ * (0 - ∫ t : ℝ, F (σ + t * I)))) := by
    have h := (htail.sub_const (∫ t : ℝ, F (σ + t * I))).const_mul (2 * (π : ℂ))⁻¹
    refine h.congr fun N => ?_
    rw [hshift N, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
  -- split the residue sums
  have hsplit : ∀ N : ℕ, ∑ p ∈ P N, TauCeti.Contour.residue F p =
      ∑ n ∈ Finset.range (N + 1), TauCeti.Contour.residue F n +
        ∑ n ∈ Finset.range ⌈(N : ℝ) + θ - (c - a - b).re⌉₊,
          TauCeti.Contour.residue F ((c - a - b) + n) := by
    intro N
    rw [hPdef, Finset.sum_union, Finset.sum_image, Finset.sum_image]
    · intro m _ n _ h
      have : (m : ℂ) = n := by simpa using h
      exact_mod_cast this
    · intro m _ n _ h
      have : (m : ℂ) = n := by simpa using h
      exact_mod_cast this
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image, Finset.mem_range] at hp1 hp2
      obtain ⟨n, _, rfl⟩ := hp1
      obtain ⟨m, _, hm⟩ := hp2
      apply hν ((n : ℤ) - m)
      push_cast
      linear_combination hm
  have hc3c := hasSum_neg_residue_mbIntegrand_natCast ha hb hν hy0 hy
  have hc3d := hasSum_neg_residue_mbIntegrand_excess_add_natCast ha hb hνpos hν hy0 hy
    (Complex.mem_slitPlane_iff.2 (Or.inl hyre))
  have hs1 : HasSum (fun n : ℕ => TauCeti.Contour.residue F n)
      (∑' n : ℕ, TauCeti.Contour.residue F n) := by
    have := hc3c.summable.neg
    simpa using this.hasSum
  have hs2 : HasSum (fun n : ℕ => TauCeti.Contour.residue F ((c - a - b) + n))
      (∑' n : ℕ, TauCeti.Contour.residue F ((c - a - b) + n)) := by
    have := hc3d.summable.neg
    simpa using this.hasSum
  have hM : Tendsto (fun N : ℕ => ⌈(N : ℝ) + θ - (c - a - b).re⌉₊) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b'
    refine ⟨⌈(b' : ℝ) + (c - a - b).re⌉₊, fun N hN => ?_⟩
    have h1 : ((⌈(b' : ℝ) + (c - a - b).re⌉₊ : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    have h2 := Nat.le_ceil ((b' : ℝ) + (c - a - b).re)
    have h3 := Nat.le_ceil ((N : ℝ) + θ - (c - a - b).re)
    have : (b' : ℝ) ≤ ⌈(N : ℝ) + θ - (c - a - b).re⌉₊ := by linarith
    exact_mod_cast this
  have hlim2 : Tendsto (fun N : ℕ => ∑ p ∈ P N, TauCeti.Contour.residue F p) atTop
      (𝓝 ((∑' n : ℕ, TauCeti.Contour.residue F n) +
        ∑' n : ℕ, TauCeti.Contour.residue F ((c - a - b) + n))) := by
    have h1 := (hs1.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have h2 := (hs2.tendsto_sum_nat).comp hM
    refine (h1.add h2).congr fun N => ?_
    rw [hsplit N]
    rfl
  have := tendsto_nhds_unique hlim2 hlim
  rw [this]
  ring

/-! ### Step C5: DLMF 15.8.4 (paper Eq. 514) -/

/-- In the lens `‖1 - y‖ < 1` the real part of `y` is positive. -/
private lemma re_pos_of_norm_one_sub_lt {y : ℂ} (hy1 : ‖1 - y‖ < 1) : 0 < y.re := by
  have h := Complex.re_le_norm (1 - y)
  simp only [Complex.sub_re, Complex.one_re] at h
  linarith

/-- **Gauss connection formula at unit argument, non-integer excess** (DLMF 15.8.4,
paper Eq. 514), for `y` in the lens `‖y‖ < 1`, `‖1 - y‖ < 1`. -/
theorem ordinaryHypergeometric_one_sub_eq_connection {a b c : ℂ} (ha : 0 < a.re)
    (hb : 0 < b.re) (hνpos : 0 < (c - a - b).re) (hν : ∀ k : ℤ, c - a - b ≠ k) {y : ℂ}
    (hy : ‖y‖ < 1) (hy1 : ‖1 - y‖ < 1) :
    ordinaryHypergeometric a b c (1 - y) =
      connReg a b c y + y ^ (c - a - b) * connSing a b c y := by
  have hyre : 0 < y.re := re_pos_of_norm_one_sub_lt hy1
  have hy0 : y ≠ 0 := fun h => by
    rw [h] at hyre
    simp at hyre
  have hmin : 0 < min a.re b.re := lt_min ha hb
  obtain ⟨σ, hσ, haσ, hbσ⟩ : ∃ σ : ℝ, σ < 0 ∧ -a.re < σ ∧ -b.re < σ :=
    ⟨-(min a.re b.re) / 2, by linarith, by linarith [min_le_left a.re b.re],
      by linarith [min_le_right a.re b.re]⟩
  have hσν : σ < (c - a - b).re := by linarith
  have h1 := ordinaryHypergeometric_one_sub_eq_mellinBarnes a b c hy1 hσ hσν haσ hbσ
  have h4 := integral_mbIntegrand_eq_neg_tsum_residue ha hb hνpos hν hy0 hyre hy hσ haσ hbσ
  have hc3c := hasSum_neg_residue_mbIntegrand_natCast ha hb hν hy0 hy
  have hc3d := hasSum_neg_residue_mbIntegrand_excess_add_natCast ha hb hνpos hν hy0 hy
    (Complex.mem_slitPlane_iff.2 (Or.inl hyre))
  have hS1 : ∑' n : ℕ, TauCeti.Contour.residue (mbIntegrand a b c y) n =
      -(Gamma a * Gamma b * Gamma (c - a - b) *
        ordinaryHypergeometric a b (1 - (c - a - b)) y) := by
    have h := hc3c.tsum_eq
    rw [tsum_neg] at h
    linear_combination -h
  have hS2 : ∑' n : ℕ, TauCeti.Contour.residue (mbIntegrand a b c y) (c - a - b + n) =
      -(Gamma (c - a) * Gamma (c - b) * Gamma (-(c - a - b)) * y ^ (c - a - b) *
        ordinaryHypergeometric (c - a) (c - b) (1 + (c - a - b)) y) := by
    have h := hc3d.tsum_eq
    rw [tsum_neg] at h
    linear_combination -h
  have hpi : (2 * (π : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hI : ∫ t : ℝ, mbIntegrand a b c y (σ + t * I) =
      -(2 * (π : ℂ)) * ((∑' n : ℕ, TauCeti.Contour.residue (mbIntegrand a b c y) n) +
        ∑' n : ℕ, TauCeti.Contour.residue (mbIntegrand a b c y) (c - a - b + n)) := by
    calc ∫ t : ℝ, mbIntegrand a b c y (σ + t * I)
        = (2 * (π : ℂ)) * ((2 * (π : ℂ))⁻¹ * ∫ t : ℝ, mbIntegrand a b c y (σ + t * I)) :=
          (mul_inv_cancel_left₀ hpi _).symm
      _ = _ := by rw [h4]; ring
  have hGa : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  have hGb : Gamma b ≠ 0 := Gamma_ne_zero_of_re_pos hb
  have hca : 0 < (c - a).re := by
    rw [show c - a = b + (c - a - b) by ring, Complex.add_re]
    linarith
  have hcb : 0 < (c - b).re := by
    rw [show c - b = a + (c - a - b) by ring, Complex.add_re]
    linarith
  have hGca : Gamma (c - a) ≠ 0 := Gamma_ne_zero_of_re_pos hca
  have hGcb : Gamma (c - b) ≠ 0 := Gamma_ne_zero_of_re_pos hcb
  rw [h1, hI, hS1, hS2]
  unfold connReg connSing connRegCoeff connSingCoeff
  field_simp
  ring

/-- **C5b.** Real-variable form of DLMF 15.8.4 on `0 < y < 1` (the form used in the paper). -/
theorem ordinaryHypergeometric_one_sub_eq_connection_ofReal {a b c : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hνpos : 0 < c - a - b) (hν : ∀ k : ℤ, c - a - b ≠ k) {y : ℝ} (hy0 : 0 < y)
    (hy1 : y < 1) :
    ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (1 - (y : ℂ)) =
      connReg (a : ℂ) (b : ℂ) (c : ℂ) (y : ℂ) +
        (y : ℂ) ^ ((c - a - b : ℝ) : ℂ) * connSing (a : ℂ) (b : ℂ) (c : ℂ) (y : ℂ) := by
  have ha' : 0 < (a : ℂ).re := by simpa using ha
  have hb' : 0 < (b : ℂ).re := by simpa using hb
  have hνC : 0 < ((c : ℂ) - a - b).re := by
    rw [show (c : ℂ) - a - b = ((c - a - b : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    exact hνpos
  have hν' : ∀ k : ℤ, (c : ℂ) - a - b ≠ k := by
    intro k h
    apply hν k
    have h' : ((c - a - b : ℝ) : ℂ) = ((k : ℤ) : ℂ) := by push_cast; linear_combination h
    exact_mod_cast h'
  have hy : ‖(y : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0]
    exact hy1
  have hy1' : ‖1 - (y : ℂ)‖ < 1 := by
    rw [show (1 : ℂ) - (y : ℂ) = ((1 - y : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have h := ordinaryHypergeometric_one_sub_eq_connection ha' hb' hνC hν' hy hy1'
  push_cast at h ⊢
  exact h

/-- **C6a.** `₂F₁(a, b; c; ·)` is analytic on the open unit disk when no parameter is a
nonpositive integer. -/
theorem analyticOnNhd_ordinaryHypergeometric {a b c : ℂ}
    (habc : ∀ n : ℕ, (n : ℂ) ≠ -a ∧ (n : ℂ) ≠ -b ∧ (n : ℂ) ≠ -c) :
    AnalyticOnNhd ℂ (ordinaryHypergeometric a b c) (Metric.ball (0 : ℂ) 1) :=
  TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b c

/-- **C6b.** The regular part of DLMF 15.8.4 is analytic on the unit disk (around `y = 0`). -/
theorem analyticOnNhd_connReg {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hν : ∀ k : ℤ, c - a - b ≠ k) :
    AnalyticOnNhd ℂ (connReg a b c) (Metric.ball (0 : ℂ) 1) :=
  analyticOnNhd_const.mul (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b (1 - (c - a - b)))

/-- **C6c.** The singular series of DLMF 15.8.4 is analytic on the unit disk. -/
theorem analyticOnNhd_connSing {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hνpos : 0 < (c - a - b).re) (hν : ∀ k : ℤ, c - a - b ≠ k) :
    AnalyticOnNhd ℂ (connSing a b c) (Metric.ball (0 : ℂ) 1) :=
  analyticOnNhd_const.mul
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (c - a) (c - b) (1 + (c - a - b)))

/-! ### Step C7: DLMF 15.8.10 (integer excess `ν = m`, logarithmic case) -/

/-- Finite part `∑_{k < m} (a)ₖ (b)ₖ (m - k - 1)! / k! · (-y)^k` of DLMF 15.8.10. -/
def connLogFinite (a b : ℂ) (m : ℕ) (y : ℂ) : ℂ :=
  ∑ k ∈ Finset.range m,
    (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval b * ((m - k - 1) ! : ℂ) / (k ! : ℂ) *
      (-y) ^ k

/-- Coefficient `(a + m)ₖ (b + m)ₖ / (k! (k + m)!)` of the logarithmic series of DLMF 15.8.10. -/
def connLogCoeff (a b : ℂ) (m k : ℕ) : ℂ :=
  (ascPochhammer ℂ k).eval (a + m) * (ascPochhammer ℂ k).eval (b + m) /
    ((k ! : ℂ) * ((k + m) ! : ℂ))

/-- Digamma combination `ψ(k+1) + ψ(k+m+1) - ψ(a+k+m) - ψ(b+k+m)` of DLMF 15.8.10. -/
def connLogDigamma (a b : ℂ) (m k : ℕ) : ℂ :=
  digamma (k + 1) + digamma (k + m + 1) - digamma (a + k + m) - digamma (b + k + m)

/-- The logarithmic series
`∑ₖ (a + m)ₖ (b + m)ₖ / (k! (k + m)!) yᵏ (log y - ψ(k+1) - ψ(k+m+1) + ψ(a+k+m) + ψ(b+k+m))`. -/
def connLogSeries (a b : ℂ) (m : ℕ) (y : ℂ) : ℂ :=
  ∑' k : ℕ, connLogCoeff a b m k * y ^ k * (log y - connLogDigamma a b m k)

/-! #### Helpers for the double pole -/

private lemma sin_eq_mul_dslope (w : ℂ) : Complex.sin w = w * dslope Complex.sin 0 w := by
  have := sub_smul_dslope Complex.sin 0 w
  simp only [sub_zero, smul_eq_mul, Complex.sin_zero] at this
  linear_combination -this

private lemma dslope_sin_zero_zero : dslope Complex.sin 0 0 = 1 := by
  rw [dslope_same]
  simp

private lemma analyticAt_dslope_sin (z : ℂ) : AnalyticAt ℂ (dslope Complex.sin 0) z :=
  (Complex.differentiable_sin.analyticAt z).dslope 0

private lemma dslope_sin_neg (w : ℂ) : dslope Complex.sin 0 (-w) = dslope Complex.sin 0 w := by
  by_cases hw : w = 0
  · simp [hw]
  · have hw' : -w ≠ 0 := neg_ne_zero.mpr hw
    rw [dslope_of_ne _ hw', dslope_of_ne _ hw, slope_def_field, slope_def_field]
    simp only [Complex.sin_neg, Complex.sin_zero, sub_zero]
    field_simp

private lemma hasDerivAt_dslope_sin_zero : HasDerivAt (dslope Complex.sin 0) 0 0 := by
  have h : HasDerivAt (dslope Complex.sin 0) (deriv (dslope Complex.sin 0) 0) 0 :=
    ((analyticAt_dslope_sin 0).differentiableAt).hasDerivAt
  have h2 : HasDerivAt (fun w => dslope Complex.sin 0 (-w))
      (deriv (dslope Complex.sin 0) 0 * (-1)) 0 := by
    have := HasDerivAt.comp (0 : ℂ) (h₂ := dslope Complex.sin 0) (h := fun w : ℂ => -w)
      (show HasDerivAt (dslope Complex.sin 0) (deriv (dslope Complex.sin 0) 0) (-(0 : ℂ)) by
        rw [neg_zero]; exact h) (hasDerivAt_neg (0 : ℂ))
    simpa [Function.comp_def] using this
  simp_rw [dslope_sin_neg] at h2
  have := h.unique h2
  have : deriv (dslope Complex.sin 0) 0 = 0 := by linear_combination this / 2
  rwa [this] at h

private lemma sin_pi_mul_eq (s : ℂ) (p : ℕ) :
    Complex.sin (π * s) = (-1) ^ p * (π * (s - p) * dslope Complex.sin 0 (π * (s - p))) := by
  have h1 : (π : ℂ) * s = π * (s - p) + p * π := by ring
  rw [h1, Complex.sin_antiperiodic.add_nat_mul_eq p, sin_eq_mul_dslope (π * (s - p))]

private lemma mbIntegrand_double_eq {a b : ℂ} (m n : ℕ) {y s : ℂ} (hs1 : 0 < (1 + s).re)
    (hs2 : 0 < (1 + s - m).re) :
    mbIntegrand a b (a + b + m) y s =
      (-1) ^ m * (Gamma (a + s) * Gamma (b + s) * y ^ s * (Gamma (1 + s))⁻¹ *
        (Gamma (1 + s - m))⁻¹ * (dslope Complex.sin 0 (π * (s - ((m + n : ℕ) : ℂ))) ^ 2)⁻¹) /
        (s - ((m + n : ℕ) : ℂ)) ^ (1 + 1) := by
  have hG1 : Gamma (1 + s) ≠ 0 := Gamma_ne_zero_of_re_pos hs1
  have hG2 : Gamma (1 + s - m) ≠ 0 := Gamma_ne_zero_of_re_pos hs2
  have h1 := Complex.Gamma_mul_Gamma_one_sub (-s)
  have h2 := Complex.Gamma_mul_Gamma_one_sub ((m : ℂ) - s)
  rw [show (1 : ℂ) - -s = 1 + s by ring] at h1
  rw [show (1 : ℂ) - ((m : ℂ) - s) = 1 + s - m by ring] at h2
  have e1 : Complex.sin (π * -s) = -Complex.sin (π * s) := by
    rw [mul_neg, Complex.sin_neg]
  have e2 : Complex.sin (π * ((m : ℂ) - s)) = -((-1) ^ m * Complex.sin (π * s)) := by
    have : (π : ℂ) * ((m : ℂ) - s) = -(π * s) + m * π := by ring
    rw [this, Complex.sin_antiperiodic.add_nat_mul_eq m, Complex.sin_neg]
    ring
  rw [e1] at h1
  rw [e2] at h2
  have g1 : Gamma (-s) = (π / -Complex.sin (π * s)) / Gamma (1 + s) := by
    rw [eq_div_iff hG1]; exact h1
  have g2 : Gamma (m - s) = (π / -((-1) ^ m * Complex.sin (π * s))) / Gamma (1 + s - m) := by
    rw [eq_div_iff hG2]; exact h2
  have hx := sin_pi_mul_eq s (m + n)
  unfold mbIntegrand
  rw [show a + b + (m : ℂ) - a - b - s = m - s by ring, g1, g2]
  set x := Complex.sin (π * s) with hxdef
  set D := dslope Complex.sin 0 (π * (s - ((m + n : ℕ) : ℂ))) with hD
  set u := s - ((m + n : ℕ) : ℂ) with hu
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs : ((-1 : ℂ) ^ (m + n)) * (-1) ^ (m + n) = 1 := by
    rw [← mul_pow]; norm_num
  have hm : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by
    rw [← mul_pow]; norm_num
  by_cases hq : u * D = 0
  · have hx0 : x = 0 := by rw [hx]; linear_combination ((-1 : ℂ) ^ (m + n) * π) * hq
    rw [hx0]
    rcases mul_eq_zero.mp hq with h | h
    · simp [h]
    · simp [h]
  · have hu0 : u ≠ 0 := left_ne_zero_of_mul hq
    have hD0 : D ≠ 0 := right_ne_zero_of_mul hq
    rw [hx]
    have hpow : ((-1 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hpow2 : ((-1 : ℂ) ^ (m + n)) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
    have e1 : ((-1 : ℂ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have e2 : ((-1 : ℂ) ^ (m + n)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e1, e2]
    ring

private lemma hasDerivAt_Gamma_digamma {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt Gamma (digamma z * Gamma z) z := by
  have h := (differentiableAt_Gamma z (ne_neg_natCast_of_re_pos hz)).hasDerivAt
  have hne := Gamma_ne_zero_of_re_pos hz
  convert h using 1
  rw [digamma_def, logDeriv_apply]
  field_simp

private lemma hasDerivAt_double_pole_factor {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (m n : ℕ)
    {y : ℂ} (hy0 : y ≠ 0) :
    HasDerivAt (fun s : ℂ => Gamma (a + s) * Gamma (b + s) * y ^ s * (Gamma (1 + s))⁻¹ *
        (Gamma (1 + s - m))⁻¹)
      ((Gamma (a + ((m + n : ℕ) : ℂ)) * Gamma (b + ((m + n : ℕ) : ℂ)) * y ^ ((m + n : ℕ) : ℂ) *
        (Gamma (1 + ((m + n : ℕ) : ℂ)))⁻¹ * (Gamma (1 + ((m + n : ℕ) : ℂ) - m))⁻¹) *
        (digamma (a + ((m + n : ℕ) : ℂ)) + digamma (b + ((m + n : ℕ) : ℂ)) + Complex.log y -
          digamma (1 + ((m + n : ℕ) : ℂ)) - digamma (1 + ((m + n : ℕ) : ℂ) - m)))
      ((m + n : ℕ) : ℂ) := by
  set p : ℂ := ((m + n : ℕ) : ℂ) with hp
  have hpre : 0 ≤ p.re := by simp [hp]; positivity
  have hpm : 0 < (1 + p - m).re := by
    simp [hp]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hpa : 0 < (a + p).re := by simp; linarith
  have hpb : 0 < (b + p).re := by simp; linarith
  have hp1 : 0 < (1 + p).re := by simp; linarith
  have hA : HasDerivAt (fun s : ℂ => Gamma (a + s)) (digamma (a + p) * Gamma (a + p)) p :=
    (hasDerivAt_Gamma_digamma hpa).comp_const_add a p
  have hB : HasDerivAt (fun s : ℂ => Gamma (b + s)) (digamma (b + p) * Gamma (b + p)) p :=
    (hasDerivAt_Gamma_digamma hpb).comp_const_add b p
  have hY : HasDerivAt (fun s : ℂ => y ^ s) (y ^ p * Complex.log y) p := by
    simpa using (hasDerivAt_id p).const_cpow (Or.inl hy0)
  have hC : HasDerivAt (fun s : ℂ => Gamma (1 + s)) (digamma (1 + p) * Gamma (1 + p)) p :=
    (hasDerivAt_Gamma_digamma hp1).comp_const_add 1 p
  have hD : HasDerivAt (fun s : ℂ => Gamma (1 + s - m))
      (digamma (1 + p - m) * Gamma (1 + p - m)) p := by
    have h1 : HasDerivAt (fun s : ℂ => 1 + s - m) 1 p :=
      ((hasDerivAt_id p).const_add 1).sub_const (m : ℂ)
    have := (hasDerivAt_Gamma_digamma hpm).comp p h1
    rw [mul_one] at this
    exact this
  have hGa := Gamma_ne_zero_of_re_pos hpa
  have hGb := Gamma_ne_zero_of_re_pos hpb
  have hG1 := Gamma_ne_zero_of_re_pos hp1
  have hG2 := Gamma_ne_zero_of_re_pos hpm
  have := (((hA.mul hB).mul hY).mul (hC.inv hG1)).mul (hD.inv hG2)
  convert this using 1
  simp only [Pi.mul_apply, Pi.inv_apply]
  field_simp
  ring


/-- **C7a.** Residue of the Mellin–Barnes integrand at the double pole `s = m + n` when
`c - a - b = m` (digamma appears as the logarithmic derivative of the analytic factor). -/
theorem residue_mbIntegrand_nat_double {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (m : ℕ)
    {y : ℂ} (hy : y ∈ slitPlane) (n : ℕ) :
    TauCeti.Contour.residue (mbIntegrand a b (a + b + m) y) ((m + n : ℕ) : ℂ) =
      (-1) ^ m * Gamma (a + m + n) * Gamma (b + m + n) / ((n ! : ℂ) * ((m + n) ! : ℂ)) *
        y ^ ((m + n : ℕ) : ℂ) * (log y - connLogDigamma a b m n) := by
  have hy0 : y ≠ 0 := slitPlane_ne_zero hy
  set p : ℂ := ((m + n : ℕ) : ℂ) with hp
  have hpa : 0 < (a + p).re := by simp [hp]; linarith [(Nat.cast_nonneg (m + n) : (0 : ℝ) ≤ _)]
  have hpb : 0 < (b + p).re := by simp [hp]; linarith [(Nat.cast_nonneg (m + n) : (0 : ℝ) ≤ _)]
  have hp1 : 0 < (1 + p).re := by simp [hp]; linarith [(Nat.cast_nonneg (m + n) : (0 : ℝ) ≤ _)]
  have hpm : 0 < (1 + p - m).re := by
    simp [hp]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  set K : ℂ → ℂ := fun s => Gamma (a + s) * Gamma (b + s) * y ^ s * (Gamma (1 + s))⁻¹ *
    (Gamma (1 + s - m))⁻¹ with hK
  set E : ℂ → ℂ := fun s => (dslope Complex.sin 0 (π * (s - p)) ^ 2)⁻¹ with hE
  set G : ℂ → ℂ := fun s => (-1) ^ m * (K s * E s) with hG
  have hKan : AnalyticAt ℂ K p := by
    have h1 : AnalyticAt ℂ (fun s : ℂ => Gamma (a + s)) p :=
      (analyticAt_Gamma_of_re_pos hpa).comp_of_eq (analyticAt_const.add analyticAt_id) rfl
    have h2 : AnalyticAt ℂ (fun s : ℂ => Gamma (b + s)) p :=
      (analyticAt_Gamma_of_re_pos hpb).comp_of_eq (analyticAt_const.add analyticAt_id) rfl
    have h3 : AnalyticAt ℂ (fun s : ℂ => y ^ s) p := analyticAt_const_cpow_of_ne hy0 p
    have h4 : AnalyticAt ℂ (fun s : ℂ => Gamma (1 + s)) p :=
      (analyticAt_Gamma_of_re_pos hp1).comp_of_eq (analyticAt_const.add analyticAt_id) rfl
    have h5 : AnalyticAt ℂ (fun s : ℂ => Gamma (1 + s - m)) p :=
      (analyticAt_Gamma_of_re_pos hpm).comp_of_eq
        ((analyticAt_const.add analyticAt_id).sub analyticAt_const) rfl
    exact ((((h1.mul h2).mul h3).mul (h4.inv (Gamma_ne_zero_of_re_pos hp1))).mul
      (h5.inv (Gamma_ne_zero_of_re_pos hpm)))
  have hD1 : dslope Complex.sin 0 (π * (p - p)) = 1 := by
    rw [sub_self, mul_zero, dslope_sin_zero_zero]
  have hEan : AnalyticAt ℂ E p := by
    have h1 : AnalyticAt ℂ (fun s : ℂ => dslope Complex.sin 0 (π * (s - p))) p :=
      (analyticAt_dslope_sin _).comp_of_eq
        (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)) rfl
    exact (h1.pow 2).inv (by simp only [Pi.pow_apply]; rw [hD1]; norm_num)
  have hGan : AnalyticAt ℂ G p := analyticAt_const.mul (hKan.mul hEan)
  have hev : mbIntegrand a b (a + b + m) y =ᶠ[𝓝[≠] p] fun s => G s / (s - p) ^ (1 + 1) := by
    have h1 : ∀ᶠ s : ℂ in 𝓝 p, 0 < (1 + s).re ∧ 0 < (1 + s - (m : ℂ)).re := by
      have o1 : IsOpen {s : ℂ | 0 < (1 + s).re} := isOpen_lt continuous_const (by fun_prop)
      have o2 : IsOpen {s : ℂ | 0 < (1 + s - (m : ℂ)).re} :=
        isOpen_lt continuous_const (by fun_prop)
      exact (o1.inter o2).mem_nhds ⟨hp1, hpm⟩
    filter_upwards [nhdsWithin_le_nhds h1] with s hs
    exact mbIntegrand_double_eq (a := a) (b := b) m n (y := y) hs.1 hs.2
  have hres := TauCeti.Contour.residue_congr_nhdsNE hev
  rw [hres, TauCeti.Contour.residue_div_sub_pow_of_analyticAt hGan 1, iteratedDeriv_one,
    Nat.factorial_one, Nat.cast_one, div_one]
  have hKd : HasDerivAt K ((K p) * (digamma (a + p) + digamma (b + p) + Complex.log y -
      digamma (1 + p) - digamma (1 + p - m))) p :=
    hasDerivAt_double_pole_factor ha hb m n hy0
  have hin : HasDerivAt (fun s : ℂ => (π : ℂ) * (s - p)) π p := by
    simpa using ((hasDerivAt_id p).sub_const p).const_mul (π : ℂ)
  have hD0 : HasDerivAt (fun s : ℂ => dslope Complex.sin 0 (π * (s - p))) 0 p := by
    have := HasDerivAt.comp p (h₂ := dslope Complex.sin 0)
      (show HasDerivAt (dslope Complex.sin 0) 0 ((π : ℂ) * (p - p)) by
        rw [sub_self, mul_zero]; exact hasDerivAt_dslope_sin_zero) hin
    rw [zero_mul] at this
    exact this
  have hEd : HasDerivAt E 0 p := by
    have := (hD0.pow 2).inv (by simp only [Pi.pow_apply]; rw [hD1]; norm_num)
    convert this using 1
    simp
  have hEp : E p = 1 := by simp only [hE]; rw [hD1]; norm_num
  have hGd := (hKd.mul hEd).const_mul ((-1 : ℂ) ^ m)
  rw [show deriv G p = _ from hGd.deriv, hEp]
  have hKp : K p = Gamma (a + p) * Gamma (b + p) * y ^ p * (Gamma (1 + p))⁻¹ *
    (Gamma (1 + p - m))⁻¹ := rfl
  have e1 : Gamma (1 + p) = ((m + n) ! : ℂ) := by
    rw [add_comm, hp, ← Complex.Gamma_nat_eq_factorial]
  have e2 : Gamma (1 + p - m) = (n ! : ℂ) := by
    rw [← Complex.Gamma_nat_eq_factorial]
    congr 1
    rw [hp]; push_cast; ring
  have e3 : a + p = a + m + n := by rw [hp]; push_cast; ring
  have e4 : b + p = b + m + n := by rw [hp]; push_cast; ring
  have e5 : 1 + p = n + m + 1 := by rw [hp]; push_cast; ring
  have e6 : 1 + p - m = n + 1 := by rw [hp]; push_cast; ring
  rw [hKp, e1, e2, mul_one, mul_zero, add_zero, connLogDigamma]
  have e7 : a + (n : ℂ) + m = a + m + n := by ring
  have e8 : b + (n : ℂ) + m = b + m + n := by ring
  rw [e3, e4, e6, e5, e7, e8]
  have hf1 : ((m + n) ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hf2 : (n ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp
  ring

/-! #### Helpers for the logarithmic case: summability of the series -/

/-- `(m+1)ₖ m! = (m+k)!`. -/
private lemma ascPochhammer_eval_succ_mul_factorial (m k : ℕ) :
    (ascPochhammer ℂ k).eval ((m : ℂ) + 1) * (m ! : ℂ) = ((m + k) ! : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, show m + (k + 1) = (m + k) + 1 by ring, Nat.factorial_succ]
    push_cast
    rw [← ih]
    ring

private lemma connLogCoeff_eq (a b : ℂ) (m k : ℕ) :
    connLogCoeff a b m k =
      ((m ! : ℂ))⁻¹ * ordinaryHypergeometricCoefficient (a + m) (b + m) ((m : ℂ) + 1) k := by
  have h := ascPochhammer_eval_succ_mul_factorial m k
  have hm : (m ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hmk : ((m + k) ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hp : (ascPochhammer ℂ k).eval ((m : ℂ) + 1) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    exact hmk h.symm
  have hk : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  unfold connLogCoeff ordinaryHypergeometricCoefficient
  rw [add_comm k m, ← h]
  field_simp

private lemma norm_digamma_add_natCast_le {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ‖digamma (s + k)‖ ≤ ‖digamma s‖ + k / s.re := by
  rw [digamma_apply_add_nat (ne_neg_natCast_of_re_pos hs) k]
  refine (norm_add_le _ _).trans ?_
  gcongr
  calc ‖∑ j ∈ Finset.range k, (s + (j : ℂ))⁻¹‖ ≤ ∑ j ∈ Finset.range k, ‖(s + (j : ℂ))⁻¹‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range k, (s.re)⁻¹ := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_inv]
        apply inv_anti₀ hs
        calc s.re ≤ (s + (j : ℂ)).re := by simp
          _ ≤ ‖s + (j : ℂ)‖ := Complex.re_le_norm _
    _ = k / s.re := by simp [div_eq_mul_inv]

private lemma exists_norm_connLogDigamma_le {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (m : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ k : ℕ, ‖connLogDigamma a b m k‖ ≤ A + B * k := by
  have h1 : (0 : ℝ) < (1 : ℂ).re := by simp
  have h2 : (0 : ℝ) < ((m : ℂ) + 1).re := by simp; positivity
  have h3 : 0 < (a + m).re := by simp; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have h4 : 0 < (b + m).re := by simp; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  refine ⟨‖digamma 1‖ + ‖digamma ((m : ℂ) + 1)‖ + ‖digamma (a + m)‖ + ‖digamma (b + m)‖,
    1 / (1 : ℂ).re + 1 / ((m : ℂ) + 1).re + 1 / (a + m).re + 1 / (b + m).re,
    by positivity, by positivity, fun k => ?_⟩
  have e1 := norm_digamma_add_natCast_le h1 k
  have e2 := norm_digamma_add_natCast_le h2 k
  have e3 := norm_digamma_add_natCast_le h3 k
  have e4 := norm_digamma_add_natCast_le h4 k
  unfold connLogDigamma
  rw [show (k : ℂ) + 1 = 1 + k by ring, show (k : ℂ) + m + 1 = ((m : ℂ) + 1) + k by ring,
    show a + (k : ℂ) + m = (a + m) + k by ring, show b + (k : ℂ) + m = (b + m) + k by ring]
  calc ‖digamma (1 + k) + digamma ((m + 1) + k) - digamma ((a + m) + k) -
        digamma ((b + m) + k)‖
      ≤ ‖digamma (1 + k)‖ + ‖digamma ((m + 1) + k)‖ + ‖digamma ((a + m) + k)‖ +
        ‖digamma ((b + m) + k)‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ _ := by
        rw [show (1 : ℂ) + k = 1 + k from rfl] at e1
        have := add_le_add (add_le_add (add_le_add e1 e2) e3) e4
        calc _ ≤ _ := this
          _ = _ := by ring

private lemma summable_poly_mul_connLogCoeff {a b : ℂ} (m : ℕ) {y : ℂ} (hy : ‖y‖ < 1)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Summable (fun k : ℕ => (A + B * k) * ‖connLogCoeff a b m k * y ^ k‖) := by
  set r : ℝ := ‖y‖ with hr
  set ρ : ℝ := (r + 1) / 2 with hρ
  have hr0 : 0 ≤ r := norm_nonneg y
  have hrρ : r < ρ := by rw [hρ]; linarith
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have hρ0 : 0 < ρ := by linarith
  set q : ℝ := r / ρ with hq
  have hq0 : 0 ≤ q := div_nonneg hr0 hρ0.le
  have hq1 : q < 1 := by rw [hq, div_lt_one hρ0]; exact hrρ
  have hsum : Summable (fun k : ℕ =>
      ‖ordinaryHypergeometricCoefficient (a + m) (b + m) ((m : ℂ) + 1) k • (ρ : ℂ) ^ k‖) :=
    TauCeti.summable_norm_ordinaryHypergeometricCoefficient_smul_pow _ _ _
      (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]; exact hρ1)
  have hlim : Filter.Tendsto (fun k : ℕ => (A + B * k) * q ^ k) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ => A * q ^ k) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul A
    have h2 : Filter.Tendsto (fun k : ℕ => B * ((k : ℝ) ^ 1 * q ^ k)) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
        (by rw [abs_of_nonneg hq0]; exact hq1)).const_mul B
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr fun k => ?_
    ring
  obtain ⟨M, hM⟩ := hlim.bddAbove_range
  have hM' : ∀ k : ℕ, (A + B * k) * q ^ k ≤ M := fun k => hM ⟨k, rfl⟩
  have hM0 : 0 ≤ M := le_trans (by positivity) (hM' 0)
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((hsum.mul_left (M * ((m ! : ℝ))⁻¹)))
  have hmf : (0 : ℝ) < (m ! : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hnorm : ‖connLogCoeff a b m k * y ^ k‖ =
      ((m ! : ℝ))⁻¹ * (‖ordinaryHypergeometricCoefficient (a + m) (b + m) ((m : ℂ) + 1) k‖ *
        r ^ k) := by
    rw [connLogCoeff_eq, norm_mul, norm_mul, norm_inv, norm_pow]
    simp [hr]
    ring
  have hnorm2 : ‖ordinaryHypergeometricCoefficient (a + m) (b + m) ((m : ℂ) + 1) k •
      (ρ : ℂ) ^ k‖ =
        ‖ordinaryHypergeometricCoefficient (a + m) (b + m) ((m : ℂ) + 1) k‖ * ρ ^ k := by
    rw [smul_eq_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hρ0]
  rw [hnorm, hnorm2]
  have hrk : r ^ k = q ^ k * ρ ^ k := by
    rw [← mul_pow, hq, div_mul_cancel₀ _ hρ0.ne']
  rw [hrk]
  have hC : 0 ≤ ‖ordinaryHypergeometricCoefficient (a + m) (b + m) ((m : ℂ) + 1) k‖ := norm_nonneg _
  have hmi : 0 ≤ ((m ! : ℝ))⁻¹ := by positivity
  calc (A + B * k) * (((m ! : ℝ))⁻¹ * (‖ordinaryHypergeometricCoefficient (a + m) (b + m)
        ((m : ℂ) + 1) k‖ * (q ^ k * ρ ^ k)))
      = ((A + B * k) * q ^ k) * (((m ! : ℝ))⁻¹ * (‖ordinaryHypergeometricCoefficient (a + m)
        (b + m) ((m : ℂ) + 1) k‖ * ρ ^ k)) := by ring
    _ ≤ M * (((m ! : ℝ))⁻¹ * (‖ordinaryHypergeometricCoefficient (a + m)
        (b + m) ((m : ℂ) + 1) k‖ * ρ ^ k)) :=
        mul_le_mul_of_nonneg_right (hM' k) (by positivity)
    _ = M * ((m ! : ℝ))⁻¹ * (‖ordinaryHypergeometricCoefficient (a + m) (b + m)
        ((m : ℂ) + 1) k‖ * ρ ^ k) := by ring

/-- Residue at the simple poles `s = n < m` when `c - a - b = m`. -/
private lemma residue_mbIntegrand_nat_simple {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (m : ℕ)
    {y : ℂ} (hy0 : y ≠ 0) {n : ℕ} (hn : n < m) :
    TauCeti.Contour.residue (mbIntegrand a b (a + b + m) y) n =
      -((-1) ^ n / n !) *
        (Gamma (a + n) * Gamma (b + n) * Gamma ((m : ℂ) - n) * y ^ (n : ℂ)) := by
  have pa : 0 < (a + (n : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have pb : 0 < (b + (n : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have pc : 0 < (a + b + (m : ℂ) - a - b - (n : ℂ)).re := by
    have : (n : ℝ) < m := by exact_mod_cast hn
    simp
    linarith
  have h1 : AnalyticAt ℂ (fun s : ℂ => Gamma (a + s)) n :=
    (analyticAt_Gamma_of_re_pos pa).comp_of_eq (analyticAt_const.add analyticAt_id) rfl
  have h2 : AnalyticAt ℂ (fun s : ℂ => Gamma (b + s)) n :=
    (analyticAt_Gamma_of_re_pos pb).comp_of_eq (analyticAt_const.add analyticAt_id) rfl
  have h3 : AnalyticAt ℂ (fun s : ℂ => Gamma (a + b + m - a - b - s)) n :=
    (analyticAt_Gamma_of_re_pos pc).comp_of_eq (analyticAt_const.sub analyticAt_id) rfl
  have h4 : AnalyticAt ℂ (fun s : ℂ => y ^ s) n := analyticAt_const_cpow_of_ne hy0 n
  have hA : AnalyticAt ℂ
      (fun s : ℂ => Gamma (a + s) * Gamma (b + s) * Gamma (a + b + m - a - b - s) * y ^ s)
      n := ((h1.mul h2).mul h3).mul h4
  have hm : mbIntegrand a b (a + b + m) y =
      fun s => Gamma (-s) *
        (Gamma (a + s) * Gamma (b + s) * Gamma (a + b + m - a - b - s) * y ^ s) := by
    funext s
    simp only [mbIntegrand]
    ring
  rw [hm, residue_gamma_neg_mul n hA]
  rw [show a + b + (m : ℂ) - a - b - n = (m : ℂ) - n by ring]

/-- **Gauss connection formula at unit argument, integer excess** (DLMF 15.8.10), ordinary form:
`₂F₁(a, b; a + b + m; 1 - y) / Γ(a + b + m)
   = (Γ(a + m) Γ(b + m))⁻¹ ∑_{k<m} (a)ₖ(b)ₖ(m-k-1)!/k! (-y)ᵏ
     - (-y)ᵐ / (Γ(a) Γ(b)) ∑ₖ (a+m)ₖ(b+m)ₖ/(k!(k+m)!) yᵏ (log y - ψ(k+1) - ψ(k+m+1)
                                                         + ψ(a+k+m) + ψ(b+k+m))`. -/
theorem ordinaryHypergeometric_one_sub_eq_connection_nat {a b : ℂ} (ha : 0 < a.re)
    (hb : 0 < b.re) (m : ℕ) {y : ℂ} (hy : ‖y‖ < 1) (hy1 : ‖1 - y‖ < 1) :
    ordinaryHypergeometric a b (a + b + m) (1 - y) =
      Gamma (a + b + m) *
        ((Gamma (a + m) * Gamma (b + m))⁻¹ * connLogFinite a b m y -
          (-y) ^ m / (Gamma a * Gamma b) * connLogSeries a b m y) := by
  have hyre : 0 < y.re := re_pos_of_norm_one_sub_lt hy1
  have hy0 : y ≠ 0 := fun h => by
    rw [h] at hyre
    simp at hyre
  have hmin : 0 < min a.re b.re := lt_min ha hb
  obtain ⟨σ, hσ, haσ, hbσ⟩ : ∃ σ : ℝ, σ < 0 ∧ -a.re < σ ∧ -b.re < σ :=
    ⟨-(min a.re b.re) / 2, by linarith, by linarith [min_le_left a.re b.re],
      by linarith [min_le_right a.re b.re]⟩
  have hνm : a + b + (m : ℂ) - a - b = (m : ℂ) := by ring
  have hνre : (a + b + (m : ℂ) - a - b).re = m := by rw [hνm]; simp
  have hσν : σ < (a + b + (m : ℂ) - a - b).re := by
    rw [hνre]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have h1 := ordinaryHypergeometric_one_sub_eq_mellinBarnes a b (a + b + m) hy1 hσ hσν haσ hbσ
  have hθν : ∀ k : ℤ, (a + b + (m : ℂ) - a - b).re ≠ 1 / 2 + k := by
    intro k hk
    rw [hνre] at hk
    have h2 : ((2 * (m : ℤ) : ℤ) : ℝ) = ((1 + 2 * k : ℤ) : ℝ) := by push_cast; linarith
    have h3 : (2 * (m : ℤ)) = 1 + 2 * k := by exact_mod_cast h2
    omega
  set F := mbIntegrand a b (a + b + m) y with hF
  set P : ℕ → Finset ℂ := fun N => (Finset.range (N + 1)).image (fun n : ℕ => (n : ℂ))
    with hPdef
  have hshift := fun N : ℕ => integral_mbIntegrand_shift_lines ha hb hy0 hyre hσ haσ hbσ hσν
    (θ := 1 / 2) (by norm_num) (by norm_num) hθν N (P N)
    (by
      intro p hp
      simp only [hPdef, Finset.mem_image, Finset.mem_range] at hp
      obtain ⟨n, hn, rfl⟩ := hp
      have : n ≤ N := by omega
      have h' : (n : ℝ) ≤ N := by exact_mod_cast this
      simp only [Complex.natCast_re]
      constructor <;> linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    (by
      intro s h1 h2 hs
      simp only [hPdef, Finset.mem_image, Finset.mem_range]
      rcases hs with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · refine ⟨n, ?_, rfl⟩
        simp only [Complex.natCast_re] at h2
        have : (n : ℝ) < N + 1 := by linarith
        exact_mod_cast this
      · refine ⟨m + n, ?_, by rw [hνm]; push_cast; ring⟩
        rw [hνm] at h2
        simp only [Complex.add_re, Complex.natCast_re] at h2
        have : ((m + n : ℕ) : ℝ) < N + 1 := by push_cast; linarith
        exact_mod_cast this)
  have htail := tendsto_integral_mbIntegrand_line_gen ha hb (θ := 1 / 2) (by norm_num)
    (by norm_num) hθν hy0 hyre hy
  have hpi : (2 * (π : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hlim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), TauCeti.Contour.residue F n)
      atTop (𝓝 ((2 * (π : ℂ))⁻¹ * (0 - ∫ t : ℝ, F (σ + t * I)))) := by
    have h := (htail.sub_const (∫ t : ℝ, F (σ + t * I))).const_mul (2 * (π : ℂ))⁻¹
    refine h.congr fun N => ?_
    rw [hshift N, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul, hPdef]
    simp only
    rw [Finset.sum_image]
    intro i _ j _ h
    have h' : (i : ℂ) = j := h
    exact_mod_cast h'
  have hma : 0 < (a + (m : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hmb : 0 < (b + (m : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have ha' : ∀ j : ℕ, a ≠ -(j : ℂ) := ne_neg_natCast_of_re_pos ha
  have hb' : ∀ j : ℕ, b ≠ -(j : ℂ) := ne_neg_natCast_of_re_pos hb
  have ham : ∀ j : ℕ, a + (m : ℂ) ≠ -(j : ℂ) := ne_neg_natCast_of_re_pos hma
  have hbm : ∀ j : ℕ, b + (m : ℂ) ≠ -(j : ℂ) := ne_neg_natCast_of_re_pos hmb
  set C0 : ℂ := (-1) ^ m * Gamma (a + m) * Gamma (b + m) * y ^ m with hC0
  set t : ℕ → ℂ := fun k => connLogCoeff a b m k * y ^ k *
    (log y - connLogDigamma a b m k) with ht
  have hres_k : ∀ k : ℕ, TauCeti.Contour.residue F ((m + k : ℕ) : ℂ) = C0 * t k := by
    intro k
    rw [hF, residue_mbIntegrand_nat_double ha hb m (Complex.mem_slitPlane_iff.2 (Or.inl hyre)) k,
      Gamma_add_natCast_eq (a + m) ham k, Gamma_add_natCast_eq (b + m) hbm k, cpow_natCast,
      pow_add]
    have hk : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hmk : ((k + m) ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hf : ((m + k) ! : ℂ) = ((k + m) ! : ℂ) := by rw [Nat.add_comm]
    rw [hf]
    simp only [ht, hC0, connLogCoeff]
    field_simp
  obtain ⟨A, B, hA, hB, hD⟩ := exists_norm_connLogDigamma_le ha hb m
  have hts : Summable t := by
    refine Summable.of_norm_bounded
      (summable_poly_mul_connLogCoeff (a := a) (b := b) m hy (‖log y‖ + A) B (by positivity) hB)
      (fun k => ?_)
    simp only [ht]
    rw [norm_mul]
    have h1 : ‖log y - connLogDigamma a b m k‖ ≤ (‖log y‖ + A) + B * k :=
      (norm_sub_le _ _).trans (by linarith [hD k])
    calc ‖connLogCoeff a b m k * y ^ k‖ * ‖log y - connLogDigamma a b m k‖
        ≤ ‖connLogCoeff a b m k * y ^ k‖ * ((‖log y‖ + A) + B * k) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = _ := by ring
  have hsplitK : ∀ K : ℕ, ∑ n ∈ Finset.range (K + m + 1), TauCeti.Contour.residue F n =
      ∑ n ∈ Finset.range m, TauCeti.Contour.residue F n +
        ∑ k ∈ Finset.range (K + 1), C0 * t k := by
    intro K
    rw [show K + m + 1 = m + (K + 1) by ring, Finset.sum_range_add]
    congr 1
    exact Finset.sum_congr rfl fun k _ => hres_k k
  have hlimK := hlim.comp (tendsto_add_atTop_nat m)
  have hlim2 : Tendsto (fun K : ℕ => ∑ n ∈ Finset.range (K + m + 1),
      TauCeti.Contour.residue F n) atTop
      (𝓝 (∑ n ∈ Finset.range m, TauCeti.Contour.residue F n + C0 * ∑' k, t k)) := by
    have h := (((hts.mul_left C0).hasSum.tendsto_sum_nat).comp
      (tendsto_add_atTop_nat 1)).const_add (∑ n ∈ Finset.range m, TauCeti.Contour.residue F n)
    rw [tsum_mul_left] at h
    refine h.congr fun K => ?_
    rw [hsplitK K]
    rfl
  have hid := tendsto_nhds_unique hlimK hlim2
  have hfin : ∑ n ∈ Finset.range m, TauCeti.Contour.residue F n =
      -(Gamma a * Gamma b * connLogFinite a b m y) := by
    rw [connLogFinite, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_range] at hn
    have e : ((m - n - 1 : ℕ) : ℂ) + 1 = (m : ℂ) - n := by
      have h1 : m - n - 1 + 1 = m - n := by omega
      have h2 : ((m - n - 1 + 1 : ℕ) : ℂ) = ((m - n : ℕ) : ℂ) := by rw [h1]
      rw [Nat.cast_sub hn.le] at h2
      rw [Nat.cast_add, Nat.cast_one] at h2
      exact h2
    have hG : Gamma ((m : ℂ) - n) = ((m - n - 1) ! : ℂ) := by
      rw [← e]; exact Complex.Gamma_nat_eq_factorial _
    rw [hF, residue_mbIntegrand_nat_simple ha hb m hy0 hn, Gamma_add_natCast_eq a ha' n,
      Gamma_add_natCast_eq b hb' n, cpow_natCast, hG, neg_pow]
    ring
  have hint : ∫ t : ℝ, F (σ + t * I) = -(2 * (π : ℂ)) *
      (∑ n ∈ Finset.range m, TauCeti.Contour.residue F n + C0 * ∑' k, t k) := by
    rw [← hid]
    have h2 : (2 * (π : ℂ)) * ((2 * (π : ℂ))⁻¹ * (0 - ∫ t : ℝ, F (σ + t * I))) =
        0 - ∫ t : ℝ, F (σ + t * I) := by
      rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
    linear_combination h2
  rw [h1]
  show Gamma (a + b + m) * (2 * π * Gamma a * Gamma b * Gamma (a + b + m - a) *
    Gamma (a + b + m - b))⁻¹ * ∫ t : ℝ, F (σ + t * I) = _
  rw [hint, hfin, show a + b + (m : ℂ) - a = b + m by ring,
    show a + b + (m : ℂ) - b = a + m by ring]
  have hGa : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  have hGb : Gamma b ≠ 0 := Gamma_ne_zero_of_re_pos hb
  have hGam : Gamma (a + m) ≠ 0 := Gamma_ne_zero_of_re_pos hma
  have hGbm : Gamma (b + m) ≠ 0 := Gamma_ne_zero_of_re_pos hmb
  have hpi' : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hS : connLogSeries a b m y = ∑' k, t k := rfl
  rw [hS, hC0, neg_pow y m]
  field_simp
  ring

/-- **C7b.** Analytic structure of the logarithmic case: a function analytic at `y = 0` plus
`yᵐ log y` times a function analytic at `y = 0` whose value there is
`-(-1)ᵐ Γ(a + b + m) / (Γ(a) Γ(b) m!)`. -/
theorem exists_analytic_log_decomposition {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (m : ℕ) :
    ∃ A B : ℂ → ℂ, AnalyticOnNhd ℂ A (Metric.ball 0 1) ∧ AnalyticOnNhd ℂ B (Metric.ball 0 1) ∧
      B 0 = -((-1) ^ m * Gamma (a + b + m) / (Gamma a * Gamma b * (m ! : ℂ))) ∧
      ∀ y : ℂ, ‖y‖ < 1 → ‖1 - y‖ < 1 →
        ordinaryHypergeometric a b (a + b + m) (1 - y) = A y + y ^ m * log y * B y := by
  obtain ⟨A0, B0, hA0, hB0, hD⟩ := exists_norm_connLogDigamma_le ha hb m
  set S2 : ℂ → ℂ := fun y => ∑' k : ℕ, connLogCoeff a b m k * connLogDigamma a b m k * y ^ k
    with hS2def
  have hGa : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  have hGb : Gamma b ≠ 0 := Gamma_ne_zero_of_re_pos hb
  have hmf : (m ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  -- norm summability
  have hsum1 : ∀ {y : ℂ}, ‖y‖ < 1 → Summable (fun k : ℕ => connLogCoeff a b m k * y ^ k) := by
    intro y hy
    have := summable_poly_mul_connLogCoeff (a := a) (b := b) m hy 1 0 zero_le_one le_rfl
    refine Summable.of_norm ?_
    simpa using this
  have hnsum2 : ∀ {y : ℂ}, ‖y‖ < 1 →
      Summable (fun k : ℕ => ‖connLogCoeff a b m k * connLogDigamma a b m k * y ^ k‖) := by
    intro y hy
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
      (summable_poly_mul_connLogCoeff (a := a) (b := b) m hy A0 B0 hA0 hB0)
    calc ‖connLogCoeff a b m k * connLogDigamma a b m k * y ^ k‖
        = ‖connLogCoeff a b m k * y ^ k‖ * ‖connLogDigamma a b m k‖ := by
          rw [← norm_mul]; congr 1; ring
      _ ≤ ‖connLogCoeff a b m k * y ^ k‖ * (A0 + B0 * k) :=
          mul_le_mul_of_nonneg_left (hD k) (norm_nonneg _)
      _ = _ := by ring
  have hsum2 : ∀ {y : ℂ}, ‖y‖ < 1 →
      Summable (fun k : ℕ => connLogCoeff a b m k * connLogDigamma a b m k * y ^ k) :=
    fun hy => Summable.of_norm (hnsum2 hy)
  -- the series in terms of S1 and S2
  have hS1eq : ∀ {y : ℂ}, ‖y‖ < 1 → ∑' k : ℕ, connLogCoeff a b m k * y ^ k =
      ((m ! : ℂ))⁻¹ * ordinaryHypergeometric (a + m) (b + m) ((m : ℂ) + 1) y := by
    intro y hy
    have h := (TauCeti.hasSum_ordinaryHypergeometric (x := y) (a + m) (b + m) ((m : ℂ) + 1)
      hy).mul_left ((m ! : ℂ))⁻¹
    refine (HasSum.tsum_eq ?_)
    convert h using 1
    funext k
    rw [connLogCoeff_eq, smul_eq_mul]
    ring
  have hSeries : ∀ {y : ℂ}, ‖y‖ < 1 → connLogSeries a b m y =
      log y * (((m ! : ℂ))⁻¹ * ordinaryHypergeometric (a + m) (b + m) ((m : ℂ) + 1) y) - S2 y := by
    intro y hy
    rw [← hS1eq hy, connLogSeries, hS2def, ← tsum_mul_left, ← Summable.tsum_sub
      ((hsum1 hy).mul_left _) (hsum2 hy)]
    refine tsum_congr fun k => ?_
    ring
  -- analyticity of S2
  have hS2diff : DifferentiableOn ℂ S2 (Metric.ball (0 : ℂ) 1) := by
    intro y0 hy0
    have hy0' : ‖y0‖ < 1 := by simpa using hy0
    set r : ℝ := (‖y0‖ + 1) / 2 with hr
    have hr0 : 0 ≤ ‖y0‖ := norm_nonneg _
    have hy0r : ‖y0‖ < r := by rw [hr]; linarith
    have hr1 : r < 1 := by rw [hr]; linarith
    have hrnorm : ‖(r : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      exact hr1
    have hd : DifferentiableOn ℂ S2 (Metric.ball (0 : ℂ) r) := by
      refine differentiableOn_tsum_of_summable_norm
        (u := fun k : ℕ => ‖connLogCoeff a b m k * connLogDigamma a b m k * (r : ℂ) ^ k‖)
        (hnsum2 hrnorm) (fun k => ?_) Metric.isOpen_ball (fun k w hw => ?_)
      · exact (differentiable_const _ |>.mul (differentiable_pow k)).differentiableOn
      · have hw' : ‖w‖ < r := by simpa using hw
        have hr' : ‖connLogCoeff a b m k * connLogDigamma a b m k * (r : ℂ) ^ k‖ =
            ‖connLogCoeff a b m k‖ * ‖connLogDigamma a b m k‖ * r ^ k := by
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by linarith)]
        rw [hr', norm_mul, norm_mul, norm_pow]
        gcongr
    exact (hd.differentiableAt
      (Metric.isOpen_ball.mem_nhds (by simpa using hy0r))).differentiableWithinAt
  refine ⟨fun y => Gamma (a + b + m) * ((Gamma (a + m) * Gamma (b + m))⁻¹ * connLogFinite a b m y +
      (-y) ^ m / (Gamma a * Gamma b) * S2 y),
    fun y => -((-1) ^ m * Gamma (a + b + m) / (Gamma a * Gamma b * (m ! : ℂ))) *
      ordinaryHypergeometric (a + m) (b + m) ((m : ℂ) + 1) y, ?_, ?_, ?_, ?_⟩
  · refine DifferentiableOn.analyticOnNhd ?_ Metric.isOpen_ball
    have hfin : Differentiable ℂ (connLogFinite a b m) := by
      unfold connLogFinite
      fun_prop
    exact (differentiableOn_const _).mul (((hfin.differentiableOn.const_mul _).add
      (((differentiable_neg.pow m).differentiableOn.div_const _).mul hS2diff)))
  · exact analyticOnNhd_const.mul (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (a + m) (b + m)
      ((m : ℂ) + 1))
  · simp
  · intro y hy hy1
    rw [ordinaryHypergeometric_one_sub_eq_connection_nat ha hb m hy hy1, hSeries hy]
    have hGam : Gamma (a + m) ≠ 0 := Gamma_ne_zero_of_re_pos (by
      simp only [Complex.add_re, Complex.natCast_re]
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    have hGbm : Gamma (b + m) ≠ 0 := Gamma_ne_zero_of_re_pos (by
      simp only [Complex.add_re, Complex.natCast_re]
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    rw [neg_pow y m]
    field_simp
    ring

/-! ### Step C8: Euler's transformation (DLMF 15.8.1), used in `Decomposition` -/

/-- Shifting the line of the Mellin–Barnes integral by the excess `ν = c - a - b` turns the
integrand for `(a, b, c)` into `y ^ ν` times the integrand for `(c - a, c - b, c)`. -/
private lemma mbIntegrand_shift (a b c : ℂ) {y : ℂ} (hy0 : y ≠ 0) (s' : ℂ) :
    mbIntegrand a b c y (c - a - b + s') =
      y ^ (c - a - b) * mbIntegrand (c - a) (c - b) c y s' := by
  unfold mbIntegrand
  rw [show a + (c - a - b + s') = c - b + s' by ring,
    show b + (c - a - b + s') = c - a + s' by ring,
    show c - a - b - (c - a - b + s') = -s' by ring,
    show c - (c - a) - (c - b) - s' = -(c - a - b + s') by ring, cpow_add _ _ hy0]
  ring

private lemma integral_mbIntegrand_shift (a b c : ℂ) {y : ℂ} (hy0 : y ≠ 0) (σ : ℝ) :
    ∫ t : ℝ, mbIntegrand a b c y (σ + t * I) =
      y ^ (c - a - b) * ∫ t : ℝ, mbIntegrand (c - a) (c - b) c y
        (((σ - (c - a - b).re : ℝ) : ℂ) + t * I) := by
  have h : ∀ t : ℝ, mbIntegrand a b c y (σ + t * I) =
      y ^ (c - a - b) * mbIntegrand (c - a) (c - b) c y
        (((σ - (c - a - b).re : ℝ) : ℂ) + ((t - (c - a - b).im : ℝ) : ℂ) * I) := by
    intro t
    rw [← mbIntegrand_shift a b c hy0]
    congr 1
    apply Complex.ext <;> simp
  simp_rw [h]
  rw [MeasureTheory.integral_const_mul]
  have h2 := MeasureTheory.integral_sub_right_eq_self (μ := MeasureTheory.volume)
    (fun t : ℝ => mbIntegrand (c - a) (c - b) c y (((σ - (c - a - b).re : ℝ) : ℂ) + t * I))
    (c - a - b).im
  rw [h2]

/-- **Euler's transformation** `₂F₁(a, b; c; z) = (1 - z)^(c - a - b) ₂F₁(c - a, c - b; c; z)`
on the unit disk (DLMF 15.8.1), for `0 < Re a < Re c` and `0 < Re b < Re c` (the hypotheses of
the two Euler-integral Pfaff steps; the identity holds in general by analytic continuation). -/
theorem ordinaryHypergeometric_eq_one_sub_cpow_mul {a b c : ℂ} (ha : 0 < a.re)
    (hac : a.re < c.re) (hb : 0 < b.re) (hbc : b.re < c.re) {z : ℂ} (hz : ‖z‖ < 1) :
    ordinaryHypergeometric a b c z =
      (1 - z) ^ (c - a - b) * ordinaryHypergeometric (c - a) (c - b) c z := by
  have hy1 : ‖1 - (1 - z)‖ < 1 := by rwa [sub_sub_cancel]
  have hy0 : (1 - z) ≠ 0 := by
    intro h
    have : z = 1 := by linear_combination -h
    rw [this] at hz
    simp at hz
  have hm : max (-a.re) (-b.re) < min 0 (c - a - b).re := by
    refine lt_min (max_lt (by linarith) (by linarith)) (max_lt ?_ ?_)
    · rw [Complex.sub_re, Complex.sub_re]; linarith
    · rw [Complex.sub_re, Complex.sub_re]; linarith
  set σ : ℝ := (max (-a.re) (-b.re) + min 0 (c - a - b).re) / 2 with hσdef
  have hσ1 : max (-a.re) (-b.re) < σ := by rw [hσdef]; linarith
  have hσ2 : σ < min 0 (c - a - b).re := by rw [hσdef]; linarith
  have haσ : -a.re < σ := lt_of_le_of_lt (le_max_left _ _) hσ1
  have hbσ : -b.re < σ := lt_of_le_of_lt (le_max_right _ _) hσ1
  have hσ0 : σ < 0 := lt_of_lt_of_le hσ2 (min_le_left _ _)
  have hσν : σ < (c - a - b).re := lt_of_lt_of_le hσ2 (min_le_right _ _)
  have h1 := ordinaryHypergeometric_one_sub_eq_mellinBarnes a b c hy1 hσ0 hσν haσ hbσ
  rw [sub_sub_cancel] at h1
  have hνre : (c - a - b).re = c.re - a.re - b.re := by simp
  have h2 := ordinaryHypergeometric_one_sub_eq_mellinBarnes (c - a) (c - b) c hy1
    (σ := σ - (c - a - b).re) (by linarith) (by simp; linarith) (by simp; linarith)
    (by simp; linarith)
  rw [sub_sub_cancel] at h2
  rw [h1, h2, integral_mbIntegrand_shift a b c hy0 σ,
    show c - (c - a) = a by ring, show c - (c - b) = b by ring]
  have hGa : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  have hGb : Gamma b ≠ 0 := Gamma_ne_zero_of_re_pos hb
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  generalize (∫ t : ℝ, mbIntegrand (c - a) (c - b) c (1 - z)
    (((σ - (c - a - b).re : ℝ) : ℂ) + t * I)) = J
  field_simp

end Pizzetti.Limb
