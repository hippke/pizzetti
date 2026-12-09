import Pizzetti.Exact.AppellF1
import Pizzetti.Limb.Connection
import Pizzetti.Contact.JRemainder
import Pizzetti.Contact.CertifiedPieces

/-!
# Track 4 → Track 5 bridge: discharging the identification hypotheses `hrep`

* `P_alpha_eq_PlimbSeries`: `P_alpha (2γ) z p = PlimbSeries γ z p` across the limb
  (from Track 3's `P_alpha_limb_series` through the real/complex `H_j` bridge).
* `P_alpha_eq_PintSeries`: `P_alpha (2γ) z p = PintSeries γ z p` inside the disk
  (from Track 3's `P_alpha_interior_series` through the `G_j` bridge).
* `connectionSplit_Hfun_nonint`, `connectionSplit_Hfun_nat`: the `ConnectionSplit` of
  `𝓕_j = Hfun γ j` about argument `1`, from Track 4's connection formulas (DLMF 15.8.4 and
  15.8.10). Both lens identities are extended from the lens `‖y‖ < 1, ‖1-y‖ < 1` to the right
  half-disk by the identity theorem (`Hfun_eq_of_lens_gen`).
-/

noncomputable section

open MeasureTheory Set Finset
open Pizzetti.Limb (ordinaryHypergeometric_one_sub_eq_connection
  ordinaryHypergeometric_one_sub_eq_connection_nat connReg connSing connRegCoeff connSingCoeff)

namespace Pizzetti.Contact

/-! ### Real Beta function as a complex Beta integral -/

/-- The complex Beta integral `B(1/2, v)` at a positive real `v` is the real `beta`. -/
theorem betaIntegral_half_ofReal {v : ℝ} (hv : 0 < v) :
    Complex.betaIntegral (1 / 2 : ℂ) (v : ℂ) =
      ((ProbabilityTheory.beta (1 / 2) v : ℝ) : ℂ) := by
  have hu : (0 : ℝ) < ((1 / 2 : ℂ)).re := by norm_num
  have hv' : (0 : ℝ) < ((v : ℂ)).re := by simpa using hv
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hu hv']
  have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have hs : (1 / 2 : ℂ) + (v : ℂ) = ((1 / 2 + v : ℝ) : ℂ) := by push_cast; ring_nf
  unfold ProbabilityTheory.beta
  rw [hs, h12, Complex.Gamma_ofReal (1 / 2), Complex.Gamma_ofReal v,
    Complex.Gamma_ofReal (1 / 2 + v)]
  norm_cast

/-- Real form of the limb bridge: `H_j(k) = B(1/2, γ+2+j) ₂F₁(1/2, 1/2; γ+5/2+j; k)` for real
`0 < k < 1`. -/
theorem Hreal_eq_beta_mul_hypergeometric {γ : ℝ} (hγ : -1 < γ) (j : ℕ) {k : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) :
    Hreal γ j k = ProbabilityTheory.beta (1 / 2) (γ + 2 + (j : ℝ)) *
      ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) (γ + 5 / 2 + (j : ℝ)) k := by
  have hv : (0 : ℝ) < γ + 2 + (j : ℝ) := by
    have := (Nat.cast_nonneg (α := ℝ) j); linarith
  have h1 := Hfun_ofReal hγ j (k := k) hk1.le
  have hnorm : ‖(k : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk0]; exact hk1
  have h2 := Hfun_eq_beta_mul_hypergeometric hγ j hnorm
  have hB : Complex.betaIntegral (1 / 2 : ℂ) ((γ : ℂ) + 2 + (j : ℂ)) =
      ((ProbabilityTheory.beta (1 / 2) (γ + 2 + (j : ℝ)) : ℝ) : ℂ) := by
    rw [show (γ : ℂ) + 2 + (j : ℂ) = ((γ + 2 + (j : ℝ) : ℝ) : ℂ) by push_cast; ring_nf]
    exact betaIntegral_half_ofReal hv
  have hF := Pizzetti.Exact.ofReal_ordinaryHypergeometric (1 / 2) (1 / 2) (γ + 5 / 2 + (j : ℝ)) k
  push_cast at hF
  have key : ((Hreal γ j k : ℝ) : ℂ) =
      ((ProbabilityTheory.beta (1 / 2) (γ + 2 + (j : ℝ)) *
        ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) (γ + 5 / 2 + (j : ℝ)) k : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← hB, hF, ← h1, h2]
  exact_mod_cast key

/-- Real form of the interior bridge: `G_j(κ) = ₂F₁(-γ-1-j, 1/2; 1; κ)` for real `0 ≤ κ < 1`. -/
theorem Greal_eq_ordinaryHypergeometric {γ : ℝ} (hγ : -1 < γ) (j : ℕ) {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) :
    Greal γ j κ = ordinaryHypergeometric (-(γ + 1 + (j : ℝ))) (1 / 2 : ℝ) 1 κ := by
  have h1 := Gfun_ofReal hγ j (κ := κ) hκ1.le
  have hnorm : ‖(κ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ0]; exact hκ1
  have h2 := Gfun_eq_hypergeometric γ j hnorm
  have hF := Pizzetti.Exact.ofReal_ordinaryHypergeometric (-(γ + 1 + (j : ℝ))) (1 / 2) 1 κ
  push_cast at hF
  have key : ((Greal γ j κ : ℝ) : ℂ) =
      ((ordinaryHypergeometric (-(γ + 1 + (j : ℝ))) (1 / 2 : ℝ) 1 κ : ℝ) : ℂ) := by
    rw [hF, ← h1, h2]
  exact_mod_cast key

/-! ### Item 1: the limb identification -/

/-- **Item 1.** Across the limb, `P_alpha (2γ) z p = PlimbSeries γ z p`
(discharges `hrep` of `thm_contact_first`, `thm_contact_middleK`, `thm_contact_secondExt`). -/
theorem P_alpha_eq_PlimbSeries {γ z p : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hpz : p < z)
    (h1 : 1 - p < z) (h2 : z < 1 + p) :
    P_alpha (2 * γ) z p = PlimbSeries γ z p := by
  have hs := Pizzetti.Exact.P_alpha_limb_series (α := 2 * γ) (by linarith) hp hpz h1 h2
  have hzp0 : 0 < z - p := by linarith
  have hz : 0 < z := by linarith
  have hpos4 : 0 < 4 * z * p := mul_pos (mul_pos (by norm_num) hz) hp
  have hx0 : 0 < xVar z p := by unfold xVar; nlinarith
  have hk0 : 0 < kVar z p := by unfold kVar; exact div_pos hx0 hpos4
  have hk1 : kVar z p < 1 := by
    unfold kVar
    rw [div_lt_one hpos4]
    unfold xVar
    nlinarith [mul_pos (by linarith : (0 : ℝ) < z + p - 1) (by linarith : (0 : ℝ) < z + p + 1)]
  have hsum : HasSum (fun j : ℕ => PiLimb γ z p * (zetaCoeff z p j * Hreal γ j (kVar z p)))
      (P_alpha (2 * γ) z p) := by
    convert hs using 1
    funext j
    rw [Hreal_eq_beta_mul_hypergeometric (by linarith) j hk0 hk1]
    have e2 : (2 * γ + 5) / 2 + (j : ℝ) = γ + 5 / 2 + (j : ℝ) := by ring_nf
    have e1 : 2 * γ / 2 = γ := by ring_nf
    have e3 : 2 * γ + 2 = 2 * (γ + 1) := by ring_nf
    rw [e2, e1]
    unfold PiLimb
    ring_nf
  unfold PlimbSeries
  rw [← tsum_mul_left]
  exact hsum.tsum_eq.symm

/-! ### Item 2: the interior identification -/

/-- **Item 2.** Inside the occulter's disk, `P_alpha (2γ) z p = PintSeries γ z p`
(discharges `hrep` of `thm_contact_middleKappa`, `thm_contact_secondInt`). -/
theorem P_alpha_eq_PintSeries {γ z p : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hpz : p < z)
    (hzp : z + p < 1) :
    P_alpha (2 * γ) z p = PintSeries γ z p := by
  have hs := Pizzetti.Exact.P_alpha_interior_series (α := 2 * γ) (by linarith) hp hpz hzp
  have hzp0 : 0 < z - p := by linarith
  have hz : 0 < z := by linarith
  have hx0 : 0 < xVar z p := by unfold xVar; nlinarith
  have hpos4 : 0 < 4 * z * p := mul_pos (mul_pos (by norm_num) hz) hp
  have hκ0 : 0 < kappaVar z p := by
    unfold kappaVar; exact div_pos hpos4 hx0
  have hκ1 : kappaVar z p < 1 := by
    unfold kappaVar
    rw [div_lt_one hx0]
    unfold xVar
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - (z + p)) (by linarith : (0 : ℝ) < 1 + (z + p))]
  have hsum : HasSum (fun j : ℕ =>
      PiInt γ z p * (zetaCoeff z p j * (Real.pi * Greal γ j (kappaVar z p))))
      (P_alpha (2 * γ) z p) := by
    convert hs using 1
    funext j
    rw [Greal_eq_ordinaryHypergeometric (by linarith) j hκ0.le hκ1]
    have e1 : -(2 * γ) / 2 - 1 - (j : ℝ) = -(γ + 1 + (j : ℝ)) := by ring_nf
    rw [e1]
    unfold PiInt
    ring_nf
  unfold PintSeries
  rw [← tsum_mul_left]
  exact hsum.tsum_eq.symm


/-- A non-integer real is not a non-positive integer. -/
theorem nat_ne_neg_of_int (c : ℝ) (hc : ∀ k : ℤ, c ≠ k) : ∀ kn : ℕ, (kn : ℝ) ≠ -c :=
  fun kn h => hc (-(kn : ℤ)) (by push_cast; linarith)

/-! ### Item 3–4 infrastructure: real Gauss coefficients as `ℂ`-series -/

/-- Casting the rising factorial polynomial at a real point to `ℂ`. -/
private lemma ascPochhammer_eval_ofReal_cast' (n : ℕ) (x : ℝ) :
    (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (x : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    push_cast
    rw [ih]

/-- The real Gauss coefficient, cast to `ℂ`, is the complex one. -/
theorem coeff_ofReal (a b c : ℝ) (n : ℕ) :
    ((ordinaryHypergeometricCoefficient a b c n : ℝ) : ℂ) =
      ordinaryHypergeometricCoefficient (a : ℂ) (b : ℂ) (c : ℂ) n := by
  unfold ordinaryHypergeometricCoefficient
  push_cast
  rw [ascPochhammer_eval_ofReal_cast', ascPochhammer_eval_ofReal_cast',
    ascPochhammer_eval_ofReal_cast']

/-- A real coefficient multiple of the Gauss coefficients gives a real `serEval` series, equal
to the complex Gauss function. -/
theorem serEval_mul_coeff (K a b c : ℝ) (y : ℂ) :
    serEval (fun n => K * ordinaryHypergeometricCoefficient a b c n) y =
      (K : ℂ) * ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) y := by
  have h := congrFun (ordinaryHypergeometric_eq_tsum (𝔸 := ℂ) (a : ℂ) (b : ℂ) (c : ℂ)) y
  rw [h, serEval, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [smul_eq_mul, Complex.ofReal_mul, coeff_ofReal]
  ring

/-- Summability at every radius `r < 1` of the real Gauss coefficients, for non-integer `c`
and positive `a, b`. -/
theorem summable_coeff_mul_pow {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : ∀ kn : ℕ, (kn : ℝ) ≠ -c)
    (K : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => |K * ordinaryHypergeometricCoefficient a b c n| * r ^ n) := by
  have habc : ∀ kn : ℕ, (kn : ℝ) ≠ -a ∧ (kn : ℝ) ≠ -b ∧ (kn : ℝ) ≠ -c := by
    intro kn
    have hkn : (0 : ℝ) ≤ kn := Nat.cast_nonneg kn
    exact ⟨fun h => by linarith, fun h => by linarith, hc kn⟩
  have hrad := ordinaryHypergeometricSeries_radius_eq_one ℝ a b c habc
  have hlt : ((Real.toNNReal r : NNReal) : ENNReal) < (ordinaryHypergeometricSeries ℝ a b c).radius := by
    rw [hrad]
    exact_mod_cast (by simpa [Real.toNNReal_lt_one] using hr1 : Real.toNNReal r < 1)
  have hs := FormalMultilinearSeries.summable_norm_mul_pow (ordinaryHypergeometricSeries ℝ a b c)
    hlt
  have hs' := hs.mul_left |K|
  refine hs'.congr fun n => ?_
  rw [Real.coe_toNNReal r hr0]
  have hn : ‖ordinaryHypergeometricSeries ℝ a b c n‖ = |ordinaryHypergeometricCoefficient a b c n| := by
    rw [ordinaryHypergeometricSeries, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
  rw [hn, abs_mul K (ordinaryHypergeometricCoefficient a b c n)]
  ring


/-! ### Item 3: the split of `H_j` across the unit argument -/

/-- Regular coefficient `K₁(ν) = B(1/2, ν+1/2) Γ(ν+1) Γ(ν) / Γ(ν+1/2)²` of the split of
`H_j` (DLMF 15.8.4 with `a = b = 1/2`, `c = ν + 1`, times `B(1/2, γ+2+j)`). -/
def splitK1 (ν : ℝ) : ℝ :=
  ProbabilityTheory.beta (1 / 2) (ν + 1 / 2) *
    (Real.Gamma (ν + 1) * Real.Gamma ν / (Real.Gamma (ν + 1 / 2) * Real.Gamma (ν + 1 / 2)))

/-- Singular coefficient `K₂(ν) = B(1/2, ν+1/2) Γ(ν+1) Γ(-ν) / Γ(1/2)²` of the split of
`H_j` (DLMF 15.8.4 with `a = b = 1/2`, `c = ν + 1`, times `B(1/2, γ+2+j)`). -/
def splitK2 (ν : ℝ) : ℝ :=
  ProbabilityTheory.beta (1 / 2) (ν + 1 / 2) *
    (Real.Gamma (ν + 1) * Real.Gamma (-ν) / (Real.Gamma (1 / 2) * Real.Gamma (1 / 2)))

/-- Gauss' connection formula for `H_j` on the lens `‖y‖ < 1`, `‖1 - y‖ < 1`, with
`ν = γ + 3/2 + j` non-integer. -/
theorem Hfun_one_sub_eq_split {γ : ℝ} (hγ : 0 < γ) (j : ℕ) {ν : ℝ}
    (hνdef : ν = γ + 3 / 2 + (j : ℝ)) (hνint : ∀ k : ℤ, ν ≠ k) {y : ℂ}
    (hy : ‖y‖ < 1) (hy1 : ‖1 - y‖ < 1) :
    Hfun γ j (1 - y) =
      ((splitK1 ν : ℝ) : ℂ) * ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) (1 - (ν : ℂ)) y +
      y ^ (ν : ℂ) * (((splitK2 ν : ℝ) : ℂ) *
        ordinaryHypergeometric ((ν : ℂ) + 1 / 2) ((ν : ℂ) + 1 / 2) (1 + (ν : ℂ)) y) := by
  have hγ' : -1 < γ := by linarith
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hν0 : 0 < ν := by rw [hνdef]; linarith
  have hcC : (γ : ℂ) + 5 / 2 + (j : ℂ) = ((ν + 1 : ℝ) : ℂ) := by
    rw [hνdef]; push_cast; ring
  have hsC : (γ : ℂ) + 2 + (j : ℂ) = ((ν + 1 / 2 : ℝ) : ℂ) := by
    rw [hνdef]; push_cast; ring
  have hab : ((ν + 1 : ℝ) : ℂ) - 1 / 2 - 1 / 2 = ((ν : ℝ) : ℂ) := by push_cast; ring
  have hνC : (0 : ℝ) < (((γ : ℂ) + 5 / 2 + (j : ℂ)) - 1 / 2 - 1 / 2).re := by
    rw [hcC, hab, Complex.ofReal_re]
    exact hν0
  have hνne : ∀ k : ℤ, (((γ : ℂ) + 5 / 2 + (j : ℂ)) - 1 / 2 - 1 / 2) ≠ (k : ℂ) := by
    intro k h
    rw [hcC, hab] at h
    apply hνint k
    exact_mod_cast h
  have hH := Hfun_eq_beta_mul_hypergeometric hγ' j hy1
  have hT := ordinaryHypergeometric_one_sub_eq_connection (a := 1 / 2) (b := 1 / 2)
    (c := (γ : ℂ) + 5 / 2 + (j : ℂ)) (by norm_num) (by norm_num) hνC hνne hy hy1
  have hG12 : Complex.Gamma (1 / 2 : ℂ) = ((Real.Gamma (1 / 2) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; norm_num
  have hcs : ((ν + 1 : ℝ) : ℂ) - 1 / 2 = ((ν + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
  have hsν : ((ν + 1 / 2 : ℝ) : ℂ) = (ν : ℂ) + 1 / 2 := by push_cast; ring
  have hp1 : (1 : ℂ) - (ν : ℂ) = ((1 - ν : ℝ) : ℂ) := by push_cast; ring
  rw [hH, hT, hcC]
  unfold connReg connSing connRegCoeff connSingCoeff
  rw [hab, hcs, hsC, betaIntegral_half_ofReal (by linarith : (0 : ℝ) < ν + 1 / 2)]
  rw [show -(ν : ℂ) = ((-ν : ℝ) : ℂ) by push_cast; ring, hG12]
  simp only [Complex.Gamma_ofReal]
  rw [hsν]
  unfold splitK1 splitK2
  push_cast
  ring


/-- Real coefficients of the regular part of the split of `H_j` (see `splitK1`). -/
def splitA (ν : ℝ) : ℕ → ℝ := fun n =>
  splitK1 ν * ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 / 2) (1 - ν) n

/-- Real coefficients of the power part of the split of `H_j` (see `splitK2`). -/
def splitB (ν : ℝ) : ℕ → ℝ := fun n =>
  splitK2 ν * ordinaryHypergeometricCoefficient (ν + 1 / 2) (ν + 1 / 2) (1 + ν) n

/-- Summability of the regular coefficients at every radius `ρ < 1`. -/
theorem summable_splitA {ν : ℝ} (hνint : ∀ k : ℤ, ν ≠ k) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun n : ℕ => |splitA ν n| * ρ ^ n) := by
  refine summable_coeff_mul_pow (by norm_num) (by norm_num)
    (nat_ne_neg_of_int _ (fun k h => hνint (1 - k) ?_)) (splitK1 ν) hρ0 hρ1
  push_cast; linarith

/-- Summability of the power-part coefficients at every radius `ρ < 1`. -/
theorem summable_splitB {ν : ℝ} (hν : 0 < ν) (hνint : ∀ k : ℤ, ν ≠ k) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun n : ℕ => |splitB ν n| * ρ ^ n) := by
  refine summable_coeff_mul_pow (by linarith) (by linarith)
    (nat_ne_neg_of_int _ (fun k h => hνint (k - 1) ?_)) (splitK2 ν) hρ0 hρ1
  push_cast; linarith

/-- The regular series of the split is `K₁ ₂F₁(1/2, 1/2; 1 - ν; y)`. -/
theorem serEval_splitA (ν : ℝ) (y : ℂ) :
    serEval (splitA ν) y = (splitK1 ν : ℂ) *
      ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) (1 - (ν : ℂ)) y := by
  unfold splitA
  rw [serEval_mul_coeff]
  push_cast
  rfl

/-- The power series of the split is `K₂ ₂F₁(ν+1/2, ν+1/2; 1 + ν; y)`. -/
theorem serEval_splitB (ν : ℝ) (y : ℂ) :
    serEval (splitB ν) y = (splitK2 ν : ℂ) *
      ordinaryHypergeometric ((ν : ℂ) + 1 / 2) ((ν : ℂ) + 1 / 2) (1 + (ν : ℂ)) y := by
  unfold splitB
  rw [serEval_mul_coeff]
  push_cast
  rfl

/-- The zero series. -/
theorem serEval_zero_fun (y : ℂ) : serEval (fun _ : ℕ => (0 : ℝ)) y = 0 := by
  simp [serEval]

/-- Analyticity of the right-hand side of the split on the right half-disk. -/
theorem differentiableOn_splitG {ν : ℝ} (hν : 0 < ν) (hνint : ∀ k : ℤ, ν ≠ k) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    DifferentiableOn ℂ (fun y : ℂ => serEval (splitA ν) y + y ^ (ν : ℂ) * serEval (splitB ν) y)
      (Metric.ball (0 : ℂ) ρ ∩ {y : ℂ | 0 < y.re}) := by
  have hA := (ConnectionSplit.diffContOnCl_serEval (r := ρ)
    (summable_splitA hνint hρ0 hρ1)).differentiableOn
  have hB := (ConnectionSplit.diffContOnCl_serEval (r := ρ)
    (summable_splitB hν hνint hρ0 hρ1)).differentiableOn
  have hp : DifferentiableOn ℂ (fun y : ℂ => y ^ (ν : ℂ)) {y : ℂ | 0 < y.re} := fun y hy =>
    (DifferentiableAt.cpow differentiableAt_id (differentiableAt_const _)
      (Complex.mem_slitPlane_iff.2 (Or.inl hy))).differentiableWithinAt
  exact (hA.mono Set.inter_subset_left).add
    ((hp.mono Set.inter_subset_right).mul (hB.mono Set.inter_subset_left))


/-- The split identity `H_j(1 - y) = A(y) + y^ν B(y)` on the right half of the disk of radius
`ρ < 1`, by the identity theorem from the lens identity `Hfun_one_sub_eq_split`. -/
theorem Hfun_eq_splitG {γ : ℝ} (hγ : 0 < γ) (j : ℕ) {ν : ℝ}
    (hνdef : ν = γ + 3 / 2 + (j : ℝ)) (hνint : ∀ k : ℤ, ν ≠ k) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) {y : ℂ} (hy : y ∈ Metric.ball (0 : ℂ) ρ ∩ {y : ℂ | 0 < y.re}) :
    Hfun γ j (1 - y) = serEval (splitA ν) y + y ^ (ν : ℂ) * serEval (splitB ν) y := by
  have hγ' : -1 < γ := by linarith
  have hν : 0 < ν := by
    rw [hνdef]; have := (Nat.cast_nonneg (α := ℝ) j); linarith
  set U : Set ℂ := Metric.ball (0 : ℂ) ρ ∩ {y : ℂ | 0 < y.re} with hUdef
  have hUo : IsOpen U :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hUc : IsPreconnected U :=
    ((convex_ball (0 : ℂ) ρ).inter (convex_halfSpace_re_gt 0)).isPreconnected
  have hF : AnalyticOnNhd ℂ (fun y : ℂ => Hfun γ j (1 - y)) U := by
    refine DifferentiableOn.analyticOnNhd (fun y hy' => ?_) hUo
    have hk : (1 : ℂ) - (1 - y) ∈ Complex.slitPlane := by
      rw [sub_sub_cancel]
      exact Complex.mem_slitPlane_iff.2 (Or.inl hy'.2)
    exact ((differentiableAt_Hfun hγ' j hk).comp y
      (by fun_prop : DifferentiableAt ℂ (fun y : ℂ => 1 - y) y)).differentiableWithinAt
  have hG : AnalyticOnNhd ℂ (fun y : ℂ => serEval (splitA ν) y + y ^ (ν : ℂ) * serEval (splitB ν) y)
      U :=
    (differentiableOn_splitG hν hνint hρ0.le hρ1).analyticOnNhd hUo
  -- a point of `U` near which the lens identity holds
  set z0 : ℂ := ((ρ / 2 : ℝ) : ℂ) with hz0def
  have hz0U : z0 ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, hz0def, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      linarith
    · show 0 < z0.re
      rw [hz0def, Complex.ofReal_re]
      linarith
  have hlens : ∀ᶠ y in nhds z0, ‖1 - y‖ < 1 := by
    refine ContinuousAt.eventually_lt (f := fun y : ℂ => ‖1 - y‖) (g := fun _ => (1 : ℝ))
      (by fun_prop) continuousAt_const ?_
    show ‖1 - z0‖ < 1
    rw [show (1 : ℂ) - z0 = ((1 - ρ / 2 : ℝ) : ℂ) by rw [hz0def]; push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hfg : (fun y : ℂ => Hfun γ j (1 - y)) =ᶠ[nhds z0]
      (fun y : ℂ => serEval (splitA ν) y + y ^ (ν : ℂ) * serEval (splitB ν) y) := by
    filter_upwards [hUo.mem_nhds hz0U, hlens] with y hyU hy1
    have hyb : ‖y‖ < 1 := by
      have h1 := hyU.1
      rw [mem_ball_zero_iff] at h1
      linarith
    show Hfun γ j (1 - y) = _
    rw [serEval_splitA, serEval_splitB]
    exact Hfun_one_sub_eq_split hγ j hνdef hνint hyb hy1
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG hUc hz0U hfg hy

/-- **Item 3.** For `0 < γ`, `0 < r < 1` and `γ + 3/2` not an integer, the function
`H_j = Hfun γ j` admits the connection splitting about argument `1` with exponent
`μ = γ + 3/2 + j`, obtained from DLMF 15.8.4 (`ordinaryHypergeometric_one_sub_eq_connection`). -/
def connectionSplit_Hfun_nonint {γ : ℝ} (hγ : 0 < γ) (j : ℕ) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (hγint : ∀ k : ℤ, γ + 3 / 2 ≠ k) :
    ConnectionSplit (Hfun γ j) (γ + 3 / 2 + (j : ℝ)) r := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  generalize hνdef' : γ + 3 / 2 + (j : ℝ) = ν
  have hνdef : ν = γ + 3 / 2 + (j : ℝ) := hνdef'.symm
  have hν : 0 < ν := by rw [hνdef]; linarith
  have hνint : ∀ k : ℤ, ν ≠ k := fun k h =>
    hγint (k - (j : ℤ)) (by rw [hνdef] at h; push_cast; linarith)
  refine
    { a := splitA ν
      bl := fun _ => 0
      bc := splitB ν
      summable_a := summable_splitA hνint hr0.le hr1
      summable_bl := by simp
      summable_bc := summable_splitB hν hνint hr0.le hr1
      eq := ?_ }
  intro y hy hre
  rw [serEval_zero_fun, zero_mul, zero_add]
  refine Hfun_eq_splitG hγ j hνdef hνint (ρ := (r + 1) / 2) (by linarith) (by linarith)
    ⟨mem_ball_zero_iff.2 (lt_of_le_of_lt hy (by linarith)), hre⟩


/-! ### Item 4: the logarithmic case (`γ + 3/2 = m` a natural number) -/

/-- Real `ψ(n+1) = H_n − γ_E`, the real form of `digamma (n + 1)`. -/
noncomputable def natDN (n : ℕ) : ℝ :=
  ((harmonic n : ℚ) : ℝ) - Real.eulerMascheroniConstant

/-- Real `ψ(n+1/2) = ψ(1/2) + ∑_{i<n} (i + 1/2)⁻¹`, the real form of `digamma (1/2 + n)`. -/
noncomputable def natDH (n : ℕ) : ℝ :=
  -2 * Real.log 2 - Real.eulerMascheroniConstant + ∑ i ∈ Finset.range n, (1 / 2 + (i : ℝ))⁻¹

/-- Real digamma combination `ψ(k+1) + ψ(k+M+1) − 2ψ(k+M+1/2)` of `connLogDigamma (1/2) (1/2) M k`. -/
noncomputable def natD (M k : ℕ) : ℝ := natDN k + natDN (k + M) - 2 * natDH (k + M)

/-- Real coefficient `(1/2 + M)_k² / (k! (k+M)!)` of the logarithmic series of DLMF 15.8.10. -/
noncomputable def natLc (M k : ℕ) : ℝ :=
  ((ascPochhammer ℝ k).eval (1 / 2 + (M : ℝ))) ^ 2 /
    ((Nat.factorial k : ℝ) * (Nat.factorial (k + M) : ℝ))

/-- `ψ(1/2 + n) = ψ(1/2) + ∑_{k<n} (1/2 + k)⁻¹` for all `n`, as a real number. -/
theorem digamma_half_add_nat (n : ℕ) :
    Complex.digamma ((1 / 2 : ℂ) + (n : ℂ)) = ((natDH n : ℝ) : ℂ) := by
  have hs : ∀ m : ℕ, (1 / 2 : ℂ) ≠ -(m : ℂ) := by
    intro m h
    have h2 := congrArg Complex.re h
    norm_num at h2
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  rw [Complex.digamma_apply_add_nat hs n, Complex.digamma_one_half]
  unfold natDH
  push_cast
  rw [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  ring

/-- `ψ(n + 1) = H_n − γ_E` as a real number. -/
theorem digamma_nat_add_one_real (n : ℕ) :
    Complex.digamma ((n : ℂ) + 1) = ((natDN n : ℝ) : ℂ) := by
  rw [Complex.digamma_nat_add_one]
  unfold natDN
  push_cast
  ring

/-- The digamma combination of `connLogDigamma (1/2) (1/2) M k` is the real `natD M k`. -/
theorem connLogDigamma_half (M k : ℕ) :
    Pizzetti.Limb.connLogDigamma (1 / 2 : ℂ) (1 / 2 : ℂ) M k = ((natD M k : ℝ) : ℂ) := by
  unfold Pizzetti.Limb.connLogDigamma natD
  rw [show (k : ℂ) + (M : ℂ) + 1 = ((k + M : ℕ) : ℂ) + 1 by push_cast; ring,
    show (1 / 2 : ℂ) + (k : ℂ) + (M : ℂ) = (1 / 2 : ℂ) + ((k + M : ℕ) : ℂ) by push_cast; ring,
    digamma_nat_add_one_real, digamma_half_add_nat, digamma_nat_add_one_real]
  push_cast
  ring

/-- The complex coefficient `connLogCoeff (1/2) (1/2) M k` is the real `natLc M k`. -/
theorem connLogCoeff_half (M k : ℕ) :
    Pizzetti.Limb.connLogCoeff (1 / 2 : ℂ) (1 / 2 : ℂ) M k = ((natLc M k : ℝ) : ℂ) := by
  unfold Pizzetti.Limb.connLogCoeff natLc
  have h := ascPochhammer_eval_ofReal_cast' k (1 / 2 + (M : ℝ))
  push_cast at h ⊢
  rw [h]
  ring

/-- `(1 + M)_k · M! = (k + M)!`. -/
theorem ascPochhammer_one_add_eval_mul_factorial (M k : ℕ) :
    (ascPochhammer ℝ k).eval (1 + (M : ℝ)) * (Nat.factorial M : ℝ) =
      (Nat.factorial (k + M) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, show k + 1 + M = (k + M) + 1 by ring, Nat.factorial_succ]
    push_cast
    linear_combination ((k : ℝ) + M + 1) * ih

/-- The real coefficient `natLc` as a normalised Gauss coefficient `1/M! · (1/2+M)_k² / (1+M)_k k!`. -/
theorem natLc_eq_coeff (M k : ℕ) :
    natLc M k = (1 / (Nat.factorial M : ℝ)) *
      ordinaryHypergeometricCoefficient (1 / 2 + (M : ℝ)) (1 / 2 + (M : ℝ)) (1 + (M : ℝ)) k := by
  have hid := ascPochhammer_one_add_eval_mul_factorial M k
  have hM : (Nat.factorial M : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos M).ne'
  have hp : (ascPochhammer ℝ k).eval (1 + (M : ℝ)) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hid
    exact (by exact_mod_cast (Nat.factorial_pos (k + M)).ne' : (Nat.factorial (k + M) : ℝ) ≠ 0)
      hid.symm
  have hk : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  unfold natLc ordinaryHypergeometricCoefficient
  rw [← hid]
  field_simp

/-- Summability of the real `natLc` against `ρ^k`, for `0 ≤ ρ < 1`. -/
theorem summable_natLc (M : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun k : ℕ => |natLc M k| * ρ ^ k) := by
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h := summable_coeff_mul_pow (a := 1 / 2 + (M : ℝ)) (b := 1 / 2 + (M : ℝ))
    (c := 1 + (M : ℝ)) (by linarith) (by linarith)
    (fun kn h => by
      have : (0 : ℝ) ≤ kn := Nat.cast_nonneg kn
      linarith)
    (1 / (Nat.factorial M : ℝ)) hρ0 hρ1
  refine h.congr (fun k => ?_)
  rw [natLc_eq_coeff]


/-- `0 ≤ H_n ≤ n` for the harmonic numbers, as reals. -/
theorem harmonic_real_bounds (n : ℕ) :
    0 ≤ ((harmonic n : ℚ) : ℝ) ∧ ((harmonic n : ℚ) : ℝ) ≤ n := by
  induction n with
  | zero => simp [harmonic]
  | succ n ih =>
    rw [harmonic_succ]
    push_cast
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hinv : (((n : ℝ) + 1)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ hn
    have hinv0 : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    constructor <;> linarith [ih.1, ih.2]

/-- `0 ≤ ∑_{i<n} (i + 1/2)⁻¹ ≤ 2n`. -/
theorem sum_half_bounds (n : ℕ) :
    0 ≤ ∑ i ∈ Finset.range n, (1 / 2 + (i : ℝ))⁻¹ ∧
      ∑ i ∈ Finset.range n, (1 / 2 + (i : ℝ))⁻¹ ≤ 2 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hpos : 0 < 1 / 2 + (n : ℝ) := by linarith
    have hle : (1 / 2 + (n : ℝ))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hpos (by norm_num)]
      linarith
    have hnn : 0 ≤ (1 / 2 + (n : ℝ))⁻¹ := by positivity
    push_cast
    constructor <;> linarith [ih.1, ih.2]

/-- Growth bound `|natD M k| ≤ K (k + M + 1)` of the digamma combination. -/
theorem natD_bound (M k : ℕ) :
    |natD M k| ≤ (6 + 4 * |Real.eulerMascheroniConstant| + 4 * |Real.log 2|) *
      ((k : ℝ) + M + 1) := by
  have hDN : ∀ n : ℕ, |natDN n| ≤ n + |Real.eulerMascheroniConstant| := by
    intro n
    unfold natDN
    have hb := harmonic_real_bounds n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [abs_le]
    constructor
    · have := le_abs_self Real.eulerMascheroniConstant
      have := neg_abs_le Real.eulerMascheroniConstant
      linarith [hb.1, hb.2, abs_nonneg Real.eulerMascheroniConstant]
    · have := le_abs_self Real.eulerMascheroniConstant
      have := neg_abs_le Real.eulerMascheroniConstant
      linarith [hb.1, hb.2, abs_nonneg Real.eulerMascheroniConstant]
  have hDH : ∀ n : ℕ, |natDH n| ≤ 2 * |Real.log 2| + |Real.eulerMascheroniConstant| + 2 * n := by
    intro n
    unfold natDH
    have hb := sum_half_bounds n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : |-2 * Real.log 2| = 2 * |Real.log 2| := by
      rw [show -2 * Real.log 2 = -(2 * Real.log 2) by ring, abs_neg, abs_mul]
      norm_num
    calc |-2 * Real.log 2 - Real.eulerMascheroniConstant + ∑ i ∈ Finset.range n, (1 / 2 + (i : ℝ))⁻¹|
        ≤ |-2 * Real.log 2 - Real.eulerMascheroniConstant| +
          |∑ i ∈ Finset.range n, (1 / 2 + (i : ℝ))⁻¹| := abs_add_le _ _
      _ ≤ (|-2 * Real.log 2| + |Real.eulerMascheroniConstant|) +
          |∑ i ∈ Finset.range n, (1 / 2 + (i : ℝ))⁻¹| := by
          gcongr; exact abs_sub _ _
      _ ≤ 2 * |Real.log 2| + |Real.eulerMascheroniConstant| + 2 * n := by
          rw [h1, abs_of_nonneg hb.1]
          linarith [hb.2]
  have hA := hDN k
  have hB := hDN (k + M)
  have hC := hDH (k + M)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hg := abs_nonneg Real.eulerMascheroniConstant
  have hL := abs_nonneg (Real.log 2)
  have hcast : ((k + M : ℕ) : ℝ) = (k : ℝ) + M := by push_cast; ring
  unfold natD
  rw [hcast] at hB hC
  have hsum : |natDN k + natDN (k + M) - 2 * natDH (k + M)| ≤
      |natDN k| + |natDN (k + M)| + 2 * |natDH (k + M)| := by
    calc _ ≤ |natDN k + natDN (k + M)| + |2 * natDH (k + M)| := abs_sub _ _
      _ ≤ |natDN k| + |natDN (k + M)| + |2 * natDH (k + M)| := by
          gcongr; exact abs_add_le _ _
      _ = |natDN k| + |natDN (k + M)| + 2 * |natDH (k + M)| := by
          rw [abs_mul]; norm_num
  have hK : (0 : ℝ) ≤ 4 * |Real.eulerMascheroniConstant| + 4 * |Real.log 2| := by positivity
  nlinarith [hsum, hA, hB, hC, hk, hM, hg, hL]

/-- Weighted geometric summability: `(k + N) r^k` is absorbed by `ρ^k` for `0 ≤ r < ρ`. -/
theorem summable_mul_poly {u : ℕ → ℝ} {r ρ : ℝ} (hr0 : 0 ≤ r) (hrρ : r < ρ)
    (hu : Summable (fun k : ℕ => |u k| * ρ ^ k)) {N : ℝ} (hN : 0 ≤ N) :
    Summable (fun k : ℕ => |u k| * ((k : ℝ) + N) * r ^ k) := by
  have hρpos : 0 < ρ := lt_of_le_of_lt hr0 hrρ
  set x : ℝ := r / ρ with hxdef
  have hx0 : 0 ≤ x := div_nonneg hr0 hρpos.le
  have hx1 : x < 1 := (div_lt_one hρpos).2 hrρ
  have hb : Summable (fun k : ℕ => ((k : ℝ) + N) * x ^ k) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := x)
      (by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1)
    have h2 := summable_geometric_of_lt_one hx0 hx1
    have h3 := h1.add (h2.mul_left N)
    refine h3.congr (fun k => ?_)
    simp only [pow_one]
    ring
  set K : ℝ := ∑' k : ℕ, ((k : ℝ) + N) * x ^ k with hKdef
  have hbK : ∀ k : ℕ, ((k : ℝ) + N) * x ^ k ≤ K := fun k =>
    hb.le_tsum k (fun j _ => by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      positivity)
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (hu.mul_left K)
  · have : (0 : ℝ) ≤ (k : ℝ) + N := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    positivity
  · have hpow : r ^ k = ρ ^ k * x ^ k := by
      rw [hxdef, ← mul_pow]
      congr 1
      field_simp
    have hK0 : 0 ≤ |u k| * ρ ^ k := by positivity
    calc |u k| * ((k : ℝ) + N) * r ^ k
        = (|u k| * ρ ^ k) * (((k : ℝ) + N) * x ^ k) := by rw [hpow]; ring
      _ ≤ (|u k| * ρ ^ k) * K := mul_le_mul_of_nonneg_left (hbK k) hK0
      _ = K * (|u k| * ρ ^ k) := by ring


/-- Summability of `|natLc M k · natD M k| ρ^k` for `0 ≤ ρ < 1`. -/
theorem summable_natLcD {M : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun k : ℕ => |natLc M k * natD M k| * ρ ^ k) := by
  have hρ' : 0 ≤ (ρ + 1) / 2 := by linarith
  have hu := summable_natLc M hρ' (by linarith : (ρ + 1) / 2 < 1)
  have hMpos : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h := summable_mul_poly (u := natLc M) (r := ρ) (ρ := (ρ + 1) / 2) hρ0 (by linarith) hu
    (N := (M : ℝ) + 1) (by linarith)
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (h.mul_left (6 + 4 * |Real.eulerMascheroniConstant| + 4 * |Real.log 2|))
  have hD := natD_bound M k
  have hpow : 0 ≤ ρ ^ k := pow_nonneg hρ0 k
  have hL := abs_nonneg (natLc M k)
  calc |natLc M k * natD M k| * ρ ^ k
      = |natLc M k| * |natD M k| * ρ ^ k := by rw [abs_mul]
    _ ≤ |natLc M k| * ((6 + 4 * |Real.eulerMascheroniConstant| + 4 * |Real.log 2|) *
          ((k : ℝ) + M + 1)) * ρ ^ k := by
        gcongr
    _ = (6 + 4 * |Real.eulerMascheroniConstant| + 4 * |Real.log 2|) *
          (|natLc M k| * ((k : ℝ) + ((M : ℝ) + 1)) * ρ ^ k) := by ring

/-- The complex series `∑ natLc_k y^k` converges absolutely on the unit disk. -/
theorem summable_natLc_pow {M : ℕ} {y : ℂ} (hy : ‖y‖ < 1) :
    Summable (fun k : ℕ => ((natLc M k : ℝ) : ℂ) * y ^ k) := by
  have hρ : ‖y‖ < (‖y‖ + 1) / 2 := by linarith [norm_nonneg y]
  refine Summable.of_norm_bounded
    (summable_natLc M (ρ := (‖y‖ + 1) / 2) (by linarith [norm_nonneg y]) (by linarith)) (fun k => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hρ.le k) (abs_nonneg _)

/-- The complex series `∑ natLc_k natD_k y^k` converges absolutely on the unit disk. -/
theorem summable_natLcD_pow {M : ℕ} {y : ℂ} (hy : ‖y‖ < 1) :
    Summable (fun k : ℕ => ((natLc M k * natD M k : ℝ) : ℂ) * y ^ k) := by
  have hρ : ‖y‖ < (‖y‖ + 1) / 2 := by linarith [norm_nonneg y]
  refine Summable.of_norm_bounded
    (summable_natLcD (M := M) (ρ := (‖y‖ + 1) / 2) (by linarith [norm_nonneg y]) (by linarith))
    (fun k => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hρ.le k) (abs_nonneg _)

/-- Real coefficient `K₁(M) = B(1/2, M+1/2) Γ(M+1)/Γ(1/2+M)²` of the logarithmic split. -/
noncomputable def natK1 (M : ℕ) : ℝ :=
  ProbabilityTheory.beta (1 / 2) ((M : ℝ) + 1 / 2) *
    (Real.Gamma ((M : ℝ) + 1) / (Real.Gamma (1 / 2 + (M : ℝ)) * Real.Gamma (1 / 2 + (M : ℝ))))

/-- Real coefficient `K₂(M) = B(1/2, M+1/2) Γ(M+1) (-1)^M / Γ(1/2)²` of the logarithmic split. -/
noncomputable def natK2 (M : ℕ) : ℝ :=
  ProbabilityTheory.beta (1 / 2) ((M : ℝ) + 1 / 2) *
    (Real.Gamma ((M : ℝ) + 1) * (-1) ^ M / (Real.Gamma (1 / 2) * Real.Gamma (1 / 2)))

/-- Regular (polynomial) coefficients of the logarithmic split: `K₁ ∑_{k<M} (…) y^k`. -/
noncomputable def natA (M : ℕ) : ℕ → ℝ := fun n =>
  if n < M then natK1 M * ((ascPochhammer ℝ n).eval (1 / 2) ^ 2 *
    (Nat.factorial (M - n - 1) : ℝ) / (Nat.factorial n : ℝ) * (-1) ^ n) else 0

/-- Logarithmic coefficients `-K₂ (1/2+M)_k² / (k!(k+M)!)`. -/
noncomputable def natB (M : ℕ) : ℕ → ℝ := fun n => -(natK2 M) * natLc M n

/-- Digamma coefficients `K₂ (1/2+M)_k² / (k!(k+M)!) · D_k`. -/
noncomputable def natC (M : ℕ) : ℕ → ℝ := fun n => natK2 M * (natLc M n * natD M n)

/-- The regular series of the logarithmic split is a polynomial. -/
theorem serEval_natA (M : ℕ) (y : ℂ) :
    serEval (natA M) y = (natK1 M : ℂ) * Pizzetti.Limb.connLogFinite (1 / 2) (1 / 2) M y := by
  unfold serEval
  rw [tsum_eq_sum (s := Finset.range M) (fun n hn => by
    have : ¬ n < M := fun h => hn (Finset.mem_range.2 h)
    simp [natA, this])]
  unfold Pizzetti.Limb.connLogFinite
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hnM : n < M := Finset.mem_range.1 hn
  have hpoch := ascPochhammer_eval_ofReal_cast' n (1 / 2)
  push_cast at hpoch
  simp only [natA, hnM, ↓reduceIte]
  push_cast
  rw [hpoch, neg_pow]
  ring

/-- The logarithmic series of the split: `-K₂ ∑ c_k y^k`. -/
theorem serEval_natB (M : ℕ) (y : ℂ) :
    serEval (natB M) y = -(natK2 M : ℂ) * ∑' k : ℕ, ((natLc M k : ℝ) : ℂ) * y ^ k := by
  unfold serEval natB
  rw [← tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  push_cast
  ring

/-- The digamma series of the split: `K₂ ∑ c_k D_k y^k`. -/
theorem serEval_natC (M : ℕ) (y : ℂ) :
    serEval (natC M) y = (natK2 M : ℂ) * ∑' k : ℕ, ((natLc M k * natD M k : ℝ) : ℂ) * y ^ k := by
  unfold serEval natC
  rw [← tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  push_cast
  ring

/-- Splitting the logarithmic series `connLogSeries` into `∑ c_k y^k · log y − ∑ c_k D_k y^k`. -/
theorem connLogSeries_half (M : ℕ) {y : ℂ} (hy : ‖y‖ < 1) :
    Pizzetti.Limb.connLogSeries (1 / 2) (1 / 2) M y =
      (∑' k : ℕ, ((natLc M k : ℝ) : ℂ) * y ^ k) * Complex.log y -
        ∑' k : ℕ, ((natLc M k * natD M k : ℝ) : ℂ) * y ^ k := by
  unfold Pizzetti.Limb.connLogSeries
  simp only [connLogCoeff_half, connLogDigamma_half]
  have e : ∀ k : ℕ, ((natLc M k : ℝ) : ℂ) * y ^ k * (Complex.log y - ((natD M k : ℝ) : ℂ)) =
      ((natLc M k : ℝ) : ℂ) * y ^ k * Complex.log y -
        ((natLc M k * natD M k : ℝ) : ℂ) * y ^ k := by
    intro k
    push_cast
    ring
  simp only [e]
  rw [Summable.tsum_sub ((summable_natLc_pow hy).mul_right (Complex.log y))
    (summable_natLcD_pow hy), tsum_mul_right]

/-- **Item 4, lens identity.** For `γ + 3/2 + j = M` a natural number, `H_j(1 - y)` equals the
logarithmic split on the lens `‖y‖ < 1`, `‖1 - y‖ < 1` (DLMF 15.8.10). -/
theorem Hfun_one_sub_eq_natSplit {γ : ℝ} (hγ : 0 < γ) (j M : ℕ)
    (hM : γ + 3 / 2 + (j : ℝ) = (M : ℝ)) {y : ℂ} (hy : ‖y‖ < 1) (hy1 : ‖1 - y‖ < 1) :
    Hfun γ j (1 - y) = serEval (natA M) y + y ^ ((M : ℝ) : ℂ) *
      (serEval (natB M) y * Complex.log y + serEval (natC M) y) := by
  have hγ' : -1 < γ := by linarith
  have hMpos : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hc : (γ : ℂ) + 5 / 2 + (j : ℂ) = 1 / 2 + 1 / 2 + (M : ℂ) := by
    have h := congrArg (fun x : ℝ => (x : ℂ)) hM
    push_cast at h
    linear_combination h
  have hs : (γ : ℂ) + 2 + (j : ℂ) = (((M : ℝ) + 1 / 2 : ℝ) : ℂ) := by
    have h := congrArg (fun x : ℝ => (x : ℂ)) hM
    push_cast at h ⊢
    linear_combination h
  have hH := Hfun_eq_beta_mul_hypergeometric hγ' j hy1
  have hT := ordinaryHypergeometric_one_sub_eq_connection_nat (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) M hy hy1
  rw [hc] at hH
  rw [hH, hT, hs, betaIntegral_half_ofReal (by linarith)]
  rw [serEval_natA, serEval_natB, serEval_natC, connLogSeries_half M hy,
    Complex.ofReal_natCast, Complex.cpow_natCast]
  have hG1 : Complex.Gamma (1 / 2 + 1 / 2 + (M : ℂ)) = ((Real.Gamma ((M : ℝ) + 1) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal]
    congr 1
    push_cast
    ring
  have hG2 : Complex.Gamma (1 / 2 + (M : ℂ)) = ((Real.Gamma (1 / 2 + (M : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal]
    congr 1
    push_cast
    ring
  have hG3 : Complex.Gamma (1 / 2 : ℂ) = ((Real.Gamma (1 / 2) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal]
    norm_num
  rw [hG1, hG2, hG3]
  unfold natK1 natK2
  push_cast
  rw [neg_pow y]
  ring


/-- Identity theorem for the split: a function holomorphic on the right half-disk that agrees with
the split on a lens neighbourhood agrees with it on the whole half-disk of radius `ρ < 1`. -/
theorem Hfun_eq_of_lens_gen {γ : ℝ} (hγ : 0 < γ) (j : ℕ) {ν : ℝ} {A B C : ℕ → ℝ}
    (hA : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → Summable (fun n : ℕ => |A n| * ρ ^ n))
    (hB : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → Summable (fun n : ℕ => |B n| * ρ ^ n))
    (hC : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → Summable (fun n : ℕ => |C n| * ρ ^ n))
    (hlens : ∀ y : ℂ, ‖y‖ < 1 → ‖1 - y‖ < 1 →
      Hfun γ j (1 - y) = serEval A y + y ^ (ν : ℂ) * (serEval B y * Complex.log y + serEval C y))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {y : ℂ}
    (hy : y ∈ Metric.ball (0 : ℂ) ρ ∩ {y : ℂ | 0 < y.re}) :
    Hfun γ j (1 - y) = serEval A y + y ^ (ν : ℂ) * (serEval B y * Complex.log y + serEval C y) := by
  have hγ' : -1 < γ := by linarith
  set U : Set ℂ := Metric.ball (0 : ℂ) ρ ∩ {y : ℂ | 0 < y.re} with hUdef
  have hUo : IsOpen U :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hUc : IsPreconnected U :=
    ((convex_ball (0 : ℂ) ρ).inter (convex_halfSpace_re_gt 0)).isPreconnected
  have hF : AnalyticOnNhd ℂ (fun y : ℂ => Hfun γ j (1 - y)) U := by
    refine DifferentiableOn.analyticOnNhd (fun y hy' => ?_) hUo
    have hk : (1 : ℂ) - (1 - y) ∈ Complex.slitPlane := by
      rw [sub_sub_cancel]
      exact Complex.mem_slitPlane_iff.2 (Or.inl hy'.2)
    exact ((differentiableAt_Hfun hγ' j hk).comp y
      (by fun_prop : DifferentiableAt ℂ (fun y : ℂ => 1 - y) y)).differentiableWithinAt
  have hAd := (ConnectionSplit.diffContOnCl_serEval (r := ρ) (hA ρ hρ0.le hρ1)).differentiableOn
  have hBd := (ConnectionSplit.diffContOnCl_serEval (r := ρ) (hB ρ hρ0.le hρ1)).differentiableOn
  have hCd := (ConnectionSplit.diffContOnCl_serEval (r := ρ) (hC ρ hρ0.le hρ1)).differentiableOn
  have hp : DifferentiableOn ℂ (fun y : ℂ => y ^ (ν : ℂ)) {y : ℂ | 0 < y.re} := fun y hy' =>
    (DifferentiableAt.cpow differentiableAt_id (differentiableAt_const _)
      (Complex.mem_slitPlane_iff.2 (Or.inl hy'))).differentiableWithinAt
  have hL : DifferentiableOn ℂ (fun y : ℂ => Complex.log y) {y : ℂ | 0 < y.re} := fun y hy' =>
    (Complex.differentiableAt_log (Complex.mem_slitPlane_iff.2 (Or.inl hy'))).differentiableWithinAt
  have hG : AnalyticOnNhd ℂ
      (fun y : ℂ => serEval A y + y ^ (ν : ℂ) * (serEval B y * Complex.log y + serEval C y)) U := by
    refine DifferentiableOn.analyticOnNhd ?_ hUo
    exact (hAd.mono Set.inter_subset_left).add ((hp.mono Set.inter_subset_right).mul
      (((hBd.mono Set.inter_subset_left).mul (hL.mono Set.inter_subset_right)).add
        (hCd.mono Set.inter_subset_left)))
  set z0 : ℂ := ((ρ / 2 : ℝ) : ℂ) with hz0def
  have hz0U : z0 ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, hz0def, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      linarith
    · show 0 < z0.re
      rw [hz0def, Complex.ofReal_re]
      linarith
  have hlensN : ∀ᶠ y in nhds z0, ‖1 - y‖ < 1 := by
    refine ContinuousAt.eventually_lt (f := fun y : ℂ => ‖1 - y‖) (g := fun _ => (1 : ℝ))
      (by fun_prop) continuousAt_const ?_
    show ‖1 - z0‖ < 1
    rw [show (1 : ℂ) - z0 = ((1 - ρ / 2 : ℝ) : ℂ) by rw [hz0def]; push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hfg : (fun y : ℂ => Hfun γ j (1 - y)) =ᶠ[nhds z0]
      (fun y : ℂ => serEval A y + y ^ (ν : ℂ) * (serEval B y * Complex.log y + serEval C y)) := by
    filter_upwards [hUo.mem_nhds hz0U, hlensN] with y hyU hy1
    have hyb : ‖y‖ < 1 := by
      have h1 := hyU.1
      rw [mem_ball_zero_iff] at h1
      linarith
    exact hlens y hyb hy1
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG hUc hz0U hfg hy

/-- Summability of the regular coefficients of the logarithmic split (finitely many nonzero). -/
theorem summable_natA (M : ℕ) (ρ : ℝ) :
    Summable (fun n : ℕ => |natA M n| * ρ ^ n) := by
  refine summable_of_ne_finset_zero (s := Finset.range M) (fun n hn => ?_)
  have : ¬ n < M := fun h => hn (Finset.mem_range.2 h)
  simp [natA, this]

/-- **Item 4.** For `0 < γ`, `0 < r < 1` and `γ + 3/2 = m` a natural number, the function
`H_j = Hfun γ j` admits the connection splitting about argument `1` with exponent
`μ = γ + 3/2 + j = m + j`, obtained from DLMF 15.8.10
(`ordinaryHypergeometric_one_sub_eq_connection_nat`). -/
def connectionSplit_Hfun_nat {γ : ℝ} (hγ : 0 < γ) (m : ℕ) (hm : γ + 3 / 2 = (m : ℝ))
    (j : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ConnectionSplit (Hfun γ j) (γ + 3 / 2 + (j : ℝ)) r := by
  have hM : γ + 3 / 2 + (j : ℝ) = ((m + j : ℕ) : ℝ) := by
    push_cast
    linarith
  rw [hM]
  refine
    { a := natA (m + j)
      bl := natB (m + j)
      bc := natC (m + j)
      summable_a := summable_natA (m + j) r
      summable_bl := ?_
      summable_bc := ?_
      eq := ?_ }
  · refine ((summable_natLc (m + j) hr0.le hr1).mul_left |natK2 (m + j)|).congr (fun n => ?_)
    simp only [natB, abs_mul, abs_neg]
    ring
  · refine ((summable_natLcD (M := m + j) hr0.le hr1).mul_left |natK2 (m + j)|).congr
      (fun n => ?_)
    simp only [natC, abs_mul]
    ring
  · intro y hy hre
    have hyb : y ∈ Metric.ball (0 : ℂ) ((r + 1) / 2) ∩ {y : ℂ | 0 < y.re} :=
      ⟨mem_ball_zero_iff.2 (by linarith), hre⟩
    exact Hfun_eq_of_lens_gen hγ j (A := natA (m + j)) (B := natB (m + j)) (C := natC (m + j))
      (fun ρ _ _ => summable_natA (m + j) ρ)
      (fun ρ h0 h1 => ((summable_natLc (m + j) h0 h1).mul_left |natK2 (m + j)|).congr
        (fun n => by simp only [natB, abs_mul, abs_neg]; ring))
      (fun ρ h0 h1 => ((summable_natLcD (M := m + j) h0 h1).mul_left |natK2 (m + j)|).congr
        (fun n => by simp only [natC, abs_mul]; ring))
      (fun y hy1 hy2 => Hfun_one_sub_eq_natSplit hγ j (m + j) hM hy1 hy2)
      (ρ := (r + 1) / 2) (by linarith) (by linarith) hyb

end Pizzetti.Contact
