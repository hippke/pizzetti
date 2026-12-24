import Pizzetti.Cert.CodePhi
import Pizzetti.Cert.RegConn
import Pizzetti.Cert.RegConnLog

/-!
# Group C, package GSplit: the connection splitting of `π G_j` (audit item 4, part c)

`𝓕_j = π G_j`, `G_j(κ) = ₂F₁(-γ-1-j, 1/2; 1; κ)` (supplement Eq. `eq:HG`, l. 239; Eq.
`eq:HABB` and "the interior function admits an identical decomposition", l. 140; step (iii),
l. 161; Sect. S4.4, l. 296-298), in the same form as the `H_j` instances
`Pizzetti.Contact.connectionSplit_Hfun_nonint` / `connectionSplit_Hfun_nat`
(`Contact/Bridge.lean:386, 862`), so that `ConnectionSplit.norm_sub_trunc_le`,
`sum_eq_split`, `norm_split_le` and `thm_contact_secondInt`, `thm_contact_middleKappa`
(`Contact/CertifiedPieces.lean`) apply to the interior pieces C and MI.

The coefficients are the code's (`_lens.py:131-160` `_connection` with `fam = 1`, scaled by `π`,
`_lens.py:176-181`; used by `_proven.py` `far_M` kinds 2, 4 and `_g_shift`), defined in
`Pizzetti.Cert.Defs`: `GsplitA`, `GsplitB` (`ν = γ+3/2+j ∉ ℤ`) and `GnatA`, `GnatB`, `GnatC`
(`ν = M ∈ ℕ`). Numerical check of the definitions against `π ₂F₁` (mpmath, 40 digits):
`/tmp/claude-1000/pizlean/archC/chkdefs.py` (error `< 1e-25`).
-/

set_option autoImplicit false

noncomputable section

open Complex Finset Pizzetti Pizzetti.Contact Pizzetti.Limb

namespace Pizzetti.Cert

/-! ### Helpers -/

/-- Casting the rising factorial polynomial at a real point to `ℂ`. -/
private lemma gsplit_asc_cast (n : ℕ) (x : ℝ) :
    (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (x : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    push_cast
    rw [ih]

/-- Summability of a real-coefficient series in `ℂ` at points of norm `≤ ρ`. -/
private lemma gsplit_summable_cpow {c : ℕ → ℝ} {ρ : ℝ}
    (hc : Summable (fun k : ℕ => |c k| * ρ ^ k)) {y : ℂ} (hy : ‖y‖ ≤ ρ) :
    Summable (fun k : ℕ => ((c k : ℝ) : ℂ) * y ^ k) := by
  refine Summable.of_norm_bounded hc (fun k => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy k) (abs_nonneg _)

/-- Absolute summability of a real Gauss coefficient multiple at radius `r < 1`, with the
parameter condition in the form `habc` (which allows `a` to be a non-positive integer). -/
private lemma gsplit_summable_of_habc {a b c : ℝ}
    (habc : ∀ kn : ℕ, (kn : ℝ) ≠ -a ∧ (kn : ℝ) ≠ -b ∧ (kn : ℝ) ≠ -c) (K : ℝ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => |K * ordinaryHypergeometricCoefficient a b c n| * r ^ n) := by
  have hrad := ordinaryHypergeometricSeries_radius_eq_one ℝ a b c habc
  have hlt : ((Real.toNNReal r : NNReal) : ENNReal) <
      (ordinaryHypergeometricSeries ℝ a b c).radius := by
    rw [hrad]
    exact_mod_cast (by simpa [Real.toNNReal_lt_one] using hr1 : Real.toNNReal r < 1)
  have hs := FormalMultilinearSeries.summable_norm_mul_pow
    (ordinaryHypergeometricSeries ℝ a b c) hlt
  have hs' := hs.mul_left |K|
  refine hs'.congr fun n => ?_
  rw [Real.coe_toNNReal r hr0]
  have hn : ‖ordinaryHypergeometricSeries ℝ a b c n‖ =
      |ordinaryHypergeometricCoefficient a b c n| := by
    rw [ordinaryHypergeometricSeries, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
  rw [hn, abs_mul K (ordinaryHypergeometricCoefficient a b c n)]
  ring

/-! ### Lens identities -/

/-- **Non-integer excess, lens.** `π G_j(1 - y) = A(y) + y^ν B_c(y)` for `‖y‖ < 1`,
`‖1 - y‖ < 1`, `ν = γ + 3/2 + j ∉ ℤ`.

Proof plan: `Gfun_eq_hypergeometric γ j (hκ : ‖1 - y‖ < 1)` (`Contact/JRemainder.lean:263`),
then `ordinaryHypergeometric_one_sub_eq_connection_general` with
`a = -(γ+1+j)`, `b = 1/2`, `c = 1` (`c - a - b = ν` by `push_cast; ring`; `hc`: `1 ≠ -k`
by `re`). Unfold `connReg connSing connRegCoeff connSingCoeff`; `Gamma 1 = 1`;
`1 - (-(γ+1+j)) = γ+2+j`; cast `Complex.Gamma (x : ℝ) = Real.Gamma x`
(`Complex.Gamma_ofReal`); rewrite the two series with
`Pizzetti.Contact.serEval_mul_coeff` (`Contact/Bridge.lean:176`) after
`unfold GsplitA GsplitB GsplitK1 GsplitK2`; `push_cast; ring`. -/
theorem piGfun_one_sub_eq_split_lens {γ : ℝ} (hγ : 0 < γ) (j : ℕ)
    (hνint : ∀ k : ℤ, γ + 3 / 2 + (j : ℝ) ≠ k) {y : ℂ} (hy : ‖y‖ < 1) (hy1 : ‖1 - y‖ < 1) :
    (Real.pi : ℂ) * Gfun γ j (1 - y) =
      serEval (GsplitA γ j) y + y ^ ((γ + 3 / 2 + (j : ℝ) : ℝ) : ℂ) * serEval (GsplitB γ j) y := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hνC : ((γ + 3 / 2 + (j : ℝ) : ℝ) : ℂ) = 1 - -((γ : ℂ) + 1 + (j : ℂ)) - 1 / 2 := by
    push_cast; ring
  have hνpos : 0 < ((1 : ℂ) - -((γ : ℂ) + 1 + (j : ℂ)) - 1 / 2).re := by
    rw [← hνC, Complex.ofReal_re]; linarith
  have hνint' : ∀ k : ℤ, (1 : ℂ) - -((γ : ℂ) + 1 + (j : ℂ)) - 1 / 2 ≠ (k : ℂ) := by
    intro k h
    rw [← hνC] at h
    apply hνint k
    exact_mod_cast h
  have hc : ∀ k : ℕ, (1 : ℂ) ≠ -(k : ℂ) := by
    intro n h
    have h1 := congrArg Complex.re h
    simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at h1
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hT := ordinaryHypergeometric_one_sub_eq_connection_general
    (a := -((γ : ℂ) + 1 + (j : ℂ))) (b := 1 / 2) (c := 1) (by norm_num) hνpos hνint' hc hy hy1
  rw [Gfun_eq_hypergeometric γ j hy1, hT, hνC]
  have hR : connReg (-((γ : ℂ) + 1 + (j : ℂ))) (1 / 2) 1 y =
      connRegCoeff (-((γ : ℂ) + 1 + (j : ℂ))) (1 / 2) 1 *
        ordinaryHypergeometric (-((γ : ℂ) + 1 + (j : ℂ))) (1 / 2)
          (1 - (1 - -((γ : ℂ) + 1 + (j : ℂ)) - 1 / 2)) y := rfl
  have hS : connSing (-((γ : ℂ) + 1 + (j : ℂ))) (1 / 2) 1 y =
      connSingCoeff (-((γ : ℂ) + 1 + (j : ℂ))) (1 / 2) 1 *
        ordinaryHypergeometric (1 - -((γ : ℂ) + 1 + (j : ℂ))) (1 - 1 / 2)
          (1 + (1 - -((γ : ℂ) + 1 + (j : ℂ)) - 1 / 2)) y := rfl
  have g3' : Complex.Gamma (1 - 1 / 2 : ℂ) = ((Real.Gamma (1 / 2) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; congr 1; norm_num
  have g3 : Complex.Gamma (1 / 2 : ℂ) = ((Real.Gamma (1 / 2) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; norm_num
  have hK1 : (Real.pi : ℂ) * connRegCoeff (-((γ : ℂ) + 1 + (j : ℂ))) (1 / 2) 1 =
      ((GsplitK1 γ j : ℝ) : ℂ) := by
    unfold connRegCoeff GsplitK1
    have g1 : Complex.Gamma (1 - -((γ : ℂ) + 1 + (j : ℂ)) - 1 / 2) =
        ((Real.Gamma (γ + 3 / 2 + (j : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.Gamma_ofReal]; congr 1; push_cast; ring
    have g2 : Complex.Gamma (1 - -((γ : ℂ) + 1 + (j : ℂ))) =
        ((Real.Gamma (γ + 2 + (j : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.Gamma_ofReal]; congr 1; push_cast; ring
    rw [g1, g2, g3', Complex.Gamma_one]
    push_cast
    ring
  have hK2 : (Real.pi : ℂ) * connSingCoeff (-((γ : ℂ) + 1 + (j : ℂ))) (1 / 2) 1 =
      ((GsplitK2 γ j : ℝ) : ℂ) := by
    unfold connSingCoeff GsplitK2
    have g4 : Complex.Gamma (-(1 - -((γ : ℂ) + 1 + (j : ℂ)) - 1 / 2)) =
        ((Real.Gamma (-(γ + 3 / 2 + (j : ℝ))) : ℝ) : ℂ) := by
      rw [← Complex.Gamma_ofReal]; congr 1; push_cast; ring
    have g5 : Complex.Gamma (-((γ : ℂ) + 1 + (j : ℂ))) =
        ((Real.Gamma (-(γ + 1 + (j : ℝ))) : ℝ) : ℂ) := by
      rw [← Complex.Gamma_ofReal]; congr 1; push_cast; ring
    rw [g4, g5, g3, Complex.Gamma_one]
    push_cast
    ring
  have eA : serEval (GsplitA γ j) y = ((GsplitK1 γ j : ℝ) : ℂ) *
      ordinaryHypergeometric (-((γ : ℂ) + 1 + (j : ℂ))) (1 / 2)
        (1 - (1 - -((γ : ℂ) + 1 + (j : ℂ)) - 1 / 2)) y := by
    unfold GsplitA
    rw [serEval_mul_coeff]
    rw [show ((-(γ + 1 + (j : ℝ)) : ℝ) : ℂ) = -((γ : ℂ) + 1 + (j : ℂ)) by push_cast; ring,
      show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; ring,
      show ((1 - (γ + 3 / 2 + (j : ℝ)) : ℝ) : ℂ) = 1 - (1 - -((γ : ℂ) + 1 + (j : ℂ)) - 1 / 2)
        by push_cast; ring]
  have eB : serEval (GsplitB γ j) y = ((GsplitK2 γ j : ℝ) : ℂ) *
      ordinaryHypergeometric (1 - -((γ : ℂ) + 1 + (j : ℂ))) (1 - 1 / 2)
        (1 + (1 - -((γ : ℂ) + 1 + (j : ℂ)) - 1 / 2)) y := by
    unfold GsplitB
    rw [serEval_mul_coeff]
    rw [show ((γ + 2 + (j : ℝ) : ℝ) : ℂ) = 1 - -((γ : ℂ) + 1 + (j : ℂ)) by push_cast; ring,
      show ((1 / 2 : ℝ) : ℂ) = 1 - 1 / 2 by push_cast; ring,
      show ((1 + (γ + 3 / 2 + (j : ℝ)) : ℝ) : ℂ) = 1 + (1 - -((γ : ℂ) + 1 + (j : ℂ)) - 1 / 2)
        by push_cast; ring]
  rw [hR, hS, eA, eB]
  linear_combination
    (ordinaryHypergeometric (-((γ : ℂ) + 1 + (j : ℂ))) (1 / 2)
      (1 - (1 - -((γ : ℂ) + 1 + (j : ℂ)) - 1 / 2)) y) * hK1 +
    y ^ (1 - -((γ : ℂ) + 1 + (j : ℂ)) - 1 / 2) *
      (ordinaryHypergeometric (1 - -((γ : ℂ) + 1 + (j : ℂ))) (1 - 1 / 2)
        (1 + (1 - -((γ : ℂ) + 1 + (j : ℂ)) - 1 / 2)) y) * hK2

/-- Real coefficient `(1/2)_k (1/2+M)_k / (k! (k+M)!)` of the logarithmic part. -/
private noncomputable def gsplitCk (M k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval (1 / 2 : ℝ) * (ascPochhammer ℝ k).eval (1 / 2 + (M : ℝ)) /
    ((Nat.factorial k : ℝ) * (Nat.factorial (k + M) : ℝ))

/-- The constant `-(-1)^M π / (Γ(1/2-M) Γ(1/2))` of `GnatB`. -/
private noncomputable def gsplitKB (M : ℕ) : ℝ :=
  -((-1 : ℝ) ^ M * Real.pi / (Real.Gamma (1 / 2 - (M : ℝ)) * Real.Gamma (1 / 2)))

/-- `GnatB M n = gsplitKB M * gsplitCk M n`. -/
private lemma gsplit_GnatB_eq (M n : ℕ) : GnatB M n = gsplitKB M * gsplitCk M n := by
  unfold GnatB gsplitKB gsplitCk
  ring

/-- `GnatC M n = gsplitKB M * (gsplitCk M n ψ_n)`. -/
private lemma gsplit_GnatC_eq (M n : ℕ) :
    GnatC M n = gsplitKB M * (gsplitCk M n *
      psiComb (n : ℝ) (M : ℝ) (1 / 2 - (M : ℝ)) (1 / 2)) := by
  unfold GnatC
  rw [gsplit_GnatB_eq]
  ring

/-- `gsplitCk` is a normalised Gauss coefficient. -/
private lemma gsplit_gsplitCk_eq_coeff (M k : ℕ) :
    gsplitCk M k = (1 / (Nat.factorial M : ℝ)) *
      ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 / 2 + (M : ℝ)) (1 + (M : ℝ)) k := by
  have hid := Pizzetti.Contact.ascPochhammer_one_add_eval_mul_factorial M k
  have hM : (Nat.factorial M : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos M).ne'
  have hp : (ascPochhammer ℝ k).eval (1 + (M : ℝ)) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hid
    exact (by exact_mod_cast (Nat.factorial_pos (k + M)).ne' :
      (Nat.factorial (k + M) : ℝ) ≠ 0) hid.symm
  have hk : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  unfold gsplitCk ordinaryHypergeometricCoefficient
  rw [← hid]
  field_simp

/-- Summability of `|gsplitCk M k| ρ^k` for `0 ≤ ρ < 1`. -/
private lemma gsplit_summable_gsplitCk (M : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun k : ℕ => |gsplitCk M k| * ρ ^ k) := by
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  refine (summable_coeff_mul_pow (a := 1 / 2) (b := 1 / 2 + (M : ℝ)) (c := 1 + (M : ℝ))
    (by norm_num) (by linarith)
    (fun kn h => by
      have := (Nat.cast_nonneg (α := ℝ) kn)
      linarith)
    (1 / (Nat.factorial M : ℝ)) hρ0 hρ1).congr (fun k => ?_)
  rw [gsplit_gsplitCk_eq_coeff]

/-- The digamma-weighted coefficients `gsplitCk M k * ψ_k` are absolutely summable. -/
private lemma gsplit_summable_gsplitCpsi (M : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun k : ℕ => |gsplitCk M k * psiComb (k : ℝ) (M : ℝ) (1 / 2 - (M : ℝ)) (1 / 2)| *
      ρ ^ k) := by
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hAnti := codePhi_antitone_nat (mi := (M : ℝ)) (a := 1 / 2 - (M : ℝ)) (b := 1 / 2)
    (by linarith) (by linarith) (by linarith)
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (abs_nonneg _) (pow_nonneg hρ0 k)) (fun k => ?_)
    ((gsplit_summable_gsplitCk M hρ0 hρ1).mul_left
      (codePhi 0 (M : ℝ) (1 / 2 - (M : ℝ)) (1 / 2)))
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hpsi : |psiComb (k : ℝ) (M : ℝ) (1 / 2 - (M : ℝ)) (1 / 2)| ≤
      codePhi 0 (M : ℝ) (1 / 2 - (M : ℝ)) (1 / 2) := by
    have hA := abs_psiComb_le_codePhi (x := (k : ℝ)) (mi := (M : ℝ)) (a := 1 / 2 - (M : ℝ))
      (b := 1 / 2) (by linarith) (by linarith) (by linarith) (by linarith)
    have hmono : codePhi (k : ℝ) (M : ℝ) (1 / 2 - (M : ℝ)) (1 / 2) ≤
        codePhi 0 (M : ℝ) (1 / 2 - (M : ℝ)) (1 / 2) := by
      have := hAnti (Nat.zero_le k)
      simp only [Nat.cast_zero] at this
      exact this
    exact le_trans hA hmono
  rw [abs_mul]
  have h1 : |gsplitCk M k| * |psiComb (k : ℝ) (M : ℝ) (1 / 2 - (M : ℝ)) (1 / 2)| ≤
      |gsplitCk M k| * codePhi 0 (M : ℝ) (1 / 2 - (M : ℝ)) (1 / 2) :=
    mul_le_mul_of_nonneg_left hpsi (abs_nonneg _)
  have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hρ0 k)
  exact le_of_le_of_eq h2 (by ring)

/-- Summability of the integer-excess `B_l` coefficients. -/
private lemma gsplit_summable_GnatB (M : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun n : ℕ => |GnatB M n| * ρ ^ n) := by
  refine ((gsplit_summable_gsplitCk M hρ0 hρ1).mul_left |gsplitKB M|).congr (fun n => ?_)
  rw [gsplit_GnatB_eq, abs_mul]
  ring

/-- Summability of the integer-excess `B_c` coefficients. -/
private lemma gsplit_summable_GnatC (M : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun n : ℕ => |GnatC M n| * ρ ^ n) := by
  refine ((gsplit_summable_gsplitCpsi M hρ0 hρ1).mul_left |gsplitKB M|).congr (fun n => ?_)
  rw [gsplit_GnatC_eq]
  simp only [abs_mul]
  ring

/-- The coefficient `connLogCoeff` at `a = 1/2 - M`, `b = 1/2` is `gsplitCk`. -/
private lemma gsplit_connLogCoeff (M k : ℕ) :
    Pizzetti.Limb.connLogCoeff (1 / 2 - (M : ℂ)) (1 / 2) M k = ((gsplitCk M k : ℝ) : ℂ) := by
  unfold Pizzetti.Limb.connLogCoeff gsplitCk
  rw [show (1 / 2 - (M : ℂ)) + (M : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    show (1 / 2 : ℂ) + (M : ℂ) = (((1 / 2 : ℝ) + (M : ℝ) : ℝ) : ℂ) by push_cast; ring,
    ← gsplit_asc_cast, ← gsplit_asc_cast]
  push_cast
  ring

/-- The digamma combination of `connLogDigamma` at `a = 1/2 - M`, `b = 1/2` is `-ψ_k`. -/
private lemma gsplit_connLogDigamma (M k : ℕ) :
    Pizzetti.Limb.connLogDigamma (1 / 2 - (M : ℂ)) (1 / 2) M k =
      -((psiComb (k : ℝ) (M : ℝ) (1 / 2 - (M : ℝ)) (1 / 2) : ℝ) : ℂ) := by
  unfold Pizzetti.Limb.connLogDigamma psiComb
  have e1 : (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  have e2 : (k : ℂ) + (M : ℂ) + 1 = (((k : ℝ) + (M : ℝ) + 1 : ℝ) : ℂ) := by
    push_cast; ring
  have e3 : (1 / 2 - (M : ℂ)) + (k : ℂ) + (M : ℂ) =
      (((k : ℝ) + (M : ℝ) + (1 / 2 - (M : ℝ)) : ℝ) : ℂ) := by
    push_cast; ring
  have e4 : (1 / 2 : ℂ) + (k : ℂ) + (M : ℂ) = (((k : ℝ) + (M : ℝ) + 1 / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [e1, e2, e3, e4, Complex.digamma_ofReal, Complex.digamma_ofReal,
    Complex.digamma_ofReal, Complex.digamma_ofReal]
  push_cast
  ring

/-- `S₁(y) = ∑ₖ gsplitCk_k y^k`. -/
private noncomputable def gsplitS1 (M : ℕ) (y : ℂ) : ℂ :=
  ∑' k : ℕ, ((gsplitCk M k : ℝ) : ℂ) * y ^ k

/-- `S₂(y) = ∑ₖ gsplitCk_k ψ_k y^k`. -/
private noncomputable def gsplitS2 (M : ℕ) (y : ℂ) : ℂ :=
  ∑' k : ℕ, ((gsplitCk M k * psiComb (k : ℝ) (M : ℝ) (1 / 2 - (M : ℝ)) (1 / 2) : ℝ) : ℂ) *
    y ^ k

/-- The logarithmic series at `a = 1/2 - M`, `b = 1/2` splits as `S₁ log y + S₂`. -/
private lemma gsplit_connLogSeries (M : ℕ) {y : ℂ} (hy : ‖y‖ < 1) :
    Pizzetti.Limb.connLogSeries (1 / 2 - (M : ℂ)) (1 / 2) M y =
      gsplitS1 M y * Complex.log y + gsplitS2 M y := by
  have hS1 : Summable (fun k : ℕ => ((gsplitCk M k : ℝ) : ℂ) * y ^ k) :=
    gsplit_summable_cpow (gsplit_summable_gsplitCk M (norm_nonneg y) hy) le_rfl
  have hS2 : Summable (fun k : ℕ =>
      ((gsplitCk M k * psiComb (k : ℝ) (M : ℝ) (1 / 2 - (M : ℝ)) (1 / 2) : ℝ) : ℂ) * y ^ k) :=
    gsplit_summable_cpow (gsplit_summable_gsplitCpsi M (norm_nonneg y) hy) le_rfl
  have term : ∀ k : ℕ, Pizzetti.Limb.connLogCoeff (1 / 2 - (M : ℂ)) (1 / 2) M k * y ^ k *
      (Complex.log y - Pizzetti.Limb.connLogDigamma (1 / 2 - (M : ℂ)) (1 / 2) M k) =
      ((gsplitCk M k : ℝ) : ℂ) * y ^ k * Complex.log y +
        ((gsplitCk M k * psiComb (k : ℝ) (M : ℝ) (1 / 2 - (M : ℝ)) (1 / 2) : ℝ) : ℂ) * y ^ k := by
    intro k
    rw [gsplit_connLogCoeff, gsplit_connLogDigamma]
    push_cast
    ring
  unfold Pizzetti.Limb.connLogSeries gsplitS1 gsplitS2
  simp only [term]
  rw [Summable.tsum_add (hS1.mul_right (Complex.log y)) hS2, tsum_mul_right]

/-- `ψ`-free part: `gsplitKB` times the coefficients, as a complex series. -/
private lemma gsplit_serEval_GnatB (M : ℕ) (y : ℂ) :
    serEval (GnatB M) y = ((gsplitKB M : ℝ) : ℂ) * gsplitS1 M y := by
  unfold serEval gsplitS1
  rw [← tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  rw [gsplit_GnatB_eq]
  push_cast
  ring

/-- Complex series of `GnatC`. -/
private lemma gsplit_serEval_GnatC (M : ℕ) (y : ℂ) :
    serEval (GnatC M) y = ((gsplitKB M : ℝ) : ℂ) * gsplitS2 M y := by
  unfold serEval gsplitS2
  rw [← tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  rw [gsplit_GnatC_eq]
  push_cast
  ring

/-- `B̃ = 1/2 - M` expansion of the polynomial part: `(a)_k` at `a = 1/2 - M`. -/
private lemma gsplit_asc_B (M k : ℕ) :
    (ascPochhammer ℂ k).eval (1 / 2 - (M : ℂ)) =
      (((ascPochhammer ℝ k).eval (1 / 2 - (M : ℝ)) : ℝ) : ℂ) := by
  rw [gsplit_asc_cast]
  congr 1
  push_cast; ring

/-- `(1/2)_k` as a complex Pochhammer evaluation. -/
private lemma gsplit_asc_h (k : ℕ) :
    (ascPochhammer ℂ k).eval (1 / 2 : ℂ) = (((ascPochhammer ℝ k).eval (1 / 2 : ℝ) : ℝ) : ℂ) := by
  rw [gsplit_asc_cast]
  norm_num

/-- The polynomial part of the integer lens, as the complex series `serEval (GnatA M)`. -/
private lemma gsplit_GnatA_part (M : ℕ) (y : ℂ) :
    (Real.pi : ℂ) * ((((Real.Gamma (1 / 2) : ℝ) : ℂ) *
      ((Real.Gamma (1 / 2 + (M : ℝ)) : ℝ) : ℂ))⁻¹ *
        Pizzetti.Limb.connLogFinite (1 / 2 - (M : ℂ)) (1 / 2) M y) =
      serEval (GnatA M) y := by
  unfold serEval
  rw [tsum_eq_sum (s := Finset.range M) (fun n hn => by
    have : ¬ n < M := fun h => hn (Finset.mem_range.2 h)
    simp [GnatA, this])]
  unfold Pizzetti.Limb.connLogFinite
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hkM : k < M := Finset.mem_range.1 hk
  simp only [GnatA, hkM, ↓reduceIte]
  rw [gsplit_asc_B, gsplit_asc_h, neg_pow y k]
  push_cast
  ring

/-! ### Summability at every radius `ρ < 1` -/

/-- Proof plan: `Pizzetti.Contact.summable_coeff_mul_pow` needs `0 < a`; here `a < 0`. Instead
use `ordinaryHypergeometricSeries_radius_eq_one ℝ a b c` with `c = 1 - ν ∉ -ℕ` and
`a, b ∉ -ℕ` when `γ ∉ ℤ`, and `summable_of_ne_finset_zero` (polynomial) when `-(γ+1+j) ∈ -ℕ`
(`ascPochhammer_eval_neg_coe_nat_of_lt`); or uniformly via the ratio bound
`ohc_succ` + `abs_succ_le_rbar` and `tail_le_geometric` at a large `n₀`
(`n₀ + a, n₀ + b, n₀ + c > 0`, `rbar → 1`). The second route avoids the case split. -/
theorem summable_GsplitA {γ : ℝ} (hγ : 0 < γ) (j : ℕ)
    (hνint : ∀ k : ℤ, γ + 3 / 2 + (j : ℝ) ≠ k) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun n : ℕ => |GsplitA γ j n| * ρ ^ n) := by
  by_cases hm : ∃ m : ℕ, -(γ + 1 + (j : ℝ)) = -(m : ℝ)
  · obtain ⟨m, hm⟩ := hm
    refine summable_of_ne_finset_zero (s := Finset.range (m + 1)) (fun n hn => ?_)
    have hlt : m < n := by
      rw [Finset.mem_range, not_lt] at hn
      omega
    have hz : GsplitA γ j n = 0 := by
      simp only [GsplitA]
      unfold ordinaryHypergeometricCoefficient
      rw [hm, ascPochhammer_eval_neg_natCast_of_lt hlt]
      simp
    rw [hz]
    simp
  · push_neg at hm
    simp only [GsplitA]
    refine gsplit_summable_of_habc (a := -(γ + 1 + (j : ℝ))) (b := 1 / 2)
      (c := 1 - (γ + 3 / 2 + (j : ℝ))) ?_ (GsplitK1 γ j) hρ0 hρ1
    intro kn
    refine ⟨fun h => hm kn ?_, fun h => ?_, fun h => hνint ((kn : ℤ) + 1) ?_⟩
    · linarith
    · have := (Nat.cast_nonneg (α := ℝ) kn)
      linarith
    · push_cast
      linarith

/-- Proof plan: `Pizzetti.Contact.summable_coeff_mul_pow` with `a = γ+2+j > 0`, `b = 1/2`,
`c = 1 + ν > 0` (`nat_ne_neg_of_int` not needed: `c > 0`). -/
theorem summable_GsplitB {γ : ℝ} (hγ : 0 < γ) (j : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun n : ℕ => |GsplitB γ j n| * ρ ^ n) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  simp only [GsplitB]
  exact summable_coeff_mul_pow (by linarith) (by norm_num)
    (fun kn h => by
      have := (Nat.cast_nonneg (α := ℝ) kn)
      linarith)
    (GsplitK2 γ j) hρ0 hρ1

/-- Proof plan: `summable_of_ne_finset_zero (s := range M)` as `summable_natA`
(`Contact/Bridge.lean:852`). -/
theorem summable_GnatA (M : ℕ) (ρ : ℝ) : Summable (fun n : ℕ => |GnatA M n| * ρ ^ n) := by
  refine summable_of_ne_finset_zero (s := Finset.range M) (fun n hn => ?_)
  have : ¬ n < M := fun h => hn (Finset.mem_range.2 h)
  simp [GnatA, this]

/-- Proof plan: `GnatB M n = (K / M!) * ordinaryHypergeometricCoefficient (1/2) (1/2 + M) (1 + M) n`
with `K = -(-1)^M π / (Γ(1/2-M) Γ(1/2))`, because `(n+M)! = M! (1+M)_n`
(`Pizzetti.Contact.ascPochhammer_one_add_eval_mul_factorial`, `Contact/Bridge.lean:470`; compare
`natLc_eq_coeff`); then `Pizzetti.Contact.summable_coeff_mul_pow` (`a = 1/2`, `b = 1/2 + M`,
`c = 1 + M`, all `> 0`). -/
theorem summable_GnatB (M : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun n : ℕ => |GnatB M n| * ρ ^ n) := by
  exact gsplit_summable_GnatB M hρ0 hρ1

/-- Proof plan: `|GnatC M n| = |GnatB M n| |psiComb n M (1/2-M) (1/2)|
≤ codePhi 0 M (1/2-M) (1/2) * |GnatB M n|` by `abs_psiComb_le_codePhi` (arguments `n+1`,
`n+M+1`, `n+1/2`, `n+M+1/2`, all `> 0`, for every `M`) and `codePhi_antitone_nat`
(`0 < M+1`, `0 < M + (1/2-M)`, `0 < M + 1/2`). Conclude by `Summable.of_nonneg_of_le` and
`(summable_GnatB M hρ0 hρ1).mul_left`. -/
theorem summable_GnatC (M : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun n : ℕ => |GnatC M n| * ρ ^ n) := by
  exact gsplit_summable_GnatC M hρ0 hρ1

/-! ### Integer excess, lens -/

/-- **Integer excess `ν = M`, lens** (DLMF 15.8.10):
`π G_j(1 - y) = A(y) + y^M (B_l(y) ln y + B_c(y))`.

Proof plan: `Gfun_eq_hypergeometric`; with `a = 1/2 - M` (from `hM`), `b = 1/2`,
`a + b + M = 1`, apply `ordinaryHypergeometric_one_sub_eq_connection_nat_general M`
(`-M < Re a = 1/2 - M`, `hc`: `1 ≠ -k`). Split `connLogSeries` into the `log y` part and the
digamma part as in `Pizzetti.Contact.connLogSeries_half` (`Contact/Bridge.lean:727`):
`connLogCoeff (1/2-M) (1/2) M k = ((1/2)_k (1/2+M)_k / (k! (k+M)!) : ℝ)` and
`connLogDigamma (1/2-M) (1/2) M k = -(psiComb k M (1/2-M) (1/2) : ℝ)`
(`Complex.digamma_ofReal`, all arguments real). `connLogFinite` matches `GnatA M` termwise
(`ascPochhammer` cast lemma as `ascPochhammer_eval_ofReal_cast'`, private in Bridge: copy it).
`(-y)^M = (-1)^M y^M`, `Complex.cpow_natCast`. Summability of both pieces from
`summable_GnatB`, `summable_GnatC` below (prove those first). -/
theorem piGfun_one_sub_eq_natSplit_lens {γ : ℝ} (hγ : 0 < γ) (j M : ℕ)
    (hM : γ + 3 / 2 + (j : ℝ) = (M : ℝ)) {y : ℂ} (hy : ‖y‖ < 1) (hy1 : ‖1 - y‖ < 1) :
    (Real.pi : ℂ) * Gfun γ j (1 - y) =
      serEval (GnatA M) y + y ^ ((M : ℝ) : ℂ) *
        (serEval (GnatB M) y * Complex.log y + serEval (GnatC M) y) := by
  have hMc : (γ : ℂ) + 3 / 2 + (j : ℂ) = (M : ℂ) := by
    have h := congrArg (fun x : ℝ => (x : ℂ)) hM
    push_cast at h
    exact h
  have hA : -((γ : ℂ) + 1 + (j : ℂ)) = (1 / 2 : ℂ) - (M : ℂ) := by
    linear_combination -hMc
  have hGf : Gfun γ j (1 - y) =
      ordinaryHypergeometric ((1 / 2 : ℂ) - (M : ℂ)) (1 / 2) 1 (1 - y) := by
    rw [Gfun_eq_hypergeometric γ j hy1, hA]
  have hc : ∀ k : ℕ, (1 / 2 : ℂ) - (M : ℂ) + 1 / 2 + (M : ℂ) ≠ -(k : ℂ) := by
    intro k h
    have h' : (1 : ℂ) = -(k : ℂ) := by linear_combination h
    have h1 := congrArg Complex.re h'
    simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at h1
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hre : -(M : ℝ) < ((1 / 2 : ℂ) - (M : ℂ)).re := by
    rw [Complex.sub_re, Complex.natCast_re]
    have : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
    rw [this]
    linarith
  have hT := ordinaryHypergeometric_one_sub_eq_connection_nat_general
    (a := (1 / 2 : ℂ) - (M : ℂ)) (b := 1 / 2) M hre (by norm_num) hc hy hy1
  have e1 : (1 / 2 : ℂ) - (M : ℂ) + 1 / 2 + (M : ℂ) = 1 := by ring
  rw [e1] at hT
  have g1 : (1 / 2 : ℂ) - (M : ℂ) + (M : ℂ) = 1 / 2 := by ring
  have G12 : Complex.Gamma (1 / 2 : ℂ) = ((Real.Gamma (1 / 2) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; norm_num
  have G12M : Complex.Gamma (1 / 2 + (M : ℂ)) = ((Real.Gamma (1 / 2 + (M : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; congr 1; push_cast; ring
  have GBm : Complex.Gamma ((1 / 2 : ℂ) - (M : ℂ)) =
      ((Real.Gamma (1 / 2 - (M : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; congr 1; push_cast; ring
  have GBM : Complex.Gamma ((1 / 2 : ℂ) - (M : ℂ) + (M : ℂ)) =
      ((Real.Gamma (1 / 2) : ℝ) : ℂ) := by
    rw [g1, G12]
  rw [hGf, hT, Complex.Gamma_one, one_mul, GBM, G12M, GBm, G12, Complex.ofReal_natCast,
    Complex.cpow_natCast, gsplit_serEval_GnatB, gsplit_serEval_GnatC,
    gsplit_connLogSeries M hy]
  have hfin := gsplit_GnatA_part M y
  have hkey : (Real.pi : ℂ) * ((-y) ^ M / (((Real.Gamma (1 / 2 - (M : ℝ)) : ℝ) : ℂ) *
      ((Real.Gamma (1 / 2) : ℝ) : ℂ)) * (gsplitS1 M y * Complex.log y + gsplitS2 M y)) =
      -(y ^ M * (((gsplitKB M : ℝ) : ℂ) * (gsplitS1 M y * Complex.log y + gsplitS2 M y))) := by
    unfold gsplitKB
    push_cast
    rw [neg_pow y M]
    ring
  linear_combination hfin - hkey

/-! ### Summability and the identity theorem -/

/-- Identity theorem for `π G_j`: a split valid on the lens holds on
`ball 0 ρ ∩ {Re y > 0}` for `0 < ρ < 1`.

Proof plan: copy `Pizzetti.Contact.Hfun_eq_of_lens_gen` (`Contact/Bridge.lean:789`) with
`Hfun γ j` replaced by `fun κ => (π : ℂ) * Gfun γ j κ` and `differentiableAt_Hfun` by
`(differentiableAt_Gfun γ j hk).const_mul _` (`Contact/CertifiedPieces.lean:355`). -/
theorem piGfun_eq_of_lens_gen {γ : ℝ} (j : ℕ) {ν : ℝ} {A B C : ℕ → ℝ}
    (hA : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → Summable (fun n : ℕ => |A n| * ρ ^ n))
    (hB : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → Summable (fun n : ℕ => |B n| * ρ ^ n))
    (hC : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → Summable (fun n : ℕ => |C n| * ρ ^ n))
    (hlens : ∀ y : ℂ, ‖y‖ < 1 → ‖1 - y‖ < 1 →
      (Real.pi : ℂ) * Gfun γ j (1 - y) =
        serEval A y + y ^ (ν : ℂ) * (serEval B y * Complex.log y + serEval C y))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {y : ℂ}
    (hy : y ∈ Metric.ball (0 : ℂ) ρ ∩ {y : ℂ | 0 < y.re}) :
    (Real.pi : ℂ) * Gfun γ j (1 - y) =
      serEval A y + y ^ (ν : ℂ) * (serEval B y * Complex.log y + serEval C y) := by
  set U : Set ℂ := Metric.ball (0 : ℂ) ρ ∩ {y : ℂ | 0 < y.re} with hUdef
  have hUo : IsOpen U :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hUc : IsPreconnected U :=
    ((convex_ball (0 : ℂ) ρ).inter (convex_halfSpace_re_gt 0)).isPreconnected
  have hF : AnalyticOnNhd ℂ (fun y : ℂ => (Real.pi : ℂ) * Gfun γ j (1 - y)) U := by
    refine DifferentiableOn.analyticOnNhd (fun y hy' => ?_) hUo
    have hk : (1 : ℂ) - (1 - y) ∈ Complex.slitPlane := by
      rw [sub_sub_cancel]
      exact Complex.mem_slitPlane_iff.2 (Or.inl hy'.2)
    have hd := (differentiableAt_Gfun γ j hk).comp y
      (by fun_prop : DifferentiableAt ℂ (fun y : ℂ => 1 - y) y)
    exact (hd.const_mul (Real.pi : ℂ)).differentiableWithinAt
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
  have hfg : (fun y : ℂ => (Real.pi : ℂ) * Gfun γ j (1 - y)) =ᶠ[nhds z0]
      (fun y : ℂ => serEval A y + y ^ (ν : ℂ) * (serEval B y * Complex.log y + serEval C y)) := by
    filter_upwards [hUo.mem_nhds hz0U, hlensN] with y hyU hy1
    have hyb : ‖y‖ < 1 := by
      have h1 := hyU.1
      rw [mem_ball_zero_iff] at h1
      linarith
    exact hlens y hyb hy1
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG hUc hz0U hfg hy

/-! ### The `ConnectionSplit` instances (item 4) -/

/-- **Item 4, non-integer excess.** For `0 < γ`, `0 < r < 1`, `γ + 3/2 ∉ ℤ`, the function
`𝓕_j = π G_j` admits the connection splitting about argument `1` with exponent
`μ = γ + 3/2 + j`, coefficients `GsplitA`, `0`, `GsplitB` (pinned by
`connectionSplit_piGfun_nonint_coeffs`).

Construction plan: as `connectionSplit_Hfun_nonint` (`Contact/Bridge.lean:386`):
`a := GsplitA γ j`, `bl := fun _ => 0`, `bc := GsplitB γ j`; summability from the lemmas
above; `eq` from `piGfun_eq_of_lens_gen` (radius `(r+1)/2`) applied to
`piGfun_one_sub_eq_split_lens` (with `serEval_zero_fun`, `zero_mul`, `zero_add`). Do not use
`rw` on the type (keep the projections definitional). -/
def connectionSplit_piGfun_nonint {γ : ℝ} (hγ : 0 < γ) (j : ℕ) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (hγint : ∀ k : ℤ, γ + 3 / 2 ≠ k) :
    ConnectionSplit (fun κ => (Real.pi : ℂ) * Gfun γ j κ) (γ + 3 / 2 + (j : ℝ)) r := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hνint : ∀ k : ℤ, γ + 3 / 2 + (j : ℝ) ≠ k := fun k h =>
    hγint (k - (j : ℤ)) (by push_cast; linarith)
  refine
    { a := GsplitA γ j
      bl := fun _ => 0
      bc := GsplitB γ j
      summable_a := summable_GsplitA hγ j hνint hr0.le hr1
      summable_bl := by simp
      summable_bc := summable_GsplitB hγ j hr0.le hr1
      eq := ?_ }
  intro y hy hre
  exact piGfun_eq_of_lens_gen (γ := γ) j (ν := γ + 3 / 2 + (j : ℝ))
    (A := GsplitA γ j) (B := fun _ => (0 : ℝ)) (C := GsplitB γ j)
    (fun ρ h0 h1 => summable_GsplitA hγ j hνint h0 h1)
    (fun ρ _ _ => by simp)
    (fun ρ h0 h1 => summable_GsplitB hγ j h0 h1)
    (fun y hy1 hy2 => by
      rw [serEval_zero_fun, zero_mul, zero_add]
      exact piGfun_one_sub_eq_split_lens hγ j hνint hy1 hy2)
    (ρ := (r + 1) / 2) (by linarith) (by linarith)
    ⟨mem_ball_zero_iff.2 (by linarith), hre⟩

/-- The coefficients of `connectionSplit_piGfun_nonint` are the code's.

Proof plan: `⟨rfl, rfl, rfl⟩` once the structure is built with these fields. -/
theorem connectionSplit_piGfun_nonint_coeffs {γ : ℝ} (hγ : 0 < γ) (j : ℕ) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hγint : ∀ k : ℤ, γ + 3 / 2 ≠ k) :
    (connectionSplit_piGfun_nonint hγ j hr0 hr1 hγint).a = GsplitA γ j ∧
      (connectionSplit_piGfun_nonint hγ j hr0 hr1 hγint).bl = (fun _ => 0) ∧
      (connectionSplit_piGfun_nonint hγ j hr0 hr1 hγint).bc = GsplitB γ j := by
  exact ⟨rfl, rfl, rfl⟩

/-- **Item 4, integer excess** (`γ + 3/2 = m ∈ ℕ`, half-integer `γ`, odd `α`): the splitting of
`π G_j` with `μ = γ + 3/2 + j = m + j` and coefficients `GnatA`, `GnatB`, `GnatC` at
`M = m + j` (pinned by `connectionSplit_piGfun_nat_coeffs`).

Construction plan: as `connectionSplit_Hfun_nat` (`Contact/Bridge.lean:862`) but without
rewriting the type: prove the `eq` field by rewriting
`((γ + 3/2 + j : ℝ) : ℂ) = ((m + j : ℕ) : ℝ)` inside it, from
`piGfun_eq_of_lens_gen` and `piGfun_one_sub_eq_natSplit_lens`. -/
def connectionSplit_piGfun_nat {γ : ℝ} (hγ : 0 < γ) (m : ℕ) (hm : γ + 3 / 2 = (m : ℝ))
    (j : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ConnectionSplit (fun κ => (Real.pi : ℂ) * Gfun γ j κ) (γ + 3 / 2 + (j : ℝ)) r := by
  have hM : γ + 3 / 2 + (j : ℝ) = ((m + j : ℕ) : ℝ) := by
    push_cast
    linarith
  refine
    { a := GnatA (m + j)
      bl := GnatB (m + j)
      bc := GnatC (m + j)
      summable_a := summable_GnatA (m + j) r
      summable_bl := summable_GnatB (m + j) hr0.le hr1
      summable_bc := summable_GnatC (m + j) hr0.le hr1
      eq := ?_ }
  intro y hy hre
  exact piGfun_eq_of_lens_gen (γ := γ) j (ν := γ + 3 / 2 + (j : ℝ))
    (A := GnatA (m + j)) (B := GnatB (m + j)) (C := GnatC (m + j))
    (fun ρ _ _ => summable_GnatA (m + j) ρ)
    (fun ρ h0 h1 => summable_GnatB (m + j) h0 h1)
    (fun ρ h0 h1 => summable_GnatC (m + j) h0 h1)
    (fun y hy1 hy2 => by
      rw [hM]
      exact piGfun_one_sub_eq_natSplit_lens hγ j (m + j) hM hy1 hy2)
    (ρ := (r + 1) / 2) (by linarith) (by linarith)
    ⟨mem_ball_zero_iff.2 (by linarith), hre⟩

/-- The coefficients of `connectionSplit_piGfun_nat` are the code's.

Proof plan: `⟨rfl, rfl, rfl⟩`. -/
theorem connectionSplit_piGfun_nat_coeffs {γ : ℝ} (hγ : 0 < γ) (m : ℕ)
    (hm : γ + 3 / 2 = (m : ℝ)) (j : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (connectionSplit_piGfun_nat hγ m hm j hr0 hr1).a = GnatA (m + j) ∧
      (connectionSplit_piGfun_nat hγ m hm j hr0 hr1).bl = GnatB (m + j) ∧
      (connectionSplit_piGfun_nat hγ m hm j hr0 hr1).bc = GnatC (m + j) := by
  exact ⟨rfl, rfl, rfl⟩

end Pizzetti.Cert
