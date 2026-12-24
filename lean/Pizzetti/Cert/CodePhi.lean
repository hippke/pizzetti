import Pizzetti.Cert.Defs

/-!
# Group C, package CodePhi: the code's digamma bound and majorant sums (audit items 1, 5)

* Item 1. `_proven.py:157-162` `_phi` (Julia `proven.jl:118`) bounds
  `|ψ_n| = |-ψ(n+1) - ψ(n+m+1) + ψ(a+n+m) + ψ(b+n+m)|` (supplement l. 296-299, Lemma 4(b)
  and `|ln(X/Y)| ≤ |X-Y|/min(X,Y)`). The Lean majorant of the earlier round,
  `Pizzetti.Contact.PhiPsi` (`Contact/Majorants.lean:517`), is weaker:
  `codePhi_le_PhiPsi`. The code's explicit-term bound `_psi_abs` (`_proven.py:233-243`) is
  `abs_psiComb_le_codePsiAbs`. All digamma arguments are positive in the code's use
  (`≥ 1/2`, `abs_psiComb_le_codePhi_fam0/fam1`).
* Item 5. `_gauss_maj` (`_proven.py:117-140`) and the slot-3 branch of `table_maj`
  (`_proven.py:198-221`) return upper bounds of `∑_{n ≥ n_from} |t_n| ρ^n`
  (`tsum_abs_le_gaussMajStop`, `tsum_abs_mul_psi_le_logMajStop`); the coefficient sequences of
  the code satisfy the contiguous recurrences (`ohc_succ`, `GnatB_succ`).

Floating-point rounding is out of scope.
-/

set_option autoImplicit false

noncomputable section

open Finset Pizzetti Pizzetti.Contact

namespace Pizzetti.Cert

/-! ### Helpers (private to this file) -/

/-- Summability is invariant under a shift of the index by a fixed `k`. -/
private lemma cphi_summable_shift_iff {g : ℕ → ℝ} (k : ℕ) :
    Summable (fun i => g (k + i)) ↔ Summable g := by
  have h := summable_nat_add_iff (f := g) k
  have e : (fun i => g (k + i)) = (fun n => g (n + k)) := funext fun i => by rw [add_comm]
  rw [e]
  exact h

/-- Splitting a series at index `N + 1` after the finite block `[k, N]`. -/
private lemma cphi_tsum_split {g : ℕ → ℝ} (hg : Summable g) {k N : ℕ} (hkN : k ≤ N) :
    ∑' i, g (k + i) = ∑ n ∈ Icc k N, g n + ∑' i, g (N + 1 + i) := by
  have hs : Summable (fun i => g (k + i)) := (cphi_summable_shift_iff k).2 hg
  have h := hs.sum_add_tsum_nat_add (N + 1 - k)
  have e1 : Icc k N = Ico k (N + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have e2 : ∀ i, k + (i + (N + 1 - k)) = N + 1 + i := fun i => by omega
  simp only [e2] at h
  rw [← h, e1, Finset.sum_Ico_eq_sum_range]

/-- Geometric tail of `|t_n| ρ^n` strictly after `N`:
`∑_{i} |t_{N+1+i}| ρ^{N+1+i} ≤ |t_N| ρ^N q/(1-q)`, `q = r̄(N) ρ`; also summability of
`|t_n| ρ^n` over all `n`. -/
private lemma cphi_tail_after {t : ℕ → ℝ} {a b c ρ : ℝ} {N : ℕ}
    (hrec : ∀ n : ℕ, t (n + 1) = t n * (((n : ℝ) + a) * ((n : ℝ) + b) /
      (((n : ℝ) + c) * ((n : ℝ) + 1))))
    (ha : 0 < (N : ℝ) + a) (hb : 0 < (N : ℝ) + b) (hc : 0 < (N : ℝ) + c)
    (hρ : 0 ≤ ρ) (hq : rbar a b c N * ρ < 1) :
    Summable (fun n : ℕ => |t n| * ρ ^ n) ∧
      ∑' i, |t (N + 1 + i)| * ρ ^ (N + 1 + i) ≤
        |t N| * ρ ^ N * (rbar a b c N * ρ) / (1 - rbar a b c N * ρ) := by
  obtain ⟨hsum, hbd⟩ := tail_le_geometric hrec ha hb hc hρ hq
  refine ⟨(cphi_summable_shift_iff N).1 hsum, ?_⟩
  have e : ∑' i, |t (N + 1 + i)| * ρ ^ (N + 1 + i) =
      ∑' i, |t (N + (i + 1))| * ρ ^ (N + (i + 1)) :=
    tsum_congr fun i => by simp only [show N + (i + 1) = N + 1 + i by omega]
  have hz := hsum.tsum_eq_zero_add
  simp only [Nat.add_zero] at hz
  have hq1 : (1 - rbar a b c N * ρ) ≠ 0 := (sub_pos.2 hq).ne'
  have hid : |t N| * ρ ^ N / (1 - rbar a b c N * ρ) - |t N| * ρ ^ N =
      |t N| * ρ ^ N * (rbar a b c N * ρ) / (1 - rbar a b c N * ρ) := by
    field_simp
    ring
  rw [e]
  linarith [hz, hbd, hid]

/-- The logarithmic coefficient summand `|t_n ψ_n| ρ^n` (`ψ_n = psiComb n mi a b`). -/
private def cphiG (tl : ℕ → ℝ) (mi a b ρ : ℝ) (n : ℕ) : ℝ :=
  |tl n * psiComb (n : ℝ) mi a b| * ρ ^ n

/-! ### Item 1: the digamma combination and the code's bounds -/

/-- Two-sided bound of the digamma combination, transcribed from `_psi_abs`.

Proof plan: set `x1 = x+1`, …, `x4 = x+mi+b`; apply `Pizzetti.Contact.digamma_le_log` and
`Pizzetti.Contact.log_sub_inv_le_digamma` to each of `x1 … x4` (all `> 0`); `unfold psiComb
codePsiAbs`; then `lo ≤ ψ ≤ up` by `linarith`, and `|ψ| ≤ max |up| |lo|` by
`abs_le.2 ⟨…, …⟩` with `le_max_left`, `le_max_right`, `le_abs_self`, `neg_abs_le`. -/
theorem abs_psiComb_le_codePsiAbs {x mi a b : ℝ} (h1 : 0 < x + 1) (h2 : 0 < x + mi + 1)
    (h3 : 0 < x + mi + a) (h4 : 0 < x + mi + b) :
    |psiComb x mi a b| ≤ codePsiAbs x mi a b := by
  have u1 := digamma_le_log h1
  have l1 := log_sub_inv_le_digamma h1
  have u2 := digamma_le_log h2
  have l2 := log_sub_inv_le_digamma h2
  have u3 := digamma_le_log h3
  have l3 := log_sub_inv_le_digamma h3
  have u4 := digamma_le_log h4
  have l4 := log_sub_inv_le_digamma h4
  unfold psiComb codePsiAbs
  have hU : -Real.digamma (x + 1) - Real.digamma (x + mi + 1) + Real.digamma (x + mi + a) +
      Real.digamma (x + mi + b) ≤
      -(Real.log (x + 1) - 1 / (x + 1)) - (Real.log (x + mi + 1) - 1 / (x + mi + 1)) +
        Real.log (x + mi + a) + Real.log (x + mi + b) := by
    linarith
  have hL : -Real.log (x + 1) - Real.log (x + mi + 1) +
      (Real.log (x + mi + a) - 1 / (x + mi + a)) + (Real.log (x + mi + b) - 1 / (x + mi + b)) ≤
      -Real.digamma (x + 1) - Real.digamma (x + mi + 1) + Real.digamma (x + mi + a) +
        Real.digamma (x + mi + b) := by
    linarith
  exact (abs_le_max_abs_abs hL hU).trans_eq (max_comm _ _)

/-- **Item 1.** The code's `Φ` bounds `|ψ_n|`.

Proof plan: with `L = ln(x3/x1) + ln(x4/x2)` (`Real.log_div`), the digamma inequalities give
`L - 1/x3 - 1/x4 ≤ ψ ≤ L + 1/x1 + 1/x2`, hence `|ψ| ≤ |L| + max(1/x1+1/x2, 1/x3+1/x4)`.
`Pizzetti.Contact.abs_log_div_le` gives `|ln(x3/x1)| ≤ |x3-x1|/min x3 x1` and
`x3 - x1 = mi+a-1`, `min x3 x1 = x + min 1 (mi+a)` (`min_add_add_left`); likewise for
`x4/x2` with `x + mi + min 1 b`. Finish with `abs_add_le` and `linarith`. -/
theorem abs_psiComb_le_codePhi {x mi a b : ℝ} (h1 : 0 < x + 1) (h2 : 0 < x + mi + 1)
    (h3 : 0 < x + mi + a) (h4 : 0 < x + mi + b) :
    |psiComb x mi a b| ≤ codePhi x mi a b := by
  have u1 := digamma_le_log h1
  have l1 := log_sub_inv_le_digamma h1
  have u2 := digamma_le_log h2
  have l2 := log_sub_inv_le_digamma h2
  have u3 := digamma_le_log h3
  have l3 := log_sub_inv_le_digamma h3
  have u4 := digamma_le_log h4
  have l4 := log_sub_inv_le_digamma h4
  have hA : |Real.log ((x + mi + a) / (x + 1))| ≤ |mi + a - 1| / (x + min 1 (mi + a)) := by
    have h := abs_log_div_le h3 h1
    have e1 : x + mi + a - (x + 1) = mi + a - 1 := by ring
    have e2 : min (x + mi + a) (x + 1) = x + min 1 (mi + a) := by
      rw [show x + mi + a = x + (mi + a) by ring, min_comm (x + (mi + a)) (x + 1),
        min_add_add_left]
    rw [e1, e2] at h
    exact h
  have hB : |Real.log ((x + mi + b) / (x + mi + 1))| ≤ |b - 1| / (x + mi + min 1 b) := by
    have h := abs_log_div_le h4 h2
    have e1 : x + mi + b - (x + mi + 1) = b - 1 := by ring
    have e2 : min (x + mi + b) (x + mi + 1) = x + mi + min 1 b := by
      rw [min_comm (x + mi + b) (x + mi + 1), min_add_add_left]
    rw [e1, e2] at h
    exact h
  have hLabs : |Real.log ((x + mi + a) / (x + 1)) + Real.log ((x + mi + b) / (x + mi + 1))| ≤
      |mi + a - 1| / (x + min 1 (mi + a)) + |b - 1| / (x + mi + min 1 b) :=
    (abs_add_le _ _).trans (add_le_add hA hB)
  obtain ⟨hLlo, hLhi⟩ := abs_le.1 hLabs
  have hlog : Real.log ((x + mi + a) / (x + 1)) + Real.log ((x + mi + b) / (x + mi + 1)) =
      (Real.log (x + mi + a) - Real.log (x + 1)) +
        (Real.log (x + mi + b) - Real.log (x + mi + 1)) := by
    rw [Real.log_div h3.ne' h1.ne', Real.log_div h4.ne' h2.ne']
  have hMax1 : 1 / (x + 1) + 1 / (x + mi + 1) ≤
      max (1 / (x + 1) + 1 / (x + mi + 1)) (1 / (x + mi + a) + 1 / (x + mi + b)) :=
    le_max_left _ _
  have hMax2 : 1 / (x + mi + a) + 1 / (x + mi + b) ≤
      max (1 / (x + 1) + 1 / (x + mi + 1)) (1 / (x + mi + a) + 1 / (x + mi + b)) :=
    le_max_right _ _
  unfold psiComb codePhi
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith
  · linarith

/-- `Φ ≥ 0` where it is defined.

Proof plan: `x + min 1 (mi+a) = min (x+1) (x+mi+a) > 0` and `x + mi + min 1 b > 0`
(`lt_min`); each of the three terms is nonnegative (`div_nonneg`, `abs_nonneg`,
`le_max_of_le_left`, `positivity` on `1/(x+1) + 1/(x+mi+1)`). -/
theorem codePhi_nonneg {x mi a b : ℝ} (h1 : 0 < x + 1) (h2 : 0 < x + mi + 1)
    (h3 : 0 < x + mi + a) (h4 : 0 < x + mi + b) :
    0 ≤ codePhi x mi a b := by
  have p1 : 0 < x + min 1 (mi + a) := by
    rcases min_choice 1 (mi + a) with h | h <;> rw [h] <;> linarith
  have p2 : 0 < x + mi + min 1 b := by
    rcases min_choice 1 b with h | h <;> rw [h] <;> linarith
  unfold codePhi
  have t1 : 0 ≤ |mi + a - 1| / (x + min 1 (mi + a)) := div_nonneg (abs_nonneg _) p1.le
  have t2 : 0 ≤ |b - 1| / (x + mi + min 1 b) := div_nonneg (abs_nonneg _) p2.le
  have t3 : 0 ≤ 1 / (x + 1) + 1 / (x + mi + 1) :=
    add_nonneg (one_div_nonneg.2 h1.le) (one_div_nonneg.2 h2.le)
  linarith [le_max_left (1 / (x + 1) + 1 / (x + mi + 1)) (1 / (x + mi + a) + 1 / (x + mi + b))]

/-- **Item 1, docstring claim.** `Φ` does not increase with `x` (real `x`).

Proof plan: every denominator `x + const` is positive at `x` and grows with `x`; use
`div_le_div_of_nonneg_left` for `t1`, `t2` and for the four reciprocals, and
`max_le_max` for `t3`; `unfold codePhi; gcongr`-style steps, then `linarith`. -/
theorem codePhi_anti {x x' mi a b : ℝ} (hxx : x ≤ x') (h1 : 0 < x + 1) (h2 : 0 < x + mi + 1)
    (h3 : 0 < x + mi + a) (h4 : 0 < x + mi + b) :
    codePhi x' mi a b ≤ codePhi x mi a b := by
  have p1 : 0 < x + min 1 (mi + a) := by
    rcases min_choice 1 (mi + a) with h | h <;> rw [h] <;> linarith
  have p2 : 0 < x + mi + min 1 b := by
    rcases min_choice 1 b with h | h <;> rw [h] <;> linarith
  have T1 : |mi + a - 1| / (x' + min 1 (mi + a)) ≤ |mi + a - 1| / (x + min 1 (mi + a)) :=
    div_le_div_of_nonneg_left (abs_nonneg _) p1 (by linarith)
  have T2 : |b - 1| / (x' + mi + min 1 b) ≤ |b - 1| / (x + mi + min 1 b) :=
    div_le_div_of_nonneg_left (abs_nonneg _) p2 (by linarith)
  have M1 : 1 / (x' + 1) ≤ 1 / (x + 1) := one_div_le_one_div_of_le h1 (by linarith)
  have M2 : 1 / (x' + mi + 1) ≤ 1 / (x + mi + 1) := one_div_le_one_div_of_le h2 (by linarith)
  have M3 : 1 / (x' + mi + a) ≤ 1 / (x + mi + a) := one_div_le_one_div_of_le h3 (by linarith)
  have M4 : 1 / (x' + mi + b) ≤ 1 / (x + mi + b) := one_div_le_one_div_of_le h4 (by linarith)
  have hmax : max (1 / (x' + 1) + 1 / (x' + mi + 1)) (1 / (x' + mi + a) + 1 / (x' + mi + b)) ≤
      max (1 / (x + 1) + 1 / (x + mi + 1)) (1 / (x + mi + a) + 1 / (x + mi + b)) := by
    apply max_le
    · exact le_trans (add_le_add M1 M2) (le_max_left _ _)
    · exact le_trans (add_le_add M3 M4) (le_max_right _ _)
  unfold codePhi
  linarith

/-- `n ↦ Φ(n)` is antitone on `ℕ` (the form used by `tail_weighted_le`).

Proof plan: `antitone_nat_of_succ_le` (or directly `fun n n' h => codePhi_anti …`) with the
positivity hypotheses at `x = n ≥ 0` from `Nat.cast_nonneg`. -/
theorem codePhi_antitone_nat {mi a b : ℝ} (h2 : 0 < mi + 1) (h3 : 0 < mi + a)
    (h4 : 0 < mi + b) : Antitone (fun n : ℕ => codePhi (n : ℝ) mi a b) := by
  apply antitone_nat_of_succ_le
  intro n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  show codePhi ((n + 1 : ℕ) : ℝ) mi a b ≤ codePhi (n : ℝ) mi a b
  rw [Nat.cast_succ]
  exact codePhi_anti (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

/-- The code's `Φ` is at most the earlier round's `PhiPsi` (so it is the tighter bound), for
`A = mi + a`, `B = mi + b`, `D = mi + 1`.

Proof plan: `unfold codePhi PhiPsi`; rewrite `n + min 1 A = min (A+n) (1+n)`,
`n + mi + min 1 b = min (B+n) (D+n)` (`min_add_add_left`, `add_comm`); then
`|A-1|/m₁ + |B-D|/m₂ + max(1/(n+1)+1/(n+D), 1/(n+A)+1/(n+B)) ≤ (|A-1|+1)/m₁ + (|B-D|+1)/m₂`
because each reciprocal is `≤ 1/m₁` or `≤ 1/m₂` (`one_div_le_one_div_of_le`, `max_le`). -/
theorem codePhi_le_PhiPsi {mi a b : ℝ} (hA : 0 < mi + a) (hB : 0 < mi + b) (hD : 0 < mi + 1)
    (n : ℕ) : codePhi n mi a b ≤ PhiPsi (mi + a) (mi + b) (mi + 1) n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e1 : (n : ℝ) + min 1 (mi + a) = min (mi + a + n) (1 + n) := by
    rcases le_total (mi + a) 1 with h | h
    · rw [min_eq_right h, min_eq_left (show mi + a + (n : ℝ) ≤ 1 + n by linarith)]
      ring
    · rw [min_eq_left h, min_eq_right (show 1 + (n : ℝ) ≤ mi + a + n by linarith)]
      ring
  have e2 : (n : ℝ) + mi + min 1 b = min (mi + b + n) (mi + 1 + n) := by
    rcases le_total b 1 with h | h
    · rw [min_eq_right h, min_eq_left (show mi + b + (n : ℝ) ≤ mi + 1 + n by linarith)]
      ring
    · rw [min_eq_left h, min_eq_right (show mi + 1 + (n : ℝ) ≤ mi + b + n by linarith)]
      ring
  have e3 : mi + b - (mi + 1) = b - 1 := by ring
  have hm1 : 0 < min (mi + a + n) (1 + n) := lt_min (by linarith) (by linarith)
  have hm2 : 0 < min (mi + b + n) (mi + 1 + n) := lt_min (by linarith) (by linarith)
  have hs1 : (|mi + a - 1| + 1) / min (mi + a + n) (1 + n) =
      |mi + a - 1| / min (mi + a + n) (1 + n) + 1 / min (mi + a + n) (1 + n) := add_div _ _ _
  have hs2 : (|b - 1| + 1) / min (mi + b + n) (mi + 1 + n) =
      |b - 1| / min (mi + b + n) (mi + 1 + n) + 1 / min (mi + b + n) (mi + 1 + n) :=
    add_div _ _ _
  have k1 : 1 / ((n : ℝ) + 1) ≤ 1 / min (mi + a + n) (1 + n) :=
    one_div_le_one_div_of_le hm1 (by linarith [min_le_right (mi + a + n) (1 + n)])
  have k2 : 1 / ((n : ℝ) + mi + 1) ≤ 1 / min (mi + b + n) (mi + 1 + n) :=
    one_div_le_one_div_of_le hm2 (by linarith [min_le_right (mi + b + n) (mi + 1 + n)])
  have k3 : 1 / ((n : ℝ) + mi + a) ≤ 1 / min (mi + a + n) (1 + n) :=
    one_div_le_one_div_of_le hm1 (by linarith [min_le_left (mi + a + n) (1 + n)])
  have k4 : 1 / ((n : ℝ) + mi + b) ≤ 1 / min (mi + b + n) (mi + 1 + n) :=
    one_div_le_one_div_of_le hm2 (by linarith [min_le_left (mi + b + n) (mi + 1 + n)])
  have kmax : max (1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + mi + 1))
      (1 / ((n : ℝ) + mi + a) + 1 / ((n : ℝ) + mi + b)) ≤
      1 / min (mi + a + n) (1 + n) + 1 / min (mi + b + n) (mi + 1 + n) :=
    max_le (by linarith) (by linarith)
  unfold codePhi PhiPsi
  rw [e1, e2, e3]
  linarith

/-- Code instance, family 0 (`a = b = 1/2`, `H_j`), logarithmic case `mi = M ≥ 1`.

Proof plan: `abs_psiComb_le_codePhi` with the four positivity facts from `n ≥ 0`, `M ≥ 1`. -/
theorem abs_psiComb_le_codePhi_fam0 (M : ℕ) (hM : 1 ≤ M) (n : ℕ) :
    |psiComb n M (1 / 2) (1 / 2)| ≤ codePhi n M (1 / 2) (1 / 2) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  exact abs_psiComb_le_codePhi (by linarith) (by linarith) (by linarith) (by linarith)

/-- Code instance, family 1 (`a = -(γ+1+j) = 1/2 - M`, `b = 1/2`, `π G_j`), logarithmic case:
all digamma arguments are `≥ 1/2` (supplement l. 296).

Proof plan: as `abs_psiComb_le_codePhi_fam0`; `x + M + (1/2 - M) = x + 1/2 > 0`. -/
theorem abs_psiComb_le_codePhi_fam1 (M : ℕ) (hM : 1 ≤ M) (n : ℕ) :
    |psiComb n M (1 / 2 - M) (1 / 2)| ≤ codePhi n M (1 / 2 - M) (1 / 2) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  exact abs_psiComb_le_codePhi (by linarith) (by linarith) (by linarith) (by linarith)

/-! ### `_gauss_maj` and `table_maj` (item 5) -/

/-- **`_gauss_maj`.** If the loop stops at `n_stop ≥ n_from` with `n_stop + a, + b, + c > 0` and
`q = r̄(n_stop) ρ < 1`, the returned value bounds `∑_{n ≥ n_from} |t_n| ρ^n`.

Proof plan: `Pizzetti.Contact.tail_le_geometric` at `n₀ = nstop` gives summability and
`∑_{n ≥ nstop} ≤ |t_nstop| ρ^nstop / (1-q)`. Split `∑' i, f (nfrom + i)` with
`Summable.sum_add_tsum_nat_add` at `nstop - nfrom + 1` terms (or `sum_add_tsum_nat_add'`),
identify the finite part with `∑ n ∈ Icc nfrom nstop` minus the `n = nstop` term
(`Finset.sum_Ioc_consecutive`, `Nat.Icc_succ_left`), and use
`1/(1-q) = 1 + q/(1-q)`; `field_simp; ring`/`linarith`. Summability of the `nfrom`-shift from
the `nstop`-shift by `summable_nat_add_iff`. -/
theorem tsum_abs_le_gaussMajStop {t : ℕ → ℝ} {a b c ρ : ℝ} {nfrom nstop : ℕ}
    (hrec : ∀ n : ℕ, t (n + 1) = t n * (((n : ℝ) + a) * ((n : ℝ) + b) /
      (((n : ℝ) + c) * ((n : ℝ) + 1))))
    (hnf : nfrom ≤ nstop) (ha : 0 < (nstop : ℝ) + a) (hb : 0 < (nstop : ℝ) + b)
    (hc : 0 < (nstop : ℝ) + c) (hρ : 0 ≤ ρ) (hq : rbar a b c nstop * ρ < 1) :
    Summable (fun i => |t (nfrom + i)| * ρ ^ (nfrom + i)) ∧
      ∑' i, |t (nfrom + i)| * ρ ^ (nfrom + i) ≤ gaussMajStop t a b c ρ nfrom nstop := by
  obtain ⟨hF, htail⟩ := cphi_tail_after (N := nstop) hrec ha hb hc hρ hq
  have hsplit : ∑' i, |t (nfrom + i)| * ρ ^ (nfrom + i) =
      ∑ n ∈ Icc nfrom nstop, |t n| * ρ ^ n + ∑' i, |t (nstop + 1 + i)| * ρ ^ (nstop + 1 + i) :=
    cphi_tsum_split hF hnf
  refine ⟨(cphi_summable_shift_iff nfrom).2 hF, ?_⟩
  rw [hsplit]
  unfold gaussMajStop
  linarith [htail]

/-- `serHat` form (`nfrom = 0`): `Â(ρ) ≤ _gauss_maj(…, nfrom = 0)`.

Proof plan: `tsum_abs_le_gaussMajStop` with `nfrom = 0`, `zero_add`, `serHat`. -/
theorem serHat_le_gaussMajStop {t : ℕ → ℝ} {a b c ρ : ℝ} {nstop : ℕ}
    (hrec : ∀ n : ℕ, t (n + 1) = t n * (((n : ℝ) + a) * ((n : ℝ) + b) /
      (((n : ℝ) + c) * ((n : ℝ) + 1))))
    (ha : 0 < (nstop : ℝ) + a) (hb : 0 < (nstop : ℝ) + b)
    (hc : 0 < (nstop : ℝ) + c) (hρ : 0 ≤ ρ) (hq : rbar a b c nstop * ρ < 1) :
    serHat t ρ ≤ gaussMajStop t a b c ρ 0 nstop := by
  obtain ⟨_, h⟩ := tsum_abs_le_gaussMajStop hrec (Nat.zero_le nstop) ha hb hc hρ hq
  unfold serHat
  simpa only [zero_add] using h

/-- `serTail` form (`nfrom = n₀ + 1`): `Â^{>n₀}(ρ) ≤ _gauss_maj(…, nfrom = n₀ + 1)`.

Proof plan: `tsum_abs_le_gaussMajStop` with `nfrom = n₀ + 1`; `serTail` is
`∑' i, |t (n₀+1+i)| ρ^(n₀+1+i)`, the same expression. -/
theorem serTail_le_gaussMajStop {t : ℕ → ℝ} {a b c ρ : ℝ} {n₀ nstop : ℕ}
    (hrec : ∀ n : ℕ, t (n + 1) = t n * (((n : ℝ) + a) * ((n : ℝ) + b) /
      (((n : ℝ) + c) * ((n : ℝ) + 1))))
    (hnf : n₀ + 1 ≤ nstop) (ha : 0 < (nstop : ℝ) + a) (hb : 0 < (nstop : ℝ) + b)
    (hc : 0 < (nstop : ℝ) + c) (hρ : 0 ≤ ρ) (hq : rbar a b c nstop * ρ < 1) :
    serTail t n₀ ρ ≤ gaussMajStop t a b c ρ (n₀ + 1) nstop := by
  unfold serTail
  exact (tsum_abs_le_gaussMajStop hrec hnf ha hb hc hρ hq).2

/-- `Ĥ_j(ρ) ≤ _gauss_maj` for the table of `H_j` (`table_maj(…, fam = 0, slot = 0)`).

Proof plan: `Hhat` is `serHat (Hcoef γ j)` because `Hcoef_nonneg` (`abs_of_nonneg`);
apply `serHat_le_gaussMajStop` with `hrec := Hcoef_succ hγ j`. -/
theorem Hhat_le_gaussMajStop {γ : ℝ} (hγ : -1 < γ) (j : ℕ) {ρ : ℝ} {nstop : ℕ}
    (hρ : 0 ≤ ρ) (hq : rbar (1 / 2) (1 / 2) (γ + 5 / 2 + j) nstop * ρ < 1) :
    Hhat γ j ρ ≤ gaussMajStop (Hcoef γ j) (1 / 2) (1 / 2) (γ + 5 / 2 + j) ρ 0 nstop := by
  have hn : (0 : ℝ) ≤ nstop := Nat.cast_nonneg nstop
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h := serHat_le_gaussMajStop (t := Hcoef γ j) (a := 1 / 2) (b := 1 / 2)
    (c := γ + 5 / 2 + j) (ρ := ρ) (fun n => Hcoef_succ hγ j n)
    (by linarith) (by linarith) (by linarith) hρ hq
  have habs : serHat (Hcoef γ j) ρ = Hhat γ j ρ := by
    unfold serHat Hhat
    exact tsum_congr fun n => by rw [abs_of_nonneg (Hcoef_nonneg hγ j n)]
  rw [← habs]
  exact h

/-- **`table_maj`, slot 3, logarithmic case.** With `B_{c,n} = B_{l,n} ψ_n`, explicit terms use
`_psi_abs` and the tail `_phi(n_stop + 1)` times the geometric tail of `B_l`.

Proof plan: split at `nstop` as in `tsum_abs_le_gaussMajStop`. Explicit terms:
`|tl n * psiComb n …| = |tl n| * |psiComb n …| ≤ |tl n| * codePsiAbs n …`
(`abs_psiComb_le_codePsiAbs`, arguments `> 0` from `h3 h4`). Tail `n ≥ nstop + 1`:
`|psiComb n| ≤ codePhi n ≤ codePhi (nstop+1)` (`abs_psiComb_le_codePhi`, `codePhi_anti`),
then `tail_le_geometric` at `n₀ = nstop + 1` combined with
`|tl (nstop+1)| ρ^(nstop+1) ≤ q |tl nstop| ρ^nstop` (`abs_succ_le_rbar`); or use
`Pizzetti.Contact.tail_weighted_le` with `Φ n = codePhi (max n (nstop+1)) …`.
`rbar` hypotheses at `nstop` from `0 < mi + a`, `0 < mi + b`, `0 < mi + 1`. -/
theorem tsum_abs_mul_psi_le_logMajStop {tl : ℕ → ℝ} {mi a b ρ : ℝ} {nfrom nstop : ℕ}
    (hrec : ∀ n : ℕ, tl (n + 1) = tl n * (((n : ℝ) + (a + mi)) * ((n : ℝ) + (b + mi)) /
      (((n : ℝ) + (mi + 1)) * ((n : ℝ) + 1))))
    (hnf : nfrom ≤ nstop) (h2 : 0 < mi + 1) (h3 : 0 < mi + a) (h4 : 0 < mi + b)
    (hρ : 0 ≤ ρ) (hq : rbar (a + mi) (b + mi) (mi + 1) nstop * ρ < 1) :
    Summable (fun i => |tl (nfrom + i) * psiComb (nfrom + i : ℕ) mi a b| * ρ ^ (nfrom + i)) ∧
      ∑' i, |tl (nfrom + i) * psiComb (nfrom + i : ℕ) mi a b| * ρ ^ (nfrom + i) ≤
        logMajStop tl mi a b ρ nfrom nstop := by
  have hn : (0 : ℝ) ≤ nstop := Nat.cast_nonneg nstop
  obtain ⟨hF, htail⟩ := cphi_tail_after (N := nstop) hrec (by linarith) (by linarith)
    (by linarith) hρ hq
  -- pointwise bounds
  have hpt : ∀ n : ℕ, cphiG tl mi a b ρ n ≤ |tl n| * ρ ^ n * codePsiAbs n mi a b := by
    intro n
    have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hψA := abs_psiComb_le_codePsiAbs (x := (n : ℝ)) (mi := mi) (a := a) (b := b)
      (by linarith) (by linarith) (by linarith) (by linarith)
    unfold cphiG
    calc |tl n * psiComb (n : ℝ) mi a b| * ρ ^ n
        = (|tl n| * ρ ^ n) * |psiComb (n : ℝ) mi a b| := by rw [abs_mul]; ring
      _ ≤ (|tl n| * ρ ^ n) * codePsiAbs (n : ℝ) mi a b :=
          mul_le_mul_of_nonneg_left hψA (mul_nonneg (abs_nonneg _) (pow_nonneg hρ n))
  -- summability: `|t_n ψ_n| ρ^n ≤ codePhi 0 · |t_n| ρ^n`
  have hΦ : Antitone (fun m : ℕ => codePhi (m : ℝ) mi a b) := codePhi_antitone_nat h2 h3 h4
  have hΦ0 : ∀ m : ℕ, 0 ≤ codePhi (m : ℝ) mi a b := fun m => by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    exact codePhi_nonneg (by linarith) (by linarith) (by linarith) (by linarith)
  have hbound : ∀ m : ℕ, cphiG tl mi a b ρ m ≤ codePhi 0 mi a b * (|tl m| * ρ ^ m) := by
    intro m
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hψ := abs_psiComb_le_codePhi (x := (m : ℝ)) (mi := mi) (a := a) (b := b)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have hmono : codePhi (m : ℝ) mi a b ≤ codePhi 0 mi a b := by
      have := hΦ (Nat.zero_le m)
      simpa using this
    unfold cphiG
    calc |tl m * psiComb (m : ℝ) mi a b| * ρ ^ m
        = (|tl m| * ρ ^ m) * |psiComb (m : ℝ) mi a b| := by rw [abs_mul]; ring
      _ ≤ (|tl m| * ρ ^ m) * codePhi (m : ℝ) mi a b :=
          mul_le_mul_of_nonneg_left hψ (mul_nonneg (abs_nonneg _) (pow_nonneg hρ m))
      _ ≤ (|tl m| * ρ ^ m) * codePhi 0 mi a b :=
          mul_le_mul_of_nonneg_left hmono (mul_nonneg (abs_nonneg _) (pow_nonneg hρ m))
      _ = codePhi 0 mi a b * (|tl m| * ρ ^ m) := by ring
  have hG : Summable (cphiG tl mi a b ρ) := by
    refine Summable.of_nonneg_of_le (fun m => ?_) hbound (hF.mul_left (codePhi 0 mi a b))
    unfold cphiG
    exact mul_nonneg (abs_nonneg _) (pow_nonneg hρ m)
  -- tail beyond `nstop`
  have hst : ∀ m : ℕ, |tl m * psiComb (m : ℝ) mi a b| ≤
      (fun k : ℕ => codePhi (k : ℝ) mi a b) m * |tl m| := by
    intro m
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hψ := abs_psiComb_le_codePhi (x := (m : ℝ)) (mi := mi) (a := a) (b := b)
      (by linarith) (by linarith) (by linarith) (by linarith)
    rw [abs_mul, mul_comm (|tl m|)]
    exact mul_le_mul_of_nonneg_right hψ (abs_nonneg _)
  have hc1 : codePhi ((nstop + 1 : ℕ) : ℝ) mi a b = codePhi ((nstop : ℝ) + 1) mi a b := by
    rw [Nat.cast_succ]
  have h' : ∑' i, cphiG tl mi a b ρ (nstop + 1 + i) ≤
      codePhi ((nstop + 1 : ℕ) : ℝ) mi a b *
        ∑' i, |tl (nstop + 1 + i)| * ρ ^ (nstop + 1 + i) :=
    tail_weighted_le (s := fun m : ℕ => tl m * psiComb (m : ℝ) mi a b) (t := tl)
      (Φ := fun k : ℕ => codePhi (k : ℝ) mi a b) hΦ hΦ0 hst hρ hF nstop
  rw [hc1] at h'
  have hφ0 : 0 ≤ codePhi ((nstop : ℝ) + 1) mi a b :=
    codePhi_nonneg (by linarith) (by linarith) (by linarith) (by linarith)
  have hT := mul_le_mul_of_nonneg_left htail hφ0
  have hE : codePhi ((nstop : ℝ) + 1) mi a b *
      (|tl nstop| * ρ ^ nstop * (rbar (a + mi) (b + mi) (mi + 1) nstop * ρ) /
        (1 - rbar (a + mi) (b + mi) (mi + 1) nstop * ρ)) =
      |tl nstop| * ρ ^ nstop * codePhi ((nstop : ℝ) + 1) mi a b *
        (rbar (a + mi) (b + mi) (mi + 1) nstop * ρ) /
        (1 - rbar (a + mi) (b + mi) (mi + 1) nstop * ρ) := by
    ring
  have hfin : ∑ n ∈ Icc nfrom nstop, cphiG tl mi a b ρ n ≤
      ∑ n ∈ Icc nfrom nstop, |tl n| * ρ ^ n * codePsiAbs n mi a b :=
    Finset.sum_le_sum fun n _ => hpt n
  have hsplit : ∑' i, cphiG tl mi a b ρ (nfrom + i) =
      ∑ n ∈ Icc nfrom nstop, cphiG tl mi a b ρ n +
        ∑' i, cphiG tl mi a b ρ (nstop + 1 + i) :=
    cphi_tsum_split hG hnf
  refine ⟨(cphi_summable_shift_iff nfrom).2 hG, ?_⟩
  show ∑' i, cphiG tl mi a b ρ (nfrom + i) ≤ logMajStop tl mi a b ρ nfrom nstop
  rw [hsplit]
  unfold logMajStop
  linarith [hfin, h', hT, hE]

/-! ### The code's coefficient sequences satisfy the recurrences -/

/-- Contiguous recurrence of the real Gauss coefficients, unconditionally (if `(c)_{n+1} = 0`
both sides are `0` in Lean's field arithmetic). Used for `GsplitA` (`(a, 1/2, 1-ν)`) and
`GsplitB` (`(γ+2+j, 1/2, 1+ν)`), i.e. `coef_seq` slots 1 and 3 (`_proven.py:79-85`).

Proof plan: `unfold ordinaryHypergeometricCoefficient`; `ascPochhammer_succ_eval` three
times, `Nat.factorial_succ`, `push_cast`; case on `(ascPochhammer ℝ n).eval c = 0` and on
`n + c = 0`, then `field_simp; ring`. -/
theorem ohc_succ (a b c : ℝ) (n : ℕ) :
    ordinaryHypergeometricCoefficient a b c (n + 1) =
      ordinaryHypergeometricCoefficient a b c n *
        (((n : ℝ) + a) * ((n : ℝ) + b) / (((n : ℝ) + c) * ((n : ℝ) + 1))) := by
  rw [TauCeti.ordinaryHypergeometricCoefficient_add_one]
  ring

/-- The logarithmic coefficients of `π G_j` satisfy the code's recurrence
`tl *= (a+mi+n)(b+mi+n)/((n+1)(n+mi+1))` with `a + mi = 1/2`, `b + mi = 1/2 + M`
(`_proven.py:96`, `_lens.py:160`).

Proof plan: `unfold GnatB`; `ascPochhammer_succ_eval` (twice), `Nat.factorial_succ`,
`show n + 1 + M = (n + M) + 1`, `push_cast`; `field_simp; ring` (all factorials `≠ 0`). -/
theorem GnatB_succ (M n : ℕ) :
    GnatB M (n + 1) = GnatB M n * (((n : ℝ) + (1 / 2 - (M : ℝ) + M)) *
      ((n : ℝ) + (1 / 2 + M)) / (((n : ℝ) + (M + 1)) * ((n : ℝ) + 1))) := by
  unfold GnatB
  have e : n + 1 + M = (n + M) + 1 := by omega
  rw [e, Nat.factorial_succ (n + M), Nat.factorial_succ n]
  simp only [ascPochhammer_succ_eval]
  push_cast
  have h1 : (n : ℝ) + (M + 1) ≠ 0 := by positivity
  have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h3 : (n : ℝ) + M + 1 ≠ 0 := by positivity
  field_simp
  ring

end Pizzetti.Cert
