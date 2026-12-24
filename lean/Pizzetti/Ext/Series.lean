import Pizzetti.Ext.Defs
import Pizzetti.Interior.Bound

/-!
# Item 7: interior series code ↔ Lean (`B_M`, `A_{jq}`) and Theorem 2 for large exponents

Paper: `/astro/papers/pizzetti_transit/paper.tex`, Sect. 5.2–5.3 (Eqs. `eq:poly`, `eq:A`,
lines 423–431; Theorem `thm:bound`, Eq. `eq:bound`, lines 449–453; proof App. B, lines
716–729). Code: `src/pizzetti/_series.py:28-124` (`_comb`, `_G`, `beta`, `table`, `_bound_g`,
`bound`), `julia/src/series.jl:20-100` (`_binom`, `_Gml`, `series_beta`, `series_table`,
`series_bound`). The code works with `g = α/2`.

* (7a) `codeBound_eq_B_M`: the code's overflow-free form
  `w^g |β_{M+1}| e^{M+1} Σ_l G_{M+1,l} (λ/2)^l (1-λ)^{M+1-l} / (1 - e)`, `λ = 2z/(2z+p)`,
  equals Lean's `B_M` (Eq. 449) on the interior.
* (7b) `codeTable_eq_Acoeff`: the code's triple loop builds exactly `Acoeff` (Eq. 428),
  for every cell (cells outside `0..M` are zero on both sides).
* (7c) `abs_S_M_sub_D_alpha_le_ext`: Theorem 2's bound `|S_M - D_α| ≤ B_M` holds for every
  `0 ≤ α` with `α/2 ≤ 2M + 3` (no sign condition, no `M + 1 > α/2`): `|β_m|` is non-increasing
  from `m = M + 1` on iff `α/2 ≤ 2M + 3`. The hypothesis cannot be dropped:
  `B_M_lt_abs_S_M_sub_D_alpha_counterexample` (`M = 1`, `α = 24`, `z = 79/80`, `p = 1/100`,
  ratio 1.0925). Numerically (small-`p` limit, see `SKELETON_REPORT_L.md`) the bound holds up to
  `α/2 ≈ 11.10` for `M = 1` and `≈ 34.79` for `M = 11` (the code's `M`), and fails beyond.
-/

noncomputable section

open Real Finset

namespace Pizzetti.Ext

open Pizzetti.Interior

/-! ### (7a) the code's bound formula -/

/-- `codeComb n k` is `Nat.choose` for natural arguments (`_comb(m, l)` with `l ≤ m` and also
`l > m`, where the product contains the factor `m - m = 0`).

Proof plan: induction on `k` with `Finset.prod_range_succ`, `Nat.choose_succ_right_eq`
(`choose n (k+1) * (k+1) = choose n k * (n - k)`), `Nat.cast_sub` for `k ≤ n`, and for `k ≥ n`
the factor `i = n` vanishes (`Finset.prod_eq_zero`, `Nat.choose_eq_zero_of_lt`). -/
theorem codeComb_natCast (n k : ℕ) : codeComb (n : ℝ) k = (Nat.choose n k : ℝ) := by
  induction k with
  | zero => simp [codeComb]
  | succ k ih =>
    rcases lt_or_ge k n with hkn | hkn
    · have hc : Nat.choose n (k + 1) * (k + 1) = Nat.choose n k * (n - k) :=
        Nat.choose_succ_right_eq n k
      have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by rw [Nat.cast_sub hkn.le]
      have hc' : ((Nat.choose n (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) =
          ((Nat.choose n k : ℕ) : ℝ) * ((n : ℝ) - k) := by
        rw [← hsub]; exact_mod_cast hc
      have hstep : codeComb (n : ℝ) (k + 1) =
          codeComb (n : ℝ) k * (((n : ℝ) - k) / ((k : ℝ) + 1)) := by
        unfold codeComb
        rw [Finset.prod_range_succ]
      rw [hstep, ih, mul_div_assoc', div_eq_iff (by positivity)]
      linear_combination -hc'
    · have hz : codeComb (n : ℝ) (k + 1) = 0 := by
        unfold codeComb
        exact Finset.prod_eq_zero (by simp; omega) (by simp)
      rw [hz, Nat.choose_eq_zero_of_lt (by omega)]
      simp

/-- `_G(m, l) = G_{m,l}` (Eq. 388) for `l ≤ m`.

Proof plan: `unfold codeG Gcoeff`, rewrite both `codeComb` with `codeComb_natCast`, `ring`. -/
theorem codeG_eq_Gcoeff {m l : ℕ} (hl : l ≤ m) : codeG m l = Gcoeff m l := by
  unfold codeG Gcoeff
  rw [codeComb_natCast, codeComb_natCast]
  ring

/-- `beta(g, m) = β_m(2g)` (Eq. 380).

Proof plan: induction on `m`; `Finset.prod_Icc_succ_top` (or `Nat.Icc_succ_left`/
`Finset.prod_Ioc_succ_top` after `Finset.Icc` = `Finset.Ioc 0`) against
`Pizzetti.Interior.betaCoeff_succ`: the new factor is `(m + 1 - 1 - α/2)/(m + 1)`. -/
theorem codeBeta_eq_betaCoeff (α : ℝ) (m : ℕ) : codeBeta (α / 2) m = betaCoeff α m := by
  induction m with
  | zero => simp [codeBeta, betaCoeff]
  | succ m ih =>
    have h1 : codeBeta (α / 2) (m + 1) =
        codeBeta (α / 2) m * (((m : ℝ) - α / 2) / ((m : ℝ) + 1)) := by
      unfold codeBeta
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
      push_cast
      ring
    rw [h1, ih, betaCoeff_succ]

/-- The Horner loop evaluates `Σ_{i<n} c_i r^i`.

Proof plan: induction on `n`; `List.range_succ`, `List.reverse_append`, `List.foldl_cons`;
it is easier to prove the generalisation
`(List.range n).reverse.foldl (fun s i => s * r + c i) s₀ = s₀ * r^n + Σ_{i<n} c i r^i`
by induction on `n` with `List.range_succ_eq_map`/`List.foldl_append`. -/
theorem codeHorner_eq_sum (c : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    codeHorner c r n = ∑ i ∈ range n, c i * r ^ i := by
  have gen : ∀ (s₀ : ℝ) (n : ℕ), ((List.range n).reverse).foldl (fun s i => s * r + c i) s₀
      = s₀ * r ^ n + ∑ i ∈ range n, c i * r ^ i := by
    intro s₀ n
    induction n generalizing s₀ with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.reverse_append, List.foldl_append, Finset.sum_range_succ]
      simp only [List.reverse_singleton, List.foldl_cons, List.foldl_nil]
      rw [ih]
      ring
  unfold codeHorner
  rw [gen 0 n]
  ring

/-- The code's moment form: `e^{M+1} Σ_l G (λ/2)^l (1-λ)^{M+1-l} = ⟨ε^{M+1}⟩` with
`λ = 2z/(2z+p)` (comment at `_series.py:97-99`).

Proof plan: `Pizzetti.Interior.diskMoment_eq` gives `v^m Σ_{l even} G z^l p^{2m-l}`; reindex
the even `l ≤ m` as `l = 2i`, `i ≤ m/2` (`Finset.sum_filter`, `Finset.sum_nbij'` with
`i ↦ 2 i`, `Nat.even_iff`); termwise `e^m (z/(2z+p))^{2i} (p/(2z+p))^{m-2i} = v^m z^{2i}
p^{2m-2i}` because `e = p (2z+p) v` (`epsMax`, `vVar`, `field_simp`, `pow_sub₀`/`pow_add`
with `2i + (m - 2i) = m`). -/
theorem diskMoment_eq_code_form {z p : ℝ} (hz : 0 ≤ z) (hp : 0 < p) (hz1 : z < 1) (m : ℕ) :
    diskMoment z p m = epsMax z p ^ m * ∑ i ∈ range (m / 2 + 1),
      Gcoeff m (2 * i) * (2 * z / (2 * z + p) / 2) ^ (2 * i) *
        (1 - 2 * z / (2 * z + p)) ^ (m - 2 * i) := by
  have hD : 0 < 2 * z + p := by linarith
  have hD' : 2 * z + p ≠ 0 := hD.ne'
  have he : epsMax z p = p * (2 * z + p) * vVar z := by
    unfold epsMax vVar wVar; ring
  have himg : (range (m + 1)).filter Even = (range (m / 2 + 1)).image (fun i => 2 * i) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Nat.even_iff]
    constructor
    · rintro ⟨hl, hl2⟩
      exact ⟨l / 2, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨by omega, by omega⟩
  rw [diskMoment_eq z hp m, himg,
    Finset.sum_image (fun a _ b _ h => by simp at h; omega)]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : 2 * i ≤ m := by simp at hi; omega
  obtain ⟨k, hk⟩ : ∃ k, m = 2 * i + k := ⟨m - 2 * i, by omega⟩
  have e1 : 2 * z / (2 * z + p) / 2 = z / (2 * z + p) := by ring
  have e2 : 1 - 2 * z / (2 * z + p) = p / (2 * z + p) := by
    field_simp
    ring
  rw [show 2 * m - 2 * i = 2 * i + 2 * k by omega, show m - 2 * i = k by omega, he, hk, e1, e2]
  generalize hDd : 2 * z + p = D at hD' ⊢
  rw [mul_pow, div_pow, div_pow]
  field_simp
  ring

/-- Horner term: `G (h/q)^{2i} q^n = G h^{2i} q^{n-2i}` for `2i ≤ n` (with `q ≠ 0`). -/
theorem codeHorner_term (G h q : ℝ) (n i : ℕ) (hq : q ≠ 0) (hi : 2 * i ≤ n) :
    G * ((h / q) ^ 2) ^ i * q ^ n = G * h ^ (2 * i) * q ^ (n - 2 * i) := by
  have hq' : q ^ n = q ^ (2 * i) * q ^ (n - 2 * i) := by
    rw [← pow_add]; congr 1; omega
  rw [hq', ← pow_mul, div_pow]
  field_simp

/-- **(7a)** `bound(z, p, g, M) = B_M(z, p; 2g)` on the interior (`z ≥ 0`, `p > 0`,
`z + p < 1`), for every real `α` and every `M` (both code branches `q > 10⁻³` and `q ≤ 10⁻³`,
and the `bm == 0` early return, which gives `0 = B_M`).

Proof plan: `unfold codeBound`, `simp only` the `let`s; `codeBeta_eq_betaCoeff`;
case `|β_{M+1}| = 0`: `B_M = 0` by `unfold B_M; simp [h]`. Otherwise `e = epsMax z p`
(`unfold epsMax wVar; ring_nf`) and `e < 1` by `Pizzetti.Interior.epsMax_lt_one`; in the
Horner branch use `codeHorner_eq_sum`, `Finset.sum_mul`, `div_pow`, `mul_pow`, `pow_sub₀`
(`q ≠ 0` since `q = p/(2z+p) > 0`) to reach the direct sum; then `codeG_eq_Gcoeff`
(`2 i ≤ M + 1`), `diskMoment_eq_code_form`, and `unfold B_M wVar; ring`. -/
theorem codeBound_eq_B_M (α : ℝ) {z p : ℝ} (hz : 0 ≤ z) (hp : 0 < p) (h : z + p < 1)
    (M : ℕ) : codeBound (α / 2) z p M = B_M α z p M := by
  have hz1 : z < 1 := by linarith
  have hwz : (1 - z * z) = wVar z := by unfold wVar; ring
  have he : (2 * z * p + p * p) / (1 - z * z) = epsMax z p := by
    unfold epsMax wVar; congr 1; ring
  have hlt : epsMax z p < 1 := epsMax_lt_one hz hp.le h
  unfold codeBound B_M
  dsimp only
  rw [codeBeta_eq_betaCoeff, he, hwz]
  by_cases h0 : |betaCoeff α (M + 1)| = 0
  · rw [if_pos h0, h0]; simp
  rw [if_neg h0, if_neg (not_not.mpr hlt), diskMoment_eq_code_form hz hp hz1 (M + 1)]
  set lam := 2 * z / (2 * z + p) with hlam
  set h := lam / 2 with hh
  set q := 1 - lam with hq
  split_ifs with hqc
  · have hq0 : q ≠ 0 := by
      intro h0'
      rw [h0'] at hqc
      norm_num at hqc
    have hHor : codeHorner (fun i => codeG (M + 1) (2 * i)) ((h / q) ^ 2) ((M + 1) / 2 + 1) *
        q ^ (M + 1) = ∑ i ∈ range ((M + 1) / 2 + 1),
          Gcoeff (M + 1) (2 * i) * h ^ (2 * i) * q ^ (M + 1 - 2 * i) := by
      rw [codeHorner_eq_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : 2 * i ≤ M + 1 := by simp at hi; omega
      rw [codeG_eq_Gcoeff (by omega : 2 * i ≤ M + 1)]
      exact codeHorner_term _ _ _ _ _ hq0 hi'
    rw [hHor]
    ring
  · have hDir : ∑ i ∈ range ((M + 1) / 2 + 1), codeG (M + 1) (2 * i) * h ^ (2 * i) *
        q ^ (M + 1 - 2 * i) = ∑ i ∈ range ((M + 1) / 2 + 1),
          Gcoeff (M + 1) (2 * i) * h ^ (2 * i) * q ^ (M + 1 - 2 * i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : 2 * i ≤ M + 1 := by simp at hi; omega
      rw [codeG_eq_Gcoeff hi']
    rw [hDir]
    ring

/-! ### (7b) the code's coefficient table -/

/-- **(7b)** `table(g, M)[j, q] = A_{j,q}(2g)` (Eq. 428), all cells.

Proof plan: rewrite `Pizzetti.Acoeff` as a sum over `m ∈ range (M + 1)` with the indicator
`max j q ≤ m ∧ m ≤ 2q` (`Finset.sum_filter`, `Finset.range_eq_Ico`); in `codeTable`, for
fixed `m` the inner double sum over `(l, i)` has at most one nonzero term: `l = 2(m - q)`,
`i = m - j` (use `Finset.sum_eq_single` twice, `Nat.even_iff`, `omega` for the index
arithmetic); that term is `β_m G_{m,2(m-q)} C(m-q, m-j) (-1)^{m-j}` by
`codeBeta_eq_betaCoeff`, `codeG_eq_Gcoeff`, `codeComb_natCast`. When `j < q` the code has no
term and `Nat.choose (m - q) (m - j) = 0` (`Nat.choose_eq_zero_of_lt`). Compare
`Pizzetti.Interior.Acoeff_eq_sum_range` (Poly.lean:117). -/
theorem codeTable_eq_Acoeff (α : ℝ) (M j q : ℕ) :
    codeTable (α / 2) M j q = Acoeff α M j q := by
  have hinner : ∀ m ∈ range (M + 1),
      (∑ l ∈ (range (m + 1)).filter Even, ∑ i ∈ range (l / 2 + 1),
        if m - i = j ∧ m - l / 2 = q then
          codeBeta (α / 2) m * codeG m l * codeComb ((l / 2 : ℕ) : ℝ) i * (-1 : ℝ) ^ i
        else 0) =
      if max j q ≤ m ∧ m ≤ 2 * q then
        betaCoeff α m * Gcoeff m (2 * (m - q)) * (Nat.choose (m - q) (m - j) : ℝ) *
          (-1 : ℝ) ^ (m - j)
      else 0 := by
    intro m _
    by_cases hP : max j q ≤ m ∧ m ≤ 2 * q
    · rw [if_pos hP]
      have hj : j ≤ m := le_trans (le_max_left _ _) hP.1
      have hq' : q ≤ m := le_trans (le_max_right _ _) hP.1
      have ha : 2 * (m - q) ∈ (range (m + 1)).filter Even := by
        rw [Finset.mem_filter, Finset.mem_range, Nat.even_iff]
        omega
      refine (Finset.sum_eq_single (2 * (m - q)) ?_ ?_).trans ?_
      · intro b hb hne
        apply Finset.sum_eq_zero
        intro i _
        apply if_neg
        intro hc
        have hb1 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        have hb2 := Nat.even_iff.mp (Finset.mem_filter.mp hb).2
        apply hne
        omega
      · intro hn
        exact absurd ha hn
      · have hal : 2 * (m - q) / 2 = m - q := by omega
        rw [hal]
        have hc : m - (m - q) = q := by omega
        simp only [hc, and_true]
        refine (Finset.sum_eq_single (m - j) ?_ ?_).trans ?_
        · intro i hi hne
          apply if_neg
          intro hc1
          have hi1 := Finset.mem_range.mp hi
          omega
        · intro hn
          rw [Finset.mem_range, not_lt] at hn
          rw [if_pos (by omega : m - (m - j) = j), codeComb_natCast,
            Nat.choose_eq_zero_of_lt (by omega : m - q < m - j)]
          simp
        · rw [if_pos (by omega : m - (m - j) = j), codeBeta_eq_betaCoeff,
            codeG_eq_Gcoeff (by omega : 2 * (m - q) ≤ m), codeComb_natCast]
    · rw [if_neg hP]
      apply Finset.sum_eq_zero
      intro l hl
      apply Finset.sum_eq_zero
      intro i _
      apply if_neg
      rintro ⟨h1, h2⟩
      have hl1 := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
      have hl2 := Nat.even_iff.mp (Finset.mem_filter.mp hl).2
      exact hP ⟨max_le (by omega) (by omega), by omega⟩
  unfold codeTable
  rw [Finset.sum_congr rfl hinner, Acoeff_eq_sum_range]

/-! ### (7c) Theorem 2 for large exponents -/

/-- `|β_n| ≤ |β_{M+1}|` for all `n ≥ M + 1` as soon as `α/2 ≤ 2M + 3` (paper Eq. 412 extended:
for `M + 1 ≤ m < α/2` the ratio is `(α/2 - m)/(m + 1) ≤ 1` iff `α/2 ≤ 2m + 1`).

Proof plan: `Nat.le_induction` on `n` from `M + 1`; step `|β_{m+1}| = |β_m| |m - α/2|/(m + 1)`
by `Pizzetti.Interior.betaCoeff_succ`, `abs_mul`, `abs_div`; `|m - α/2| ≤ m + 1` from
`0 ≤ α`, `α/2 ≤ 2M + 3 ≤ 2m + 1` (`abs_le`, `linarith`); `mul_le_of_le_one_right`. -/
theorem abs_betaCoeff_le_ext {α : ℝ} (hα : 0 ≤ α) {M : ℕ} (hMα : α / 2 ≤ 2 * (M : ℝ) + 3)
    {n : ℕ} (hn : M + 1 ≤ n) : |betaCoeff α n| ≤ |betaCoeff α (M + 1)| := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hk' : (M : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
    have hr1 : |((k : ℝ) - α / 2) / ((k : ℝ) + 1)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1),
        div_le_one (by positivity), abs_le]
      constructor <;> linarith
    rw [betaCoeff_succ α k, abs_mul]
    exact le_trans (mul_le_of_le_one_right (abs_nonneg _) hr1) ih

/-- **(7c) Theorem 2 without the sign hypotheses**: for `0 ≤ α`, `α/2 ≤ 2M + 3`, `M` odd,
`z ≥ 0`, `p > 0`, `z + p < 1`: `|S_M - D_α| ≤ B_M`. Covers the code's unguarded use with
`g = α/2 ≥ M + 1` (`_series.py:115-124`) for `g ≤ 2M + 3` (`g ≤ 25` at `M = 11`).

Proof plan: as `Pizzetti.Interior.abs_S_M_sub_D_alpha_le` (Bound.lean:118), but with the
triangle inequality instead of the sign: `hasSum_remainder` gives
`D - S = Σ_k w^{α/2} β_{k+M+1} ⟨ε^{k+M+1}⟩`; `HasSum.norm`-type comparison
(`norm_tsum_le_tsum_norm` or `hasSum_le` on `|·|` with `HasSum.abs`-free route:
`abs_sub_comm`, `HasSum.tsum_eq`, `abs_tsum_le`-style via `norm_tsum_le_tsum_norm` with
summability from `summable_of_nonneg_of_le` against `hasSum_B_M`); termwise
`|w^{α/2} β_m ⟨ε^m⟩| ≤ w^{α/2} |β_{M+1}| ε_max^k ⟨ε^{M+1}⟩` from `abs_betaCoeff_le_ext`,
`diskMoment_nonneg`, `diskMoment_add_le` (`M + 1` even), `Real.rpow_nonneg`. -/
theorem abs_S_M_sub_D_alpha_le_ext {α : ℝ} (hα : 0 ≤ α) {z p : ℝ} (hz : 0 ≤ z) (hp : 0 < p)
    (h : z + p < 1) {M : ℕ} (hM : Odd M) (hMα : α / 2 ≤ 2 * (M : ℝ) + 3) :
    |S_M α z p M - D_alpha α z p| ≤ B_M α z p M := by
  have hz1 : z < 1 := by linarith
  have hw : 0 ≤ (wVar z) ^ (α / 2) := Real.rpow_nonneg (wVar_pos hz hz1).le _
  have hM1 : Even (M + 1) := hM.add_one
  have hR := hasSum_remainder hα hz hp h M
  have hB := hasSum_B_M α hz hp h M
  have hnorm : ‖D_alpha α z p - S_M α z p M‖ ≤ B_M α z p M := by
    refine HasSum.norm_le_of_bounded hR hB (fun k => ?_)
    have hb : |betaCoeff α (k + (M + 1))| ≤ |betaCoeff α (M + 1)| :=
      abs_betaCoeff_le_ext hα hMα (by omega)
    have hd := diskMoment_add_le hz hz1 hp hM1 k
    have h1 : |betaCoeff α (k + (M + 1))| * diskMoment z p (k + (M + 1)) ≤
        |betaCoeff α (M + 1)| * (epsMax z p ^ k * diskMoment z p (M + 1)) :=
      mul_le_mul hb hd (diskMoment_nonneg hz hz1 hp _) (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, abs_mul,
      abs_of_nonneg (diskMoment_nonneg hz hz1 hp (k + (M + 1)))]
    calc (wVar z) ^ (α / 2) * (|betaCoeff α (k + (M + 1))| * diskMoment z p (k + (M + 1)))
        ≤ (wVar z) ^ (α / 2) *
            (|betaCoeff α (M + 1)| * (epsMax z p ^ k * diskMoment z p (M + 1))) :=
          mul_le_mul_of_nonneg_left h1 hw
      _ = (wVar z) ^ (α / 2) * |betaCoeff α (M + 1)| * diskMoment z p (M + 1) *
            epsMax z p ^ k := by ring
  rw [abs_sub_comm, ← Real.norm_eq_abs]
  exact hnorm

/-- The two ranges together: Theorem 2's bound for every `0 ≤ α ≤ 4M + 6`, `M` odd.

Proof plan: immediate from `abs_S_M_sub_D_alpha_le_ext` (`α/2 ≤ 2M + 3` by `linarith`). -/
theorem abs_S_M_sub_D_alpha_le_of_le {α : ℝ} (hα : 0 ≤ α) {z p : ℝ} (hz : 0 ≤ z) (hp : 0 < p)
    (h : z + p < 1) {M : ℕ} (hM : Odd M) (hMα : α ≤ 4 * (M : ℝ) + 6) :
    |S_M α z p M - D_alpha α z p| ≤ B_M α z p M := by
  exact abs_S_M_sub_D_alpha_le_ext hα hz hp h hM (by linarith)

/-- **(7c) the range hypothesis is needed**: at `M = 1`, `α = 24` (`α/2 = 12 > 2M + 3 = 5`),
`z = 79/80`, `p = 1/100` (`z + p < 1`, `ε_max ≈ 0.799`) the bound fails:
`|S_1 - D_24| / B_1 ≈ 1.0925`.

Proof plan: `D_24 = S_12` by `Pizzetti.Interior.D_alpha_eq_S_M_of_even` (`n = 12`,
`(24 : ℝ) = 2 * (12 : ℕ)` by `norm_num`); `w^{12}` via `Real.rpow_natCast` (`24/2 = 12`);
expand `S_M`, `B_M` with `Finset.sum_range_succ`, `Pizzetti.Interior.diskMoment_eq`
(`Finset.filter` on `range` by `decide`), `betaCoeff`, `Gcoeff`, `epsMax`, `wVar`, `vVar`;
everything is rational: `rw [abs_of_pos]` then `norm_num`. If `norm_num` is slow, first prove
the rational values of `diskMoment (79/80) (1/100) m` for `m ≤ 12` as separate `have`s. -/
theorem B_M_lt_abs_S_M_sub_D_alpha_counterexample :
    B_M 24 (79 / 80) (1 / 100) 1 <
      |S_M 24 (79 / 80) (1 / 100) 1 - D_alpha 24 (79 / 80) (1 / 100)| := by
  have h24 : (24 : ℝ) = 2 * ((12 : ℕ) : ℝ) := by norm_num
  rw [h24, D_alpha_eq_S_M_of_even (z := 79 / 80) (p := 1 / 100) (n := 12) (M := 12) le_rfl
    (by norm_num) (by norm_num) (by norm_num)]
  have hdm : ∀ m : ℕ, diskMoment (79 / 80) (1 / 100) m =
      epsMax (79 / 80) (1 / 100) ^ m * ∑ i ∈ range (m / 2 + 1),
        Gcoeff m (2 * i) * (2 * (79 / 80) / (2 * (79 / 80) + 1 / 100) / 2) ^ (2 * i) *
          (1 - 2 * (79 / 80) / (2 * (79 / 80) + 1 / 100)) ^ (m - 2 * i) :=
    fun m => diskMoment_eq_code_form (by norm_num) (by norm_num) (by norm_num) m
  unfold B_M S_M
  norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial, betaCoeff, wVar,
    epsMax, Gcoeff, Nat.choose, hdm]

end Pizzetti.Ext
