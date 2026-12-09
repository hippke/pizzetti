import Mathlib
import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import Pizzetti.Contact.JRemainder

/-!
# Track 5, part 3: majorants of the Gauss functions (Supplement Lemma 4, `lem:maj`)

Supplement Sect. S4.4 (`lem:maj`, Eq. `eq:rbar`, and the paragraph after the lemma).

* (a) `abs_succ_le_rbar`, `tail_le_geometric`: ratio bound `r̄(n)` and geometric tail.
* (b) `log_sub_inv_le_digamma`, `digamma_le_log`: `ln x - 1/x ≤ ψ(x) ≤ ln x` for every `x > 0`
  (stronger than the supplement's `x ≥ 1/6`; immediate from TauCeti's `Real.digamma_le_log_le`
  and `Real.abs_digamma_sub_log_le`, so Binet's formula is not needed).
* (c) `norm_Gfun_le_one`: `|G_j(κ)| ≤ 1` for `|1 - κ| ≤ 1`.
* (d) `Lstar`, `rpow_mul_abs_log_le_Lstar`: `max_{0<y≤w} y^m |ln y| = L*(w)`.
* `Hcoef`, `Hhat`, `HhatTail`: the positive-coefficient majorant `Ĥ_j(r)` of `H_j` about `k = 0`.
* `PhiPsi`, `abs_psiCombo_le`: the digamma-combination majorant `Φ(n) ≥ |ψ_n|`.
* `norm_log_le_Lambda`: `|ln y| ≤ Λ` (used in Eq. `eq:Eneta`).

Proof briefs: `plans/track5.md`, items `M1`–`M29`.
-/

noncomputable section

open Finset

namespace Pizzetti.Contact

/-! ### (a) Ratio bound and geometric tail -/

/-- `r̄(n) = 1 + max(0, a+b-c-1)/(n+c) + |ab-c|/((n+c)(n+1))` (Eq. `eq:rbar`). -/
def rbar (a b c : ℝ) (n : ℕ) : ℝ :=
  1 + max 0 (a + b - c - 1) / ((n : ℝ) + c) + |a * b - c| / (((n : ℝ) + c) * ((n : ℝ) + 1))

/-- `r̄` does not increase with `n` once `n + c > 0`. -/
theorem rbar_le_of_le {a b c : ℝ} {n₀ n : ℕ} (hc : 0 < (n₀ : ℝ) + c) (hn : n₀ ≤ n) :
    rbar a b c n ≤ rbar a b c n₀ := by
  have hn' : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg n₀
  have h1 : (n₀ : ℝ) + c ≤ (n : ℝ) + c := by linarith
  have h2 : (n₀ : ℝ) + 1 ≤ (n : ℝ) + 1 := by linarith
  have hM : 0 ≤ max 0 (a + b - c - 1) := le_max_left _ _
  have hA : max 0 (a + b - c - 1) / ((n : ℝ) + c) ≤ max 0 (a + b - c - 1) / ((n₀ : ℝ) + c) :=
    div_le_div_of_nonneg_left hM hc h1
  have hD0 : 0 < ((n₀ : ℝ) + c) * ((n₀ : ℝ) + 1) := mul_pos hc (by linarith)
  have hB : |a * b - c| / (((n : ℝ) + c) * ((n : ℝ) + 1)) ≤
      |a * b - c| / (((n₀ : ℝ) + c) * ((n₀ : ℝ) + 1)) :=
    div_le_div_of_nonneg_left (abs_nonneg _) hD0
      (mul_le_mul h1 h2 (by linarith) (by linarith))
  unfold rbar
  linarith

/-- The one-step ratio is bounded by `r̄(n)` when `n + a`, `n + b`, `n + c > 0`. -/
theorem abs_ratio_le_rbar {a b c : ℝ} {n : ℕ} (ha : 0 < (n : ℝ) + a) (hb : 0 < (n : ℝ) + b)
    (hc : 0 < (n : ℝ) + c) :
    |((n : ℝ) + a) * ((n : ℝ) + b) / (((n : ℝ) + c) * ((n : ℝ) + 1))| ≤ rbar a b c n := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hD : 0 < ((n : ℝ) + c) * ((n : ℝ) + 1) := mul_pos hc (by linarith)
  have hpos : 0 < ((n : ℝ) + a) * ((n : ℝ) + b) / (((n : ℝ) + c) * ((n : ℝ) + 1)) :=
    div_pos (mul_pos ha hb) hD
  rw [abs_of_pos hpos]
  have hM : 0 ≤ max 0 (a + b - c - 1) := le_max_left _ _
  have hMs : a + b - c - 1 ≤ max 0 (a + b - c - 1) := le_max_right _ _
  have key : (n : ℝ) * (a + b - c - 1) + (a * b - c) ≤
      max 0 (a + b - c - 1) * ((n : ℝ) + 1) + |a * b - c| := by
    nlinarith [abs_nonneg (a * b - c), le_abs_self (a * b - c),
      mul_le_mul_of_nonneg_left hMs hn0, mul_nonneg hM hn0]
  have hsplit : ((n : ℝ) + a) * ((n : ℝ) + b) / (((n : ℝ) + c) * ((n : ℝ) + 1)) =
      1 + ((n : ℝ) * (a + b - c - 1) + (a * b - c)) / (((n : ℝ) + c) * ((n : ℝ) + 1)) := by
    have hc0 : (n : ℝ) + c ≠ 0 := hc.ne'
    have hn1 : (n : ℝ) + 1 ≠ 0 := by linarith
    field_simp
    ring
  have hfrac : ((n : ℝ) * (a + b - c - 1) + (a * b - c)) / (((n : ℝ) + c) * ((n : ℝ) + 1)) ≤
      max 0 (a + b - c - 1) / ((n : ℝ) + c) + |a * b - c| / (((n : ℝ) + c) * ((n : ℝ) + 1)) := by
    have hc0 : (n : ℝ) + c ≠ 0 := hc.ne'
    have hn1 : (n : ℝ) + 1 ≠ 0 := by linarith
    have e : max 0 (a + b - c - 1) / ((n : ℝ) + c) + |a * b - c| / (((n : ℝ) + c) * ((n : ℝ) + 1)) =
        (max 0 (a + b - c - 1) * ((n : ℝ) + 1) + |a * b - c|) /
          (((n : ℝ) + c) * ((n : ℝ) + 1)) := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right key hD.le
  unfold rbar
  rw [hsplit]
  linarith

/-- **Lemma 4(a), ratio.** -/
theorem abs_succ_le_rbar {t : ℕ → ℝ} {a b c : ℝ} {n₀ : ℕ}
    (ht : ∀ n : ℕ, t (n + 1) = t n * (((n : ℝ) + a) * ((n : ℝ) + b) /
      (((n : ℝ) + c) * ((n : ℝ) + 1))))
    (ha : 0 < (n₀ : ℝ) + a) (hb : 0 < (n₀ : ℝ) + b) (hc : 0 < (n₀ : ℝ) + c) :
    ∀ n, n₀ ≤ n → |t (n + 1)| ≤ rbar a b c n₀ * |t n| := by
  intro n hn
  have hn' : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
  have ha' : 0 < (n : ℝ) + a := by linarith
  have hb' : 0 < (n : ℝ) + b := by linarith
  have hc' : 0 < (n : ℝ) + c := by linarith
  rw [ht n, abs_mul]
  calc |t n| * |((n : ℝ) + a) * ((n : ℝ) + b) / (((n : ℝ) + c) * ((n : ℝ) + 1))|
      ≤ |t n| * rbar a b c n :=
        mul_le_mul_of_nonneg_left (abs_ratio_le_rbar ha' hb' hc') (abs_nonneg _)
    _ ≤ |t n| * rbar a b c n₀ :=
        mul_le_mul_of_nonneg_left (rbar_le_of_le hc hn) (abs_nonneg _)
    _ = rbar a b c n₀ * |t n| := mul_comm _ _

/-- **Lemma 4(a), tail.** If `q = r̄(n₀) r < 1` then
`∑_{n ≥ n₀} |t_n| r^n ≤ |t_{n₀}| r^{n₀} / (1 - q)`. -/
theorem tail_le_geometric {t : ℕ → ℝ} {a b c r : ℝ} {n₀ : ℕ}
    (ht : ∀ n : ℕ, t (n + 1) = t n * (((n : ℝ) + a) * ((n : ℝ) + b) /
      (((n : ℝ) + c) * ((n : ℝ) + 1))))
    (ha : 0 < (n₀ : ℝ) + a) (hb : 0 < (n₀ : ℝ) + b) (hc : 0 < (n₀ : ℝ) + c)
    (hr : 0 ≤ r) (hq : rbar a b c n₀ * r < 1) :
    Summable (fun i => |t (n₀ + i)| * r ^ (n₀ + i)) ∧
      ∑' i, |t (n₀ + i)| * r ^ (n₀ + i) ≤ |t n₀| * r ^ n₀ / (1 - rbar a b c n₀ * r) := by
  have hR0 : 0 ≤ rbar a b c n₀ := by
    unfold rbar
    have hn0 : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg n₀
    have h1 : 0 ≤ max 0 (a + b - c - 1) / ((n₀ : ℝ) + c) :=
      div_nonneg (le_max_left _ _) hc.le
    have h2 : 0 ≤ |a * b - c| / (((n₀ : ℝ) + c) * ((n₀ : ℝ) + 1)) :=
      div_nonneg (abs_nonneg _) (mul_pos hc (by linarith)).le
    linarith
  have hq0 : 0 ≤ rbar a b c n₀ * r := mul_nonneg hR0 hr
  have hgeom : Summable (fun i : ℕ => (rbar a b c n₀ * r) ^ i) :=
    summable_geometric_of_lt_one hq0 hq
  have hind : ∀ i : ℕ, |t (n₀ + i)| ≤ rbar a b c n₀ ^ i * |t n₀| := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hstep := abs_succ_le_rbar ht ha hb hc (n₀ + i) (Nat.le_add_right n₀ i)
      rw [← add_assoc]
      calc |t (n₀ + i + 1)| ≤ rbar a b c n₀ * |t (n₀ + i)| := hstep
        _ ≤ rbar a b c n₀ * (rbar a b c n₀ ^ i * |t n₀|) :=
            mul_le_mul_of_nonneg_left ih hR0
        _ = rbar a b c n₀ ^ (i + 1) * |t n₀| := by ring
  have hterm : ∀ i : ℕ, |t (n₀ + i)| * r ^ (n₀ + i) ≤
      |t n₀| * r ^ n₀ * (rbar a b c n₀ * r) ^ i := by
    intro i
    have h1 : |t (n₀ + i)| * r ^ (n₀ + i) ≤ (rbar a b c n₀ ^ i * |t n₀|) * r ^ (n₀ + i) :=
      mul_le_mul_of_nonneg_right (hind i) (pow_nonneg hr _)
    have h2 : (rbar a b c n₀ ^ i * |t n₀|) * r ^ (n₀ + i) =
        |t n₀| * r ^ n₀ * (rbar a b c n₀ * r) ^ i := by
      rw [pow_add, mul_pow]; ring
    linarith
  have hnonneg : ∀ i : ℕ, 0 ≤ |t (n₀ + i)| * r ^ (n₀ + i) :=
    fun i => mul_nonneg (abs_nonneg _) (pow_nonneg hr _)
  have hsum_g : Summable (fun i : ℕ => |t n₀| * r ^ n₀ * (rbar a b c n₀ * r) ^ i) :=
    hgeom.mul_left _
  have hsum : Summable (fun i => |t (n₀ + i)| * r ^ (n₀ + i)) :=
    Summable.of_nonneg_of_le hnonneg hterm hsum_g
  refine ⟨hsum, ?_⟩
  calc ∑' i, |t (n₀ + i)| * r ^ (n₀ + i)
      ≤ ∑' i, |t n₀| * r ^ n₀ * (rbar a b c n₀ * r) ^ i :=
        Summable.tsum_le_tsum hterm hsum hsum_g
    _ = |t n₀| * r ^ n₀ * (1 - rbar a b c n₀ * r)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq]
    _ = |t n₀| * r ^ n₀ / (1 - rbar a b c n₀ * r) := by rw [div_eq_mul_inv]

/-! ### The majorant `Ĥ_j` of `H_j` about `k = 0` -/

/-- Real Beta function `B(u, v) = Γ(u) Γ(v) / Γ(u + v)`. -/
def betaR (u v : ℝ) : ℝ := Real.Gamma u * Real.Gamma v / Real.Gamma (u + v)

/-- `H_{j,n} = B(1/2, γ+2+j) (1/2)_n² / ((γ+5/2+j)_n n!)`. -/
def Hcoef (γ : ℝ) (j n : ℕ) : ℝ :=
  betaR (1 / 2) (γ + 2 + (j : ℝ)) *
    ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 / 2) (γ + 5 / 2 + (j : ℝ)) n

/-- `Ĥ_j(r) = ∑_n H_{j,n} r^n`. -/
def Hhat (γ : ℝ) (j : ℕ) (r : ℝ) : ℝ := ∑' n, Hcoef γ j n * r ^ n

/-- `Ĥ_j^{>n₀}(r) = ∑_{n > n₀} H_{j,n} r^n`. -/
def HhatTail (γ : ℝ) (j n₀ : ℕ) (r : ℝ) : ℝ :=
  ∑' i, Hcoef γ j (n₀ + 1 + i) * r ^ (n₀ + 1 + i)

/-- Truncation `∑_{n ≤ n₀} H_{j,n} k^n` (used on the middle pieces). -/
def Htrunc (γ : ℝ) (j n₀ : ℕ) (k : ℂ) : ℂ :=
  ∑ n ∈ range (n₀ + 1), (Hcoef γ j n : ℂ) * k ^ n

/-- Shift of a summable real sequence: `∑ F (k + i)` is summable. -/
private lemma hT_shift_aux {F : ℕ → ℝ} (k : ℕ) (hF : Summable F) :
    Summable (fun i => F (k + i)) :=
  hF.comp_injective (add_right_injective k)

/-- Positivity of `c = γ + 5/2 + j` and of `γ + 2 + j`, from `-1 < γ`. -/
private lemma hc_pos_aux {γ : ℝ} (hγ : -1 < γ) (j : ℕ) : 0 < γ + 5 / 2 + (j : ℝ) := by
  have := Nat.cast_nonneg (α := ℝ) j
  linarith

private lemma hv_pos_aux {γ : ℝ} (hγ : -1 < γ) (j : ℕ) : 0 < γ + 2 + (j : ℝ) := by
  have := Nat.cast_nonneg (α := ℝ) j
  linarith

theorem Hcoef_nonneg {γ : ℝ} (hγ : -1 < γ) (j n : ℕ) : 0 ≤ Hcoef γ j n := by
  have hv := hv_pos_aux hγ j
  have hc := hc_pos_aux hγ j
  have hB : 0 < betaR (1 / 2) (γ + 2 + (j : ℝ)) := by
    unfold betaR
    have h1 := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    have h2 := Real.Gamma_pos_of_pos hv
    have h3 := Real.Gamma_pos_of_pos (add_pos (by norm_num : (0 : ℝ) < 1 / 2) hv)
    exact div_pos (mul_pos h1 h2) h3
  unfold Hcoef ordinaryHypergeometricCoefficient
  have hA : 0 < (ascPochhammer ℝ n).eval (1 / 2 : ℝ) := ascPochhammer_pos n _ (by norm_num)
  have hC : 0 < (ascPochhammer ℝ n).eval (γ + 5 / 2 + (j : ℝ)) := ascPochhammer_pos n _ hc
  exact mul_nonneg hB.le
    (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hA.le) hA.le) (inv_nonneg.mpr hC.le))

/-- Contiguous ratio with `(a, b, c) = (1/2, 1/2, γ + 5/2 + j)`. -/
theorem Hcoef_succ {γ : ℝ} (hγ : -1 < γ) (j n : ℕ) :
    Hcoef γ j (n + 1) = Hcoef γ j n * (((n : ℝ) + 1 / 2) * ((n : ℝ) + 1 / 2) /
      (((n : ℝ) + (γ + 5 / 2 + (j : ℝ))) * ((n : ℝ) + 1))) := by
  have hc := hc_pos_aux hγ j
  have hC : 0 < (ascPochhammer ℝ n).eval (γ + 5 / 2 + (j : ℝ)) := ascPochhammer_pos n _ hc
  have hC0 : (ascPochhammer ℝ n).eval (γ + 5 / 2 + (j : ℝ)) ≠ 0 := hC.ne'
  have hnc : (n : ℝ) + (γ + 5 / 2 + (j : ℝ)) ≠ 0 := by
    have := Nat.cast_nonneg (α := ℝ) n
    exact ne_of_gt (by linarith)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by
    have := Nat.cast_nonneg (α := ℝ) n
    exact ne_of_gt (by linarith)
  have hf : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  unfold Hcoef ordinaryHypergeometricCoefficient
  simp only [ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- `r̄(n) ≤ 1 + (max(0,s) + |d|)/(n+c)` (uses `n + 1 ≥ 1`). -/
private lemma rbar_le_one_add_aux {a b c : ℝ} {n : ℕ} (hc : 0 < (n : ℝ) + c) :
    rbar a b c n ≤ 1 + (max 0 (a + b - c - 1) + |a * b - c|) / ((n : ℝ) + c) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : |a * b - c| / (((n : ℝ) + c) * ((n : ℝ) + 1)) ≤ |a * b - c| / ((n : ℝ) + c) := by
    apply div_le_div_of_nonneg_left (abs_nonneg _) hc
    nlinarith [mul_nonneg hc.le hn0]
  unfold rbar
  rw [add_div]
  linarith

/-- Summability of `t_n r^n` for a sequence with the Lemma 4 ratio recursion and `c > 0`. -/
private lemma summable_ratio_aux {c : ℝ} (hc : 0 < c) (t : ℕ → ℝ)
    (ht : ∀ n : ℕ, t (n + 1) = t n * (((n : ℝ) + 1 / 2) * ((n : ℝ) + 1 / 2) /
      (((n : ℝ) + c) * ((n : ℝ) + 1))))
    (ht0 : ∀ n, 0 ≤ t n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n => t n * r ^ n) := by
  have hK0 : 0 ≤ max 0 (1 / 2 + 1 / 2 - c - 1) + |1 / 2 * (1 / 2) - c| :=
    add_nonneg (le_max_left _ _) (abs_nonneg _)
  have h1r : 0 < 1 - r := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (max 0 (1 / 2 + 1 / 2 - c - 1) + |1 / 2 * (1 / 2) - c|) / (1 - r))
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN' : 2 * (max 0 (1 / 2 + 1 / 2 - c - 1) + |1 / 2 * (1 / 2) - c|) < (N : ℝ) * (1 - r) := by
    rwa [div_lt_iff₀ h1r] at hN
  have hNc : 0 < (N : ℝ) + c := by linarith
  have hbound : (max 0 (1 / 2 + 1 / 2 - c - 1) + |1 / 2 * (1 / 2) - c|) / ((N : ℝ) + c) ≤
      (1 - r) / 2 := by
    rw [div_le_iff₀ hNc]
    nlinarith [mul_nonneg hc.le h1r.le]
  have hrbar : rbar (1 / 2) (1 / 2) c N ≤ 1 + (1 - r) / 2 := by
    have := rbar_le_one_add_aux (a := 1 / 2) (b := 1 / 2) (c := c) (n := N) hNc
    linarith
  have hq : rbar (1 / 2) (1 / 2) c N * r < 1 := by
    have h2 : rbar (1 / 2) (1 / 2) c N * r ≤ (1 + (1 - r) / 2) * r :=
      mul_le_mul_of_nonneg_right hrbar hr0
    nlinarith
  have ha : 0 < (N : ℝ) + 1 / 2 := by linarith
  have hb : 0 < (N : ℝ) + 1 / 2 := by linarith
  have htail := (tail_le_geometric (t := t) (a := 1 / 2) (b := 1 / 2) (c := c) (r := r)
    (n₀ := N) ht ha hb hNc hr0 hq).1
  have hs2 : Summable (fun n : ℕ => |t (n + N)| * r ^ (n + N)) :=
    htail.congr (fun i => by rw [add_comm])
  have hs3 : Summable (fun n : ℕ => |t n| * r ^ n) :=
    (summable_nat_add_iff (f := fun n => |t n| * r ^ n) N).mp hs2
  exact hs3.congr (fun n => by rw [abs_of_nonneg (ht0 n)])

theorem summable_Hcoef {γ : ℝ} (hγ : -1 < γ) (j : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n => Hcoef γ j n * r ^ n) :=
  summable_ratio_aux (hc_pos_aux hγ j) (Hcoef γ j) (fun n => Hcoef_succ hγ j n)
    (fun n => Hcoef_nonneg hγ j n) hr0 hr1

/-- `asc`-polynomials commute with the cast `ℝ → ℂ`. -/
private lemma asc_eval_ofReal (n : ℕ) (x : ℝ) :
    (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (x : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [ascPochhammer_succ_eval]
    push_cast
    rw [ih]

/-- `H_j(k) = ∑_n H_{j,n} k^n` on the open unit disk. -/
theorem hasSum_Hfun {γ : ℝ} (hγ : -1 < γ) (j : ℕ) {k : ℂ} (hk : ‖k‖ < 1) :
    HasSum (fun n => (Hcoef γ j n : ℂ) * k ^ n) (Hfun γ j k) := by
  have hc := hc_pos_aux hγ j
  have hv := hv_pos_aux hγ j
  have hJ8 := Hfun_eq_beta_mul_hypergeometric hγ j hk
  have hrad : (ordinaryHypergeometricSeries ℂ (1 / 2 : ℂ) (1 / 2)
      ((γ : ℂ) + 5 / 2 + (j : ℂ))).radius = 1 := by
    apply ordinaryHypergeometricSeries_radius_eq_one
    intro kn
    have h0 : (0 : ℝ) ≤ kn := Nat.cast_nonneg kn
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      have := congrArg Complex.re h <;> simp at this <;> linarith
  have hmem : k ∈ Metric.eball (0 : ℂ) (ordinaryHypergeometricSeries ℂ (1 / 2 : ℂ) (1 / 2)
      ((γ : ℂ) + 5 / 2 + (j : ℂ))).radius := by
    rw [hrad]
    exact mem_eball_zero_iff.mpr (by rw [← ofReal_norm]; exact ENNReal.ofReal_lt_one.mpr hk)
  have hterm : ∀ n, ordinaryHypergeometricSeries ℂ (1 / 2 : ℂ) (1 / 2) ((γ : ℂ) + 5 / 2 + (j : ℂ)) n
      (fun _ => k) = ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2)
        ((γ : ℂ) + 5 / 2 + (j : ℂ)) n * k ^ n := by
    intro n
    rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul]
  have hsF : HasSum (fun n => ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2)
      ((γ : ℂ) + 5 / 2 + (j : ℂ)) n * k ^ n)
      (ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2) ((γ : ℂ) + 5 / 2 + (j : ℂ)) k) := by
    have e : (fun n => ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2)
        ((γ : ℂ) + 5 / 2 + (j : ℂ)) n * k ^ n) =
        (fun n => ordinaryHypergeometricSeries ℂ (1 / 2 : ℂ) (1 / 2)
          ((γ : ℂ) + 5 / 2 + (j : ℂ)) n (fun _ => k)) :=
      funext fun n => (hterm n).symm
    rw [e]
    exact (ordinaryHypergeometricSeries ℂ (1 / 2 : ℂ) (1 / 2) ((γ : ℂ) + 5 / 2 + (j : ℂ))).hasSum hmem
  have hu : (0 : ℝ) < ((1 / 2 : ℂ)).re := by norm_num
  have hv' : (0 : ℝ) < ((γ : ℂ) + 2 + (j : ℂ)).re := by simpa using hv
  have hBI : Complex.betaIntegral (1 / 2) ((γ : ℂ) + 2 + (j : ℂ)) =
      ((betaR (1 / 2) (γ + 2 + (j : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hu hv']
    unfold betaR
    rw [Complex.ofReal_div, Complex.ofReal_mul, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
      ← Complex.Gamma_ofReal]
    push_cast
    rfl
  have hcoef : ∀ n, (Hcoef γ j n : ℂ) = Complex.betaIntegral (1 / 2) ((γ : ℂ) + 2 + (j : ℂ)) *
      ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2) ((γ : ℂ) + 5 / 2 + (j : ℂ)) n := by
    intro n
    rw [hBI]
    unfold Hcoef
    simp only [ordinaryHypergeometricCoefficient]
    push_cast
    simp only [asc_eval_ofReal]
    push_cast
    ring
  have hfin := hsF.mul_left (Complex.betaIntegral (1 / 2) ((γ : ℂ) + 2 + (j : ℂ)))
  rw [hJ8]
  convert hfin using 1
  funext n
  rw [hcoef n]
  ring

/-- `|H_j(k)| ≤ Ĥ_j(|k|)`. -/
theorem norm_Hfun_le_Hhat {γ : ℝ} (hγ : -1 < γ) (j : ℕ) {k : ℂ} (hk : ‖k‖ < 1) :
    ‖Hfun γ j k‖ ≤ Hhat γ j ‖k‖ := by
  have hr0 : 0 ≤ ‖k‖ := norm_nonneg k
  have hs := summable_Hcoef hγ j hr0 hk
  have hsn : Summable (fun n => ‖(Hcoef γ j n : ℂ) * k ^ n‖) := by
    refine hs.congr (fun n => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Hcoef_nonneg hγ j n)]
  unfold Hhat
  calc ‖Hfun γ j k‖ = ‖∑' n, (Hcoef γ j n : ℂ) * k ^ n‖ := by
        rw [(hasSum_Hfun hγ j hk).tsum_eq]
    _ ≤ ∑' n, ‖(Hcoef γ j n : ℂ) * k ^ n‖ := norm_tsum_le_tsum_norm hsn
    _ = ∑' n, Hcoef γ j n * ‖k‖ ^ n := tsum_congr (fun n => by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Hcoef_nonneg hγ j n)])

/-- `|H_j(k) - ∑_{n ≤ n₀} H_{j,n} k^n| ≤ Ĥ_j^{>n₀}(|k|)`. -/
theorem norm_Hfun_sub_Htrunc_le {γ : ℝ} (hγ : -1 < γ) (j n₀ : ℕ) {k : ℂ} (hk : ‖k‖ < 1) :
    ‖Hfun γ j k - Htrunc γ j n₀ k‖ ≤ HhatTail γ j n₀ ‖k‖ := by
  have hr0 : 0 ≤ ‖k‖ := norm_nonneg k
  have hF := hasSum_Hfun hγ j hk
  have hs := summable_Hcoef hγ j hr0 hk
  have eq_tail : Hfun γ j k - Htrunc γ j n₀ k =
      ∑' i, (Hcoef γ j (i + (n₀ + 1)) : ℂ) * k ^ (i + (n₀ + 1)) := by
    have h1 := hF.summable.sum_add_tsum_nat_add (n₀ + 1)
    rw [hF.tsum_eq] at h1
    unfold Htrunc
    rw [← h1]
    ring
  have hsn : Summable (fun i => ‖(Hcoef γ j (i + (n₀ + 1)) : ℂ) * k ^ (i + (n₀ + 1))‖) := by
    have h := (summable_nat_add_iff (n₀ + 1) (f := fun n => Hcoef γ j n * ‖k‖ ^ n)).mpr hs
    refine h.congr (fun i => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Hcoef_nonneg hγ j _)]
  rw [eq_tail]
  calc ‖∑' i, (Hcoef γ j (i + (n₀ + 1)) : ℂ) * k ^ (i + (n₀ + 1))‖
      ≤ ∑' i, ‖(Hcoef γ j (i + (n₀ + 1)) : ℂ) * k ^ (i + (n₀ + 1))‖ :=
        norm_tsum_le_tsum_norm hsn
    _ = ∑' i, Hcoef γ j (n₀ + 1 + i) * ‖k‖ ^ (n₀ + 1 + i) :=
        tsum_congr (fun i => by
          rw [add_comm i (n₀ + 1), norm_mul, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg (Hcoef_nonneg hγ j _)])
    _ = HhatTail γ j n₀ ‖k‖ := rfl

theorem Hhat_mono {γ : ℝ} (hγ : -1 < γ) (j : ℕ) {r r' : ℝ} (hr0 : 0 ≤ r) (hrr : r ≤ r')
    (hr' : r' < 1) : Hhat γ j r ≤ Hhat γ j r' := by
  unfold Hhat
  exact Summable.tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hrr n) (Hcoef_nonneg hγ j n))
    (summable_Hcoef hγ j hr0 (lt_of_le_of_lt hrr hr'))
    (summable_Hcoef hγ j (le_trans hr0 hrr) hr')

theorem HhatTail_mono {γ : ℝ} (hγ : -1 < γ) (j n₀ : ℕ) {r r' : ℝ} (hr0 : 0 ≤ r) (hrr : r ≤ r')
    (hr' : r' < 1) : HhatTail γ j n₀ r ≤ HhatTail γ j n₀ r' := by
  unfold HhatTail
  exact Summable.tsum_le_tsum
    (fun i => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr0 hrr _) (Hcoef_nonneg hγ j _))
    (hT_shift_aux (n₀ + 1) (summable_Hcoef hγ j hr0 (lt_of_le_of_lt hrr hr')))
    (hT_shift_aux (n₀ + 1) (summable_Hcoef hγ j (le_trans hr0 hrr) hr'))

/-- For `0 ≤ k < 1`, `H_j(k) = Ĥ_j(k)` (all coefficients are positive). -/
theorem Hreal_eq_Hhat {γ : ℝ} (hγ : -1 < γ) (j : ℕ) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    Hreal γ j k = Hhat γ j k := by
  have hk1' : k ≤ 1 := hk1.le
  have hnorm : ‖(k : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hk0]
    exact hk1
  have hJ5 := Hfun_ofReal hγ j hk1'
  have hS := (hasSum_Hfun hγ j hnorm).tsum_eq
  have hsum : ((Hhat γ j k : ℝ) : ℂ) = Hfun γ j (k : ℂ) := by
    rw [← hS]
    unfold Hhat
    rw [Complex.ofReal_tsum]
    exact tsum_congr (fun n => by push_cast; ring)
  apply Complex.ofReal_injective
  rw [← hJ5, hsum]

/-- Computable bound on `Ĥ_j(r)`: `n₀` explicit terms plus a geometric tail (Lemma 4(a)). -/
theorem Hhat_le_partial_add_tail {γ : ℝ} (hγ : -1 < γ) (j n₀ : ℕ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hq : rbar (1 / 2) (1 / 2) (γ + 5 / 2 + (j : ℝ)) n₀ * r < 1) :
    Hhat γ j r ≤ ∑ n ∈ range n₀, Hcoef γ j n * r ^ n +
      Hcoef γ j n₀ * r ^ n₀ / (1 - rbar (1 / 2) (1 / 2) (γ + 5 / 2 + (j : ℝ)) n₀ * r) := by
  have hc := hc_pos_aux hγ j
  have hsum := summable_Hcoef hγ j hr0 hr1
  have hsplit : ∑' n, Hcoef γ j n * r ^ n =
      ∑ n ∈ range n₀, Hcoef γ j n * r ^ n + ∑' i, Hcoef γ j (i + n₀) * r ^ (i + n₀) :=
    (Summable.sum_add_tsum_nat_add n₀ hsum).symm
  have ha : 0 < (n₀ : ℝ) + 1 / 2 := by
    have := Nat.cast_nonneg (α := ℝ) n₀
    linarith
  have hc' : 0 < (n₀ : ℝ) + (γ + 5 / 2 + (j : ℝ)) := by
    have := Nat.cast_nonneg (α := ℝ) n₀
    linarith
  have htail := (tail_le_geometric (t := Hcoef γ j) (a := 1 / 2) (b := 1 / 2)
    (c := γ + 5 / 2 + (j : ℝ)) (r := r) (n₀ := n₀) (fun n => Hcoef_succ hγ j n)
    ha ha hc' hr0 hq).2
  have habs : ∀ i : ℕ, |Hcoef γ j (n₀ + i)| = Hcoef γ j (n₀ + i) :=
    fun i => abs_of_nonneg (Hcoef_nonneg hγ j _)
  have habs0 : |Hcoef γ j n₀| = Hcoef γ j n₀ := abs_of_nonneg (Hcoef_nonneg hγ j n₀)
  simp only [habs, habs0] at htail
  have hcomm : ∑' i, Hcoef γ j (i + n₀) * r ^ (i + n₀) =
      ∑' i, Hcoef γ j (n₀ + i) * r ^ (n₀ + i) :=
    tsum_congr (fun i => by rw [add_comm i n₀])
  unfold Hhat
  rw [hsplit, hcomm]
  linarith [htail]

/-! ### (b) Digamma inequalities -/

/-- `ψ(x) ≤ ln x` for `x > 0` (TauCeti `Real.digamma_le_log_le`). -/
theorem digamma_le_log {x : ℝ} (hx : 0 < x) : Real.digamma x ≤ Real.log x :=
  (Real.digamma_le_log_le hx).1

/-- `ln x - 1/x ≤ ψ(x)` for `x > 0` (TauCeti `Real.abs_digamma_sub_log_le`). -/
theorem log_sub_inv_le_digamma {x : ℝ} (hx : 0 < x) : Real.log x - 1 / x ≤ Real.digamma x := by
  have := Real.abs_digamma_sub_log_le hx
  rw [abs_le] at this
  linarith [this.1]

/-- **Lemma 4(b)** in the supplement's form (complex digamma, `x ≥ 1/6`). -/
theorem digamma_bounds {x : ℝ} (hx : 1 / 6 ≤ x) :
    Real.log x - 1 / x ≤ (Complex.digamma x).re ∧ (Complex.digamma x).re ≤ Real.log x := by
  have hx0 : 0 < x := by linarith
  rw [Complex.digamma_ofReal, Complex.ofReal_re]
  exact ⟨log_sub_inv_le_digamma hx0, digamma_le_log hx0⟩

/-- `|ln(X/Y)| ≤ |X - Y| / min(X, Y)`. -/
theorem abs_log_div_le {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    |Real.log (X / Y)| ≤ |X - Y| / min X Y := by
  have hm : 0 < min X Y := lt_min hX hY
  have h1 : Real.log (X / Y) ≤ X / Y - 1 := Real.log_le_sub_one_of_pos (div_pos hX hY)
  have h2 : Real.log (Y / X) ≤ Y / X - 1 := Real.log_le_sub_one_of_pos (div_pos hY hX)
  have hlog : Real.log (Y / X) = -Real.log (X / Y) := by
    rw [← Real.log_inv, inv_div]
  have e1 : X / Y - 1 ≤ |X - Y| / min X Y := by
    rw [div_sub_one hY.ne']
    calc (X - Y) / Y ≤ |X - Y| / Y := div_le_div_of_nonneg_right (le_abs_self _) hY.le
      _ ≤ |X - Y| / min X Y := div_le_div_of_nonneg_left (abs_nonneg _) hm (min_le_right _ _)
  have e2 : Y / X - 1 ≤ |X - Y| / min X Y := by
    rw [div_sub_one hX.ne']
    calc (Y - X) / X ≤ |X - Y| / X :=
          div_le_div_of_nonneg_right (by rw [abs_sub_comm]; exact le_abs_self _) hX.le
      _ ≤ |X - Y| / min X Y := div_le_div_of_nonneg_left (abs_nonneg _) hm (min_le_left _ _)
  rw [abs_le]
  constructor <;> linarith

/-- `|ψ(X) - ψ(Y)| ≤ (|X - Y| + 1) / min(X, Y)`. -/
theorem abs_digamma_sub_digamma_le {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    |Real.digamma X - Real.digamma Y| ≤ (|X - Y| + 1) / min X Y := by
  have hm : 0 < min X Y := lt_min hX hY
  have hL := abs_log_div_le hX hY
  have hlogdiv : Real.log (X / Y) = Real.log X - Real.log Y := Real.log_div hX.ne' hY.ne'
  have hYm : 1 / Y ≤ 1 / min X Y := one_div_le_one_div_of_le hm (min_le_right _ _)
  have hXm : 1 / X ≤ 1 / min X Y := one_div_le_one_div_of_le hm (min_le_left _ _)
  have u1 := digamma_le_log hX
  have u2 := log_sub_inv_le_digamma hY
  have l1 := log_sub_inv_le_digamma hX
  have l2 := digamma_le_log hY
  have hLabs : Real.log (X / Y) ≤ |Real.log (X / Y)| := le_abs_self _
  have hLneg : -|Real.log (X / Y)| ≤ Real.log (X / Y) := neg_abs_le _
  have hsplit : (|X - Y| + 1) / min X Y = |X - Y| / min X Y + 1 / min X Y := add_div _ _ _
  rw [hsplit]
  rw [abs_le]
  constructor <;> linarith

/-- `Φ(n)` for `ψ_n = ψ(A+n) + ψ(B+n) - ψ(1+n) - ψ(D+n)`, where `A = a+m+j`, `B = b+m+j`,
`D = 1+m+j` (logarithmic connection formula, DLMF 15.8.10). -/
def PhiPsi (A B D : ℝ) (n : ℕ) : ℝ :=
  (|A - 1| + 1) / min (A + n) (1 + n) + (|B - D| + 1) / min (B + n) (D + n)

theorem abs_psiCombo_le {A B D : ℝ} (hA : 0 < A) (hB : 0 < B) (hD : 0 < D) (n : ℕ) :
    |Real.digamma (A + n) + Real.digamma (B + n) - Real.digamma (1 + n) - Real.digamma (D + n)|
      ≤ PhiPsi A B D n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : 0 < A + n := by linarith
  have h2 : (0 : ℝ) < 1 + n := by linarith
  have h3 : 0 < B + n := by linarith
  have h4 : 0 < D + n := by linarith
  have e : Real.digamma (A + n) + Real.digamma (B + n) - Real.digamma (1 + n) - Real.digamma (D + n)
      = (Real.digamma (A + n) - Real.digamma (1 + n)) + (Real.digamma (B + n) - Real.digamma (D + n)) := by
    ring
  rw [e]
  have k1 := abs_digamma_sub_digamma_le h1 h2
  have k2 := abs_digamma_sub_digamma_le h3 h4
  have e1 : A + n - (1 + n) = A - 1 := by ring
  have e2 : B + n - (D + n) = B - D := by ring
  rw [e1] at k1
  rw [e2] at k2
  unfold PhiPsi
  exact (abs_add_le _ _).trans (add_le_add k1 k2)

theorem PhiPsi_nonneg {A B D : ℝ} (hA : 0 < A) (hB : 0 < B) (hD : 0 < D) (n : ℕ) :
    0 ≤ PhiPsi A B D n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have m1 : 0 < min (A + n) (1 + n) := lt_min (by linarith) (by linarith)
  have m2 : 0 < min (B + n) (D + n) := lt_min (by linarith) (by linarith)
  unfold PhiPsi
  exact add_nonneg (div_nonneg (by positivity) m1.le) (div_nonneg (by positivity) m2.le)

theorem PhiPsi_antitone {A B D : ℝ} (hA : 0 < A) (hB : 0 < B) (hD : 0 < D) :
    Antitone (PhiPsi A B D) := by
  apply antitone_nat_of_succ_le
  intro n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have m1 : 0 < min (A + n) (1 + n) := lt_min (by linarith) (by linarith)
  have m2 : 0 < min (B + n) (D + n) := lt_min (by linarith) (by linarith)
  have mm1 : min (A + n) (1 + n) ≤ min (A + (n + 1)) (1 + (n + 1)) :=
    le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans (by linarith))
  have mm2 : min (B + n) (D + n) ≤ min (B + (n + 1)) (D + (n + 1)) :=
    le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans (by linarith))
  have t1 : (|A - 1| + 1) / min (A + (n + 1)) (1 + (n + 1)) ≤ (|A - 1| + 1) / min (A + n) (1 + n) :=
    div_le_div_of_nonneg_left (by positivity) m1 mm1
  have t2 : (|B - D| + 1) / min (B + (n + 1)) (D + (n + 1)) ≤ (|B - D| + 1) / min (B + n) (D + n) :=
    div_le_div_of_nonneg_left (by positivity) m2 mm2
  unfold PhiPsi
  push_cast
  linarith

theorem tail_weighted_le {s t Φ : ℕ → ℝ} {r : ℝ} (hΦ : Antitone Φ) (hΦ0 : ∀ n, 0 ≤ Φ n)
    (hst : ∀ n, |s n| ≤ Φ n * |t n|) (hr : 0 ≤ r) (ht : Summable (fun n => |t n| * r ^ n))
    (n₀ : ℕ) :
    ∑' i, |s (n₀ + 1 + i)| * r ^ (n₀ + 1 + i) ≤
      Φ (n₀ + 1) * ∑' i, |t (n₀ + 1 + i)| * r ^ (n₀ + 1 + i) := by
  have hT : Summable (fun i => |t (n₀ + 1 + i)| * r ^ (n₀ + 1 + i)) :=
    hT_shift_aux (n₀ + 1) ht
  have hΦ' : ∀ i : ℕ, |s (n₀ + 1 + i)| * r ^ (n₀ + 1 + i) ≤
      Φ (n₀ + 1) * (|t (n₀ + 1 + i)| * r ^ (n₀ + 1 + i)) := by
    intro i
    have hle : Φ (n₀ + 1 + i) ≤ Φ (n₀ + 1) := hΦ (by omega)
    have h1 : |s (n₀ + 1 + i)| ≤ Φ (n₀ + 1) * |t (n₀ + 1 + i)| :=
      (hst _).trans (mul_le_mul_of_nonneg_right hle (abs_nonneg _))
    calc |s (n₀ + 1 + i)| * r ^ (n₀ + 1 + i)
        ≤ (Φ (n₀ + 1) * |t (n₀ + 1 + i)|) * r ^ (n₀ + 1 + i) :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg hr _)
      _ = Φ (n₀ + 1) * (|t (n₀ + 1 + i)| * r ^ (n₀ + 1 + i)) := by ring
  have hsumL : Summable (fun i => Φ (n₀ + 1) * (|t (n₀ + 1 + i)| * r ^ (n₀ + 1 + i))) :=
    hT.mul_left _
  have hsumS : Summable (fun i => |s (n₀ + 1 + i)| * r ^ (n₀ + 1 + i)) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (abs_nonneg _) (pow_nonneg hr _)) hΦ' hsumL
  calc ∑' i, |s (n₀ + 1 + i)| * r ^ (n₀ + 1 + i)
      ≤ ∑' i, Φ (n₀ + 1) * (|t (n₀ + 1 + i)| * r ^ (n₀ + 1 + i)) :=
        Summable.tsum_le_tsum hΦ' hsumS hsumL
    _ = Φ (n₀ + 1) * ∑' i, |t (n₀ + 1 + i)| * r ^ (n₀ + 1 + i) := tsum_mul_left

/-! ### (c) `|G_j| ≤ 1` -/

/-- `|1 - κt| ≤ 1` for `t ∈ [0, 1]` when `|1 - κ| ≤ 1`. -/
theorem norm_one_sub_mul_le_one {κ : ℂ} (hκ : ‖1 - κ‖ ≤ 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖1 - κ * t‖ ≤ 1 := by
  have e : (1 : ℂ) - κ * (t : ℂ) = ((1 - t : ℝ) : ℂ) * 1 + (t : ℂ) * (1 - κ) := by
    push_cast
    ring
  rw [e]
  calc ‖((1 - t : ℝ) : ℂ) * 1 + (t : ℂ) * (1 - κ)‖
      ≤ ‖((1 - t : ℝ) : ℂ) * 1‖ + ‖(t : ℂ) * (1 - κ)‖ := norm_add_le _ _
    _ = (1 - t) + t * ‖1 - κ‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_one,
          Real.norm_of_nonneg ht0, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t), mul_one]
    _ ≤ (1 - t) + t * 1 := by gcongr
    _ = 1 := by ring

/-- **Lemma 4(c).** -/
theorem norm_Gfun_le_one {γ : ℝ} (hγ : -1 < γ) (j : ℕ) {κ : ℂ} (hκ : ‖1 - κ‖ ≤ 1) :
    ‖Gfun γ j κ‖ ≤ 1 := by
  have hpow0 : (0 : ℝ) ≤ γ + 1 + (j : ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) j
    linarith
  have hG : Complex.Gamma (1 / 2) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    have h := Complex.Gamma_ofReal (1 / 2 : ℝ)
    rw [Real.Gamma_one_half_eq] at h
    push_cast at h
    exact h
  have hpref : ‖(Complex.Gamma (1 / 2) * Complex.Gamma (1 / 2))⁻¹‖ = Real.pi⁻¹ := by
    rw [hG, ← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hint : ‖∫ t in (0 : ℝ)..1, (t : ℂ) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ) *
        (1 - (t : ℂ)) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ) *
        (1 - κ * (t : ℂ)) ^ (((γ + 1 + (j : ℝ)) : ℝ) : ℂ)‖ ≤
      ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) := by
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    · refine MeasureTheory.ae_of_all _ (fun t ht => ?_)
      obtain ⟨ht0, ht1⟩ := ht
      rw [norm_mul, norm_mul]
      have h1 : ‖(t : ℂ) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ)‖ = t ^ (-(1 / 2 : ℝ)) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        simp
      have h2 : ‖(1 - (t : ℂ)) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ)‖ = (1 - t) ^ (-(1 / 2 : ℝ)) := by
        rcases eq_or_lt_of_le ht1 with h | h
        · rw [h]
          simp [Complex.zero_cpow]
        · rw [show (1 - (t : ℂ)) = (((1 - t : ℝ)) : ℂ) by push_cast; ring,
            Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
          simp
      have h3 : ‖(1 - κ * (t : ℂ)) ^ (((γ + 1 + (j : ℝ)) : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_cpow_real]
        exact Real.rpow_le_one (norm_nonneg _) (norm_one_sub_mul_le_one hκ ht0.le ht1) hpow0
      rw [h1, h2]
      exact mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg ht0.le _)
        (Real.rpow_nonneg (by linarith) _)) h3
    · exact intervalIntegrable_beta_half
  unfold Gfun
  rw [Complex.eulerIntegral_def]
  have hA : (1 : ℂ) / 2 - 1 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
  have hB : (1 : ℂ) - 1 / 2 - 1 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
  have hC : -(-((γ : ℂ) + 1 + (j : ℂ))) = (((γ + 1 + (j : ℝ)) : ℝ) : ℂ) := by push_cast; ring
  have hP : (1 : ℂ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hA, hB, hC, hP, norm_mul, hpref]
  have key := mul_le_mul_of_nonneg_left
    (hint.trans (le_of_eq integral_beta_half)) (inv_nonneg.mpr Real.pi_pos.le)
  exact key.trans (le_of_eq (by field_simp))

/-! ### (d) `L*(w)` -/

/-- `L*(w) = w^m |ln w|` for `w ≤ e^{-1/m}`, `1/(em)` otherwise. -/
def Lstar (m w : ℝ) : ℝ :=
  if w ≤ Real.exp (-1 / m) then w ^ m * |Real.log w| else 1 / (Real.exp 1 * m)

/-- `s e^{-s} ≤ e^{-1}`. -/
theorem mul_exp_neg_le (s : ℝ) : s * Real.exp (-s) ≤ Real.exp (-1) := by
  have h1 : s ≤ Real.exp (s - 1) := by linarith [Real.add_one_le_exp (s - 1)]
  have h2 : s * Real.exp (-s) ≤ Real.exp (s - 1) * Real.exp (-s) :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have h3 : Real.exp (s - 1) * Real.exp (-s) = Real.exp (-1) := by
    rw [← Real.exp_add]
    congr 1
    ring
  linarith

/-- Auxiliary: `(t+d) e^{-d} ≤ t` for `t ≥ 1`, `d ≥ 0`; i.e. `s e^{-s}` is antitone on `[1,∞)`. -/
private lemma antitone_aux_Lstar {s t : ℝ} (ht : 1 ≤ t) (hst : t ≤ s) :
    s * Real.exp (-s) ≤ t * Real.exp (-t) := by
  obtain ⟨d, hd0, rfl⟩ : ∃ d : ℝ, 0 ≤ d ∧ s = t + d := ⟨s - t, by linarith, by ring⟩
  have hexp : Real.exp (-(t + d)) = Real.exp (-t) * Real.exp (-d) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hed : 1 + d ≤ Real.exp d := by linarith [Real.add_one_le_exp d]
  have h0 : t * (1 + d) ≤ t * Real.exp d := mul_le_mul_of_nonneg_left hed (by linarith)
  have h1 : t + d ≤ t * Real.exp d := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ t - 1) hd0]
  have hone : Real.exp d * Real.exp (-d) = 1 := by
    rw [← Real.exp_add]
    simp
  have key : (t + d) * Real.exp (-d) ≤ t := by
    calc (t + d) * Real.exp (-d) ≤ (t * Real.exp d) * Real.exp (-d) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = t * (Real.exp d * Real.exp (-d)) := by ring
      _ = t := by rw [hone, mul_one]
  have hp : 0 < Real.exp (-t) := Real.exp_pos _
  rw [hexp]
  calc (t + d) * (Real.exp (-t) * Real.exp (-d))
      = Real.exp (-t) * ((t + d) * Real.exp (-d)) := by ring
    _ ≤ Real.exp (-t) * t := mul_le_mul_of_nonneg_left key hp.le
    _ = t * Real.exp (-t) := by ring

/-- Auxiliary inequality in logarithmic variables: `e^{Lm}(-L) ≤ e^{Wm}(-W)` for `L ≤ W`
and `m(-W) ≥ 1`. -/
private lemma aux_exp_ineq_Lstar {m L W : ℝ} (hm : 0 < m) (hLW : L ≤ W)
    (hW : 1 ≤ m * (-W)) :
    Real.exp (L * m) * (-L) ≤ Real.exp (W * m) * (-W) := by
  obtain ⟨q, hq0, rfl⟩ : ∃ q : ℝ, 0 ≤ q ∧ L = W - q := ⟨W - L, by linarith, by ring⟩
  have e1 : Real.exp ((W - q) * m) = Real.exp (W * m) * Real.exp (-(m * q)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hed : 1 + m * q ≤ Real.exp (m * q) := by linarith [Real.add_one_le_exp (m * q)]
  have hE : 0 < Real.exp (W * m) := Real.exp_pos _
  have hW0 : 0 ≤ -W := by nlinarith
  have h0 : (-W) * (1 + m * q) ≤ (-W) * Real.exp (m * q) :=
    mul_le_mul_of_nonneg_left hed hW0
  have h1 : (-W + q) ≤ (-W) * Real.exp (m * q) := by
    nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hW)]
  have h2 : Real.exp (-(m * q)) * Real.exp (m * q) = 1 := by
    rw [← Real.exp_add]
    simp
  have hk : (-W + q) * Real.exp (-(m * q)) ≤ -W := by
    calc (-W + q) * Real.exp (-(m * q))
        ≤ ((-W) * Real.exp (m * q)) * Real.exp (-(m * q)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = -W * (Real.exp (-(m * q)) * Real.exp (m * q)) := by ring
      _ = -W := by rw [h2, mul_one]
  have eq : Real.exp ((W - q) * m) * (-(W - q)) =
      Real.exp (W * m) * ((-W + q) * Real.exp (-(m * q))) := by
    rw [e1]
    ring
  rw [eq]
  exact mul_le_mul_of_nonneg_left hk hE.le

/-- **Lemma 4(d), upper bound.** -/
theorem rpow_mul_abs_log_le_Lstar {m w y : ℝ} (hm : 0 < m) (hw1 : w < 1) (hy0 : 0 < y)
    (hyw : y ≤ w) : y ^ m * |Real.log y| ≤ Lstar m w := by
  have hw0 : 0 < w := lt_of_lt_of_le hy0 hyw
  have hy1 : y < 1 := lt_of_le_of_lt hyw hw1
  have hLy : Real.log y ≤ Real.log w := Real.log_le_log hy0 hyw
  have hLw : Real.log w < 0 := Real.log_neg hw0 hw1
  have hLy0 : Real.log y ≤ 0 := by linarith
  have hyabs : |Real.log y| = -Real.log y := abs_of_nonpos hLy0
  rw [Real.rpow_def_of_pos hy0, hyabs]
  unfold Lstar
  split_ifs with hle
  · have hlw : Real.log w ≤ -1 / m := by
      have := Real.log_le_log hw0 hle
      rwa [Real.log_exp] at this
    have hW : 1 ≤ m * (-Real.log w) := by
      have h2 : m * Real.log w ≤ m * (-1 / m) := mul_le_mul_of_nonneg_left hlw hm.le
      have h3 : m * (-1 / m) = -1 := by
        have hm0 : m ≠ 0 := hm.ne'
        field_simp
      rw [mul_neg]
      linarith
    rw [Real.rpow_def_of_pos hw0, abs_of_neg hLw]
    exact aux_exp_ineq_Lstar hm hLy hW
  · have hm0 : m ≠ 0 := hm.ne'
    have hs_eq : (-(Real.log y * m)) * Real.exp (-(-(Real.log y * m))) / m =
        Real.exp (Real.log y * m) * (-Real.log y) := by
      rw [neg_neg]
      field_simp
    have hb := mul_exp_neg_le (-(Real.log y * m))
    calc Real.exp (Real.log y * m) * (-Real.log y)
        = (-(Real.log y * m)) * Real.exp (-(-(Real.log y * m))) / m := hs_eq.symm
      _ ≤ Real.exp (-1) / m := div_le_div_of_nonneg_right hb hm.le
      _ = 1 / (Real.exp 1 * m) := by
        rw [Real.exp_neg]
        field_simp

/-- **Lemma 4(d), attainment.** -/
theorem exists_eq_Lstar {m w : ℝ} (hm : 0 < m) (hw0 : 0 < w) (hw1 : w < 1) :
    ∃ y ∈ Set.Ioc 0 w, y ^ m * |Real.log y| = Lstar m w := by
  have hm0 : m ≠ 0 := hm.ne'
  unfold Lstar
  by_cases hle : w ≤ Real.exp (-1 / m)
  · refine ⟨w, ⟨hw0, le_rfl⟩, ?_⟩
    simp [hle]
  · have hlt : Real.exp (-1 / m) < w := not_le.mp hle
    refine ⟨Real.exp (-1 / m), ⟨Real.exp_pos _, hlt.le⟩, ?_⟩
    simp only [hle, ↓reduceIte]
    rw [Real.log_exp, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    have h1 : -1 / m * m = -1 := by field_simp
    have hneg : -1 / m < 0 := div_neg_of_neg_of_pos (by norm_num) hm
    rw [h1, abs_of_neg hneg, Real.exp_neg]
    field_simp

/-! ### `|ln y| ≤ Λ` on `Re y > 0` -/

/-- If `0 < y₋ ≤ Re y` and `|y| ≤ r_y`, then `|ln y| ≤ max(|ln y₋|, |ln r_y|) + π/2`. -/
theorem norm_log_le_Lambda {y : ℂ} {ylo ry : ℝ} (hylo : 0 < ylo) (hre : ylo ≤ y.re)
    (hy : ‖y‖ ≤ ry) :
    ‖Complex.log y‖ ≤ max |Real.log ylo| |Real.log ry| + Real.pi / 2 := by
  have hnorm_ge : ylo ≤ ‖y‖ := hre.trans (Complex.re_le_norm y)
  have hpos : 0 < ‖y‖ := lt_of_lt_of_le hylo hnorm_ge
  have hlogre : (Complex.log y).re = Real.log ‖y‖ := Complex.log_re y
  have hlo : Real.log ylo ≤ Real.log ‖y‖ := Real.log_le_log hylo hnorm_ge
  have hhi : Real.log ‖y‖ ≤ Real.log ry := Real.log_le_log hpos hy
  have hmax : |Real.log ‖y‖| ≤ max |Real.log ylo| |Real.log ry| := abs_le_max_abs_abs hlo hhi
  have him : |(Complex.log y).im| ≤ Real.pi / 2 := by
    rw [Complex.log_im]
    exact Complex.abs_arg_le_pi_div_two_iff.mpr (le_trans hylo.le hre)
  have h := Complex.norm_le_abs_re_add_abs_im (Complex.log y)
  rw [hlogre] at h
  linarith

end Pizzetti.Contact
