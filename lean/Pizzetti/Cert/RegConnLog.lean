import Pizzetti.Cert.Defs
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# Group C, package RegConnLog: DLMF 15.8.10 for `Re a > -m` (audit item 4, part b)

The logarithmic connection formula
`Pizzetti.Limb.ordinaryHypergeometric_one_sub_eq_connection_nat` (`Limb/Connection.lean:1588`,
DLMF 15.8.10) needs `0 < Re a`. For `G_j` with half-integer `γ` (odd `α`, e.g. the linear
and quadratic laws) the excess is `ν = γ+3/2+j = M ∈ ℕ` and `a = -(γ+1+j) = 1/2 - M`, so
`Re a = 1/2 - M > -M`. Route: on the convex half-plane `{a | -M < Re a}` both sides of the
regularized identity (divide by `Γ(a+b+M)`) are holomorphic in `a` (the digamma values
`ψ(a+k+M)` have `Re > k ≥ 0`), and they agree for `0 < Re a`.

Supplement l. 161 ("the logarithmic case for odd integer α follows directly from DLMF
15.8.10"), l. 296-298; code `_lens.py:143-160` (`_connection`, integer branch).

Numerical check (`/tmp/claude-1000/pizlean/archC/chk4.py`): the regularized identity holds to
`1e-20` for `M ∈ {1,2,3}`, `a ∈ {-0.7+0.3i, -M+0.2, 0.4+1.5i, 1/2-M}`.

Possibly research-level part: `differentiableOn_connLogSeries_left` (locally uniform bounds of
the digamma-weighted series in the parameter `a`); the rest is routine.
-/

set_option autoImplicit false

noncomputable section

open Complex Pizzetti.Limb
open scoped Nat

namespace Pizzetti.Cert

/-! #### Helpers (private copies of `Limb/Connection.lean` helpers, plus new bounds) -/

/-- Private copy of `Limb.ascPochhammer_eval_succ_mul_factorial`: `(m+1)ₖ m! = (m+k)!`. -/
private lemma regLog_ascPochhammer_eval_succ_mul_factorial (m k : ℕ) :
    (ascPochhammer ℂ k).eval ((m : ℂ) + 1) * (m ! : ℂ) = ((m + k) ! : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, show m + (k + 1) = (m + k) + 1 by ring, Nat.factorial_succ]
    push_cast
    rw [← ih]
    ring

/-- Private copy of `Limb.connLogCoeff_eq`. -/
private lemma regLog_connLogCoeff_eq (a b : ℂ) (m k : ℕ) :
    connLogCoeff a b m k =
      ((m ! : ℂ))⁻¹ * ordinaryHypergeometricCoefficient (a + m) (b + m) ((m : ℂ) + 1) k := by
  have h := regLog_ascPochhammer_eval_succ_mul_factorial m k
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

/-- Private copy of `Limb.summable_poly_mul_connLogCoeff` (summability of the logarithmic
series with polynomial weight, for every fixed `a`, `b`). -/
private lemma regLog_summable_poly_mul_connLogCoeff {a b : ℂ} (m : ℕ) {y : ℂ} (hy : ‖y‖ < 1)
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
    rw [regLog_connLogCoeff_eq, norm_mul, norm_mul, norm_inv, norm_pow]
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
  have hC : 0 ≤ ‖ordinaryHypergeometricCoefficient (a + m) (b + m) ((m : ℂ) + 1) k‖ :=
    norm_nonneg _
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

/-- Private copy of `Limb.norm_digamma_add_natCast_le`: `‖ψ(s+k)‖ ≤ ‖ψ s‖ + k / Re s`. -/
private lemma regLog_norm_digamma_add_natCast_le {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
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

/-- `‖ψ(s+k)‖ ≤ ‖ψ s‖ + k / t` whenever `0 < t ≤ Re s`. -/
private lemma regLog_norm_digamma_add_le {s : ℂ} {t : ℝ} (ht : 0 < t) (hst : t ≤ s.re)
    (k : ℕ) : ‖digamma (s + k)‖ ≤ ‖digamma s‖ + k / t :=
  (regLog_norm_digamma_add_natCast_le (ht.trans_le hst) k).trans
    (add_le_add (le_refl _) (div_le_div_of_nonneg_left (Nat.cast_nonneg k) ht hst))

/-- `‖X + Y - Z - W‖ ≤ ‖X‖ + ‖Y‖ + ‖Z‖ + ‖W‖`. -/
private lemma regLog_norm_four_le (X Y Z W : ℂ) :
    ‖X + Y - Z - W‖ ≤ ‖X‖ + ‖Y‖ + ‖Z‖ + ‖W‖ := by
  have h1 := norm_sub_le (X + Y - Z) W
  have h2 := norm_sub_le (X + Y) Z
  have h3 := norm_add_le X Y
  linarith

/-- Uniform digamma bound: `‖connLogDigamma a b M k‖ ≤ A + (4/t) k` for every `a` with
`t ≤ Re (a + M)` and `‖ψ(a+M)‖ ≤ C₀`, where `0 < t ≤ min(1, Re b)`. -/
private lemma regLog_norm_connLogDigamma_le (a b : ℂ) (M : ℕ) {t C0 : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) (htb : t ≤ b.re) (ha : t ≤ (a + M).re) (hC0 : ‖digamma (a + M)‖ ≤ C0)
    (k : ℕ) :
    ‖connLogDigamma a b M k‖ ≤
      (‖digamma 1‖ + ‖digamma ((M : ℂ) + 1)‖ + C0 + ‖digamma ((b : ℂ) + M)‖) + 4 / t * k := by
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have e1 := regLog_norm_digamma_add_le (s := 1) (t := t) ht
    (by rw [Complex.one_re]; exact ht1) k
  have e2 := regLog_norm_digamma_add_le (s := (M : ℂ) + 1) (t := t) ht
    (by simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; linarith) k
  have e3 := regLog_norm_digamma_add_le (s := a + M) (t := t) ht ha k
  have e4 := regLog_norm_digamma_add_le (s := (b : ℂ) + M) (t := t) ht
    (by simp only [Complex.add_re, Complex.natCast_re]; linarith) k
  have hk : 4 / t * (k : ℝ) = (k / t) + (k / t) + (k / t) + (k / t) := by ring
  unfold connLogDigamma
  rw [show (k : ℂ) + 1 = 1 + k by ring, show (k : ℂ) + M + 1 = ((M : ℂ) + 1) + k by ring,
    show a + (k : ℂ) + M = (a + M) + k by ring, show b + (k : ℂ) + M = ((b : ℂ) + M) + k by ring]
  refine (regLog_norm_four_le _ _ _ _).trans ?_
  linarith

/-- `‖(x)ₖ‖ ≤ ‖(R)ₖ‖` whenever `‖x‖ ≤ R`. -/
private lemma regLog_norm_ascPochhammer_le (x : ℂ) {R : ℝ} (hR : ‖x‖ ≤ R) (k : ℕ) :
    ‖(ascPochhammer ℂ k).eval x‖ ≤ ‖(ascPochhammer ℂ k).eval (R : ℂ)‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul, norm_mul]
    have hR0 : 0 ≤ R := (norm_nonneg x).trans hR
    have hRk : (0 : ℝ) ≤ R + k := by
      have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      linarith
    have h1 : ‖x + (k : ℂ)‖ ≤ ‖(R : ℂ) + (k : ℂ)‖ := by
      have e : (R : ℂ) + (k : ℂ) = ((R + k : ℝ) : ℂ) := by push_cast; ring
      rw [e, Complex.norm_real, Real.norm_of_nonneg hRk]
      calc ‖x + (k : ℂ)‖ ≤ ‖x‖ + ‖(k : ℂ)‖ := norm_add_le _ _
        _ ≤ R + k := by
          rw [Complex.norm_natCast]
          linarith
    exact mul_le_mul ih h1 (norm_nonneg _) (norm_nonneg _)

/-- Coefficient comparison: `‖connLogCoeff a b M k‖ ≤ ‖connLogCoeff (R - M) (S - M) M k‖`
whenever `‖a + M‖ ≤ R` and `‖b + M‖ ≤ S`. -/
private lemma regLog_norm_connLogCoeff_le (a b : ℂ) (M k : ℕ) {R S : ℝ} (ha : ‖a + M‖ ≤ R)
    (hb : ‖b + M‖ ≤ S) :
    ‖connLogCoeff a b M k‖ ≤ ‖connLogCoeff ((R : ℂ) - M) ((S : ℂ) - M) M k‖ := by
  unfold connLogCoeff
  rw [sub_add_cancel, sub_add_cancel]
  simp only [norm_div, norm_mul]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact mul_le_mul (regLog_norm_ascPochhammer_le _ ha k) (regLog_norm_ascPochhammer_le _ hb k)
    (norm_nonneg _) (norm_nonneg _)

/-- `a ↦ ψ(g a)` is complex-differentiable at `a` when `Re (g a) > 0`. -/
private lemma regLog_differentiableAt_digamma {g : ℂ → ℂ} {a : ℂ} (hg : DifferentiableAt ℂ g a)
    (h : 0 < (g a).re) : DifferentiableAt ℂ (fun z => digamma (g z)) a :=
  (analyticAt_digamma (fun n => ne_neg_natCast_of_re_pos h n)).differentiableAt.comp a hg

/-- The digamma-weighted logarithmic series is holomorphic in its first parameter on
`{a | -M < Re a}` (fixed `b` with `0 < Re b`, fixed `y ≠ 0` with `‖y‖ < 1`).

Proof plan: holomorphy is local; for `a₀` with `-M < Re a₀` take `δ > 0` with
`-M + 2δ < Re a₀` and work on `ball a₀ δ`, where `Re (a + k + M) ≥ k + δ`. Each term
`a ↦ connLogCoeff a b M k * y^k * (log y - connLogDigamma a b M k)` is differentiable
(`ascPochhammer` is a polynomial: `Polynomial.differentiable`; `Complex.digamma` is
`logDeriv Gamma`, differentiable where `Gamma` is, `Complex.differentiableAt_Gamma`,
`Complex.Gamma_ne_zero`). Uniform bound on the ball:
`‖(a+M)_k‖ ≤ (‖a₀‖+δ+M)_k` (`norm_ascPochhammer_eval_le` pattern, private in
`Limb/Connection.lean:313`; copy it), `‖ψ(a+k+M)‖ ≤ ‖ψ(a+M)‖ + k/δ ≤ C₀ + k/δ`
(`Complex.digamma_apply_add_nat`, continuity of `digamma` on the compact closed ball), so
`‖term_k‖ ≤ C (k+1) (R)_k (B)_k / (k! (k+M)!) ‖y‖^k`, summable by the ratio test
(`summable_of_ratio_test_tendsto_lt_one`) or by comparison with the hypergeometric radius
(`ordinaryHypergeometricSeries_radius_eq_one`, as `summable_poly_mul_connLogCoeff`,
private at `Limb/Connection.lean:1489`). Conclude with
`differentiableOn_tsum_of_summable_norm` on the ball. -/
theorem differentiableOn_connLogSeries_left {b : ℂ} (hb : 0 < b.re) (M : ℕ) {y : ℂ}
    (hy : ‖y‖ < 1) (hy0 : y ≠ 0) :
    DifferentiableOn ℂ (fun a : ℂ => connLogSeries a b M y) {a : ℂ | -(M : ℝ) < a.re} := by
  intro a0 ha0
  have ha0' : -(M : ℝ) < a0.re := ha0
  apply DifferentiableAt.differentiableWithinAt
  -- the closed disk K around a0; on K, Re (a + M) >= ε/2 and ‖a + M‖ <= R0
  set ε : ℝ := a0.re + M with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set δ : ℝ := ε / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set K : Set ℂ := Metric.closedBall a0 δ with hK
  have hK_re : ∀ a ∈ K, ε / 2 ≤ (a + M).re := by
    intro a ha
    have h1 : ‖a - a0‖ ≤ δ := by
      rw [← dist_eq_norm]
      exact Metric.mem_closedBall.mp ha
    have h2 := neg_le_of_abs_le (Complex.abs_re_le_norm (a - a0))
    rw [Complex.sub_re] at h2
    simp only [Complex.add_re, Complex.natCast_re]
    linarith
  have hK_norm : ∀ a ∈ K, ‖a + M‖ ≤ ‖a0‖ + δ + M := by
    intro a ha
    have h1 : ‖a - a0‖ ≤ δ := by
      rw [← dist_eq_norm]
      exact Metric.mem_closedBall.mp ha
    have h2 := norm_sub_norm_le a a0
    have h3 : ‖a + M‖ ≤ ‖a‖ + ‖(M : ℂ)‖ := norm_add_le _ _
    rw [Complex.norm_natCast] at h3
    linarith
  have hbS : ‖b + M‖ ≤ ‖b‖ + M := by
    have h3 : ‖b + M‖ ≤ ‖b‖ + ‖(M : ℂ)‖ := norm_add_le _ _
    rw [Complex.norm_natCast] at h3
    exact h3
  -- continuity of ψ(a + M) on K gives a bound C0
  obtain ⟨C0, hC0⟩ : ∃ C0 : ℝ, ∀ a ∈ K, ‖digamma (a + M)‖ ≤ C0 := by
    apply (isCompact_closedBall a0 δ).exists_bound_of_continuousOn
    intro a ha
    have hd : DifferentiableAt ℂ (fun z : ℂ => digamma (z + M)) a :=
      regLog_differentiableAt_digamma (g := fun z : ℂ => z + M) (by fun_prop)
        (by have := hK_re a ha; show 0 < (a + M).re; linarith)
    exact hd.continuousAt.continuousWithinAt
  have hC0nn : 0 ≤ C0 := (norm_nonneg _).trans (hC0 a0 (Metric.mem_closedBall_self hδ0.le))
  -- the constant t for the digamma bound
  obtain ⟨t, ht0, ht1, htb, htε⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t ≤ b.re ∧ t ≤ ε / 2 :=
    ⟨min (min (ε / 2) 1) b.re, lt_min (lt_min (by linarith) one_pos) hb,
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _,
      (min_le_left _ _).trans (min_le_left _ _)⟩
  set A : ℝ := ‖digamma 1‖ + ‖digamma ((M : ℂ) + 1)‖ + C0 + ‖digamma ((b : ℂ) + M)‖ with hA
  set L : ℝ := ‖log y‖ with hL
  set R0 : ℝ := ‖a0‖ + δ + M with hR0
  set S0 : ℝ := ‖b‖ + M with hS0
  have hA0 : 0 ≤ A := by
    have := norm_nonneg (digamma 1)
    have := norm_nonneg (digamma ((M : ℂ) + 1))
    have := norm_nonneg (digamma ((b : ℂ) + M))
    linarith
  have hL0 : 0 ≤ L := by rw [hL]; exact norm_nonneg _
  have hsum : Summable (fun k : ℕ => ((L + A) + 4 / t * k) *
      ‖connLogCoeff ((R0 : ℂ) - M) ((S0 : ℂ) - M) M k * y ^ k‖) :=
    regLog_summable_poly_mul_connLogCoeff (a := (R0 : ℂ) - M) (b := (S0 : ℂ) - M) M hy
      (L + A) (4 / t) (by linarith) (div_nonneg (by norm_num) ht0.le)
  -- the uniform bound on K
  have hFle : ∀ (k : ℕ) (a : ℂ), a ∈ K →
      ‖connLogCoeff a b M k * y ^ k * (log y - connLogDigamma a b M k)‖ ≤
        ((L + A) + 4 / t * k) * ‖connLogCoeff ((R0 : ℂ) - M) ((S0 : ℂ) - M) M k * y ^ k‖ := by
    intro k a ha
    have hre : t ≤ (a + M).re := le_trans htε (hK_re a ha)
    have hD := regLog_norm_connLogDigamma_le a b M ht0 ht1 htb hre (hC0 a ha) k
    have hC := regLog_norm_connLogCoeff_le a b M k (hK_norm a ha) hbS
    have hsub : ‖log y - connLogDigamma a b M k‖ ≤ L + (A + 4 / t * k) := by
      have h1 : ‖log y - connLogDigamma a b M k‖ ≤ ‖log y‖ + ‖connLogDigamma a b M k‖ :=
        norm_sub_le _ _
      linarith
    calc ‖connLogCoeff a b M k * y ^ k * (log y - connLogDigamma a b M k)‖
        = ‖connLogCoeff a b M k‖ * ‖y ^ k‖ * ‖log y - connLogDigamma a b M k‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ ‖connLogCoeff ((R0 : ℂ) - M) ((S0 : ℂ) - M) M k‖ * ‖y ^ k‖ *
            (L + (A + 4 / t * k)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hC (norm_nonneg _)) hsub (norm_nonneg _)
            (by positivity)
      _ = ((L + A) + 4 / t * k) *
            (‖connLogCoeff ((R0 : ℂ) - M) ((S0 : ℂ) - M) M k‖ * ‖y ^ k‖) := by ring
      _ = ((L + A) + 4 / t * k) *
            ‖connLogCoeff ((R0 : ℂ) - M) ((S0 : ℂ) - M) M k * y ^ k‖ := by
          rw [norm_mul]
  -- each term is holomorphic on the open disk
  have hf : ∀ k : ℕ, DifferentiableOn ℂ
      (fun a : ℂ => connLogCoeff a b M k * y ^ k * (log y - connLogDigamma a b M k))
      (Metric.ball a0 δ) := by
    intro k a ha
    have haK : a ∈ K := Metric.ball_subset_closedBall ha
    have hreA : 0 < a.re + M := by
      have h := hK_re a haK
      simp only [Complex.add_re, Complex.natCast_re] at h
      linarith
    have hd1 : DifferentiableAt ℂ (fun w : ℂ => digamma (w + k + M)) a :=
      regLog_differentiableAt_digamma (g := fun w : ℂ => w + k + M) (by fun_prop)
        (by
          simp only [Complex.add_re, Complex.natCast_re]
          linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    have hpoch : DifferentiableAt ℂ (fun w : ℂ => (ascPochhammer ℂ k).eval (w + M)) a := by
      have h1 : DifferentiableAt ℂ (fun x : ℂ => (ascPochhammer ℂ k).eval x) (a + M) :=
        (ascPochhammer ℂ k).differentiable (a + M)
      exact DifferentiableAt.comp (f := fun w : ℂ => w + (M : ℂ))
        (g := fun x : ℂ => (ascPochhammer ℂ k).eval x) a h1 (by fun_prop)
    apply DifferentiableAt.differentiableWithinAt
    unfold connLogCoeff connLogDigamma
    fun_prop
  have hD := differentiableOn_tsum_of_summable_norm (F := fun (k : ℕ) (a : ℂ) =>
      connLogCoeff a b M k * y ^ k * (log y - connLogDigamma a b M k))
    (U := Metric.ball a0 δ) hsum hf Metric.isOpen_ball
    (fun k a ha => hFle k a (Metric.ball_subset_closedBall ha))
  exact (hD.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ0)))

/-- Regularized DLMF 15.8.10 for `0 < Re a`.

Proof plan: `ordinaryHypergeometric_one_sub_eq_connection_nat ha hb M hy hy1`, divide by
`Gamma (a + b + M) ≠ 0` (`Gamma_ne_zero_of_re_pos`, `Re > 0`) and rewrite the left side with
`ordinaryHypergeometric_div_Gamma_eq` (`a + b + M ∉ -ℕ`); `field_simp; ring`. -/
theorem regGauss_one_sub_connection_nat_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (M : ℕ) {y : ℂ} (hy : ‖y‖ < 1) (hy1 : ‖1 - y‖ < 1) :
    regularizedGaussHGFun a b (a + b + M) (1 - y) =
      (Gamma (a + M))⁻¹ * (Gamma (b + M))⁻¹ * connLogFinite a b M y -
        (-y) ^ M * ((Gamma a)⁻¹ * (Gamma b)⁻¹) * connLogSeries a b M y := by
  have hpos : 0 < (a + b + M).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  have hc : ∀ k : ℕ, a + b + M ≠ -(k : ℂ) := fun k => ne_neg_natCast_of_re_pos hpos k
  have hΓ : Gamma (a + b + M) ≠ 0 := Gamma_ne_zero_of_re_pos hpos
  have h := ordinaryHypergeometric_one_sub_eq_connection_nat ha hb M hy hy1
  have hL := ordinaryHypergeometric_div_Gamma_eq (a := a) (b := b) (c := a + b + M) (z := 1 - y) hc
  rw [← hL, h, mul_div_cancel_left₀ _ hΓ]
  ring

/-- **Regularized DLMF 15.8.10 on the half-plane `-M < Re a`.**

Proof plan: identity theorem on the open convex set `U = {a | -M < Re a}`
(`(convex_halfSpace_re_gt _).isPreconnected`, `isOpen_lt continuous_const continuous_re`):
`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`. Left side: entire in `a`
(`DifferentiableAt.regularizedGaussHGFun`, TauCeti `RegularizedHypergeometric/Basic.lean:1049`,
last argument `1 - y` constant with `‖1 - y‖ < 1`). Right side: `connLogFinite a b M y` is a
finite sum of polynomials in `a` (`fun_prop` after `unfold connLogFinite`), inverse Gammas by
`Complex.differentiable_one_div_Gamma`, and `differentiableOn_connLogSeries_left`.
Eventual equality at `a₀ = 1` from `regGauss_one_sub_connection_nat_of_re_pos`
(`y ≠ 0` from `‖1 - y‖ < 1`). -/
theorem regGauss_one_sub_connection_nat {a b : ℂ} (M : ℕ) (ha : -(M : ℝ) < a.re)
    (hb : 0 < b.re) {y : ℂ} (hy : ‖y‖ < 1) (hy1 : ‖1 - y‖ < 1) :
    regularizedGaussHGFun a b (a + b + M) (1 - y) =
      (Gamma (a + M))⁻¹ * (Gamma (b + M))⁻¹ * connLogFinite a b M y -
        (-y) ^ M * ((Gamma a)⁻¹ * (Gamma b)⁻¹) * connLogSeries a b M y := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy1
  have hUo : IsOpen {a : ℂ | -(M : ℝ) < a.re} := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected {a : ℂ | -(M : ℝ) < a.re} :=
    (convex_halfSpace_re_gt _).isPreconnected
  have hL : Differentiable ℂ (fun a : ℂ => regularizedGaussHGFun a b (a + b + M) (1 - y)) :=
    Differentiable.regularizedGaussHGFun (fa := fun a => a) (fb := fun _ => b)
      (fc := fun a => a + b + M) (fz := fun _ => 1 - y) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (fun _ => hy1)
  have hGa : Differentiable ℂ (fun a : ℂ => (Gamma a)⁻¹) := Complex.differentiable_one_div_Gamma
  have hGan : Differentiable ℂ (fun a : ℂ => (Gamma (a + M))⁻¹) :=
    Complex.differentiable_one_div_Gamma.comp (by fun_prop)
  have hF : Differentiable ℂ (fun a : ℂ => connLogFinite a b M y) := by
    unfold connLogFinite
    fun_prop
  have hS : DifferentiableOn ℂ (fun a : ℂ => connLogSeries a b M y) {a : ℂ | -(M : ℝ) < a.re} :=
    differentiableOn_connLogSeries_left hb M hy hy0
  have h1 : Differentiable ℂ (fun a : ℂ => (Gamma (a + M))⁻¹ * (Gamma (b + M))⁻¹ *
      connLogFinite a b M y) := (hGan.mul_const _).mul hF
  have h2 : Differentiable ℂ (fun a : ℂ => (-y) ^ M * ((Gamma a)⁻¹ * (Gamma b)⁻¹)) :=
    (hGa.mul_const _).const_mul _
  have hR : DifferentiableOn ℂ (fun a : ℂ => (Gamma (a + M))⁻¹ * (Gamma (b + M))⁻¹ *
      connLogFinite a b M y - (-y) ^ M * ((Gamma a)⁻¹ * (Gamma b)⁻¹) *
        connLogSeries a b M y) {a : ℂ | -(M : ℝ) < a.re} :=
    h1.differentiableOn.sub (h2.differentiableOn.mul hS)
  have hopen0 : IsOpen {a : ℂ | 0 < a.re} := isOpen_lt continuous_const Complex.continuous_re
  have h1U : (1 : ℂ) ∈ {a : ℂ | -(M : ℝ) < a.re} := by
    show -(M : ℝ) < (1 : ℂ).re
    rw [Complex.one_re]
    linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  have h1P : (1 : ℂ) ∈ {a : ℂ | 0 < a.re} := by
    show (0 : ℝ) < (1 : ℂ).re
    rw [Complex.one_re]
    exact one_pos
  have hfg : (fun a : ℂ => regularizedGaussHGFun a b (a + b + M) (1 - y)) =ᶠ[nhds (1 : ℂ)]
      (fun a : ℂ => (Gamma (a + M))⁻¹ * (Gamma (b + M))⁻¹ * connLogFinite a b M y -
        (-y) ^ M * ((Gamma a)⁻¹ * (Gamma b)⁻¹) * connLogSeries a b M y) := by
    filter_upwards [hopen0.mem_nhds h1P] with a ha'
    exact regGauss_one_sub_connection_nat_of_re_pos ha' hb M hy hy1
  have hEq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (hL.differentiableOn.analyticOnNhd hUo) (hR.analyticOnNhd hUo) hUc h1U hfg
  exact hEq (show a ∈ {a : ℂ | -(M : ℝ) < a.re} from ha)

/-- **DLMF 15.8.10 with `-M < Re a`**, in exactly the form of
`Pizzetti.Limb.ordinaryHypergeometric_one_sub_eq_connection_nat`, plus the hypothesis that
`a + b + M` is not a non-positive integer.

Proof plan: multiply `regGauss_one_sub_connection_nat` by `Gamma (a + b + M)` and use
`ordinaryHypergeometric_div_Gamma_eq hc` (`mul_div_cancel₀`, `Gamma_ne_zero hc`);
`mul_inv`, `div_eq_mul_inv`, `ring`. -/
theorem ordinaryHypergeometric_one_sub_eq_connection_nat_general {a b : ℂ}
    (M : ℕ) (ha : -(M : ℝ) < a.re) (hb : 0 < b.re) (hc : ∀ k : ℕ, a + b + M ≠ -k) {y : ℂ}
    (hy : ‖y‖ < 1) (hy1 : ‖1 - y‖ < 1) :
    ordinaryHypergeometric a b (a + b + M) (1 - y) =
      Gamma (a + b + M) *
        ((Gamma (a + M) * Gamma (b + M))⁻¹ * connLogFinite a b M y -
          (-y) ^ M / (Gamma a * Gamma b) * connLogSeries a b M y) := by
  have key := regGauss_one_sub_connection_nat M ha hb hy hy1
  have hΓ : Gamma (a + b + M) ≠ 0 := Complex.Gamma_ne_zero hc
  have hL := ordinaryHypergeometric_div_Gamma_eq (a := a) (b := b) (c := a + b + M) (z := 1 - y) hc
  have e : ordinaryHypergeometric a b (a + b + M) (1 - y) =
      Gamma (a + b + M) * regularizedGaussHGFun a b (a + b + M) (1 - y) := by
    rw [← hL]
    field_simp
  rw [e, key]
  ring

end Pizzetti.Cert
