import Mathlib
import Pizzetti.Contact.JRemainder
import Pizzetti.Contact.AnalyticGeom
import Pizzetti.Contact.Majorants

/-!
# Track 5, part 4: certified pieces (Supplement Lemma 5 and Theorem 1)

Supplement Sect. S4.5–S4.6 (`lem:cauchy`, Eqs. `eq:cauchy`, `eq:Eneta`, Theorem `thm:contact`).

* Lemma 5 (`cauchy_truncation`, `sum_norm_taylorCoeff_le`): Cauchy-estimate bound for the
  truncation and re-centring of an analytic piece, `η' = η / (1 - w/ρ)`.
* Shape theorems: `analyticPiece_bound` (middle pieces), `firstContactShape_bound`
  (`k^m R(k)`), `secondContactShape_bound` (`R + u^m (S_L ln u + S_C)`).
* Complex `P_{γ,J}` built from analytic branches (`PlimbTruncC`, `RfirstC`, `PintTruncC`) with
  their real agreement and the majorants `M` of the proof of Theorem 1.
* `ConnectionSplit`: the connection-formula splitting of `𝓕_j` about argument 1 (DLMF
  15.8.4/15.8.10), **taken as data** here and instantiated from Track 4 in a bridge file.
* Theorem 1 for the five piece families (`thm_contact_first`, `thm_contact_middleK`,
  `thm_contact_middleKappa`, `thm_contact_secondExt`, `thm_contact_secondInt`) and the flux
  bound `thm_contact_flux`.

The identification `P_alpha (2γ) z p = PlimbSeries γ z p` (resp. `PintSeries`) is Track 4's
result and appears as hypothesis `hrep`.
Proof briefs: `plans/track5.md`, items `C1`–`C29`.
-/

noncomputable section

open Complex Metric Finset

namespace Pizzetti.Contact

/-! ### Lemma 5: Cauchy estimate for truncation and re-centring -/

/-- Taylor coefficient `f_n = f^{(n)}(0) / n!`. -/
def taylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ := ((n.factorial : ℂ))⁻¹ * iteratedDeriv n f 0

/-- `∑_{n ≤ N} a_n u^n`. -/
def polyEval (a : ℕ → ℂ) (N : ℕ) (u : ℂ) : ℂ := ∑ n ∈ range (N + 1), a n * u ^ n

/-- Right-hand side of Eq. `eq:cauchy`:
`∑_{n=N+1}^{N_B} |f̃_n| w^n + M (w/ρ)^{N_B+1} / (1 - w/ρ) + η'`. -/
def cauchyBound (a : ℕ → ℂ) (N NB : ℕ) (w ρ M η' : ℝ) : ℝ :=
  ∑ n ∈ Ioc N NB, ‖a n‖ * w ^ n + M * (w / ρ) ^ (NB + 1) / (1 - w / ρ) + η'

/-- A bound on the sphere of positive radius forces the bound to be nonnegative. -/
private theorem sphere_bound_nonneg {f : ℂ → ℂ} {ρ M : ℝ} (hρ : 0 < ρ)
    (hM : ∀ u ∈ sphere (0 : ℂ) ρ, ‖f u‖ ≤ M) : 0 ≤ M := by
  have hsph : (ρ : ℂ) ∈ sphere (0 : ℂ) ρ := by
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  exact (norm_nonneg _).trans (hM _ hsph)

/-- Cauchy's inequality `|f_n| ≤ M ρ^{-n}`. -/
theorem norm_taylorCoeff_le {f : ℂ → ℂ} {ρ M : ℝ} (hρ : 0 < ρ)
    (hf : DiffContOnCl ℂ f (ball 0 ρ)) (hM : ∀ u ∈ sphere (0 : ℂ) ρ, ‖f u‖ ≤ M) (n : ℕ) :
    ‖taylorCoeff f n‖ ≤ M / ρ ^ n := by
  unfold taylorCoeff
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) n hρ hf hM
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n f 0‖
      ≤ (n.factorial : ℝ)⁻¹ * ((n.factorial : ℝ) * M / ρ ^ n) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 hfac.le)
    _ = M / ρ ^ n := by field_simp

/-- Taylor expansion on the open disk. -/
theorem hasSum_taylorCoeff {f : ℂ → ℂ} {ρ : ℝ} (hf : DifferentiableOn ℂ f (ball 0 ρ)) {u : ℂ}
    (hu : ‖u‖ < ρ) : HasSum (fun n => taylorCoeff f n * u ^ n) (f u) := by
  have := Complex.hasSum_taylorSeries_on_ball hf (by simpa using hu)
  simpa [taylorCoeff, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using this

/-- **Supplement Lemma 5** (`lem:cauchy`, Eq. `eq:cauchy`). The computed coefficients `f̃_n`
differ from the Taylor coefficients of `f` by `e_n` through order `N_B`. -/
theorem cauchy_truncation {f : ℂ → ℂ} {ftil e : ℕ → ℂ} {ρ w M η' : ℝ} {N NB : ℕ}
    (hw0 : 0 ≤ w) (hwρ : w < ρ) (hf : DiffContOnCl ℂ f (ball 0 ρ))
    (hM : ∀ u ∈ sphere (0 : ℂ) ρ, ‖f u‖ ≤ M) (hsplit : ∀ n ≤ NB, taylorCoeff f n = ftil n + e n)
    (he : ∑ n ∈ range (NB + 1), ‖e n‖ * w ^ n ≤ η') (hN : N ≤ NB) {u : ℂ} (hu : ‖u‖ ≤ w) :
    ‖f u - polyEval ftil N u‖ ≤ cauchyBound ftil N NB w ρ M η' := by
  have hρpos : 0 < ρ := lt_of_le_of_lt hw0 hwρ
  have hM0 : 0 ≤ M := sphere_bound_nonneg hρpos hM
  set q : ℝ := w / ρ with hq
  have hq0 : 0 ≤ q := div_nonneg hw0 hρpos.le
  have hq1 : q < 1 := (div_lt_one hρpos).2 hwρ
  have hcoefb : ∀ n : ℕ, ‖taylorCoeff f n * u ^ n‖ ≤ M * q ^ n := by
    intro n
    have h1 := norm_taylorCoeff_le hρpos hf hM n
    have h2 : ‖taylorCoeff f n‖ * ‖u‖ ^ n ≤ M / ρ ^ n * w ^ n :=
      mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) hu n) (pow_nonneg (norm_nonneg _) n)
        (div_nonneg hM0 (pow_nonneg hρpos.le n))
    have h3 : M / ρ ^ n * w ^ n = M * q ^ n := by
      rw [hq, div_pow]; ring
    rw [norm_mul, norm_pow]
    linarith
  have hsum : Summable (fun n : ℕ => M * q ^ n) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left M
  have hgs : Summable (fun n : ℕ => taylorCoeff f n * u ^ n) :=
    Summable.of_norm_bounded hsum hcoefb
  have hfu := hasSum_taylorCoeff hf.differentiableOn (lt_of_le_of_lt hu hwρ)
  have hsplitH : ∑ n ∈ range (NB + 1), taylorCoeff f n * u ^ n
      + ∑' i : ℕ, taylorCoeff f (i + (NB + 1)) * u ^ (i + (NB + 1)) = f u := by
    have h := hgs.sum_add_tsum_nat_add (NB + 1)
    rw [hfu.tsum_eq] at h
    exact h
  -- tail bound
  have htail : ‖∑' i : ℕ, taylorCoeff f (i + (NB + 1)) * u ^ (i + (NB + 1))‖
      ≤ M * q ^ (NB + 1) * (1 - q)⁻¹ := by
    have hH : HasSum (fun i : ℕ => M * q ^ (NB + 1) * q ^ i)
        (M * q ^ (NB + 1) * (1 - q)⁻¹) :=
      (hasSum_geometric_of_lt_one hq0 hq1).mul_left (M * q ^ (NB + 1))
    have hshift : Summable (fun i : ℕ => taylorCoeff f (i + (NB + 1)) * u ^ (i + (NB + 1))) :=
      (summable_nat_add_iff (NB + 1)).2 hgs
    have hle : ∀ i : ℕ, ‖taylorCoeff f (i + (NB + 1)) * u ^ (i + (NB + 1))‖
        ≤ M * q ^ (NB + 1) * q ^ i := by
      intro i
      have h1 := hcoefb (i + (NB + 1))
      have h2 : M * q ^ (i + (NB + 1)) = M * q ^ (NB + 1) * q ^ i := by
        rw [pow_add]; ring
      linarith
    exact HasSum.norm_le_of_bounded hshift.hasSum hH hle
  -- sum over the computed range
  have hA : ‖∑ n ∈ Ioc N NB, ftil n * u ^ n‖ ≤ ∑ n ∈ Ioc N NB, ‖ftil n‖ * w ^ n := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu n) (norm_nonneg _)
  have hB : ‖∑ n ∈ range (NB + 1), e n * u ^ n‖ ≤ η' := by
    calc ‖∑ n ∈ range (NB + 1), e n * u ^ n‖
        ≤ ∑ n ∈ range (NB + 1), ‖e n‖ * w ^ n := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu n) (norm_nonneg _)
      _ ≤ η' := he
  -- algebraic identity
  have hsplit_range : ∑ n ∈ range (NB + 1), taylorCoeff f n * u ^ n
      = ∑ n ∈ range (NB + 1), ftil n * u ^ n + ∑ n ∈ range (NB + 1), e n * u ^ n := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro n hn
    have hn' : n ≤ NB := by simp only [mem_range] at hn; omega
    rw [hsplit n hn', add_mul]
  have hpoly : ∑ n ∈ range (NB + 1), ftil n * u ^ n
      = polyEval ftil N u + ∑ n ∈ Ioc N NB, ftil n * u ^ n := by
    have hIoc : Ioc N NB = Ico (N + 1) (NB + 1) := by
      ext x; simp only [mem_Ioc, mem_Ico]; omega
    have hcomb : ∑ k ∈ range (N + 1), ftil k * u ^ k + ∑ k ∈ Ico (N + 1) (NB + 1), ftil k * u ^ k
        = ∑ k ∈ range (NB + 1), ftil k * u ^ k :=
      sum_range_add_sum_Ico _ (by omega)
    rw [hIoc]
    unfold polyEval
    linear_combination -hcomb
  have hkey : f u - polyEval ftil N u
      = (∑ n ∈ Ioc N NB, ftil n * u ^ n) + (∑ n ∈ range (NB + 1), e n * u ^ n)
        + ∑' i : ℕ, taylorCoeff f (i + (NB + 1)) * u ^ (i + (NB + 1)) := by
    linear_combination -hsplitH + hsplit_range + hpoly
  have hfinal : ‖f u - polyEval ftil N u‖
      ≤ ∑ n ∈ Ioc N NB, ‖ftil n‖ * w ^ n + η' + M * q ^ (NB + 1) * (1 - q)⁻¹ := by
    rw [hkey]
    have h3 : ‖(∑ n ∈ Ioc N NB, ftil n * u ^ n) + (∑ n ∈ range (NB + 1), e n * u ^ n)
        + ∑' i : ℕ, taylorCoeff f (i + (NB + 1)) * u ^ (i + (NB + 1))‖
        ≤ ‖∑ n ∈ Ioc N NB, ftil n * u ^ n‖ + ‖∑ n ∈ range (NB + 1), e n * u ^ n‖
          + ‖∑' i : ℕ, taylorCoeff f (i + (NB + 1)) * u ^ (i + (NB + 1))‖ :=
      norm_add₃_le
    linarith [hA, hB, htail, h3]
  have hconv : M * q ^ (NB + 1) * (1 - q)⁻¹ = M * (w / ρ) ^ (NB + 1) / (1 - w / ρ) := by
    rw [hq]; ring
  unfold cauchyBound
  linarith [hfinal, hconv]

/-- Lemma 5, re-centring error: `|e| ≤ η` on `|u| = ρ` gives `η' = η / (1 - w/ρ)`. -/
theorem sum_norm_taylorCoeff_le {eF : ℂ → ℂ} {ρ w η : ℝ} (hw0 : 0 ≤ w) (hwρ : w < ρ)
    (heF : DiffContOnCl ℂ eF (ball 0 ρ)) (hη : ∀ u ∈ sphere (0 : ℂ) ρ, ‖eF u‖ ≤ η) (NB : ℕ) :
    ∑ n ∈ range (NB + 1), ‖taylorCoeff eF n‖ * w ^ n ≤ η / (1 - w / ρ) := by
  have hρpos : 0 < ρ := lt_of_le_of_lt hw0 hwρ
  have hsph : (ρ : ℂ) ∈ sphere (0 : ℂ) ρ := by
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg hρpos.le]
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη _ hsph)
  set q : ℝ := w / ρ with hq
  have hq0 : 0 ≤ q := div_nonneg hw0 hρpos.le
  have hq1 : q < 1 := (div_lt_one hρpos).2 hwρ
  have hterm : ∀ n ∈ range (NB + 1), ‖taylorCoeff eF n‖ * w ^ n ≤ η * q ^ n := by
    intro n _
    have h1 := norm_taylorCoeff_le hρpos heF hη n
    have h2 : ‖taylorCoeff eF n‖ * w ^ n ≤ η / ρ ^ n * w ^ n :=
      mul_le_mul_of_nonneg_right h1 (pow_nonneg hw0 n)
    have h3 : η / ρ ^ n * w ^ n = η * q ^ n := by
      rw [hq, div_pow]; ring
    linarith
  have hgeom : ∑ n ∈ range (NB + 1), η * q ^ n ≤ η / (1 - q) := by
    have hs : Summable (fun n : ℕ => η * q ^ n) :=
      (summable_geometric_of_lt_one hq0 hq1).mul_left η
    have hle : ∑ n ∈ range (NB + 1), η * q ^ n ≤ ∑' n : ℕ, η * q ^ n :=
      hs.sum_le_tsum _ (fun i _ => mul_nonneg hη0 (pow_nonneg hq0 i))
    have htsum : ∑' n : ℕ, η * q ^ n = η / (1 - q) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]
    linarith [hle, htsum]
  calc ∑ n ∈ range (NB + 1), ‖taylorCoeff eF n‖ * w ^ n
      ≤ ∑ n ∈ range (NB + 1), η * q ^ n := sum_le_sum hterm
    _ ≤ η / (1 - q) := hgeom

/-! ### Shapes of the pieces -/

/-- Middle pieces: `g = Re F` on the real segment. -/
theorem analyticPiece_bound {g : ℝ → ℝ} {F : ℂ → ℂ} {ftil e : ℕ → ℂ} {ρ w M η' : ℝ}
    {N NB : ℕ} (hw0 : 0 ≤ w) (hwρ : w < ρ) (hF : DiffContOnCl ℂ F (ball 0 ρ))
    (hM : ∀ u ∈ sphere (0 : ℂ) ρ, ‖F u‖ ≤ M) (hsplit : ∀ n ≤ NB, taylorCoeff F n = ftil n + e n)
    (he : ∑ n ∈ range (NB + 1), ‖e n‖ * w ^ n ≤ η') (hN : N ≤ NB) {u : ℝ} (hu : |u| ≤ w)
    (hg : g u = (F u).re) :
    |g u - (polyEval ftil N u).re| ≤ cauchyBound ftil N NB w ρ M η' := by
  have hu' : ‖(u : ℂ)‖ ≤ w := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hu
  rw [hg, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (cauchy_truncation hw0 hwρ hF hM hsplit he hN hu')

/-- First contact: `g(k) = k^m Re R(k)`, error `≤ w^m × (Eq. eq:cauchy with η' = 0)`. -/
theorem firstContactShape_bound {g : ℝ → ℝ} {R : ℂ → ℂ} {ftil : ℕ → ℂ} {m ρ w M : ℝ}
    {N NB : ℕ} (hm : 0 ≤ m) (hw0 : 0 ≤ w) (hwρ : w < ρ) (hR : DiffContOnCl ℂ R (ball 0 ρ))
    (hM : ∀ u ∈ sphere (0 : ℂ) ρ, ‖R u‖ ≤ M) (hcoef : ∀ n ≤ NB, taylorCoeff R n = ftil n)
    (hN : N ≤ NB) {k : ℝ} (hk0 : 0 ≤ k) (hkw : k ≤ w) (hg : g k = k ^ m * (R k).re) :
    |g k - k ^ m * (polyEval ftil N k).re| ≤ w ^ m * cauchyBound ftil N NB w ρ M 0 := by
  have hu' : ‖(k : ℂ)‖ ≤ w := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk0]; exact hkw
  have hsplit : ∀ n ≤ NB, taylorCoeff R n = ftil n + (fun _ => (0 : ℂ)) n := fun n hn => by
    simp [hcoef n hn]
  have he : ∑ n ∈ range (NB + 1), ‖(fun _ => (0 : ℂ)) n‖ * w ^ n ≤ 0 := by simp
  have hC := cauchy_truncation (e := fun _ => (0 : ℂ)) (η' := 0) hw0 hwρ hR hM hsplit he hN hu'
  have hX : |(R k - polyEval ftil N k).re| ≤ cauchyBound ftil N NB w ρ M 0 :=
    (Complex.abs_re_le_norm _).trans hC
  have hmul : g k - k ^ m * (polyEval ftil N k).re = k ^ m * (R k - polyEval ftil N k).re := by
    rw [hg, Complex.sub_re, mul_sub]
  rw [hmul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hk0 m)]
  calc k ^ m * |(R k - polyEval ftil N k).re|
      ≤ w ^ m * |(R k - polyEval ftil N k).re| :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hk0 hkw hm) (abs_nonneg _)
    _ ≤ w ^ m * cauchyBound ftil N NB w ρ M 0 :=
        mul_le_mul_of_nonneg_left hX (Real.rpow_nonneg hw0 m)

/-- Real points of a Taylor-coefficient split with zero re-centring error (`e = 0`). -/
private theorem zero_error_bound {F : ℂ → ℂ} {ftil : ℕ → ℂ} {ρ w M : ℝ} {N NB : ℕ}
    (hw0 : 0 ≤ w) (hwρ : w < ρ) (hF : DiffContOnCl ℂ F (ball 0 ρ))
    (hM : ∀ u ∈ sphere (0 : ℂ) ρ, ‖F u‖ ≤ M) (hcoef : ∀ n ≤ NB, taylorCoeff F n = ftil n)
    (hN : N ≤ NB) {u : ℝ} (hu : |u| ≤ w) :
    |(F u).re - (polyEval ftil N u).re| ≤ cauchyBound ftil N NB w ρ M 0 :=
  analyticPiece_bound (g := fun x : ℝ => (F x).re) (e := fun _ => (0 : ℂ)) (η' := 0) hw0 hwρ hF hM
    (fun n hn => by simp [hcoef n hn]) (by simp) hN hu rfl

/-- Second contact: `g(u) = Re R + u^m (Re S_L ln u + Re S_C)`; the error is the bound for `R`
plus `L*(w)` times that for `S_L` plus `w^m` times that for `S_C`. -/
theorem secondContactShape_bound {g : ℝ → ℝ} {R SL SC : ℂ → ℂ} {fR fL fC : ℕ → ℂ}
    {m ρ w MR ML MC : ℝ} {NR NL NC NB : ℕ} (hm : 0 < m) (hw0 : 0 < w) (hw1 : w < 1)
    (hwρ : w < ρ) (hR : DiffContOnCl ℂ R (ball 0 ρ)) (hL : DiffContOnCl ℂ SL (ball 0 ρ))
    (hC : DiffContOnCl ℂ SC (ball 0 ρ)) (hMR : ∀ u ∈ sphere (0 : ℂ) ρ, ‖R u‖ ≤ MR)
    (hML : ∀ u ∈ sphere (0 : ℂ) ρ, ‖SL u‖ ≤ ML) (hMC : ∀ u ∈ sphere (0 : ℂ) ρ, ‖SC u‖ ≤ MC)
    (hcR : ∀ n ≤ NB, taylorCoeff R n = fR n) (hcL : ∀ n ≤ NB, taylorCoeff SL n = fL n)
    (hcC : ∀ n ≤ NB, taylorCoeff SC n = fC n) (hNR : NR ≤ NB) (hNL : NL ≤ NB) (hNC : NC ≤ NB)
    {u : ℝ} (hu0 : 0 < u) (huw : u ≤ w)
    (hg : g u = (R u).re + u ^ m * ((SL u).re * Real.log u + (SC u).re)) :
    |g u - ((polyEval fR NR u).re +
        u ^ m * ((polyEval fL NL u).re * Real.log u + (polyEval fC NC u).re))| ≤
      cauchyBound fR NR NB w ρ MR 0 + Lstar m w * cauchyBound fL NL NB w ρ ML 0 +
        w ^ m * cauchyBound fC NC NB w ρ MC 0 := by
  have hum : |u| ≤ w := by rw [abs_of_pos hu0]; exact huw
  have hR1 := zero_error_bound hw0.le hwρ hR hMR hcR hNR hum
  have hL1 := zero_error_bound hw0.le hwρ hL hML hcL hNL hum
  have hC1 := zero_error_bound hw0.le hwρ hC hMC hcC hNC hum
  have hlog : u ^ m * |Real.log u| ≤ Lstar m w := rpow_mul_abs_log_le_Lstar hm hw1 hu0 huw
  have hpow_le : u ^ m ≤ w ^ m := Real.rpow_le_rpow hu0.le huw hm.le
  have hupos : 0 ≤ u ^ m := Real.rpow_nonneg hu0.le m
  have hLstar0 : 0 ≤ Lstar m w := (mul_nonneg hupos (abs_nonneg _)).trans hlog
  have hkey : g u - ((polyEval fR NR u).re
        + u ^ m * ((polyEval fL NL u).re * Real.log u + (polyEval fC NC u).re))
      = ((R u).re - (polyEval fR NR u).re)
        + u ^ m * (((SL u).re - (polyEval fL NL u).re) * Real.log u
          + ((SC u).re - (polyEval fC NC u).re)) := by
    rw [hg]; ring
  have hLC : |u ^ m * (((SL u).re - (polyEval fL NL u).re) * Real.log u
      + ((SC u).re - (polyEval fC NC u).re))|
      ≤ Lstar m w * cauchyBound fL NL NB w ρ ML 0 + w ^ m * cauchyBound fC NC NB w ρ MC 0 := by
    rw [abs_mul, abs_of_nonneg hupos]
    have hin : |((SL u).re - (polyEval fL NL u).re) * Real.log u
        + ((SC u).re - (polyEval fC NC u).re)|
        ≤ |(SL u).re - (polyEval fL NL u).re| * |Real.log u|
          + |(SC u).re - (polyEval fC NC u).re| :=
      (abs_add_le _ _).trans (le_of_eq (by rw [abs_mul]))
    calc u ^ m * |((SL u).re - (polyEval fL NL u).re) * Real.log u
          + ((SC u).re - (polyEval fC NC u).re)|
        ≤ u ^ m * (|(SL u).re - (polyEval fL NL u).re| * |Real.log u|
          + |(SC u).re - (polyEval fC NC u).re|) := mul_le_mul_of_nonneg_left hin hupos
      _ = (u ^ m * |Real.log u|) * |(SL u).re - (polyEval fL NL u).re|
          + u ^ m * |(SC u).re - (polyEval fC NC u).re| := by ring
      _ ≤ Lstar m w * cauchyBound fL NL NB w ρ ML 0 + w ^ m * cauchyBound fC NC NB w ρ MC 0 :=
        add_le_add (mul_le_mul hlog hL1 (abs_nonneg _) hLstar0)
          (mul_le_mul hpow_le hC1 (abs_nonneg _) (Real.rpow_nonneg hw0.le m))
  rw [hkey]
  refine (abs_add_le _ _).trans ?_
  linarith [hR1, hLC]

/-! ### Majorant arithmetic -/

/-- `|Π ∑_{j ≤ J} c_j F_j| ≤ Π̄ ∑_{j ≤ J} C_j F̄_j`. -/
theorem norm_prefactor_sum_le {Pf : ℂ} {c F : ℕ → ℂ} {Pbar : ℝ} {C Fbar : ℕ → ℝ} (J : ℕ)
    (hP : ‖Pf‖ ≤ Pbar) (hc : ∀ j ≤ J, ‖c j‖ ≤ C j) (hF : ∀ j ≤ J, ‖F j‖ ≤ Fbar j)
    (hC0 : ∀ j ≤ J, 0 ≤ C j) :
    ‖Pf * ∑ j ∈ range (J + 1), c j * F j‖ ≤ Pbar * ∑ j ∈ range (J + 1), C j * Fbar j := by
  have hPbar : 0 ≤ Pbar := (norm_nonneg _).trans hP
  have hsum : ‖∑ j ∈ range (J + 1), c j * F j‖ ≤ ∑ j ∈ range (J + 1), C j * Fbar j := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    have hjJ : j ≤ J := by simp only [mem_range] at hj; omega
    rw [norm_mul]
    exact mul_le_mul (hc j hjJ) (hF j hjJ) (norm_nonneg _) (hC0 j hjJ)
  rw [norm_mul]
  calc ‖Pf‖ * ‖∑ j ∈ range (J + 1), c j * F j‖
      ≤ Pbar * ‖∑ j ∈ range (J + 1), c j * F j‖ := mul_le_mul_of_nonneg_right hP (norm_nonneg _)
    _ ≤ Pbar * ∑ j ∈ range (J + 1), C j * Fbar j := mul_le_mul_of_nonneg_left hsum hPbar

/-- `Π* = X^{γ+1} / (2(γ+1))`. -/
def PiStar (γ X : ℝ) : ℝ := X ^ (γ + 1) / (2 * (γ + 1))

/-! ### Complex `P_{γ,J}` from analytic branches -/

/-- Limb `P_{γ,J}(k) = -(Bx Bs)/(2(γ+1)) ∑ c_j H_j(k)` with branches `Bx ≈ x^{γ+1}`, `Bs ≈ √k`. -/
def PlimbTruncC (γ p : ℝ) (J : ℕ) (Bx Bs : ℂ → ℂ) (k : ℂ) : ℂ :=
  -(Bx k * Bs k) / (2 * ((γ : ℂ) + 1)) *
    ∑ j ∈ range (J + 1), zetaC p (zLimb p k) (xLimb p k) j * Hfun γ j k

/-- Same with `H_j` replaced by its truncation after `n_t` terms (middle `k` pieces). -/
def PlimbTruncCt (γ p : ℝ) (J nt : ℕ) (Bx Bs : ℂ → ℂ) (k : ℂ) : ℂ :=
  -(Bx k * Bs k) / (2 * ((γ : ℂ) + 1)) *
    ∑ j ∈ range (J + 1), zetaC p (zLimb p k) (xLimb p k) j * Htrunc γ j nt k

/-- First-contact regular part `R(k) = -(4pz)^{γ+1}/(2(γ+1)) ∑ c_j H_j(k)` (branch `B4pz`). -/
def RfirstC (γ p : ℝ) (J : ℕ) (B4pz : ℂ → ℂ) (k : ℂ) : ℂ :=
  -(B4pz k) / (2 * ((γ : ℂ) + 1)) *
    ∑ j ∈ range (J + 1), zetaC p (zLimb p k) (xLimb p k) j * Hfun γ j k

/-- Interior `P_{γ,J}(κ) = -Bx/(2(γ+1)) ∑ c_j π G_j(κ)` with branch `Bx ≈ x^{γ+1}`. -/
def PintTruncC (γ p : ℝ) (J : ℕ) (Bx : ℂ → ℂ) (κ : ℂ) : ℂ :=
  -(Bx κ) / (2 * ((γ : ℂ) + 1)) *
    ∑ j ∈ range (J + 1), zetaC p (zInt p κ) (xInt p κ) j * ((Real.pi : ℂ) * Gfun γ j κ)

theorem differentiableAt_Hfun {γ : ℝ} (hγ : -1 < γ) (j : ℕ) {k : ℂ} (hk : 1 - k ∈ slitPlane) :
    DifferentiableAt ℂ (Hfun γ j) k := by
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hb : (0 : ℝ) < ((1 : ℂ) / 2).re := by norm_num
  have hbc : ((1 : ℂ) / 2).re < ((γ : ℂ) + 5 / 2 + (j : ℂ)).re := by
    norm_num
    linarith
  have hΦ : AnalyticAt ℂ (fun k' : ℂ => ((1 : ℂ) / 2, k')) k :=
    by fun_prop
  have hcomp : AnalyticAt ℂ (fun k' : ℂ => Complex.eulerIntegral (1 / 2) (1 / 2)
      ((γ : ℂ) + 5 / 2 + (j : ℂ)) k') k :=
    (Complex.analyticOnNhd_eulerIntegral hb hbc ((1 : ℂ) / 2, k) hk).comp hΦ
  unfold Hfun
  exact (differentiableAt_const _).mul hcomp.differentiableAt

theorem differentiableAt_Gfun (γ : ℝ) (j : ℕ) {κ : ℂ} (hκ : 1 - κ ∈ slitPlane) :
    DifferentiableAt ℂ (Gfun γ j) κ := by
  have hb : (0 : ℝ) < ((1 : ℂ) / 2).re := by norm_num
  have hbc : ((1 : ℂ) / 2).re < ((1 : ℂ)).re := by norm_num
  have hΦ : AnalyticAt ℂ (fun k' : ℂ => (-((γ : ℂ) + 1 + (j : ℂ)), k')) κ :=
    by fun_prop
  have hcomp : AnalyticAt ℂ (fun k' : ℂ => Complex.eulerIntegral (-((γ : ℂ) + 1 + (j : ℂ)))
      (1 / 2) 1 k') κ :=
    (Complex.analyticOnNhd_eulerIntegral hb hbc (-((γ : ℂ) + 1 + (j : ℂ)), κ) hκ).comp hΦ
  unfold Gfun
  exact hcomp.differentiableAt

/-- Real agreement of the first-contact factorisation `P_{γ,J} = k^{γ+3/2} R(k)`. -/
theorem RfirstC_ofReal {γ p : ℝ} (hγ : -1 < γ) (hp0 : 0 < p) (hp1 : p < 1) (J : ℕ)
    {B4pz : ℂ → ℂ} {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (hB : B4pz k = (((4 * p * zLimbReal p k) ^ (γ + 1) : ℝ) : ℂ)) :
    PlimbTrunc γ (zLimbReal p k) p J = k ^ (γ + 3 / 2) * (RfirstC γ p J B4pz k).re := by
  have hp2 : p ^ 2 ≤ 1 := by nlinarith
  have hz0 : 0 < zLimbReal p k := zLimbReal_pos hp0.le hp1 k
  have hz := zLimb_ofReal hp2 k
  have hxv := xVar_zLimbReal hp2 k
  have hx : xLimb p (k : ℂ) = ((xVar (zLimbReal p k) p : ℝ) : ℂ) := by
    rw [hxv]; unfold xLimb; rw [hz]; push_cast; ring
  have hsum : ∑ j ∈ range (J + 1), zetaC p (zLimb p (k : ℂ)) (xLimb p (k : ℂ)) j * Hfun γ j (k : ℂ)
      = ((∑ j ∈ range (J + 1), zetaCoeff (zLimbReal p k) p j * Hreal γ j k : ℝ) : ℂ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    rw [hz, hx, zetaC_ofReal, Hfun_ofReal hγ j hk1]
  have hR : RfirstC γ p J B4pz k = ((-((4 * p * zLimbReal p k) ^ (γ + 1)) / (2 * (γ + 1)) *
      ∑ j ∈ range (J + 1), zetaCoeff (zLimbReal p k) p j * Hreal γ j k : ℝ) : ℂ) := by
    unfold RfirstC
    rw [hB, hsum]
    push_cast
    ring
  have hkey : (xVar (zLimbReal p k) p) ^ (γ + 1) * Real.sqrt k
      = (4 * p * zLimbReal p k) ^ (γ + 1) * k ^ (γ + 3 / 2) := by
    have e1 : k ^ (γ + 3 / 2) = k ^ (γ + 1) * k ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add' hk0 (ne_of_gt (by linarith))]
      congr 1
      ring
    rw [hxv, Real.sqrt_eq_rpow, Real.mul_rpow (mul_nonneg (mul_nonneg (by norm_num) hp0.le) hz0.le) hk0, e1]
    ring
  rw [hR, Complex.ofReal_re]
  unfold PlimbTrunc PiLimb
  rw [kVar_zLimbReal hp0 hp1 k, hkey]
  ring

/-- Real agreement of the limb `P_{γ,J}` (middle `k` pieces, second contact outside). -/
theorem PlimbTruncC_ofReal {γ p : ℝ} (hγ : -1 < γ) (hp0 : 0 < p) (hp1 : p < 1) (J : ℕ)
    {Bx Bs : ℂ → ℂ} {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (hBx : Bx k = ((xVar (zLimbReal p k) p ^ (γ + 1) : ℝ) : ℂ))
    (hBs : Bs k = (Real.sqrt k : ℂ)) :
    PlimbTrunc γ (zLimbReal p k) p J = (PlimbTruncC γ p J Bx Bs k).re := by
  have hp2 : p ^ 2 ≤ 1 := by nlinarith
  have hz := zLimb_ofReal hp2 k
  have hxv := xVar_zLimbReal hp2 k
  have hx : xLimb p (k : ℂ) = ((xVar (zLimbReal p k) p : ℝ) : ℂ) := by
    rw [hxv]; unfold xLimb; rw [hz]; push_cast; ring
  have hsum : ∑ j ∈ range (J + 1), zetaC p (zLimb p (k : ℂ)) (xLimb p (k : ℂ)) j * Hfun γ j (k : ℂ)
      = ((∑ j ∈ range (J + 1), zetaCoeff (zLimbReal p k) p j * Hreal γ j k : ℝ) : ℂ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    rw [hz, hx, zetaC_ofReal, Hfun_ofReal hγ j hk1]
  have hPT : PlimbTruncC γ p J Bx Bs k = ((-((xVar (zLimbReal p k) p) ^ (γ + 1) * Real.sqrt k)
      / (2 * (γ + 1)) * ∑ j ∈ range (J + 1), zetaCoeff (zLimbReal p k) p j * Hreal γ j k : ℝ) : ℂ) := by
    unfold PlimbTruncC
    rw [hBx, hBs, hsum]
    push_cast
    ring
  rw [hPT, Complex.ofReal_re]
  unfold PlimbTrunc PiLimb
  rw [kVar_zLimbReal hp0 hp1 k]

/-- Real agreement of the interior `P_{γ,J}` (middle `κ` pieces, second contact inside). -/
theorem PintTruncC_ofReal {γ p : ℝ} (hγ : -1 < γ) (hp0 : 0 < p) (hp1 : p < 1) (J : ℕ)
    {Bx : ℂ → ℂ} {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hBx : Bx κ = ((xVar (zIntReal p κ) p ^ (γ + 1) : ℝ) : ℂ)) :
    PintTrunc γ (zIntReal p κ) p J = (PintTruncC γ p J Bx κ).re := by
  have hp2 : p ^ 2 ≤ 1 := by nlinarith
  have hz := zInt_ofReal hp2 κ
  have hκv := kappaVar_zIntReal hp0 hp1 hκ0
  have hxne : xVar (zIntReal p κ) p ≠ 0 := by
    intro h
    unfold kappaVar at hκv
    rw [h, div_zero] at hκv
    linarith
  have hxv : xVar (zIntReal p κ) p * κ = 4 * zIntReal p κ * p := by
    unfold kappaVar at hκv
    rw [div_eq_iff hxne] at hκv
    linear_combination -hκv
  have h2 : xVar (zIntReal p κ) p = 4 * zIntReal p κ * p / κ := by
    rw [eq_div_iff hκ0.ne']
    exact hxv
  have hxI : xInt p (κ : ℂ) = ((xVar (zIntReal p κ) p : ℝ) : ℂ) := by
    unfold xInt
    rw [hz, h2]
    push_cast
    ring
  have hsum : ∑ j ∈ range (J + 1), zetaC p (zInt p (κ : ℂ)) (xInt p (κ : ℂ)) j
        * ((Real.pi : ℂ) * Gfun γ j (κ : ℂ))
      = ((∑ j ∈ range (J + 1), zetaCoeff (zIntReal p κ) p j * (Real.pi * Greal γ j κ) : ℝ) : ℂ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    rw [hz, hxI, zetaC_ofReal, Gfun_ofReal hγ j hκ1]
  have hPT : PintTruncC γ p J Bx κ = ((-(xVar (zIntReal p κ) p ^ (γ + 1)) / (2 * (γ + 1))
      * ∑ j ∈ range (J + 1), zetaCoeff (zIntReal p κ) p j * (Real.pi * Greal γ j κ) : ℝ) : ℂ) := by
    unfold PintTruncC
    rw [hBx, hsum]
    push_cast
    ring
  rw [hPT, Complex.ofReal_re]
  unfold PintTrunc PiInt
  rw [kappaVar_zIntReal hp0 hp1 hκ0]

/-- First-contact majorant `M = (4pZ)^{γ+1}/(2(γ+1)) ∑ C_j Ĥ_j(ρ)` on `|k| = ρ < 1`. -/
theorem norm_RfirstC_le {γ p ρ Z X : ℝ} (hγ : -1 < γ) (hp : 0 < p) (hρ1 : ρ < 1) (J : ℕ)
    {B4pz : ℂ → ℂ} {k : ℂ} (hk : ‖k‖ = ρ) (hB : ‖B4pz k‖ ≤ (4 * p * Z) ^ (γ + 1))
    (hz : ‖zLimb p k‖ ≤ Z) (hx : ‖xLimb p k‖ ≤ X) :
    ‖RfirstC γ p J B4pz k‖ ≤
      (4 * p * Z) ^ (γ + 1) / (2 * (γ + 1)) *
        ∑ j ∈ range (J + 1), Cbound p Z X j * Hhat γ j ρ := by
  have hX0 : 0 ≤ X := (norm_nonneg _).trans hx
  have hk1 : ‖k‖ < 1 := by rw [hk]; exact hρ1
  have hden : ‖(2 : ℂ) * ((γ : ℂ) + 1)‖ = 2 * (γ + 1) := by
    have h : (2 : ℂ) * ((γ : ℂ) + 1) = ((2 * (γ + 1) : ℝ) : ℂ) := by push_cast; ring
    rw [h, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hP : ‖-(B4pz k) / (2 * ((γ : ℂ) + 1))‖ ≤ (4 * p * Z) ^ (γ + 1) / (2 * (γ + 1)) := by
    rw [norm_div, norm_neg, hden]
    exact div_le_div_of_nonneg_right hB (by linarith)
  have hF : ∀ j ≤ J, ‖Hfun γ j k‖ ≤ Hhat γ j ρ := by
    intro j _
    have h := norm_Hfun_le_Hhat hγ j hk1
    rw [hk] at h
    exact h
  unfold RfirstC
  exact norm_prefactor_sum_le (c := fun j => zetaC p (zLimb p k) (xLimb p k) j)
    (F := fun j => Hfun γ j k) (Fbar := fun j => Hhat γ j ρ) (C := Cbound p Z X)
    (Pbar := (4 * p * Z) ^ (γ + 1) / (2 * (γ + 1))) (Pf := -(B4pz k) / (2 * ((γ : ℂ) + 1)))
    J hP (fun j _ => norm_zetaC_le hz hx j) (fun j hj => hF j hj) (fun j _ => Cbound_nonneg hX0 j)

/-- Middle-`k` majorant `M = Π* √(k₀+ρ) ∑ C_j Ĥ_j(k₀+ρ)` for `|k| ≤ k₀ + ρ < 1`. -/
theorem norm_PlimbTruncC_le {γ p K₁ X : ℝ} (hγ : -1 < γ) (hK₁ : K₁ < 1) (J : ℕ)
    {Bx Bs : ℂ → ℂ} {k : ℂ} (hk : ‖k‖ ≤ K₁) (hBx : ‖Bx k‖ ≤ X ^ (γ + 1))
    (hBs : ‖Bs k‖ ≤ Real.sqrt K₁) {Z : ℝ} (hz : ‖zLimb p k‖ ≤ Z) (hx : ‖xLimb p k‖ ≤ X) :
    ‖PlimbTruncC γ p J Bx Bs k‖ ≤
      PiStar γ X * Real.sqrt K₁ * ∑ j ∈ range (J + 1), Cbound p Z X j * Hhat γ j K₁ := by
  have hX0 : 0 ≤ X := (norm_nonneg _).trans hx
  have hk1 : ‖k‖ < 1 := lt_of_le_of_lt hk hK₁
  have hden : ‖(2 : ℂ) * ((γ : ℂ) + 1)‖ = 2 * (γ + 1) := by
    have h : (2 : ℂ) * ((γ : ℂ) + 1) = ((2 * (γ + 1) : ℝ) : ℂ) := by push_cast; ring
    rw [h, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hP : ‖-(Bx k * Bs k) / (2 * ((γ : ℂ) + 1))‖ ≤ PiStar γ X * Real.sqrt K₁ := by
    rw [norm_div, norm_neg, norm_mul, hden]
    unfold PiStar
    rw [show (X ^ (γ + 1) / (2 * (γ + 1))) * Real.sqrt K₁ = X ^ (γ + 1) * Real.sqrt K₁ / (2 * (γ + 1))
      by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul hBx hBs (norm_nonneg _) (Real.rpow_nonneg hX0 _))
      (by linarith)
  have hF : ∀ j ≤ J, ‖Hfun γ j k‖ ≤ Hhat γ j K₁ := by
    intro j _
    exact (norm_Hfun_le_Hhat hγ j hk1).trans (Hhat_mono hγ j (norm_nonneg _) hk hK₁)
  unfold PlimbTruncC
  exact norm_prefactor_sum_le (c := fun j => zetaC p (zLimb p k) (xLimb p k) j)
    (F := fun j => Hfun γ j k) (Fbar := fun j => Hhat γ j K₁) (C := Cbound p Z X)
    (Pbar := PiStar γ X * Real.sqrt K₁) (Pf := -(Bx k * Bs k) / (2 * ((γ : ℂ) + 1)))
    J hP (fun j _ => norm_zetaC_le hz hx j) (fun j hj => hF j hj) (fun j _ => Cbound_nonneg hX0 j)

/-- Middle-`k` re-centring error `η = Π* √(k₀+ρ) ∑ C_j Ĥ_j^{>n_t}(k₀+ρ)`. -/
theorem norm_PlimbTruncC_sub_le {γ p K₁ X : ℝ} (hγ : -1 < γ) (hK₁ : K₁ < 1) (J nt : ℕ)
    {Bx Bs : ℂ → ℂ} {k : ℂ} (hk : ‖k‖ ≤ K₁) (hBx : ‖Bx k‖ ≤ X ^ (γ + 1))
    (hBs : ‖Bs k‖ ≤ Real.sqrt K₁) {Z : ℝ} (hz : ‖zLimb p k‖ ≤ Z) (hx : ‖xLimb p k‖ ≤ X) :
    ‖PlimbTruncC γ p J Bx Bs k - PlimbTruncCt γ p J nt Bx Bs k‖ ≤
      PiStar γ X * Real.sqrt K₁ * ∑ j ∈ range (J + 1), Cbound p Z X j * HhatTail γ j nt K₁ := by
  have hX0 : 0 ≤ X := (norm_nonneg _).trans hx
  have hk1 : ‖k‖ < 1 := lt_of_le_of_lt hk hK₁
  have hden : ‖(2 : ℂ) * ((γ : ℂ) + 1)‖ = 2 * (γ + 1) := by
    have h : (2 : ℂ) * ((γ : ℂ) + 1) = ((2 * (γ + 1) : ℝ) : ℂ) := by push_cast; ring
    rw [h, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hP : ‖-(Bx k * Bs k) / (2 * ((γ : ℂ) + 1))‖ ≤ PiStar γ X * Real.sqrt K₁ := by
    rw [norm_div, norm_neg, norm_mul, hden]
    unfold PiStar
    rw [show (X ^ (γ + 1) / (2 * (γ + 1))) * Real.sqrt K₁ = X ^ (γ + 1) * Real.sqrt K₁ / (2 * (γ + 1))
      by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul hBx hBs (norm_nonneg _) (Real.rpow_nonneg hX0 _))
      (by linarith)
  have hF : ∀ j ≤ J, ‖Hfun γ j k - Htrunc γ j nt k‖ ≤ HhatTail γ j nt K₁ := by
    intro j _
    exact (norm_Hfun_sub_Htrunc_le hγ j nt hk1).trans (HhatTail_mono hγ j nt (norm_nonneg _) hk hK₁)
  have heq : PlimbTruncC γ p J Bx Bs k - PlimbTruncCt γ p J nt Bx Bs k
      = (-(Bx k * Bs k) / (2 * ((γ : ℂ) + 1))) * ∑ j ∈ range (J + 1),
          zetaC p (zLimb p k) (xLimb p k) j * (Hfun γ j k - Htrunc γ j nt k) := by
    unfold PlimbTruncC PlimbTruncCt
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [heq]
  exact norm_prefactor_sum_le (c := fun j => zetaC p (zLimb p k) (xLimb p k) j)
    (F := fun j => Hfun γ j k - Htrunc γ j nt k) (Fbar := fun j => HhatTail γ j nt K₁)
    (C := Cbound p Z X) (Pbar := PiStar γ X * Real.sqrt K₁)
    (Pf := -(Bx k * Bs k) / (2 * ((γ : ℂ) + 1)))
    J hP (fun j _ => norm_zetaC_le hz hx j) (fun j hj => hF j hj) (fun j _ => Cbound_nonneg hX0 j)

/-- Middle-`κ` majorant `M = π Π* ∑ C_j` (Lemma 4(c), `|1 - κ| ≤ 1`). -/
theorem norm_PintTruncC_le {γ p X Z : ℝ} (hγ : -1 < γ) (J : ℕ) {Bx : ℂ → ℂ} {κ : ℂ}
    (hκ : ‖1 - κ‖ ≤ 1) (hBx : ‖Bx κ‖ ≤ X ^ (γ + 1)) (hz : ‖zInt p κ‖ ≤ Z)
    (hx : ‖xInt p κ‖ ≤ X) :
    ‖PintTruncC γ p J Bx κ‖ ≤ Real.pi * PiStar γ X * ∑ j ∈ range (J + 1), Cbound p Z X j := by
  have hX0 : 0 ≤ X := (norm_nonneg _).trans hx
  have hden : ‖(2 : ℂ) * ((γ : ℂ) + 1)‖ = 2 * (γ + 1) := by
    have h : (2 : ℂ) * ((γ : ℂ) + 1) = ((2 * (γ + 1) : ℝ) : ℂ) := by push_cast; ring
    rw [h, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hP : ‖-(Bx κ) / (2 * ((γ : ℂ) + 1))‖ ≤ PiStar γ X := by
    rw [norm_div, norm_neg, hden]
    unfold PiStar
    exact div_le_div_of_nonneg_right hBx (by linarith)
  have hF : ∀ j ≤ J, ‖(Real.pi : ℂ) * Gfun γ j κ‖ ≤ Real.pi := by
    intro j _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    calc Real.pi * ‖Gfun γ j κ‖ ≤ Real.pi * 1 :=
          mul_le_mul_of_nonneg_left (norm_Gfun_le_one hγ j hκ) Real.pi_pos.le
      _ = Real.pi := mul_one _
  have hmain := norm_prefactor_sum_le (c := fun j => zetaC p (zInt p κ) (xInt p κ) j)
    (F := fun j => (Real.pi : ℂ) * Gfun γ j κ) (Fbar := fun _ => Real.pi)
    (C := Cbound p Z X) (Pbar := PiStar γ X) (Pf := -(Bx κ) / (2 * ((γ : ℂ) + 1)))
    J hP (fun j _ => norm_zetaC_le hz hx j) (fun j hj => hF j hj) (fun j _ => Cbound_nonneg hX0 j)
  unfold PintTruncC
  calc _ ≤ PiStar γ X * ∑ j ∈ range (J + 1), Cbound p Z X j * Real.pi := hmain
    _ = Real.pi * PiStar γ X * ∑ j ∈ range (J + 1), Cbound p Z X j := by
      rw [← Finset.sum_mul]; ring

/-! ### Connection-formula splitting (instantiated from Track 4) -/

/-- `Â(r) = ∑ |a_n| r^n`. -/
def serHat (a : ℕ → ℝ) (r : ℝ) : ℝ := ∑' n, |a n| * r ^ n

/-- `Â^{>n₀}(r) = ∑_{n > n₀} |a_n| r^n`. -/
def serTail (a : ℕ → ℝ) (n₀ : ℕ) (r : ℝ) : ℝ := ∑' i, |a (n₀ + 1 + i)| * r ^ (n₀ + 1 + i)

/-- `∑ a_n y^n` (complex evaluation of a real power series). -/
def serEval (a : ℕ → ℝ) (y : ℂ) : ℂ := ∑' n, (a n : ℂ) * y ^ n

/-- `∑_{n ≤ n₀} a_n y^n`. -/
def serTrunc (a : ℕ → ℝ) (n₀ : ℕ) (y : ℂ) : ℂ := ∑ n ∈ range (n₀ + 1), (a n : ℂ) * y ^ n

/-- Connection-formula splitting `𝓕(1 - y) = A(y) + y^μ [B_l(y) ln y + B_c(y)]` on
`|y| ≤ r`, `Re y > 0` (DLMF 15.8.4, 15.8.10), with real power-series coefficients that are
absolutely summable at radius `r`. For `𝓕 = 𝓕_j` one has `μ = m + j`. -/
structure ConnectionSplit (F : ℂ → ℂ) (μ r : ℝ) where
  /-- Coefficients of the regular part `A`. -/
  a : ℕ → ℝ
  /-- Coefficients of the logarithmic part `B_l` (zero unless `m` is an integer). -/
  bl : ℕ → ℝ
  /-- Coefficients of the power part `B_c`. -/
  bc : ℕ → ℝ
  summable_a : Summable (fun n => |a n| * r ^ n)
  summable_bl : Summable (fun n => |bl n| * r ^ n)
  summable_bc : Summable (fun n => |bc n| * r ^ n)
  eq : ∀ y : ℂ, ‖y‖ ≤ r → 0 < y.re →
    F (1 - y) = serEval a y + y ^ (μ : ℂ) * (serEval bl y * Complex.log y + serEval bc y)

/-- Absolute summability of a real series at a smaller radius. -/
private theorem summable_mono_radius {a : ℕ → ℝ} {r ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρr : ρ ≤ r)
    (ha : Summable (fun n => |a n| * r ^ n)) : Summable (fun n => |a n| * ρ ^ n) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hρ0 n))
    (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 hρr n) (abs_nonneg _)) ha

/-- Tail of a real power series: `|A(y) - Ã_{n₀}(y)| ≤ Â^{>n₀}(r)` for `|y| ≤ r`. -/
private theorem norm_serEval_sub_trunc_le {a : ℕ → ℝ} {r : ℝ}
    (ha : Summable (fun n => |a n| * r ^ n)) {y : ℂ} (hy : ‖y‖ ≤ r) (n₀ : ℕ) :
    ‖serEval a y - serTrunc a n₀ y‖ ≤ serTail a n₀ r := by
  have hterm : ∀ n : ℕ, ‖(a n : ℂ) * y ^ n‖ ≤ |a n| * r ^ n := by
    intro n
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy n) (abs_nonneg _)
  have hs : Summable (fun n : ℕ => ‖(a n : ℂ) * y ^ n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterm ha
  have hsc : Summable (fun n : ℕ => (a n : ℂ) * y ^ n) := Summable.of_norm hs
  have hsplit : ∑ i ∈ range (n₀ + 1), (a i : ℂ) * y ^ i
      + ∑' i : ℕ, (a (i + (n₀ + 1)) : ℂ) * y ^ (i + (n₀ + 1))
      = ∑' i : ℕ, (a i : ℂ) * y ^ i := hsc.sum_add_tsum_nat_add (n₀ + 1)
  have hdiff : serEval a y - serTrunc a n₀ y
      = ∑' i : ℕ, (a (i + (n₀ + 1)) : ℂ) * y ^ (i + (n₀ + 1)) := by
    unfold serEval serTrunc
    linear_combination -hsplit
  have hs2 : Summable (fun i : ℕ => ‖(a (i + (n₀ + 1)) : ℂ) * y ^ (i + (n₀ + 1))‖) :=
    (summable_nat_add_iff (n₀ + 1)).2 hs
  have hsR : Summable (fun i : ℕ => |a (i + (n₀ + 1))| * r ^ (i + (n₀ + 1))) :=
    (summable_nat_add_iff (n₀ + 1)).2 ha
  have htail : serTail a n₀ r = ∑' i : ℕ, |a (i + (n₀ + 1))| * r ^ (i + (n₀ + 1)) := by
    unfold serTail
    exact tsum_congr (fun i => by rw [Nat.add_comm (n₀ + 1) i])
  rw [hdiff, htail]
  exact (norm_tsum_le_tsum_norm hs2).trans (hs2.tsum_le_tsum (fun i => hterm (i + (n₀ + 1))) hsR)

namespace ConnectionSplit

variable {F : ℂ → ℂ} {μ r : ℝ}

/-- Truncation `Ã + y^μ (B̃_l ln y + B̃_c)` after `n₀` terms. -/
def trunc (S : ConnectionSplit F μ r) (n₀ : ℕ) (y : ℂ) : ℂ :=
  serTrunc S.a n₀ y + y ^ (μ : ℂ) * (serTrunc S.bl n₀ y * Complex.log y + serTrunc S.bc n₀ y)

/-- The bracket of Eq. `eq:Eneta`:
`|𝓕(1-y) - 𝓕̃(y)| ≤ Â^{>n₀}(r) + r^μ (Λ B̂_l^{>n₀}(r) + B̂_c^{>n₀}(r))`. -/
theorem norm_sub_trunc_le (S : ConnectionSplit F μ r) (n₀ : ℕ) (hμ : 0 ≤ μ) {y : ℂ}
    (hy : ‖y‖ ≤ r) (hre : 0 < y.re) {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : ‖Complex.log y‖ ≤ Λ) :
    ‖F (1 - y) - S.trunc n₀ y‖ ≤
      serTail S.a n₀ r + r ^ μ * (Λ * serTail S.bl n₀ r + serTail S.bc n₀ r) := by
  have hA := norm_serEval_sub_trunc_le S.summable_a hy n₀
  have hBl := norm_serEval_sub_trunc_le S.summable_bl hy n₀
  have hBc := norm_serEval_sub_trunc_le S.summable_bc hy n₀
  have hdecomp : F (1 - y) - S.trunc n₀ y
      = (serEval S.a y - serTrunc S.a n₀ y)
        + y ^ (μ : ℂ) * ((serEval S.bl y - serTrunc S.bl n₀ y) * Complex.log y
          + (serEval S.bc y - serTrunc S.bc n₀ y)) := by
    rw [S.eq y hy hre]
    unfold trunc
    ring
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hy
  have hpow : ‖y ^ (μ : ℂ)‖ ≤ r ^ μ := by
    rw [Complex.norm_cpow_real]
    exact Real.rpow_le_rpow (norm_nonneg _) hy hμ
  have hTl : 0 ≤ serTail S.bl n₀ r := (norm_nonneg _).trans hBl
  have hX : ‖(serEval S.bl y - serTrunc S.bl n₀ y) * Complex.log y
      + (serEval S.bc y - serTrunc S.bc n₀ y)‖ ≤ serTail S.bl n₀ r * Λ + serTail S.bc n₀ r := by
    refine (norm_add_le _ _).trans (add_le_add ?_ hBc)
    rw [norm_mul]
    exact mul_le_mul hBl hΛ (norm_nonneg _) hTl
  have hB : ‖y ^ (μ : ℂ) * ((serEval S.bl y - serTrunc S.bl n₀ y) * Complex.log y
      + (serEval S.bc y - serTrunc S.bc n₀ y))‖
      ≤ r ^ μ * (serTail S.bl n₀ r * Λ + serTail S.bc n₀ r) := by
    rw [norm_mul]
    exact mul_le_mul hpow hX (norm_nonneg _) (Real.rpow_nonneg hr0 μ)
  rw [hdecomp]
  calc _ ≤ ‖serEval S.a y - serTrunc S.a n₀ y‖
          + ‖y ^ (μ : ℂ) * ((serEval S.bl y - serTrunc S.bl n₀ y) * Complex.log y
          + (serEval S.bc y - serTrunc S.bc n₀ y))‖ := norm_add_le _ _
    _ ≤ serTail S.a n₀ r + r ^ μ * (serTail S.bl n₀ r * Λ + serTail S.bc n₀ r) :=
        add_le_add hA hB
    _ = serTail S.a n₀ r + r ^ μ * (Λ * serTail S.bl n₀ r + serTail S.bc n₀ r) := by ring

/-- `|A(y)| ≤ Â(r)`, `|B_l(y)| ≤ B̂_l(r)`, `|B_c(y)| ≤ B̂_c(r)` on `|y| ≤ r`. -/
theorem norm_serEval_le {a : ℕ → ℝ} (ha : Summable (fun n => |a n| * r ^ n)) {y : ℂ}
    (hy : ‖y‖ ≤ r) : ‖serEval a y‖ ≤ serHat a r := by
  have hterm : ∀ n : ℕ, ‖(a n : ℂ) * y ^ n‖ ≤ |a n| * r ^ n := by
    intro n
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy n) (abs_nonneg _)
  have hs : Summable (fun n : ℕ => ‖(a n : ℂ) * y ^ n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterm ha
  unfold serEval serHat
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hterm ha)

/-- A real power series absolutely summable at radius `r` is holomorphic on `|y| < r` and
continuous on `|y| ≤ r`. -/
theorem diffContOnCl_serEval {a : ℕ → ℝ} (ha : Summable (fun n => |a n| * r ^ n)) :
    DiffContOnCl ℂ (serEval a) (ball 0 r) := by
  have hbound : ∀ n : ℕ, ∀ y ∈ closedBall (0 : ℂ) r,
      ‖(a n : ℂ) * y ^ n‖ ≤ |a n| * r ^ n := by
    intro n y hy
    have hy' : ‖y‖ ≤ r := by simpa using hy
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy' n) (abs_nonneg _)
  refine DiffContOnCl.mk ?_ ?_
  · unfold serEval
    refine differentiableOn_tsum_of_summable_norm
      (F := fun n (y : ℂ) => (a n : ℂ) * y ^ n) (u := fun n => |a n| * r ^ n) ha ?_ isOpen_ball ?_
    · intro n
      fun_prop
    · intro n y hy
      exact hbound n y (ball_subset_closedBall hy)
  · unfold serEval
    refine continuousOn_tsum
      (f := fun n (y : ℂ) => (a n : ℂ) * y ^ n) (u := fun n => |a n| * r ^ n) (s := closure (ball 0 r))
      ?_ ha ?_
    · intro n
      fun_prop
    · intro n y hy
      exact hbound n y (closure_ball_subset_closedBall hy)

end ConnectionSplit

/-- Second-contact parts `R = Π ∑ c_j A_j`, `S_L = Π ∑ c_j u^j B_{l,j}`,
`S_C = Π ∑ c_j u^j B_{c,j}` assembled from splittings `S j` of `𝓕_j`. -/
def splitR {m r : ℝ} {Fj : ℕ → ℂ → ℂ} (S : ∀ j : ℕ, ConnectionSplit (Fj j) (m + j) r)
    (Pf : ℂ → ℂ) (c : ℕ → ℂ → ℂ) (J : ℕ) (u : ℂ) : ℂ :=
  Pf u * ∑ j ∈ range (J + 1), c j u * serEval (S j).a u

/-- See `splitR`. -/
def splitL {m r : ℝ} {Fj : ℕ → ℂ → ℂ} (S : ∀ j : ℕ, ConnectionSplit (Fj j) (m + j) r)
    (Pf : ℂ → ℂ) (c : ℕ → ℂ → ℂ) (J : ℕ) (u : ℂ) : ℂ :=
  Pf u * ∑ j ∈ range (J + 1), c j u * (u ^ j * serEval (S j).bl u)

/-- See `splitR`. -/
def splitC {m r : ℝ} {Fj : ℕ → ℂ → ℂ} (S : ∀ j : ℕ, ConnectionSplit (Fj j) (m + j) r)
    (Pf : ℂ → ℂ) (c : ℕ → ℂ → ℂ) (J : ℕ) (u : ℂ) : ℂ :=
  Pf u * ∑ j ∈ range (J + 1), c j u * (u ^ j * serEval (S j).bc u)

/-- `Π ∑ c_j 𝓕_j(1-u) = R + u^m (S_L ln u + S_C)` on `|u| ≤ r`, `Re u > 0`. -/
theorem sum_eq_split {m r : ℝ} {Fj : ℕ → ℂ → ℂ} (S : ∀ j : ℕ, ConnectionSplit (Fj j) (m + j) r)
    (Pf : ℂ → ℂ) (c : ℕ → ℂ → ℂ) (J : ℕ) {u : ℂ} (hu : ‖u‖ ≤ r) (hre : 0 < u.re) :
    Pf u * ∑ j ∈ range (J + 1), c j u * Fj j (1 - u) =
      splitR S Pf c J u +
        u ^ (m : ℂ) * (splitL S Pf c J u * Complex.log u + splitC S Pf c J u) := by
  have hu0 : u ≠ 0 := by
    intro h
    rw [h] at hre
    simp at hre
  have hpow : ∀ j : ℕ, u ^ ((m + (j : ℝ) : ℝ) : ℂ) = u ^ (m : ℂ) * u ^ j := by
    intro j
    rw [show ((m + (j : ℝ) : ℝ) : ℂ) = (m : ℂ) + ((j : ℕ) : ℂ) by push_cast; ring]
    rw [Complex.cpow_add _ _ hu0, Complex.cpow_natCast]
  have hterm : ∀ j ∈ range (J + 1), c j u * Fj j (1 - u)
      = c j u * serEval (S j).a u + u ^ (m : ℂ) *
        (c j u * (u ^ j * serEval (S j).bl u) * Complex.log u
          + c j u * (u ^ j * serEval (S j).bc u)) := by
    intro j _
    rw [(S j).eq u hu hre, hpow j]
    ring
  have e1 : ∑ j ∈ range (J + 1), c j u * Fj j (1 - u)
      = (∑ j ∈ range (J + 1), c j u * serEval (S j).a u)
        + u ^ (m : ℂ) * ((∑ j ∈ range (J + 1), c j u * (u ^ j * serEval (S j).bl u))
          * Complex.log u + ∑ j ∈ range (J + 1), c j u * (u ^ j * serEval (S j).bc u)) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_add_distrib, ← Finset.sum_mul]
  unfold splitR splitL splitC
  rw [e1]
  ring

/-- Second-contact majorants `M_R = Π† ∑ C_j Â_j(ρ)`, `M_L = Π† ∑ C_j ρ^j B̂_{l,j}(ρ)`,
`M_C = Π† ∑ C_j ρ^j B̂_{c,j}(ρ)` on `|u| = ρ ≤ r`. -/
theorem norm_split_le {m r ρ Pdag : ℝ} {Fj : ℕ → ℂ → ℂ}
    (S : ∀ j : ℕ, ConnectionSplit (Fj j) (m + j) r) (Pf : ℂ → ℂ) (c : ℕ → ℂ → ℂ) (J : ℕ)
    {C : ℕ → ℝ} (hC0 : ∀ j, 0 ≤ C j) (hρ0 : 0 ≤ ρ) (hρr : ρ ≤ r) {u : ℂ} (hu : ‖u‖ = ρ)
    (hP : ‖Pf u‖ ≤ Pdag) (hc : ∀ j ≤ J, ‖c j u‖ ≤ C j) :
    ‖splitR S Pf c J u‖ ≤ Pdag * ∑ j ∈ range (J + 1), C j * serHat (S j).a ρ ∧
    ‖splitL S Pf c J u‖ ≤ Pdag * ∑ j ∈ range (J + 1), C j * (ρ ^ j * serHat (S j).bl ρ) ∧
    ‖splitC S Pf c J u‖ ≤ Pdag * ∑ j ∈ range (J + 1), C j * (ρ ^ j * serHat (S j).bc ρ) := by
  have hρr' : ρ ≤ r := hρr
  have hnorm : ‖u‖ ≤ ρ := hu.le
  have hsumA : ∀ j : ℕ, Summable (fun n => |(S j).a n| * ρ ^ n) :=
    fun j => summable_mono_radius hρ0 hρr' (S j).summable_a
  have hsumL : ∀ j : ℕ, Summable (fun n => |(S j).bl n| * ρ ^ n) :=
    fun j => summable_mono_radius hρ0 hρr' (S j).summable_bl
  have hsumC : ∀ j : ℕ, Summable (fun n => |(S j).bc n| * ρ ^ n) :=
    fun j => summable_mono_radius hρ0 hρr' (S j).summable_bc
  refine ⟨?_, ?_, ?_⟩
  · unfold splitR
    exact norm_prefactor_sum_le (c := fun j => c j u) (F := fun j => serEval (S j).a u)
      (Fbar := fun j => serHat (S j).a ρ) (C := C) (Pbar := Pdag) J hP hc
      (fun j _ => ConnectionSplit.norm_serEval_le (r := ρ) (hsumA j) hnorm) (fun j _ => hC0 j)
  · unfold splitL
    exact norm_prefactor_sum_le (c := fun j => c j u)
      (F := fun j => u ^ j * serEval (S j).bl u)
      (Fbar := fun j => ρ ^ j * serHat (S j).bl ρ) (C := C) (Pbar := Pdag) J hP hc
      (fun j _ => by
        rw [norm_mul, norm_pow, hu]
        exact mul_le_mul_of_nonneg_left (ConnectionSplit.norm_serEval_le (r := ρ) (hsumL j) hnorm)
          (pow_nonneg hρ0 j)) (fun j _ => hC0 j)
  · unfold splitC
    exact norm_prefactor_sum_le (c := fun j => c j u)
      (F := fun j => u ^ j * serEval (S j).bc u)
      (Fbar := fun j => ρ ^ j * serHat (S j).bc ρ) (C := C) (Pbar := Pdag) J hP hc
      (fun j _ => by
        rw [norm_mul, norm_pow, hu]
        exact mul_le_mul_of_nonneg_left (ConnectionSplit.norm_serEval_le (r := ρ) (hsumC j) hnorm)
          (pow_nonneg hρ0 j)) (fun j _ => hC0 j)

/-! ### Theorem 1 -/

/-- Theorem 1, final combination: `|P_γ - P̂_γ| ≤ E^{(j)}_γ + E^{(n)}_γ`. -/
theorem contact_total {P PJ Phat Ej En : ℝ} (hj : |P - PJ| ≤ Ej) (hn : |PJ - Phat| ≤ En) :
    |P - Phat| ≤ Ej + En :=
  (abs_sub_le P PJ Phat).trans (add_le_add hj hn)

/-- **Theorem 1, first-contact piece** (`u = k ∈ [0, w]`, Eq. `eq:ca`). -/
theorem thm_contact_first {γ p zm zp kbar w ρ M : ℝ} {J N NB : ℕ} {R : ℂ → ℂ}
    {ftil : ℕ → ℂ} (hγ : -1 < γ) (hp : 0 < p) (hp1 : p < 1 / 2) {k : ℝ}
    (hrep : P_alpha (2 * γ) (zLimbReal p k) p = PlimbSeries γ (zLimbReal p k) p)
    (hzm : p < zm) (hzm_le : zm ≤ zLimbReal p k) (hz_le : zLimbReal p k ≤ zp)
    (hkbar : k ≤ kbar) (hkbar1 : kbar ≤ 1)
    (hw0 : 0 ≤ w) (hwρ : w < ρ) (hR : DiffContOnCl ℂ R (ball 0 ρ))
    (hM : ∀ u ∈ sphere (0 : ℂ) ρ, ‖R u‖ ≤ M) (hcoef : ∀ n ≤ NB, taylorCoeff R n = ftil n)
    (hN : N ≤ NB) (hk0 : 0 ≤ k) (hkw : k ≤ w)
    (hRk : PlimbTrunc γ (zLimbReal p k) p J = k ^ (γ + 3 / 2) * (R k).re) :
    |P_alpha (2 * γ) (zLimbReal p k) p - k ^ (γ + 3 / 2) * (polyEval ftil N k).re| ≤
      EjLimb γ (xVar zm p) (zp ^ 2 - p ^ 2) kbar J +
        w ^ (γ + 3 / 2) * cauchyBound ftil N NB w ρ M 0 := by
  have hp2 : p < 1 := by linarith
  have hkz : kVar (zLimbReal p k) p = k := kVar_zLimbReal hp hp2 k
  have hz1 : zLimbReal p k ≤ 1 + p := zLimbReal_le_one_add hp.le hp2 hk0
  have hJ := jRem_limb J hγ hp hzm hzm_le hz_le hz1 (by rw [hkz]; exact hkbar) hkbar1
  have hF := firstContactShape_bound (g := fun x : ℝ => PlimbTrunc γ (zLimbReal p x) p J)
    (R := R) (ftil := ftil) (m := γ + 3 / 2) (ρ := ρ) (w := w) (M := M) (N := N) (NB := NB)
    (by linarith) hw0 hwρ hR hM hcoef hN hk0 hkw hRk
  rw [hrep]
  exact (abs_sub_le _ (PlimbTrunc γ (zLimbReal p k) p J) _).trans (add_le_add hJ hF)

/-- **Theorem 1, middle piece in `k`** (centre `k₀`, `u = k - k₀`). -/
theorem thm_contact_middleK {γ p zm zp kbar k₀ w ρ M η' : ℝ} {J N NB : ℕ} {F : ℂ → ℂ}
    {ftil e : ℕ → ℂ} (hγ : -1 < γ) (hp : 0 < p) (hp1 : p < 1 / 2) {u : ℝ}
    (hrep : P_alpha (2 * γ) (zLimbReal p (k₀ + u)) p = PlimbSeries γ (zLimbReal p (k₀ + u)) p)
    (hzm : p < zm) (hzm_le : zm ≤ zLimbReal p (k₀ + u)) (hz_le : zLimbReal p (k₀ + u) ≤ zp)
    (hk0 : 0 ≤ k₀ + u) (hkbar : k₀ + u ≤ kbar) (hkbar1 : kbar ≤ 1)
    (hw0 : 0 ≤ w) (hwρ : w < ρ) (hF : DiffContOnCl ℂ F (ball 0 ρ))
    (hM : ∀ v ∈ sphere (0 : ℂ) ρ, ‖F v‖ ≤ M) (hsplit : ∀ n ≤ NB, taylorCoeff F n = ftil n + e n)
    (he : ∑ n ∈ range (NB + 1), ‖e n‖ * w ^ n ≤ η') (hN : N ≤ NB) (hu : |u| ≤ w)
    (hFu : PlimbTrunc γ (zLimbReal p (k₀ + u)) p J = (F u).re) :
    |P_alpha (2 * γ) (zLimbReal p (k₀ + u)) p - (polyEval ftil N u).re| ≤
      EjLimb γ (xVar zm p) (zp ^ 2 - p ^ 2) kbar J + cauchyBound ftil N NB w ρ M η' := by
  have hp2 : p < 1 := by linarith
  have hkz : kVar (zLimbReal p (k₀ + u)) p = k₀ + u := kVar_zLimbReal hp hp2 (k₀ + u)
  have hz1 : zLimbReal p (k₀ + u) ≤ 1 + p := zLimbReal_le_one_add hp.le hp2 hk0
  have hJ := jRem_limb J hγ hp hzm hzm_le hz_le hz1 (by rw [hkz]; exact hkbar) hkbar1
  have hA : |PlimbTrunc γ (zLimbReal p (k₀ + u)) p J - (polyEval ftil N u).re|
      ≤ cauchyBound ftil N NB w ρ M η' :=
    analyticPiece_bound (g := fun x : ℝ => PlimbTrunc γ (zLimbReal p (k₀ + x)) p J)
      hw0 hwρ hF hM hsplit he hN hu hFu
  rw [hrep]
  exact (abs_sub_le _ (PlimbTrunc γ (zLimbReal p (k₀ + u)) p J) _).trans (add_le_add hJ hA)

/-- **Theorem 1, middle piece in `κ`** (centre `κ₀`, `u = κ - κ₀`). -/
theorem thm_contact_middleKappa {γ p zm zp κ₀ w ρ M η' : ℝ} {J N NB : ℕ} {F : ℂ → ℂ}
    {ftil e : ℕ → ℂ} (hγ : -1 < γ) (hp : 0 < p) (hp1 : p < 1 / 2) {u : ℝ}
    (hrep : P_alpha (2 * γ) (zIntReal p (κ₀ + u)) p = PintSeries γ (zIntReal p (κ₀ + u)) p)
    (hzm : p < zm) (hzm_le : zm ≤ zIntReal p (κ₀ + u)) (hz_le : zIntReal p (κ₀ + u) ≤ zp)
    (hκ0 : 0 < κ₀ + u) (hκ1 : κ₀ + u ≤ 1)
    (hw0 : 0 ≤ w) (hwρ : w < ρ) (hF : DiffContOnCl ℂ F (ball 0 ρ))
    (hM : ∀ v ∈ sphere (0 : ℂ) ρ, ‖F v‖ ≤ M) (hsplit : ∀ n ≤ NB, taylorCoeff F n = ftil n + e n)
    (he : ∑ n ∈ range (NB + 1), ‖e n‖ * w ^ n ≤ η') (hN : N ≤ NB) (hu : |u| ≤ w)
    (hFu : PintTrunc γ (zIntReal p (κ₀ + u)) p J = (F u).re) :
    |P_alpha (2 * γ) (zIntReal p (κ₀ + u)) p - (polyEval ftil N u).re| ≤
      EjInt γ (xVar zm p) (zp ^ 2 - p ^ 2) J + cauchyBound ftil N NB w ρ M η' := by
  have hp2 : p < 1 := by linarith
  have hκz : kappaVar (zIntReal p (κ₀ + u)) p = κ₀ + u := kappaVar_zIntReal hp hp2 hκ0
  have hz1 : zIntReal p (κ₀ + u) ≤ 1 + p := (zIntReal_lt_one_add hp hp2 hκ0).le
  have hJ := jRem_int J hγ hp hzm hzm_le hz_le hz1 (by rw [hκz]; exact hκ1)
  have hA : |PintTrunc γ (zIntReal p (κ₀ + u)) p J - (polyEval ftil N u).re|
      ≤ cauchyBound ftil N NB w ρ M η' :=
    analyticPiece_bound (g := fun x : ℝ => PintTrunc γ (zIntReal p (κ₀ + x)) p J)
      hw0 hwρ hF hM hsplit he hN hu hFu
  rw [hrep]
  exact (abs_sub_le _ (PintTrunc γ (zIntReal p (κ₀ + u)) p J) _).trans (add_le_add hJ hA)

/-- **Theorem 1, second contact outside** (`u = y = 1 - k ∈ (0, w]`, Eq. `eq:cb`). -/
theorem thm_contact_secondExt {γ p zm zp w ρ MR ML MC : ℝ} {J NR NL NC NB : ℕ}
    {R SL SC : ℂ → ℂ} {fR fL fC : ℕ → ℂ} (hγ : -1 < γ) (hp : 0 < p) (hp1 : p < 1 / 2) {y : ℝ}
    (hrep : P_alpha (2 * γ) (zLimbReal p (1 - y)) p = PlimbSeries γ (zLimbReal p (1 - y)) p)
    (hzm : p < zm) (hzm_le : zm ≤ zLimbReal p (1 - y)) (hz_le : zLimbReal p (1 - y) ≤ zp)
    (hw0 : 0 < w) (hw1 : w < 1) (hwρ : w < ρ) (hR : DiffContOnCl ℂ R (ball 0 ρ))
    (hL : DiffContOnCl ℂ SL (ball 0 ρ)) (hC : DiffContOnCl ℂ SC (ball 0 ρ))
    (hMR : ∀ u ∈ sphere (0 : ℂ) ρ, ‖R u‖ ≤ MR) (hML : ∀ u ∈ sphere (0 : ℂ) ρ, ‖SL u‖ ≤ ML)
    (hMC : ∀ u ∈ sphere (0 : ℂ) ρ, ‖SC u‖ ≤ MC) (hcR : ∀ n ≤ NB, taylorCoeff R n = fR n)
    (hcL : ∀ n ≤ NB, taylorCoeff SL n = fL n) (hcC : ∀ n ≤ NB, taylorCoeff SC n = fC n)
    (hNR : NR ≤ NB) (hNL : NL ≤ NB) (hNC : NC ≤ NB) (hy0 : 0 < y) (hyw : y ≤ w)
    (hsplit : PlimbTrunc γ (zLimbReal p (1 - y)) p J =
      (R y).re + y ^ (γ + 3 / 2) * ((SL y).re * Real.log y + (SC y).re)) :
    |P_alpha (2 * γ) (zLimbReal p (1 - y)) p - ((polyEval fR NR y).re +
        y ^ (γ + 3 / 2) * ((polyEval fL NL y).re * Real.log y + (polyEval fC NC y).re))| ≤
      EjLimb γ (xVar zm p) (zp ^ 2 - p ^ 2) 1 J +
        (cauchyBound fR NR NB w ρ MR 0 + Lstar (γ + 3 / 2) w * cauchyBound fL NL NB w ρ ML 0 +
          w ^ (γ + 3 / 2) * cauchyBound fC NC NB w ρ MC 0) := by
  have hp2 : p < 1 := by linarith
  have hy1 : y < 1 := lt_of_le_of_lt hyw hw1
  have hk0 : 0 ≤ 1 - y := by linarith
  have hkz : kVar (zLimbReal p (1 - y)) p = 1 - y := kVar_zLimbReal hp hp2 (1 - y)
  have hz1 : zLimbReal p (1 - y) ≤ 1 + p := zLimbReal_le_one_add hp.le hp2 hk0
  have hJ := jRem_limb J hγ hp hzm hzm_le hz_le hz1 (kbar := 1) (by rw [hkz]; linarith)
    (le_refl 1)
  have hS : |PlimbTrunc γ (zLimbReal p (1 - y)) p J -
      ((polyEval fR NR y).re + y ^ (γ + 3 / 2) *
        ((polyEval fL NL y).re * Real.log y + (polyEval fC NC y).re))|
      ≤ cauchyBound fR NR NB w ρ MR 0 + Lstar (γ + 3 / 2) w * cauchyBound fL NL NB w ρ ML 0 +
        w ^ (γ + 3 / 2) * cauchyBound fC NC NB w ρ MC 0 :=
    secondContactShape_bound (g := fun x : ℝ => PlimbTrunc γ (zLimbReal p (1 - x)) p J)
      (m := γ + 3 / 2) (ρ := ρ) (w := w) (MR := MR) (ML := ML) (MC := MC) (NR := NR) (NL := NL)
      (NC := NC) (NB := NB) (by linarith) hw0 hw1 hwρ hR hL hC hMR hML hMC hcR hcL hcC hNR hNL hNC
      hy0 hyw hsplit
  rw [hrep]
  exact (abs_sub_le _ (PlimbTrunc γ (zLimbReal p (1 - y)) p J) _).trans (add_le_add hJ hS)

/-- **Theorem 1, second contact inside** (`u = y' = 1 - κ ∈ (0, w]`, Eq. `eq:cc`). -/
theorem thm_contact_secondInt {γ p zm zp w ρ MR ML MC : ℝ} {J NR NL NC NB : ℕ}
    {R SL SC : ℂ → ℂ} {fR fL fC : ℕ → ℂ} (hγ : -1 < γ) (hp : 0 < p) (hp1 : p < 1 / 2) {y : ℝ}
    (hrep : P_alpha (2 * γ) (zIntReal p (1 - y)) p = PintSeries γ (zIntReal p (1 - y)) p)
    (hzm : p < zm) (hzm_le : zm ≤ zIntReal p (1 - y)) (hz_le : zIntReal p (1 - y) ≤ zp)
    (hw0 : 0 < w) (hw1 : w < 1) (hwρ : w < ρ) (hR : DiffContOnCl ℂ R (ball 0 ρ))
    (hL : DiffContOnCl ℂ SL (ball 0 ρ)) (hC : DiffContOnCl ℂ SC (ball 0 ρ))
    (hMR : ∀ u ∈ sphere (0 : ℂ) ρ, ‖R u‖ ≤ MR) (hML : ∀ u ∈ sphere (0 : ℂ) ρ, ‖SL u‖ ≤ ML)
    (hMC : ∀ u ∈ sphere (0 : ℂ) ρ, ‖SC u‖ ≤ MC) (hcR : ∀ n ≤ NB, taylorCoeff R n = fR n)
    (hcL : ∀ n ≤ NB, taylorCoeff SL n = fL n) (hcC : ∀ n ≤ NB, taylorCoeff SC n = fC n)
    (hNR : NR ≤ NB) (hNL : NL ≤ NB) (hNC : NC ≤ NB) (hy0 : 0 < y) (hyw : y ≤ w)
    (hsplit : PintTrunc γ (zIntReal p (1 - y)) p J =
      (R y).re + y ^ (γ + 3 / 2) * ((SL y).re * Real.log y + (SC y).re)) :
    |P_alpha (2 * γ) (zIntReal p (1 - y)) p - ((polyEval fR NR y).re +
        y ^ (γ + 3 / 2) * ((polyEval fL NL y).re * Real.log y + (polyEval fC NC y).re))| ≤
      EjInt γ (xVar zm p) (zp ^ 2 - p ^ 2) J +
        (cauchyBound fR NR NB w ρ MR 0 + Lstar (γ + 3 / 2) w * cauchyBound fL NL NB w ρ ML 0 +
          w ^ (γ + 3 / 2) * cauchyBound fC NC NB w ρ MC 0) := by
  have hp2 : p < 1 := by linarith
  have hy1 : y < 1 := lt_of_le_of_lt hyw hw1
  have hκ0 : 0 < 1 - y := by linarith
  have hκz : kappaVar (zIntReal p (1 - y)) p = 1 - y := kappaVar_zIntReal hp hp2 hκ0
  have hz1 : zIntReal p (1 - y) ≤ 1 + p := (zIntReal_lt_one_add hp hp2 hκ0).le
  have hJ := jRem_int J hγ hp hzm hzm_le hz_le hz1 (by rw [hκz]; linarith)
  have hS : |PintTrunc γ (zIntReal p (1 - y)) p J -
      ((polyEval fR NR y).re + y ^ (γ + 3 / 2) *
        ((polyEval fL NL y).re * Real.log y + (polyEval fC NC y).re))|
      ≤ cauchyBound fR NR NB w ρ MR 0 + Lstar (γ + 3 / 2) w * cauchyBound fL NL NB w ρ ML 0 +
        w ^ (γ + 3 / 2) * cauchyBound fC NC NB w ρ MC 0 :=
    secondContactShape_bound (g := fun x : ℝ => PintTrunc γ (zIntReal p (1 - x)) p J)
      (m := γ + 3 / 2) (ρ := ρ) (w := w) (MR := MR) (ML := ML) (MC := MC) (NR := NR) (NL := NL)
      (NC := NC) (NB := NB) (by linarith) hw0 hw1 hwρ hR hL hC hMR hML hMC hcR hcL hcC hNR hNL hNC
      hy0 hyw hsplit
  rw [hrep]
  exact (abs_sub_le _ (PintTrunc γ (zIntReal p (1 - y)) p J) _).trans (add_le_add hJ hS)

/-- **Theorem 1, flux bound.** If `|P_{α_i} - P̂_i| ≤ E_i` for every exponent, the normalised
flux error is at most `∑ |c_i| E_i / (2π ∑ c_i / (α_i + 2))`. -/
theorem thm_contact_flux {ι : Type*} (s : Finset ι) (c α : ι → ℝ) (z p : ℝ) (Phat E : ι → ℝ)
    (hF : 0 < unoccultedFlux s c α) (hP : ∀ i ∈ s, |P_alpha (α i) z p - Phat i| ≤ E i) :
    |transitFlux s c α z p - (1 - (unoccultedFlux s c α)⁻¹ * ∑ i ∈ s, c i * Phat i)| ≤
      (∑ i ∈ s, |c i| * E i) / (2 * Real.pi * ∑ i ∈ s, c i / (α i + 2)) := by
  have hdiff : transitFlux s c α z p - (1 - (unoccultedFlux s c α)⁻¹ * ∑ i ∈ s, c i * Phat i)
      = -((unoccultedFlux s c α)⁻¹ * ∑ i ∈ s, c i * (P_alpha (α i) z p - Phat i)) := by
    unfold transitFlux
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hS : |∑ i ∈ s, c i * (P_alpha (α i) z p - Phat i)| ≤ ∑ i ∈ s, |c i| * E i :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hP i hi) (abs_nonneg _))
  have hFeq : 2 * Real.pi * ∑ i ∈ s, c i / (α i + 2) = unoccultedFlux s c α := rfl
  rw [hdiff, abs_neg, abs_mul, abs_of_pos (inv_pos.2 hF), hFeq, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hS (inv_nonneg.2 hF.le)

end Pizzetti.Contact
