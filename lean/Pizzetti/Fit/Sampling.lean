import Mathlib

/-!
# Importance sampling with fixed proposals: unbiasedness identities (item 13)

Fit paper `/astro/papers/pizzetti_fit/paper.tex`:
* Sect. 5.1 (`sec:profile`), lines 664-672: weights `ϖ = p(θ|y)/g(θ)` for a proposal `g`;
* Sect. 5.2 (`sec:strata`), lines 748-760: "The mean of the unnormalised weights on one side
  estimates the integral of the posterior density over that side, and the sum of the two integrals
  gives the total";
* App. C (`app:sampler`), lines 1197-1201: defensive mixture (Hesterberg 1995) combined by the
  balance heuristic (Veach 1995, deterministic-mixture weights `n_t/N`);
* Sect. 7, lines 1041-1042: the evidence as the mean of the unnormalised weights.
Code: `_sampling.py:93-105` (`log_mean_weight`: "Over a deterministic mixture of proposals, q is
the mixture"), `:368-440` (`pmc_refine`: defensive component, deterministic-mixture weights
`n_t / N`), `:551-556` (`profile_is`, `defensive=0.1`).

The statements are integral identities for a fixed proposal (expectations under the proposal law
`μ.withDensity g`), as the brief requests; no i.i.d. sampling layer. The target `f` is an
unnormalised density (real, as `p(θ|y)·Z`), the test function `h` arbitrary.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace Pizzetti.Fit

variable {α : Type*} [MeasurableSpace α]

/-- Unbiasedness of the raw importance weights (lines 664-672): if the proposal density `g` is
positive wherever the target `f` is nonzero, then `E_g[(f/g) h] = ∫ f h dμ`. No integrability is
needed (both sides are the integral of the same function a.e.).
Proof plan: `integral_withDensity_eq_integral_smul hg`, then `integral_congr_ae`/`congr` pointwise:
if `g x = 0` then `f x = 0` (support hypothesis), both sides `0`; otherwise
`g x • (f x / g x * h x) = f x * h x` (`NNReal.smul_def`, `field_simp`). -/
theorem integral_is_weight (μ : Measure α) {g : α → ℝ≥0} (hg : Measurable g) (f h : α → ℝ)
    (hsupp : ∀ x, f x ≠ 0 → 0 < g x) :
    ∫ x, f x / g x * h x ∂(μ.withDensity fun x => (g x : ℝ≥0∞)) = ∫ x, f x * h x ∂μ := by
  rw [integral_withDensity_eq_integral_smul hg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [NNReal.smul_def, smul_eq_mul]
  by_cases hfx : f x = 0
  · simp [hfx]
  · have hgx : (0 : ℝ) < (g x : ℝ) := NNReal.coe_pos.2 (hsupp x hfx)
    field_simp

/-- The evidence (lines 1041-1042, 748-750): the mean of the unnormalised weights is unbiased for
the integral of the unnormalised posterior. Proof plan: `integral_is_weight` with `h = 1`. -/
theorem integral_is_weight_one (μ : Measure α) {g : α → ℝ≥0} (hg : Measurable g) (f : α → ℝ)
    (hsupp : ∀ x, f x ≠ 0 → 0 < g x) :
    ∫ x, f x / g x ∂(μ.withDensity fun x => (g x : ℝ≥0∞)) = ∫ x, f x ∂μ := by
  have := integral_is_weight μ hg f (fun _ => 1) hsupp
  simpa using this

/-- The deterministic mixture with `n_j` draws from proposal `g_j`, `N = ∑ n_j`, mixture
`ḡ = ∑ (n_j/N) g_j` (balance heuristic, line 1199; `_sampling.py:420`). -/
def mixDensity {J : Type*} [Fintype J] (n : J → ℕ) (g : J → α → ℝ≥0) (x : α) : ℝ :=
  ∑ j, ((n j : ℝ) / (∑ i, (n i : ℝ))) * (g j x : ℝ)

/-- Balance heuristic unbiasedness (line 1199): `∑_j n_j E_{g_j}[f h / ḡ] = N ∫ f h dμ`, i.e. the
pooled estimator `(1/N) ∑_j ∑_{i ≤ n_j} f h / ḡ` is unbiased.
Proof plan: for each `j`, `integral_withDensity_eq_integral_smul (hg j)`; the integrands are
integrable since `n_j g_j ≤ N ḡ` gives `|n_j g_j f h/ḡ| ≤ N |f h|` (`Integrable.mono`), so
`integral_finset_sum` swaps sum and integral; pointwise `∑_j n_j g_j / ḡ = N` where `ḡ > 0`
(`Finset.sum_div`, `mixDensity`), and `f h = 0` where `ḡ = 0` (support hypothesis). -/
theorem balance_heuristic_unbiased {J : Type*} [Fintype J] (μ : Measure α) (n : J → ℕ)
    (hN : 0 < ∑ j, n j) (g : J → α → ℝ≥0) (hg : ∀ j, Measurable (g j)) (f h : α → ℝ)
    (hfh : Integrable (fun x => f x * h x) μ)
    (hsupp : ∀ x, f x ≠ 0 → 0 < mixDensity n g x) :
    ∑ j, (n j : ℝ) * ∫ x, f x / mixDensity n g x * h x ∂(μ.withDensity fun x => (g j x : ℝ≥0∞)) =
      (∑ j, (n j : ℝ)) * ∫ x, f x * h x ∂μ := by
  have hNpos : (0 : ℝ) < ∑ i, (n i : ℝ) := by exact_mod_cast hN
  have hNne : (∑ i, (n i : ℝ)) ≠ 0 := hNpos.ne'
  have hgR : ∀ j, Measurable fun x => (g j x : ℝ) := fun j =>
    NNReal.continuous_coe.measurable.comp (hg j)
  have hmix : Measurable (mixDensity n g) := by
    unfold mixDensity
    exact Finset.measurable_fun_sum _ fun j _ => measurable_const.mul (hgR j)
  -- key identity: ∑_j n_j g_j = N ḡ
  have hkey : ∀ x, ∑ j, (n j : ℝ) * (g j x : ℝ) = (∑ i, (n i : ℝ)) * mixDensity n g x := by
    intro x
    unfold mixDensity
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have hle : ∀ x j, (n j : ℝ) * (g j x : ℝ) ≤ (∑ i, (n i : ℝ)) * mixDensity n g x := by
    intro x j
    rw [← hkey x]
    exact Finset.single_le_sum (f := fun i => (n i : ℝ) * (g i x : ℝ))
      (fun i _ => mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)) (Finset.mem_univ j)
  -- each term is integrable
  have hint : ∀ j, Integrable
      (fun x => (n j : ℝ) * ((g j x : ℝ) * (f x / mixDensity n g x * h x))) μ := by
    intro j
    refine Integrable.mono' (hfh.norm.const_mul (∑ i, (n i : ℝ)))
      ?_ (Filter.Eventually.of_forall fun x => ?_)
    · have hfhm : AEStronglyMeasurable (fun x => f x * h x) μ := hfh.aestronglyMeasurable
      have : (fun x => (n j : ℝ) * ((g j x : ℝ) * (f x / mixDensity n g x * h x))) =
          fun x => ((n j : ℝ) * (g j x : ℝ)) * ((f x * h x) * (mixDensity n g x)⁻¹) := by
        funext x; ring
      rw [this]
      exact ((measurable_const.mul (hgR j)).aestronglyMeasurable).mul
        (hfhm.mul hmix.inv.aestronglyMeasurable)
    · by_cases hfx : f x = 0
      · simp [hfx]
      · have hpos := hsupp x hfx
        have hterm : (n j : ℝ) * ((g j x : ℝ) * (f x / mixDensity n g x * h x)) =
            ((n j : ℝ) * (g j x : ℝ) / mixDensity n g x) * (f x * h x) := by ring
        have hnn : 0 ≤ (n j : ℝ) * (g j x : ℝ) / mixDensity n g x :=
          div_nonneg (mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)) hpos.le
        have hbd : (n j : ℝ) * (g j x : ℝ) / mixDensity n g x ≤ ∑ i, (n i : ℝ) :=
          (div_le_iff₀ hpos).2 (hle x j)
        rw [hterm, norm_mul, Real.norm_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
  have hterm : ∀ j, ∫ x, f x / mixDensity n g x * h x ∂(μ.withDensity fun x => (g j x : ℝ≥0∞))
      = ∫ x, (g j x : ℝ) * (f x / mixDensity n g x * h x) ∂μ := by
    intro j
    rw [integral_withDensity_eq_integral_smul (hg j)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [NNReal.smul_def, smul_eq_mul]
  calc ∑ j, (n j : ℝ) * ∫ x, f x / mixDensity n g x * h x ∂(μ.withDensity fun x => (g j x : ℝ≥0∞))
      = ∑ j, ∫ x, (n j : ℝ) * ((g j x : ℝ) * (f x / mixDensity n g x * h x)) ∂μ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hterm j, integral_const_mul]
    _ = ∫ x, ∑ j, (n j : ℝ) * ((g j x : ℝ) * (f x / mixDensity n g x * h x)) ∂μ :=
        (integral_finsetSum _ fun j _ => hint j).symm
    _ = ∫ x, (∑ i, (n i : ℝ)) * (f x * h x) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        by_cases hfx : f x = 0
        · simp [hfx]
        · have hpos := hsupp x hfx
          have hne : mixDensity n g x ≠ 0 := hpos.ne'
          have hsum : ∑ j, (n j : ℝ) * ((g j x : ℝ) * (f x / mixDensity n g x * h x)) =
              (∑ j, (n j : ℝ) * (g j x : ℝ)) * (f x / mixDensity n g x * h x) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [hsum, hkey x]
          field_simp
    _ = (∑ j, (n j : ℝ)) * ∫ x, f x * h x ∂μ := by
        rw [integral_const_mul]

/-- The defensive mixture guarantees the support condition and bounds the weights
(lines 1197-1199, Hesterberg 1995; `_sampling.py:437-439`): with mixing weight `a ∈ (0,1]` on a
defensive density `d` that is positive wherever `f ≠ 0`, the mixture `a d + (1-a) g` is positive
there, and `|f| / (a d + (1-a) g) ≤ |f| / (a d)`.
Proof plan: `a d x > 0`, `(1-a) g x ≥ 0`; `add_pos_of_pos_of_nonneg`; `div_le_div_of_nonneg_left`.
-/
theorem defensive_mixture (f d g : α → ℝ) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hg : ∀ x, 0 ≤ g x) (hd : ∀ x, f x ≠ 0 → 0 < d x) (x : α) (hx : f x ≠ 0) :
    0 < a * d x + (1 - a) * g x ∧ |f x| / (a * d x + (1 - a) * g x) ≤ |f x| / (a * d x) := by
  have h1 : 0 < a * d x := mul_pos ha (hd x hx)
  have h2 : 0 ≤ (1 - a) * g x := mul_nonneg (by linarith) (hg x)
  refine ⟨by linarith, div_le_div_of_nonneg_left (abs_nonneg _) h1 (by linarith)⟩

/-- Stratified importance sampling (lines 748-760): for a finite family of pairwise disjoint
measurable strata covering the space, with a proposal `g_k` on stratum `S_k` (positive on `S_k`
where `f ≠ 0`), the stratum weight means `E_{g_k}[1_{S_k} f h / g_k]` add up to `∫ f h dμ`; each
is the integral over its stratum.
Proof plan: `integral_is_weight` stratum by stratum with `f` replaced by `S_k.indicator f`
(support hypothesis on `S_k`), giving `∫_{S_k} f h dμ` (`integral_indicator`); then
`integral_finset_biUnion` (or `integral_iUnion_fintype`-type lemma:
`MeasureTheory.integral_fintype_iUnion`)
with `hcover` and `hfh.integrableOn`. -/
theorem stratified_sum {K : Type*} [Fintype K] (μ : Measure α) (S : K → Set α)
    (hS : ∀ k, MeasurableSet (S k)) (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (hcover : ⋃ k, S k = Set.univ) (g : K → α → ℝ≥0) (hg : ∀ k, Measurable (g k))
    (f h : α → ℝ) (hfh : Integrable (fun x => f x * h x) μ)
    (hsupp : ∀ k, ∀ x ∈ S k, f x ≠ 0 → 0 < g k x) :
    ∑ k, ∫ x, (S k).indicator f x / g k x * h x ∂(μ.withDensity fun x => (g k x : ℝ≥0∞)) =
      ∫ x, f x * h x ∂μ := by
  have hloc : ∀ k, ∫ x, (S k).indicator f x / g k x * h x ∂(μ.withDensity fun x => (g k x : ℝ≥0∞))
      = ∫ x, (S k).indicator (fun x => f x * h x) x ∂μ := by
    intro k
    rw [integral_withDensity_eq_integral_smul (hg k)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [NNReal.smul_def, smul_eq_mul]
    by_cases hx : x ∈ S k
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      by_cases hfx : f x = 0
      · simp [hfx]
      · have hgx : (0 : ℝ) < (g k x : ℝ) := NNReal.coe_pos.2 (hsupp k x hx hfx)
        field_simp
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      simp
  simp only [hloc]
  rw [← integral_finsetSum _ fun k _ => hfh.indicator (hS k)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  obtain ⟨k0, hk0⟩ : ∃ k, x ∈ S k := by
    have : x ∈ ⋃ k, S k := by rw [hcover]; exact Set.mem_univ x
    simpa using this
  dsimp only
  rw [Finset.sum_eq_single k0]
  · exact Set.indicator_of_mem hk0 _
  · intro k _ hk
    exact Set.indicator_of_notMem (fun hxk => Set.disjoint_left.1 (hdisj hk) hxk hk0) _
  · intro h0; exact absurd (Finset.mem_univ k0) h0

/-- The posterior probability of a stratum is its integral over the total (lines 754-756:
"the stratum probabilities are themselves outputs"): for two strata `I_n + I_g = Z` and the
shares sum to one. Proof plan: `stratified_sum` with `K = Bool`/`Fin 2` is not needed:
`integral_union` of `S` and `Sᶜ` (`integral_add_compl`), `div_add_div_same`, `div_self`. -/
theorem stratum_shares (μ : Measure α) (S : Set α) (hS : MeasurableSet S) (f : α → ℝ)
    (hf : Integrable f μ) (hZ : ∫ x, f x ∂μ ≠ 0) :
    (∫ x in S, f x ∂μ) / (∫ x, f x ∂μ) + (∫ x in Sᶜ, f x ∂μ) / (∫ x, f x ∂μ) = 1 := by
  rw [← add_div, integral_add_compl hS hf]
  exact div_self hZ

end Pizzetti.Fit
