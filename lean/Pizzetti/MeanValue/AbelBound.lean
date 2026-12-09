import Mathlib
import Pizzetti.Defs
import Pizzetti.MeanValue.Regroup
import Pizzetti.MeanValue.Remainder

/-!
# Track 2c: the bound up to contact (supplement Prop. 2) and the tangent-disk mean (Eq. S9)

**Supplement Proposition 2** (`prop:abel`, Eq. S8): for `0 < p ≤ 1 - z`,
`0 ≤ S^P_N(z,p) - D(z,p) ≤ (p/(1-z))^{2N+2} [S^P_N(z,1-z) - D(z,1-z)]`.
The supplement states it for `γ = 1/2` (`α = 1`); the proof works verbatim for `0 < α < 2`, so we
prove `prop_abel_general` and specialise.

The proof avoids Abel's theorem: with `a_n = T_n(z,1) ≤ 0` (`n ≥ 1`), `t = p²`, `t₁ = (1-z)²`,
the continuity of `D` in `p` at contact gives `S^P_M(z, 1-z) ≥ D(z, 1-z)` for all `M`; the
elementary comparison `tail_le_of_nonpos_coeffs` then bounds `∑_{n>N} |a_n| tⁿ` by
`(t/t₁)^{N+1} (S^P_N(t₁) - D(t₁))`.

**Eq. (S9)**: `D_1(1-q, q) = (2 arccos(1-2q) - (4/3)(3+2q-8q²) √(q(1-q))) / (3π q²)`, by polar
coordinates about the tangent point `1`, where the integral separates as
`(∫_{-π/2}^{π/2} cos³ψ dψ) · ∫₀^{2q} t √(t(2-t)) dt`.

Track 1 results enter only through the hypotheses `MomentFormula` and `SeriesFormula`.
The blueprint with proof briefs is `plans/track2.md`.
-/

noncomputable section

open Real Finset MeasureTheory Filter Topology Metric

namespace Pizzetti.MeanValue

/-! ### Continuity in `p` -/

theorem continuous_SP_N (α z : ℝ) (N : ℕ) : Continuous fun p => SP_N α z p N := by
  unfold SP_N T_n
  fun_prop

/-- The disk mean is continuous in the radius for any `α > 0`
(the integrand is continuous on `ℂ`). -/
theorem continuousOn_D_alpha {α : ℝ} (hα : 0 < α) (z : ℝ) :
    ContinuousOn (fun q => D_alpha α z q) (Set.Ioi 0) := by
  intro q₀ hq₀
  have hq₀' : 0 < q₀ := hq₀
  set g : ℂ → ℝ := fun u => (1 - ‖u‖ ^ 2) ^ (α / 2) with hg_def
  have hgc : Continuous g := by
    apply Continuous.rpow_const (by fun_prop)
    intro _
    exact Or.inr (by linarith)
  have hD : ∀ q, D_alpha α z q = (Real.pi * q ^ 2)⁻¹ *
      ∫ u, Set.indicator (Metric.closedBall (z : ℂ) q) g u := by
    intro q
    rw [integral_indicator measurableSet_closedBall]
    rfl
  obtain ⟨C, hC⟩ := (isCompact_closedBall (z : ℂ) (q₀ + 1)).exists_bound_of_continuousOn
    hgc.continuousOn
  have hC0 : 0 ≤ C :=
    (norm_nonneg _).trans (hC (z : ℂ) (Metric.mem_closedBall_self (by linarith)))
  have hint : ContinuousAt (fun q => ∫ u, Set.indicator (Metric.closedBall (z : ℂ) q) g u) q₀ := by
    apply continuousAt_of_dominated
      (bound := Set.indicator (Metric.closedBall (z : ℂ) (q₀ + 1)) (fun _ => C))
    · exact Filter.Eventually.of_forall fun q =>
        (hgc.measurable.indicator measurableSet_closedBall).aestronglyMeasurable
    · filter_upwards [Iio_mem_nhds (show q₀ < q₀ + 1 by linarith)] with q hq
      refine Filter.Eventually.of_forall fun u => ?_
      by_cases hu : u ∈ Metric.closedBall (z : ℂ) q
      · have hu' : u ∈ Metric.closedBall (z : ℂ) (q₀ + 1) :=
          Metric.closedBall_subset_closedBall hq.le hu
        rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu']
        exact hC u hu'
      · rw [Set.indicator_of_notMem hu, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => hC0) u
    · exact (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const measure_closedBall_lt_top.ne)
    · have hnull : volume (Metric.sphere (z : ℂ) q₀) = 0 := Measure.addHaar_sphere _ _ _
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with u hu
      have hne : dist u (z : ℂ) ≠ q₀ := fun h => hu (Metric.mem_sphere.mpr h)
      rcases lt_or_gt_of_ne hne with h | h
      · have hev : (fun q => Set.indicator (Metric.closedBall (z : ℂ) q) g u) =ᶠ[𝓝 q₀]
            fun _ => g u := by
          filter_upwards [Ioi_mem_nhds h] with q hq
          exact Set.indicator_of_mem (Metric.mem_closedBall.mpr hq.le) g
        exact (continuousAt_const).congr hev.symm
      · have hev : (fun q => Set.indicator (Metric.closedBall (z : ℂ) q) g u) =ᶠ[𝓝 q₀]
            fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds h] with q hq
          have hnot : u ∉ Metric.closedBall (z : ℂ) q := fun hm =>
            absurd (Metric.mem_closedBall.mp hm) (not_le.mpr hq)
          exact Set.indicator_of_notMem hnot g
        exact (continuousAt_const).congr hev.symm
  have hpow : ContinuousAt (fun q : ℝ => (Real.pi * q ^ 2)⁻¹) q₀ :=
    ContinuousAt.inv₀ (f := fun q : ℝ => Real.pi * q ^ 2)
      (by fun_prop) (mul_ne_zero Real.pi_pos.ne' (pow_ne_zero 2 hq₀'.ne'))
  apply ContinuousAt.continuousWithinAt
  simp only [hD]
  exact hpow.mul hint

/-! ### Elementary tail comparison (replaces Abel's theorem) -/

/-- If `a_n ≤ 0` for `n > N`, `0 ≤ t ≤ t₁`, `∑ aₙ tⁿ = S`, and every partial sum at `t₁` is
`≥ L`, then `S_N(t) - S ≤ (t/t₁)^{N+1} (S_N(t₁) - L)`. -/
theorem tail_le_of_nonpos_coeffs {a : ℕ → ℝ} {t t₁ S L : ℝ} (N : ℕ)
    (ha : ∀ n, N < n → a n ≤ 0) (ht0 : 0 ≤ t) (htt₁ : t ≤ t₁) (ht₁ : 0 < t₁)
    (hsum : HasSum (fun n => a n * t ^ n) S)
    (hlow : ∀ M, L ≤ ∑ n ∈ Finset.range (M + 1), a n * t₁ ^ n) :
    ∑ n ∈ Finset.range (N + 1), a n * t ^ n - S ≤
      (t / t₁) ^ (N + 1) * (∑ n ∈ Finset.range (N + 1), a n * t₁ ^ n - L) := by
  set r : ℝ := t / t₁ with hr_def
  have hr0 : 0 ≤ r := div_nonneg ht0 ht₁.le
  have hr1 : r ≤ 1 := (div_le_one ht₁).mpr htt₁
  have hrt : ∀ n : ℕ, t ^ n = r ^ n * t₁ ^ n := fun n => by
    rw [← mul_pow, hr_def, div_mul_cancel₀ t ht₁.ne']
  -- termwise comparison of the tail
  have hterm : ∀ n, N + 1 ≤ n → -(a n * t ^ n) ≤ r ^ (N + 1) * (-(a n * t₁ ^ n)) := by
    intro n hn
    have hneg : 0 ≤ -a n := neg_nonneg.mpr (ha n (by omega))
    have hpow : r ^ n ≤ r ^ (N + 1) := pow_le_pow_of_le_one hr0 hr1 hn
    have ht1n : 0 ≤ t₁ ^ n := pow_nonneg ht₁.le n
    have key := mul_nonneg (mul_nonneg hneg ht1n) (sub_nonneg.mpr hpow)
    rw [hrt n]
    linarith [key]
  -- partial sums of the tail, by induction
  have hsumA : ∀ K : ℕ,
      ∑ n ∈ Finset.range (N + 1), a n * t ^ n - ∑ n ∈ Finset.range (N + 1 + K), a n * t ^ n ≤
        r ^ (N + 1) * (∑ n ∈ Finset.range (N + 1), a n * t₁ ^ n -
          ∑ n ∈ Finset.range (N + 1 + K), a n * t₁ ^ n) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show N + 1 + (K + 1) = (N + 1 + K) + 1 by ring,
        Finset.sum_range_succ (fun n => a n * t ^ n) (N + 1 + K),
        Finset.sum_range_succ (fun n => a n * t₁ ^ n) (N + 1 + K)]
      have := hterm (N + 1 + K) (by omega)
      linarith [this, ih]
  have hbound : ∀ K : ℕ,
      ∑ n ∈ Finset.range (N + 1), a n * t ^ n - ∑ n ∈ Finset.range (N + 1 + K), a n * t ^ n ≤
        r ^ (N + 1) * (∑ n ∈ Finset.range (N + 1), a n * t₁ ^ n - L) := by
    intro K
    have hB : L ≤ ∑ n ∈ Finset.range (N + 1 + K), a n * t₁ ^ n := by
      have h := hlow (N + K)
      rwa [show N + K + 1 = N + 1 + K by ring] at h
    have h3 : r ^ (N + 1) * (∑ n ∈ Finset.range (N + 1), a n * t₁ ^ n -
        ∑ n ∈ Finset.range (N + 1 + K), a n * t₁ ^ n) ≤
        r ^ (N + 1) * (∑ n ∈ Finset.range (N + 1), a n * t₁ ^ n - L) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hr0 _)
    linarith [hsumA K, h3]
  have hT : Tendsto (fun K : ℕ => N + 1 + K) atTop atTop :=
    tendsto_atTop_mono (fun K => Nat.le_add_left K (N + 1)) tendsto_id
  have hS : Tendsto (fun K : ℕ => ∑ n ∈ Finset.range (N + 1 + K), a n * t ^ n) atTop (𝓝 S) :=
    hsum.tendsto_sum_nat.comp hT
  have hlim : Tendsto (fun K : ℕ => ∑ n ∈ Finset.range (N + 1), a n * t ^ n -
      ∑ n ∈ Finset.range (N + 1 + K), a n * t ^ n) atTop
      (𝓝 (∑ n ∈ Finset.range (N + 1), a n * t ^ n - S)) :=
    tendsto_const_nhds.sub hS
  exact le_of_tendsto hlim (Filter.Eventually.of_forall hbound)

/-- The truncation error is the negated tail of the regrouped series. -/
theorem SP_N_sub_eq_neg_tsum {α z p D : ℝ} (h : HasSum (T_n α z p) D) (N : ℕ) :
    SP_N α z p N - D = -∑' n : ℕ, T_n α z p (n + (N + 1)) := by
  have h1 := h.summable.sum_add_tsum_nat_add (N + 1)
  rw [h.tsum_eq] at h1
  unfold SP_N
  linarith [h1]

/-- Inside the disk (`z + p < 1`) and for `0 < α < 2`, every truncation over-estimates `D_α`. -/
theorem D_alpha_le_SP_N {α z p : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hz : 0 ≤ z) (hp : 0 < p)
    (hzp : z + p < 1) (hmom : MomentFormula z p) (hser : SeriesFormula α z p) (N : ℕ) :
    D_alpha α z p ≤ SP_N α z p N := by
  have hz1 : z < 1 := by linarith
  have hw : 0 < wVar z := by unfold wVar; nlinarith
  have hsum := hasSum_T_n_D_alpha hα0 hz hp hzp hmom hser
  have h := SP_N_sub_eq_neg_tsum hsum N
  have hnonpos : ∑' n : ℕ, T_n α z p (n + (N + 1)) ≤ 0 :=
    tsum_nonpos (fun i => T_n_nonpos hα0 hα2 hw (by omega))
  linarith

/-- At internal contact `p = 1 - z`, by continuity of both sides in `p`. -/
theorem D_alpha_le_SP_N_contact {α z : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hz0 : 0 ≤ z)
    (hz1 : z < 1)
    (hmom : ∀ q, 0 < q → z + q < 1 → MomentFormula z q)
    (hser : ∀ q, 0 < q → z + q < 1 → SeriesFormula α z q) (N : ℕ) :
    D_alpha α z (1 - z) ≤ SP_N α z (1 - z) N := by
  have hpos : 0 < 1 - z := by linarith
  have hDc : ContinuousWithinAt (fun q => D_alpha α z q) (Set.Ioi 0) (1 - z) :=
    continuousOn_D_alpha hα0 z (1 - z) hpos
  have hDlim : Tendsto (fun q => D_alpha α z q) (𝓝[<] (1 - z)) (𝓝 (D_alpha α z (1 - z))) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hpos]
    exact hDc.tendsto.mono_left (nhdsWithin_mono _ fun q hq => hq.1)
  have hSlim : Tendsto (fun q => SP_N α z q N) (𝓝[<] (1 - z)) (𝓝 (SP_N α z (1 - z) N)) :=
    ((continuous_SP_N α z N).tendsto (1 - z)).mono_left nhdsWithin_le_nhds
  have hnonneg : 0 ≤ SP_N α z (1 - z) N - D_alpha α z (1 - z) := by
    apply ge_of_tendsto (hSlim.sub hDlim)
    filter_upwards [Ioo_mem_nhdsLT hpos] with q hq
    have h := D_alpha_le_SP_N hα0 hα2 hz0 hq.1 (by linarith [hq.2])
      (hmom q hq.1 (by linarith [hq.2])) (hser q hq.1 (by linarith [hq.2])) N
    linarith
  linarith

/-! ### Supplement Proposition 2 -/

/-- **Supplement Proposition 2** (Eq. S8) for any `0 < α < 2`. -/
theorem prop_abel_general {α z p : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hp : 0 < p) (hpz : p ≤ 1 - z)
    (hmom : ∀ q, 0 < q → z + q < 1 → MomentFormula z q)
    (hser : ∀ q, 0 < q → z + q < 1 → SeriesFormula α z q) (N : ℕ) :
    0 ≤ SP_N α z p N - D_alpha α z p ∧
      SP_N α z p N - D_alpha α z p ≤
        (p / (1 - z)) ^ (2 * N + 2) * (SP_N α z (1 - z) N - D_alpha α z (1 - z)) := by
  have hw : 0 < wVar z := by unfold wVar; nlinarith
  have hcontact := D_alpha_le_SP_N_contact hα0 hα2 hz0 hz1 hmom hser N
  rcases hpz.eq_or_lt with h | h
  · subst h
    refine ⟨by linarith, ?_⟩
    rw [div_self (sub_pos.mpr hz1).ne', one_pow, one_mul]
  · have hzp : z + p < 1 := by linarith
    have hle := D_alpha_le_SP_N hα0 hα2 hz0 hp hzp (hmom p hp hzp) (hser p hp hzp) N
    refine ⟨by linarith, ?_⟩
    have hsumT : HasSum (fun n => T_n α z 1 n * (p ^ 2) ^ n) (D_alpha α z p) := by
      have h1 := hasSum_T_n_D_alpha hα0 hz0 hp hzp (hmom p hp hzp) (hser p hp hzp)
      have e : (fun n => T_n α z 1 n * (p ^ 2) ^ n) = T_n α z p := by
        funext n
        rw [T_n_homog α z p n, mul_comm]
      rw [e]
      exact h1
    have hlow : ∀ M : ℕ,
        D_alpha α z (1 - z) ≤ ∑ n ∈ Finset.range (M + 1), T_n α z 1 n * ((1 - z) ^ 2) ^ n := by
      intro M
      have h := D_alpha_le_SP_N_contact hα0 hα2 hz0 hz1 hmom hser M
      unfold SP_N at h
      have e : ∑ n ∈ Finset.range (M + 1), T_n α z (1 - z) n =
          ∑ n ∈ Finset.range (M + 1), T_n α z 1 n * ((1 - z) ^ 2) ^ n :=
        Finset.sum_congr rfl (fun n _ => by rw [T_n_homog α z (1 - z) n, mul_comm])
      linarith
    have ha : ∀ n, N < n → T_n α z 1 n ≤ 0 := fun n hn => T_n_nonpos hα0 hα2 hw (by omega)
    have key := tail_le_of_nonpos_coeffs (a := fun n => T_n α z 1 n) (t := p ^ 2)
      (t₁ := (1 - z) ^ 2) (S := D_alpha α z p) (L := D_alpha α z (1 - z)) N ha
      (sq_nonneg p) (by nlinarith) (pow_pos (sub_pos.mpr hz1) 2) hsumT hlow
    beta_reduce at key
    have hSP : SP_N α z p N = ∑ n ∈ Finset.range (N + 1), T_n α z 1 n * (p ^ 2) ^ n := by
      unfold SP_N
      exact Finset.sum_congr rfl (fun n _ => by rw [T_n_homog α z p n, mul_comm])
    have hSP1 : SP_N α z (1 - z) N =
        ∑ n ∈ Finset.range (N + 1), T_n α z 1 n * ((1 - z) ^ 2) ^ n := by
      unfold SP_N
      exact Finset.sum_congr rfl (fun n _ => by rw [T_n_homog α z (1 - z) n, mul_comm])
    have hpow : (p / (1 - z)) ^ (2 * N + 2) = (p ^ 2 / (1 - z) ^ 2) ^ (N + 1) := by
      rw [show 2 * N + 2 = 2 * (N + 1) by ring, pow_mul, div_pow]
    rw [hSP, hSP1, hpow]
    exact key

/-- **Supplement Proposition 2** (`prop:abel`, Eq. S8), `γ = 1/2`, i.e. `α = 1`. -/
theorem prop_abel {z p : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (hp : 0 < p) (hpz : p ≤ 1 - z)
    (hmom : ∀ q, 0 < q → z + q < 1 → MomentFormula z q)
    (hser : ∀ q, 0 < q → z + q < 1 → SeriesFormula 1 z q) (N : ℕ) :
    0 ≤ SP_N 1 z p N - D_alpha 1 z p ∧
      SP_N 1 z p N - D_alpha 1 z p ≤
        (p / (1 - z)) ^ (2 * N + 2) * (SP_N 1 z (1 - z) N - D_alpha 1 z (1 - z)) :=
  prop_abel_general one_pos one_lt_two hz0 hz1 hp hpz hmom hser N

/-! ### Eq. (S9): the internally tangent disk -/

/-- On the ray from the tangent point: `1 - |1 - ρe^{iψ}|² = ρ (2 cos ψ - ρ)`. -/
theorem one_sub_norm_sq_tangent (ρ ψ : ℝ) :
    1 - ‖(1 : ℂ) - ρ * Complex.exp (ψ * Complex.I)‖ ^ 2 = ρ * (2 * Real.cos ψ - ρ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  linear_combination (-ρ ^ 2) * Real.sin_sq_add_cos_sq ψ

/-- The reflection `u ↦ 1 - u` maps the disk about `1-q` onto the disk about `q`. -/
private lemma tangent_dist_eq (q : ℝ) (w : ℂ) :
    dist ((1 : ℂ) - w) ((1 - q : ℝ) : ℂ) = dist w (q : ℂ) := by
  rw [dist_eq_norm, dist_eq_norm, show (1 : ℂ) - w - ((1 - q : ℝ) : ℂ) = -(w - (q : ℂ)) by
    push_cast; ring, norm_neg]

private lemma tangent_shift (q : ℝ) (g : ℂ → ℝ) :
    ∫ u in Metric.closedBall (((1 - q : ℝ)) : ℂ) q, g u =
      ∫ w in Metric.closedBall (q : ℂ) q, g (1 - w) := by
  rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall,
    ← integral_sub_left_eq_self (Set.indicator (Metric.closedBall (((1 - q : ℝ)) : ℂ) q) g)
      volume (1 : ℂ)]
  congr 1
  funext w
  by_cases hw : w ∈ Metric.closedBall (q : ℂ) q
  · have h1 : (1 : ℂ) - w ∈ Metric.closedBall (((1 - q : ℝ)) : ℂ) q := by
      rw [Metric.mem_closedBall, tangent_dist_eq]
      exact Metric.mem_closedBall.mp hw
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem hw]
  · have h1 : (1 : ℂ) - w ∉ Metric.closedBall (((1 - q : ℝ)) : ℂ) q := by
      rw [Metric.mem_closedBall, tangent_dist_eq]
      exact fun h => hw (Metric.mem_closedBall.mpr h)
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hw]

/-- Polar form of the map `(ρ, ψ) ↦ ρ e^{iψ}`. -/
private lemma polar_symm_coe (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := by
  rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]

/-- On the ray at angle `ψ`, the point `ρ e^{iψ}` lies in the disk about `q` iff `ρ ≤ 2q cos ψ`. -/
private lemma tangent_mem_iff (q ρ ψ : ℝ) (hq : 0 < q) (hρ : 0 < ρ) :
    ((ρ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) ∈ Metric.closedBall (q : ℂ) q ↔
      ρ ≤ 2 * q * Real.cos ψ := by
  rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hq.le]
  have hn : ‖(ρ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) - (q : ℂ)‖ ^ 2 =
      ρ ^ 2 - 2 * q * ρ * Real.cos ψ + q ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq ψ
  rw [hn]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- The radial integral of the indicator in polar coordinates about `0`. -/
private lemma tangent_inner (q : ℝ) (hq : 0 < q) (g : ℂ → ℝ) (ψ : ℝ) :
    ∫ ρ in Set.Ioi (0 : ℝ),
        Set.indicator {p : ℝ × ℝ | ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ∈
            Metric.closedBall (q : ℂ) q}
          (fun p : ℝ × ℝ => p.1 * g (1 - (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))) (ρ, ψ)
      = ∫ ρ in Set.Ioc 0 (2 * q * Real.cos ψ),
          ρ * g (1 - (ρ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) := by
  have hSc : IsClosed {ρ : ℝ | (ρ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) ∈
      Metric.closedBall (q : ℂ) q} :=
    isClosed_closedBall.preimage (by fun_prop)
  have hpt : ∀ ρ : ℝ,
      Set.indicator {p : ℝ × ℝ | ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ∈
          Metric.closedBall (q : ℂ) q}
        (fun p : ℝ × ℝ => p.1 * g (1 - (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))) (ρ, ψ)
      = Set.indicator {ρ : ℝ | (ρ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) ∈
          Metric.closedBall (q : ℂ) q}
        (fun ρ : ℝ => ρ * g (1 - (ρ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))) ρ := by
    intro ρ
    by_cases h : (ρ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) ∈ Metric.closedBall (q : ℂ) q
    · rw [Set.indicator_of_mem (show (ρ, ψ) ∈ {p : ℝ × ℝ | ((p.1 : ℂ) *
          Complex.exp ((p.2 : ℂ) * Complex.I)) ∈ Metric.closedBall (q : ℂ) q} from h),
        Set.indicator_of_mem (show ρ ∈ {ρ : ℝ | (ρ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) ∈
          Metric.closedBall (q : ℂ) q} from h)]
    · rw [Set.indicator_of_notMem (show (ρ, ψ) ∉ {p : ℝ × ℝ | ((p.1 : ℂ) *
          Complex.exp ((p.2 : ℂ) * Complex.I)) ∈ Metric.closedBall (q : ℂ) q} from h),
        Set.indicator_of_notMem (show ρ ∉ {ρ : ℝ | (ρ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) ∈
          Metric.closedBall (q : ℂ) q} from h)]
  have hset : Set.Ioi (0 : ℝ) ∩ {ρ : ℝ | (ρ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) ∈
      Metric.closedBall (q : ℂ) q} = Set.Ioc 0 (2 * q * Real.cos ψ) := by
    ext ρ
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨Set.mem_Ioi.mp h0, (tangent_mem_iff q ρ ψ hq (Set.mem_Ioi.mp h0)).mp h1⟩
    · rintro ⟨h0, h1⟩
      exact ⟨Set.mem_Ioi.mpr h0, (tangent_mem_iff q ρ ψ hq h0).mpr h1⟩
  rw [setIntegral_congr_fun measurableSet_Ioi (fun ρ _ => hpt ρ),
    setIntegral_indicator hSc.measurableSet, hset]

/-- Integrability of the polar integrand over `(ψ, ρ) ∈ (-π, π) × (0, ∞)`. -/
private lemma tangent_integrable (q : ℝ) (hq : 0 < q) {g : ℂ → ℝ} (hg : Continuous g) :
    IntegrableOn (fun z : ℝ × ℝ => Set.indicator {p : ℝ × ℝ | ((p.1 : ℂ) *
        Complex.exp ((p.2 : ℂ) * Complex.I)) ∈ Metric.closedBall (q : ℂ) q}
          (fun p : ℝ × ℝ => p.1 * g (1 - (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))) z.swap)
      (Set.Ioo (-π) π ×ˢ Set.Ioi 0) (volume.prod volume) := by
  have hcont : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := by
    fun_prop
  have hΨc : Continuous fun p : ℝ × ℝ =>
      p.1 * g (1 - (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) := by
    have h1 : Continuous fun p : ℝ × ℝ => g (1 - (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) :=
      hg.comp (by fun_prop)
    fun_prop
  have hSm : MeasurableSet {p : ℝ × ℝ | ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ∈
      Metric.closedBall (q : ℂ) q} :=
    (isClosed_closedBall.preimage hcont).measurableSet
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Set.Icc (0 : ℝ) (2 * q) ×ˢ Set.Icc (-π) π)).exists_bound_of_continuousOn
    hΨc.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans
    (hC (0, 0) ⟨⟨le_refl _, by linarith⟩, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩)
  have hKc : IsCompact (Set.Icc (-π) π ×ˢ Set.Icc (0 : ℝ) (2 * q)) :=
    isCompact_Icc.prod isCompact_Icc
  have hKm : MeasurableSet (Set.Icc (-π) π ×ˢ Set.Icc (0 : ℝ) (2 * q)) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hint : Integrable (Set.indicator (Set.Icc (-π) π ×ˢ Set.Icc (0 : ℝ) (2 * q))
      (fun _ : ℝ × ℝ => C)) (volume.prod volume) :=
    (integrable_indicator_iff hKm).mpr (integrableOn_const hKc.measure_lt_top.ne)
  refine Integrable.mono' (hint.restrict (s := Set.Ioo (-π) π ×ˢ Set.Ioi 0)) ?_ ?_
  · exact ((hΨc.measurable.indicator hSm).comp measurable_swap).aestronglyMeasurable
  · rw [ae_restrict_iff' ((measurableSet_Ioo.prod measurableSet_Ioi))]
    refine Filter.Eventually.of_forall fun z hz => ?_
    obtain ⟨hz1, hz2⟩ := hz
    have hz2' : (0 : ℝ) < z.2 := Set.mem_Ioi.mp hz2
    by_cases hm : z.swap ∈ {p : ℝ × ℝ | ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ∈
        Metric.closedBall (q : ℂ) q}
    · have hm' : ((z.2 : ℝ) : ℂ) * Complex.exp ((z.1 : ℂ) * Complex.I) ∈
          Metric.closedBall (q : ℂ) q := hm
      have hle := (tangent_mem_iff q z.2 z.1 hq hz2').mp hm'
      have hcos := Real.cos_le_one z.1
      have hz2le : z.2 ≤ 2 * q := by nlinarith
      have hzK : z ∈ Set.Icc (-π) π ×ˢ Set.Icc (0 : ℝ) (2 * q) :=
        ⟨⟨hz1.1.le, hz1.2.le⟩, ⟨hz2'.le, hz2le⟩⟩
      have hzS : z.swap ∈ Set.Icc (0 : ℝ) (2 * q) ×ˢ Set.Icc (-π) π :=
        ⟨⟨hz2'.le, hz2le⟩, ⟨hz1.1.le, hz1.2.le⟩⟩
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hzK]
      exact hC z.swap hzS
    · rw [Set.indicator_of_notMem hm, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => hC0) z

/-- Polar coordinates about the tangent point `1`: the disk `|u - (1-q)| ≤ q` is
`{1 - ρ e^{iψ} : |ψ| < π/2, 0 < ρ ≤ 2q cos ψ}` up to a null set. -/
theorem integral_tangentDisk {q : ℝ} (hq : 0 < q) {g : ℂ → ℝ} (hg : Continuous g) :
    ∫ u in Metric.closedBall (((1 - q : ℝ)) : ℂ) q, g u =
      ∫ ψ in (-(π / 2))..(π / 2), ∫ ρ in (0 : ℝ)..(2 * q * Real.cos ψ),
        ρ * g (1 - ρ * Complex.exp (ψ * Complex.I)) := by
  rw [tangent_shift q g, ← integral_indicator measurableSet_closedBall,
    ← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  have hcongr : Set.EqOn
      (fun p : ℝ × ℝ => p.1 • Set.indicator (Metric.closedBall (q : ℂ) q)
        (fun w => g (1 - w)) (Complex.polarCoord.symm p))
      (Set.indicator {p : ℝ × ℝ | ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ∈
          Metric.closedBall (q : ℂ) q}
        (fun p : ℝ × ℝ => p.1 * g (1 - (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))))
      (Set.Ioi 0 ×ˢ Set.Ioo (-π) π) := by
    intro p _
    beta_reduce
    rw [polar_symm_coe]
    by_cases h : ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ∈
        Metric.closedBall (q : ℂ) q
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem
        (show p ∈ {p : ℝ × ℝ | ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ∈
          Metric.closedBall (q : ℂ) q} from h), smul_eq_mul]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem
        (show p ∉ {p : ℝ × ℝ | ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ∈
          Metric.closedBall (q : ℂ) q} from h), smul_zero]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr,
    Measure.volume_eq_prod ℝ ℝ, ← setIntegral_prod_swap,
    setIntegral_prod _ (tangent_integrable q hq hg)]
  simp only [Prod.swap_prod_mk]
  have hsubset : Set.Ioo (-(π / 2)) (π / 2) ⊆ Set.Ioo (-π) π :=
    Set.Ioo_subset_Ioo (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ioo (-(π / 2)) (π / 2))
    (t := Set.Ioo (-π) π) measurableSet_Ioo hsubset ?_]
  · rw [setIntegral_congr_fun measurableSet_Ioo (fun x _ => tangent_inner q hq g x),
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (a := -(π / 2)) (b := π / 2)
        (by linarith [Real.pi_pos])]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
    have hcos : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨hx.1, hx.2⟩
    beta_reduce
    rw [intervalIntegral.integral_of_le (by nlinarith : (0 : ℝ) ≤ 2 * q * Real.cos x)]
  · intro x hx
    have hsplit : x ≤ -(π / 2) ∨ π / 2 ≤ x := by
      rcases le_or_gt x (-(π / 2)) with h | h
      · exact Or.inl h
      · rcases lt_or_ge x (π / 2) with h' | h'
        · exact (hx.2 ⟨h, h'⟩).elim
        · exact Or.inr h'
    have hcos : Real.cos x ≤ 0 := by
      rcases hsplit with h | h
      · have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -x) (by linarith [hx.1.1])
          (by linarith [hx.1.1])
        rwa [Real.cos_neg] at this
      · exact Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [hx.1.2])
    rw [tangent_inner q hq g x, Set.Ioc_eq_empty (not_lt.mpr (by nlinarith)), setIntegral_empty]

/-- Substitution `ρ = c t` in the radial integral. -/
theorem integral_tangent_radial {q c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 0 ≤ c) :
    ∫ ρ in (0 : ℝ)..(2 * q * c), ρ * (ρ * (2 * c - ρ)) ^ ((1 : ℝ) / 2) =
      c ^ 3 * ∫ t in (0 : ℝ)..(2 * q), t * (t * (2 - t)) ^ ((1 : ℝ) / 2) := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp
  · have hpt : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * q),
        c * t * (c * t * (2 * c - c * t)) ^ ((1 : ℝ) / 2) =
          c ^ 2 * (t * (t * (2 - t)) ^ ((1 : ℝ) / 2)) := by
      intro t ht
      rw [Set.uIcc_of_le (by linarith)] at ht
      obtain ⟨ht0, ht1⟩ := ht
      have e1 : c * t * (2 * c - c * t) = c ^ 2 * (t * (2 - t)) := by ring
      have hnn : 0 ≤ t * (2 - t) := mul_nonneg ht0 (by linarith)
      have e2 : (c ^ 2 : ℝ) ^ ((1 : ℝ) / 2) = c := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hcpos.le]
      rw [e1, Real.mul_rpow (sq_nonneg c) hnn, e2]
      ring
    have h2 : ∫ x in (0 : ℝ)..(2 * q), c * x * (c * x * (2 * c - c * x)) ^ ((1 : ℝ) / 2) =
        c ^ 2 * ∫ t in (0 : ℝ)..(2 * q), t * (t * (2 - t)) ^ ((1 : ℝ) / 2) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      exact hpt t ht
    have h1 := intervalIntegral.integral_comp_mul_left (a := 0) (b := 2 * q)
      (fun ρ : ℝ => ρ * (ρ * (2 * c - ρ)) ^ ((1 : ℝ) / 2)) hcpos.ne'
    beta_reduce at h1
    rw [h2, smul_eq_mul, mul_zero, show c * (2 * q) = 2 * q * c by ring] at h1
    have hcinv : c * c⁻¹ = 1 := mul_inv_cancel₀ hcpos.ne'
    set I := ∫ t in (0 : ℝ)..(2 * q), t * (t * (2 - t)) ^ ((1 : ℝ) / 2) with hI
    set J := ∫ ρ in (0 : ℝ)..(2 * q * c), ρ * (ρ * (2 * c - ρ)) ^ ((1 : ℝ) / 2) with hJ
    linear_combination (-c) * h1 + (-J) * hcinv

/-- `J(q) = ∫₀^{2q} t √(t(2-t)) dt = arccos(1-2q)/2 + (2q - 1 - 8q(1-q)/3) √(q(1-q))`. -/
theorem integral_t_sqrt {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∫ t in (0 : ℝ)..(2 * q), t * (t * (2 - t)) ^ ((1 : ℝ) / 2) =
      Real.arccos (1 - 2 * q) / 2 + (2 * q - 1 - 8 * q * (1 - q) / 3) * √(q * (1 - q)) := by
  have hint_eq : ∀ t : ℝ, t * (t * (2 - t)) ^ ((1 : ℝ) / 2) = t * √(t * (2 - t)) := by
    intro t
    rw [Real.sqrt_eq_rpow]
  simp only [hint_eq]
  set Φ : ℝ → ℝ := fun t => -(t * (2 - t)) * √(t * (2 - t)) / 3 +
    ((t - 1) * √(t * (2 - t)) + Real.arcsin (t - 1)) / 2 with hΦ
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) (2 * q), HasDerivAt Φ (x * √(x * (2 - x))) x := by
    intro x hx
    obtain ⟨hx0, hx2⟩ := hx
    have hxpos : 0 < x * (2 - x) := mul_pos hx0 (by linarith)
    have hS : 0 < √(x * (2 - x)) := Real.sqrt_pos.mpr hxpos
    have hS2 : √(x * (2 - x)) ^ 2 = x * (2 - x) := Real.sq_sqrt hxpos.le
    have hgt : HasDerivAt (fun t : ℝ => t * (2 - t)) (2 - 2 * x) x := by
      have := (hasDerivAt_id' x).mul ((hasDerivAt_const x (2 : ℝ)).sub (hasDerivAt_id' x))
      convert this using 1
      simp only [Pi.sub_apply]
      ring
    have hSt : HasDerivAt (fun t : ℝ => √(t * (2 - t))) ((2 - 2 * x) / (2 * √(x * (2 - x))))
        x :=
      hgt.sqrt hxpos.ne'
    have hA : HasDerivAt (fun t : ℝ => -(t * (2 - t)) * √(t * (2 - t)) / 3)
        ((-(2 - 2 * x) * √(x * (2 - x)) +
          -(x * (2 - x)) * ((2 - 2 * x) / (2 * √(x * (2 - x))))) / 3) x :=
      ((hgt.neg).mul hSt).div_const 3
    have hT1 : HasDerivAt (fun t : ℝ => (t - 1) * √(t * (2 - t)))
        (1 * √(x * (2 - x)) + (x - 1) * ((2 - 2 * x) / (2 * √(x * (2 - x))))) x :=
      ((hasDerivAt_id' x).sub_const 1).mul hSt
    have harc : HasDerivAt (fun t : ℝ => Real.arcsin (t - 1)) (1 / √(1 - (x - 1) ^ 2)) x := by
      have h1 : HasDerivAt (fun t : ℝ => t - 1) 1 x := (hasDerivAt_id' x).sub_const 1
      have h2 := Real.hasDerivAt_arcsin (x := x - 1) (by intro h; linarith) (by intro h; linarith)
      have h3 := h2.comp x h1
      rwa [mul_one] at h3
    have hfull := hA.add ((hT1.add harc).div_const 2)
    have h1x : 1 - (x - 1) ^ 2 = x * (2 - x) := by ring
    rw [h1x] at hfull
    convert hfull using 1
    field_simp
    nlinarith [hS2, hS]
  have hcont : ContinuousOn Φ (Set.Icc 0 (2 * q)) := by
    apply Continuous.continuousOn
    rw [hΦ]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hcont hderiv]
  · have hS2q : √(2 * q * (2 - 2 * q)) = 2 * √(q * (1 - q)) := by
      rw [show 2 * q * (2 - 2 * q) = 2 ^ 2 * (q * (1 - q)) by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have harc : Real.arccos (1 - 2 * q) = π / 2 + Real.arcsin (2 * q - 1) := by
      rw [Real.arccos_eq_pi_div_two_sub_arcsin, show 1 - 2 * q = -(2 * q - 1) by ring,
        Real.arcsin_neg]
      ring
    have hΦ0 : Φ 0 = -(π / 4) := by
      rw [hΦ]
      norm_num [Real.arcsin_neg_one]
      ring
    rw [hΦ0, harc]
    simp only [hΦ]
    rw [hS2q]
    ring
  · exact (by fun_prop : Continuous fun t : ℝ => t * √(t * (2 - t))).intervalIntegrable _ _

/-- `∫_{-π/2}^{π/2} cos³ψ dψ = 4/3`. -/
theorem integral_cos_pow_three_symm :
    ∫ ψ in (-(π / 2))..(π / 2), Real.cos ψ ^ 3 = 4 / 3 := by
  have hderiv : ∀ x ∈ Set.uIcc (-(π / 2)) (π / 2),
      HasDerivAt (fun x => Real.sin x - Real.sin x ^ 3 / 3) (Real.cos x ^ 3) x := by
    intro x _
    have h1 := (Real.hasDerivAt_sin x).sub (((Real.hasDerivAt_sin x).pow 3).div_const 3)
    convert h1 using 1
    norm_num
    linear_combination (Real.cos x) * Real.sin_sq_add_cos_sq x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuous_cos.pow 3 |>.intervalIntegrable _ _)]
  simp only [Real.sin_neg, Real.sin_pi_div_two]
  norm_num

/-- **Eq. (S9)**: the mean of `√(1 - r²)` over the internally tangent disk. -/
theorem D_alpha_one_tangent {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    D_alpha 1 (1 - q) q =
      (2 * Real.arccos (1 - 2 * q) - (4 / 3) * (3 + 2 * q - 8 * q ^ 2) * √(q * (1 - q))) /
        (3 * π * q ^ 2) := by
  have hgc : Continuous fun u : ℂ => (1 - ‖u‖ ^ 2) ^ ((1 : ℝ) / 2) :=
    Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by norm_num))
  have hD : D_alpha 1 (1 - q) q = (Real.pi * q ^ 2)⁻¹ *
      ∫ u in Metric.closedBall (((1 - q : ℝ)) : ℂ) q, (1 - ‖u‖ ^ 2) ^ ((1 : ℝ) / 2) := by
    unfold D_alpha diskAvg occulterDisk
    rfl
  rw [hD, integral_tangentDisk hq0 hgc]
  have hψ : ∀ ψ ∈ Set.uIcc (-(π / 2)) (π / 2),
      (∫ ρ in (0 : ℝ)..(2 * q * Real.cos ψ),
        ρ * (1 - ‖(1 : ℂ) - ρ * Complex.exp (ψ * Complex.I)‖ ^ 2) ^ ((1 : ℝ) / 2)) =
        Real.cos ψ ^ 3 * ∫ t in (0 : ℝ)..(2 * q), t * (t * (2 - t)) ^ ((1 : ℝ) / 2) := by
    intro ψ hψ
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hψ
    have hcos : 0 ≤ Real.cos ψ := Real.cos_nonneg_of_mem_Icc ⟨hψ.1, hψ.2⟩
    simp only [one_sub_norm_sq_tangent]
    exact integral_tangent_radial hq0.le hq1.le hcos
  rw [intervalIntegral.integral_congr (g := fun ψ => Real.cos ψ ^ 3 *
    ∫ t in (0 : ℝ)..(2 * q), t * (t * (2 - t)) ^ ((1 : ℝ) / 2)) hψ]
  rw [intervalIntegral.integral_mul_const, integral_cos_pow_three_symm, integral_t_sqrt
    hq0.le hq1.le]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hq : q ≠ 0 := hq0.ne'
  field_simp
  ring

end Pizzetti.MeanValue
