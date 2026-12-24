import Pizzetti.Ext.Defs
import Pizzetti.Limb.Bridge
import Pizzetti.Limb.Decomposition

/-!
# Item 10 (part 1): `P_α = Φ · Re 𝒦(y - i0)` in the interior band `p < z < 1 - p`

Paper: `/astro/papers/pizzetti_transit/paper.tex`, Sect. 6.2 (`sec:trap`), Eq. `eq:J`
(lines 527–532) and the paragraph "For an occulter lying inside the stellar disk within the
transition band ..." (line 537): `P_α` is Eq. (`eq:J`) with `𝒦` replaced by
`Re 𝒦(y - i0) = lim_{δ→0+} Re 𝒦(y - iδ)`, `y = 1 - k < 0`. Code: `src/pizzetti/_trap.py:183-196`
(comment block), `blocked_band` (`_trap.py:257-318`), Julia `julia/src/trap.jl`.

Existing Lean: `Pizzetti.P_alpha_eq_K_bartky` (Limb/Bridge.lean:32) covers only the limb
`1 - p < z < 1 + p`; `Pizzetti.Limb.K_chord_eq_of_neg` (Decomposition.lean:1611) and
`Pizzetti.Limb.tendsto_re_K_bartkyC_sub_I` (D9, Decomposition.lean:1910) are about `K_bartky`
with `u < 0` but were never linked to `P_α`. In Lean, `K_bartky α q y x` with `y < 0` is the
integral truncated at the branch point `sinh² β = -1/y` (beyond it `Real.sqrt` of a negative
number is `0` and `1/0 = 0`), which D9 identifies with `Re 𝒦(y - i0)`.

* `P_alpha_eq_K_legendre_band`: the substitution `1 - s = x cos² ϑ` in the interior `s`-form.
* `P_alpha_eq_K_bartky_band`: `P_α = -(2√k x^{α/2+1}/(α+2)) K_bartky α (p² - z²) y x`.
* `tendsto_P_alpha_band`: the paper's boundary-value statement.

Numerical check (mpmath): at `(α, z, p) = (1, 0.7, 0.2), (0.5, 0.6, 0.25), (2.5, 0.75, 0.2),
(1, 0.3, 0.2), (1.7, 0.78, 0.2)` the truncated `Φ K` equals `P_α` (2-D quadrature) to `≤ 4·10⁻¹⁴`
(limited by the endpoint singularity of the quadrature).
-/

noncomputable section

open MeasureTheory Real Set Filter Topology

namespace Pizzetti.Ext

open Pizzetti.Exact Pizzetti.Limb

/-! ### Helpers: the Legendre substitution on the whole range `(s₋, 1)` -/

/-- Copy of `Pizzetti.Limb.P1dLimb_eq_K_legendre` (Limb/Bartky.lean:226-332) with the limb
hypotheses `1 - p < z < 1 + p` and `-2 < α` dropped: its proof never uses them, so the identity
holds for all `0 < p`, `0 < z`, `0 < x`. -/
private theorem band_P1dLimb_eq_K_legendre {α z p : ℝ} (hp : 0 < p) (hz : 0 < z)
    (hx : 0 < xVar z p) :
    P1dLimb α z p = -(2 * Real.sqrt (kVar z p) * xVar z p ^ (α / 2 + 1) / (α + 2)) *
      K_legendre α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) := by
  have hc0 : ∀ ϑ ∈ Set.Ioo (0 : ℝ) (π / 2), 0 < Real.cos ϑ := fun ϑ hϑ =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hϑ.1, Real.pi_pos], hϑ.2⟩
  have hs0 : ∀ ϑ ∈ Set.Ioo (0 : ℝ) (π / 2), 0 < Real.sin ϑ := fun ϑ hϑ =>
    Real.sin_pos_of_pos_of_lt_pi hϑ.1 (by linarith [hϑ.2, Real.pi_pos])
  have hsM : sMinus z p = 1 - xVar z p := by unfold sMinus xVar; ring
  have hsMle : sMinus z p ≤ 1 := by rw [hsM]; linarith
  have hd : ∀ ϑ : ℝ, HasDerivAt (fun ϑ => 1 - xVar z p * Real.cos ϑ ^ 2)
      (2 * xVar z p * Real.cos ϑ * Real.sin ϑ) ϑ := by
    intro ϑ
    have h := (((Real.hasDerivAt_cos ϑ).pow 2).const_mul (xVar z p)).const_sub 1
    convert h using 1
    norm_num
    ring
  have hcont : ContinuousOn (fun ϑ => 1 - xVar z p * Real.cos ϑ ^ 2) (Set.Icc 0 (π / 2)) := by
    fun_prop
  have himg : (fun ϑ => 1 - xVar z p * Real.cos ϑ ^ 2) '' Set.Ioo 0 (π / 2) =
      Set.Ioo (sMinus z p) 1 := by
    ext s
    constructor
    · rintro ⟨ϑ, hϑ, rfl⟩
      have hc := hc0 ϑ hϑ
      have hsn := hs0 ϑ hϑ
      have hsc := Real.sin_sq_add_cos_sq ϑ
      have hc2 : Real.cos ϑ ^ 2 < 1 := by nlinarith
      have hc2p : 0 < Real.cos ϑ ^ 2 := pow_pos hc 2
      have h1 := mul_lt_mul_of_pos_left hc2 hx
      have h2 := mul_pos hx hc2p
      rw [hsM]
      dsimp only
      constructor <;> linarith
    · intro hs
      rw [Set.mem_Ioo, hsM] at hs
      have hmem : s ∈ Set.Ioo ((fun ϑ => 1 - xVar z p * Real.cos ϑ ^ 2) 0)
          ((fun ϑ => 1 - xVar z p * Real.cos ϑ ^ 2) (π / 2)) := by
        simp only [Real.cos_zero, Real.cos_pi_div_two]
        constructor <;> linarith [hs.1, hs.2]
      obtain ⟨ϑ, hϑ, hϑs⟩ := intermediate_value_Ioo (by positivity : (0 : ℝ) ≤ π / 2) hcont hmem
      exact ⟨ϑ, hϑ, hϑs⟩
  have hinj : Set.InjOn (fun ϑ => 1 - xVar z p * Real.cos ϑ ^ 2) (Set.Ioo 0 (π / 2)) := by
    intro a ha b hb hab
    dsimp only at hab
    have hcos2 : Real.cos a ^ 2 = Real.cos b ^ 2 := by
      have h0 : xVar z p * (Real.cos a ^ 2 - Real.cos b ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h hx.ne'
      · linarith
    have hcos : Real.cos a = Real.cos b :=
      (pow_left_inj₀ (hc0 a ha).le (hc0 b hb).le two_ne_zero).mp hcos2
    exact Real.injOn_cos ⟨ha.1.le, by linarith [ha.2, Real.pi_pos]⟩
      ⟨hb.1.le, by linarith [hb.2, Real.pi_pos]⟩ hcos
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Set.Ioo (0 : ℝ) (π / 2)) (f := fun ϑ => 1 - xVar z p * Real.cos ϑ ^ 2)
    (f' := fun ϑ => 2 * xVar z p * Real.cos ϑ * Real.sin ϑ) measurableSet_Ioo
    (fun ϑ _ => (hd ϑ).hasDerivWithinAt) hinj
    (fun s => (1 - s) ^ (α / 2 + 1) * (1 + (p ^ 2 - z ^ 2) / s) /
      Real.sqrt ((s - sMinus z p) * (sPlus z p - s)))
  rw [himg] at hchg
  have hA1 : ∫ s in sMinus z p..1, (1 - s) ^ (α / 2 + 1) * (1 + (p ^ 2 - z ^ 2) / s) /
      Real.sqrt ((s - sMinus z p) * (sPlus z p - s)) =
      ∫ s in Set.Ioo (sMinus z p) 1, (1 - s) ^ (α / 2 + 1) * (1 + (p ^ 2 - z ^ 2) / s) /
      Real.sqrt ((s - sMinus z p) * (sPlus z p - s)) := by
    rw [intervalIntegral.integral_of_le hsMle, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hA2 : ∫ ϑ in (0 : ℝ)..(π / 2),
      ((1 - (1 - xVar z p * Real.cos ϑ ^ 2)) ^ (α / 2 + 1) *
        (1 + (p ^ 2 - z ^ 2) / (1 - xVar z p * Real.cos ϑ ^ 2)) /
        Real.sqrt (((1 - xVar z p * Real.cos ϑ ^ 2) - sMinus z p) *
          (sPlus z p - (1 - xVar z p * Real.cos ϑ ^ 2))) *
        (2 * xVar z p * Real.cos ϑ * Real.sin ϑ)) =
      ∫ ϑ in Set.Ioo (0 : ℝ) (π / 2), |2 * xVar z p * Real.cos ϑ * Real.sin ϑ| •
        ((1 - (1 - xVar z p * Real.cos ϑ ^ 2)) ^ (α / 2 + 1) *
        (1 + (p ^ 2 - z ^ 2) / (1 - xVar z p * Real.cos ϑ ^ 2)) /
        Real.sqrt (((1 - xVar z p * Real.cos ϑ ^ 2) - sMinus z p) *
          (sPlus z p - (1 - xVar z p * Real.cos ϑ ^ 2)))) := by
    rw [intervalIntegral.integral_of_le (by positivity), MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun ϑ hϑ => ?_)
    rw [smul_eq_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (hx.le)) (hc0 ϑ hϑ).le) (hs0 ϑ hϑ).le), mul_comm]
  have hB : ∫ ϑ in (0 : ℝ)..(π / 2),
      ((1 - (1 - xVar z p * Real.cos ϑ ^ 2)) ^ (α / 2 + 1) *
        (1 + (p ^ 2 - z ^ 2) / (1 - xVar z p * Real.cos ϑ ^ 2)) /
        Real.sqrt (((1 - xVar z p * Real.cos ϑ ^ 2) - sMinus z p) *
          (sPlus z p - (1 - xVar z p * Real.cos ϑ ^ 2))) *
        (2 * xVar z p * Real.cos ϑ * Real.sin ϑ)) =
      ∫ ϑ in (0 : ℝ)..(π / 2), 2 * Real.sqrt (kVar z p) * xVar z p ^ (α / 2 + 1) *
        (Real.cos ϑ ^ (α + 3) / Real.sqrt (1 - kVar z p * Real.sin ϑ ^ 2) *
          (1 + (p ^ 2 - z ^ 2) / (1 - xVar z p * Real.cos ϑ ^ 2))) := by
    rw [intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_of_le (by positivity), MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
      (fun ϑ hϑ => P1dIntegrand_subst α z p hp hz hx hϑ)
  rw [intervalIntegral.integral_const_mul] at hB
  have hy : 1 - yVar z p = kVar z p := by unfold yVar; ring
  have hall : ∫ s in sMinus z p..1, (1 - s) ^ (α / 2 + 1) * (1 + (p ^ 2 - z ^ 2) / s) /
      Real.sqrt ((s - sMinus z p) * (sPlus z p - s)) =
      2 * Real.sqrt (kVar z p) * xVar z p ^ (α / 2 + 1) *
        ∫ ϑ in (0 : ℝ)..(π / 2), (Real.cos ϑ ^ (α + 3) /
          Real.sqrt (1 - kVar z p * Real.sin ϑ ^ 2) *
          (1 + (p ^ 2 - z ^ 2) / (1 - xVar z p * Real.cos ϑ ^ 2))) := by
    rw [hA1, hchg, ← hA2, hB]
  unfold P1dLimb K_legendre
  rw [hy, hall]
  ring

/-- In the band, `P_α` equals the one-dimensional integral `P1dLimb`: the integrand of Eq. (197)
vanishes for `s₊ < s < 1` (`√` of a negative number), so the upper limit `1` may be replaced by
`s₊`. -/
private theorem band_P_alpha_eq_P1dLimb {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hpz : p < z)
    (h1 : z + p < 1) (hx : 0 < xVar z p) :
    P_alpha α z p = P1dLimb α z p := by
  have hz : 0 < z := hp.trans hpz
  have hs : 0 < z + p := by linarith
  have hsPle : sPlus z p ≤ 1 := by
    unfold sPlus
    nlinarith
  have hsM : sMinus z p = 1 - xVar z p := by unfold sMinus xVar; ring
  have hsMle : sMinus z p ≤ 1 := by rw [hsM]; linarith
  have hsMsP : sMinus z p ≤ sPlus z p := by
    unfold sMinus sPlus
    nlinarith [mul_pos hz hp]
  rw [Pizzetti.Exact.P_alpha_eq_s_integral_interior hα hp hpz h1.le]
  unfold P1dLimb
  rw [one_div]
  congr 1
  unfold Pizzetti.Exact.sKernel
  rw [intervalIntegral.integral_of_le hsMsP, intervalIntegral.integral_of_le hsMle]
  refine (MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
    (Set.Ioc_subset_Ioc_right hsPle) ?_).symm
  rintro s ⟨⟨hs1, _⟩, hs3⟩
  have hs4 : sPlus z p < s := lt_of_not_ge fun h => hs3 ⟨hs1, h⟩
  have hneg : (s - sMinus z p) * (sPlus z p - s) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  rw [Real.sqrt_eq_zero'.mpr hneg, div_zero]

/-- Eq. (197) in the band, as `P1dLimb` with the Legendre substitution. -/
private theorem band_P_alpha_eq_K_legendre {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hpz : p < z)
    (h1 : z + p < 1) (hz : 0 < z) (hx : 0 < xVar z p) :
    P_alpha α z p = -(2 * Real.sqrt (kVar z p) * xVar z p ^ (α / 2 + 1) / (α + 2)) *
      K_legendre α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) := by
  rw [band_P_alpha_eq_P1dLimb hα hp hpz h1 hx, band_P1dLimb_eq_K_legendre hp hz hx]


/-- In the band, `y = 1 - k < 0` and `0 < x < 1`.

Proof plan: `unfold yVar kVar xVar`; `k > 1 ⇔ x > 4zp ⇔ 1 - (z - p)² - 4zp = 1 - (z + p)² > 0`
(`div_lt_iff₀`, `nlinarith`); `x < 1` from `z ≠ p`; `x > 0` from `|z - p| < 1`. -/
theorem band_yVar_neg_xVar_mem {z p : ℝ} (hp : 0 < p) (hpz : p < z) (h1 : z + p < 1) :
    yVar z p < 0 ∧ 0 < xVar z p ∧ xVar z p < 1 := by
  have hz : 0 < z := hp.trans hpz
  have hzp : 0 < z - p := sub_pos.mpr hpz
  have hs : 0 < z + p := by linarith
  have h4 : 0 < 4 * z * p := mul_pos (mul_pos (by norm_num) hz) hp
  have hkey : xVar z p - 4 * z * p = 1 - (z + p) ^ 2 := by unfold xVar; ring
  have hpos : 0 < 1 - (z + p) ^ 2 := by nlinarith
  have hk : 1 < kVar z p := by
    unfold kVar
    rw [lt_div_iff₀ h4]
    linarith
  have hsq : 0 < (z - p) ^ 2 := pow_pos hzp 2
  have hy : yVar z p < 0 := by
    unfold yVar
    linarith
  have hx0 : 0 < xVar z p := by
    unfold xVar
    nlinarith [mul_pos hzp (by linarith : (0 : ℝ) < 1 - (z - p))]
  have hx1 : xVar z p < 1 := by
    unfold xVar
    linarith
  exact ⟨hy, hx0, hx1⟩

/-- **Substitution in the band.** For `0 < p < z`, `z + p < 1`, `1 - s = x cos² ϑ` maps
`ϑ ∈ [0, ϑ*]`, `sin² ϑ* = 1/k`, onto `[s₋, s₊]`; beyond `ϑ*` the Legendre integrand of
`K_legendre α q y x` is `0` in Lean (`√` of a negative number), so the whole `[0, π/2]`
integral is the truncated one.

Proof plan: `Pizzetti.Exact.P_alpha_eq_s_integral_interior hα hp hpz h1.le`; then follow
`Pizzetti.Limb.P1dLimb_eq_K_legendre` (Bartky.lean:226-334) with the pointwise identity
`Pizzetti.Limb.P1dIntegrand_subst` (Bartky.lean:157, valid for `ϑ ∈ (0, ϑ*)` where
`1 - k sin² ϑ > 0`: check that its proof only uses `0 < x` and positivity of `s₊ - s`), the
change of variables on `[0, ϑ*]` (`intervalIntegral.integral_comp_mul_deriv` or the
`MeasureTheory.integral_image_eq_integral_abs_deriv_smul` route used there), and
`intervalIntegral.integral_congr_ae`/`integral_Icc_eq_integral_Ioc` to show the integrand of
`K_legendre` vanishes on `(ϑ*, π/2]` (`Real.sqrt_eq_zero'.2`, `div_zero`, `zero_mul`). -/
theorem P_alpha_eq_K_legendre_band {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hpz : p < z)
    (h1 : z + p < 1) :
    P_alpha α z p = -(2 * Real.sqrt (kVar z p) * xVar z p ^ (α / 2 + 1) / (α + 2)) *
      K_legendre α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) := by
  have hz : 0 < z := hp.trans hpz
  have hx : 0 < xVar z p := (band_yVar_neg_xVar_mem hp hpz h1).2.1
  exact band_P_alpha_eq_K_legendre hα hp hpz h1 hz hx

/-- **Eq. (`eq:J`) in the band** with the truncated (`= Re 𝒦(y - i0)`) Bartky integral.

Proof plan: `P_alpha_eq_K_legendre_band`, `Pizzetti.Limb.K_legendre_eq_K_bartky`
(unconditional). -/
theorem P_alpha_eq_K_bartky_band {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hpz : p < z)
    (h1 : z + p < 1) :
    P_alpha α z p = -(2 * Real.sqrt (kVar z p) * xVar z p ^ (α / 2 + 1) / (α + 2)) *
      K_bartky α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) := by
  rw [P_alpha_eq_K_legendre_band hα hp hpz h1, K_legendre_eq_K_bartky]

/-- **The paper's statement** (line 537): `P_α = Φ · lim_{δ→0+} Re 𝒦(y - iδ)` in the band,
`Φ = -2√k x^{α/2+1}/(α+2)`, `𝒦` the complexified half-line integral
`Pizzetti.Limb.K_bartkyC`.

Proof plan: `P_alpha_eq_K_bartky_band`, `band_yVar_neg_xVar_mem`,
`Pizzetti.Limb.tendsto_re_K_bartkyC_sub_I (by linarith) (p ^ 2 - z ^ 2) hy hx1`
(Decomposition.lean:1910), `Filter.Tendsto.const_mul`. -/
theorem tendsto_P_alpha_band {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hpz : p < z)
    (h1 : z + p < 1) :
    Tendsto (fun δ : ℝ => -(2 * Real.sqrt (kVar z p) * xVar z p ^ (α / 2 + 1) / (α + 2)) *
        (K_bartkyC α (p ^ 2 - z ^ 2) (yVar z p - δ * Complex.I) (xVar z p)).re)
      (𝓝[>] 0) (𝓝 (P_alpha α z p)) := by
  obtain ⟨hy, _, hx1⟩ := band_yVar_neg_xVar_mem hp hpz h1
  have hT := tendsto_re_K_bartkyC_sub_I (by linarith : -3 < α) (p ^ 2 - z ^ 2) hy hx1
  rw [P_alpha_eq_K_bartky_band hα hp hpz h1]
  exact hT.const_mul _

end Pizzetti.Ext
