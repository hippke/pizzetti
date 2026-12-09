# Track 1 blueprint: interior series, polynomial form, error bound, cut-off

Paper: `/astro/papers/pizzetti_transit/paper.tex`, Sect. 2.1–2.2 (lines 131–188), Sect. 5.1–5.3
(lines 364–473), Appendix B (lines 713–728).
Lean: `/astro/pizzetti/lean/Pizzetti/Interior/{Polar,Moments,Series,Poly,Bound}.lean`.
Toolchain: Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1`.

## 0. Rules for proving agents

* **Never edit** `Pizzetti/Defs.lean`, `Pizzetti.lean`, `lakefile.toml`. Do not change any
  theorem *statement* in `Pizzetti/Interior/*.lean`. You may add helper lemmas (above the
  lemma that uses them) and add `import`s at the top of the file you work on.
* All declarations live in `namespace Pizzetti.Interior` (the `Pizzetti` definitions are visible).
  `open MeasureTheory Real Finset` is active: write `π` for `Real.pi`, `range` for
  `Finset.range`, and spell sets as `Set.Ioc`, `Set.Ico`, ….
* Build one file: `cd /astro/pizzetti/lean && lake build Pizzetti.Interior.Polar` (etc.).
  Quick check of one file: `lake env lean Pizzetti/Interior/Polar.lean`.
  Done = no `error`, no warnings other than `declaration uses 'sorry'` in lemmas you did not
  touch. Lines ≤ 100 characters (the `longLine` linter is on). No `autoImplicit`.
* `positivity` does **not** use hypotheses: for `0 ≤ α / 2` from `hα : 0 ≤ α` write
  `div_nonneg hα zero_le_two` or `by linarith`.
* Already proven in the skeleton (reuse them): `volume_real_occulterDisk`,
  `setIntegral_occulterDisk_translate`, `setIntegral_closedBall_zero_polar`,
  `betaCoeff_eq_choose`, `hasSum_betaCoeff_mul_pow`, `vVar_eq_inv` (`rfl`).
* Unfolding facts: `wVar z = 1 - z ^ 2`, `vVar z = (1 - z ^ 2)⁻¹ = (wVar z)⁻¹` (rfl),
  `epsDisk z u = (‖u‖ ^ 2 - z ^ 2) / wVar z`, `epsMax z p = (2 * z * p + p ^ 2) / wVar z`,
  `diskAvg z p f = (π * p ^ 2)⁻¹ * ∫ u in occulterDisk z p, f u`,
  `diskMoment z p m = diskAvg z p (fun u => epsDisk z u ^ m)`,
  `D_alpha α z p = diskAvg z p (fun u => (1 - ‖u‖ ^ 2) ^ (α / 2))` (real `rpow`),
  `S_M α z p M = wVar z ^ (α / 2) * ∑ m ∈ range (M + 1), betaCoeff α m * diskMoment z p m`,
  `B_M α z p M = wVar z ^ (α / 2) * |betaCoeff α (M + 1)| * diskMoment z p (M + 1)
     / (1 - epsMax z p)`.

### Verified Mathlib names (all `#check`ed against this toolchain)

| purpose | name |
|---|---|
| polar coordinates on `ℂ` | `Complex.integral_comp_polarCoord_symm`, `polarCoord_target`, `Complex.polarCoord_symm_apply`, `Complex.norm_polarCoord_symm` |
| translation | `integral_add_left_eq_self` (`∫ x, f (g + x) ∂μ = ∫ x, f x ∂μ`) |
| indicators | `integral_indicator`, `setIntegral_indicator`, `setIntegral_congr_fun` |
| Fubini | `setIntegral_prod` (needs `IntegrableOn f (s ×ˢ t) (volume.prod volume)`), `Measure.volume_eq_prod` |
| interval ↔ set | `intervalIntegral.integral_of_le`, `integral_Ioc_eq_integral_Ioo` |
| finite sums | `integral_finsetSum` (Bochner), `intervalIntegral.integral_finsetSum` |
| constants | `integral_const_mul`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_mul_const`, `setIntegral_const`, `measureReal_def` |
| integrability | `ContinuousOn.integrableOn_compact`, `Continuous.integrableOn_Icc`, `Continuous.intervalIntegrable`, `isCompact_closedBall` |
| FTC | `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `HasDerivAt.rpow_const`, `integral_pow` |
| trig integrals | `integral_cos` , `integral_cos_pow` (reduction, any `a b`), `Real.sin_two_pi`, `Real.sin_zero`, `Real.cos_add_two_pi`, `Real.sin_add_two_pi` |
| periodicity | `Function.Periodic.intervalIntegral_add_eq` (`∫ x in t..t+T = ∫ x in s..s+T`) |
| central binomial | `Nat.succ_mul_centralBinom_succ`, `Nat.centralBinom_eq_two_mul_choose` |
| rpow | `Real.mul_rpow`, `Real.rpow_natCast`, `Real.rpow_sub`, `Real.rpow_neg`, `Real.zero_rpow`, `Real.rpow_one`, `Real.rpow_zero`, `Real.sqrt_eq_rpow` (`√x = x ^ (1 / 2)`, no hypothesis), `Real.continuous_rpow_const`, `Real.rpow_lt_rpow_of_neg`, `Real.strictAntiOn_rpow_Ioi_of_exponent_neg`, `Real.monotoneOn_rpow_Ici_of_exponent_nonneg` |
| complex norm | `Complex.sq_norm` (`‖z‖^2 = normSq z`), `Complex.normSq_apply`, `Complex.normSq_add_mul_I`, `Complex.abs_re_le_norm`, `Complex.norm_real` |
| balls | `Metric.mem_closedBall`, `dist_eq_norm`, `Metric.closedBall_subset_closedBall'` (`ε₁ + dist x y ≤ ε₂ → closedBall x ε₁ ⊆ closedBall y ε₂`), `Complex.volume_closedBall` |
| series | `HasSum.mul_left`, `HasSum.tsum_eq`, `HasSum.summable`, `tsum_mul_left`, `hasSum_le`, `hasSum_geometric_of_lt_one`, `hasSum_nat_add_iff'`, `HasSum.tendsto_sum_nat`, `hasSum_sum_of_ne_finset_zero`, `Summable.of_nonneg_of_le`, `Summable.of_norm_bounded`, `summable_of_ratio_norm_eventually_le`, `hasSum_integral_of_summable_integral_norm`, `Filter.tendsto_add_atTop_nat` |
| set-integral bounds | `norm_setIntegral_le_of_norm_le_const` (`μ s < ∞ → (∀ x ∈ s, ‖f x‖ ≤ C) → ‖∫ x in s, f x ∂μ‖ ≤ C * μ.real s`), `setIntegral_mono_on`, `setIntegral_nonneg` |
| finset | `Finset.sum_range_succ`, `Finset.prod_range_succ`, `Finset.prod_pos`, `Finset.prod_eq_zero`, `Finset.sum_filter`, `Finset.sum_comm`, `Finset.mul_sum`, `Finset.sum_mul`, `Finset.sum_congr`, `Finset.sum_nonneg`, `Finset.abs_sum_le_sum_abs`, `add_pow` (`(x+y)^n = ∑ m ∈ range (n+1), x^m * y^(n-m) * n.choose m`) |
| ceil | `Nat.lt_ceil` (`n < ⌈a⌉₊ ↔ (n:α) < a`), `Nat.ceil_le` (`⌈a⌉₊ ≤ n ↔ a ≤ n`), `Nat.le_ceil` |
| powers | `Even.pow_nonneg`, `Even.pow_abs`, `abs_pow`, `pow_le_pow_left₀`, `Nat.choose_eq_zero_of_lt`, `Nat.choose_symm_of_eq_add` |
| binomial series | `Real.one_add_rpow_hasFPowerSeriesOnBall_zero`, `binomialSeries_apply`, `Ring.choose_eq_smul` (used in the proven lemmas) |

## 1. Dependency order / work packages

Each bullet is one Haiku task (one lemma, or a small group of lemmas in one file). Within a
level, tasks are independent and can run in parallel. A task may use any lemma above it, even
while that lemma is still `sorry`.

```
Level A (no internal deps; all parallel)
  Polar:   polarPt_eq_add_polarCoord_symm, continuous_polarPt, polarPt_add_two_pi,
           norm_polarPt_sq, mem_occulterDisk_iff, measurableSet_occulterDisk,
           isCompact_occulterDisk, occulterDisk_subset_stellarDisk, stellarDisk_eq_occulterDisk,
           volume_occulterDisk_lt_top, integrableOn_occulterDisk_of_continuous,
           continuous_one_sub_norm_sq_rpow, continuous_epsDisk_pow,
           integral_rho_mul_one_sub_sq_rpow
  Moments: integral_rho_pow, integral_cos_pow_two_pi_succ_succ, rho_mul_epsPolar_pow,
           cast_two_mul_sub, Gcoeff_pos, vVar_pos
  Series:  wVar_pos, wVar_mul_vVar, one_sub_norm_sq_eq, epsMax_nonneg, epsMax_lt_one_iff,
           betaCoeff_zero, betaCoeff_one, betaCoeff_succ, betaCoeff_two_mul_eq_zero,
           betaCoeff_ne_zero
  Poly:    vVar_mul_sq, sum_choose_mul_pow_eq, Acoeff_eq_sum_range, unoccultedFlux_quad
  Bound:   epsMax_strictMonoOn_z, epsMax_monotoneOn_p
Level B
  Polar:   epsDisk_polarPt (needs norm_polarPt_sq), occultedRegion_eq_occulterDisk,
           setIntegral_occulterDisk_polar_prod
  Moments: integral_cos_pow_two_pi_odd, integral_cos_pow_two_pi_even (need succ_succ)
  Series:  abs_epsDisk_le, epsMax_lt_one, betaCoeff_neg, abs_betaCoeff_succ_le,
           abs_betaCoeff_succ_div, sign_mul_betaCoeff_pos (all need betaCoeff_succ)
Level C
  Polar:   setIntegral_occulterDisk_polar_Ioo, P_alpha_eq_pi_mul_sq_mul_D_alpha
  Moments: integral_cos_pow_two_pi, angularAvg_cos_pow, integral_polar_monomial
  Series:  abs_epsDisk_lt_one, abs_betaCoeff_le_of_le, sign_mul_betaCoeff_eq_abs,
           summable_abs_betaCoeff_mul_pow, hasSum_rpow_on_occulter
Level D
  Polar:   setIntegral_occulterDisk_polar, then diskAvg_eq_polar, transitFlux_eq_interior
Level E
  Polar:   integral_stellarDisk_rpow -> unoccultedFlux_eq_integral
  Moments: integral_occulter_epsDisk_pow -> diskMoment_eq (Lemma 1)
Level F
  Moments: diskMoment_nonneg, diskMoment_pos, diskMoment_zero, diskMoment_one/two/three
  Series:  abs_diskMoment_le
  Poly:    D_alpha_zero, D_alpha_two, diskMoment_eq_sum_q
Level G
  Series:  summable_norm_betaCoeff_mul_diskMoment, hasSum_D_alpha (Theorem 1 core)
  Poly:    S_M_eq_poly, S_M_three_alpha_one, transitFlux_quad
Level H
  Series:  D_alpha_eq_tsum, tendsto_S_M, D_alpha_eq_S_M_of_even
  Poly:    quadFluxSeries_eq
  Bound:   hasSum_remainder, diskMoment_add_le, B_M_nonneg, hasSum_B_M, B_M_eq
Level I
  Bound:   remainder_sign -> abs_S_M_sub_D_alpha_le (Theorem 2) -> S_M_sub_D_alpha_mem,
           abs_S_M_sub_D_alpha_le_of_nonneg; B_M_monotoneOn_z, B_M_strictMonoOn_z,
           B_M_monotoneOn_p
Level J
  Bound:   abs_quadFluxSeries_sub_le, abs_seriesFlux_sub_le, fluxBound_monotoneOn_z
Level K
  Bound:   cor_cut_quad, cor_cut (Corollary 1)
```

Difficulty flags (consider Sonnet first): `setIntegral_occulterDisk_polar_Ioo` (Fubini),
`integral_occulter_epsDisk_pow` (Lemma 1 calculation), `hasSum_D_alpha` (term-by-term
integration), `S_M_eq_poly` (triple-sum reindexing), `B_M_strictMonoOn_z`.

---

## 2. Polar.lean

Definition: `polarPt z ρ φ = (z : ℂ) + ρ * (cos φ + sin φ * I)`.

* **polarPt_eq_add_polarCoord_symm**: `simp [polarPt, Complex.polarCoord_symm_apply]`.
* **continuous_polarPt**: `unfold polarPt; fun_prop` (uses `Complex.continuous_ofReal`,
  `Real.continuous_cos`, `continuous_fst/snd`).
* **polarPt_add_two_pi**: `simp [polarPt, Real.cos_add_two_pi, Real.sin_add_two_pi]`.
* **norm_polarPt_sq**: `rw [Complex.sq_norm]`; rewrite `polarPt z ρ φ` as
  `((z + ρ * cos φ : ℝ) : ℂ) + ((ρ * sin φ : ℝ) : ℂ) * I` (`push_cast; ring`), then
  `Complex.normSq_add_mul_I`; finish with `nlinarith [Real.sin_sq_add_cos_sq φ]` or
  `have := Real.sin_sq_add_cos_sq φ; ring_nf; ... linear_combination ρ ^ 2 * this`.
  Alternative: `simp [Complex.normSq_apply, polarPt]` then `linear_combination ρ^2 * sin_sq_add_cos_sq φ`.
* **epsDisk_polarPt**: `unfold epsDisk epsPolar; rw [norm_polarPt_sq]; ring`.
* **mem_occulterDisk_iff**: `simp [occulterDisk, Metric.mem_closedBall, dist_eq_norm]`.
* **measurableSet_occulterDisk**: `measurableSet_closedBall`. **isCompact_occulterDisk**:
  `isCompact_closedBall _ _`.
* **occulterDisk_subset_stellarDisk**: `Metric.closedBall_subset_closedBall'`; need
  `p + dist (z:ℂ) 0 ≤ 1`; `dist (z:ℂ) 0 = ‖(z:ℂ)‖ = |z| = z` (`dist_zero_right`,
  `Complex.norm_real`, `Real.norm_eq_abs`, `abs_of_nonneg hz`); `linarith`.
* **occultedRegion_eq_occulterDisk**: `Set.inter_eq_right.mpr (occulterDisk_subset_stellarDisk hz h)`.
* **stellarDisk_eq_occulterDisk**: `simp [stellarDisk, occulterDisk]`.
* **volume_occulterDisk_lt_top**: `simp [occulterDisk, Complex.volume_closedBall]` +
  `ENNReal.mul_lt_top` / or `(isCompact_occulterDisk z p).measure_lt_top`.
* **integrableOn_occulterDisk_of_continuous**:
  `hf.continuousOn.integrableOn_compact (isCompact_occulterDisk z p)`.
* **continuous_one_sub_norm_sq_rpow**:
  `(Real.continuous_rpow_const (div_nonneg hα zero_le_two)).comp (by fun_prop)`.
* **continuous_epsDisk_pow**: `unfold epsDisk; fun_prop`.
* **setIntegral_occulterDisk_polar_prod**: `rw [setIntegral_occulterDisk_translate,
  setIntegral_closedBall_zero_polar]`, then `congr 1; ext q;` and
  `rw [polarPt_eq_add_polarCoord_symm]` (or `simp [polarPt_eq_add_polarCoord_symm]`).
* **setIntegral_occulterDisk_polar_Ioo** (Fubini; harder):
  1. `rw [setIntegral_occulterDisk_polar_prod, Measure.volume_eq_prod,
     setIntegral_prod _ hint]`.
  2. `hint : IntegrableOn (fun q : ℝ × ℝ => q.1 * f (polarPt z q.1 q.2))
       (Set.Ioc 0 p ×ˢ Set.Ioo (-π) π) (volume.prod volume)`: the function is continuous
     (`by fun_prop` with `continuous_polarPt`/`hf.comp`), so
     `(hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
       (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioo_subset_Icc_self)`
     (after `rw [← Measure.volume_eq_prod]` if needed).
  3. Turn the outer `∫ ρ in Set.Ioc 0 p` into `∫ ρ in 0..p` with
     `intervalIntegral.integral_of_le hp` (reverse direction), and the inner
     `∫ φ in Set.Ioo (-π) π` into `∫ φ in (-π)..π` with
     `intervalIntegral.integral_of_le (by linarith [Real.pi_pos])` and
     `integral_Ioc_eq_integral_Ioo`.
* **setIntegral_occulterDisk_polar**: from `_Ioo`; for each `ρ`, the function
  `g φ = ρ * f (polarPt z ρ φ)` is `2π`-periodic (`polarPt_add_two_pi`);
  `(hper.intervalIntegral_add_eq (-π) 0)` gives `∫ in -π..-π+2π = ∫ in 0..0+2π`;
  normalize `-π + 2 * π = π` and `0 + 2 * π = 2 * π` with `ring_nf`/`show`.
  Use `congr 1; ext ρ` (or `intervalIntegral.integral_congr`) to work under the outer integral.
* **diskAvg_eq_polar**: `unfold diskAvg; rw [setIntegral_occulterDisk_polar z hp hf]`.
* **integral_rho_mul_one_sub_sq_rpow**: FTC with
  `F ρ = -(1 - ρ ^ 2) ^ (α / 2 + 1) / (α + 2)`.
  `HasDerivAt F (ρ * (1 - ρ^2) ^ (α/2)) ρ`: from `((hasDerivAt_id ρ).pow 2).const_sub 1`
  and `.rpow_const (Or.inr (by linarith : 1 ≤ α / 2 + 1))`, then `.neg.div_const`; simplify
  `α / 2 + 1 - 1 = α / 2` and the constant `(α/2+1) * 2 / (α+2) = 1` with `field_simp; ring`.
  Integrability: `Continuous.intervalIntegrable` (continuity via `Real.continuous_rpow_const`).
  Endpoints: `F 1 = 0` by `Real.zero_rpow (by linarith)`, `F 0 = -1/(α+2)` by `Real.one_rpow`.
* **integral_stellarDisk_rpow**: `rw [stellarDisk_eq_occulterDisk,
  setIntegral_occulterDisk_polar 0 zero_le_one (continuous_one_sub_norm_sq_rpow hα)]`; with
  `z = 0`, `‖polarPt 0 ρ φ‖ ^ 2 = ρ ^ 2` (from `norm_polarPt_sq`, `simp`), so the inner integrand
  is constant in `φ`: `intervalIntegral.integral_const` gives `2π * (ρ * (1-ρ^2)^(α/2))`;
  pull out `2π` (`intervalIntegral.integral_const_mul`) and apply
  `integral_rho_mul_one_sub_sq_rpow`. Note `(0:ℝ)` cast: `Complex.ofReal_zero`.
* **unoccultedFlux_eq_integral**: `rw [integral_finsetSum]` (integrability: each summand is
  `c i *` a continuous function on a compact set, use `integrableOn_occulterDisk_of_continuous`
  after `stellarDisk_eq_occulterDisk`), then `integral_const_mul`,
  `integral_stellarDisk_rpow (hα i hi)`, `unfold unoccultedFlux; rw [Finset.mul_sum]`,
  `Finset.sum_congr rfl`, `field_simp`/`ring`. `α i + 2 ≠ 0` from `hα i hi`.
* **P_alpha_eq_pi_mul_sq_mul_D_alpha**: `unfold P_alpha D_alpha diskAvg;
  rw [occultedRegion_eq_occulterDisk hz h]; field_simp` (`π * p^2 ≠ 0` by `positivity`).
* **transitFlux_eq_interior**: `unfold transitFlux unoccultedFlux`; rewrite every
  `P_alpha (α i) z p` with `P_alpha_eq_pi_mul_sq_mul_D_alpha` via `Finset.sum_congr`; then
  `rw [mul_inv, ...]`; the identity
  `(2π S)⁻¹ * ∑ c_i π p² D_i = p²/2 * (∑ c_i D_i) / S` holds also for `S = 0` (both sides `0`),
  so do **not** case split: `rw [← Finset.mul_sum]` to factor `π p²`, then
  `field_simp` may need `S ≠ 0`; if so use `by_cases hS : S = 0` and `simp [hS]` in that branch.

## 3. Moments.lean

* **integral_rho_pow**: `rw [integral_pow]; push_cast; ring_nf` (`0 ^ (n+2) = 0` via `simp`).
* **integral_cos_pow_two_pi_succ_succ**: `rw [integral_cos_pow]; simp [Real.sin_two_pi]`
  (boundary terms vanish).
* **integral_cos_pow_two_pi_odd**: induction on `k`. Base: `simp [integral_cos, Real.sin_two_pi]`.
  Step: `2 * (k+1) + 1 = (2*k+1) + 2` (`show ... ; ring_nf` or `rw [show 2*(k+1)+1 = (2*k+1)+2
  by ring]`), then `integral_cos_pow_two_pi_succ_succ`, `ih`, `mul_zero`.
* **integral_cos_pow_two_pi_even**: induction on `k`. Base: `simp` (`∫ 1 = 2π`). Step:
  `2*(k+1) = 2*k + 2`, apply `succ_succ`, `ih`, then the central-binomial identity
  `C(2k+2, k+1) = C(2k, k) * 2 (2k+1) / (k+1)`: from `Nat.succ_mul_centralBinom_succ k` and
  `Nat.centralBinom_eq_two_mul_choose` cast to `ℝ` (`exact_mod_cast`), then `field_simp; ring`.
* **integral_cos_pow_two_pi**: `rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩`
  (`l = k + k` resp. `2*k+1`); even: `rw [← two_mul]`, `integral_cos_pow_two_pi_even`,
  `Nat.mul_div_cancel_left`, `4^k = 2^(2k)` (`pow_mul`, `norm_num`); odd: `simp [Nat.not_even_iff_odd]`
  + `integral_cos_pow_two_pi_odd`.
* **angularAvg_cos_pow**: `rw [integral_cos_pow_two_pi]; split_ifs <;> field_simp`.
* **rho_mul_epsPolar_pow**: `unfold epsPolar; rw [div_pow, add_pow]`; `vVar z ^ m = (wVar z ^ m)⁻¹`
  (`vVar_eq_inv`, `inv_pow`); `Finset.mul_sum`; termwise (`Finset.sum_congr rfl`, `intro l hl`,
  `l ≤ m` from `Finset.mem_range`): `(2*z*ρ*cos φ)^l * (ρ^2)^(m-l) * ρ = 2^l z^l cos^l ρ^(2m-l+1)`
  — set `m = l + d` (`obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le`) so `2*(l+d) - l + 1 = l + 2*d + 1`
  (`omega`), then `ring`.
* **integral_polar_monomial**: inner integral: `intervalIntegral.integral_const_mul`
  (`a * ρ^(n+1)` is constant in `φ`); outer: `intervalIntegral.integral_mul_const`,
  `intervalIntegral.integral_const_mul`, `integral_rho_pow`. Normalize with `ring`.
* **cast_two_mul_sub**: `rw [Nat.cast_sub (by omega)]; push_cast; ring`.
* **integral_occulter_epsDisk_pow** (main computation):
  1. `rw [setIntegral_occulterDisk_polar z hp (continuous_epsDisk_pow z m)]`.
  2. Under both integrals rewrite `epsDisk z (polarPt z ρ φ) = epsPolar z ρ φ` and use
     `rho_mul_epsPolar_pow` (`simp_rw [epsDisk_polarPt, rho_mul_epsPolar_pow]`).
  3. Pull `vVar z ^ m` out, swap integral and finite sum twice
     (`intervalIntegral.integral_finsetSum`, integrability by `Continuous.intervalIntegrable`).
  4. Each term is `integral_polar_monomial` with `a = C(m,l) 2^l z^l`, `n = 2m - l`.
  5. Apply `integral_cos_pow_two_pi`; convert `∑ l ∈ range (m+1), if Even l then … else 0`
     into the `filter Even` sum via `Finset.sum_filter` (reverse direction).
  6. For each even `l ≤ m`: show
     `C(m,l) 2^l z^l (p^(2m-l+2)/((2m-l : ℕ)+2)) (2π C(l,l/2) (2^l)⁻¹)
       = π p² (Gcoeff m l z^l p^(2m-l))`;
     use `pow_add` (`p^(2m-l+2) = p^(2m-l) * p^2`), `cast_two_mul_sub`, `unfold Gcoeff`,
     positivity of `2m - l + 2`, then `field_simp; ring`.
* **diskMoment_eq**: `unfold diskMoment diskAvg; rw [integral_occulter_epsDisk_pow z hp.le];
  field_simp` (`π p² ≠ 0`).
* **Gcoeff_pos**: `unfold Gcoeff`; three positive factors: `Nat.choose_pos hl`,
  `Nat.choose_pos (Nat.div_le_self l 2)`, and `2 / (2m - l + 2) > 0` since `(l:ℝ) ≤ m`
  (`exact_mod_cast hl`); `positivity` after providing the denominator bound, or
  `div_pos two_pos (by linarith)`.
* **vVar_pos**: `unfold vVar; apply inv_pos.mpr; nlinarith`.
* **diskMoment_nonneg / diskMoment_pos**: `rw [diskMoment_eq z hp]`; `mul_nonneg`
  (`pow_nonneg (vVar_pos hz hz1).le`) and `Finset.sum_nonneg` (each term:
  `Gcoeff_pos` (from `Finset.mem_filter`, `Finset.mem_range`, `Nat.lt_succ_iff`),
  `pow_nonneg hz`, `pow_nonneg hp.le`). For `_pos`: `Finset.sum_pos'` with the witness `l = 0`
  (`Even 0` = `even_zero`).
* **diskMoment_zero/one/two/three**: `rw [diskMoment_eq z hp]`, then `decide`-free evaluation:
  `simp [Finset.sum_filter, Finset.sum_range_succ, Gcoeff, Nat.choose]`, then `norm_num; ring`.
  (`G_{1,0} = 1/2`, `G_{2,0} = 1/3`, `G_{2,2} = 1`, `G_{3,0} = 1/4`, `G_{3,2} = 2`.)
  `Even 1`, `Even 3` are false: `Nat.not_even_one`, `by decide`.

## 4. Series.lean

* **wVar_pos**: `unfold wVar; nlinarith`. **wVar_mul_vVar**: `rw [vVar_eq_inv]; exact mul_inv_cancel₀ hw`.
* **one_sub_norm_sq_eq**: `unfold epsDisk; field_simp; ring` (unfold `wVar` where needed).
* **epsMax_nonneg**: `unfold epsMax; positivity`-style: `div_nonneg (by positivity) (wVar_pos hz hz1).le`.
* **abs_epsDisk_le**: write `u = z + d` with `d = u - z`, `‖d‖ ≤ p` (`mem_occulterDisk_iff`).
  `‖u‖^2 - z^2 = 2 z d.re + ‖d‖^2`: `Complex.sq_norm`, `Complex.normSq_apply`, `u.re = z + d.re`,
  `u.im = d.im`, and `‖d‖^2 = d.re^2 + d.im^2`. Then
  `|2 z d.re + ‖d‖^2| ≤ 2 z ‖d‖ + ‖d‖^2 ≤ 2 z p + p^2` using `Complex.abs_re_le_norm`,
  `abs_add_le`, `abs_mul`, `pow_le_pow_left₀`. Divide by `wVar z > 0`: `abs_div`,
  `abs_of_pos`, `div_le_div_of_nonneg_right`.
* **epsMax_lt_one_iff**: `unfold epsMax; rw [div_lt_one (wVar_pos hz hz1)]; unfold wVar`;
  `2zp + p² < 1 - z² ↔ (z+p)^2 < 1 ↔ z + p < 1`; prove both directions with `nlinarith`.
* **epsMax_lt_one**: `(epsMax_lt_one_iff hz (by linarith) hp).2 h`.
* **abs_epsDisk_lt_one**: `(abs_epsDisk_le …).trans_lt (epsMax_lt_one …)`.
* **abs_diskMoment_le**: `unfold diskMoment diskAvg`; `abs_mul`, `|(πp²)⁻¹| = (πp²)⁻¹`;
  `norm_setIntegral_le_of_norm_le_const (volume_occulterDisk_lt_top z p)` with
  `C = epsMax z p ^ m` (pointwise: `abs_pow`, `pow_le_pow_left₀ (abs_nonneg _) (abs_epsDisk_le …)`),
  `volume_real_occulterDisk`, `field_simp`. (`Real.norm_eq_abs` converts `‖·‖` to `|·|`.)
* **betaCoeff_zero**: `simp [betaCoeff]`. **betaCoeff_one**: `simp [betaCoeff]; ring`.
* **betaCoeff_succ**: `unfold betaCoeff; rw [Finset.prod_range_succ, Nat.factorial_succ,
  pow_succ]; push_cast; field_simp; ring`.
* **betaCoeff_two_mul_eq_zero**: `unfold betaCoeff`; the product contains the factor `i = n`:
  `Finset.prod_eq_zero (Finset.mem_range.2 h) (by push_cast; ring)`; then `simp`.
* **betaCoeff_ne_zero**: `unfold betaCoeff`; nonzero factors: `(-1)^m ≠ 0`, factorial `≠ 0`,
  product `≠ 0` by `Finset.prod_ne_zero_iff.2` — `α/2 - i = 0 → α = 2 * i` contradicts `hev i`.
* **betaCoeff_neg**: induction from `m = 1` (`Nat.le_induction`): `β_1 = -(α/2) < 0`;
  step: `betaCoeff_succ`, factor `(m - α/2)/(m+1) > 0` for `m ≥ 1 > α/2`; `mul_neg_of_neg_of_pos`.
* **sign_mul_betaCoeff_pos**: set `k := ⌈α/2⌉₊`. Note `α/2 < m ↔ k ≤ m` when `α/2` is not a
  natural number (`Nat.ceil_le`, and `α/2 ≠ k` from `hev`, `Nat.le_ceil`). Induction from `k`
  (`Nat.le_induction`):
  base `m = k`: `(-1)^k * β_k = (∏_{i<k} (α/2 - i)) / k! > 0` because `(-1)^k * (-1)^k = 1`
  (`← pow_add`, `Even.neg_one_pow ⟨k, rfl⟩`) and every factor `α/2 - i > 0` for `i < k`
  (`Nat.lt_ceil`); `Finset.prod_pos`. Step: `betaCoeff_succ`, the ratio `(m - α/2)/(m+1) > 0`
  for `m ≥ k > α/2`; `mul_pos`.
* **sign_mul_betaCoeff_eq_abs**: `(-1)^k * β = |β|`: since `|(-1)^k| = 1`,
  `|β| = |(-1)^k * β| = (-1)^k * β` by `abs_of_pos (sign_mul_betaCoeff_pos …)`
  (`abs_mul`, `abs_pow`, `abs_neg`, `abs_one`, `one_pow`, `one_mul`).
* **abs_betaCoeff_succ_div**: `rw [betaCoeff_succ, abs_mul, abs_of_nonneg (ratio ≥ 0)]`,
  `field_simp [abs_ne_zero.2 hβ]`.
* **abs_betaCoeff_succ_le**: `rw [betaCoeff_succ, abs_mul]`; the ratio is in `[0, 1]`
  (`0 ≤ m - α/2` from `hm`, `m - α/2 ≤ m + 1` from `hα`); `mul_le_of_le_one_right`.
* **abs_betaCoeff_le_of_le**: `Nat.le_induction` on `n` from `m`, chaining
  `abs_betaCoeff_succ_le` (`α/2 ≤ n` from `hm` and `m ≤ n`).
* **summable_abs_betaCoeff_mul_pow**: `summable_of_ratio_norm_eventually_le hr1`;
  eventually (`Filter.eventually_atTop.2 ⟨⌈α/2⌉₊, fun n hn => _⟩`):
  `‖|β_{n+1}| r^{n+1}‖ ≤ r * ‖|β_n| r^n‖` — `Real.norm_eq_abs`, `abs_of_nonneg`, `pow_succ`,
  `abs_betaCoeff_succ_le hα (Nat.ceil_le.1 hn)`, `mul_le_mul_of_nonneg_right`, `nlinarith`.
* **hasSum_rpow_on_occulter**: let `ε := epsDisk z u`, `w := wVar z > 0` (`z < 1` from
  `h` and `hp`). `|ε| < 1` (`abs_epsDisk_lt_one`). `rw [one_sub_norm_sq_eq (ne_of_gt hw)]`,
  `Real.mul_rpow hw.le (by linarith [abs_lt.1 hε])`, then
  `(hasSum_betaCoeff_mul_pow α hε).mul_left (w ^ (α/2))`.
* **summable_norm_betaCoeff_mul_diskMoment**: `Summable.of_nonneg_of_le` with bound
  `|β_m| * epsMax z p ^ m` (`norm_mul`, `Real.norm_eq_abs`, `abs_diskMoment_le`,
  `mul_le_mul_of_nonneg_left`) and `summable_abs_betaCoeff_mul_pow hα (epsMax_nonneg …)
  (epsMax_lt_one …)`.
* **hasSum_D_alpha** (Theorem 1 core). Let `μ := volume.restrict (occulterDisk z p)`,
  `F m u := wVar z ^ (α/2) * (betaCoeff α m * epsDisk z u ^ m)`.
  1. `hF_int : ∀ m, Integrable (F m) μ` — continuous (`continuous_epsDisk_pow`, `fun_prop`)
     then `integrableOn_occulterDisk_of_continuous`.
  2. `hF_sum : Summable fun m => ∫ u, ‖F m u‖ ∂μ` — bound each by
     `wVar z ^ (α/2) * |β_m| * epsMax z p ^ m * (π p²)` (use `norm_setIntegral_le_of_norm_le_const`
     on `fun u => ‖F m u‖` together with `le_abs_self`, or `setIntegral_mono_on` against the
     constant and `setIntegral_const`), and `Summable.of_nonneg_of_le` +
     `(summable_abs_betaCoeff_mul_pow …).mul_left _ |>.mul_right _`.
  3. `hasSum_integral_of_summable_integral_norm hF_int hF_sum :
       HasSum (fun m => ∫ u, F m u ∂μ) (∫ u, ∑' m, F m u ∂μ)`.
  4. `∫ ∑' F = ∫ (1 - ‖u‖²)^(α/2)` by `setIntegral_congr_fun (measurableSet_occulterDisk z p)
     (fun u hu => (hasSum_rpow_on_occulter α hz hp.le h hu).tsum_eq)`.
  5. `∫ F m = wVar z ^ (α/2) * (β_m * (π p² * diskMoment z p m))` (`integral_const_mul`
     twice; `diskMoment = (πp²)⁻¹ ∫ ε^m` so `∫ ε^m = πp² ⟨ε^m⟩` by `field_simp`).
  6. Multiply by `(π p²)⁻¹` (`HasSum.mul_left`), `convert … using 1`, `ext m`, `field_simp`.
* **D_alpha_eq_tsum**: `rw [← (hasSum_D_alpha …).tsum_eq, tsum_mul_left]`.
* **tendsto_S_M**: `(hasSum_D_alpha …).tendsto_sum_nat` composed with
  `Filter.tendsto_add_atTop_nat 1`; `S_M = w^{α/2} * ∑ range (M+1)` → `Finset.mul_sum`.
* **D_alpha_eq_S_M_of_even**: `hasSum_D_alpha` with `α = 2n` (cast: `(2 * n : ℝ) ≥ 0`); the
  terms with `m ∉ range (M+1)` vanish (`betaCoeff_two_mul_eq_zero (by omega)`), so
  `hasSum_sum_of_ne_finset_zero` + `HasSum.unique` give `D = ∑ range (M+1)`;
  `unfold S_M; rw [Finset.mul_sum]`.

## 5. Poly.lean

* **vVar_mul_sq**: `have := wVar_mul_vVar hw; unfold wVar at *; linear_combination …`
  (`v (1 - z²) = 1 ⇒ v z² = v - 1`).
* **diskMoment_eq_sum_q**: from `diskMoment_eq z hp m`. Reindex the filtered sum
  `l ∈ filter Even (range (m+1))` by `q = m - l/2`:
  * cleanest: show both sides equal `∑ q ∈ range (M+1), if q ≤ m ∧ m ≤ 2q then T q else 0`,
    using `Finset.sum_bij_ne_zero` or `Finset.sum_nbij'` with maps `l ↦ m - l/2` and
    `q ↦ 2*(m - q)`; membership/inverse goals are `omega` after
    `obtain ⟨k, rfl⟩ : Even l` (`l = k + k`).
  * per term: `v^m z^{2(m-q)} = v^q (v z^2)^{m-q} = v^q (v - 1)^{m-q}` (`pow_mul`, `mul_pow`,
    `← pow_add`, `vVar_mul_sq hw`, `m = q + (m - q)`), and `p^(2m - 2(m-q)) = p^(2q)`
    (`congr 1; omega`).
* **sum_choose_mul_pow_eq**: write `m - q = d` (`obtain ⟨d, rfl⟩ : ∃ d, m = q + d`).
  RHS: `(v - 1)^d = ∑ i ∈ range (d+1), v^i (-1)^(d-i) C(d,i)` (`sub_eq_add_neg`, `add_pow`).
  LHS: terms with `j < q` vanish (`Nat.choose_eq_zero_of_lt`, since `q + d - j > d`), terms
  with `j > q + d` vanish by the `if`; reindex `j = q + i` (`Finset.sum_nbij'` or split
  `range (M+1)` via `Finset.range_eq_Ico` and `Finset.sum_Ico_consecutive`), and
  `C(d, q+d-(q+i)) = C(d, d-i) = C(d, i)` (`Nat.choose_symm`), `(-1)^(d-i)`.
* **Acoeff_eq_sum_range**: `unfold Acoeff; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]`
  or `rw [← Finset.sum_filter]` and `congr 1; ext m; simp [Finset.mem_Icc]; omega`.
* **S_M_eq_poly**: `unfold S_M aCoeff`; `congr 1` on the `w^{α/2}` factor (use
  `mul_eq_mul_left_iff` or `congr 1`); then
  LHS `= ∑_m β_m ∑_q [q ≤ m ≤ 2q] G p^{2q} v^q (v-1)^{m-q}` (`diskMoment_eq_sum_q`, valid since
  `m ≤ M` from `Finset.mem_range`) `= ∑_m ∑_q ∑_j [..] β_m G p^{2q} C(..)(-1)^{..} v^j`
  (`sum_choose_mul_pow_eq`, backwards). RHS `= ∑_j ∑_q ∑_m [...]` (`Acoeff_eq_sum_range`,
  `Finset.sum_mul`). Swap with `Finset.sum_comm` (twice) and match the `if`s:
  `[q ≤ m ∧ m ≤ 2q] * [max j q ≤ m] = [max j q ≤ m ∧ m ≤ 2q]` (`split_ifs`, `omega`, `ring`).
  (Exact-rational check of this identity for α ∈ {1, 1/2, 3, 7/3}, M ≤ 6 passed.)
* **S_M_three_alpha_one**: do **not** go through `S_M_eq_poly`. `unfold S_M`,
  `Finset.sum_range_succ` (4 terms), `betaCoeff` values `1, -1/2, -1/8, -1/16`
  (`betaCoeff_zero`, `betaCoeff_succ`, `norm_num`), `diskMoment_zero/one/two/three`,
  `Real.sqrt_eq_rpow`. Eliminate `z^2` by `vVar_mul_sq hw` (`v^2 z^2 = v (v-1)`,
  `v^3 z^2 = v^2 (v - 1)`): `linear_combination (…) * vVar_mul_sq hw` after `ring_nf`, or
  rewrite `z^2 = 1 - (vVar z)⁻¹`. Hand check (paper): the polynomial is correct.
* **D_alpha_zero**: `unfold D_alpha diskAvg; simp [Real.rpow_zero]`,
  `setIntegral_const`, `volume_real_occulterDisk`, `field_simp`.
* **D_alpha_two**: `(1 - ‖u‖²)^(2/2) = 1 - ‖u‖²` (`norm_num`, `Real.rpow_one`); then
  `1 - ‖u‖² = w - w ε` (`one_sub_norm_sq_eq`), so `D_2 = w (1 - ⟨ε⟩)`:
  `integral_sub`, `integral_const_mul`, `diskMoment_one`, `wVar_mul_vVar`. Or via
  `diskAvg_eq_polar` and direct polynomial integration. Result `1 - z² - p²/2`.
* **unoccultedFlux_quad**: `simp [unoccultedFlux, quadCoeff, quadAlpha, Fin.sum_univ_three]; ring`.
* **transitFlux_quad**: `rw [transitFlux_eq_interior _ _ _ hz hp h]`, `Fin.sum_univ_three`,
  `quadCoeff`, `quadAlpha` (`Matrix.cons_val_zero`, `Matrix.cons_val_one`, …), then
  `D_alpha_zero`, `D_alpha_two hz (by linarith) hp`, `unfold quadOmega`. Both sides are
  rational expressions in `S := 1 - u₁/3 - u₂/6`; `(2 ⋅ … )` denominators: the sum
  `∑ c_i/(α_i+2) = S/2`. If `S = 0` both sides equal `1` (`inv_zero`, `div_zero`), so either
  `by_cases hS : 1 - u₁/3 - u₂/6 = 0` then `field_simp; ring`, or `rw [div_eq_mul_inv]` and
  `ring_nf` keeping `S⁻¹` symbolic.
* **quadFluxSeries_eq**: `unfold quadFluxSeries quadLambda0 quadLambda1 quadATilde`,
  `rw [S_M_eq_poly 1 hp hw M]`, `(wVar z)^(1/2) = √(1 - z²)` (`Real.sqrt_eq_rpow`, `wVar`),
  `Finset.mul_sum`, then `ring`.

## 6. Bound.lean

* **hasSum_remainder**: `(hasSum_nat_add_iff' (M + 1)).2 (hasSum_D_alpha hα hz hp h)` gives
  `HasSum (fun k => f (k + (M+1))) (D - ∑ i ∈ range (M+1), f i)`; finish with
  `unfold S_M; rw [Finset.mul_sum]`.
* **diskMoment_add_le**: `unfold diskMoment diskAvg`, `mul_le_mul_of_nonneg_left _ (inv ≥ 0)`,
  `← integral_const_mul`, `setIntegral_mono_on` (integrability: `integrableOn_…_of_continuous`).
  Pointwise on the disk: `ε^{k+M+1} ≤ |ε|^{k} ε^{M+1} ≤ εmax^k ε^{M+1}` using `pow_add`,
  `le_abs_self`, `abs_pow`, `Even.pow_abs hM` (`|ε|^{M+1} = ε^{M+1}`),
  `Even.pow_nonneg hM`, `pow_le_pow_left₀ (abs_nonneg _) (abs_epsDisk_le …)`.
* **B_M_nonneg**: `unfold B_M`; `div_nonneg` (numerator: `Real.rpow_nonneg (wVar_pos).le`,
  `abs_nonneg`, `diskMoment_nonneg`; denominator: `sub_nonneg.2 (epsMax_lt_one …).le`).
* **hasSum_B_M**: `(hasSum_geometric_of_lt_one (epsMax_nonneg …) (epsMax_lt_one …)).mul_left c`,
  `convert … using 1`; `unfold B_M; field_simp`.
* **remainder_sign**: `HasSum.nonneg`-style: multiply `hasSum_remainder` by `σ := (-1)^⌈α/2⌉₊`
  (`HasSum.mul_left`); each term
  `σ * (w^{α/2} * (β_{k+M+1} ⟨ε^{k+M+1}⟩)) = w^{α/2} * (σ β) * ⟨…⟩ ≥ 0` by
  `sign_mul_betaCoeff_pos` (index `k + (M+1) > α/2`, cast with `push_cast; linarith`) and
  `diskMoment_nonneg`. Conclude with `hasSum_le` against `hasSum_zero`, or `HasSum.nonneg`.
* **abs_S_M_sub_D_alpha_le** (Theorem 2): let `σ` as above, `R := D - S_M`.
  1. `HasSum (fun k => w^{α/2} |β_{k+M+1}| ⟨ε^{k+M+1}⟩) (σ * R)` from `hasSum_remainder`
     `.mul_left σ` and `sign_mul_betaCoeff_eq_abs` termwise (`convert`, `ring`).
  2. `σ * R ≤ B_M` by `hasSum_le` against `hasSum_B_M`; termwise:
     `|β_{k+M+1}| ≤ |β_{M+1}|` (`abs_betaCoeff_le_of_le hα.le (by linarith) (by omega)`),
     `⟨ε^{k+M+1}⟩ ≤ εmax^k ⟨ε^{M+1}⟩` (`diskMoment_add_le`, `Even (M+1)` from `hM.add_one`),
     all factors nonnegative (`mul_le_mul`, `Real.rpow_nonneg`, `diskMoment_nonneg`).
  3. `|S_M - D| = |R| = σ * R`: `σ = ±1` (`neg_one_pow_eq_or ℝ`), `remainder_sign` gives
     `σ R ≥ 0`; `abs_sub_comm`, `abs_mul`, `|σ| = 1` → `|R| = |σ R| = σ R`.
* **S_M_sub_D_alpha_mem**: `⌈α/2⌉₊ = 1` (`Nat.ceil_eq_iff` with `0 < α/2 ≤ 1`), so
  `remainder_sign` gives `0 ≤ -(D - S_M)`; `α ≠ 2n` because `0 < α < 2` (case `n = 0` and
  `n ≥ 1` by `linarith` after `exact_mod_cast`); `α/2 < 1 ≤ M+1`. Upper bound from
  Theorem 2 with `le_abs_self`.
* **abs_S_M_sub_D_alpha_le_of_nonneg**: `by_cases hev : ∀ n : ℕ, α ≠ 2 * n`.
  If yes and `α > 0`: Theorem 2 (`α = 0` is excluded by `hev 0`). If not: `α = 2n` with
  `n < M + 1` (`hMα`), so `D_alpha_eq_S_M_of_even (by omega/exact_mod_cast)` gives
  `S_M - D = 0`; `simp` + `B_M_nonneg`.
* **B_M_eq**: `unfold B_M; rw [diskMoment_eq z hp]`;
  `w^{α/2} * v^{M+1} = w^{α/2 - (M+1)}` (`Real.rpow_sub (wVar_pos …)`, `Real.rpow_natCast`,
  `vVar_eq_inv`, `inv_pow`, `div_eq_mul_inv`); `ring_nf`/`field_simp`.
* **epsMax_strictMonoOn_z**: for `0 ≤ a < b < 1`:
  `(2ap + p²)/(1-a²) < (2bp + p²)/(1-b²)`: numerator strictly increases, denominator positive
  and strictly decreases: `div_lt_div_iff₀` + `nlinarith`.
* **epsMax_monotoneOn_p**: `div_le_div_of_nonneg_right` (numerator `2zp + p²` monotone for
  `p ≥ 0`: `nlinarith`).
* **B_M_monotoneOn_z**: use `B_M_eq` on `[0, 1-p)` (`z < 1`). Factors as functions of `z`:
  `|β|` constant ≥ 0; `w^{α/2-(M+1)}` positive, increasing (exponent `< 0` by `hMα`;
  `Real.rpow_le_rpow_of_exponent_nonpos` is not available — use
  `Real.strictAntiOn_rpow_Ioi_of_exponent_neg` composed with `z ↦ 1 - z²` antitone on `[0,1)`);
  the finite sum is monotone (each term `G z^l p^{…}`, `pow_le_pow_left₀`); `1/(1 - εmax)`
  positive and increasing (`epsMax_strictMonoOn_z`, `one_div_le_one_div_of_le`). Combine with
  `mul_le_mul` (all nonneg) / `div_le_div` ( `div_le_div₀` ).
* **B_M_strictMonoOn_z**: same, but `|β_{M+1}| > 0` (`betaCoeff_ne_zero hev`), the
  `w`-power factor is *strictly* increasing (`Real.rpow_lt_rpow_of_neg`), the sum is `> 0`
  (term `l = 0`, `Gcoeff_pos`, `p > 0`), hence a strict product inequality
  (`mul_lt_mul_of_pos_of_nonneg`-style or `calc` with `mul_lt_mul_of_pos_right` and
  `mul_le_mul`).
* **B_M_monotoneOn_p**: `p ∈ (0, 1-z)`. `unfold B_M`; `w^{α/2}` and `|β|` constant;
  `diskMoment z p (M+1)` monotone in `p` via `diskMoment_eq` (each `p^(2(M+1)-l)` monotone
  on `p ≥ 0`, coefficients `≥ 0`); `1/(1 - εmax)` monotone via `epsMax_monotoneOn_p`, with
  `εmax < 1` from `epsMax_lt_one` (`z + p < 1`).
* **abs_quadFluxSeries_sub_le**: `rw [transitFlux_quad u₁ u₂ hz hp h.le]`;
  `quadFluxSeries - F = -(p² Ω (u₁+2u₂)) (S_M - D_1)` (`unfold quadFluxSeries; ring`);
  `abs_mul`, `abs_neg`, `abs_pow`/`sq_abs`, then Theorem 2 at `α = 1`
  (`hev : ∀ n : ℕ, (1:ℝ) ≠ 2 * n` — `n = 0` gives `1 ≠ 0`, `n ≥ 1` gives `2n ≥ 2`; use
  `intro n hn; have : (2 * n : ℝ) = 1 := hn.symm; ` then parity: `norm_cast at this; omega`),
  `hMα : 1/2 < M + 1` (`positivity`/`linarith`), `mul_le_mul_of_nonneg_left`.
* **abs_seriesFlux_sub_le**: `rw [transitFlux_eq_interior s c α hz hp h.le]`, `unfold seriesFlux
  fluxBound`; difference `= p²/2 * (∑ c_i (D_i - S_i)) / S`; `abs_div`, `abs_mul`,
  `Finset.abs_sum_le_sum_abs`, termwise `|c_i (D_i - S_i)| ≤ |c_i| B_M(α_i)` via
  `abs_S_M_sub_D_alpha_le_of_nonneg (hα i hi) … (hMα i hi)` + `abs_sub_comm`;
  `div_le_div_of_nonneg_right` (denominator `|S| ≥ 0`; `S = 0` is harmless: `div_zero`).
* **fluxBound_monotoneOn_z**: `unfold fluxBound`; constant prefactor/denominator;
  `Finset.sum_le_sum` with `B_M_monotoneOn_z (hα i hi) hp (hMα i hi)`; `mul_le_mul_of_nonneg_left`,
  `div_le_div_of_nonneg_right`.
* **cor_cut_quad**: `intro z hz`; `z + p < 1` from `z ≤ zc < 1 - p`; chain
  `abs_quadFluxSeries_sub_le … ≤ p²|Ω||u₁+2u₂| B_M(z) ≤ p²|Ω||u₁+2u₂| B_M(zc) ≤ τ` using
  `B_M_monotoneOn_z (α := 1) zero_le_one hp (by positivity-ish)` with membership
  `⟨hz.1, lt_of_le_of_lt hz.2 hzc.2⟩`, `⟨hzc.1, hzc.2⟩`, and `hz.2`.
* **cor_cut**: same with `abs_seriesFlux_sub_le` and `fluxBound_monotoneOn_z`.

Optional stretch goal (not in skeleton): existence of the *largest* `z_c` — `B_M → ∞` as
`z → 1 - p` for `p > 0`, `β_{M+1} ≠ 0`, so `{z ∈ [0, 1-p) | bound ≤ τ}` is `[0, z_c]` when
`bound(0) ≤ τ`; take `z_c := sSup` and use continuity of `B_M` on `[0, 1-p)`.

## 7. Statement notes (deviations from the paper, all generalizations)

* Theorem 1 (`hasSum_D_alpha`, `D_alpha_eq_tsum`) assumes `0 ≤ α` instead of `α > 0`.
* Lemma 1 (`diskMoment_eq`) needs only `p > 0` (any real `z`; for `z² = 1` both sides use
  `v = 0⁻¹ = 0`). Non-negativity assumes `0 ≤ z < 1`, `0 < p` as requested.
* "α not an even integer" is encoded as `hev : ∀ n : ℕ, α ≠ 2 * n` (with `α > 0`).
* `⌈α/2⌉` is `⌈α / 2⌉₊` (`Nat.ceil`).
* Eq. (458) is stated with `|Ω|` (the paper's `Ω > 0` for physical laws).
* Eq. (462) and Corollary 1 (general) allow even-integer `α_i` (they contribute `B_M = 0`
  once `M + 1 > α_i/2`, and `S_M = D` exactly: `abs_S_M_sub_D_alpha_le_of_nonneg`).
* Corollary 1 takes any admissible `z_c ∈ [0, 1-p)` with bound `≤ τ` (the paper's
  "largest such `z_c`" is not needed for the conclusion).
