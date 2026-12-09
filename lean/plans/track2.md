# Track 2 blueprint: mean-value expansion, regrouping by powers of `p`, p-truncation bounds

Paper: `/astro/papers/pizzetti_transit/paper.tex`, Sect. 5.4 (lines 474–501).
Supplement: `/astro/pizzetti/pizzetti/docs/proofs/supplement.tex`, Sect. S1 (lines 72–112):
Prop. 1 (`prop:lagrange`, Eq. S5), Prop. 2 (`prop:abel`, Eqs. S8–S9), Sect. S1.1 (proof of Prop. 1).
Lean: `/astro/pizzetti/lean/Pizzetti/MeanValue/{Regroup,Remainder,AbelBound}.lean`
(import chain `Regroup → Remainder → AbelBound`).
Toolchain: Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1`, TauCeti at `/astro/TauCeti` (path dependency).

## 0. Rules for proving agents

* **Never edit** `Pizzetti/Defs.lean`, `Pizzetti.lean`, `lakefile.toml`, or files outside
  `Pizzetti/MeanValue/`. Do not change any theorem *statement*. You may add helper lemmas (above the
  lemma that uses them, in the same file) and add `import`s of Mathlib/TauCeti modules.
  Do **not** import `Pizzetti.Interior.*` (Track 1 runs in parallel; its results enter only as the
  hypotheses `MomentFormula`, `SeriesFormula`, see §6).
* All declarations live in `namespace Pizzetti.MeanValue`; `open Real Finset` (+ `MeasureTheory
  Filter Topology Metric` in Remainder/AbelBound) are active. Write `π`, `range`, `Set.Icc`, ….
* Build one file: `cd /astro/pizzetti/lean && lake build Pizzetti.MeanValue.Regroup` (etc.).
  Quick check: `lake env lean Pizzetti/MeanValue/Regroup.lean`.
  Done = no `error`, no warning other than `declaration uses 'sorry'` in lemmas you did not touch.
  Lines ≤ 100 characters. No `autoImplicit`. No `set_option maxHeartbeats` unless unavoidable.
* `positivity` does not use hypotheses. `ring_nf`/`field_simp` need the non-zero facts as hypotheses
  (`have hw : wVar z ≠ 0 := …`).
* Already proven in the skeleton: `iterLaplacian2D_zero`, `iterLaplacian2D_succ` (Δ outside),
  `iterLaplacian2D_succ'` (Δ inside), `fallingProd_zero`, `fallingProd_succ`,
  `betaCoeff_eq_fallingProd` (`rfl`), `lapCoeff_zero_zero`, `lapCoeff_of_lt`, `T_op_zero`,
  `diskAvg_eq_ballAvg` (`rfl`), `prop_abel` (from `prop_abel_general`).
* Unfolding facts: `wVar z = 1 - z ^ 2`, `vVar z = (1 - z ^ 2)⁻¹` (so `vVar z = (wVar z)⁻¹` is `rfl`),
  `diskAvg z p f = (π * p ^ 2)⁻¹ * ∫ u in occulterDisk z p, f u`,
  `occulterDisk z p = Metric.closedBall (z : ℂ) p`,
  `D_alpha α z p = diskAvg z p (fun u => (1 - ‖u‖ ^ 2) ^ (α / 2))` (real `rpow`),
  `betaCoeff α m = (-1) ^ m * (∏ i ∈ range m, (α / 2 - i)) / m!`,
  `Gcoeff m l = C(m,l) * C(l, l/2) * (2 / (2 * m - l + 2))` (real subtraction in the last factor),
  `circleMap c R θ = c + R * exp (θ * I)` (`rfl`, so `circleAvg c ρ f = Real.circleAverage f c ρ`
  should be `rfl` / `simp [circleAvg, Real.circleAverage_def, circleMap, smul_eq_mul]`).
* Model-tier hints: **[H]** Haiku should manage, **[S]** Sonnet, **[O]** Opus-level (analysis
  plumbing with several moving parts). Escalate H → S → O after two failed attempts.

### Verified names (all `#check`ed against this toolchain)

| purpose | name |
|---|---|
| Green (flux form) | `TauCeti.Green.green_ac_flux` (import `TauCeti.Analysis.Green.IndexOne`) |
| filled hull of a circle | `TauCeti.filledHull_sphere (x) (hr : 0 ≤ r) : filledHull (sphere x r) = closedBall x r` |
| circle image | `Complex.image_circleMap_uIcc c R : circleMap c R '' uIcc 0 (2π) = sphere c abs R` (TauCeti) |
| AC of circle | `TauCeti.absolutelyContinuousOnInterval_circleMap c R a b` |
| winding number 1 | `TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt (hw : dist w c < R)` |
| polar Fubini (annulus/disk) | `TauCeti.integral_annulus_eq_integral_circleMap (ha : 0 ≤ a) (hab) (hf : IntegrableOn f {z \| a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b})` : `∫ = ∫ r in a..b, r • ∫ θ in -π..π, f (circleMap z₀ r θ)` |
| radial derivative of disc integral | `MeasureTheory.IntegrableOn.hasDerivAt_integral_ball` (TauCeti `…Integral.Disc`) |
| Mathlib circle mean | `Real.circleAverage`, `Real.circleAverage_def`, `Real.circleAverage_eq_integral_add η`, `Real.ContinuousOn.circleAverage (hf : ContinuousOn f {z \| ‖z - c‖ ∈ s}) (hs : ∀ r ∈ s, 0 ≤ r)`, `Real.circleAverage_mono_on_of_le_circle`, `Real.circleAverage_const` |
| circle derivative | `deriv_circleMap c R θ : deriv (circleMap c R) θ = circleMap 0 R θ * I` |
| balls | `Metric.closedBall_sdiff_sphere` (closedBall \ sphere = ball), `MeasureTheory.Measure.addHaar_closedBall_ae_eq_ball`, `setIntegral_congr_set`, `convex_closedBall`, `Convex.isPreconnected`, `isCompact_closedBall`, `Metric.closedBall_subset_ball` |
| Mathlib Laplacian | `InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane f : Δ f = fun x => iteratedFDeriv ℝ 2 f x ![1,1] + iteratedFDeriv ℝ 2 f x ![I,I]`, `iteratedFDeriv_two_apply f z m = fderiv ℝ (fderiv ℝ f) z (m 0) (m 1)` |
| derivatives | `Filter.EventuallyEq.fderiv_eq`, `fderiv_clm_apply`, `fderiv_const_mul`, `ContDiffOn.fderiv_of_isOpen (hf) (hs : IsOpen s) (hmn : m + 1 ≤ n)`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.norm_sq`, `fderiv_norm_sq_apply x : fderiv ℝ (‖·‖^2) x = 2 • innerSL ℝ x`, `Complex.inner w z = (z * conj w).re`, `contDiff_norm_sq ℝ`, `ContDiffAt.rpow_const_of_ne`, `Real.contDiffAt_rpow_const_of_ne` |
| differentiation under ∫ | `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le` |
| FTC / MVT | `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hab) (ContinuousOn f (Icc a b)) (∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (IntervalIntegrable f')`, `intervalIntegral.integral_hasDerivAt_right`, `exists_deriv_eq_slope`, `eq_of_has_deriv_right_eq` |
| interval integrals | `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_comp_mul_left f (hc : c ≠ 0)`, `intervalIntegral.integral_comp_mul_deriv`, `Function.Periodic.intervalIntegral_add_eq`, `integral_cos_pow` (reduction), `integral_pow` |
| logs | `Real.continuous_mul_log` (`x * log x` continuous on ℝ), `Real.log_div`, `Real.log_nonneg` |
| mean value / IVT | `exists_eq_const_mul_setIntegral_of_nonneg`, `IsPreconnected.intermediate_value`, `IsCompact.exists_isMinOn`, `IsCompact.exists_isMaxOn`, `IsCompact.exists_bound_of_continuousOn` |
| polar on ℂ | `Complex.integral_comp_polarCoord_symm f : ∫ p in polarCoord.target, p.1 • f (polarCoord.symm p) = ∫ p, f p`, `Complex.polarCoord_symm_apply`, `TauCeti.add_polarCoord_symm_eq_circleMap`, `integral_add_left_eq_self`, `integral_neg_eq_self`, `setIntegral_prod` |
| special functions | `Real.hasDerivAt_arcsin (h₁ : x ≠ -1) (h₂ : x ≠ 1)`, `Real.arcsin_eq_pi_div_two_sub_arccos`, `Real.hasDerivAt_sqrt (hx : x ≠ 0)`, `Real.sqrt_eq_rpow`, `Real.mul_rpow`, `Real.rpow_sub`, `Real.rpow_natCast`, `Real.continuousAt_rpow_const x q (h : x ≠ 0 ∨ 0 ≤ q)` |
| series | `HasSum.prod_fiberwise`, `HasSum.sigma`, `summable_sigma_of_nonneg`, `summable_prod_of_nonneg`, `Function.Injective.hasSum_iff`, `Summable.sum_add_tsum_nat_add k hf : ∑ i ∈ range k, f i + ∑' i, f (i + k) = ∑' i, f i`, `Summable.of_nonneg_of_le`, `summable_pow_mul_geometric_of_norm_lt_one`, `tsum_nonpos`, `HasSum.unique`, `ge_of_tendsto`, `tendsto_nhdsWithin_of_tendsto_nhds` |
| finsets | `Finset.sum_range_succ`, `Finset.sum_range_succ'` (shift), `Finset.sum_Ico_eq_sum_range`, `Finset.range_eq_Ico`, `Finset.prod_range_succ`, `Nat.cast_choose K (h : a ≤ b)`, `Nat.choose_eq_zero_of_lt`, `Nat.succ_sub_one`, `Function.iterate_succ_apply'` |

## 1. Mathematical route (read once)

**Laplacian.** `laplacian2D f u = ∂₁(∂₁f)(u) + ∂_I(∂_I f)(u)` with `∂_e g(u) = fderiv ℝ g u e`. It is
exactly the divergence `fderiv X z 1 + fderiv Y z I` of `(X, Y) = (∂₁f, ∂_I f)` in
`green_ac_flux`, so Green needs no conversion. For radial `F(u) = g(s)`, `s = ‖u‖²`:
`∂₁F = 2 Re(u) g'(s)`, `∂₁∂₁F = 2g'(s) + 4 Re(u)² g''(s)` (same with `Im`), so
`ΔF = 4 (s g''(s) + g'(s))` (`laplacian2D_comp_normSq`).

**Closed form of Δⁿ (1-s)^γ** (no power series needed). Put `e_{n,k}(s) = s^k (1-s)^{γ-n-k}`
(`lapBasis`) and `θ = γ-n-k`. Then
`Δ e_{n,k} = 4 [k² e_{n+1,k-1} − θ(2k+1) e_{n+1,k} + θ(θ−1) e_{n+1,k+1}]` (`laplacian2D_lapBasis`),
so `Δⁿ (1-s)^γ = ∑_{k ≤ n} c_{n,k} e_{n,k}` with
`c_{n,k} = 4ⁿ (−1)^{n+k} C(n,k) (n!/k!) F(γ, n+k)`, `F(γ, m) = γ(γ−1)⋯(γ−m+1)` (`lapCoeff`,
`fallingProd`). The induction step is the three-term recurrence `lapCoeff_succ`, which after
factoring `4ⁿ (−1)^{n+k+1} (n!/k!) F(γ, n+k+1)` is the integer identity
`(k+1) C(n,k+1) + (2k+1) C(n,k) + k C(n,k−1) = (n+1) C(n+1,k)` (`choose_threeTerm`).
(Checked symbolically for n ≤ 4 and in exact arithmetic for n ≤ 6, k ≤ 9.)

**Identification with T_n.** At `u = z` (real, `0 ≤ z < 1`): `e_{n,k}(z²) = z^{2k} w^γ v^{n+k}`, and
`c_{n,k} = 4ⁿ n! (n+1)! β_{n+k}(α) G_{n+k,2k}` for `γ = α/2`, `k ≤ n`
(`lapCoeff_eq_betaCoeff_mul_Gcoeff`; both sides equal
`4ⁿ (−1)^{n+k} n!² F(γ,n+k) / (k!² (n−k)!)`). With `m = n + k` this is
`T_n = (p²/4)ⁿ/(n!(n+1)!) Δⁿ f(z)` (`T_n_eq_iterLaplacian2D`).

**Prop. 1** (supplement S1.1). `m_f(ρ)` = circle mean. Green: `2πρ m_f'(ρ) = ∫_{B_ρ} Δf =
2π ∫₀^ρ s m_{Δf}(s) ds`. Both `m_f` and `f(c) + 𝒯 m_{Δf}` are continuous on `[0, ρ]`, agree at 0 and
have equal derivatives on `(0, ρ)` ⇒ `m_f = f(c) + 𝒯 m_{Δf}`. **Avoid the explicit kernel**:
induct on `N` with the *bounds* statement (`circleAvg_sub_sum_bounds`): if `mn ≤ Δ^{N+1}f ≤ mx` on
`B̄_ρ`, then `m_f(ρ) − ∑_{j≤N} a_j ρ^{2j} Δʲf(c) ∈ [mn, mx] · a_{N+1} ρ^{2N+2}`,
`a_j = 1/(4ʲ j!²)`, using `𝒯` monotone and `𝒯 s^{2j} = ρ^{2j+2}/(2j+2)²`,
`a_j/(2j+2)² = a_{j+1}`. Area mean `⟨f⟩ = (2/p²) ∫₀^p ρ m_f(ρ) dρ` turns `a_j ρ^{2j}` into
`(p²/4)ʲ/(j!(j+1)!)`. Then min/max on the compact disk + IVT on the connected disk give ξ.

**Signs** (`0 < γ < 1`, `n ≥ 1`): `(−1)^m F(γ,m) < 0` for `m ≥ 1` ⇒ `c_{n,k} < 0`; `e_{n,k}` is
`≥ 0` and non-decreasing in `s ∈ [0,1)` because `γ−n−k < 0`. Hence `Δⁿf ≤ 0` and decreasing in `r`.

**Prop. 2 without Abel's theorem.** `a_n = T_n(z,1)`, so `T_n(z,p) = a_n (p²)ⁿ`. For `t < t₁`,
`S_N(t) − D(t) = −∑_{n>N} a_n tⁿ ≥ 0`. Continuity of `D` in `p` gives `S_M(t₁) ≥ D(t₁)` for every
`M`. For `M > N`: `∑_{N<n≤M} |a_n| tⁿ ≤ (t/t₁)^{N+1} ∑_{N<n≤M} |a_n| t₁ⁿ =
(t/t₁)^{N+1}(S_N(t₁) − S_M(t₁)) ≤ (t/t₁)^{N+1}(S_N(t₁) − D(t₁))`; let `M → ∞`.

**Eq. S9.** Substitute `u = 1 − w`, `w = ρ e^{iψ}` (polar about 0): the disk `|u−(1−q)| ≤ q` becomes
`|w − q| ≤ q ⇔ ρ ≤ 2q cos ψ`, `|ψ| < π/2`; `1 − |u|² = ρ(2cos ψ − ρ)`. With `ρ = t cos ψ` the
integral factorises: `∫ √(1−r²) dA = (∫_{−π/2}^{π/2} cos³ψ dψ) · J(q) = (4/3) J(q)`,
`J(q) = ∫₀^{2q} t √(t(2−t)) dt = arccos(1−2q)/2 + (2q − 1 − 8q(1−q)/3) √(q(1−q))`
(antiderivative, with `s = t − 1`: `−(1−s²)^{3/2}/3 + (s√(1−s²) + arcsin s)/2`). Dividing by `πq²`
gives Eq. S9 (checked numerically to 1e−15 for q ∈ {0.1, 0.3, 0.5, 0.8}).

## 2. Regroup.lean — work packages

Order: A → B → C → D → E → F. Lemmas inside a package are listed in dependency order.

### A. Calculus of `laplacian2D` (analysis plumbing)

* `laplacian2D_congr_of_eventuallyEq` **[H]**: `h.eventually_nhds` gives `∀ᶠ v in 𝓝 u, f =ᶠ[𝓝 v] g`;
  hence `(fun v => fderiv ℝ f v e) =ᶠ[𝓝 u] (fun v => fderiv ℝ g v e)` (`Filter.EventuallyEq.fderiv_eq`
  on each `v`, then `congrArg (· e)`); apply `Filter.EventuallyEq.fderiv_eq` again; `unfold
  laplacian2D; rw [...]`.
* `laplacian2D_eqOn_of_eqOn` **[H]**: for `u ∈ U`, `f =ᶠ[𝓝 u] g` from
  `Filter.eventuallyEq_of_mem (hU.mem_nhds hu) h`; apply previous lemma.
* `laplacian2D_add`, `laplacian2D_const_mul`, `laplacian2D_sum` **[S]**: from `ContDiffAt ℝ 2 f u`
  get `∀ᶠ v in 𝓝 u, DifferentiableAt ℝ f v` (`hf.eventually` / `ContDiffAt.eventually` with
  `ContDiffAt.differentiableAt (by norm_num)` on `hf.of_le`), so
  `(fun v => fderiv (f+g) v e) =ᶠ (fun v => fderiv f v e + fderiv g v e)` (`fderiv_add`). The maps
  `v ↦ fderiv f v e` are differentiable at `u` (`(hf.fderiv_right (le_refl _)).differentiableAt` then
  `.clm_apply (differentiableAt_const e)`). Conclude with `fderiv_add` again. `laplacian2D_sum`
  by `Finset.induction_on` from `laplacian2D_add` (+ `ContDiffAt.sum`), base case `fderiv_const`.
* `laplacian2D_eq_laplacian` **[S]**: `rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
  iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]`; `simp` the `![…] 0` entries; then
  `fderiv ℝ (fun v => fderiv ℝ f v e) u = (fderiv ℝ (fderiv ℝ f) u).flip e`-style: use
  `fderiv_clm_apply (hc : DifferentiableAt (fderiv f) u) (differentiableAt_const e)` and
  `fderiv_const`.
* `contDiffOn_laplacian2D` **[S]**: `ContDiffOn.fderiv_of_isOpen hf hU` (twice, with `m + 1 ≤ n`
  goals closed by `le_refl`/`add_le_add_left`/`norm_num`), then `.clm_apply contDiffOn_const`, then
  `.add`. `contDiffOn_iterLaplacian2D` **[H]**: induction on `n` using `iterLaplacian2D_succ'` and
  `contDiffOn_laplacian2D` (rewrite `k + 2*(n+1) = (k + 2) + 2*n` by `push_cast; ring` in
  `WithTop ℕ∞`, or prove a `Nat` version first).
* `laplacian2D_comp_normSq` **[O]**: chain rule. `hasStrictFDerivAt_norm_sq`/`fderiv_norm_sq_apply`
  give `fderiv ℝ (fun v => g (‖v‖^2)) v e = deriv g (‖v‖^2) * (2 * ⟪v, e⟫)` near `u`; with
  `Complex.inner`, `⟪v, 1⟫ = v.re`, `⟪v, I⟫ = v.im` (`simp [Complex.inner]`). So
  `X v = 2 * v.re * deriv g (‖v‖^2)` eventually; differentiate again (product rule,
  `Complex.reCLM`, chain rule for `deriv g ∘ ‖·‖²`) and sum: `4 (re² + im²) g'' + 4 g'` and
  `re² + im² = ‖u‖²` (`Complex.sq_norm`, `Complex.normSq_apply`). Needs `g` differentiable near `s`
  and `deriv g` differentiable at `s`: from `ContDiffAt ℝ 2 g s` via `hg.eventually`,
  `ContDiffAt.differentiableAt`, and `hg.derivative`-style lemmas
  (`ContDiffAt.iterate_deriv`/`contDiffAt_succ_iff_hasFDerivAt`). Write `g` and `deriv g` facts as
  separate `have`s.

### B. Paper Eq. (488), monomials

* `laplacian2D_one_sub_normSq_rpow` **[S]**: apply `laplacian2D_comp_normSq` with
  `g s = (1 - s) ^ θ` (`ContDiffAt` from `ContDiffAt.rpow_const_of_ne` with `1 - s ≠ 0` since
  `s = ‖u‖² < 1`). `deriv g s = -θ (1-s)^{θ-1}`, `deriv (deriv g) s = θ(θ-1)(1-s)^{θ-2}`
  (`HasDerivAt.rpow_const`; for `deriv (deriv g)` show `deriv g =ᶠ[𝓝 s] fun s => -θ (1-s)^{θ-1}` and
  use `Filter.EventuallyEq.deriv_eq`). Algebra: `s = 1 - (1-s)`, `(1-s)^{θ-1} = (1-s)^{θ-2}(1-s)`
  (`Real.rpow_sub_one`/`Real.rpow_add` with `0 < 1-s`), then `ring`.
* `laplacian2D_const_mul_normSq_pow` **[S]**: `funext u`; `g s = c * s^k` is a polynomial (`ContDiff`
  everywhere); `deriv` via `deriv_const_mul`, `deriv_pow`; then `4(s·c k(k−1)s^{k−2} + c k s^{k−1}) =
  c 4k² s^{k−1}`: split `k = 0`, `k = 1`, `k = j + 2` and `ring`.
* `iterLaplacian2D_const_mul_normSq_pow` **[H]**: induction on `n` (generalising `c`), using
  `iterLaplacian2D_succ` and the previous lemma with `c' = c * 4^n (m!/(m−n)!)²`, `k = m − n`;
  arithmetic: `(m − n)! = (m − n) · (m − n − 1)!` (`Nat.factorial_succ` after writing
  `m − n = (m − n − 1) + 1`), `push_cast`, `field_simp`, `ring`.
* `iterLaplacian2D_norm_pow` **[H]**: `‖v‖^(2m) = 1 * (‖v‖^2)^m` (`pow_mul`), then the previous
  lemma with `c = 1`. `iterLaplacian2D_norm_pow_of_lt` **[H]**: iterate down to `n = m`, then one more
  step gives the factor `(0:ℝ)^2 = 0`; then `laplacian2D` of the zero function is 0
  (`fderiv_const`), and stays 0.

### C. Closed form of `Δⁿ (1 − r²)^γ`

* `choose_threeTerm` **[H]**: cases `k = 0` (`simp`, `Nat.choose_one_right`) and `k = j + 1`;
  use `Nat.succ_mul_choose_eq`, `Nat.choose_succ_succ`, `Nat.choose_mul_succ_eq` and `ring`/`omega`
  style rewriting; or cast to `ℚ` and use `Nat.cast_choose` with case `k ≤ n` / `k = n + 1` /
  `k > n + 1` (all terms vanish via `Nat.choose_eq_zero_of_lt`).
* `lapCoeff_succ` **[S]**: unfold `lapCoeff`; rewrite `fallingProd γ (n+k+1)` with
  `fallingProd_succ` so every term carries `fallingProd γ (n+k−1)` (case `k = 0` separately: then the
  `if` is `0` and only two terms). Factor
  `4ⁿ (−1)^{n+k+1} (n!/k!) F(γ, n+k+1)`; the remaining factor is `choose_threeTerm` cast to `ℝ`
  (`exact_mod_cast`). Practical recipe: `rcases k with _ | j`, `simp only [...]`, `push_cast`,
  `rw [Nat.factorial_succ]`, `field_simp`, then `linear_combination (…) * (choose_threeTerm n k)`.
* `contDiffAt_lapBasis` **[H]**: product of `(contDiff_norm_sq ℝ).contDiffAt.pow k` and
  `ContDiffAt.rpow_const_of_ne` (base `1 - ‖u‖^2 ≠ 0` from `hu`).
* `laplacian2D_lapBasis` **[S]**: `laplacian2D_comp_normSq` with `g s = s^k (1-s)^θ`, `θ = γ − n − k`
  (`lapBasis γ n k = fun u => g (‖u‖^2)` by `funext; rfl`). Compute `g'`, `g''` with
  `HasDerivAt.mul`, `HasDerivAt.pow`, `HasDerivAt.rpow_const`; then rewrite the right-hand
  `lapBasis γ (n+1) (k−1)` etc. (`push_cast`; the exponents `γ − (n+1) − (k−1)`, `γ−(n+1)−k`,
  `γ−(n+1)−(k+1)` equal `θ`, `θ−1`, `θ−2`). Split `k = 0` (first term has factor `k² = 0`) and
  `k = j+1`. Final step: `Real.rpow_sub`/`Real.rpow_natCast` to express `(1−s)^{θ−1}`,
  `(1−s)^{θ−2}` through `(1−s)^θ` and `field_simp; ring`. Expect ~60 lines.
* `sum_threeTerm_regroup` **[H]**: induction on `n` with `Finset.sum_range_succ`; or expand both
  sides with `Finset.sum_add_distrib` and shift indices with `Finset.sum_range_succ'`
  (`A 0 = 0` kills the `e (0 − 1) = e 0` term).
* `iterLaplacian2D_powerLaw` **[S]**: induction on `n`. Base: `lapCoeff_zero_zero`, `lapBasis γ 0 0 u
  = (1 − ‖u‖²)^γ` (`simp [lapBasis]`). Step at `u ∈ ball 0 1`: `iterLaplacian2D_succ`; replace the
  inner function on the open ball (`laplacian2D_eqOn_of_eqOn isOpen_ball IH`), `laplacian2D_sum`
  (smoothness: `contDiffAt_lapBasis`), `laplacian2D_const_mul`, `laplacian2D_lapBasis`, then
  `sum_threeTerm_regroup` with `a = lapCoeff γ n`, `A k = 4k²`, `B k = −4(γ−n−k)(2k+1)`,
  `C k = 4(γ−n−k)(γ−n−k−1)`, `e j = lapBasis γ (n+1) j u`, and `lapCoeff_succ` termwise
  (`Finset.sum_congr`; the `if`s match because `lapCoeff γ n k = 0` for `k > n`, `lapCoeff_of_lt`).

### D. Identification with `T_n`

* `lapCoeff_eq_betaCoeff_mul_Gcoeff` **[S]**: unfold; `Gcoeff (n+k) (2k)`: `(2k)/2 = k`
  (`Nat.mul_div_cancel_left`), denominator `2(n+k) − 2k + 2 = 2(n+1)` (`push_cast; ring`),
  `Nat.cast_choose ℝ` (twice, `2k ≤ n+k`, `k ≤ 2k`), `n + k − 2k = n − k`. `betaCoeff α (n+k) =
  (−1)^{n+k} F(α/2, n+k) / (n+k)!`. Clear denominators (`field_simp`), use
  `(n+1)! = (n+1) n!` and `Nat.cast_choose ℝ hk` for `C(n,k)`; `ring`.
* `lapBasis_ofReal` **[H]**: `‖(z:ℂ)‖ = z` (`Complex.norm_real`, `abs_of_nonneg`), `(z^2)^k =
  z^(2k)` (`pow_mul`), `(1 − z²)^{γ−n−k} = w^γ · (w⁻¹)^{n+k}`: `Real.rpow_sub` (w > 0),
  `Real.rpow_natCast`, `inv_pow`, `div_eq_mul_inv`; `push_cast; ring`.
* `T_n_eq_sum_range` **[H]**: `Finset.sum_Ico_eq_sum_range`-style reindex `m = n + k`:
  `Icc n (2n) = Ico n (2n+1)`, then `Finset.sum_Ico_eq_sum_range` gives `∑ k ∈ range (n+1), F (n+k)`;
  simplify `n + k − n = k` (`Nat.add_sub_cancel_left`).
* `T_n_eq_iterLaplacian2D` **[S]**: `T_n_eq_sum_range`, `iterLaplacian2D_powerLaw` at `(z:ℂ) ∈ ball 0 1`,
  `lapCoeff_eq_betaCoeff_mul_Gcoeff` (all `k ≤ n` in `range (n+1)`, use `Finset.sum_congr` with
  `Finset.mem_range`), `lapBasis_ofReal`; then `Finset.mul_sum`, `(p²/4)ⁿ · 4ⁿ = p^{2n}`
  (`div_pow`, `pow_mul`), cancel `n!(n+1)!` (`field_simp`), `ring`.
* `SP_N_eq_sum_iterLaplacian2D` **[H]**: `Finset.sum_congr rfl` + previous lemma.

### E. Signs, low-order values

* `neg_one_pow_mul_fallingProd_neg` **[H]**: induction on `m ≥ 1` (`Nat.le_induction`): `m = 1`:
  `−γ < 0`. Step: `(−1)^{m+1} F(m+1) = ((−1)^m F(m)) · (−(γ − m))` and `γ − m < 0` for `m ≥ 1`
  (`fallingProd_succ`, `pow_succ`, `mul_neg_of_neg_of_pos`).
* `betaCoeff_neg` **[H]**: `betaCoeff_eq_fallingProd`, `div_neg_of_neg_of_pos`, previous lemma with
  `γ = α/2`.
* `Gcoeff_nonneg` **[H]**: if `l ≤ m` all factors are non-negative (denominator `2m − l + 2 > 0`);
  else `Nat.choose_eq_zero_of_lt` gives 0.
* `T_n_nonpos` **[H]**: `T_n = w^{α/2} p^{2n} ∑ …`; each summand has `m ≥ n ≥ 1` so `β_m < 0`,
  `G ≥ 0`, `z^{2(m−n)} ≥ 0` (`Even.pow_nonneg`), `v^m > 0`; so the sum is `≤ 0`
  (`Finset.sum_nonpos`); `w^{α/2} > 0` (`Real.rpow_pos_of_pos`), `p^{2n} ≥ 0`
  (`pow_mul`, `sq_nonneg`, `pow_nonneg`); `mul_nonpos_of_nonneg_of_nonpos`.
* `T_n_zero`, `T_n_homog` **[H]**: `simp [T_n]`; `T_n_homog`: `one_pow`, `pow_mul`, `ring`.
* `T_n_one_zero` … `T_n_one_three`, `SP_N_one_three` **[H/S]**: `simp [T_n, Finset.sum_Icc_succ_top,
  betaCoeff, Gcoeff, Finset.prod_range_succ, Nat.choose]` / `decide` for the small `Nat.choose`s;
  `norm_num`; replace `z^2 = 1 − w` and `w * v = 1` (`hw`), i.e. `z^2 = 1 − (vVar z)⁻¹`; then
  `field_simp; ring`. Sanity values: `β₀..β₆(1) = 1, −1/2, −1/8, −1/16, −5/128, −7/256, −21/1024`;
  `G_{1,0} = 1/2`, `G_{2,2} = 1`, `G_{2,0} = 1/3`, `G_{3,2} = 2`, `G_{4,4} = 2`, `G_{3,0} = 1/4`,
  `G_{4,2} = 3`, `G_{5,4} = 15/2`, `G_{6,6} = 5` (all from Eq. 388, checked in exact arithmetic).
* `T_n_one_eq_laplacian2D` **[H]**: `T_n_eq_iterLaplacian2D` with `n = 1`; `(p²/4)/(1·2) = p²/8`.
* `T_n_zero_add_T_n_one_eq_radial` **[S]**: `T_n_zero` + `T_n_one_eq_laplacian2D` +
  `laplacian2D_one_sub_normSq_rpow` (θ = α/2) on the left; on the right compute
  `I'(z) = −αz(1−z²)^{α/2−1}`, `I''(z) = −α(1−z²)^{α/2−1} + α(α−2)z²(1−z²)^{α/2−2}` via
  `HasDerivAt.rpow_const`; show `I'' + I'/z = 4θ(θ−1)(1−z²)^{θ−2} − 4θ²(1−z²)^{θ−1}`
  (`z² = 1 − (1 − z²)`, rpow algebra as in B), `‖(z:ℂ)‖ = z`, `field_simp`, `ring`.

### F. Regrouping theorem

* `sum_filter_even_eq_sum_range_half` **[H]**: `Finset.sum_filter`, then
  `Finset.sum_bij`/`Finset.sum_nbij'` with `k ↦ 2k`, inverse `l ↦ l/2`; `Nat.even_iff`, `omega`.
* `summable_abs_betaCoeff_mul_diskMoment` **[S]**: moments: `0 ≤ ⟨εᵐ⟩ ≤ ε_maxᵐ` where
  `ε_max = (2zp + p²) v` (bound `G_{m,l} ≤ C(m,l) 2^l` from `C(l,l/2) ≤ 2^l`
  (`Nat.choose_le_two_pow`), `2/(2m−l+2) ≤ 1`, then `add_pow`); `ε_max < 1 ⇔ z + p < 1`.
  `|β_m| ≤ C(⌈α/2⌉ + m, m)` (polynomial in `m`): `|α/2 − i| ≤ ⌈α/2⌉ + i`. Then
  `summable_pow_mul_geometric_of_norm_lt_one` + `Summable.of_nonneg_of_le`. (Alternative if this
  is slow: it is only needed for `hasSum_T_n_D_alpha`; for `0 < α < 2` use the sign argument —
  terms `m ≥ 1` are `≤ 0`, so `HasSum` of the terms gives summability of `|·|` via
  `Summable.abs`/`summable_abs_iff`. **Prefer that route**: `hasSum_T_n_D_alpha` is only *used* with
  `0 < α < 2`; if needed add the hypothesis-free helper and keep this lemma as is.)
* `hasSum_T_n` **[O]**: define `a : ℕ × ℕ → ℝ`, `a (n, k) = if k ≤ n then w^{α/2} β_{n+k}
  G_{n+k,2k} z^{2k} p^{2n} v^{n+k} else 0`, and `b : ℕ × ℕ → ℝ`, `b (m, k) = if 2k ≤ m then
  w^{α/2} β_m G_{m,2k} z^{2k} p^{2m−2k} v^m else 0`. `b ∘ (fun (n,k) => (n+k, k)) = a`, the map is
  injective and its range contains the support of `b` ⇒ `HasSum a s ↔ HasSum b s`
  (`Function.Injective.hasSum_iff`). Summability of `b`: `summable_prod_of_nonneg` on `|b|`
  (fibres finite; fibre sums `= w^{α/2} |β_m| ⟨εᵐ⟩` by `MomentFormula` +
  `sum_filter_even_eq_sum_range_half`; uses `0 ≤ z`, `0 ≤ p`, `Gcoeff_nonneg`) and `habs`; then
  `Summable.of_norm`. Fibrewise over `m` (`HasSum.prod_fiberwise` with finite fibres
  `hasSum_sum_of_ne_finset_zero`) gives the `∑' m` value; fibrewise over `n` for `a` gives
  `T_n` (`T_n_eq_sum_range`). Conclude with `HasSum.unique`/`tsum` bookkeeping.
* `hasSum_T_n_D_alpha` **[H]** once the above exist: `hasSum_T_n` + `hser.tsum_eq`
  (`wVar z > 0` from `z ≤ z + p < 1`).

## 3. Remainder.lean — work packages

Order: A → B → C → D → E. Hypotheses use the open ball `ball c R` and radii `ρ < R`.

### A. Circle and disk means

* `circleAvg_eq_circleAverage` **[H]**: `rfl` or `simp [circleAvg, Real.circleAverage_def, circleMap,
  smul_eq_mul]`.
* `circleAvg_zero` **[H]**: `simp [circleAvg, intervalIntegral.integral_const]`, `field_simp`
  (`Real.pi_pos.ne'`).
* `continuousOn_circleAvg` **[H]**: rewrite with `circleAvg_eq_circleAverage`; apply
  `Real.ContinuousOn.circleAverage` with `s = Set.Ico 0 R`; `{z | ‖z−c‖ ∈ Ico 0 R} ⊆ ball c R`
  (`mem_ball`, `dist_eq_norm`).
* `circleAvg_le_of_forall_le`, `le_circleAvg_of_forall_le` **[H]**:
  `Real.circleAverage_mono_on_of_le_circle` (sphere `c |ρ| = sphere c ρ` by `abs_of_nonneg`);
  circle integrability from continuity (`ContinuousOn.circleIntegrable`, check exact name with
  `exact?`). For the lower bound apply it to `-f`.
* `integral_closedBall_eq_integral_circleAvg` **[S]**: `TauCeti.integral_annulus_eq_integral_circleMap`
  with `a = 0` (`{z | 0 ≤ ‖z − c‖ ∧ ‖z − c‖ ≤ ρ} = closedBall c ρ`, `ext; simp [dist_eq_norm]`);
  integrability: `hg.integrableOn_compact isCompact_closedBall`. Inner integral over `−π..π` equals
  over `0..2π` by `Function.Periodic.intervalIntegral_add_eq` (periodicity of
  `θ ↦ g (circleMap c s θ)`: `periodic_circleMap`), so `s • ∫ = s * (2π · circleAvg c s g)`;
  `intervalIntegral.integral_congr` + `intervalIntegral.integral_const_mul`; `ring`.
* `ballAvg_eq_integral_circleAvg` **[H]**: unfold `ballAvg`, previous lemma, `field_simp`.

### B. Green's identity

* `flux_integrand_circleMap` **[H]**: `deriv_circleMap`, `Complex.exp_mul_I`, `circleMap`; real and
  imaginary parts by `simp [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re, …]`; write
  `exp (t I) = (cos t : ℂ) • 1 + (sin t : ℂ)•I`… cleanest: `exp (t * I) = (Real.cos t : ℝ) • (1:ℂ) +
  (Real.sin t : ℝ) • I` (`Complex.ext` + `simp`), then `map_add`, `map_smul` of the CLM; `ring`.
* `integral_flux_circleMap_eq_integral_laplacian2D` **[O]**: apply `TauCeti.Green.green_ac_flux` with
  `γ = circleMap c ρ`, `a = 0`, `b = 2π`, `U = ball c R`, `X v = fderiv ℝ f v 1`,
  `Y v = fderiv ℝ f v I`.
  - `hab`: `Real.two_pi_pos`; `hγ`: `TauCeti.absolutelyContinuousOnInterval_circleMap`;
    `hclosed`: `circleMap` is `2π`-periodic (`periodic_circleMap`, `circleMap_zero`… `simp`).
  - image: `Complex.image_circleMap_uIcc c ρ` = `sphere c |ρ|` = `sphere c ρ`;
    `TauCeti.filledHull_sphere c hρ.le` = `closedBall c ρ` ⊆ `ball c R` (`closedBall_subset_ball`).
  - `hX`, `hY`: `(hf.fderiv_of_isOpen isOpen_ball (by norm_num)).clm_apply contDiffOn_const`.
  - `hindex`: points of `closedBall \ sphere = ball c ρ` (`Metric.closedBall_sdiff_sphere`) have
    `dist w c < ρ`; `TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt`.
  - Rewrite the conclusion: integrand via `flux_integrand_circleMap`; region `ball c ρ`, change to
    `closedBall` with `setIntegral_congr_set (addHaar_closedBall_ae_eq_ball …).symm`; the divergence
    is `laplacian2D f z` by `rfl`.
* `hasDerivAt_circleAvg` **[O]**: `circleAvg c r f = (2π)⁻¹ * ∫ t in 0..2π, F r t` with
  `F r t = f (circleMap c r t)`. Pick `ρ' = (ρ + R)/2`, `K = closedBall c ρ'` compact ⊆ ball c R,
  bound `C` of `‖fderiv ℝ f‖` on `K` (`IsCompact.exists_bound_of_continuousOn`, continuity from
  `hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl`). Use
  `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le` with `s = Ioo (ρ/2) ρ'`,
  `F' r t = fderiv ℝ f (circleMap c r t) (exp (t I))` (chain rule
  `HasFDerivAt.comp_hasDerivAt` with `hasDerivAt (fun r => c + r * exp (t I)) (exp (t I))`), bound
  `fun _ => C` (`‖exp (t I)‖ = 1`). Measurability from continuity. Multiply by `(2π)⁻¹`
  (`HasDerivAt.const_mul`).
* `green_circleAvg` **[H]**: `hasDerivAt_circleAvg (hf.of_le (by norm_num))`.deriv, then
  `integral_flux_circleMap_eq_integral_laplacian2D` after pulling `ρ` into the integral
  (`intervalIntegral.integral_const_mul`); `field_simp`.
* `deriv_circleAvg_eq` **[H]**: `green_circleAvg` and `integral_closedBall_eq_integral_circleAvg`
  for `g = laplacian2D f` (continuous on `closedBall c ρ ⊆ ball c R` by
  `(contDiffOn_laplacian2D isOpen_ball (k := 0) (by simpa using hf)).continuousOn.mono`); cancel
  `2π` (`mul_left_cancel₀`).

### C. The operator `𝒯`

* `continuousOn_T_op_kernel` **[H]**: on `Icc 0 ρ`, `s log(ρ/s) = s log ρ − s log s` for `s ≠ 0`
  (`Real.log_div`), and both sides are `0` at `s = 0` (`simp`); so it equals
  `fun s => s * log ρ - s * log s` on `Icc 0 ρ`; continuity from `Real.continuous_mul_log`;
  `ContinuousOn.congr`.
* `T_op_kernel_nonneg` **[H]**: `s = 0` trivial; else `1 ≤ ρ/s` (`le_div_iff₀`),
  `Real.log_nonneg`, `mul_nonneg`.
* `hasDerivAt_T_op` **[S]**: for `r` near `ρ` (`r > 0`): `T_op g r = log r · H r − K r`,
  `H r = ∫₀^r s g s`, `K r = ∫₀^r s log s g s` (integrand split a.e., `intervalIntegral.integral_congr`
  on `uIcc 0 r` with the `s = 0` point handled by `Real.log_div`/`simp`). `H`, `K` have derivatives
  `r g r`, `r log r g r` (`intervalIntegral.integral_hasDerivAt_right`; continuity of `s ↦ s log s g s`
  at `r` from `Real.continuous_mul_log` and `hg`). Product rule:
  `H r / r + log r · r g r − r log r g r = H r / r`. Use `HasDerivAt.congr_of_eventuallyEq` for the
  local identity.
* `continuousOn_T_op` **[S]**: at `r > 0` from `hasDerivAt_T_op(...).continuousAt`; at `r = 0`
  within `Ico 0 R`: `|T_op g r| ≤ M ∫₀^r s log(r/s) ds = M r²/4` (`T_op_pow` with `j = 0` gives the
  kernel integral; `M` a bound of `|g|` on `Icc 0 (R/2)`), squeeze (`squeeze_zero_norm'`).
* `T_op_pow` **[S]**: `ρ = 0` trivial. For `ρ > 0`: antiderivative
  `Φ s = s^{2j+2}/(2j+2) · log(ρ/s) + s^{2j+2}/(2j+2)²`, `Φ' s = s^{2j+1} log(ρ/s)` on `(0, ρ)`
  (`Real.log_div`, `HasDerivAt.log`); continuous on `[0, ρ]` (at `0`: `s^{2j+2} log s → 0`; write
  `s^{2j+2} log(ρ/s) = s^{2j+1} (s log ρ − s log s)`, continuity via `Real.continuous_mul_log`).
  `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`; `Φ ρ − Φ 0 = ρ^{2j+2}/(2j+2)²`
  (`Real.log_one`). Integrand matches `s * log(ρ/s) * s^{2j}` by `ring`/`pow_succ`.
* `T_op_evenPoly` **[H]**: `Finset.sum` linearity: `intervalIntegral.integral_finset_sum`
  (integrability: continuous kernel × polynomial on `[0, ρ]`), `T_op_pow`, `T_op_const_mul`.
* `T_op_add`, `T_op_const_mul`, `T_op_mono` **[H]**: unfold; `intervalIntegral.integral_add`
  (integrability: `ContinuousOn.intervalIntegrable` of kernel × `g` on `uIcc 0 ρ = Icc 0 ρ`),
  `intervalIntegral.integral_const_mul` (after `ring_nf` of the integrand),
  `intervalIntegral.integral_mono_on hρ … (fun s hs => mul_le_mul_of_nonneg_left (hle s hs)
  (T_op_kernel_nonneg hs))`.
* `circleAvg_eq_add_T_op` **[S]**: `ρ = 0`: `circleAvg_zero`, `T_op_zero`. `ρ > 0`: let
  `Φ r = circleAvg c r f − f c − T_op (m_{Δf}) r`. Continuous on `Icc 0 ρ`
  (`continuousOn_circleAvg`, `continuousOn_T_op`, `m_{Δf}` continuous on `Ico 0 R`), differentiable on
  `Ioo 0 ρ` with derivative `0`: `deriv_circleAvg_eq` gives `m_f'(r) = (∫₀^r s m_{Δf})/r` and
  `hasDerivAt_T_op` the same. `exists_deriv_eq_slope Φ hρ` ⇒ `Φ ρ = Φ 0 = 0`.

### D. Remainder bounds, Prop. 1

* `circleAvg_sub_sum_bounds` **[O]**: induction on `N` generalising `f mn mx ρ`
  (`induction N generalizing f mn mx ρ`).
  - Common step: `circleAvg_eq_add_T_op` (C² from `hf.of_le`), so
    `m_f(ρ) − f(c) = 𝒯(m_{Δf})(ρ)`.
  - `N = 0`: for `s ∈ [0, ρ]`, `mn ≤ m_{Δf}(s) ≤ mx` (`le_circleAvg_of_forall_le` etc. with
    `sphere c s ⊆ closedBall c ρ`); `T_op_mono` against constants; `T_op (fun _ => mn) ρ = mn ρ²/4`
    (`T_op_const_mul` + `T_op_pow 0`).
  - `N + 1`: apply IH to `Δf` (smoothness `contDiffOn_laplacian2D`, Nat arithmetic
    `2(N+1)+2 = (2N+2) + 2`) at every radius `s ∈ [0, ρ]` (bounds on `closedBall c s ⊆ closedBall c ρ`,
    `iterLaplacian2D (N+1) (laplacian2D f) = iterLaplacian2D (N+2) f` by `iterLaplacian2D_succ'`).
    This gives `L s ≤ m_{Δf}(s) ≤ U s` with even polynomials `L, U`. `T_op_mono` (continuity of
    `m_{Δf}` on `Icc 0 ρ`: `continuousOn_circleAvg`), `T_op_evenPoly`, and coefficient algebra
    `(1/(4ʲ j!²)) / (2j+2)² = 1/(4^{j+1} (j+1)!²)` (`Nat.factorial_succ`, `push_cast`,
    `field_simp`, `ring`), reindex with `Finset.sum_range_succ'` (`j ↦ j + 1`, term `j = 0` is
    `f(c)`).
* `ballAvg_sub_sum_bounds` **[S]**: `ballAvg_eq_integral_circleAvg`; multiply the pointwise bounds of
  `circleAvg_sub_sum_bounds` (applied at each `ρ' ∈ [0, p]`, bounds restricted from
  `closedBall c p`) by `ρ' ≥ 0` and integrate (`intervalIntegral.integral_mono_on`); the polynomial
  integrals `∫₀^p ρ^{2j+1} = p^{2j+2}/(2j+2)` (`integral_pow`); coefficient algebra
  `(2/p²) p^{2j+2} / ((2j+2) 4ʲ j!²) = (p²/4)ʲ/(j!(j+1)!)`.
* `prop_lagrange` **[S]**: `K = closedBall c p` compact, nonempty; `g = iterLaplacian2D (N+1) f`
  continuous on `K` (`contDiffOn_iterLaplacian2D` with `k = 0`, then `.continuousOn.mono`);
  `IsCompact.exists_isMinOn`/`exists_isMaxOn` give `u₋, u₊`; `ballAvg_sub_sum_bounds` with
  `mn = g u₋`, `mx = g u₊`; let `C > 0` be the coefficient; `R/C ∈ Icc (g u₋) (g u₊)`;
  `(convex_closedBall c p).isPreconnected.intermediate_value` gives `ξ ∈ K` with `g ξ = R/C`.
* `prop_lagrange_diskAvg` **[H]**: `diskAvg_eq_ballAvg` and `prop_lagrange`.

### E. Power law

* `contDiffOn_powerLaw` **[H]**: `ContDiffAt.contDiffWithinAt` pointwise:
  `((contDiff_norm_sq ℝ).contDiffAt.const_sub 1).rpow_const_of_ne` (base `≠ 0` on the ball).
* `lapCoeff_neg` **[H]**: unfold; `(−1)^{n+k} F(γ, n+k) < 0` (`neg_one_pow_mul_fallingProd_neg`,
  `n + k ≥ 1`), other factors `> 0` (`Nat.choose_pos hk`, factorials, `4ⁿ`); regroup with
  `mul_assoc`/`mul_comm` and `mul_neg_of_pos_of_neg`.
* `lapBasis_nonneg` **[H]**: `pow_nonneg`, `Real.rpow_nonneg` (`1 − ‖u‖² ≥ 0`).
* `lapBasis_mono` **[H]**: `‖u‖² ≤ ‖v‖²` (`pow_le_pow_left₀`); `(1 − s)^e` with `e ≤ 0` is antitone in
  the base on `(0, ∞)` (`Real.rpow_le_rpow_of_exponent_nonpos` / `Real.rpow_le_rpow_of_nonpos`;
  find with `exact?`), so increasing in `s`; product of non-negative monotone factors
  (`mul_le_mul`).
* `iterLaplacian2D_powerLaw_nonpos`, `iterLaplacian2D_powerLaw_antitone` **[H]**:
  `iterLaplacian2D_powerLaw` (`mem_ball_zero_iff`), `Finset.sum_nonpos`/`Finset.sum_le_sum` with
  `mul_nonpos_of_nonpos_of_nonneg`/`mul_le_mul_of_nonpos_left` and the two previous lemmas
  (`γ ≤ n + k` since `γ < 1 ≤ n`).
* `powerLaw_remainder_bounds` **[S]**: `prop_lagrange_diskAvg` with `R = 1 − z`
  (`ball (z:ℂ) (1 − z) ⊆ ball 0 1` by the triangle inequality; smoothness by `contDiffOn_powerLaw`
  `.mono`). For `ξ ∈ closedBall z p`: `‖ξ‖ ≤ z + p` and `max 0 (z − p) ≤ ‖ξ‖`
  (`norm_sub_norm_le`, `Complex.norm_real`). `iterLaplacian2D_powerLaw_antitone` at both ends, multiply
  by the positive coefficient; non-positivity from `iterLaplacian2D_powerLaw_nonpos`.
* `SP_N_sub_D_alpha_bounds` **[H]**: `SP_N_eq_sum_iterLaplacian2D`, `D_alpha` unfolds to `diskAvg`;
  `powerLaw_remainder_bounds` with `γ = α/2`; `linarith`.
* `D_alpha_one_sub_SP_N_three_isBigO` **[S]**: `Asymptotics.IsBigO.of_bound` with
  `C = (1/4)^4/(4!·5!) · |Δ⁴f((1+z)/2)|`, eventually for `p ∈ (0, (1 − z)/2)`
  (`Ioo_mem_nhdsGT`); `SP_N_sub_D_alpha_bounds` (`N = 3`, `α = 1`) and
  `iterLaplacian2D_powerLaw_antitone` (`z + p ≤ (1+z)/2`); `Real.norm_eq_abs`,
  `abs_of_nonpos`, `(p²/4)^4 = p^8/4^4`.

## 4. AbelBound.lean — work packages

* `continuous_SP_N` **[H]**: `unfold SP_N T_n; fun_prop` (or `continuity`).
* `continuousOn_D_alpha` **[S]**: integrand `g u = (1 − ‖u‖²)^{α/2}` is continuous on `ℂ`
  (`Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))` composed with `continuous_norm`).
  `∫_{closedBall z q} g = 2π ∫₀^q s m_g(s)` (`integral_closedBall_eq_integral_circleAvg`), and
  `q ↦ ∫₀^q s m_g(s)` is continuous (`intervalIntegral.continuousOn_primitive_interval` or
  `continuous_primitive`, with `m_g` continuous on `Ici 0` via `Real.ContinuousOn.circleAverage`).
  Multiply by the continuous `(πq²)⁻¹` on `Ioi 0`. Use `ContinuousOn.congr` with the polar identity.
* `tail_le_of_nonpos_coeffs` **[S]**: set `b n = −a n * tⁿ ≥ 0` for `n > N`.
  `hsum` ⇒ `S_N(t) − S = ∑' n, b (n + N + 1)` (`Summable.sum_add_tsum_nat_add`). For each `M`,
  `∑_{n<M} b (n+N+1) ≤ (t/t₁)^{N+1} ∑_{n<M} (−a (n+N+1)) t₁^{n+N+1}` (termwise
  `tⁿ = (t/t₁)ⁿ t₁ⁿ ≤ (t/t₁)^{N+1} t₁ⁿ`, `pow_le_pow_of_le_one`) `= (t/t₁)^{N+1} (S_N(t₁) −
  S_{N+M}(t₁)) ≤ (t/t₁)^{N+1} (S_N(t₁) − L)` (`hlow (N + M)`, `Finset.sum_range_add`).
  Pass to the limit: `tsum_le_of_sum_range_le` (non-negative terms) or
  `le_of_tendsto'` with `HasSum.tendsto_sum_nat`.
* `SP_N_sub_eq_neg_tsum` **[H]**: `h.summable.sum_add_tsum_nat_add (N + 1)`, `h.tsum_eq`, `linarith`.
* `D_alpha_le_SP_N` **[H]**: `hasSum_T_n_D_alpha`, `SP_N_sub_eq_neg_tsum`, `tsum_nonpos` with
  `T_n_nonpos` (`n + (N+1) ≥ 1`; `wVar z > 0` from `z < 1`).
* `D_alpha_le_SP_N_contact` **[S]**: `ge_of_tendsto` along `𝓝[<] (1 − z)` (`NeBot` since the left
  neighbourhood is nonempty: `nhdsWithin_Iio_self_neBot`). `SP_N` tends by `continuous_SP_N`,
  `D_alpha` by `continuousOn_D_alpha` at `1 − z > 0` (restrict `nhdsWithin` from `Ioi 0` to
  `Ioo 0 (1−z)` with `nhdsWithin_mono`/`Ioo_mem_nhdsLT`); eventually `D ≤ SP_N` by
  `D_alpha_le_SP_N` for `q ∈ Ioo (max 0 …) (1 − z)`. Use `tendsto_nhdsWithin_of_tendsto_nhds` and
  `le_of_tendsto_of_tendsto`.
* `prop_abel_general` **[S]**: case `p = 1 − z`: lower bound `D_alpha_le_SP_N_contact`; upper bound
  `div_self`, `one_pow`, `one_mul`. Case `p < 1 − z`: lower bound `D_alpha_le_SP_N`; upper bound
  `tail_le_of_nonpos_coeffs` with `a n = T_n α z 1 n`, `t = p²`, `t₁ = (1 − z)²`,
  `S = D_alpha α z p`, `L = D_alpha α z (1 − z)`; `hsum` from `hasSum_T_n_D_alpha` and
  `T_n_homog` (`(p²)ⁿ * a n = a n * (p²)ⁿ`); `ha` from `T_n_nonpos`; `hlow M` from
  `D_alpha_le_SP_N_contact` + `SP_N` rewritten by `T_n_homog`; finally
  `(p²/(1−z)²)^{N+1} = (p/(1−z))^{2N+2}` (`div_pow`, `pow_mul`).
* `one_sub_norm_sq_tangent` **[H]**: `Complex.sq_norm`, `Complex.normSq_apply`, `Complex.exp_mul_I`,
  re/im simp lemmas, `Real.sin_sq_add_cos_sq`, `ring`/`nlinarith`.
* `integral_tangentDisk` **[O]**: (1) `∫ u in closedBall (1−q) q, g u = ∫ w in closedBall q q, g (1 − w)`:
  write as `∫ u, indicator …` and use `integral_add_left_eq_self 1` and `integral_neg_eq_self`
  (Lebesgue measure on ℂ is add-left and neg invariant). (2) `Complex.integral_comp_polarCoord_symm`
  on the indicator function of `closedBall q q`; on `polarCoord.target = Ioi 0 ×ˢ Ioo (−π) π`,
  `polarCoord.symm (ρ, ψ) ∈ closedBall q q ↔ ρ ≤ 2 q cos ψ` (`‖ρe^{iψ} − q‖² = ρ² − 2qρ cos ψ + q²`),
  which forces `cos ψ > 0`, i.e. `ψ ∈ Ioo (−π/2) (π/2)`. (3) `setIntegral_prod` /
  `MeasureTheory.integral_prod` (Fubini) and `intervalIntegral.integral_of_le` to reach the iterated
  interval integrals. `g` continuous ⇒ integrable on compact sets.
* `integral_tangent_radial` **[S]**: `c = 0`: both sides `0`. `c > 0`:
  `intervalIntegral.integral_comp_mul_left (fun ρ => …) (c ≠ 0)` backwards with `ρ = c t`;
  `(c t (2c − c t))^{1/2} = c (t(2−t))^{1/2}` by `Real.mul_rpow` (`c² ≥ 0`, `t(2−t) ≥ 0` on
  `[0, 2q] ⊆ [0, 2]`; use `intervalIntegral.integral_congr` on `uIcc 0 (2q)`) and
  `Real.sqrt_eq_rpow`/`Real.sqrt_sq`.
* `integral_t_sqrt` **[S]**: FTC with
  `Φ t = −(t(2−t))^{3/2}/3 + ((t−1)√(t(2−t)) + arcsin (t−1))/2` — write `(t(2−t))^{3/2} =
  t(2−t)·√(t(2−t))` to stay with `√`. `HasDerivAt` on `(0, 2)` (`Real.hasDerivAt_arcsin`,
  `Real.hasDerivAt_sqrt`); `Φ' t = t √(t(2−t))` uses `1 − (t−1)² = t(2−t)` and
  `√x · √x = x` (`Real.mul_self_sqrt`); continuity on `[0, 2q]`. Endpoints: `Φ 0 = −π/4`
  (`Real.arcsin_neg_one`), `Φ (2q)`: `t(2−t) = 4q(1−q)`, `√(4q(1−q)) = 2√(q(1−q))`,
  `arcsin (2q−1) = π/2 − arccos (2q−1)`, `arccos (2q − 1) = π − arccos (1 − 2q)`
  (`Real.arccos_neg`). Convert `x^(1/2)` to `√x` first (`Real.sqrt_eq_rpow`). If `q ∈ {0, 1}` the
  open interval argument still works (`Ioo` may be empty for `q = 0`, handle `q = 0` by `simp`).
* `integral_cos_pow_three_symm` **[H]**: `integral_cos_pow` with `n = 1`, `integral_cos`,
  `Real.cos_pi_div_two`, `Real.sin_pi_div_two`, `Real.cos_neg`, `Real.sin_neg`; `norm_num`.
* `D_alpha_one_tangent` **[S]**: unfold `D_alpha`, `diskAvg`, `occulterDisk`; `integral_tangentDisk`
  with `g u = (1 − ‖u‖²)^{1/2}` (continuous: `Real.continuous_rpow_const` / `continuousAt_rpow_const`
  with exponent `1/2 ≥ 0`); rewrite the integrand with `one_sub_norm_sq_tangent`; inner integral by
  `integral_tangent_radial` (`cos ψ ≥ 0` on `[−π/2, π/2]`: `Real.cos_nonneg_of_mem_Icc`, use
  `intervalIntegral.integral_congr`); pull `J(q)` out (`intervalIntegral.integral_mul_const`);
  `integral_cos_pow_three_symm`, `integral_t_sqrt`; `field_simp; ring`.

## 5. Parallelisation

Independent leaves (start immediately, all **[H]** unless noted): Regroup A (`congr`, `eqOn`),
C (`choose_threeTerm`, `sum_threeTerm_regroup`), E (signs, `T_n_zero`, `T_n_homog`,
`T_n_one_*` [H/S]), F (`sum_filter_even_eq_sum_range_half`); Remainder C (`T_op_*` kernel lemmas,
`T_op_pow` [S]); AbelBound (`tail_le_of_nonpos_coeffs` [S], `one_sub_norm_sq_tangent`,
`integral_cos_pow_three_symm`, `integral_t_sqrt` [S], `integral_tangent_radial` [S]).
Opus-level items: `laplacian2D_comp_normSq`, `hasSum_T_n`, `integral_flux_circleMap_eq_…`,
`hasDerivAt_circleAvg`, `circleAvg_sub_sum_bounds`, `integral_tangentDisk`.
Since statements are fixed, downstream lemmas can be proved against `sorry`ed upstream ones.

## 6. Plug-in of Track 1

* `MomentFormula z p` is verbatim the conclusion of `Pizzetti.Interior.diskMoment_eq z hp m` (for
  `0 < p`): `fun m => Pizzetti.Interior.diskMoment_eq z hp m`.
* `SeriesFormula α z p` is verbatim the conclusion of
  `Pizzetti.Interior.hasSum_D_alpha hα.le hz hp h` (for `0 ≤ z`, `0 < p`, `z + p < 1`).
* After Track 1 is merged, add hypothesis-free corollaries (e.g. in a new
  `Pizzetti/MeanValue/Final.lean` importing both tracks): `hasSum_T_n_D_alpha'`, `prop_abel'`
  discharging `hmom`/`hser` with the two lemmas above.

## 7. Notes for reviewers

* `T_n` is a direct transcription of Eq. (480). The identification with the mean-value term
  (paper: "uniqueness of power-series coefficients") is proven here as a finite identity
  (`T_n_eq_iterLaplacian2D`), which is stronger and avoids term-by-term differentiation.
* Supplement Prop. 1 is stated for any centre `c` and `f ∈ C^{2N+2}` on an open ball strictly larger
  than the closed disk (a closed-disk `C^k` hypothesis is awkward in Mathlib and not needed for the
  application, where `f` is smooth on the open unit disk and `z + p < 1`).
* Supplement Prop. 2 is proven for every `0 < α < 2` (`prop_abel_general`) and specialised to
  `α = 1` (`prop_abel`). Abel's theorem is not needed (§1).
* `SP_N` (`S^P_N`) and `D_alpha` are the paper's objects; the hypothesis `p > 0` is required because
  `diskAvg z 0 f = 0` by Lean's `0⁻¹ = 0`.
