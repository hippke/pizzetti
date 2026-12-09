# Track 4 blueprint: connection formulas at z = 1, Bartky substitution, strip-analytic trapezoid rule, integral decomposition

Paper: `/astro/papers/pizzetti_transit/paper.tex`, Sect. 6.1–6.2 (lines 503–544): Eqs. (514) `eq:conn`, (J) `eq:J` (= Eqs. 525–528), (537) `eq:Kdec`, (541) `eq:conn_int`.

Toolchain: Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1`, TauCeti at `../../TauCeti` (path dependency).
Options: `autoImplicit = false`, `weak.linter.mathlibStandardSet = true`, lines ≤ 100 characters.

**Hard rules for every worker.**
- Never edit `Pizzetti/Defs.lean`, `Pizzetti.lean`, `lakefile.toml`, or any file outside `Pizzetti/Limb/` and `plans/track4.md`.
- Do not change a theorem statement without recording why in this file, under "Statement changes". If a statement looks false, stop and report it with a numerical counterexample (mpmath, see the Appendix).
- Do not import `Pizzetti.Exact.*` (Track 3). The bridge `P1dLimb = P_alpha` comes later in a separate file.
- Build with `cd /astro/pizzetti/lean && lake build Pizzetti.Limb.<File>`. Use `lake env lean` on a scratch file for experiments. Do not run two `lake build`s at the same time: TauCeti oleans live in `/astro/TauCeti/.lake`, and concurrent builds race.
- Before using a lemma name below, confirm it with `#check`; names were verified against the pinned Mathlib and TauCeti on 2026-12-09.

Tiers: **H** = Haiku first (mechanical, ≤ 40 lines). **S** = Sonnet (moderate analysis). **O** = Opus (hard estimates or contour arguments). Escalate H → S → O after two failed attempts.

---

## 0. Files and dependency graph

| File | Imports | Content |
|---|---|---|
| `Pizzetti/Limb/Connection.lean` | Mathlib `OrdinaryHypergeometric`, `Gamma.Digamma`; TauCeti `Hypergeometric.MellinBarnes`, `Hypergeometric.Barnes.Contour` | DLMF 15.8.4 (Eq. 514), 15.8.10 (log case), 15.8.1 (Euler transformation) |
| `Pizzetti/Limb/Trapezoid.lean` | Mathlib `Fourier.PoissonSummation`, `Complex.CauchyIntegral` | General trapezoid theorem for strip-analytic functions, with a correction for simple poles |
| `Pizzetti/Limb/Bartky.lean` | `Pizzetti.Defs`, `Trapezoid`, Mathlib arctan/Jacobian | Eq. 197 → 526 → 528 (Eq. 525), strip analyticity, residues, fixed-node rule |
| `Pizzetti/Limb/Decomposition.lean` | `Pizzetti.Defs`, `Connection`, `Bartky` | Chord analyticity, Eqs. 537/541, interior formula, odd-integer α |

```
Connection ──┐
Trapezoid ── Bartky ──┴── Decomposition
```
`Connection` and `Trapezoid` are independent and can be proved fully in parallel. `Bartky` B1–B4 need nothing from `Trapezoid`; only B6 does.

**Conventions.**
- `y = 1 - k` (`yVar`), `ν = c - a - b` in `Connection`, `ν = nuOf α = (α+3)/2` in `Decomposition`.
- `₂F₁` is Mathlib's `ordinaryHypergeometric` over `ℂ`. Outside `‖z‖ < 1` it is junk 0, so every statement carries `‖y‖ < 1` and `‖1 - y‖ < 1` (the "lens"; it forces `0 < y.re`, so `y ∈ slitPlane`).
- `Real.sqrt` of a negative number is 0 and `a / 0 = 0`. Hence `K_bartky α q u w` with `u < 0` is the integral truncated at the branch point, which is exactly `Re K(u - i0)` (Lemma D9). This is intended.
- `Real.rpow` with a negative base: `Real.rpow_def_of_neg : x < 0 → x ^ y = exp (log x * y) * cos (y * π)`, so `y ^ ν = |y|^ν cos(πν)` for `y < 0`. This makes `AnalyticAt ℝ (K_reg α p) 0` encode both the exterior and the interior formula.
- `Real.log y = log |y|`, so for odd integer α the single function `K_regLog` covers both sides.

All formulas below were checked numerically to 1e-14 or better with mpmath (Appendix): DLMF 15.8.4, DLMF 15.8.10, Eq. 541 including its minus sign, the interior `cos(πν)` formula, the odd-α `y^m log|y|` form, the residue value `-iQ` at `+iθ₀`, and the half-line pole correction `2πQ/(e^{2πθ₀/h}-1)`.

---

## Part C — `Connection.lean`

### Definitions
- `mbIntegrand a b c y s = Γ(a+s) Γ(b+s) Γ(c-a-b-s) Γ(-s) y^s`
- `connRegCoeff`, `connSingCoeff`, `connReg a b c y = connRegCoeff * ₂F₁(a,b;1-ν;y)`, `connSing a b c y = connSingCoeff * ₂F₁(c-a,c-b;1+ν;y)`
- `connLogFinite`, `connLogCoeff`, `connLogDigamma`, `connLogSeries` (DLMF 15.8.10 pieces)

### C1 `ordinaryHypergeometric_one_sub_eq_mellinBarnes` [H]
`simpa [mbIntegrand, sub_sub_cancel] using Complex.ordinaryHypergeometric_eq_mellinBarnes_one_sub a b c (z := 1 - y) hy hσ hσc haσ hbσ`.
The TauCeti integrand has `(1 - z) ^ (σ + t*I)`, and with `z = 1 - y` this is `y ^ (σ + t*I)` via `sub_sub_cancel`. If `simpa` fails on the shape, `rw [show (1:ℂ) - (1 - y) = y by ring]` inside the integrand with `congr 1; ext t; simp [mbIntegrand]; ring`.

### C2a `Gamma_add_natCast_eq` [H]
From `Complex.Gamma_add_nat_div_Gamma_eq (z := a) ha : Gamma (a + n) / Gamma a = (ascPochhammer ℂ n).eval a`, using `Gamma a ≠ 0` (`Complex.Gamma_ne_zero ha`) and `div_eq_iff`.

### C2b `Gamma_sub_natCast_eq` [H/S]
Induction on `n`. Step: `Γ(ν - n) = (ν - n - 1) Γ(ν - n - 1)` by `Complex.Gamma_add_one (ν - n - 1) (h : ν - n - 1 ≠ 0)`, where `h` comes from `hν`. Also use `ascPochhammer_succ_eval` (`(x)_{n+1} = (x)_n (x + n)`) at `x = 1 - ν`: `(1 - ν + n) = -(ν - n - 1)`. Alternatively apply C2a to `z = ν - n` (`(ν - n)_n = ∏_{i<n}(ν - n + i) = (-1)^n (1-ν)_n`; Mathlib has `ascPochhammer_eval_neg_eq_descPochhammer`-type lemmas, search with `exact?`).

### C2c `one_sub_ne_neg_natCast_of_ne_intCast` [H]
`1 - ν = -n → ν = (n+1 : ℤ)` and `1 + ν = -n → ν = (-(n+1) : ℤ)`. Use `push_cast; linear_combination`.

### C3a/C3b residues [S]
Pattern: copy `Complex.residue_hypergeometricMellinBarnesIntegrand_neg_sub_natCast` (TauCeti `Barnes/Contour.lean`, end of file).
- C3a, pole `s = n` of `Γ(-s)`: write `mbIntegrand a b c y = fun s ↦ (fun w ↦ Gamma w * G (-w)) (-s)` with `G s = Γ(a+s) Γ(b+s) Γ(ν-s) y^s`, analytic at `n` (use `TauCeti`'s `analyticAt_Gamma`, `Complex.analyticAt_cpow_const`-style lemmas, `y ≠ 0`). Then `TauCeti.Contour.residue_comp_const_mul` with `c = -1` (residue of `f(-s)` at `n` is `-Res(f, -n)`), and `Complex.residue_Gamma_mul_neg_nat n hw : Res(Γ·w, -n) = (-1)^n/n! · w(-n)`. Result `-((-1)^n/n!) · G(n)`.
- C3b, pole `s = ν + n` of `Γ(ν - s)`: the same, with `TauCeti.Contour.residue_comp_add_const` to move `ν`. The other factors at `s = ν + n` are `Γ(a+ν+n) = Γ(c-b+n)` and `Γ(b+ν+n) = Γ(c-a+n)` (`ring_nf`).
- Analyticity of the complement needs `ν ∉ ℤ` (so `Γ(-s)` is regular at `ν + n` and `Γ(ν - s)` at `n`) and `0 < Re a, Re b` (so `Γ(a+s)` is regular for `Re s ≥ 0`).

### C3c/C3d residue sums [S]
Rewrite each `-residue` with C3a/C3b, then C2a (for `Γ(a+n)`, `Γ(b+n)`, `Γ(c-a+n)`, `Γ(c-b+n)`) and C2b (for `Γ(ν-n)` and `Γ(-ν-n)`, applying C2b to `-ν`). The `n`-th term becomes `const * ordinaryHypergeometricCoefficient … n * y^n`. Conclude with the power series of `₂F₁` at `‖y‖ < 1`: `(ordinaryHypergeometricSeries ℂ a b c').hasFPowerSeriesOnBall` from `ordinaryHypergeometricSeries_radius_eq_one` (hypotheses from C2c), then `HasFPowerSeriesOnBall.hasSum` and `ordinaryHypergeometricSeries_apply_eq`. Then `HasSum.mul_left`. For C3d, `y^(ν+n) = y^ν y^n` by `Complex.cpow_add _ _ hy0` and `Complex.cpow_natCast`.

### C4a `exists_norm_mbIntegrand_le` [O] (the hard estimate)
On `s = N + θ + it`, `N ∈ ℕ`:
1. Reflection, `Complex.Gamma_mul_Gamma_one_sub`: `Γ(-s) = π / (sin(-πs) Γ(1+s))` and `Γ(ν-s) = π / (sin(π(ν-s)) Γ(1-ν+s))`.
2. `|sin(π(N+θ+it))| = |sin(π(θ+it))| ≥ c_θ cosh(πt)`, since `|sin(x+iy)|² = sin²x + sinh²y` and `θ ∉ ℤ`. The same holds for `sin(π(ν - s))`, with `θ - Re ν ∉ ℤ` (hypothesis `hθν`). Together: `≤ C e^{-2π|t|}`.
3. Gamma ratio `R(s) = Γ(a+s)Γ(b+s)/(Γ(1+s)Γ(1-ν+s))`. For `Re s ≥ s₀` (large), take the sector Stirling `TauCeti.abs_log_norm_Gamma_sub_stirling_le` with `δ = π/2` (all four arguments have `|arg| ≤ π/2` once `Re s ≥ 1 + |Re a| + …`). The leading terms cancel to give `log|R(s)| ≤ Re(a+b+ν-2) log|s| + C + C'/|s|`, i.e. `|R(s)| ≤ C (1+N+|t|)^K`. For the finitely many small `N`, use a crude bound from `TauCeti.exists_norm_Gamma_vertical_strip_le` / `exists_norm_inv_Gamma_vertical_strip_le` on the strip `0 ≤ Re s ≤ s₀`.
   *Alternative avoiding Stirling*, when `0 < Re a, Re b < 1`: `Γ(a+s)/Γ(1+s) = B(a+s, 1-a)/Γ(1-a)` with `|B(u,v)| ≤ B(Re u, Re v)` (triangle inequality in the Beta integral), which is polynomial in `N` and independent of `t`. The case `a = b = ½` is all that `Decomposition` needs, but keep the general statement.
4. `|y^s| = |y|^{N+θ} e^{-t·arg y} ≤ |y|^{N+θ} e^{(π/2)|t|}`, since `0 < Re y` gives `|arg y| < π/2` (`Complex.norm_cpow_eq_rpow_re_of_pos`-style lemmas; search `Complex.norm_cpow`).
5. Combined: `C(1+N+|t|)^K e^{-(3π/2)|t|} |y|^{N+θ} ≤ … e^{-π|t|} …`.

### C4b `tendsto_integral_mbIntegrand_line` [S]
`‖∫‖ ≤ ∫ C(1+N+|t|)^K e^{-π|t|} ‖y‖^{N+θ} dt ≤ C'(1+N)^{K⁺} ‖y‖^{N}`, which tends to 0 because `‖y‖ < 1` (`tendsto_pow_const_mul_const_pow_of_abs_lt_one`). Bound `(1+N+|t|)^K ≤ (1+N)^K (1+|t|)^K` for `K ≥ 0` (WLOG `K ≥ 0` by replacing `K` with `max K 0`). Then `MeasureTheory.norm_integral_le_of_norm_le` and integrability of `(1+|t|)^K e^{-π|t|}` (TauCeti `TauCeti.MeasureTheory.Integral.Exp.Decay` has such lemmas; grep `integrable_one_add_abs_rpow_mul_exp`).

### C4c `integral_mbIntegrand_eq_neg_tsum_residue` [O]
For each `N`, apply `TauCeti.Contour.integral_vertical_sub_eq_two_pi_mul_sum_residue_of_norm_le` with `c = N + θ`, `d = σ` and `P_N = {n : n ≤ N} ∪ {ν + n : Re ν + n < N + θ}` (finite, as `Finset.image`):
- `hFc`, `hFd`: differentiability off poles. Mimic `differentiableAt_hypergeometricMellinBarnesIntegrand` in `Barnes/Contour.lean`.
- `hmero`: `meromorphicAt` from `Meromorphic.Gamma` compositions, as in `meromorphicAt_hypergeometricMellinBarnesIntegrand`.
- Horizontal decay `hbound`: Stirling on vertical strips, `TauCeti.exists_norm_Gamma_add_vertical_strip_le` (per fixed `N` the strip is bounded, so non-uniform constants are fine).
- Integrability on the two lines: from C4a, or as in `Complex.integrable_Gamma_mul_Gamma_mul_Gamma_mul_Gamma_mul_one_sub_cpow`.

This gives `∫_{N+θ} - ∫_σ = 2π Σ_{P_N} Res`. Let `N → ∞` with C4b. The residue sums over `P_N` converge to `Σ' Res_n + Σ' Res_{ν+n}`, because both series are summable (C3c/C3d) and `P_N` exhausts both families. Use `HasSum.add` and `tendsto` of partial sums along the two cofinal index maps.

Sign check: TauCeti gives `∫_c - ∫_d = 2π Σ Res` for `c > d`, so `(2π)⁻¹ ∫_σ = -Σ Res + o(1)`.

### C5 `ordinaryHypergeometric_one_sub_eq_connection` (Eq. 514) [S, once C1–C4 exist]
Pick `σ = max(-Re a, -Re b)/2` (negative, above `-Re a` and `-Re b`, below `0 < Re ν`; copy the `σ'` construction in `eulerIntegral_eq_hypergeometricMellinBarnes`). Then C1, then C4c, then C3c and C3d. Algebra: `Γ(c)/(ΓaΓbΓ(c-a)Γ(c-b)) · ΓaΓbΓ(ν) = Γ(c)Γ(ν)/(Γ(c-a)Γ(c-b))`, with nonvanishing of all Gammas by `Complex.Gamma_ne_zero_of_re_pos` (`Re(c-a) = Re(b+ν) > 0`). Use `field_simp; ring`.
C5b (real form): push casts, apply C5 with `y := (y : ℂ)`, `‖y‖ = y < 1`, `‖1 - y‖ = 1 - y < 1`.

### C6 analyticity [H/S]
- C6a: `(ordinaryHypergeometricSeries ℂ a b c).hasFPowerSeriesOnBall` with radius `= 1` (`ordinaryHypergeometricSeries_radius_eq_one`, hypothesis `habc`), then `HasFPowerSeriesOnBall.analyticAt_of_mem` (or `.analyticOnNhd`). Note `ordinaryHypergeometric = (series).sum` by definition.
- C6b/C6c: `analyticAt_const.mul (C6a …)`, with the hypotheses from C2c and `Re a, Re b, Re(c-a), Re(c-b) > 0`.

### C7 log case, DLMF 15.8.10 [O]
Route: same contour shift with `ν = m`. The poles `s = 0, …, m-1` are simple (only `Γ(-s)`), and give `connLogFinite` exactly as in C3a with `Γ(m-k) = (m-k-1)!`. The poles `s = m + n` are double (C7a).
- C7a `residue_mbIntegrand_nat_double`: Laurent expansion at `s = m+n+ε`:
  `Γ(-s)Γ(m-s) = (-1)^m/((m+n)! n! ε²) · (1 - (ψ(m+n+1) + ψ(n+1)) ε + O(ε²))`, using `Γ(-k+δ) = (-1)^k/(k! δ) (1 + ψ(k+1) δ + O(δ²))`,
  `Γ(a+s)Γ(b+s)y^s = G₀ (1 + (log y + ψ(a+m+n) + ψ(b+m+n)) ε + …)`.
  Residue = coefficient of `ε⁻¹` = `(-1)^m G₀/((m+n)! n!) (log y - connLogDigamma a b m n)` ✓ (consistent with numerically verified 15.8.10).
  Lean: TauCeti `TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul` (order −2), or write the integrand as `g(s)/(s-p)²` with `g` analytic and use the derivative formula for second-order poles (grep TauCeti `Residue/` for `residue_div_sub_sq` / `deriv`). `Complex.digamma = logDeriv Gamma` (`Complex.digamma_def`). `Complex.digamma_apply_add_nat` and `digamma_nat_add_one` handle the shifts.
- Main 15.8.10: as C5, with the `ε²` bookkeeping. Then `(k+m)! = m! (m+1)_k` turns the series into `connLogSeries`.
- C7b: `A y = Γ(c)[(Γ(a+m)Γ(b+m))⁻¹ connLogFinite + (-1)^m y^m/(ΓaΓb) Σ coef_k D_k y^k]` and `B y = -(-1)^m Γ(c)/(ΓaΓb m!) ₂F₁(a+m,b+m;m+1;y)`. Analyticity of the digamma series: `differentiableOn_tsum_of_summable_norm` with `|D_k| ≤ C log(k+2)` (`digamma` asymptotics: TauCeti `Gamma/SectorialDigamma.lean`) times the geometric majorant.

*Fallback for C7* (if the double-pole route stalls): take `c = a+b+m+ε` in C5 and let `ε → 0`. This needs continuity of both sides in `ε` (`₂F₁` is continuous in `c` locally uniformly; TauCeti `Kummer/Parameters.lean` is the confluent analogue to copy) and the expansion `Γ(-ε-m)y^{m+ε}·(…) + Γ(ε+m)(…)`, whose poles at `ε = 0` cancel. This route is longer, so prefer the residue route.

### C8 Euler's transformation `ordinaryHypergeometric_eq_one_sub_cpow_mul` [S]
Not in Mathlib or TauCeti (checked). Route: Pfaff twice.
Pfaff: `₂F₁(a,b;c;z) = (1-z)^{-a} ₂F₁(a, c-b; c; z/(z-1))`. Prove it from Euler's integral `Complex.regularizedGaussHGFun_eq_eulerIntegral` (TauCeti `EulerIntegral/Basic.lean`; the integral runs over `t^{b-1}(1-t)^{c-b-1}(1-zt)^{-a}`, needs `0 < Re b < Re c`) with `t ↦ 1 - t` (`intervalIntegral.integral_comp_sub_left`): `1 - z(1-t) = (1-z)(1 - (z/(z-1)) t)`. Take `‖z‖ < ½` (then `‖z/(z-1)‖ < 1`, `Complex.mul_cpow_ofReal_nonneg`-type splitting of the power needs `1 - z` and the second factor in the slit plane). Second step: apply Pfaff to `₂F₁(c-b, a; c; w)` (symmetry `a ↔ b` of `ordinaryHypergeometric`, needs `0 < Re a < Re c`) with `w = z/(z-1)`, `w/(w-1) = z`, `1 - w = (1-z)⁻¹`. Together: `(1-z)^{-a}(1-z)^{c-b} ₂F₁(c-a, c-b; c; z)`. Extend from `‖z‖ < ½` to `‖z‖ < 1` by `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` on `ball 0 1`: both sides are analytic there (C6a; `(1-z)^{c-a-b}` is analytic since `1 - z ∈ slitPlane`).
*Simpler alternative:* compare power-series coefficients. Euler's transformation is equivalent to `∑_{k} C(c-a-b, n-k)(-1)^{n-k} (c-a)_k(c-b)_k/((c)_k k!) = (a)_n(b)_n/((c)_n n!)`, a Pfaff–Saalschütz-type identity. TauCeti `ChuVandermonde.lean` / `Hypergeometric/Sums.lean` may already contain a usable finite sum; grep `Saalschutz`.
*Only the special case is needed by `Decomposition`*: `a = b = μ + ½`, `c = μ + 1`, giving `₂F₁(μ+½, μ+½; μ+1; y) = (1-y)^{-μ} ₂F₁(½,½;μ+1;y)`. If the general theorem is hard, add a specialised lemma; record it under "Statement changes".

---

## Part T — `Trapezoid.lean`

Definitions: `strip a`, `trapezoidSum f h = h Σ_{n∈ℤ} f(nh)`, `fourierOnReal f ξ = ∫ exp(-2πitξ) f(t) dt`, `poleCorrection h p r`, `StripDecay f a` (uniform polynomial decay `C(1+|Re z|)^{-b}`, `b > 1`, on each closed sub-strip `|Im z| ≤ a' < a`).

### T1 `trapezoidSum_eq_tsum_fourierOnReal` [S]
Let `g t = f(t h)`. Mathlib `Real.tsum_eq_tsum_fourier_of_rpow_decay (hc) (hb) (hf) (hFf) 0` gives `Σ g(n) = Σ 𝓕g(n) · fourier n 0 = Σ 𝓕g(n)`. Then `𝓕g(k) = h⁻¹ f̂(k/h)` by the substitution `t ↦ t/h` (`MeasureTheory.integral_comp_mul_left` / `Real.fourierIntegral` scaling; unfold with `Real.fourier_real_eq_integral_exp_smul`, which states `𝓕 f w = ∫ v, exp(↑(-2π v w) * I) • f v`). Decay of `𝓕 g` comes from `hFf` by scaling. Note `fourier n (0 : UnitAddCircle) = 1` (`fourier_coe_apply`, `fourier_zero`-type simp lemmas).

### T2a `fourierOnReal_eq_integral_shift` [O]
Cauchy on rectangles `[-R, R] × [0, s]`: `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` applied to `F z = exp(-2πizξ) f z`, which is differentiable on the closed rectangle because `|s| < a`. The vertical sides are bounded by `|s| · sup |F| ≤ |s| e^{2π|s||ξ|} C(1+R)^{-b} → 0` (`StripDecay` with `a' = |s|`). Pass `R → ∞` with `intervalIntegral_tendsto_integral` on both horizontal lines (integrable by `StripDecay`). TauCeti has packaged versions: `TauCeti.Contour.tendsto_intervalIntegral_horizontal` and `TauCeti.Contour.integral_vertical_sub_eq_two_pi_mul_sum_residue` are the vertical-line analogues. Rotating by `I` (`z ↦ I z`) turns horizontal lines into vertical ones, which can save work; this needs importing `TauCeti.Analysis.Contour.Residue.VerticalLineShift` (allowed).

### T2b `norm_fourierOnReal_le` [H once T2a exists]
For `ξ ≥ 0` shift to `-s`; for `ξ < 0` shift to `+s`. Then `|exp(-2πi(t ∓ is)ξ)| = e^{∓2πsξ} = e^{-2πs|ξ|}`, and `norm_integral_le_integral_norm` plus `hM`.

### T3 `norm_trapezoidSum_sub_integral_le` [S]
From T1: `trapezoidSum - ∫f = Σ_{k≠0} f̂(k/h)`, since the `k = 0` term is `∫ f` (`tsum_eq_add_tsum_ite` / `Summable.tsum_eq_zero_add` on ℤ). T2b with `s = a' < a` gives `‖Σ_{k≠0}‖ ≤ 2M Σ_{k≥1} e^{-2πa'k/h} = 2M/(e^{2πa'/h} - 1)` (`tsum_geometric_of_lt_one` after `Int` → `ℕ` splitting: `tsum_of_nat_of_neg_add_one`). Let `a' → a⁻` (`le_of_tendsto` with continuity of `a' ↦ 2M/(e^{2πa'/h}-1)`). Hypotheses for T1: decay of `f̂` from T2b (exponential implies `O(|ξ|^{-b})`), continuity from `hf` on the real axis.

### T4a/T4 pole version [O]
Same rectangle argument on `[-R,R] × [-s, 0]` with the residue theorem for rectangles: TauCeti `TauCeti.Contour.rectangle_boundary_integral_eq_residues` (file `Contour/Residue/Rectangle.lean`), or simple poles only: `F = g/(z-p)` and `Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable`. Each pole `p` with `Im p < 0` crossed by the downward shift contributes `-2πi r_p e^{-2πipξ}`, as stated. For `ξ < 0` shift up; poles with `Im p > 0` contribute `+2πi r_p e^{-2πipξ}`. Summing over `k ≠ 0`, `Σ_{k≥1} e^{-2πipk/h} = e^{-2πip/h}/(1 - e^{-2πip/h})` (geometric, `|e^{-2πip/h}| = e^{2π Im p/h} < 1` for `Im p < 0`). This gives `poleCorrection`. The `k = 0` term is `∫ f`. The remainder is bounded exactly as in T3, using lines beyond all poles.

---

## Part B — `Bartky.lean`

Definitions: `P1dLimb` (Eq. 197, `s_max = 1`), `K_legendre α q u w` (`u = 1 - k`), `bartkyIntegrand` (so `K_bartky = ∫_{Ioi 0} bartkyIntegrand`, by `rfl`), `gd β = arctan (sinh β)`, `bartkyIntegrandC`, `bartkyPoleHeight x = arccos √x`, `bartkyResidueConst α q u x = q x^{-(α+2)/2} / (2√((1-x)(1-u(1-x))))`, `bartkyPoleCorrection = 2πQ/(e^{2πθ₀/h} - 1)`.

### B1 Gudermannian facts [H]
- `cos_gd`: `Real.cos_arctan : cos (arctan x) = 1/√(1+x²)`, `Real.cosh_sq : cosh² = sinh² + 1`, `Real.sqrt_sq (cosh_pos _).le`.
- `sin_gd`: `Real.sin_arctan`, `Real.tanh_eq_sinh_div_cosh`.
- `hasDerivAt_gd`: `(Real.hasDerivAt_arctan _).comp _ (Real.hasDerivAt_sinh _)`, then `1/(1+sinh²) · cosh = 1/cosh` (`field_simp`, `cosh_sq`).
- `gd_image_Ioi`: `gd` is strictly monotone (`Real.arctan_strictMono.comp Real.sinh_strictMono`) and continuous, with `gd 0 = 0` and limit `π/2` (`Real.tendsto_arctan_atTop`, `Real.tendsto_sinh_atTop`?). Use `ContinuousOn.image_Ioi`-type lemmas or prove both inclusions: for `ϑ ∈ (0, π/2)` take `β = arsinh (tan ϑ)` (`Real.arctan_tan`, `Real.sinh_arsinh`).
- `injOn_gd`: from strict monotonicity.
- `one_sub_mul_sin_gd_sq`: `sin_gd`, `tanh = sinh/cosh`, `field_simp`, `cosh_sq`, `ring`.
- `legendreIntegrand_gd_mul_deriv` [S]: `cos_gd`, `Real.inv_rpow (cosh_pos _).le`, `Real.rpow_neg`, `Real.sqrt_div' _ (sq_nonneg _)` with `one_sub_mul_sin_gd_sq`, `Real.sqrt_sq`. The bracket `1 + q/(1 - w/cosh²) = 1 + q cosh²/(cosh² - w)` uses the field identity `q / (1 - w / c) = q * c / (c - w)` for `c ≠ 0` (true also when `c = w`, both sides `0`; `field_simp` after `by_cases c = w`). Case split on `Real.sqrt(1 + u sinh²) = 0`: both sides are 0 (`div_zero`, `zero_mul`).

### B2 `K_legendre_eq_K_bartky` [S]
`intervalIntegral.integral_of_le` (π/2 ≥ 0), then `MeasureTheory.integral_Ioc_eq_integral_Ioo`, then `gd_image_Ioi ▸ MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (fun β _ ↦ (hasDerivAt_gd β).hasDerivWithinAt) injOn_gd`. Then `|cosh⁻¹| = cosh⁻¹` and `setIntegral_congr_fun` with `legendreIntegrand_gd_mul_deriv`. `integral_image_eq_integral_abs_deriv_smul` needs no integrability hypothesis, so the statement needs no hypotheses at all.

### B3 Eq. (197) → (526) → (525)
- `P1dIntegrand_subst` [S]: pure algebra. Use `s - s₋ = x sin²ϑ`, `s₊ - s = 4zp(1 - k sin²ϑ)` (from `sPlus - sMinus = 4zp` and `x = 1 - sMinus`), `Real.sqrt_mul (by positivity : 0 ≤ x sin²ϑ)`, `Real.sqrt_mul_self`, `√x/√(4zp) = √k` (`Real.sqrt_div'`), `(x cos²)^{α/2+1} = x^{α/2+1} cos^{α+2}` (`Real.mul_rpow`, `Real.rpow_natCast`, `← Real.rpow_mul`), and `sin ϑ > 0`, `cos ϑ > 0` on `(0, π/2)`.
- `P1dLimb_eq_K_legendre` [S]: substitution `s = 1 - x cos²ϑ`, which is monotone on `[0, π/2]` and maps `0 ↦ s₋`, `π/2 ↦ 1`. Use `intervalIntegral.integral_comp_mul_deriv` (`∫_{a}^{b} (g ∘ f) * f' = ∫_{f a}^{f b} g`) with `f ϑ = 1 - x cos² ϑ` and `f' = 2x cos ϑ sin ϑ`, then `intervalIntegral.integral_congr` with `P1dIntegrand_subst`. Continuity of `g` on `[s₋, 1]` fails at the endpoints (integrable singularity), so use the improper version `intervalIntegral.integral_comp_mul_deriv''` or `integral_image_eq_integral_abs_deriv_smul` on `Ioo` as in B2. The second is recommended: no continuity hypotheses.
- `P1dLimb_eq_K_bartky` [H]: `P1dLimb_eq_K_legendre` then `K_legendre_eq_K_bartky` (which has no hypotheses, so `x = 1`, i.e. `z = p`, causes no trouble). `yVar = 1 - kVar` by definition.

### B4 evenness [H]
`bartkyIntegrand_neg`: `Real.cosh_neg`, `Real.sinh_neg`, `neg_sq`. `K_bartky_eq_half_integral`: `MeasureTheory.integral_comp_abs` (`∫ f|x| = 2∫_{Ioi 0} f`) with `f |x| = f x` by evenness (`abs` cases), then `field_simp`.

### B5 complex strip [S]
- `bartkyIntegrandC_ofReal`: `Complex.ofReal_cpow` (base ≥ 0) for `cosh^{-(α+3)}` and for `(1 + u sinh²)^{-1/2} = (Real.sqrt …)⁻¹` (`Real.sqrt_eq_rpow`, `Real.rpow_neg`), plus `Complex.ofReal_cosh`, `Complex.ofReal_sinh`, `push_cast`.
- `cosh_mem_slitPlane`: `Complex.cosh_add` with `β = a + bi` gives `Re cosh β = cosh a cos b > 0` for `|b| < π/2` (`Real.cos_pos_of_mem_Ioo`). Then `Complex.mem_slitPlane_iff` (left disjunct).
- `one_add_mul_sinh_sq_mem_slitPlane`: `1 + u sinh² = (1-u)·1 + u·cosh²` (`Complex.cosh_sq`). Show `cosh² β ∈ slitPlane`: `cosh² β = (1 + cosh 2β)/2`, and `1 + cosh 2β ∉ (-∞,0]` because `Im(cosh 2β) = sinh 2a sin 2b = 0` forces `a = 0` (value `1 + cos 2b > 0`) or `b = 0` (value `1 + cosh 2a > 0`). Then `Complex.starConvex_one_slitPlane` with `starConvex` membership (`StarConvex` def, weights `1-u`, `u`).
- `cosh_sq_eq_iff` [S]: `cosh β = ±√x`. Since `Re cosh β > 0`, only `+√x`. `cosh(a+bi) = √x` real forces `sinh a sin b = 0`; `b = 0` is impossible (`cosh a ≥ 1 > √x`), so `a = 0` and `cos b = √x`, giving `b = ±arccos √x` (`Real.arccos_cos` on `[0, π]`, with `b ∈ (-π/2, π/2)`). Converse: `Complex.cosh_mul_I`-type lemma (`cosh (x * I) = cos x`), `Real.cos_arccos`, `Real.sq_sqrt`.
- `differentiableOn_bartkyIntegrandC`: product of `DifferentiableAt.cpow` (base in slitPlane, by the two lemmas above), `DifferentiableAt.div` (denominator `cosh² - x ≠ 0` off the poles, by `cosh_sq_eq_iff`), and `fun_prop` for `cosh`/`sinh`.
- Simple poles [S]: let `D β = cosh² β - x`, with `D(iθ₀) = 0` and `D'(iθ₀) = 2 cosh sinh = 2√x · i sin θ₀ = 2i√(x(1-x)) ≠ 0` (`Complex.sinh_mul_I`, `Real.sin_arccos`). Set `g β = (β - iθ₀) f(β)` for `β ≠ iθ₀`, `g(iθ₀) := N(iθ₀)/D'(iθ₀)` with `N = q cosh^{-(α+3)} (1+u sinh²)^{-1/2} cosh²`. Analyticity of `g`: `D β = (β - iθ₀) · dslope D (iθ₀) β` (`dslope`, `AnalyticAt.dslope`? or `HasFPowerSeriesAt.has_fpower_series_dslope_fslope`; simplest: `Function.update` and `AnalyticAt` of `dslope` via `analyticAt_dslope`-type lemma, grep Mathlib `AnalyticAt.dslope`). Value: `N(iθ₀) = q x^{-(α+3)/2} (1 - u(1-x))^{-1/2} x` (`cosh(iθ₀) = √x > 0`, so cpow of a positive real), divided by `2i√(x(1-x))`, gives `-iQ` (`1/i = -i`). The pole at `-iθ₀` is symmetric, with `D' = -2i√(x(1-x))` and residue `+iQ`.
- `norm_bartkyIntegrandC_le` [S]: `|cosh β|² = sinh²a + cos²b ≥ sinh² a ≥ (e^{|a|}/4)²` for `|a| ≥ 1`; `|cosh β|^{-(α+3)} = |cosh β|^{-(α+3)}` (`Complex.norm_cpow_eq_rpow_re_of_pos`, real exponent, base in slitPlane, so `arg` bounded by `π/2` and the `e^{arg · im}` factor is 1 since the exponent is real); `|1 + u sinh²|^{-1/2} ≤ (cos a' · min(1, cos² a'))^{-1/2}` (convex combination of `1` and `cosh²β`, `|arg cosh² β| ≤ 2|b|`); bracket `≤ 1 + Q₀ |cosh²|/|cosh² - x| ≤ 1 + Q₀ · 2` for `|a| ≥ 1` (`|cosh²| ≥ sinh² 1 > 1 ≥ x₂ + …`, so `|cosh² - x| ≥ |cosh²|/2` once `|cosh²| ≥ 2`; adjust the threshold `|Re β| ≥ 1` to `≥ 2` if needed and record it).

### B6 `bartky_trapezoid_error` [S, after T4]
Apply T4 to `f = bartkyIntegrandC α q u x` with `a = a'' ∈ (a', π/2)`, `P = {±iθ₀}`, `r = ∓iQ` (B5). `M` comes from B5 integrated over the lines (`∫ e^{-(α+3)|t|}` plus a compact piece `|t| ≤ 1` bounded by continuity on the compact set `[-1,1] × [θ₀', a'']`, uniformly in `(u,x,q)` by joint continuity on a compact set: `IsCompact.exists_bound_of_continuousOn`). Then:
- `trapezoidSum f h = h Σ f(nh)`, real on the reals (`bartkyIntegrandC_ofReal`); `h/2 Σ = ½ trapezoidSum`.
- `∫_ℝ f = 2 K_bartky` (B4).
- `Σ_P poleCorrection = 2 · bartkyPoleCorrection`: for `p = iθ₀`, `2πi(-iQ) e^{-2πθ₀/h}/(1 - e^{-2πθ₀/h}) = 2πQ/(e^{2πθ₀/h} - 1)`, and the same value for `p = -iθ₀`.
- Divide by 2, `C := M`, and bound `2M/(e^{2πa''/h} - 1) ≤ 2M/(e^{2πa'/h} - 1)`.
Uniformity: `θ₀ = arccos √x ≤ arccos √x₁ < a'` for `x ≥ x₁` (`Real.arccos` antitone, `Real.sqrt_le_sqrt`).

---

## Part D — `Decomposition.lean`

Definitions: `nuOf`, `zChord p y = -p(1-2y) + √(p²(1-2y)² + 1 - p²)`, `xChord`, `qChord`, `K_chord α p y = K_bartky α (q y) y (x y)`, `K_sing` (Eq. 541), `K_reg = K_chord - y^ν K_sing`, `K_singLog`, `K_regLog`, `J_bartky μ u = K_bartky (2μ-3) 0 u 0`, `regPart`, `singPart`, `singLogPart`, `K_bartkyC`.

Key identities (all verified numerically):
- `J_μ(u) = ½ B(½, μ+½) ₂F₁(½,½;μ+1;1-u)`, where `B(½, μ+½) = √π Γ(μ+½)/Γ(μ+1)`.
- 15.8.4 for `a = b = ½`, `c = μ+1`: `J_μ(y) = regPart μ y + y^μ singPart μ y`, with `regPart μ = √πΓ(μ)/(2Γ(μ+½)) ₂F₁(½,½;1-μ;y)` and `singPart μ = Γ(μ+½)Γ(-μ)/(2√π) ₂F₁(μ+½,μ+½;1+μ;y)`.
- Euler: `₂F₁(μ+½,μ+½;μ+1;y) = (1-y)^{-μ} ₂F₁(½,½;μ+1;y)`, and reflection `Γ(-μ)Γ(μ+1) = -π/sin πμ` give `singPart μ y = -J_μ(1-y)/((1-y)^μ sin πμ)`.
- `K(u; w) = J_ν(u) + q Σ_j w^j J_{ν+j}(u)`, and `sin π(ν+j) = (-1)^j sin πν`. Hence `Σ_j q (x y)^j singPart(ν+j)(y) = -q/(k^ν sin πν) Σ_j (-xy/k)^j J_{ν+j}(k)`, which is Eq. 541.

### D1 chord [H/S]
- `zChord_zero`: `simp`, `Real.sqrt_one`, `ring`.
- `xChord_zero`: unfold `xVar`, `zChord_zero`, `ring`.
- `xChord_zero_lt_one`: `4p(1-p) < 1 ⟺ 0 < (1-2p)²`, `nlinarith`.
- `yVar_zChord` [S]: for `y` near 0, `z = zChord p y > 0` (continuity, `z(0) = 1-p > 0`), and `z² + 2p(1-2y)z - (1-p²) = 0` (`Real.sq_sqrt`, discriminant `> 0`). Then `kVar = x/(4zp) = 1 - y` by `field_simp; nlinarith`/`linear_combination`.
- `analyticAt_zChord` [S]: no `AnalyticAt` lemma for `Real.sqrt` exists in this Mathlib. Use `Real.sqrt t = t ^ (1/2 : ℝ)` and the binomial series `Real.one_add_rpow_hasFPowerSeriesAt_zero` (Mathlib `Analysis/Analytic/Binomial.lean`) after writing `D(y) = D(0)(1 + (D(y)/D(0) - 1))` with `D(0) = 1 > 0`: `√D(y) = √D(0) · (1 + ε(y))^{1/2}`, `ε` polynomial with `ε(0) = 0`. Compose with `AnalyticAt.comp` and `analyticAt` of polynomials (`fun_prop` may handle the polynomial part). Alternative: complex `cpow` is analytic on the slit plane (`analyticAt_cpow_const`-type lemma; grep `AnalyticAt.cpow`), restrict to ℝ via `AnalyticAt.restrictScalars` plus `Complex.reCLM` / `Complex.ofRealCLM` compositions.
- `analyticAt_xChord`, `analyticAt_qChord` [H]: polynomial in `zChord`, so `AnalyticAt` algebra (`.mul`, `.sub`, `.pow`, `analyticAt_const`).

### D2 `j`-series [S]
- `K_bartky_eq_J_tsum`: pointwise `q cosh²/(cosh² - w) = q Σ_j w^j cosh^{-2j}` (`hasSum_geometric_of_norm_lt_one` with ratio `w/cosh²`, `|w/cosh²| ≤ |w| < 1`). Interchange with `MeasureTheory.integral_tsum` or `hasSum_integral_of_dominated_convergence`, dominated by `|w|^j · cosh^{-2ν} (1 + u sinh²)^{-1/2}`, which is integrable on `Ioi 0` for `ν > 0` (`cosh^{-2ν} ≤ 2^{2ν} e^{-2νβ}`). Also `cosh^{-(α+3)} cosh^{-2j} = cosh^{-(2(ν+j)-3+3)}` (`Real.rpow_add`, `Real.rpow_natCast`).
- `J_bartky_eq_hypergeometric`: substitution `t = tanh² β` (or via `K_legendre_eq_K_bartky` and `t = sin² ϑ`) gives `J_μ(u) = ½∫_0^1 t^{-1/2}(1-t)^{μ-1/2}(1-(1-u)t)^{-1/2} dt`. Then TauCeti `Complex.regularizedGaussHGFun_eq_eulerIntegral` with `a = ½`, `b = ½`, `c = μ+1`, `z = 1-u` (`Complex.eulerIntegral`; check its normalisation in `EulerIntegral/Basic.lean` lines 80–100), and `ordinaryHypergeometric = Γ(c) · regularized` (`Complex.ordinaryHypergeometric_div_Gamma_eq`, used in `MellinBarnes.lean`).

### D3 termwise connection [S]
- `J_bartky_connection`: D2b plus C5b with `a = b = ½`, `c = μ + 1` (excess `μ`). Simplify coefficients with `Complex.Gamma_one_half_eq` (`Γ(½) = √π`) and `Complex.Gamma_add_one`.
- `singPart_eq_J_bartky`: C8 (special case) plus D2b at `u = 1 - y` plus `Complex.Gamma_mul_Gamma_one_sub (-μ)`: `Γ(-μ)Γ(1+μ) = π/sin(-πμ)`.
- `exists_norm_regPart_le` [S]: prefactor `√πΓ(μ)/(2Γ(μ+½))` is bounded for `μ ≥ ν` (log-convexity or `Gamma_mul_Gamma_add_half` / ratio monotonicity: `Γ(μ)/Γ(μ+½) ≤ Γ(ν)/Γ(ν+½)`, decreasing in `μ`). Series: `|(½)ₙ²/(n!(1-μ)ₙ)| ≤ n² 2^{n-2}/d²`, with `d = dist(ν, ℤ) = dist(μ, ℤ)` (the k-th nearest integer to `μ - 1` among `0..n-1` is at distance `≥ max(d, ⌊(k-1)/2⌋)`). So on `‖y‖ ≤ ¼` the sum is `≤ Σ n² 2^{n-2} 4^{-n}/d²`.
- `exists_norm_singPart_le`: via `singPart_eq_J_bartky`-type bound `‖singPart μ y‖ ≤ C (1-‖y‖)^{-μ-1/2}`, or directly: the coefficients of `₂F₁(μ+½,μ+½;1+μ;·)` are `≤ (μ+½)ₙ/n!` (since `(μ+½)ₙ ≤ (μ+1)ₙ`), so the sum is `≤ (1-‖y‖)^{-(μ+½)} ≤ (4/3)^{μ+½} ≤ C 2^j`. The prefactor `|Γ(μ+½)Γ(-μ)|/(2√π) = π Γ(μ+½)/(2√π |sin πμ| Γ(μ+1))` is bounded, since `|sin π(ν+j)| = |sin πν|`.

### D4 matching [S]
For `y ∈ (0, r)`, small `r` (so that `|x(y)| < 1`, `|x y/(1-y)| < 1`, `y < ¼`):
- `K_reg_eq_tsum_regPart` and `K_sing_eq_tsum_singPart`: start from `K_bartky_eq_J_tsum` for `K_chord` (`u = y`, `w = x`) and for the `K_sing` integral (`u = 1-y`, `w = -xy/(1-y)`). Apply `J_bartky_connection` termwise and `singPart_eq_J_bartky` termwise. Split `Σ(reg + y^{ν+j} sing) = Σ reg + y^ν Σ y^j sing` (`tsum_add`, summability from D3c/D3d). Use `y^{ν+j} = y^ν y^j` (`Real.rpow_add`, `Real.rpow_natCast`) and `sin π(ν+j) = (-1)^j sin πν` (`Real.sin_add_int_mul_pi`, or `Real.sin_add_nat_mul_pi` if it exists; else induction with `Real.sin_add_pi`).

### D5 analyticity [O for `analyticAt_K_reg`, S for the rest]
- `analyticAt_K_sing`: define the complex series `S(y) = singPart ν y + q_C(y) Σ_j (x_C(y) y)^j singPart(ν+j) y` with complexified chord `x_C`, `q_C` (complex analytic at 0, by D1 complexified). It is analytic at 0 (`differentiableOn_tsum_of_summable_norm` on a small ball, M-test from D3d and `|x_C y| ≤ ¼`), and `DifferentiableOn.analyticAt`. By D4, `K_sing = re ∘ S ∘ ofReal` on `(0, r)`. Both are real-analytic at 0 (`K_sing` itself directly: it is an integral analytic in parameters. Simplest: prove `K_sing y = re (S y)` on a whole real neighbourhood of 0, using the same D2a/D3b argument for `y ∈ (-r, 0)`, where everything is still convergent; the D3b identity holds for `y ∈ (-1, 1)` by the identity theorem in `y`). Then `AnalyticAt.restrictScalars` + `Complex.reCLM.analyticAt.comp` + `Complex.ofRealCLM.analyticAt`.
- `analyticAt_K_reg` (the main theorem): let `G(y) = regPart ν y + q_C Σ x_C^j regPart(ν+j) y` (analytic at 0 by D3c). Then:
  1. `K_chordC(y) := ∫ bartkyIntegrandC α q_C(y) y x_C(y) β dβ` (complex `y`) is holomorphic on `ball 0 r \ (-∞, 0]`. Parametric holomorphy: `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, or `DifferentiableOn` of parametric integrals (TauCeti `MellinBarnes.lean` builds `analyticOnNhd_integral_…` this way; copy).
  2. `K_chordC = G + y^ν S` on `(0, r)` (D4), hence on the slit ball, by `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` (the slit ball is preconnected: star-convex about `r/2`).
  3. For `y ∈ (-r, 0)`: `Re K_chordC(y - iδ) → K_chord(y)` (D9 plus continuity of `q_C`, `x_C`), and `G(y - iδ) + (y-iδ)^ν S(y - iδ) → G(y) + |y|^ν e^{-iπν} S(y)` (`Complex.cpow` continuity from below the cut: `Complex.tendsto_cpow_..._of_im_neg`, or explicit `arg → -π`, `Complex.arg_..._of_im_neg`). Taking real parts (`G`, `S` real on reals): `K_chord(y) = G(y) + cos(πν)|y|^ν S(y)`.
  4. Hence `K_reg(y) = G(y)` for `y ∈ (-r, r)`: for `y > 0` by step 2, for `y < 0` by step 3 and `Real.rpow_def_of_neg`, for `y = 0` by continuity or by `Real.zero_rpow` and evaluating D2a at `u = 0` directly. So `K_reg =ᶠ[𝓝 0] re ∘ G ∘ ofReal`, which is analytic (`AnalyticAt.congr`).
- `K_chord_eq_reg_add_sing` [H]: `unfold K_reg; ring`.
- `K_chord_eq_of_neg` [H]: `unfold K_reg`, `Real.rpow_def_of_neg hy`, `Real.log` of negative = `Real.log |y|` (`Real.log_abs`), `Real.rpow_def_of_pos (abs_pos.2 hy.ne)`, `ring` with `mul_comm ν π`.

### D6 `tendsto_re_K_bartkyC_sub_I` (D9) [S]
`tendsto_integral_filter_of_dominated_convergence`. Pointwise limit: for `1 + u sinh² > 0`, continuity of `cpow` at a positive real. For `1 + u sinh² < 0`, `(1 + (u - iδ) sinh²)^{-1/2}` with imaginary part `-δ sinh² < 0` tends to `i|1 + u sinh²|^{-1/2}`, so the real part tends to 0 = the Lean value of the real integrand (`Real.sqrt` of negative is 0, `div_zero`). Use `Complex.cpow_def`, `Complex.log` limits from below (`Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero`). The branch point itself is a null set. Domination: `|1 + (u - iδ) sinh²| ≥ |1 + u sinh²|`, so `‖·‖ ≤ cosh^{-(α+3)} |1+u sinh²|^{-1/2} (1 + |q| cosh²/(cosh² - w))`, which is integrable: `|1 + u sinh²|^{-1/2}` has an integrable `|β - β*|^{-1/2}` singularity, and for large `β` it is `≤ C e^{-β}`.

### D7 odd integer α [O, after C7]
- `J_bartky_connection_nat`: D2b plus C7b with `a = b = ½`, `c = m+1`. Coefficient of `y^m log y`: `-(-1)^m Γ(m+1)/(Γ(½)² m!) ₂F₁(m+½, m+½; m+1; y) · ½√πΓ(m+½)/m! = singLogPart m y`.
- `singLogPart_eq_J_bartky`: C8 special case plus D2b.
- `analyticAt_K_singLog`: as `analyticAt_K_sing`.
- `analyticAt_K_regLog`: as `analyticAt_K_reg`, with `y^m log y` instead of `y^ν`. Boundary value: `Re[(y - i0)^m log(y - i0)] = y^m log|y|` (`Complex.log` from below has `arg → -π`), so `K_chord = G + y^m Real.log y · S` on both sides.
- `K_chord_eq_regLog_add_singLog` [H]: `unfold K_regLog; ring`.

---

## Suggested worker allocation

| Wave | Items | Tier |
|---|---|---|
| 1 | C1, C2a, C2c, C6a–C6c, B1 (all), B4, D1 (`zChord_zero`, `xChord_zero`, `xChord_zero_lt_one`, `analyticAt_xChord`, `analyticAt_qChord`), D5 trivial pair, `K_chord_eq_regLog_add_singLog` | H |
| 1 | C2b, C3a, C3b, T1, B2, B3 (`P1dIntegrand_subst`), B5 (slitPlane lemmas, `cosh_sq_eq_iff`, `bartkyIntegrandC_ofReal`), D1 (`yVar_zChord`, `analyticAt_zChord`) | S |
| 2 | C3c, C3d, C4b, C5, C8, T2b, T3, B3 rest, B5 rest, D2, D3, D6 | S |
| 2 | C4a, C4c, T2a | O |
| 3 | T4a/T4, B6, D4, D5 main, C7 | S/O |
| 4 | D7 | O |

---

## Statement changes

(Record every change to a theorem statement here: date, lemma, old → new, reason, numerical evidence.)

- 2026-12-09 (architect): `exists_norm_singPart_le` bound changed from `C` to `C * 2 ^ j` before handing out the file. `singPart (ν + j)` grows like `(1 - ‖y‖)^{-(ν+j)}`, so no `j`-uniform bound exists.

## Bridge to Track 3 (later, separate file `Pizzetti/Limb/Bridge.lean`)
Once Track 3 proves `P_alpha α z p = P1d…` on the limb (Green's theorem, paper Eq. 197), compose with `P1dLimb_eq_K_bartky` to get `P_alpha = -(2√k x^{α/2+1}/(α+2)) K_bartky …` (Eq. 525). Along the chord, `K_bartky α (p²-z²) (yVar z p) (xVar z p) = K_chord α p y` by `yVar_zChord`.

## Appendix: numerical checks (mpmath, 30–40 digits)

```python
from mpmath import *
mp.dps = 40
# DLMF 15.8.4
a, b, c, y = mpf('0.3'), mpf('0.7'), mpf('2.45'), mpf('0.37'); nu = c-a-b
lhs = hyp2f1(a,b,c,1-y)
rhs = gamma(c)*gamma(nu)/(gamma(c-a)*gamma(c-b))*hyp2f1(a,b,1-nu,y) \
    + y**nu*gamma(c)*gamma(-nu)/(gamma(a)*gamma(b))*hyp2f1(c-a,c-b,1+nu,y)   # diff 2e-31
# Bartky integral (Lean junk semantics: truncated at the branch point for u < 0)
def K(al,q,u,w):
    f = lambda B: cosh(B)**(-(al+3))/sqrt(1+u*sinh(B)**2)*(1+q*cosh(B)**2/(cosh(B)**2-w))
    if u < 0: Bs = asinh(1/sqrt(-u)); return quad(f,[0,Bs/2,Bs])
    return quad(f,[0,1,3,10,inf])
p = mpf('0.15')
def chord(y):
    z = -p*(1-2*y)+sqrt(p**2*(1-2*y)**2+1-p**2); x = 1-(z-p)**2; return z, x, p**2-z**2
# K_sing(y) = -K(al,q,1-y,-x*y/(1-y))/((1-y)**nu*sin(pi*nu)); K_reg = K - y**nu*K_sing (y>0),
# K - cos(pi*nu)*|y|**nu*K_sing (y<0): Lagrange-extrapolating K_reg from 8 points y>0 to y<0
# agrees to 1e-13 (alpha = 0.5); flipping the sign of K_sing or of the cos term gives 1e-5 errors.
# alpha = 1 (nu = 2): K = K_reg + y^2 log|y| K_sing, K_sing = -K(...)/((1-y)^2 * (+1) * pi): 1e-15.
# Trapezoid (alpha=.5, y=.3, x=.6, q=-.8): (h/2) sum_Z f(nh) - K - 2 pi Q/(exp(2 pi th0/h)-1)
#   = 4e-8 (h=.4), 2e-11 (h=.3), 5e-18 (h=.2), with Q = q x^(-(al+2)/2)/(2 sqrt((1-x)(1-y(1-x)))).
# Residue at +i th0 (th0 = acos sqrt x): -i Q  (checked as eps*f(i th0 + eps)).
```
