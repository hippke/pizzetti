# Track 3 blueprint: line integrals, hypergeometric closed forms, exact derivatives

Paper: `/astro/papers/pizzetti_transit/paper.tex`, Sect. 2.3 (Eqs. 193, 197), Sect. 3.1
(Eqs. 231, 238, 247, 253), Sect. 3.2 (Eqs. 261–290).
Toolchain: Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1`, TauCeti (path dependency `../../TauCeti`).

Build check (must stay green, only `sorry` warnings allowed):

```
cd /astro/pizzetti/lean && lake build Pizzetti.Exact.LineIntegral Pizzetti.Exact.AppellF1 Pizzetti.Exact.Derivatives
```

**Rules for workers.** Do not edit `Pizzetti/Defs.lean`, `Pizzetti.lean`, `lakefile.toml`.
Do not change any theorem *statement* in `Pizzetti/Exact/*.lean` without asking the
coordinator (statements were checked numerically, see §0.3). You may add private helper lemmas
directly above the theorem you prove. Keep lines ≤ 100 chars, no `set_option maxHeartbeats`
unless unavoidable (then ≤ 400000 with a comment). Before using a lemma name from this plan, check
it: `#check @name` or `grep -rn "theorem name" .lake/packages/mathlib/Mathlib /astro/TauCeti/TauCeti`.
Names marked (?) are best guesses — search for them with `exact?`/`apply?`/`grep`.

---

## 0. Overview

### 0.1 Files

| File | Content |
|---|---|
| `Pizzetti/Exact/Basic.lean` | shared helpers: `muPow`, `rimPt`, `rimS`, real Euler integral `eulerHyp` and its bridge to Mathlib's `₂F₁`, half-angle substitution |
| `Pizzetti/Exact/LineIntegral.lean` | Eq. 193, Eq. 197 (unified, interior, limb), θ-form, φ-form |
| `Pizzetti/Exact/AppellF1.lean` | `appellF1` (series), `appellF1Euler` (ℂ), `appellF1R` (ℝ); series = integral on polydisc; Eqs. 231, 238, 247, 253 |
| `Pizzetti/Exact/Derivatives.lean` | Reynolds transport; Eqs. 261, 264, 268, 274 (corrected); `D_α`; `transitFlux` w.r.t. `z, p, c_i, α_i`; `∂P/∂α` |

Import graph: `Defs ← Basic ← LineIntegral ← {AppellF1, Derivatives}`.
Namespace: `Pizzetti.Exact` (avoids clashes with other tracks).

### 0.2 Design decisions (why this route)

1. **No Green's theorem / no winding numbers.** `TauCeti.Green.green_ac_flux` would require an
   absolutely continuous closed curve, the filled hull of its trace, index-one winding numbers
   and `C¹` fields on an open set containing the hull — heavy for the lens-shaped limb region.
   Instead we use **star-centred polar coordinates** (`u = r e^{iθ}`): for `0 < p < z` every ray
   from the stellar centre meets the occulter in a single interval `[r₋(θ), r₊(θ)]`, and the
   radial integral `∫ r μ^α dr` is done by the FTC. This is the θ-form, valid in *all* regimes.
2. **Clamped intensity** `muPow α u = (max (1 - ‖u‖²) 0)^{α/2}`. For `α > 0` it is continuous on
   `ℂ`, vanishes outside the stellar disk, and `P_α = ∫_{occulterDisk} muPow α`. All regime
   splits (interior/limb) disappear from the area integral; they only reappear when evaluating
   1D integrals. Its radial primitive `-(max (1-r²) 0)^{α/2+1}/(α+2)` is differentiable
   everywhere (exponent `> 1`), so the FTC needs no endpoint care.
3. **Derivatives by Reynolds transport with only continuity.** `∂P/∂p` by occulter-centred polar
   coordinates + FTC in the upper limit; `∂P/∂z` by horizontal slicing + FTC in both limits.
   Neither needs `∂μ/∂x` (which does not exist at `r = 1` for `α < 2`).
4. **`₂F₁` is Mathlib's real `ordinaryHypergeometric`** (notation `₂F₁`, global). All conversions
   to integrals go through ONE bridge lemma `ordinaryHypergeometric_eq_eulerHyp`
   (TauCeti `Complex.regularizedGaussHGFun_eq_eulerIntegral` + casts).
   Beta function: `ProbabilityTheory.beta a b = Γ a Γ b / Γ (a+b)` (Mathlib, real).
5. **Every 1D change of variables with a singular weight uses the Lebesgue formula**
   `MeasureTheory.integral_image_eq_integral_abs_deriv_smul` (no continuity of the integrand
   needed, only injectivity + `HasDerivWithinAt` on an open interval). For continuous integrands
   use `intervalIntegral.integral_comp_mul_deriv` (FTC-based). Affine substitutions use
   `intervalIntegral.integral_comp_mul_add` / `intervalIntegral.mul_integral_comp_add_mul`.

### 0.3 Numerical checks done (mpmath, 25–30 digits, α = 0.7)

All statements in the four files were checked against brute-force 2D quadrature at
`(z,p) ∈ {(0.5,0.2), (0.3,0.1), (0.95,0.2), (1.1,0.2), (0.85,0.3)}`, plus the extensions
interior with `z < p` (`(0.1, 0.3)`) and limb with `z < p` (`(0.6, 0.5)`): θ-form, s-form, φ-form
(with `phiLo`), Eq. 193, Eqs. 231/238/247/253, rim integrals, all four `HasDerivAt` values.

**Erratum found (Eq. 268–274, `∂P/∂z` across the limb).** The paper prints the factor
`2k (α+2)⁻¹`; the correct factor is `2k (α+3)⁻¹`. At `(z,p) = (0.95, 0.2)`:
numerical `∂P/∂z = -0.2752636540612917…`; formula with `α+3`: `-0.2752636540612917…`;
with `α+2`: `-0.2219536970775237…`. The commented-out TeX line (`2k B(3/2, α/2+1)`) is correct,
since `B(3/2, α/2+1) = B(1/2, α/2+1)/(α+3)`. The Lean statement uses `α + 3`.
**Report this to the paper authors.**

Note: the interior series Eq. 253 converges slowly (`x^j` with `x` close to 1 near `z ≈ p`):
needs ~1000 terms at `(0.3, 0.1)`. Not a correctness issue.

### 0.4 Worker tiers and order

H = Haiku first, S = Sonnet if Haiku fails twice, O = Opus for the hardest measure-theory glue.
Suggested order (each bullet only depends on earlier bullets):

1. Basic.lean algebra/rpow lemmas (H): B1–B8.
2. Half-angle substitution (S): B12, B13; periodic helpers B14, B15 (H).
3. Euler bridge (S): B9–B11.
4. LineIntegral Step 1 (H/S): L1–L3.
5. Derivatives flux algebra (H): D19–D22 (independent of everything else — **start here in
   parallel**).
6. LineIntegral Step 2 (O): L4–L8.  Step 3 (S/O): L9–L11.  Step 4 (S): L12–L16.
7. Derivatives Step 1 (O): D1–D5.  Step 2 (S): D6–D12.  Then D13–D18 (H/S).
8. AppellF1 (S/O): A1–A5, then A6–A12.

---

## 1. `Pizzetti/Exact/Basic.lean`

Definitions (do not change):

```lean
def muPow (α : ℝ) (u : ℂ) : ℝ := (max (1 - ‖u‖ ^ 2) 0) ^ (α / 2)
def rimPt (z p φ : ℝ) : ℂ := (z : ℂ) + (p : ℂ) * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I)
def rimS (z p φ : ℝ) : ℝ := z ^ 2 + p ^ 2 + 2 * z * p * Real.cos φ
def eulerHyp (a b c x : ℝ) : ℝ :=
  (ProbabilityTheory.beta b (c - b))⁻¹ *
    ∫ t in (0 : ℝ)..1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a)
```

**B1 `continuous_muPow` (H).** `Continuous fun u => (max (1 - ‖u‖^2) 0) ^ (α/2)`.
`Real.continuousAt_rpow_const` / `Continuous.rpow_const` needs `base ≠ 0 ∨ 0 ≤ exponent`;
here `0 ≤ α/2` (from `hα.le`), so: `(continuous_const.sub (continuous_norm.pow 2)).max
continuous_const |>.rpow_const (fun _ => Or.inr (by positivity))`.

**B2 `muPow_of_norm_le` (H).** `1 - ‖u‖² ≥ 0` (from `hu`, `pow_le_one₀`), so `max_eq_left`.

**B3 `muPow_of_one_lt_norm` (H).** `1 - ‖u‖² < 0` → `max_eq_right` → `Real.zero_rpow`
(needs `α/2 ≠ 0`, from `hα`).

**B4 `muPow_nonneg` (H).** `Real.rpow_nonneg (le_max_right _ _)`.

**B5 `muPow_le_one` (H).** `max (1-‖u‖²) 0 ∈ [0,1]`; `Real.rpow_le_one` (base ≤ 1, exponent ≥ 0).

**B6 `norm_rimPt_sq` (H).** `Complex.sq_norm` / `Complex.normSq_apply`; write
`rimPt = ⟨z + p cos φ, p sin φ⟩`, i.e. `simp [rimPt, Complex.sq_norm, Complex.normSq_apply]`
then `nlinarith [Real.sin_sq_add_cos_sq φ]` or `ring_nf; rw [Real.sin_sq]; ring`.
Key identity: `(z + p cos φ)² + (p sin φ)² = z² + p² + 2 z p cos φ`.

**B7 `one_sub_rimS`, `rimS_add_sq_sub_sq` (H).** `unfold rimS xVar; ring`.

**B8 `sMinus_le_rimS`, `rimS_le_sPlus` (H).** `rimS - (z-p)² = 2zp(1 + cos φ) ≥ 0`
(`Real.neg_one_le_cos`), `(z+p)² - rimS = 2zp(1 - cos φ) ≥ 0` (`Real.cos_le_one`);
`nlinarith [mul_nonneg hz hp, ...]`.

**B9 `ofReal_ordinaryHypergeometric` (S).**
`rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum]` (both sides),
`Complex.ofReal_tsum`, then `tsum_congr`: each term is `((n!)⁻¹ * eval a * eval b * (eval c)⁻¹) • x^n`;
`smul_eq_mul`, `push_cast`, and the Pochhammer cast
`(ascPochhammer ℝ n).eval a` ↦ `(ascPochhammer ℂ n).eval (a:ℂ)`: use
`ascPochhammer_eval_cast`(?) or `← Polynomial.eval_map`, `ascPochhammer_map` +
`Polynomial.eval₂_at_apply`/`Polynomial.hom_eval₂`. Alternatively prove
`∀ n, ((ascPochhammer ℝ n).eval a : ℂ) = (ascPochhammer ℂ n).eval (a : ℂ)` by induction with
`ascPochhammer_succ_eval` (`(ascPochhammer S (n+1)).eval x = (ascPochhammer S n).eval x * (x + n)`).

**B10 `ordinaryHypergeometric_eq_eulerHyp` (S).** Plan:
1. `apply Complex.ofReal_injective`; rewrite the left with B9.
2. `Complex.ordinaryHypergeometric_div_Gamma_eq (hc : ∀ k : ℕ, c ≠ -k)` (Mathlib,
   `Mathlib/Analysis/SpecialFunctions/RegularizedHypergeometric.lean` l. ~491; check namespace)
   gives `₂F₁ a b c z / Γ c = regularizedGaussHGFun a b c z`. `hc`: real part `c > 0`.
3. TauCeti `Complex.regularizedGaussHGFun_eq_eulerIntegral a (hb : 0 < b.re) (hbc : b.re < c.re)
   (hz : ‖z‖ < 1)`, then `Complex.eulerIntegral_def`.
4. Cast the integral: `intervalIntegral.integral_ofReal` and pointwise on `t ∈ (0,1)`:
   `Complex.ofReal_cpow (ht : 0 ≤ t)`, `(1 - t)` and `(1 - x t)` are `> 0`
   (`|x| < 1`, `t ≤ 1`) — use `intervalIntegral.integral_congr_ae` restricted to `Ioo 0 1`.
5. Constants: `Complex.Gamma_ofReal`, `ProbabilityTheory.beta` unfolds to
   `Γ b Γ (c-b) / Γ c`; `field_simp` with `Real.Gamma_pos_of_pos` for nonvanishing.

**B11 `intervalIntegrable_eulerHyp_integrand` (H/S).** TauCeti
`TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow` (Beta/Basic.lean l. 155) gives the Beta
weight; multiply by the continuous bounded `(1 - x t)^(-a)` on `[0,1]` (`1 - x t > 0` since
`x < 1`): `IntervalIntegrable.mul_continuousOn`.

**B12 `integral_half_angle_sub_half` (S).** Lebesgue change of variables
`MeasureTheory.integral_image_eq_integral_abs_deriv_smul` with
`s = Ioo 0 π`, `f φ = (1 + cos φ)/2`, `f' φ = -(sin φ)/2`, `InjOn` from `Real.injOn_cos`
(`StrictAntiOn` of cos on `[0, π]`: `Real.strictAntiOn_cos`), image `f '' Ioo 0 π = Ioo 0 1`
(prove by `Set.ext` using `Real.arccos`; or use `StrictAntiOn.image_Ioo`(?) + continuity).
Pointwise for `φ ∈ (0,π)`, `t = f φ`: `t (1 - t) = sin² φ / 4`, so
`|f' φ| · t^{-1/2} (1-t)^{-1/2} = 1`. Use `Real.rpow_neg`, `← Real.sqrt_eq_rpow`(`Real.sqrt_eq_rpow`),
`Real.sqrt_mul`, `Real.sqrt_sq (sin_nonneg)`.
Then convert `∫ in Ioo` ↔ interval integrals: `intervalIntegral.integral_of_le`,
`MeasureTheory.integral_Ioc_eq_integral_Ioo`.
Statement as used: `∫ φ in 0..π, g ((1 + cos φ)/2) = ∫ t in 0..1, t^(-1/2) (1-t)^(-1/2) g t`.

**B13 `integral_half_angle_sub` (H once B12, B14 are done).** `∫₀^{2π} = 2∫₀^π` by B14 applied to
`fun c => g ((1 + c)/2)`, then B12.

**B14 `integral_comp_cos_two_pi` (H).** Split `∫₀^{2π} = ∫₀^π + ∫_π^{2π}`
(`intervalIntegral.integral_add_adjacent_intervals`, integrability from continuity), and
`∫_π^{2π} g(cos φ) = ∫₀^π g(cos φ)` by `φ ↦ 2π - φ`
(`intervalIntegral.integral_comp_sub_left`, `Real.cos_two_pi_sub`(?) / `Real.cos_sub` +
`Real.cos_two_pi`, `Real.sin_two_pi`).

**B15 `integral_neg_pi_pi_eq_zero_two_pi` (H).** `Function.Periodic.intervalIntegral_add_eq hf (-π) 0`
gives `∫_{-π}^{-π+2π} = ∫_0^{0+2π}`; `ring_nf`.

---

## 2. `Pizzetti/Exact/LineIntegral.lean` (Part A)

Definitions: `rMinus z p θ = z cos θ - √(p² - z² sin² θ)`, `rPlus` (with `+`),
`thetaMax z p = arcsin (p/z)`, `Hc α s = (max (1 - s) 0)^{α/2+1}`,
`sKernel α z p s = (1-s)^{α/2+1} (1 + (p²-z²)/s) / √((s - s₋)(s₊ - s))`,
`phiLo z p = arccos ((1 - z² - p²)/(2zp))`.

### Step 1

**L1 `P_alpha_eq_integral_muPow` (S).** `P_alpha = ∫ u in stellarDisk ∩ occulterDisk, (1-‖u‖²)^{α/2}`.
Write RHS as `∫ in occulterDisk, muPow` = `∫ in occulterDisk ∩ stellarDisk` + `∫ in occulterDisk \ stellarDisk`
— easier: `MeasureTheory.setIntegral_eq_of_subset_of_forall_diff_eq_zero`(?) or
`setIntegral_indicator` + pointwise: `muPow α u = (stellarDisk.indicator (fun u => (1-‖u‖²)^{α/2})) u`
for all `u` (B2 inside, B3 outside; on the sphere `‖u‖ = 1` both sides are `0^{α/2} = 0`).
Then `MeasureTheory.setIntegral_indicator (measurableSet_closedBall)` and
`Set.inter_comm`. `Metric.mem_closedBall`, `dist_zero_right`.

**L2 `occultedRegion_eq_occulterDisk` (H).** `Set.inter_eq_right.mpr`; for
`u ∈ closedBall z p`: `‖u‖ ≤ ‖u - z‖ + |z| ≤ p + |z| ≤ 1` (`norm_le_norm_add_norm_sub'`(?) /
`norm_sub_norm_le`, `Complex.norm_real`, `Real.norm_eq_abs`).

**L3 `P_alpha_eq_pi_mul_sq_mul_D_alpha` (H).** `unfold P_alpha D_alpha diskAvg`, rewrite with L2,
`field_simp` (`Real.pi_pos.ne'`, `hp.ne'`).

### Step 2 (θ-form) — tier O for L8, others S

**L4 `polar_mem_occulterDisk_iff` (S).** `Complex.polarCoord_symm_apply`: point
`r (cos θ + i sin θ)`. `u ∈ closedBall z p ↔ ‖u - z‖² ≤ p²` ↔
`r² - 2 z r cos θ + z² ≤ p²` ↔ `(r - z cos θ)² ≤ p² - z² sin² θ`.
With `D := p² - z² sin² θ`: if `D < 0` both sides false; if `D ≥ 0`,
`(r - z cos θ)² ≤ D ↔ |r - z cos θ| ≤ √D` (`Real.sq_le_sq'`/`abs_le_of_sq_le`(?),
`Real.sqrt_le_sqrt`, `Real.sq_sqrt`, `Real.abs_le_sqrt`) ↔ `rMinus ≤ r ≤ rPlus` (`abs_sub_le_iff`).
(`hr`, `hpz` are not even needed for the iff, but keep them.)

**L5 `abs_le_thetaMax_of_section` (S).** From `z² sin² θ ≤ p²`: `|sin θ| ≤ p/z`. With
`rPlus > 0` we get `cos θ > 0` (if `cos θ ≤ 0` then `rPlus ≤ √D ≤ ... `; more simply:
`rPlus · rMinus = z² - p² > 0` and `rPlus + rMinus = 2 z cos θ`, both positive). So
`θ ∈ (-π/2, π/2)` and `|θ| = arcsin |sin θ| ≤ arcsin (p/z)` (`Real.arcsin_sin`,
`Real.arcsin_le_arcsin`(?)/`Real.arcsin_mono`, `abs_sin`… ).

**L6 `rMinus_pos` (S).** `|θ| ≤ arcsin (p/z) < π/2`, so `cos θ > 0` and
`sin² θ ≤ (p/z)²` (`Real.sin_arcsin`, monotonicity of `sin` on `[-π/2, π/2]`). Then
`(z cos θ)² - (p² - z² sin² θ) = z² - p² > 0` gives `z cos θ > √(p² - z² sin²θ)`
(`Real.sqrt_lt'` / `Real.sqrt_lt_sqrt` + `Real.sqrt_sq`).

**L7 `hasDerivAt_neg_Hc_sq` (H/S).** `Hc α (r²) = (max (1 - r²) 0)^{α/2+1}`. Case split:
* `r² < 1`: locally `max = 1 - r²` (eventually, `Filter.EventuallyEq` via
  `isOpen_lt`); `Real.hasDerivAt_rpow_const` (base `≠ 0`), chain rule;
  derivative `(α/2+1)(1-r²)^{α/2}(-2r)`; divide by `-(α+2)`: `r (1-r²)^{α/2} = r · muPow α r`
  (`Complex.norm_real`, `Real.norm_eq_abs`, `sq_abs`).
* `r² > 1`: locally `0`, derivative `0 = r · 0` (B3).
* `r² = 1`: use `HasDerivAt` of `fun r => (max (1-r²) 0)^{β}` with `β = α/2+1 > 1` at a zero of
  the base: `|f(r+h) - f(r)| = (max(...))^{β} ≤ C |h|^{β} = o(h)`. Cleanest: prove
  `HasDerivAt (fun y => (max y 0)^β) 0 0` once
  (`hasDerivAt_iff_isLittleO`, `Real.rpow_le_rpow`, `isLittleO` of `|h|^β` with `β > 1`:
  `Asymptotics.isLittleO_pow`-style for rpow: `(isLittleO_rpow …)`(?)), and generally
  `HasDerivAt (fun y => (max y 0)^β) (β (max y 0)^{β-1}) y` for all `y` when `β > 1`;
  then chain rule with `y = 1 - r²`. **This general lemma (`hasDerivAt_max_zero_rpow`) is the
  reusable core** — prove it as a private helper.

**L8 `P_alpha_eq_theta_integral` (O).** Steps:
1. L1: `P = ∫ u in occulterDisk, muPow α u = ∫ u, (occulterDisk.indicator (muPow α)) u`.
2. `Complex.integral_comp_polarCoord_symm` (Mathlib `PolarCoord.lean` l. 207):
   `∫ p in polarCoord.target, p.1 • f (Complex.polarCoord.symm p) = ∫ p, f p`.
   `polarCoord.target = Ioi 0 ×ˢ Ioo (-π) π` (`polarCoord_target`).
3. Fubini: `MeasureTheory.setIntegral_prod` (integrability: the integrand is bounded by
   `r · 1_{r ≤ z + p}` on a set of finite measure → `Integrable` via `Measure.integrableOn_of_bounded`
   (?) / `IntegrableOn.of_bound`; measurability from continuity × indicator of closed set).
   Swap the order to integrate `r` first (`MeasureTheory.integral_integral_swap` or
   `setIntegral_prod_swap`).
4. For fixed `θ ∈ Ioo (-π) π`: the `r`-integrand is `r · 1_{[r₋, r₊]}(r) · muPow α (r e^{iθ})`
   (L4), `‖r e^{iθ}‖ = r` so `muPow α (r e^{iθ}) = muPow α (r:ℂ)`. If `|θ| > θ_max` the section
   is empty (L5 contrapositive) → 0; and `Hc(r₋²) - Hc(r₊²)` is not needed there since we restrict
   the outer integral to `[-θ_max, θ_max]` (show integrand vanishes outside; use
   `MeasureTheory.setIntegral_eq_of_subset`(?) or split `Ioo (-π) π`).
   If `|θ| ≤ θ_max`: `0 < r₋` (L6), so `∫_{Ioi 0} r 1_{[r₋,r₊]} muPow = ∫_{r₋}^{r₊} r muPow(r) dr
   = [-Hc(r²)/(α+2)]_{r₋}^{r₊}` by `intervalIntegral.integral_eq_sub_of_hasDerivAt` (L7, the
   integrand is continuous by B1).
5. Collect: `(α+2)⁻¹ ∫_{-θmax}^{θmax} (Hc(r₋²) - Hc(r₊²)) dθ`.
Split into private lemmas: (a) integrability on the product, (b) section lemma, (c) radial FTC.

### Step 3 (Eq. 197)

**L9 `P_alpha_eq_s_integral` (O).** From L8.
1. Symmetry `θ ↦ -θ`: `rMinus z p (-θ) = rMinus z p θ` (`Real.cos_neg`, `Real.sin_neg`, `neg_sq`),
   so `∫_{-θm}^{θm} = 2 ∫_0^{θm}` (`intervalIntegral.integral_comp_neg` + split at 0).
2. Let `σ₊ θ = rPlus z p θ ^ 2`, `σ₋ θ = rMinus z p θ ^ 2` on `Ioo 0 θm`. With
   `D θ = p² - z² sin² θ > 0` on `Ioo 0 θm`:
   `σ₊' = -2 z sin θ σ₊ / √D`, `σ₋' = +2 z sin θ σ₋ / √D` (derive via
   `HasDerivAt` of `rPlus`: `-z sin θ - z² sin θ cos θ / √D = -z sin θ · rPlus / √D`).
   σ₊ is strictly decreasing, `σ₊ '' Ioo 0 θm = Ioo s_t s₊`; σ₋ strictly increasing,
   `σ₋ '' Ioo 0 θm = Ioo s₋ s_t`, with `s_t = z² - p²`. (Injectivity from strict monotonicity:
   `StrictMonoOn.injOn`; strict monotonicity from the sign of the derivative:
   `strictMonoOn_of_deriv_pos` on `Icc`/`Ioo` with continuity.)
   Image: continuity + monotonicity + endpoint values (`σ₊ 0 = s₊`, `σ₊ θm = s_t`):
   intermediate value — `intermediate_value_Ioo'`/`ContinuousOn.surjOn_Icc`(?).
3. Pointwise algebra on `Ioo 0 θm` (s = σ±(θ)): with `cos θ = (z² + s - p²)/(2 z √s)` and
   `sin² θ = (s - s₋)(s₊ - s)/(4 z² s)`:
   `|σ₊'(θ)| · (1 + (p²-z²)/s)/√((s-s₋)(s₊-s)) = 2` and the same with `σ₋` equals `-2`
   (since `1 + (p²-z²)/s < 0` for `s < s_t`). Verified symbolically; derive as
   `√((s-s₋)(s₊-s)) = 2 z √s sin θ`, `√D = |s + p² - z²|/(2√s)`.
4. `integral_image_eq_integral_abs_deriv_smul` on both branches with
   `g s = Hc α s · (1 + (p²-z²)/s)/√((s-s₋)(s₊-s))` gives
   `∫_{Ioo s₋ s_t} g + ∫_{Ioo s_t s₊} g = -2 ∫_0^{θm} Hc(σ₋) + 2 ∫_0^{θm} Hc(σ₊)`.
5. `Hc α s = (1-s)^{α/2+1}` for `s ≤ 1` and `0` for `s ≥ 1`, so
   `∫_{s₋}^{s₊} g = ∫_{s₋}^{min s₊ 1} sKernel`. Combine: `P = -(α+2)⁻¹ ∫ sKernel`.
Integrability of `g` near the endpoints: `|g| ≤ C/√((s-s₋)(s₊-s))`; use TauCeti
`TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow` (Beta/Basic l. 214, exponents
`-1/2 > -1`) — or obtain integrability for free from `integrableOn_image_iff_integrableOn_abs_deriv_smul`
(JacobianOneDim l. ~58), since the pulled-back integrand `2 Hc(σ±)` is bounded.

**L10 `P_alpha_eq_s_integral_interior` (H).** L9 with `min (sPlus z p) 1 = sPlus z p`
(`(z+p)² ≤ 1` from `0 ≤ z + p ≤ 1`, `pow_le_one₀`); `z - p < 1` from `z + p ≤ 1`, `p > 0`.

**L11 `P_alpha_eq_s_integral_limb` (H).** L9 with `min (sPlus z p) 1 = 1`
(`1 < (z+p)²` from `1 < z + p`, `one_lt_pow₀`(?)/nlinarith); `z - p < 1` from `z < 1 + p`.

### Step 4 (φ-form, Eq. 193)

**L12 `phiLo_eq_zero_of_interior` (H).** `Real.arccos_eq_zero` (`arccos x = 0 ↔ 1 ≤ x`):
`1 ≤ (1 - z² - p²)/(2zp) ↔ 2zp ≤ 1 - z² - p² ↔ (z+p)² ≤ 1` (`le_div_iff₀`, positivity of `2zp`).

**L13 `s_integral_eq_phi_integral` (S).** Lebesgue change of variables
`integral_image_eq_integral_abs_deriv_smul` with `s = Ioo (phiLo) π`, `f = rimS z p`,
`f' φ = -2 z p sin φ`, `InjOn` from `Real.strictAntiOn_cos` on `[0, π]` (`phiLo ∈ [0, π]`:
`Real.arccos_nonneg`, `Real.arccos_le_pi`). Image: `rimS '' Ioo phiLo π = Ioo s₋ (min s₊ 1)`
(`rimS π = s₋`, `rimS phiLo = min s₊ 1`: interior `phiLo = 0`, limb `cos phiLo = (1-z²-p²)/(2zp)`
via `Real.cos_arccos` with `|·| ≤ 1`). Pointwise:
`(s - s₋)(s₊ - s) = 4 z² p² sin² φ` (`ring_nf` + `Real.sin_sq`), so
`|f' φ| / √((s-s₋)(s₊-s)) = 1` for `φ ∈ (0, π)` (`Real.sqrt_sq`, `Real.sin_pos_of_pos_of_lt_pi`).
Then `intervalIntegral.integral_of_le` + `integral_Ioc_eq_integral_Ioo` on both sides.

**L14 `P_alpha_eq_phi_integral` (H).** L9 + L13.

**L15 `integral_rim_flux_eq_zero` (S).** `F φ := Real.arctan (p sin φ / (z + p cos φ))`.
`z + p cos φ ≥ z - p > 0`. `HasDerivAt F (p (p + z cos φ)/rimS z p φ) φ`:
`Real.hasDerivAt_arctan` ∘ quotient rule; algebra:
`(p cos φ (z + p cos φ) + p² sin² φ)/((z + p cos φ)² + p² sin² φ) = p(p + z cos φ)/rimS`
(use B6's identity `(z + p cos φ)² + (p sin φ)² = rimS`). `intervalIntegral.integral_eq_sub_of_hasDerivAt`
(continuity of the derivative: `rimS ≥ s₋ > 0`, B8), `F (2π) = F 0 = arctan 0`
(`Real.sin_two_pi`, `Real.sin_zero`). Divide by `p ≠ 0`.

**L16 `D_alpha_eq_rim_integral` (S).** Chain:
`D = P/(πp²)` (L3, `|z| = z`), `P = -(α+2)⁻¹ ∫_0^π (1-s)^{β}(1+(p²-z²)/s) dφ` (L14, L12).
Split the target integrand `(1 - (1-s)^β)/((α+2)s) · (p + z cos φ)` as
`(α+2)⁻¹ (p + z cos φ)/s - (α+2)⁻¹ (1-s)^β (p + z cos φ)/s`; the first part integrates to `0`
(L15). For the second use `(p + z cos φ)/s = (1 + (p²-z²)/s)/(2p)` (`rimS_add_sq_sub_sq`) and
`∫_0^{2π} = 2∫_0^π` (B14, the integrand is a continuous function of `cos φ`; note
`rimS > 0`). Integrability: all integrands are continuous (`rimS ≥ s₋ > 0`, `1 - rimS ≥ 0`
in the interior since `rimS ≤ s₊ ≤ 1`). Finish with `field_simp; ring`.

---

## 3. `Pizzetti/Exact/AppellF1.lean` (Part B)

Definitions (do not change): `appellF1Coeff`, `appellF1` (tsum over `ℕ × ℕ`),
`appellF1Euler` (ℂ), `appellF1R` (ℝ, normalised by `ProbabilityTheory.beta a (c - a)`).

**A1 `summable_appellF1` (S/O).** Easiest *as a by-product of A2*: in A2 one gets
`HasSum` of the double series (see below), hence summability. If proved separately:
bound `‖coeff‖ ≤ |(b₁)_m/m!| |(b₂)_n/n!| · sup_N |(a)_N/(c)_N|` — the last factor is NOT bounded
in general (it grows like `N^{re(a-c)}`, bounded iff `re a ≤ re c`), fine under `hac`.
Recommended: prove A2 first via the HasSum route and derive A1 from it.

**A2 `appellF1_eq_appellF1Euler` (O).** Route:
1. For `t ∈ [0,1]`: `(1 - x t)^{-b₁} = ∑_m multichoose(b₁, m) (x t)^m` (TauCeti binomial:
   `TauCeti.hasSum_integral_mul_multichoose_mul_pow` is the integrated form; pointwise:
   `Complex.hasSum_one_sub_cpow`(?) / `TauCeti.Analysis.Analytic.Binomial` — grep
   `multichoose` there). Same for `y`. Product of the two absolutely convergent series:
   `HasSum (fun (m,n) => mc(b₁,m) mc(b₂,n) x^m y^n t^{m+n})` (`HasSum.mul` /
   `summable_mul_of_summable_norm` / `tsum_mul_tsum_of_summable_norm`).
2. Termwise integration against `t^{a-1}(1-t)^{c-a-1}` over `ℕ × ℕ`:
   `MeasureTheory.hasSum_integral_of_dominated_convergence` (domination by
   `|w(t)| ‖·‖-series` which is summable since `‖x‖, ‖y‖ < 1`).
3. Each term: `∫ t^{a+m+n-1}(1-t)^{c-a-1} = B(a+m+n, c-a)` (`Complex.betaIntegral`,
   `Complex.betaIntegral_eq_Gamma_mul_div`), and
   `Γ(c)/(Γ(a)Γ(c-a)) · B(a+N, c-a) = (a)_N/(c)_N`
   (`Complex.Gamma_add_nat_div_Gamma_eq`(?) — used in TauCeti EulerIntegral/Basic l. 213 as
   `Gamma_add_nat_div_Gamma_eq (n := n) b (ne_neg_natCast_of_re_pos hb)`), and
   `Ring.multichoose b m = (b)_m / m!` (`TauCeti.Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer`).
   Copy the structure of TauCeti's private `inv_Gamma_mul_integral_mul_pow`.
4. Conclude `appellF1 = tsum = HasSum value = appellF1Euler`.
Alternative (shorter) route via the single-index reduction: write
`(1-xt)^{-b₁}(1-yt)^{-b₂} = ∑_N d_N t^N` with `d_N = ∑_{m+n=N} mc(b₁,m) mc(b₂,n) x^m y^n`,
apply TauCeti `Complex.hasSum_inv_Gamma_mul_integral_of_hasSum_mul_pow` with `z = 1`, then
re-index the `ℕ × ℕ` tsum by antidiagonals (`Finset.Nat.sigmaAntidiagonalEquivProd`,
`HasSum.sigma`/`tsum_sigma'`(?)). Note that lemma yields the *regularised* sum (`/Γ(c+N)`),
multiply by `Γ(c)`.

**A3 `ofReal_appellF1R` (S).** As B10 step 4–5: `intervalIntegral.integral_ofReal`,
`Complex.ofReal_cpow` for nonneg bases on `(0,1)` (`1 - x t > 0`, `1 - y t > 0` since
`x, y < 1`, `t ∈ (0,1)`), `Complex.Gamma_ofReal`, unfold `ProbabilityTheory.beta`.

**A4 `ofReal_appellF1R_eq_appellF1` (H).** A3 + A2 (`Complex.norm_real`, `Real.norm_eq_abs`).

**A5 `appellF1R_zero_right` (H).** `1 - 0 * t = 1`, `Real.one_rpow`, `mul_one`; the result is
`eulerHyp b₁ a c x` by definition; B10 (`ordinaryHypergeometric_eq_eulerHyp b₁ ha hac hx`).

**A6 `sKernel_limb_subst` (S).** Pure algebra on `τ ∈ (0,1)`, `s = s₋ + xτ`:
`1 - s = x (1-τ)`, `s - s₋ = x τ`, `s₊ - s = 4zp (1 - kτ)` (use `4zp k = x`, `s₊ - s₋ = 4zp`),
`k τ < 1` (since `0 < k < 1`: `k < 1 ⇔ x < 4zp ⇔ 1 < (z+p)²`; `k > 0 ⇔ x > 0 ⇔ |z - p| < 1`).
`√(xτ · 4zp(1-kτ)) = √x √(4zp) √τ √(1-kτ)` (`Real.sqrt_mul`), `√x/√(4zp) = √k`
(`Real.sqrt_div`), `(x(1-τ))^{β} = x^β (1-τ)^β` (`Real.mul_rpow`), `√τ = τ^{1/2}`,
`1/√τ = τ^{-1/2}` (`Real.sqrt_eq_rpow`, `Real.rpow_neg`). Then `field_simp; ring` / careful
`rw`. Expect 30–60 lines; isolate `x^{β}·x/√(x·4zp) = x^{β}·√k` as a helper.

**A7 `inv_limb_s` (H).** `s₋ + xτ = (z-p)² (1 + x τ/(z-p)²)`, `Real.rpow_neg_one`, `field_simp`.

**A8 `P_alpha_limb_appellF1` (S).**
1. `P_alpha_eq_s_integral_limb`.
2. `∫_{s₋}^{1} sKernel = x ∫_0^1 sKernel(s₋ + xτ) dτ` (`intervalIntegral.mul_integral_comp_add_mul`
   or `intervalIntegral.integral_comp_add_mul`; `s₋ + x = 1`).
3. A6 pointwise on `Ioo 0 1` (`intervalIntegral.integral_congr_ae`, endpoints are null).
4. Split `(1 + q/s)` with `q = p² - z²`: `∫ w(τ)·1 + q ∫ w(τ)/s`. Integrability: B11-style.
5. First integral: `eulerHyp (1/2) (1/2) ((α+5)/2) k · beta (1/2) (α/2+2)` (definition: `b = 1/2`,
   `c - b - 1 = α/2 + 1`, `c - b = α/2+2`; integrand order `τ^{b-1}(1-τ)^{c-b-1}(1-kτ)^{-a}`),
   then B10 backwards (`|k| < 1`).
6. Second: A7 turns `1/s` into `(z-p)⁻² (1 - yτ)^{-1}`; the integral is
   `beta (1/2) (α/2+2) · appellF1R (1/2) (1/2) 1 ((α+5)/2) k y` by definition
   (`a = 1/2`, `c - a - 1 = α/2 + 1`, `b₁ = 1/2`, `b₂ = 1`).
7. `q/(z-p)² = -(z+p)/(z-p)` (`p² - z² = -(z-p)(z+p)`), then `ring`.

**A9 `sKernel_interior_subst` (S).** As A6 with `s = s₋ + 4zp t`: `1 - s = x(1 - κt)`,
`s - s₋ = 4zp t`, `s₊ - s = 4zp(1-t)`, `√(4zp t · 4zp (1-t)) = 4zp √t √(1-t)`.
`κ < 1` from `z + p < 1`. Here `z > p > 0` so `4zp > 0`.

**A10 `P_alpha_interior_appellF1` (S).** As A8: `P_alpha_eq_s_integral_interior` (needs
`z + p ≤ 1` from `<`), substitution `s = s₋ + 4zp t` (`s₋ + 4zp = s₊`), A9, split.
First part `= π · ₂F₁(-α/2-1, 1/2; 1; κ)` (`eulerHyp (-α/2-1) (1/2) 1 κ`; `beta (1/2) (1/2) = π`:
`Real.Gamma_one_half_eq` (`Γ(1/2) = √π`), `Real.Gamma_one`, `Real.mul_self_sqrt`).
Second part: `1/s = s₋⁻¹ (1 - y t)^{-1}`, `y = -4zp/(z-p)²`; `appellF1R (1/2) (-α/2-1) 1 1 κ y`
(`a = 1/2`, `c = 1`, `c - a - 1 = -1/2`, `b₁ = -α/2-1` → `(1-κt)^{α/2+1}`, `b₂ = 1`).

**A11 `hasSum_zetaCoeff` (H).** `x ∈ (0,1)` (`0 < z - p < 1`), `0 ≤ xξ < 1`;
`hasSum_geometric_of_lt_one` gives `∑ (xξ)^j = (1 - xξ)⁻¹`. Then
`1 + q/(1-xξ) = (1 + q) + ∑_{j≥1} q x^j ξ^j`: use `HasSum` for the shifted series
(`hasSum_nat_add_iff' 1` / `HasSum.zero_add`(?)) and match `zetaCoeff` by cases on `j`
(`zetaCoeff z p 0 = 1 + p² - z²`, `zetaCoeff z p (j+1) = (p²-z²) x^{j+1}`), `mul_pow`.

**A12 `P_alpha_limb_series`, `P_alpha_interior_series` (S/O).** Termwise integration:
1. Start as A8/A10 steps 1–3: `P = -(α+2)⁻¹ x^{β} √k ∫_0^1 w(τ)(1 + q/s(τ)) dτ` (limb), with
   `s(τ) = 1 - x(1-τ)`, i.e. `ξ = 1 - τ` (limb) / `ξ = 1 - κt` (interior).
2. A11 pointwise: `w(τ)(1 + q/s) = ∑_j ζ_j w(τ) ξ(τ)^j`.
3. `intervalIntegral.hasSum_integral_of_dominated_convergence` with bound
   `|w(τ)| · |ζ_j|` (`ξ ∈ [0,1]`), `∑_j |ζ_j| < ∞` (geometric, `x < 1`), `w` integrable.
4. Each term: limb `∫ τ^{-1/2}(1-τ)^{β+j}(1-kτ)^{-1/2} = beta(1/2, α/2+2+j) · ₂F₁(1/2,1/2;(α+5)/2+j;k)`
   (B10 with `c = (α+5)/2 + j`, `c - b - 1 = α/2 + 1 + j`);
   interior `∫ t^{-1/2}(1-t)^{-1/2}(1-κt)^{β+j} = π ₂F₁(-α/2-1-j, 1/2; 1; κ)`.
5. `HasSum.mul_left` for the constant prefactor; `push_cast` for `(j : ℝ)`.

---

## 4. `Pizzetti/Exact/Derivatives.lean` (Part C)

### Step 1: Reynolds transport (tier O, the measure-theory core)

**D1 `integral_occulterDisk_polar` (S/O).** Translate: `∫ u in closedBall z p, f u =
∫ v in closedBall 0 p, f (z + v)` (`MeasureTheory.integral_comp_add_left`/
`Measure.IsAddLeftInvariant`; with indicator: `closedBall z p = (z + ·) '' closedBall 0 p`,
`MeasureTheory.measurePreserving_add_left`). Then L8 steps 2–3 (polar + Fubini), section is
`ρ ∈ (0, p]`, giving `∫_{-π}^{π} ∫_0^p ρ f(z + ρ e^{iφ}) dρ dφ`. `rimPt z ρ φ = z + ρ e^{iφ}`
(`Complex.polarCoord_symm_apply`). Integrability: `f` continuous, compact support of the
indicator.

**D2 `integral_occulterDisk_cartesian` (S/O).** `Complex.volume_preserving_equiv_real_prod`
(`ℂ ≃ ℝ × ℝ`), image of `closedBall z p` is `{(x,y) | (x-z)² + y² ≤ p²}`;
`MeasureTheory.setIntegral_prod` / `integral_prod` with the indicator; for fixed `y ∈ [-p,p]`
the `x`-section is `Icc (z - √(p²-y²)) (z + √(p²-y²))` (`Real.sqrt_le_sqrt`,
`abs_le`, `Real.sq_sqrt`); for `|y| > p` it is empty.

**D3 `integral_slice_boundary_eq_rim` (S).** Substitute `y = p sin φ` on `φ ∈ [-π/2, π/2]`:
`intervalIntegral.integral_comp_mul_deriv` (FTC version; integrand continuous in `y`).
`√(p² - p² sin² φ) = p cos φ` (`Real.cos_sq'`, `Real.sqrt_sq`, `cos ≥ 0` on `[-π/2, π/2]`).
Right term: `f(z + p cos φ + i p sin φ) = f(rimPt z p φ)`, weight `p cos φ`.
Left term: `z - p cos φ + i p sin φ = rimPt z p (π - φ)`, so after `φ ↦ π - φ` it covers
`[π/2, 3π/2]` with weight `p cos φ` (sign flips twice). Combine to `∫_{-π/2}^{3π/2}` and use
periodicity (B15-style, `Function.Periodic.intervalIntegral_add_eq`) to get `∫_{-π}^{π}`.

**D4 `hasDerivAt_P_alpha_p_rim` (O).**
1. For all `q > 0` (a neighbourhood of `p`): `P_α(z,q) = ∫_{-π}^{π} F(q,φ) dφ`, `F(q,φ) = ∫_0^q ρ muPow(rimPt z ρ φ) dρ`
   (L1 + D1 with `f = muPow α`, B1).
2. `∂_q F(q,φ) = q · muPow(rimPt z q φ)` (`intervalIntegral.integral_hasDerivAt_right`, continuity).
3. Differentiate under the outer integral: `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`
   (Mathlib `ParametricIntervalIntegral.lean` l. 99), bound `|∂_q F| ≤ 2p` for `q ∈ ball p (p/2)`
   (B4, B5). Measurability from continuity.
4. Result `p ∫_{-π}^{π} muPow(rimPt z p φ) dφ`; convert to `∫_0^{2π}` by B15 (`rimPt` is
   `2π`-periodic in `φ`: `Real.cos_add_two_pi`, `Real.sin_add_two_pi`).
Use `HasDerivAt.congr_of_eventuallyEq` for step 1 holding only near `p`.

**D5 `hasDerivAt_P_alpha_z_rim` (O).**
1. L1 + D2: `P(w,p) = ∫_{-p}^{p} G(w,y) dy`, `G(w,y) = ∫_{w - √(p²-y²)}^{w + √(p²-y²)} f(x + iy) dx`.
2. `∂_w G = f(w + √· + iy) - f(w - √· + iy)` (FTC in both limits:
   `intervalIntegral.integral_hasDerivAt_right`, `integral_hasDerivAt_left`(?) composed with
   `w ↦ w ± c`; or write `G(w,y) = Φ(w + c) - Φ(w - c)` with `Φ` a primitive,
   `Φ(t) = ∫_0^t f(x + iy) dx`).
3. Dominated differentiation as in D4 (bound `2`).
4. D3 to rewrite as `p ∫_{-π}^{π} muPow(rim) cos φ`; B15 for `[0, 2π]`.

### Step 2: rim integrals (tier S)

**D6 `muPow_rimPt` (H).** `unfold muPow`; B6 (`norm_rimPt_sq`); B7 (`one_sub_rimS`).

**D7 `rim_integral_interior` (S).** D6; in the interior `x - 4zp t ≥ x - 4zp = 1 - (z+p)² > 0`
for `t ∈ [0,1]`, so `max = x(1 - κ t)` and `(x(1-κt))^{α/2} = x^{α/2}(1-κt)^{α/2}`
(`Real.mul_rpow`). B13 with `g t = x^{α/2}(1-κt)^{α/2}` gives
`2 x^{α/2} ∫ t^{-1/2}(1-t)^{-1/2}(1-κt)^{α/2}` = `2 x^{α/2} · beta(1/2,1/2) · eulerHyp(-α/2, 1/2, 1, κ)`
(`(1-κt)^{α/2} = (1-κt)^{-(-α/2)}`, `neg_neg`; `c - b - 1 = -1/2`).
`beta (1/2) (1/2) = π` (as A10). B10 (`|κ| < 1`: `0 ≤ κ < 1` from `0 ≤ z`, `z + p < 1`).
`z = 0` is fine: `κ = 0`.
Edge: the statement has `0 ≤ z`; `kappaVar` has `x > 0` because `|z - p| < 1`.

**D8 `rim_integral_cos_interior` (S).** `cos φ = 2·(1+cos φ)/2 - 1`, so B13 with
`g t = (2t - 1) x^{α/2}(1-κt)^{α/2}`. The `2t` part:
`2·2∫ t^{1/2}(1-t)^{-1/2}(1-κt)^{α/2} = 4 · beta(3/2, 1/2) · ₂F₁(-α/2, 3/2; 2; κ)` and
`beta(3/2,1/2) = π/2` (D11 with `b = 1/2`). The `-1` part is D7.

**D9 `limb_scaling` (S).** Support: `max (x - 4zpt) 0 = 0` for `t ≥ k` (`k = x/(4zp)`, `0 < k < 1`).
Split `∫_0^1 = ∫_0^k + ∫_k^1` (second is 0), then `t = kτ` (`intervalIntegral.integral_comp_mul_left`
/ `smul_integral_comp_mul_left`): `t^{-1/2} = k^{-1/2} τ^{-1/2}` (`Real.mul_rpow`),
`x - 4zp k τ = x(1-τ)`, `(x(1-τ))^a = x^a(1-τ)^a`; `k · k^{-1/2} = √k`.

**D10 `rim_integral_limb` (S).** D6, B13 with `g t = (max (x - 4zpt) 0)^{α/2}` (continuous),
D9 with `g = 1`, `a = α/2`; the τ-integral is `beta(1/2, α/2+1) · eulerHyp(1/2, 1/2, (α+3)/2, k)`
(`c - b - 1 = α/2`), B10 (`0 < k < 1`).

**D11 `beta_three_halves` (H).** `unfold ProbabilityTheory.beta`;
`Real.Gamma_add_one` (`Γ(3/2) = (1/2)Γ(1/2)`, `Γ(b + 3/2) = (b + 1/2) Γ(b + 1/2)`),
`field_simp` with `Real.Gamma_pos_of_pos`; `ring`.

**D12 `rim_integral_cos_limb` (S).** As D10 with `g t = (2t - 1)` in D9:
`2kτ - 1`. The `2kτ` part gives `2k · beta(3/2, α/2+1) · ₂F₁(1/2, 3/2; (α+5)/2; k)`
(`b = 3/2`, `c - b - 1 = α/2`), then D11: `beta(3/2, α/2+1) = beta(1/2, α/2+1)/(α+3)`.
(**This is where the paper's `α+2` is wrong.**)

### Step 3: assemble

**D13 `hasDerivAt_P_alpha_p_interior` (H).** D4 + D7, `ring` / `HasDerivAt.congr_deriv`(?)
(`(hasDerivAt_P_alpha_p_rim hα z hp).congr_deriv (by rw [rim_integral_interior ...]; ring)`).
**D14 `hasDerivAt_P_alpha_z_interior` (H).** D5 + D8.
**D15 `hasDerivAt_P_alpha_p_limb` (H).** D4 + D10.
**D16 `hasDerivAt_P_alpha_z_limb` (H).** D5 + D12.

**D17 `hasDerivAt_D_alpha_z`, `hasDerivAt_D_alpha_p` (H/S).** Near the point (open condition
`|w| + p < 1`, resp. `|z| + q < 1 ∧ q > 0`): `D_α = (π q²)⁻¹ P_α` (L3).
`HasDerivAt.congr_of_eventuallyEq` with `Filter.eventually_of_mem (isOpen_… .mem_nhds …)`
(`continuous_abs`, `isOpen_lt`). For `p`: product rule `HasDerivAt.mul` with
`HasDerivAt (fun q => (π q²)⁻¹) (-(2/(π p³)))` (`hasDerivAt_inv`, `HasDerivAt.pow`), then
`field_simp; ring` using `D_α = P_α/(π p²)`.

**D18 `muVar_rpow`, `hasDerivAt_P_alpha_alpha` (S/O).**
`muVar_rpow`: `Real.sqrt_eq_rpow`, `← Real.rpow_mul (1 - ‖u‖² ≥ 0)`, `one_div_mul_eq_div`/`ring_nf`.
Main: `P_alpha a z p = ∫ u in occ, (1-‖u‖²)^{a/2}`;
`MeasureTheory.hasDerivAt_integral_of_dominated_loc_of_deriv_le` (Mathlib
`ParametricIntegral.lean` l. 569) on the finite-measure set `occultedRegion` with
`F a u = (1 - ‖u‖²)^{a/2}`, `F' a u = (1-‖u‖²)^{a/2} · log(1-‖u‖²)/2`
(`Real.hasDerivAt_rpow_const`?? — no: exponent varies; use `HasDerivAt` of `a ↦ y^{a/2}`:
`Real.hasStrictDerivAt_const_rpow (hy : 0 < y)` → derivative `y^{a/2} log y · (1/2)`).
a.e. `u` in occ has `0 < 1 - ‖u‖²` (the sphere `‖u‖ = 1` is null:
`Measure.addHaar_sphere`/`measure_sphere`-type lemma in `ℂ`).
Bound for `a ∈ ball α (α/2)`: `|y^{a/2} log y / 2| ≤ y^{α/4}|log y|/2 ≤ 2/α`
(`Real.abs_log_mul_self_rpow_lt (x t) (0 < x) (x ≤ 1) (0 < t) : |log x * x ^ t| < 1 / t`).
Finally `log y / 2 = log √y` (`Real.log_sqrt`) and `y^{α/2} = (√y)^α` (`muVar_rpow`).

**D19–D22 flux derivatives (H — independent, start early).**
`transitFlux s c α z p = 1 - F⋆⁻¹ · ∑ c_i P_{α_i}(z,p)`, `F⋆ = 2π ∑ c_i/(α_i+2)`.
* `hasDerivAt_transitFlux_z/_p`: `HasDerivAt.sum` (`HasDerivAt.fun_sum`(?)) of
  `(hP i hi).const_mul (c i)`, then `.const_mul (F⋆⁻¹)` and `.const_sub 1`; `ring`/`neg_mul`.
* `hasDerivAt_transitFlux_c`: `t ↦ ∑ j, update c i t j · P_j` has derivative `P_i`:
  rewrite with `Finset.sum_update_of_mem hi` (`∑ = t·P_i + ∑_{s \ {i}} c_j P_j`) — check exact
  form of `Finset.sum_update_of_mem`; similarly `F⋆(update c i t) = 2π (t/(α_i+2) + const)`.
  Derivative of `1 - N(t)/F⋆(t)`: `HasDerivAt.div` (needs `F⋆ ≠ 0` at `c i`;
  `Function.update_eq_self` to evaluate at `t = c i`). Then
  `field_simp; ring` with `1 - F = N/F⋆` (unfold `transitFlux`).
* `hasDerivAt_transitFlux_alpha`: same with `update α i a`; only the `i`-th summands depend on
  `a`: `c_i P_{a}` (derivative `c_i dPa` from `hP`) and `2π c_i/(a+2)` (derivative
  `-2π c_i/(α_i+2)²`, `hasDerivAt_inv`/`HasDerivAt.div_const`, needs `hα2`). Then quotient rule
  and `field_simp; ring`.

---

## 5. Dependencies on other tracks

None required. `P_alpha_eq_pi_mul_sq_mul_D_alpha` (L3) and `occultedRegion_eq_occulterDisk` (L2)
may duplicate lemmas of Track 1/2; if those land first in a shared file, replace ours by theirs
only with coordinator approval (the namespaces differ, so there is no clash).

## 6. Statement conventions / gotchas

* `₂F₁ (a : ℝ) b c x` is Mathlib's `ordinaryHypergeometric` with `𝕂 = 𝔸 = ℝ`; write the first
  argument with a type ascription so the field is `ℝ`.
* `ProbabilityTheory.beta a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)`.
* Real `rpow` of a negative base is junk; every `( … ) ^ (r : ℝ)` in the proofs must be shown to
  have a nonnegative base first (that is why `muPow`/`Hc` clamp with `max … 0`).
* `√` is `Real.sqrt`; division by `0` is `0` in Lean, so `sKernel` is `0` at `s = s₋, s₊`
  (harmless: endpoints are null sets).
* Interior closed forms (Eqs. 238, 253, 261, 264) are stated for `z + p < 1` (so `κ < 1` and the
  Maclaurin series of `₂F₁` converges). The boundary `z + p = 1` would need TauCeti's
  `Complex.continuousOn_eulerIntegral_closedBall`; not required.
* Interior derivatives are stated for `0 ≤ z` (not only `p < z`); limb derivatives for `0 < z`
  (not only `p < z`) — both numerically verified, and the proofs (Reynolds + half-angle) never use
  `p < z`.
