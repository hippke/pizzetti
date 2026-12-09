# Track 5 blueprint: certified piecewise contact expansions

Source: `pizzetti/docs/proofs/supplement.tex` (Theorem 1 `thm:contact`, Sect. S4, Lemmas 1–5
`lem:jrem`, `lem:geom`, `lem:sample`, `lem:maj`, `lem:cauchy`), summarised in Sect. 6.3 of
`papers/pizzetti_transit/paper.tex`.

Files (all compile with `sorry` only):

| File | Content | Items |
|---|---|---|
| `Pizzetti/Contact/JRemainder.lean` | `H_j`, `G_j`, `P_γ`, `P_{γ,J}`, `E^{(j)}`, Lemma 1, Gauss sum | J1–J30 |
| `Pizzetti/Contact/AnalyticGeom.lean` | Lemma 2 (geometry, branches), crude bounds, Lemma 3, Eq. S17 | A1–A39 |
| `Pizzetti/Contact/Majorants.lean` | Lemma 4 (a)–(d), `Ĥ_j`, `Φ(n)`, `Λ` | M1–M29 |
| `Pizzetti/Contact/CertifiedPieces.lean` | Lemma 5, shapes, majorants `M`, `ConnectionSplit`, Theorem 1 | C1–C29 |

Imports: only `Mathlib`, two TauCeti modules
(`TauCeti.Analysis.SpecialFunctions.Hypergeometric.GaussSummation`,
`TauCeti.Analysis.SpecialFunctions.Gamma.Real`), `Pizzetti.Defs`, and each other.
No `Pizzetti.Exact.*` or `Pizzetti.Limb.*`.
Build: `cd /astro/pizzetti/lean && lake build Pizzetti.Contact.JRemainder Pizzetti.Contact.AnalyticGeom Pizzetti.Contact.Majorants Pizzetti.Contact.CertifiedPieces`.
A single file can be checked in ~10 s with `lake env lean Pizzetti/Contact/<File>.lean`.

## 0. Conventions and design decisions

* `γ = α/2`. `P_alpha (2 * γ) z p` (from `Defs.lean`) is the supplement's `P_γ`.
  Hypothesis `hγ : -1 < γ` everywhere (the paper has `γ > 0`; `-1 < γ` is all we need).
* `m = γ + 3/2` is written out as `γ + 3 / 2`.
* Real-variable functions (`Hreal`, `Greal`, `PlimbSeries`, …) carry Lemma 1 (monotonicity,
  positivity). Complex functions (`Hfun`, `Gfun`, `zLimb`, `zInt`, …) carry the Cauchy estimates.
  Bridges `Hfun_ofReal`, `Gfun_ofReal`, `zLimb_ofReal`, `zInt_ofReal`, `*_ofReal` connect them.
* `Hfun`, `Gfun` are built from TauCeti's `Complex.eulerIntegral a b c z`
  `= (Γ(b) Γ(c-b))⁻¹ ∫₀¹ t^(b-1) (1-t)^(c-b-1) (1-zt)^(-a) dt`:
  `H_j = Γ(1/2) Γ(γ+2+j) · eulerIntegral (1/2) (1/2) (γ+5/2+j)`,
  `G_j = eulerIntegral (-(γ+1+j)) (1/2) 1` (normalisation `(Γ(1/2)²)⁻¹ = π⁻¹` is built in).
* Track 4 bridge (later, thin file): Theorem 1 statements take
  `hrep : P_alpha (2 * γ) z p = PlimbSeries γ z p` (limb) or `= PintSeries γ z p` (inside),
  and the connection formula enters only through the structure `ConnectionSplit` (C17).
  Nothing in Track 5 needs to know how Track 4 proves them.
* Analytic branches of `(4pz)^{γ+1}`, `x^{γ+1}` are not defined concretely; they are obtained
  from the existence theorem `exists_branch_rpow` (A27), and the complex `P_{γ,J}`
  (`PlimbTruncC`, `RfirstC`, `PintTruncC`) take the branch functions as arguments.
* Polynomials: `polyEval a N u = ∑_{n ≤ N} a n * u^n`. Taylor coefficients:
  `taylorCoeff f n = (n!)⁻¹ * iteratedDeriv n f 0`.

Useful API (all checked to exist in this Mathlib / TauCeti):

```
-- TauCeti
Complex.eulerIntegral, Complex.eulerIntegral_def, Complex.eulerIntegral_one,
Complex.regularizedGaussHGFun_eq_eulerIntegral, Complex.ordinaryHypergeometric_one,
Complex.ordinaryHypergeometric_div_Gamma_eq, Complex.analyticOnNhd_eulerIntegral,
Complex.continuousOn_eulerIntegral_closedBall,
Real.digamma_le_log_le, Real.abs_digamma_sub_log_le, Complex.digamma_ofReal
-- Mathlib
Complex.norm_cpow_real (‖x ^ (y:ℂ)‖ = ‖x‖ ^ y), Complex.norm_cpow_eq_rpow_re_of_pos,
Complex.ofReal_cpow (0 ≤ x → ((x ^ y : ℝ) : ℂ) = x ^ (y : ℂ)), Real.sqrt_eq_rpow,
Complex.cpow_ofNat_inv_pow, Complex.cpow_add, DifferentiableAt.cpow_const (needs ∈ slitPlane),
Complex.mem_slitPlane_iff, Complex.ofReal_mem_slitPlane, Complex.abs_arg_lt_pi_div_two_iff,
Complex.log_re, Complex.log_im, Complex.Gamma_ofReal, Complex.Gamma_one_half_eq,
Real.Gamma_one_half_eq, Complex.betaIntegral_eq_Gamma_mul_div, Complex.betaIntegral_convergent,
ordinaryHypergeometric_eq_tsum, ordinaryHypergeometricSeries_apply_eq,
ordinaryHypergeometricSeries_radius_eq_one, ascPochhammer_succ_eval,
Complex.hasSum_taylorSeries_on_ball, Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le,
Complex.norm_deriv_le_of_forall_mem_sphere_norm_le, DifferentiableOn.diffContOnCl,
DifferentiableOn.isExactOn_ball, IsOpen.is_const_of_deriv_eq_zero,
Convex.norm_image_sub_le_of_norm_deriv_le, Real.norm_exp_I_mul_ofReal_sub_one_le,
intervalIntegral.intervalIntegrable_rpow', IntervalIntegrable.mono_fun,
intervalIntegral.integral_mono_on, intervalIntegral.integral_mono_ae_restrict,
intervalIntegral.norm_integral_le_integral_norm, intervalIntegral.integral_ofReal,
Summable.sum_add_tsum_nat_add, tsum_geometric_of_lt_one, summable_geometric_of_lt_one,
Summable.of_nonneg_of_le, Summable.tsum_le_tsum, norm_tsum_le_tsum_norm,
Real.rpow_le_rpow_of_nonpos, Real.rpow_le_rpow_left_iff_of_base_lt_one,
Real.log_le_sub_one_of_pos, Real.add_one_le_exp
```

Model tiers (memory note: Haiku first, then Sonnet, then Opus). Tag per item:
**[H]** Haiku, **[S]** Sonnet, **[O]** Opus. Escalate after two failed attempts.

Recommended order: J (except J8–J10) → M1–M5, M15–M29 → A1–A25, A29–A40 → C1–C9, C12, C17–C20
→ the analytic items (J8–J10, M8–M12, A26–A28, C13–C16, C21–C22) → Theorem 1 (C23–C29).
Every item lists its dependencies; items with no dependencies can run in parallel.

---

## 1. `JRemainder.lean`: Lemma 1

### J1 `intervalIntegrable_beta_half` [S]
`t^{-1/2}(1-t)^{-1/2}` integrable on `[0,1]`.
Split at `1/2` (`IntervalIntegrable.trans`). On `[0,1/2]`: dominated by `√2 · t^{-1/2}`
(`intervalIntegrable_rpow'` with `r = -1/2 > -1`; `(1-t)^{-1/2} ≤ √2` because `1-t ≥ 1/2`,
`Real.rpow_le_rpow_of_nonpos`). On `[1/2,1]`: substitute `t ↦ 1-t`
(`IntervalIntegrable.comp_sub_left`) or dominate by `√2 (1-t)^{-1/2}`.
Use `IntervalIntegrable.mono_fun` with `AEStronglyMeasurable` from `Measurable.aestronglyMeasurable`
(`by fun_prop` / `measurability`).
Alternative: take norms of `Complex.betaIntegral_convergent (u := 1/2) (v := 1/2)` and rewrite
`‖(t:ℂ)^(-1/2)‖ = t^(-1/2)` with `Complex.norm_cpow_eq_rpow_re_of_pos` (for `t > 0`, a.e.).

### J2 `integral_beta_half` [S] (dep J1)
`∫₀¹ t^{-1/2}(1-t)^{-1/2} = π`. `Complex.betaIntegral (1/2) (1/2) = Γ(1/2)²/Γ(1) = π`
(`Complex.betaIntegral_eq_Gamma_mul_div`, `Complex.Gamma_one_half_eq`, `cpow` squared:
`(π^(1/2))^2 = π` via `Complex.cpow_ofNat_inv_pow` after rewriting `1/2 = 2⁻¹`).
`betaIntegral` integrand is `(t:ℂ)^(u-1) * (1-t:ℂ)^(v-1)`; for `t ∈ (0,1)` this is
`((t^(-1/2) * (1-t)^(-1/2) : ℝ) : ℂ)` (`Complex.ofReal_cpow`, note `(1:ℂ)/2 - 1 = ((-1/2 : ℝ) : ℂ)`).
Then `intervalIntegral.integral_ofReal` and `Complex.ofReal_inj`. Use `integral_congr_ae` /
`intervalIntegral.integral_congr_ae` to ignore endpoints.

### J3 `intervalIntegrable_Hintegrand` [S] (dep J1)
For `t ∈ [0,1]`, `k ≤ 1`: `1 - kt ≥ 1 - t` if `k ≥ 0`, and `≥ 1` if `k ≤ 0`; so
`(1-kt)^{-1/2} ≤ (1-t)^{-1/2}` (for `t < 1`; a.e. suffices) and `(1-t)^{γ+1+j} ≤ 1`.
Dominate by J1's integrand, `IntervalIntegrable.mono_fun`.
Hint: case split `rcases le_total k 0`.

### J4 `intervalIntegrable_Gintegrand` [H] (dep J1)
`0 ≤ 1-κt ≤ 1` so `(1-κt)^{γ+1+j} ≤ 1` (`Real.rpow_le_one`); dominate by J1.

### J5 `Hfun_ofReal` [S] (dep J3)
Unfold `Hfun`, `Complex.eulerIntegral_def`. Prefactor: `Γ(1/2) Γ(γ+2+j) · (Γ(1/2) Γ(c - 1/2))⁻¹`
with `c - 1/2 = γ + 2 + j` (`ring_nf`), cancel with `mul_inv_cancel₀` (`Complex.Gamma_ne_zero_of_re_pos`).
Integrand on `t ∈ (0,1)`: exponents `b - 1 = -1/2`, `c - b - 1 = γ + 1 + j`, `-a = -1/2`;
each factor is `Complex.ofReal_cpow` of a nonnegative real (`0 ≤ 1 - k t` as in J3).
Then `intervalIntegral.integral_ofReal`.

### J6 `Gfun_ofReal` [S] (dep J4)
Same as J5 with `(a,b,c) = (-(γ+1+j), 1/2, 1)`; prefactor `(Γ(1/2)Γ(1/2))⁻¹ = π⁻¹`
(`Complex.Gamma_one_half_eq`). For `κ ≤ 1` (incl. negative κ) `1 - κt ≥ 0` on `[0,1]`.

### J7 `hypergeometric_half_half_one` [H]
`Complex.ordinaryHypergeometric_one` with `a = b = 1/2`.
Hypothesis `∀ k : ℕ, c ≠ -k`: from `1 < c.re` (take `re` of both sides; `-(k:ℝ) ≤ 0`).
`(c - 1/2 - 1/2) = c - 1` by `ring`; `Γ(c-1/2) * Γ(c-1/2) = Γ(c-1/2)^2` by `sq`.

### J8 `Hfun_eq_beta_mul_hypergeometric` [O] (dep J7 not needed)
`Complex.regularizedGaussHGFun_eq_eulerIntegral (1/2) (b := 1/2) (c := γ+5/2+j)`
(`0 < 1/2 < γ+5/2+j`), then `← Complex.ordinaryHypergeometric_div_Gamma_eq` (c not a nonpositive
integer since `Re c > 0`). So `eulerIntegral = ₂F₁/Γ(c)` and
`Hfun = Γ(1/2)Γ(γ+2+j)/Γ(γ+5/2+j) · ₂F₁ = betaIntegral(1/2, γ+2+j) · ₂F₁`
by `Complex.betaIntegral_eq_Gamma_mul_div` (`1/2 + (γ+2+j) = γ+5/2+j`, `ring`).

### J9 `Gfun_eq_hypergeometric` [S]
As J8 with `c = 1`: `Γ(1) = 1`, `regularizedGaussHGFun = ₂F₁ / 1`.

### J10 `Hfun_one` [S]
`Complex.eulerIntegral_one (hb : 0 < (1/2).re) (habc : (1/2 + 1/2).re < (γ+5/2+j).re)`:
value `Γ(c-1)/(Γ(c-1/2) Γ(c-1/2))` with `c - 1 = γ+3/2+j`, `c - 1/2 = γ+2+j`. Multiply by the
prefactor `Γ(1/2) Γ(γ+2+j)` and cancel one `Γ(γ+2+j)` (`Complex.Gamma_ne_zero_of_re_pos`).
`field_simp` then `ring_nf` on the casts.

### J11 `Hreal_one` [S] (dep J5, J10)
`Hfun_ofReal (k := 1)` + J10, then `Complex.Gamma_ofReal`, `Complex.Gamma_one_half_eq`
(`= π^(1/2)`, and `((√π : ℝ) : ℂ) = (π:ℂ)^(1/2)` via `Real.sqrt_eq_rpow`, `Complex.ofReal_cpow`),
`Complex.ofReal_inj`. Alternative direct route: the integrand at `k = 1` is
`t^{-1/2}(1-t)^{γ+1/2+j}` (combine `(1-t)^a (1-t)^b = (1-t)^{a+b}`, `Real.rpow_add` for `1-t > 0`),
a Beta integral; use J2-style bridge to `Complex.betaIntegral (1/2) (γ+3/2+j)`.

### J12 `Hreal_nonneg` [H]
`intervalIntegral.integral_nonneg zero_le_one` with pointwise nonnegativity on `Icc 0 1`:
each factor is `Real.rpow_nonneg` of a nonnegative base (`1 - k t ≥ 0`, J3's case split).

### J13 `Hreal_succ_le` [H] (dep J3)
`intervalIntegral.integral_mono_on zero_le_one (J3 at j+1) (J3 at j)`; pointwise
`(1-t)^{γ+1+(j+1)} ≤ (1-t)^{γ+1+j}` by `Real.rpow_le_rpow_of_exponent_ge` (base in `[0,1]`,
exponent larger) — check exact name with `exact?`; `push_cast` the `((j+1 : ℕ) : ℝ)`.
Multiply by the nonnegative other factors (`mul_le_mul_of_nonneg_left/right`).

### J14 `Hreal_antitone` [H] (dep J13)
`antitone_nat_of_succ_le (fun j => Hreal_succ_le hγ j hk)`.

### J15 `Hreal_mono_k` [S] (dep J3)
`intervalIntegral.integral_mono_ae_restrict` (endpoint `t = 1` with `k' = 1` gives `0^(-1/2) = 0`,
so pointwise fails only on a null set). On `t ∈ (0,1)`: `0 < 1 - k' t ≤ 1 - k t`, so
`(1 - k t)^{-1/2} ≤ (1 - k' t)^{-1/2}` (`Real.rpow_le_rpow_of_nonpos`).

### J16 `Greal_nonneg` [H]; J17 `Greal_le_one` [S] (dep J2, J4); J18 `Greal_succ_le` [H] (dep J4); J19 `Greal_antitone` [H]
J17: integrand `≤ t^{-1/2}(1-t)^{-1/2}` (`Real.rpow_le_one`), integrate (J1), J2 gives `π`,
`π⁻¹ · π = 1`. J18 as J13 with the factor `(1-κt)^{…}`, base in `[0,1]`.

### J20 `xVar_anti` [H], J21 `kVar_anti` [H], J22 `xVar_pos` [H], J23 `xVar_lt_one` [H]
`unfold xVar kVar`; `nlinarith`. J21: `div_le_div` (numerator decreases, denominator increases,
positivity of `xVar z₂ p` from J22 with `z₂ < 1+p`).

### J24 `abs_zetaCoeff_succ` [H]
`simp [zetaCoeff, abs_mul, abs_pow, abs_of_nonneg hx, abs_sub_comm]`.

### J25 `abs_tsum_sub_partial_le` [S]
Summability: `|c j F j| ≤ (|c 0| F 0 if j = 0) ≤ Q' x^j F 0` — use
`Summable.of_norm_bounded_eventually` or prove `Summable (fun j => c (j+1) * F (j+1))` from
`|c(j+1) F(j+1)| ≤ (Q * F 0 * x) * x^j` and `summable_nat_add_iff 1`.
Remainder: `(Summable.sum_add_tsum_nat_add (J+1) hs).symm` gives
`∑' = ∑_{range (J+1)} + ∑' i, f (i + (J+1))`; then
`|∑' i, f(i+J+1)| ≤ ∑' i, Q x^(i+J+1) F(J+1)` (`norm_tsum_le_tsum_norm` + `Summable.tsum_le_tsum`,
termwise `|c| ≤ Q x^…`, `F(i+J+1) ≤ F(J+1)` by antitone) `= Q F(J+1) x^(J+1)/(1-x)`
(`tsum_mul_left`, `pow_add`, `tsum_geometric_of_lt_one`). Note `Q ≥ 0` follows from `hc 1`.

### J26 `summable_limb` [H] (dep J25, J12, J14, J22, J24); J27 `summable_int` [H] (dep J16, J19)
`(abs_tsum_sub_partial_le 0 … ).1` with `c = zetaCoeff z p`, `F j = Hreal γ j (kVar z p)`,
`Q = |z²-p²|`, `x = xVar z p`; `k ≤ 1` (hypothesis `hk1`) for J12/J14.
When `x = 0` (`z = 1+p`): all terms `j ≥ 1` vanish, summable trivially (handle via `x ≥ 0`, `x < 1`).

### J28 `jRem_limb` [S] (dep J12–J15, J20–J26)
Write `Δ = PiLimb * (∑' - ∑_range)`. `|PiLimb| = x^{γ+1}√k/(2(γ+1))` (`abs_neg`, nonneg).
J25 with `Q = z² - p²` (`= |z² - p²|`, `z > p > 0`), `F j = Hreal γ j k` (antitone J14,
nonneg J12; `k ≤ k̄ ≤ 1`). Then monotone replacements:
`x ≤ x̄` (J20), `x^{γ+1} ≤ x̄^{γ+1}` (`Real.rpow_le_rpow`), `x^{J+1}/(1-x) ≤ x̄^{J+1}/(1-x̄)`
(`div_le_div` + `pow_le_pow_left`), `z²-p² ≤ zp²-p²`, `√k ≤ √k̄` (`Real.sqrt_le_sqrt`),
`H_{J+1}(k) ≤ H_{J+1}(k̄)` (J15). Assemble with `gcongr` after `unfold EjLimb`
(rearrange with `ring_nf`/`calc`). `x̄ < 1` from J23, `x > 0` or `x = 0` (case split: if `x = 0`
then `PiLimb = 0` since `0^(γ+1) = 0`, `Real.zero_rpow`, LHS `= 0 ≤ E`).

### J29 `jRem_int` [S] (dep J16–J19, J20–J25, J27)
As J28 with `F j = π G_j(κ)`, `π G_{J+1} ≤ π` (J17). `κ ≥ 0` because `x ≥ 0`, `z,p > 0`.

### J30 `EjLimb_one` [H] (dep J11)
`unfold EjLimb; rw [Real.sqrt_one, one_mul, Hreal_one hγ]`.

---

## 2. `AnalyticGeom.lean`: Lemmas 2–3, Eq. S17

### A1 `norm_WLimb_sub_one_lt` [H] — verified proof:
```lean
  have : WLimb p k - 1 = -(4 * (p : ℂ) ^ 2 * k * (1 - k)) := by unfold WLimb; ring
  rw [this, norm_neg]
  simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h
```
### A2 `WLimb_re_pos` [H] — verified proof:
```lean
  have h1 := norm_WLimb_sub_one_lt h
  have := Complex.abs_re_le_norm (WLimb p k - 1)
  rw [Complex.sub_re, Complex.one_re] at this
  linarith [abs_lt.mp (lt_of_le_of_lt this h1)]
```
### A3 `WLimb_mem_slitPlane` [H]: `Complex.mem_slitPlane_iff.2 (Or.inl (WLimb_re_pos h))`.
### A4 `differentiableAt_zLimb` [H]: `unfold zLimb`; `fun_prop`-style:
`(differentiableAt_const _).mul (…)` `+` `DifferentiableAt.cpow_const (by fun_prop) (A3)`.
Note `zLimb p = fun k => …`; use `show DifferentiableAt ℂ (fun k => …) k`.
### A5 `differentiableOn_zLimb` [H]: `fun k hk => (A4 (hD k hk)).differentiableWithinAt`.
### A6 `WLimb_eq` [H]: `unfold WLimb; ring`.
### A7 `zLimb_mul_identity` [H]: expand, `(W^(1/2))^2 = W` via
`Complex.cpow_ofNat_inv_pow W 2` after `(1/2 : ℂ) = (2 : ℂ)⁻¹` (`norm_num`); then A6 and `ring`.
### A8 `zLimb_ne_zero` [H] (dep A7): if `zLimb = 0` then `W^(1/2) + p(1-2k) = 0`, so A7's LHS is
`0`, giving `1 - p² = 0`, contradiction with `hp` (`exact_mod_cast`).
### A9 `zLimb_ofReal` [S]: `WLimb p k = ((p²(1-2k)²+1-p² : ℝ) : ℂ)` (`push_cast; ring` via A6),
base `≥ 0` (`nlinarith`), `← Complex.ofReal_cpow`, `Real.sqrt_eq_rpow`, `(1/2 : ℂ) = ((1/2:ℝ):ℂ)`.
### A10 `zLimbReal_pos` [H]: `√(p²(1-2k)² + 1 - p²) > |p(1-2k)|` (`Real.lt_sqrt`, `abs_lt`,
`sq_abs`; positivity of `1 - p²`).
### A11 `zLimbReal_le_one_add` [S] (dep A13): `x = 4pzk ≥ 0` gives `(z-p)² ≤ 1`, so `z ≤ 1+p`
(`abs_le_of_sq_le` / `nlinarith`).
### A12 `kVar_zLimbReal` [S] (dep A13, A10): `kVar = x/(4zp) = 4pzk/(4zp) = k`
(`field_simp` with `z ≠ 0`, `p ≠ 0`).
### A13 `xVar_zLimbReal` [S]: set `s = √(…)`, `s² = p²(1-2k)²+1-p²` (`Real.sq_sqrt`, arg `≥ 0` from
`hp`), then `unfold xVar zLimbReal; nlinarith [hs]` or `linear_combination (-1) * hs`.
### A14 `norm_zLimb_le` [H]: `norm_add_le`, `‖p(1-2k)‖ ≤ p(1+2‖k‖)` (`norm_mul`, `norm_sub_le`),
`‖W^(1/2)‖ = ‖W‖^(1/2)` (`Complex.norm_cpow_real` with `((1/2:ℝ):ℂ)`), `‖W‖ ≤ 1 + 4p²‖k‖‖1-k‖`
(`norm_sub_le`), `Real.sqrt_eq_rpow`, `Real.rpow_le_rpow`.
### A15 `norm_xLimb` [H]: `simp [xLimb, norm_mul, Complex.norm_real, abs_of_nonneg hp]`.
### A16 `exists_reVBracket_le` [S]: write `κ = κ₀ + a + i b` (`a = κ.re - κ₀`, `b = κ.im`),
`a² + b² ≤ r²` (`Complex.mem_closedBall`, `Complex.dist_eq`, `Complex.sq_norm`/`normSq`).
`(VInt p κ).re = (κ₀ + a - 2p²)² - b² + hSq p` (`simp [VInt, sq, Complex.mul_re]` then `ring`).
Take `v = a / r` (`|a| ≤ r` so `v ∈ [-1,1]`); bracket `= (c+a)² + a² - r² + h² ≤ (c+a)² - b² + h²`
using `b² ≤ r² - a²`. `field_simp; nlinarith`.
### A17 `VInt_re_pos` [H] (dep A16): `obtain ⟨v, hv, hle⟩ := A16; linarith [hReV v hv]`.
### A18 `zInt_mul_identity` [H]: like A7, then `unfold VInt hSq; push_cast; ring`.
### A19 `zInt_ne_zero` [H] (dep A18): numerator zero ⇒ `(1-p²)κ² = 0` ⇒ contradiction;
`div_ne_zero`.
### A20 `differentiableAt_zInt` [H]: `DifferentiableAt.div`, `cpow_const` with `VInt ∈ slitPlane`
from `Re > 0`.
### A21 `zInt_ofReal` [S]: as A9 (`hSq p ≥ 0` from `p² ≤ 1`).
### A22 `zIntReal_pos` [S]: `√V > p(2-κ)`: if `2 - κ ≤ 0` trivial since `√V > 0`
(`V > 0`: `hSq p > 0` for `0<p<1`); else square both sides: `V - p²(2-κ)² = (1-p²)κ² > 0`
(`Real.lt_sqrt`). Divide by `κ > 0`.
### A23 `zIntReal_lt_one_add` [S] (dep A24-identity): `x = 4pz/κ > 0` ⇒ `(z-p)² < 1`.
### A24 `kappaVar_zIntReal` [S]: from `s² = V`: `κz² + 2p(2-κ)z - κ(1-p²) = 0`, hence
`x = 1 - (z-p)² = 4pz/κ` (`field_simp`, `nlinarith`/`linear_combination`), so `kappaVar = κ`.
### A25 `norm_VInt_le` [S]: `VInt p κ = (κ - 2p² - i h)(κ - 2p² + i h)` with `h = √(hSq p)`,
`h² = hSq p` (`Real.sq_sqrt`), `I² = -1`; `norm_mul`; each factor `≤ dInt p κ₀ + r`
(`norm_sub_le`/triangle; `‖κ₀ - 2p² + i h‖ = ‖conj(…)‖ = dInt` since `κ₀, p, h` real:
`Complex.norm_conj`). Then `mul_self_le`/`pow_two`.
### A26 `norm_zInt_le` [S] (dep A25): `norm_div`, numerator `≤ ‖V‖^(1/2) + p‖2-κ‖ ≤ (d+r) + p(2+‖κ‖)`
(`Real.sqrt_le_sqrt` of A25 and `Real.sqrt_sq`). `div_le_div_of_nonneg_right`. Case `κ = 0`:
both sides `0` (`div_zero`).
### A27 `norm_xInt` [H]: `simp [xInt, norm_mul, norm_div, abs_of_nonneg hp]`.

### A28 `exists_log_branch` [O]
Case `R ≤ 0`: `ball = ∅`, take `L = 0`. Case `R > 0`:
1. `g := deriv f / f` is differentiable on the open ball (`hf.analyticOnNhd isOpen_ball` →
   `AnalyticOnNhd.deriv` → differentiable; division by nonvanishing `f`).
2. `DifferentiableOn.isExactOn_ball` gives `G` with `HasDerivAt G (g u) u` on the ball
   (`Complex.IsExactOn` — read its definition in `Mathlib/Analysis/Complex/HasPrimitives.lean`;
   `IsExactOn.with_val_at` fixes `G c`).
3. `L := G - G c + Real.log (f c).re` (`c` real, `f c > 0`).
4. `h := f * exp(-L)` has derivative `0` on the ball ⇒ constant
   (`IsOpen.is_const_of_deriv_eq_zero isOpen_ball (convex_ball _ _).isPreconnected …`);
   `h c = 1` ⇒ `exp (L u) = f u`.
5. Real points: on `I = {x : ℝ | (x:ℂ) ∈ ball}` (an open interval), compare
   `φ x = L x - Complex.log (f x)`: both have derivative `g x` along `ℝ`
   (`HasDerivAt.comp_ofReal`; `Complex.log` differentiable at `f x ∈ slitPlane`, positive real),
   so `φ` is constant on `I` (`is_const_of_deriv_eq_zero` on the convex set), `φ c = 0`.
   `Complex.log (x:ℂ) = Real.log x` for `x > 0` (`Complex.ofReal_log`).
Alternative for steps 1–4: `Complex.exists_continuousOn_eqOn_exp_comp` (continuous log on a simply
connected open set) and then prove the continuous log is holomorphic locally via `Complex.log`
of `f / f(u₀)`; the primitive route is usually shorter.

### A29 `exists_branch_rpow` [S] (dep A28)
`F := fun u => exp (lam * L u)`. `‖F u‖ = Real.exp (lam * (L u).re)` (`Complex.norm_exp`),
`(L u).re = Real.log ‖f u‖` (take `norm` of `exp (L u) = f u`: `Complex.norm_exp`,
`Real.log_exp`), so `= ‖f u‖^lam` (`Real.rpow_def_of_pos`, `norm_pos_iff`).
Real points: `F x = exp(lam * Real.log (f x).re) = ((f x).re ^ lam : ℝ)` (`Real.rpow_def_of_pos`,
`Complex.ofReal_exp`).

### A30 `exists_branch_4pz_limb` [S] (dep A29, A4, A8, A9, A10)
Apply A29 to `f k = 4 p zLimb p k`. Real part check: `zLimb_ofReal`, `zLimbReal_pos`.
Condition `hD` gives differentiability (A5). Nonvanishing: A8 (`p² ≠ 1`), `p ≠ 0`.

### A31 `exists_branch_xLimb` [S] (dep A29, A13)
`f = xLimb p`. `0 ∉ ball c R` as `R ≤ c` (`Complex.dist_eq`, `norm_real`); real points of the ball
are in `(c-R, c+R) ⊆ (0, ∞)` (`Complex.dist_eq`, `abs_sub_lt_iff`). `(f x).re = xVar …` by A13.

### A32 `differentiableOn_sqrt_of_pos` [H]
Points of the ball have `re > c - R ≥ 0` (`Complex.abs_re_le_norm` of `k - c`), so in `slitPlane`;
`DifferentiableAt.cpow_const differentiableAt_id`.

### A33 `exists_branch_xInt` [S] (dep A29, A17, A19, A20, A21, A22, A24)
`f = xInt p`. `Re V > 0` on the ball (A17, `ball ⊆ closedBall`), `κ ≠ 0` (as A31).
Real points: `xInt p κ = 4 p zIntReal/κ = xVar (zIntReal p κ) p` (A24: `kappaVar = κ` ⇒
`x = 4zp/κ`).

### A34 `norm_deriv_le_of_closedBall` [H]
`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (R := ρ₂ - ρ)` at `c = u`.
`DiffContOnCl` from `hf.mono` + `DifferentiableOn.diffContOnCl`: `closure (ball u (ρ₂-ρ)) ⊆
closedBall u (ρ₂-ρ) ⊆ closedBall 0 ρ₂` (`closure_ball_subset_closedBall`,
`closedBall_subset_closedBall'` with `‖u‖ + (ρ₂-ρ) ≤ ρ₂`). Sphere points are in `closedBall 0 ρ₂`.

### A35 `exists_sample_near` [S]
`u = ρ e^{iθ}` with `θ = arg u` (`Complex.norm_mul_exp_arg_mul_I`). Let `n := round (θ K / (2π))`
(`Int`), `ℓ := (n % K).toNat`. `exp(2πiℓ/K) = exp(2πin/K)` (`Complex.exp_eq_exp_iff_exists_int`
or periodicity `Complex.exp_int_mul_two_pi_mul_I`), and `|θ - 2πn/K| ≤ π/K` (`abs_sub_round`).
`‖ρe^{iθ} - ρe^{iφ}‖ = ρ‖e^{i(θ-φ)} - 1‖ ≤ ρ|θ-φ|` (`Real.norm_exp_I_mul_ofReal_sub_one_le`).

### A36 `norm_le_samples_add` [S] (dep A34, A35)
Pick ℓ from A35, `‖f u‖ ≤ ‖f s‖ + ‖f u - f s‖`, and
`Convex.norm_image_sub_le_of_norm_deriv_le` on `closedBall 0 ρ` (convex; derivative bound A34;
differentiability from `hf` at interior points: `closedBall 0 ρ ⊆ ball 0 ρ₂`, open, so
`hf.differentiableAt (isOpen_ball.mem_nhds …)` after `mono`). Distance bound `πρ/K`.
Finish: `C/(ρ₂-ρ) * (πρ/K) = πρC/(K(ρ₂-ρ))` (`field_simp; ring`).

### A37 `zetaC_ofReal` [H]: `cases j <;> simp [zetaC, zetaCoeff, xVar]; push_cast; ring`.
### A38 `Cbound_nonneg` [H]: `cases j <;> simp [Cbound] <;> positivity`.
### A39 `norm_zetaC_le` [H]: `cases j`; `norm_add_le`, `norm_sub_le`, `norm_pow`,
`pow_le_pow_left (norm_nonneg _) hx`, `‖z‖² ≤ Z²` (`pow_le_pow_left`), `Complex.norm_real`.

---

## 3. `Majorants.lean`: Lemma 4

### M1 `rbar_le_of_le` [H]: `unfold rbar; gcongr` (denominators grow with `n`; numerators fixed,
nonneg). Positivity of `n + c`, `n + 1` from `hc` and cast monotonicity.
### M2 `abs_ratio_le_rbar` [S]: ratio is positive (`div_pos`, `mul_pos`), so `abs_of_pos`.
Identity `(n+a)(n+b) = (n+c)(n+1) + (n(a+b-c-1) + ab - c)`. Then
`ratio = 1 + (n s + d)/((n+c)(n+1))` with `n s ≤ n max(0,s)`, `n/(n+1) ≤ 1`, `d ≤ |d|`.
`rw [div_add_div _ _ …, div_le_iff₀]; nlinarith` is a reasonable start.
### M3 `abs_succ_le_rbar` [H] (dep M1, M2): `rw [ht, abs_mul]`, M2 at `n` (positivity at `n` from
`n₀ ≤ n`), then M1.
### M4 `tail_le_geometric` [S] (dep M3): induction `|t(n₀+i)| ≤ r̄^i |t n₀|`; then compare with
`|t n₀| r^{n₀} (r̄ r)^i` (`Summable.of_nonneg_of_le`, `summable_geometric_of_lt_one`,
`tsum_geometric_of_lt_one`). `r̄ ≥ 1 > 0` from `n₀ + c > 0`.
### M5 `Hcoef_nonneg` [H]: `betaR` positive (`Real.Gamma_pos_of_pos` ×3); Pochhammer of positive
argument positive (`ascPochhammer_pos` — or `ascPochhammer_eval_pos`, check name with `exact?`).
`unfold Hcoef betaR ordinaryHypergeometricCoefficient; positivity` may already work after those.
### M6 `Hcoef_succ` [H]: `unfold Hcoef ordinaryHypergeometricCoefficient`,
`ascPochhammer_succ_eval` (×3), `Nat.factorial_succ`, `push_cast`, `field_simp`, `ring`.
Denominators nonzero from `hγ` (`(γ+5/2+j)_n ≠ 0`).
### M7 `summable_Hcoef` [S] (dep M4, M6): `tail_le_geometric` with `n₀` large enough that
`r̄(n₀) r < 1` (`r̄(n) → 1`; simplest: choose `n₀` with `max(0,·)/(n₀+c) + |ab-c|/((n₀+c)(n₀+1)) ≤
(1-r)/(2r)` — or use the ratio test `summable_of_ratio_test_tendsto_lt_one`), then
`summable_nat_add_iff`.
### M8 `hasSum_Hfun` [O] (dep J8, M5)
`J8` gives `Hfun = B · ₂F₁`. `ordinaryHypergeometric_eq_tsum` +
`ordinaryHypergeometricSeries_apply_eq` with `𝕂 = ℂ`; the radius is `1`
(`ordinaryHypergeometricSeries_radius_eq_one`, parameters not nonpositive integers), so
`FormalMultilinearSeries.hasSum` on `‖k‖ < 1`. Identify complex coefficients with
`((Hcoef γ j n : ℝ) : ℂ)`: `Complex.ofReal` commutes with `ascPochhammer` eval
(`ascPochhammer_eval_cast`/`Polynomial.eval_map`), factorial, inverse;
`betaIntegral = (betaR : ℂ)` by `Complex.betaIntegral_eq_Gamma_mul_div` + `Complex.Gamma_ofReal`.
### M9 `norm_Hfun_le_Hhat` [S] (dep M8, M5, M7): `HasSum.norm_le_of_bounded`-style:
`‖∑' ‖ ≤ ∑' ‖·‖ = ∑' Hcoef ‖k‖^n` (`norm_tsum_le_tsum_norm`, `norm_mul`, `Complex.norm_real`,
`abs_of_nonneg`).
### M10 `norm_Hfun_sub_Htrunc_le` [S] (dep M8, M7): `HasSum.sum_add_tsum_nat_add`-split as J25.
### M11 `Hhat_mono` [H] (dep M5, M7): `Summable.tsum_le_tsum` termwise `pow_le_pow_left`.
### M12 `HhatTail_mono` [H]: same.
### M13 `Hreal_eq_Hhat` [S] (dep J5, M8): `Hfun_ofReal` and `hasSum_Hfun` at real `k` give
`(Hreal : ℂ) = ∑' (Hcoef:ℂ) k^n = ((∑' Hcoef k^n : ℝ) : ℂ)` (`Complex.ofReal_tsum`).
### M14 `Hhat_le_partial_add_tail` [S] (dep M4, M6, M7): `Summable.sum_add_tsum_nat_add n₀`, then
M4 with `t = Hcoef γ j`, `a = b = 1/2`, `c = γ+5/2+j`. Note `|Hcoef| = Hcoef` (M5) and
`r^n` vs `|t| r^n`.
### M15 `digamma_le_log` [H] — verified: `(Real.digamma_le_log_le hx).1`.
### M16 `log_sub_inv_le_digamma` [H] — verified:
```lean
  have := Real.abs_digamma_sub_log_le hx; rw [abs_le] at this; linarith [this.1]
```
### M17 `digamma_bounds` [H] — verified:
```lean
  have hx0 : 0 < x := by linarith
  rw [Complex.digamma_ofReal, Complex.ofReal_re]
  exact ⟨log_sub_inv_le_digamma hx0, digamma_le_log hx0⟩
```
(Supplement's Binet argument is not needed: TauCeti's bound holds for all `x > 0`.)
### M18 `abs_log_div_le` [S]: `Real.log_le_sub_one_of_pos` applied to `X/Y` and `Y/X`
(`Real.log_div`, `Real.log_inv`), then `min_le_left/right` and `div_le_div_of_nonneg_left`.
### M19 `abs_digamma_sub_digamma_le` [S] (dep M15, M16, M18): `ψX - ψY ≤ log(X/Y) + 1/Y`,
`≥ log(X/Y) - 1/X`; so `|ψX - ψY| ≤ |log(X/Y)| + 1/min X Y ≤ (|X-Y| + 1)/min X Y`
(`abs_le`, `one_div_le_one_div_of_le`, `min_le_left`).
### M20 `abs_psiCombo_le` [H] (dep M19): regroup as `(ψ(A+n) - ψ(1+n)) + (ψ(B+n) - ψ(D+n))`,
`abs_add`, M19 twice; `|(A+n) - (1+n)| = |A-1|` by `ring_nf`.
### M21 `PhiPsi_nonneg` [H]: `positivity` after showing `min … > 0` (`lt_min`).
### M22 `PhiPsi_antitone` [H]: `antitone_nat_of_succ_le`; `gcongr` (`min` monotone:
`min_le_min`).
### M23 `tail_weighted_le` [S]: summability of the `s`-tail by comparison with `Φ 0 · |t| r^n`;
`tsum_mul_left`, `Summable.tsum_le_tsum` with termwise `|s m| r^m ≤ Φ(n₀+1) |t m| r^m` for
`m ≥ n₀+1` (antitone).
### M24 `norm_one_sub_mul_le_one` [H]: `1 - κt = (1-t)·1 + t·(1-κ)`; `norm_add_le`, `norm_mul`,
`(1-t) + t‖1-κ‖ ≤ 1`.
### M25 `norm_Gfun_le_one` [S] (dep J1, J2, M24): unfold `Gfun`, `eulerIntegral_def`;
prefactor `(Γ(1/2)Γ(1/2))⁻¹` has norm `π⁻¹`. `intervalIntegral.norm_integral_le_integral_norm`,
then pointwise for `t ∈ (0,1)`: `‖(t:ℂ)^(1/2-1)‖ = t^(-1/2)` (`Complex.norm_cpow_eq_rpow_re_of_pos`),
same for `1-t`, `‖(1-κt)^(γ+1+j)‖ = ‖1-κt‖^(γ+1+j) ≤ 1` (`Complex.norm_cpow_real` after
rewriting `-(-(γ+1+j)) = ((γ+1+j : ℝ) : ℂ)`; `Real.rpow_le_one`). Integrate (J1, J2).
### M26 `mul_exp_neg_le` [H]: `Real.add_one_le_exp (s - 1)` gives `s ≤ exp(s-1)`; multiply by
`exp(-s)` (`Real.exp_add`, `Real.exp_neg`). Handle `s < 0` trivially (LHS ≤ 0 < RHS).
### M27 `rpow_mul_abs_log_le_Lstar` [S] (dep M26)
Substitute `s = -m log y ≥ 0` (`y < 1`): `y^m = exp(-s)` (`Real.rpow_def_of_pos`),
`|log y| = s/m`. Value `= s e^{-s}/m`. Case `w ≤ e^{-1/m}`: `y ≤ w` ⇒ `s_y ≥ s_w ≥ 1`, and
`s e^{-s}` is antitone on `[1,∞)` (derivative `(1-s)e^{-s} ≤ 0`; `antitoneOn_of_deriv_nonpos`
on `Set.Ici 1`, convex). Else: M26 gives `≤ e^{-1}/m = 1/(e m)`.
### M28 `exists_eq_Lstar` [S] (dep M27): `split_ifs`; `y = w` or `y = exp(-1/m)` (in `(0,w)`),
compute `exp(-1/m)^m = exp(-1)` (`Real.exp_mul`/`← Real.rpow_natCast`… `Real.rpow_def_of_pos`),
`|log(exp(-1/m))| = 1/m`.
### M29 `norm_log_le_Lambda` [S]
`‖log y‖ ≤ |(log y).re| + |(log y).im|` (`Complex.norm_le_abs_re_add_abs_im`), `re = Real.log ‖y‖`,
`im = arg y`, `|arg y| < π/2` (`Complex.abs_arg_lt_pi_div_two_iff`, `Re y > 0`).
`ylo ≤ Re y ≤ ‖y‖ ≤ ry` (`Complex.re_le_norm`), so `log ylo ≤ log‖y‖ ≤ log ry`
(`Real.log_le_log`) and `|log ‖y‖| ≤ max |log ylo| |log ry|` (`abs_le_max_abs_abs`).

---

## 4. `CertifiedPieces.lean`: Lemma 5 and Theorem 1

### C1 `norm_taylorCoeff_le` [H]
`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ hf hM` gives
`‖iteratedDeriv n f 0‖ ≤ n! M / ρ^n`; `taylorCoeff` norm `= (n!)⁻¹ ‖…‖` (`norm_mul`, `norm_inv`,
`Complex.norm_natCast`); `field_simp`.
### C2 `hasSum_taylorCoeff` [H] — verified proof:
```lean
  have := Complex.hasSum_taylorSeries_on_ball hf (by simpa using hu)
  simpa [taylorCoeff, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using this
```
### C3 `cauchy_truncation` [S] (dep C1, C2)
`ρ > 0` (`hw0`, `hwρ`). `f u = ∑' f_n u^n` (C2 with `‖u‖ ≤ w < ρ`,
`hf.differentiableOn` gives `DifferentiableOn` on the ball). Split
`∑' = ∑_{n ≤ NB} + ∑'_{i} f_{NB+1+i} u^{NB+1+i}` (`HasSum.sum_add_tsum_nat_add` /
`Summable.sum_add_tsum_nat_add`). For `n ≤ NB` replace `f_n = f̃_n + e_n` (`Finset.sum_congr`),
split `range (NB+1) = range (N+1) ∪ Ioc N NB` (`Finset.range_eq_Ico`, `Finset.sum_Ioc_consecutive`
or `Finset.sum_range_add_sum_Ico`). Bounds: `‖∑ e_n u^n‖ ≤ ∑ ‖e_n‖ w^n ≤ η'`,
`‖∑_{Ioc} f̃_n u^n‖ ≤ ∑ ‖f̃_n‖ w^n`, tail `≤ ∑ M ρ^{-n} w^n = M (w/ρ)^{NB+1}/(1-w/ρ)`
(C1, `div_pow`, `tsum_geometric_of_lt_one`, `tsum_mul_left`). Combine with `norm_add₃_le`.
### C4 `sum_norm_taylorCoeff_le` [H] (dep C1): termwise `‖e_n‖ w^n ≤ η (w/ρ)^n`;
`∑_{n ≤ NB} η q^n ≤ η/(1-q)` (`sum_le_tsum` + `tsum_geometric_of_lt_one`, or
`geom_sum_eq` and drop the negative term). `η ≥ 0` from any sphere point (e.g. `u = ρ`).
### C5 `analyticPiece_bound` [H] (dep C3): `rw [hg, ← Complex.sub_re]`,
`(Complex.abs_re_le_norm _).trans (cauchy_truncation … (u := (u:ℂ)) (by simpa using hu))`.
### C6 `firstContactShape_bound` [H] (dep C3): factor `k^m`, `abs_mul`, `|k^m| = k^m ≤ w^m`
(`Real.rpow_le_rpow`), and C3 with `e = 0`, `η' = 0` (`hsplit` from `hcoef` with `add_zero`).
`mul_le_mul` needs `0 ≤ cauchyBound …` — get it as `(abs_nonneg _).trans` of C5's conclusion.
### C7 `secondContactShape_bound` [S] (dep C3, M27)
Difference `= (Re R - Re pR) + u^m log u (Re SL - Re pL) + u^m (Re SC - Re pC)` (`ring`);
`abs_add` twice; `|u^m log u| ≤ Lstar m w` (M27, `abs_mul`, `|u^m| = u^m`), `u^m ≤ w^m`.
### C8 `norm_prefactor_sum_le` [H]: `norm_mul`, `norm_sum_le`, `Finset.sum_le_sum` with
`norm_mul`, `mul_le_mul (hc j) (hF j) (norm_nonneg _) (hC0 j)`; `Pbar ≥ 0` from `hP`.
### C9 `differentiableAt_Hfun` [S]: `Complex.analyticOnNhd_eulerIntegral` composed with
`fun k => ((1/2 : ℂ), k)` (`AnalyticAt.comp`, `analyticAt_const.prod analyticAt_id`), times a
constant. `0 < (1/2).re < (γ+5/2+j).re`.
### C10 `differentiableAt_Gfun` [S]: same with `b = 1/2`, `c = 1`.
### C11 `RfirstC_ofReal` [S] (dep A9, A12, A13, J5, A37)
`k = 0`: both sides zero (`Real.zero_rpow`, `xVar = 0`). `k > 0`: `PiLimb` with
`x = 4pzk` (A13): `x^{γ+1} √k = (4pz)^{γ+1} k^{γ+3/2}` (`Real.mul_rpow`, `Real.sqrt_eq_rpow`,
`← Real.rpow_add`, `γ+1+1/2 = γ+3/2`). Rewrite `zLimb p k`, `xLimb p k`, `zetaC`, `Hfun` to real
casts (A9, A37, J5 with `kVar = k` from A12), `Complex.ofReal_re` after `push_cast`.
### C12 `PlimbTruncC_ofReal` [S]: like C11 without the `k^{γ+3/2}` extraction.
### C13 `PintTruncC_ofReal` [S] (dep A21, A24, J6): `xInt p κ = xVar` by A24, `Gfun_ofReal`.
### C14 `norm_RfirstC_le` [H] (dep C8, M9, A39): `norm_neg`, `norm_div`, then C8 with
`Pbar = (4pZ)^{γ+1}/(2(γ+1))`, `C = Cbound`, `Fbar j = Hhat γ j ρ` (M9 with `‖k‖ = ρ < 1`).
`‖2(γ+1)‖ = 2(γ+1)` (`Complex.norm_real`-style; `γ+1 > 0`).
### C15 `norm_PlimbTruncC_le` [H] (dep C8, M9, M11, A39): as C14, `Hhat ‖k‖ ≤ Hhat K₁` (M11).
`X ≥ 0` from `hx`. `PiStar` unfold.
### C16 `norm_PlimbTruncC_sub_le` [H] (dep C8, M10, M12): `PlimbTruncC - PlimbTruncCt =
pref * ∑ c_j (H_j - H̃_j)` (`unfold; rw [← mul_sub, ← Finset.sum_sub_distrib]; ring_nf`), then C8.
### C17 `norm_PintTruncC_le` [H] (dep C8, M25): `Fbar j = π`, then `∑ C_j π = π ∑ C_j`
(`Finset.mul_sum`), rearrange `ring`.
### C18 `ConnectionSplit.norm_sub_trunc_le` [S]
`F(1-y) - trunc = (A - Ã) + y^μ((B_l - B̃_l) log y + (B_c - B̃_c))` (`S.eq`, `ring`).
`‖serEval a y - serTrunc a n₀ y‖ = ‖∑' i, a(n₀+1+i) y^(n₀+1+i)‖ ≤ serTail a n₀ r`
(summability at `‖y‖ ≤ r` by comparison with `S.summable_a`; `Summable.sum_add_tsum_nat_add`;
`norm_tsum_le_tsum_norm`; `pow_le_pow_left`). `‖y^μ‖ = ‖y‖^μ ≤ r^μ` (`Complex.norm_cpow_real`,
`Real.rpow_le_rpow`). Note: helper lemma for the tail could be stated once and reused (allowed:
add private lemmas in the same file).
### C19 `ConnectionSplit.norm_serEval_le` [H]: `norm_tsum_le_tsum_norm` + termwise comparison
(`Summable.tsum_le_tsum`).
### C20 `ConnectionSplit.diffContOnCl_serEval` [O]
Power series `∑ a_n y^n` with `∑ |a_n| r^n < ∞`: build `FormalMultilinearSeries.ofScalars ℂ`
(coefficients `(a n : ℂ)`), radius `≥ r` (`FormalMultilinearSeries.le_radius_of_summable_norm`),
`HasFPowerSeriesOnBall` ⇒ differentiable on `ball 0 r`. Continuity on `closedBall 0 r`:
`continuousOn_tsum` (Weierstrass M-test) with bounds `|a_n| r^n`. `closure (ball 0 r) ⊆ closedBall`.
Case `r ≤ 0`: `ball = ∅`.
### C21 `sum_eq_split` [S] (dep C17 structure): per `j`, `S j |>.eq u hu hre`, rewrite
`u^((m + j : ℝ) : ℂ) = u^(m:ℂ) * u^j` (`push_cast`, `Complex.cpow_add _ _ (u ≠ 0)`,
`Complex.cpow_natCast`), then `Finset.mul_sum`, `Finset.sum_add_distrib`, `ring`.
`u ≠ 0` from `0 < u.re`.
### C22 `norm_split_le` [S] (dep C8, C19): three applications of C8 with
`F j = serEval … u` (bounded by `serHat … ρ` using C19 at radius `ρ`: summability at `ρ` from
summability at `r ≥ ρ` by comparison) and `‖u^j‖ = ρ^j`.
### C23 `contact_total` [H] — verified: `(abs_sub_le P PJ Phat).trans (add_le_add hj hn)`.
### C24 `thm_contact_first` [H] (dep J28, A11, A12, C6, C23)
`rw [hrep]`; `contact_total` with `PJ = PlimbTrunc …`. First part: `jRem_limb` with
`hz1 := zLimbReal_le_one_add …`, `hk := by rw [kVar_zLimbReal …]; exact hkbar`.
Second part: `firstContactShape_bound (g := fun k => PlimbTrunc γ (zLimbReal p k) p J)` and `hRk`.
`p < 1` from `p < 1/2`.
### C25 `thm_contact_middleK` [H] (dep J28, A11, A12, C5, C23): same pattern with C5.
### C26 `thm_contact_middleKappa` [H] (dep J29, A23, A24, C5, C23): `jRem_int` with
`hz1 := (zIntReal_lt_one_add …).le`, `hκ1 := by rw [kappaVar_zIntReal …]; exact hκ1`.
### C27 `thm_contact_secondExt` [H] (dep J28, A11, A12, C7, C23): `kbar = 1`,
`k = 1 - y ∈ [0, 1]` from `0 < y ≤ w < 1`.
### C28 `thm_contact_secondInt` [H] (dep J29, A23, A24, C7, C23): `κ = 1 - y ∈ (0,1)`.
### C29 `thm_contact_flux` [S]
`unfold transitFlux`; difference `= -(F⋆)⁻¹ ∑ c_i (P_i - P̂_i)` (`ring_nf`, `Finset.mul_sum`,
`← Finset.sum_sub_distrib`). `abs_mul`, `|F⋆⁻¹| = F⋆⁻¹`, `Finset.abs_sum_le_sum_abs`,
`|c_i (P_i - P̂_i)| ≤ |c_i| E_i` (`abs_mul`, `mul_le_mul_of_nonneg_left`).
Finally `F⋆⁻¹ * X = X / (2π ∑ …)` by `unfold unoccultedFlux; ring` (`div_eq_inv_mul`).

---

## 5. How Theorem 1 is assembled (for reviewers)

For a piece with variable `u` and `|u| ≤ w < ρ < ρ₂`, `ρ₂` satisfying Lemma 2:
1. Lemma 2 (A30/A31/A33, A32) gives analytic branches `B4pz`, `Bx`, `Bs` on `ball c ρ₂`; complex
   `P_{γ,J}` is `RfirstC`, `PlimbTruncC`, or `PintTruncC` (C11–C13 show real agreement).
   Analyticity of the Gauss factors: C9, C10 (arguments stay in the unit disk / cut plane).
2. Lemma 3 (A36) + crude bounds (A14, A26, A15, A27) give `Z`, `X` on `|u| = ρ`, hence `C_j` (A39).
3. Majorants `M`: C14 (first contact), C15 (middle `k`), C17 (middle `κ`), C22 with
   `Π† = Π* √(1+ρ)` / `Π*` (second contact). Re-centring `η`: C16 (middle `k`), C18 + M29 + C8
   (middle `κ`, Eq. `eq:Eneta`), and `η' = η/(1-w/ρ)` by C4.
4. Hypergeometric majorant sums are evaluated with M14 (Lemma 4(a)) and, for odd `α`, M20–M23
   (`Φ(n)`, Lemma 4(b)).
5. Lemma 5 (C3) via the shape theorems C5–C7 bounds `|P_{γ,J} - P̂|`; Lemma 1 (J28/J29) bounds
   `|P_γ - P_{γ,J}|`; C24–C28 combine them per family; C29 gives the flux bound.

The shape theorems (C24–C28) deliberately take the analytic function, its bound `M` and its Taylor
coefficients as hypotheses, so that numerical certificates (Track 6 or a Python→Lean
certificate) can instantiate them; the "existence" side is steps 1–4 above.

## 6. Known gaps / decisions to revisit

* Lemma 4(b) is proved for all `x > 0` (stronger than `x ≥ 1/6`); no Binet formula needed.
* Lemma 4(c) does not need `κ ∉ [1, ∞)`: `0^s = 0` for `s > 0` keeps `‖·‖ ≤ 1`. The hypothesis
  matters only for analyticity (C10, `1 - κ ∈ slitPlane`).
* `exists_log_branch` (A28) is the only [O] item in geometry; if it stalls, the alternative is to
  require `f` to map the disk into `slitPlane` (true for `4pz` on all practical pieces with
  `p < 1/2`, but not proved in the supplement) and use the principal power directly.
* `ConnectionSplit` must be instantiated by Track 4 for `𝓕_j = H_j` (exterior, argument `k = 1 - y`)
  and `𝓕_j = π G_j` (interior, `κ = 1 - y'`), with `μ = m + j`. For non-integer `m`, `bl = 0`.
  The bridge file goes in `Pizzetti/Contact/Bridge.lean` (not yet created) and imports Track 4.
