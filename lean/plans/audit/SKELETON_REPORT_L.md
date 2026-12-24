# Group L skeleton report (items 7, 8, 10, 12, 14), 2026-12-24

Scratch scripts for all numerical checks: `/tmp/claude-1000/pizlean/archL/` (`item7ab.py`, `item7c*.py`,
`item8.py`, `seg3.py`, `ma2.py`, `item10.py`, `item12.py`, `item14.py`).

## Item 7: code ↔ Lean bridges for the interior series (`Series.lean`)

- **7a** paper/code: `bound(z,p,g,M) = w^g |β_{M+1}| e^{M+1} Σ_l G(λ/2)^l(1-λ)^{M+1-l}/(1-e)`, `λ = 2z/(2z+p)`
  (`_series.py:86-124`, Horner branch for `q > 1e-3`, direct branch otherwise; `series.jl:83-100` direct).
  Lean: `codeBound` transcribes both branches, the `bm == 0` early return and the `1e300` sentinel;
  `codeBound_eq_B_M`: equal to `B_M α z p M` for `g = α/2`, all real `α`, all `M`, on `z ≥ 0, p > 0, z+p < 1`.
  Exact identity (`e^m (λ/2)^l (1-λ)^{m-l} = v^m z^l p^{2m-l}`), no weakening.
- **7b** `codeTable` transcribes the triple loop of `table`/`series_table` (`_series.py:50-65`,
  `series.jl:46-62`) as a sum of contributions to cell `(j,q)`; `codeTable_eq_Acoeff` for all `j, q` (cells
  outside `0..M` are zero on both sides). Checked with exact rationals for `g ∈ {1/2, 3/4, 5, -1/3, 13/2}`,
  `M ∈ {0,1,3,5,11}`: all cells equal. The `bm == 0: continue` guard is omitted (only skips zeros).
- **7c** The proof of Theorem 2 needs `|β_m| ≤ |β_{M+1}|` for `m ≥ M+1`, which holds iff `α/2 ≤ 2M+3`
  (ratio `|m - α/2|/(m+1) ≤ 1` at `m = M+1`); the sign condition is not needed for the bound (triangle
  inequality), only for the sign statement. Frozen: `abs_S_M_sub_D_alpha_le_ext` (`0 ≤ α`, `α/2 ≤ 2M+3`,
  `M` odd) — strictly stronger than the paper's Theorem 2 range (`M+1 > α/2`, `α` not even). Counterexample
  frozen (`B_M_lt_abs_S_M_sub_D_alpha_counterexample`): `M=1, α=24, z=79/80, p=1/100`, ratio 1.0925, so some
  range hypothesis is necessary.
  **Exact true range (numerical)**: the worst case is the small-`p` limit near `z → 1-p`, where the ratio
  `|S_M - D|/B_M` reduces to a function of `g = α/2, M, e`; bisection gives the threshold
  `g*(M) = 11.10 (M=1), 16.05 (3), 20.85 (5), 25.56 (7), 30.20 (9), 34.79 (11), 39.34 (13)`; full `(z,p)`
  grid scans agree (M=1 fails at g=12, M=3 at g=18). So the bound holds for `g ≤ 2M+3` (proved) and
  numerically up to `g*(M)`; it fails beyond. **Code finding**: `_series.bound` with `M = 11` is unguarded
  for `g ≥ 12`; it is rigorous for `g ≤ 25` (`α ≤ 50`), numerically valid up to `α ≈ 69.6`, and wrong
  beyond (irrelevant for real limb-darkening laws, but the docstring's "MM + 1 > g" is not checked).

## Item 8: elementary closed forms (`Lens.lean`, `LimbP2.lean`, `MandelAgol.lean`)

- `P_0` (paper line 182, lens area): `P_alpha_zero_limb` (`|1-p| < z < 1+p`, includes `z ≤ p` and `p > 1`)
  and `P_alpha_zero_eq_pi_maLambdaE` (`P_0 = π λ^e`, all four Mandel–Agol cases, `z ≥ 0`, `p > 0`; edge cases
  `z = 1±p`, `z = p-1` checked by hand). `codeLex_eq_maLambdaE`: code's factored form equals `λ^e`.
- `P_2` (paper line 182 "algebraic"): `P_alpha_two_limb`: `P_2 = π(λ^e - η₁)`, `P_alpha_two_interior`:
  `π(p² - η₂)`; `codeEdx_eq_maEta1`. Note the code's `edx` is `∫ r² dA / π` over the occulted region (not
  `P_2/π`), consistent with the code's flux formula `F = 1 - (c1 lex + c2 ldx + u2 edx) Ω`.
- Numerics: lens area, `P_2` and `λ₁`/`η₁` against 2-D quadrature at 8 limb points (incl. `z < p`, `p > 1`)
  agree to quadrature accuracy (1e-6, kinked integrand); the segment decomposition (radical line) reproduces
  `π λ^e` and `π(λ^e - η₁)` to 1e-15 at 5 limb points.
- Mandel–Agol relation (paper lines 186–188): frozen for the paper's `D₁` (interior): Case III `p < z`,
  `z+p < 1`: `p²D₁ = λ₂`; Case IX `0 < z < p`: `λ₂ + 2/3`; Case X `z = 0`: `λ₆ + 2/3`; combined
  `sq_mul_D_alpha_one_eq_maLambda` with `Θ(p-z)` (`z ≠ p`). `λ₂` transcribed from Mandel & Agol (2002) Sect. 4
  with Gradshteyn–Ryzhik `Π(n,k) = ∫ dθ/((1 - n sin²θ)√(1-k² sin²θ))` (modulus `k`; mpmath `ellippi(n, k²)`).
  Numerics: `P₁/π = λ₂ + (2/3)Θ(p-z)` to ≤ 2e-26 at 5 interior points (both sides of `z = p`). The three
  intermediate frozen lemmas (substitution, `∫Δ³`, `∫Δ³/(1-n sin²)`) were checked to 1e-26.
  **Left out**: `z = p` (Case V, `λ₄`, a limit) and `z = 1-p` (Case IV, `λ₅`); the limb `λ₁` (the paper's
  relation is stated for `D₁`, an interior quantity; numerically `P₁/π = λ₁ + (2/3)Θ` holds on the limb too,
  so a limb package could be added later). The code's `ldx` (Bulirsch `cel`, Agol et al. 2020) is not
  bridged to `λ_d` (transcribing the iterative `cel` loop is out of scope).
- Paper's statement "Exact module needs α > 0" is why these are new: `P_alpha 0` is not covered by
  `Pizzetti.Exact` (its `muPow` trick needs `0^{α/2} = 0`).

## Item 10: interior band (`BandIdentity.lean`, `BandRule.lean`)

- Identity: `P_alpha_eq_K_bartky_band` (`0 < α`, `0 < p < z`, `z+p < 1`): `P_α = Φ K_bartky α q y x` with
  Lean's truncated `K_bartky` (`y < 0`), and `tendsto_P_alpha_band`: `P_α = Φ lim_{δ→0+} Re 𝒦(y - iδ)` —
  exactly the paper's line 537 statement. Route through `P_alpha_eq_s_integral_interior` (the audit's
  suggestion) and `K_legendre` (Lean's `√(negative) = 0` truncates automatically). Numerics at 5 band points.
- Quadrature rule (as the code implements it): `codeBandP` transcribes `blocked_band` for one exponent
  (`_trap.py:283-318`, weights `_trap.py:224-254`). Frozen chain: node-term identity (`b^{-(g+2)} cosh s` =
  `cosh^{-(α+3)}`, principal branches), conjugate symmetry `F(-t+iγ) = conj F(t+iγ)`, contour identity
  `∫_ℝ F(t+iγ)dt = 2K - 2πQ[θ₀<γ]` (checked numerically in both cases `θ₀ ≶ γ`, 1e-14), trapezoid error on
  the shifted strip (existential constant, height `s` with `|θ₀-γ| < s < min(γ, π/2-γ)`), final bound
  `|codeBandP - P_α| ≤ C(1/(e^{2πs/h}-1) + tail + e₂/(1-e₂))`. Satisfiability example frozen
  (`z = 7/10, p = 1/5, γ = 4/5, s = 1/2`, `θ₀ = π/6`). Numerically the code value equals `P_α` to 1e-16.
- **Code finding (harmless)**: `blocked_band` subtracts a residue term for the pole `-iθ₀`
  (`e2 = exp(-2π(a+γ)/h)`), but that pole lies at `Im = -(θ₀+γ)`, beyond the branch line `Im = -γ` of the
  shifted integrand, so the residue theorem gives no such term. Its size is `O(e^{-2π(θ₀+γ)/h})`
  (≤ 4e-16 relative in the tests); the frozen bound includes it. Also the code's `e1/(1-e1)` formula is
  correct on both sides of the pole (`e1 > 1` when `θ₀ < γ` absorbs the residue crossed by the shift).
- Not covered: the interior-side Chebyshev interpolants and `K_reg/K_sing` usage (already in Decomposition.lean).

## Item 12: Green's line integral for `z ≤ p` (`Green.lean`)

- The radial field `u G(|u|)/|u|²` is smooth at the origin, so Eq. (`eq:ref`) holds unchanged for `z ≤ p`
  (`D_alpha_eq_rim_integral_of_le`, `0 ≤ z ≤ p`, `z+p ≤ 1`); the `s`- and `φ`-forms pick up `+2π/(α+2)`
  (`P_alpha_eq_phi_integral_of_lt` for all `0 < z < p` incl. limb and full coverage `z ≤ p-1`,
  `P_alpha_eq_s_integral_interior_of_lt`, `P_alpha_eq_s_integral_limb_of_lt`), from the winding-number flux
  `∫(p + z cos φ)/r² dφ = 2π/p` (`integral_rim_flux_eq_two_pi_div`, explicit primitive in the plan).
  Numerics at 6 points (interior, limb with `p ∈ {0.9, 1.3}`, full coverage) agree with 2-D quadrature.
- `z = 0` is excluded from the φ/s-forms (`phiLo` divides by `z`), included in Eq. (`eq:ref`).

## Item 14: explicit Bartky constant (`BartkyExplicit.lean`, partial result)

- Derived and frozen an explicit `L¹` bound on the lines `Im β = ±a'` beyond the poles:
  `bartkyLineConst = 2^{α+4}/(α+3) (cos a')^{-(α+4)} (1 + Q₀(2 + cos²a'/(x₁ - cos²a')))`, from three sharp
  pointwise inequalities (`|1+u sinh²| ≥ cos²a'`, `|cosh² - x| ≥ x - cos²a'` for `x ∈ [0,1]`,
  `|cosh| ≥ cos a' cosh t`; all checked, minimum ratio 1.0). Numerically `∫|F|/C ≤ 0.39`.
  `bartky_trapezoid_error_explicit` = the existing theorem with this `C`.
- Code's finite rule: explicit tail `bartkyTailConst` (`N` nodes, weights `h/2, h, ...`) and the explicit
  error of `codeCrossP` (`blocked_cross`, one exponent) against `P_α` on a compact `x`-range.
- **Left out / open**: a bound uniform in `z` over the code's whole limb range (`x → 0` at first contact,
  poles → `Im β = π/2`): with this method the `P`-level constant grows like `x^{-1/2}`, so `C(H, α, p_max)`
  uniform up to first contact needs a different argument (e.g. scaling `P/k^ν`, or a line below the poles
  near first contact). The code's choice of `N` via `TAIL` is not formalised as such; the frozen tail bound
  covers any `N ≥ 1`.

## Errors found
- Paper/code statements checked: no error in the paper's formulas (Theorem 2 range, Eq. ref, Eq. J band form,
  MA relation, lens/`P_2` forms all confirmed numerically).
- Code: (i) `_series.bound` unguarded for `g ≥ M+1`; rigorous to `g ≤ 2M+3`, numerically to `g*(M)`
  (34.79 at `M = 11`), false beyond; (ii) spurious but negligible `e2` residue term in `blocked_band`.
- Own slip caught before freezing: `|cosh² - x| ≥ x - cos²a'` is false for `x > 1` (e.g. `x = 2`,
  `a' = π/6`); hypothesis `0 ≤ x ≤ 1` added.
