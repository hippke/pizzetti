# Formal Verification in Lean 4

This directory contains a Lean 4 formalisation (against Mathlib `v4.37.0-rc1` and [TauCeti](https://github.com/TauCetiProject/TauCeti)) of the analytical derivations, closed forms, derivatives, and error bounds in:

- Hippke, Agol & Heller, *"A fast elementary series to compute power-law limb-darkened transiting exoplanet light curves"* (Sects. 2–6 and Appendix B),
- the companion online supplement (`docs/proofs/supplement.pdf`),
- Hippke, Agol & Heller, *"Rapid computation of exoplanet transit posteriors by analytic marginalisation of limb darkening and importance sampling"* (Sects. 2–5, Appendices A, C, D: the analytic mathematics; benchmarks are empirical), and
- the formulas of the `pizzetti` code that these results are applied to (series bound and coefficient tables, proven-mode majorants and circle maxima, closed-form limb terms, the fixed-node limb rules).

Not formalised: the differential-Galois non-integrability remark invoking Kimura's theorem (Sect. 3.3 of the first paper), floating-point rounding (all statements are over the reals), the generation of the contact-series coefficients by power-series arithmetic, the Genz sequential-conditioning identity, and a Bartky trapezoid constant that is uniform up to first contact (an explicit constant is proved on every compact range of the limb). The audit that selected the second round of modules, and their design notes, are in `plans/audit/`.

## Verification summary

- **53 Lean modules**, **37,904 lines**
- **1,125 declarations (815 theorems)** audited via `Lean.collectAxioms`
- **0 `sorry`s, 0 custom axioms, 0 `native_decide`** — every theorem depends solely on Lean's three standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Module layout

| Directory | Contents | Paper / Supplement Reference |
|---|---|---|
| `Pizzetti/Defs.lean` | Canonical geometry, transit flux, interior, and limb definitions | Sect. 2.1, 5.1, 6.2 |
| `Pizzetti/Interior/` | Polar coordinate bridge, Lemma 1 (disk moments), Theorem 1 (interior series), polynomial form $S_M$ & $S_3$, quadratic law, Theorem 2 (truncation bound $B_M$ & monotonicity), Corollary 1 (cut-off $z_c$) | Sects. 2.1–2.2, 5.1–5.3, App. B |
| `Pizzetti/MeanValue/` | Regrouping by $p^{2n}$ ($T_n$), Laplacian recurrence $\Delta(1-r^2)^\theta$, $O(p^8)$ expansion, Supplement Prop. 1 (mean-value remainder), Supplement Prop. 2 (Abel bound & internally-tangent disk mean), plus unconditional bridge to `Interior` | Sect. 5.4, Supplement Sect. S1 |
| `Pizzetti/Exact/` | 1D rim & algebraic line integrals, Appell $F_1$ Euler integral & closed forms, single-index $j$-series, exact partial derivatives $\partial P_\alpha/\partial(p,z,\alpha)$ and $\partial F/\partial\cdot$ | Sects. 2.3, 3.1–3.2 |
| `Pizzetti/Limb/` | Gauss ${}_2F_1$ connection formulas at $z=1$ (DLMF 15.8.4 & logarithmic 15.8.10) & Euler transformation (DLMF 15.8.1), strip-analytic trapezoid rule with simple-pole corrections, Bartky substitution & uniform error bound, $\mathcal{K}_{\rm reg}/\mathcal{K}_{\rm sing}$ decomposition, plus bridge to `Exact` | Sects. 6.1–6.2 |
| `Pizzetti/Contact/` | Supplement Theorem 1 & Lemmas 1–5 (all five certified contact piece families & combined flux bound), plus unconditional bridges to `Exact` and `Limb` | Sect. 6.3, Supplement Sects. S2–S4 |
| `Pizzetti/Fit/` | Fit paper: Bernstein cone (physical ⟺ `0 ≤ c₀ ≤ c₁ ≤ c₂`, endpoint criterion, square-root and log laws, degree-N inner cone with degree elevation), basis light curves in terms of `P_α`, positive-definite Gaussian integral and completing the square, Eq. (marg) with its exact constant, orthant form and θ coordinates (`log 6`), Kipping-prior equivalence (`w = f₀/c₂³`, evidence, constant `2(2π)^{3/2}`, Kish efficiency 90/107), ray integral (Eq. ray), T₁₄ and grazing-strata Jacobians, importance-sampling identities | Fit paper Sects. 3–5, Apps. A, C, D |
| `Pizzetti/Cert/` | The code's digamma bound and majorants (`_proven.py`), DLMF 15.8.4 for every first parameter and 15.8.10 on half-planes (analytic continuation), connection splits of the interior functions `π G_j` with the code's coefficients, Supplement Theorem 1 end to end for all five piece families from the code's checks and circle maxima | Supplement Sects. S2–S4; `_proven.py`, `proven.jl` |
| `Pizzetti/Ext/` | Code ⟷ Lean bridges (code `B_M` form and coefficient table = `Acoeff`), Theorem 2 extended to `α/2 ≤ 2M + 3` (with a counterexample beyond), lens area `P₀` and limb `P₂` (code `lex`, `edx`), Mandel–Agol `p²D₁ = λ_d + ⅔Θ(p − z)`, Green line integral for `z ≤ p`, interior-band identity and the shifted-contour rule with residues, explicit Bartky trapezoid constant on compact ranges and the code's crossing rule | Sects. 2.2–2.3, 5.3, 6.1–6.2 |
| `plans/` | Blueprint documents outlining the module decompositions and proof strategies; `plans/audit/`: the 2026-12-24 audit and the designs of `Fit/`, `Cert/`, `Ext/` | — |

## Building and auditing

```bash
cd lean
lake exe cache get   # fetch prebuilt Mathlib oleans
lake build
lake env lean scripts/audit_axioms.lean
```
