# Formal Verification in Lean 4

This directory contains a complete Lean 4 formalisation (against Mathlib `v4.37.0-rc1` and [TauCeti](https://github.com/TauCetiProject/TauCeti)) of the analytical derivations, closed forms, derivatives, and error bounds in:

- Hippke, Agol & Heller, *"A fast elementary series to compute power-law limb-darkened transiting exoplanet light curves"* (`paper.tex`, Sects. 2–6 and Appendix B), and
- the companion online supplement (`docs/proofs/supplement.pdf`),

excluding only the differential-Galois non-integrability remark invoking Kimura's theorem (Sect. 3.3).

## Verification summary

- **25 Lean modules**, **21,958 lines** (**18,988 SLOC**)
- **715 declarations (537 theorems)** audited via `Lean.collectAxioms`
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
| `plans/` | Blueprint documents outlining the module decompositions and proof strategies | — |

## Building and auditing

```bash
cd lean
lake exe cache get   # fetch prebuilt Mathlib oleans
lake build
lake env lean scripts/audit_axioms.lean
```
