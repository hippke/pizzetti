# Group L packages (namespace `Pizzetti.Ext`, directory `Pizzetti/Ext/`)

Shared, frozen, sorry-free: `Pizzetti/Ext/Defs.lean` (code transcriptions, Mandel–Agol objects, elliptic
integrals, explicit constants; check_pkg PASS). Skeleton copies: `lean_audit/skeleton/Pizzetti/Ext/`.
All files compile with only `declaration uses 'sorry'` warnings. Total: 8 packages, 56 sorries.

| file | items | sorries | difficulty | depends on (new files) | first model | worker brief |
|---|---|---|---|---|---|---|
| `Series.lean` | 7a, 7b, 7c | 11 | medium | Defs | haiku | Prove the code's `bound` = `B_M`, the code's `table` = `Acoeff` (finite-sum reindexing), and Theorem 2 for `α/2 ≤ 2M+3` by the triangle inequality (copy `abs_S_M_sub_D_alpha_le`). The counterexample (`M=1, α=24`) is a pure `norm_num` evaluation after `D_alpha_eq_S_M_of_even`. |
| `Lens.lean` | 8 (`P_0`, code `lex`) | 8 | hard | Defs | sonnet | Area of the lens: split the occulted region at the radical line, prove the circular-segment area by `regionBetween` + FTC (arcsin primitive), assemble Mandel–Agol's `λ^e` in all four cases. `codeLex_eq_maLambdaE` and the interior case are easy warm-ups. |
| `LimbP2.lean` | 8 (`P_2`, code `edx`) | 5 | hard | Lens | sonnet | `∫‖u‖²` over a circular segment (Fubini + polynomial-times-sqrt primitive, closed form given), then `P_2 = P_0 - ∫‖u‖² = π(λ^e - η₁)` on the limb via `occultedRegion_split`. Interior case and `codeEdx_eq_maEta1` are easy. |
| `MandelAgol.lean` | 8 (`p²D₁ = λ_d + 2/3 Θ`) | 8 | research | Green | sonnet | Interior `s`-integral at `α=1` → Legendre form by `s = s₋ + 4zp sin²θ`, then the reductions `∫Δ³` (one integration-by-parts identity, given) and `∫Δ³/(1-n sin²)` (pure algebra) to K, E, Π; the final algebra to `maLambda2`. Cases `z>p`, `z<p` (+2/3 from Green), `z=0` (easy, polar). |
| `Green.lean` | 12 | 5 | hard | Defs | sonnet | For `0<z<p` redo the star-centred polar route of `P_alpha_eq_theta_integral` (each ray leaves the occulter once at `r₊`), the rim substitution, and the winding-number flux `2π/p` (explicit arctan primitive given): all algebraic forms gain `+2π/(α+2)`; Eq. (ref) for `0≤z≤p`. |
| `BandIdentity.lean` | 10 (identity) | 4 | medium | Defs | haiku | `P_α = Φ K_bartky(y<0)` in the band: the substitution `1-s = x cos²ϑ` on `[0, ϑ*]` (mimic `P1dLimb_eq_K_legendre`), Lean's `√(neg)=0` makes `K_legendre` the truncated integral, then `K_legendre_eq_K_bartky` and D9 (`tendsto_re_K_bartkyC_sub_I`) for the boundary-value form. |
| `BandRule.lean` | 10 (quadrature rule) | 7 | research | BandIdentity | sonnet | Shifted-contour rule: node-term identity, conjugate symmetry, contour shift across the branch cut and the pole (`∫F(t+iγ) = 2K - 2πQ[θ₀<γ]`, needs `δ→0+` dominated convergence), trapezoid error from `Trapezoid.lean` on the shifted strip, and the code's `blocked_band` bound. Easy parts first: `bartkyPoleHeight_example`, `band_hyp_example`, `codeBandTerm_eq`. |
| `BartkyExplicit.lean` | 14 (partial: explicit C on compact x-range + code tail) | 8 | hard | Defs | sonnet | Three sharp pointwise inequalities on the line `Im β = a'` (quadratics in `cosh 2t`), the explicit `L¹` bound `bartkyLineConst`, then re-run the proof of `bartky_trapezoid_error` with it; geometric tail of the finite code sum; assemble the explicit error of `blocked_cross` against `P_α`. |

Suggested order: Series, BandIdentity, Green, Lens, BartkyExplicit (independent) in parallel; then LimbP2 (after
Lens), MandelAgol (after Green), BandRule (after BandIdentity). Dependent packages may use the frozen sorried
statements of their dependencies (build with `lb.sh lake build Pizzetti.Ext.<Dep>`).
