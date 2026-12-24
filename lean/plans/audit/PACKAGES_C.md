# Group C packages (namespace `Pizzetti.Cert`, directory `Pizzetti/Cert/`)

Shared definitions: `Pizzetti/Cert/Defs.lean` (frozen, 0 sorry, compiles; `check_pkg` PASS).
All package files compile with only `declaration uses 'sorry'` warnings; frozen copies are in
`/astro/pizzetti/lean_audit/skeleton/Pizzetti/Cert/`.

Dependencies on other new files are only through imports; sorried `.olean`s are fine, so all
eight packages can start at once (build a dependency first with
`lb.sh lake build Pizzetti.Cert.<Dep>`).

| file | items | sorries | difficulty | depends on | first model | brief for the worker |
|---|---|---|---|---|---|---|
| `CodePhi.lean` | 1, 5 | 15 | medium | Defs | haiku | Prove the code's digamma bound `codePhi` (`_phi`), its monotonicity, `codePhi ≤ PhiPsi`, the `_psi_abs` bound, and the `_gauss_maj` / `table_maj` slot-3 majorant theorems from `Pizzetti.Contact` (`digamma_le_log`, `abs_log_div_le`, `tail_le_geometric`, `abs_succ_le_rbar`). The tsum-splitting at `nstop` is the only fiddly part. |
| `RegConn.lean` | 4 | 4 | hard | Defs | sonnet | DLMF 15.8.4 for every first parameter `a`: regularize by `Γ(c)` (`Complex.regularizedGaussHGFun`, TauCeti joint analyticity), prove both sides entire in `a`, equal for `Re a > 0` (existing `ordinaryHypergeometric_one_sub_eq_connection`), conclude by the identity theorem; then the un-regularized corollary. |
| `RegConnLog.lean` | 4 | 4 | hard (first lemma possibly research-level) | Defs | sonnet | DLMF 15.8.10 on the half-plane `-M < Re a`: holomorphy in `a` of `connLogSeries` (locally uniform bounds incl. digamma; copy the private helpers of `Limb/Connection.lean:313, 1442, 1489`), regularized identity for `Re a > 0` from the existing theorem, identity theorem on the convex half-plane, un-regularized corollary. |
| `GSplit.lean` | 4 | 12 (2 are `def`s) | hard | Defs, CodePhi, RegConn, RegConnLog | sonnet | Specialize RegConn/RegConnLog to `π G_j` (`a = -(γ+1+j)`, `b = 1/2`, `c = 1`), match the code's coefficients `GsplitA/B`, `GnatA/B/C` (cast work as in `Contact/Bridge.lean`), prove summability, extend lens → half-disk (copy `Hfun_eq_of_lens_gen`), build the two `ConnectionSplit` instances with definitional coefficient fields. |
| `CodeGeom.lean` | 5 | 19 | medium (two lemmas medium-hard: `taylorCoeff_eq_ofReal_taylorR`, `sqrt_one_sub_le_re_cpow_half`) | Defs | haiku | The code's `_crude` checks imply Lemma 2 and the crude bounds; `elem_max` = Lemma 3 for `z`, `x` (wrap `norm_le_samples_add`); real vs complex Taylor coefficients; `_tail` = `cauchyBound`; maximum-modulus combination; monotonicity of `z(k)`, `z(κ)`. Mostly independent short lemmas. |
| `E2EFirst.lean` | 5 | 3 | hard (long assembly, ≈ 550 lines total) | Defs, CodeGeom | sonnet | Theorem 1 end to end for pieces A and MO: build the branches, the explicit complex functions `RfirstC`, `PlimbTruncC(t)`, discharge every hypothesis of `thm_contact_first` / `thm_contact_middleK` (analyticity, `M`, `η`, Taylor coefficients, `hrep`) and rewrite to the code's `jbound`, `_tail`. Follow the step lists in the docstrings. |
| `E2ESecondExt.lean` | 5 | 2 | hard (≈ 350 lines) | Defs, CodeGeom | sonnet | Theorem 1 end to end for piece B from any `ConnectionSplit` family of `H_j`: `splitR/L/C`, `norm_split_le`, `sum_eq_split`, `PlimbTruncC_ofReal`, `thm_contact_secondExt`; plus a short non-vacuity lemma from the Bridge instances. |
| `E2EInt.lean` | 4, 5 | 3 | hard (≈ 700 lines total) | Defs, CodeGeom | sonnet | Theorem 1 end to end for pieces C and MI from any `ConnectionSplit` family of `π G_j` (instances in GSplit): interior branch `exists_branch_xInt`, `norm_split_le` / `norm_PintTruncC_le`, truncated split and `norm_sub_trunc_le` (restrict the split to radius `r_y`), `thm_contact_secondInt` / `thm_contact_middleKappa`. Could be split by the coordinator into two workers (one theorem each) if the first attempt stalls. |

Total: 62 sorries (60 theorems, 2 data `def`s) in 8 packages.

Research-level candidates: `RegConnLog.differentiableOn_connLogSeries_left` (parameter
holomorphy of the digamma-weighted series; standard in principle, no Mathlib/TauCeti support).
Everything else is routine but long (E2E files) or cast-heavy (GSplit).
