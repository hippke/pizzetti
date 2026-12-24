# Group C skeleton report (items 1, 4, 5; certified contact chain)

Files: `/astro/pizzetti/lean/Pizzetti/Cert/{Defs,CodePhi,RegConn,RegConnLog,GSplit,CodeGeom,E2EFirst,E2ESecondExt,E2EInt}.lean`
(frozen copies in `skeleton/Pizzetti/Cert/`). Numerical scripts: `/tmp/claude-1000/pizlean/archC/`
(`chk1.py`, `chk4.py`, `chkdefs.py`, `chkcode.py`, `chkgeom.py`; mpmath, 40 digits).
Every file compiles (`lb.sh lake env lean`) with only `declaration uses 'sorry'` warnings;
`Defs.lean` passes `check_pkg.py`. All files set `autoImplicit false` (file-by-file `lake env
lean` does not read the lakefile's option).

## Item 1: the code's digamma bound `Φ` (`_proven.py:157`, `proven.jl:118`)

* Code: `ψ_n = -ψ(n+1) - ψ(n+mi+1) + ψ(a+n+mi) + ψ(b+n+mi)` (`_proven.py:60`, `_lens.py:150`),
  used in `table_maj` slot 3 (log case): explicit terms with `_psi_abs`, tail with `_phi(n+1)`.
* Lean (`CodePhi.lean`): `psiComb`, `codePhi`, `codePsiAbs` in Defs (literal transcriptions).
  `abs_psiComb_le_codePhi` and `abs_psiComb_le_codePsiAbs` for real `x` with all four digamma
  arguments positive (more general than the code: real `x`, any real `mi`); `codePhi_anti`
  (real `x`, the docstring claim "non-increasing"), `codePhi_antitone_nat`, and
  `codePhi_le_PhiPsi` (the code's bound is indeed tighter than the earlier round's `PhiPsi`).
  Code instances `..._fam0` (`a = b = 1/2`) and `..._fam1` (`a = 1/2 - M`, `b = 1/2`).
* Argument range question of AUDIT.md: yes, all digamma arguments are `≥ 1/2`
  (`n+1`, `n+M+1`, `n+M+1/2`, and `n+1/2` resp. `n+M+1/2` for `a+n+M`).
* The same file transcribes `_gauss_maj` (`gaussMajStop`) and the slot-3 branch of
  `table_maj` (`logMajStop`) as functions of the loop's stopping index and proves they bound
  `∑_{n ≥ nfrom} |t_n| ρ^n` (resp. with `|ψ_n|`) whenever the stop conditions hold.
* Numerics (`chk1.py`): `max |ψ_n|/Φ(n) = 0.70` over γ ∈ {±0.5, 1.5, 2.5}, j ≤ 5, n < 60, both
  families; 2000 random real `(x, mi, a, b)` with positive arguments: no violation; `Φ` monotone.

## Item 4: connection formula for `G_j` with negative first parameter

* Paper/supplement: step (iii) "the interior functions follow analogously"
  (supplement l. 161), l. 140, l. 296-298; paper l. 276. Code `_lens._connection` with
  `(a, b, c) = (-(g+1+j), 1/2, 1)`, scaled by `π`.
* Finding: the statement is true, but not "analogously": the existing Lean proofs
  (Mellin–Barnes contour) need `Re a > 0`. The skeleton proves it by analytic continuation in
  `a`, with `b` and the excess `ν` fixed, after regularizing by `Γ(c)`:
  * `RegConn.regGauss_one_sub_connection`: regularized DLMF 15.8.4 for all `a ∈ ℂ`
    (`Re b > 0`, `Re ν > 0`, `ν ∉ ℤ`), and `ordinaryHypergeometric_one_sub_eq_connection_general`
    in exactly the form of the Limb theorem without `0 < Re a` (plus `c ∉ -ℕ`).
  * `RegConnLog.regGauss_one_sub_connection_nat`: regularized DLMF 15.8.10 on `-M < Re a`
    (enough: `a = 1/2 - M`), and the un-regularized corollary in the Limb theorem's form.
  * `GSplit`: lens identities for `π G_j` with the code's coefficients (`GsplitA/B`,
    `GnatA/B/C` in Defs), summability, extension to the right half-disk, and the two
    `ConnectionSplit (fun κ => π * Gfun γ j κ) (γ+3/2+j) r` instances (same form as the `H_j`
    instances in `Contact/Bridge.lean`), with frozen theorems pinning their coefficient fields.
* Weaker/stronger: hypotheses `0 < γ` as for the `H_j` instances (the continuation itself
  works for `γ > -1`). For integer `γ` (`G_j` a polynomial) the singular constant is
  `π Γ(-ν)/(Γ(-(γ+1+j)) Γ(1/2)) = 0` by Lean's `Γ = 0` at poles, matching the code's `_gratio`.
* Numerics (`chk4.py`, `chkdefs.py`, `chkcode.py`): non-integer split for γ ∈ {0.3, 1, 0.25,
  2, 0.7}, j ∈ {0,1,3}: error < 1e-25; regularized 15.8.4 at complex negative `a`: < 1e-20;
  log split for γ ∈ {0.5, 1.5, -0.5}: < 1e-25; regularized 15.8.10 at `Re a ∈ (-M, 0]`: < 1e-20;
  the Lean definitions `GsplitA/B`, `GnatA/B/C` reproduce `π ₂F₁` to < 1e-25; the code's table
  `T[1, j, 1..3]` reproduces `π ₂F₁(-g-1-j, 1/2; 1; 1-y)` (truncation level).

## Item 5: Theorem 1 end to end, and the code lemmas

* Code lemmas (`Defs` + `CodeGeom`): `_crude` (limb: `crudeLimbDW/Z/X/Zlo`, interior:
  `crudeIntD/Remin/Z/X`) ⇒ Lemma 2 conditions and crude bounds (`crudeLimb_valid`,
  `crudeInt_valid`, `crudeIntRemin_le_reVBracket`, `sqrt_one_sub_le_re_cpow_half` for the
  code's `zlo` check); `elem_max` (`elemMax`, `samplePt`) = Lemma 3 (`elemMax_bound` and the
  four `z`/`x` instances); `_tail` = `codeTail` (= `cauchyBound` with `η' = 0`,
  `cauchyBound_ofReal`); `jbound` = `jboundLimb`/`jboundInt` (equal to `EjLimb`/`EjInt` at the
  code's endpoints); `_lstar` = existing `Lstar` (identical); `_gauss_maj`, `table_maj` slot 3
  in `CodePhi`.
* End-to-end theorems: `endToEnd_first`, `endToEnd_middleK` (`E2EFirst`), `endToEnd_secondExt`
  (`E2ESecondExt`), `endToEnd_secondInt`, `endToEnd_middleKappa` (`E2EInt`). Each says: for
  `0 < γ`, `0 < p < 1/2`, a disk passing the code's `_crude` test at radius `ρ₂`, sample maxima
  `SZ`, `SX` of `|z|`, `|x|` at the `K` points, and any upper bounds of the Gauss majorants
  (`Hb ≥ Ĥ_j`, `Ab ≥ Â_j`, …, the values the code's `table_maj` returns), the blocked flux
  `P_alpha (2γ)` at every point of the piece differs from the code's polynomial (Taylor
  polynomial of the explicit real function the code expands, `taylorR`) by at most the code's
  error expression for that piece: `jbound + _tail(...)` (+ `L*`, `w^m` weights at second
  contact, + `η/(1 - w/ρ)` on middle pieces), with `M`, `η` written exactly as in `far_M`.
* Weaker than the code's statement (left out, by design):
  * the code's coefficients are produced by power-series arithmetic; the theorems use the true
    Taylor coefficients (`iteratedDeriv`). Equality is item 16 (not recommended).
  * IEEE rounding, `SAFETY = 1+1e-6`, `WPAD`, the `1e-9` integer test of `m`.
  * per exponent: the code sums the regular parts over exponents and uses `ρ = min ρ_i`,
    `M = ∑ |c_i| M_i` (maximum principle). The generic step is frozen
    (`CodeGeom.norm_sum_le_of_le_on_spheres`) and the flux step exists
    (`Contact.thm_contact_flux`), but no frozen multi-exponent end-to-end theorem.
  * the second-contact theorems take the splitting family `S` as a parameter (instances:
    Bridge for `H_j`, GSplit for `π G_j`); `_best_far`'s choice of `ρ` and `elem_max`'s choice
    `ρ₂ = 1.25ρ` are free parameters (any admissible values work).
  * non-vacuity lemmas are frozen in each E2E file and in `CodeGeom.crude_typical`
    (`p = 0.1`: `dW = 0.0406`, `remin = 0.502`, `z(0.75) = 0.842 > p`).
* Numerics (`chkgeom.py`): `z(k)` decreasing, `z(κ)` increasing (p up to 0.99, κ up to 50),
  `z(0) = 1+p`, `z(k=1) = z(κ=1) = 1-p`, `z(κ=4p²) = p`; `Re √W ≥ √(1-d)` on 1e5 random points;
  the code's `remin` is the minimum of the bracket on 2e4 random cases.

## Errors or imprecisions found in paper or code (none affects a certified bound)

1. Supplement l. 296-298 / l. 161: "follow analogously" hides that the connection formula for
   `G_j` needs an analytic-continuation step (first parameter negative); the formula itself is
   correct (checked to 1e-25).
2. Supplement proof of Theorem 1 (l. 327): "`ρ ≤ κ₀`" for the middle pieces in `κ` is loose
   (at `ρ = κ₀` the disk touches `κ = 0`, where `x = 4pz/κ` is singular), but harmless: the
   same sentence asks the larger disk `|u| ≤ ρ₂` to satisfy Lemma 2(b), which excludes `0`, so
   `ρ < ρ₂ < κ₀`. The code requires `κ₀ - ρ₂ > 0` in `_crude`; Lean states `ρ₂ < κ₀`.
3. Code `_crude`, kind 1 (piece B, disk about `k = 1`): no check that `r < 1`; with
   `ρ₂ = 1.25 ρ` and `ρ ≤ 0.95` the sampling disk can contain `k = 0`. Harmless: only `z`, `x`
   (analytic there) are sampled on the `ρ₂` disk, and the Cauchy disk of radius `ρ < 1` avoids
   `k = 0`. The Lean theorem states `ρ < 1` explicitly.
4. Code `_crude`, interior: the check `r < d` is implied by `remin > 0`; the limb check
   `zlo > 0` is stronger than needed (Lemma 2 already gives `z ≠ 0`). Both only make the code
   more conservative.
5. Naming: the code's middle-piece `nt` is `_nmax_mid + 1` (first omitted order); the Lean
   statements use the truncation order (`nt_code - 1`).
