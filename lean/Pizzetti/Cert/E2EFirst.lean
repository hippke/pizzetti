import Pizzetti.Cert.CodeGeom

/-!
# Group C, package E2EFirst: Theorem 1 end to end, pieces A and MO (audit item 5)

Supplement Theorem `thm:contact` (l. 56-58) and its proof (Sect. S4.6, l. 319-341), first
contact (`u = k ∈ (0, w]`, Eq. `eq:ca`) and the outer middle pieces (`k = k₀ + u`, `|u| ≤ w`).
The theorems `Pizzetti.Contact.thm_contact_first` / `thm_contact_middleK`
(`Contact/CertifiedPieces.lean:836, 859`) take the analytic function, its circle bound `M`, its
Taylor coefficients and the re-centring error as hypotheses. Here all of them are discharged
from the proved ingredients for the explicit functions the code expands
(`_proven.py` `_do_piece` kinds 0 and 3, `far_M`, `elem_max`, `jbound`, `_tail`):

* `hrep`: `Pizzetti.Contact.P_alpha_eq_PlimbSeries` (`Contact/Bridge.lean:86`);
* analyticity: branches `exists_branch_4pz_limb`, `exists_branch_xLimb`,
  `differentiableOn_sqrt_of_pos` (`Contact/AnalyticGeom.lean:593, 623, 669`), `zLimb`,
  `Hfun` (`differentiableAt_Hfun`), Lemma 2 from the code's `_crude` (`crudeLimb_valid`);
* circle bounds `M`, `η`: `norm_RfirstC_le`, `norm_PlimbTruncC_le`, `norm_PlimbTruncC_sub_le`
  with `Z`, `X` from `elem_max` (`elemMax_zLimb`, `elemMax_xLimb`) and any upper bounds
  `Hb j ≥ Ĥ_j`, `Ht j ≥ Ĥ_j^{>n_t}` (the code's `table_maj`, see
  `Hhat_le_gaussMajStop`, `serTail_le_gaussMajStop` in `CodePhi`);
* the Taylor coefficients are those of the real function the code expands
  (`taylorR`, `taylorCoeff_eq_ofReal_taylorR`); the exactness of the code's power-series
  arithmetic (`_contact._pow`, `_mulr`, `_shift`) is the coefficient-generation algorithm
  (audit item 16, not in scope); floating-point rounding is out of scope.

The code's middle-piece variable `nt` equals `nt + 1` here (truncation after `n_t` terms,
tail `n > n_t`).
-/

set_option autoImplicit false

noncomputable section

open Complex Metric Set Finset Pizzetti Pizzetti.Contact

namespace Pizzetti.Cert

/-- `1 - u` lies in the slit plane when `‖u‖ < 1`. -/
private lemma e2e_slit_of_norm_lt_one {u : ℂ} (hu : ‖u‖ < 1) : (1 - u) ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have h : |u.re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm u) hu
  simp only [Complex.sub_re, Complex.one_re]
  linarith [(abs_lt.1 h).2]

/-- Differentiability of the first-contact regular part `RfirstC` at a point of the disk
where the branch `B` is differentiable and `4p²‖u‖‖1-u‖ < 1`. -/
private lemma e2e_diffAt_RfirstC {γ p : ℝ} (hγ : -1 < γ) (J : ℕ) {F : ℂ → ℂ} {u : ℂ}
    (hF : DifferentiableAt ℂ F u) (hu : ‖u‖ < 1) (hD : 4 * p ^ 2 * ‖u‖ * ‖1 - u‖ < 1) :
    DifferentiableAt ℂ (RfirstC γ p J F) u := by
  have hz : DifferentiableAt ℂ (fun v => zLimb p v) u := differentiableAt_zLimb hD
  have hx : DifferentiableAt ℂ (fun v => xLimb p v) u := by
    unfold xLimb
    exact ((differentiableAt_const (4 * (p : ℂ))).mul hz).mul differentiableAt_id
  have hzeta : ∀ j : ℕ, DifferentiableAt ℂ (fun v => zetaC p (zLimb p v) (xLimb p v) j) u := by
    intro j
    cases j with
    | zero => simp only [zetaC]; fun_prop
    | succ j => simp only [zetaC]; fun_prop
  have hH : ∀ j : ℕ, DifferentiableAt ℂ (Hfun γ j) u := fun j =>
    differentiableAt_Hfun hγ j (e2e_slit_of_norm_lt_one hu)
  unfold RfirstC
  apply DifferentiableAt.mul
  · exact hF.neg.div_const _
  · apply DifferentiableAt.fun_sum
    intro j _
    exact (hzeta j).mul (hH j)

/-- Real agreement of `RfirstC` with the real function `RfirstReal` at a real point `x ≤ 1`
where the branch takes its real value. -/
private lemma e2e_RfirstC_real {γ p : ℝ} (hγ : -1 < γ) (hp0 : 0 < p) (hp1 : p < 1) (J : ℕ)
    {F : ℂ → ℂ} {x : ℝ} (hx1 : x ≤ 1)
    (hB : F (x : ℂ) = (((4 * p * zLimbReal p x) ^ (γ + 1) : ℝ) : ℂ)) :
    RfirstC γ p J F (x : ℂ) = ((RfirstReal γ p J x : ℝ) : ℂ) := by
  have hp2 : p ^ 2 ≤ 1 := by nlinarith
  have hz := zLimb_ofReal hp2 x
  have hx : xLimb p (x : ℂ) = ((xVar (zLimbReal p x) p : ℝ) : ℂ) := by
    rw [xVar_zLimbReal hp2 x]; unfold xLimb; rw [hz]; push_cast; ring
  have hsum : ∑ j ∈ range (J + 1), zetaC p (zLimb p (x : ℂ)) (xLimb p (x : ℂ)) j
      * Hfun γ j (x : ℂ)
      = ((∑ j ∈ range (J + 1), zetaCoeff (zLimbReal p x) p j * Hreal γ j x : ℝ) : ℂ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    rw [hz, hx, zetaC_ofReal, Hfun_ofReal hγ j hx1]
  have hR : RfirstC γ p J F (x : ℂ) = ((-((4 * p * zLimbReal p x) ^ (γ + 1)) / (2 * (γ + 1))
      * ∑ j ∈ range (J + 1), zetaCoeff (zLimbReal p x) p j * Hreal γ j x : ℝ) : ℂ) := by
    unfold RfirstC
    rw [hB, hsum]
    push_cast
    ring
  rw [hR]
  unfold RfirstReal jSum
  push_cast
  ring

/-- The branch `(4pz)^{γ+1}` is bounded by `(4pZ)^{γ+1}` where `|z| ≤ Z`. -/
private lemma e2e_norm_branch_le {γ p Z : ℝ} {F : ℂ → ℂ} {u : ℂ} (hp : 0 < p) (hγ : -1 < γ)
    (hz : ‖zLimb p u‖ ≤ Z) (hFu : ‖F u‖ = ‖4 * (p : ℂ) * zLimb p u‖ ^ (γ + 1)) :
    ‖F u‖ ≤ (4 * p * Z) ^ (γ + 1) := by
  have e : ‖(4 : ℂ) * (p : ℂ) * zLimb p u‖ = 4 * p * ‖zLimb p u‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le]
    norm_num
  have hZ : 0 ≤ ‖zLimb p u‖ := norm_nonneg _
  rw [hFu, e]
  exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)

/-- **Theorem 1, first-contact piece, end to end** (`_do_piece` kind 0: `w = KA`,
`err = jbound + w^m _tail(RA, w, N, M, ρ)`, `M = (4pZ)^{γ+1}/(2(γ+1)) ∑ C_j Ĥ_j(ρ)`).

Proof plan (≈ 250 lines). (1) Disk: for `|k| < ρ₂`, `4p²|k||1-k| < 1` (`crudeLimb_valid`,
`c = 0`). (2) `obtain ⟨B, hBd, hBn, hBr⟩ := exists_branch_4pz_limb (c := 0) (R := ρ₂)`.
(3) `R := RfirstC γ p J B`; `DifferentiableOn ℂ R (closedBall 0 ρ)` from
`differentiableOn_zLimb`, `xLimb`, `zetaC` (polynomial), `differentiableAt_Hfun` (`‖k‖ ≤ ρ < 1`
gives `1 - k ∈ slitPlane`) and `hBd`; hence `DiffContOnCl` (`DifferentiableOn.diffContOnCl`).
(4) Real agreement on `(-ρ, ρ)`: `R x = RfirstReal γ p J x` (`zLimb_ofReal`, `zetaC_ofReal`,
`Hfun_ofReal`, `hBr`, `xVar_zLimbReal`), so `taylorCoeff R n = taylorR … n`
(`taylorCoeff_eq_ofReal_taylorR`) and `hRk` by `RfirstC_ofReal`.
(5) `hM`: on `‖k‖ = ρ`, `‖zLimb p k‖ ≤ Z`, `‖xLimb p k‖ ≤ X` (`elemMax_zLimb`, `elemMax_xLimb`
with `c = 0`, `σ = 1`, `hSZ`, `hSX`), `‖B k‖ = ‖4 p zLimb p k‖^{γ+1} ≤ (4pZ)^{γ+1}`
(`Real.rpow_le_rpow`), `norm_RfirstC_le`, then `Hhat ≤ Hb` (`Cbound_nonneg`,
`Finset.sum_le_sum`). (6) `thm_contact_first` with `zm = zLimbReal p w`, `zp = zLimbReal p 0`,
`kbar = w` (`zLimbReal_anti`, `zLimbReal_zero_one`, `zLimbReal_mem_limb`, `hrep` from
`P_alpha_eq_PlimbSeries`); rewrite `EjLimb … = jboundLimb γ p J 0 w` (unfold, `min_eq_left`,
`abs_of_pos`, `ring`), `polyEval_ofReal_re`, `cauchyBound_ofReal`. -/
theorem endToEnd_first {γ p ρ ρ₂ w SZ SX : ℝ} {J N NB K : ℕ} {Hb : ℕ → ℝ}
    (hγ : 0 < γ) (hp : 0 < p) (hp1 : p < 1 / 2) (hw0 : 0 < w) (hwρ : w < ρ) (hρρ₂ : ρ < ρ₂)
    (hρ1 : ρ < 1) (hdW : crudeLimbDW p ρ₂ (1 + ρ₂) < 1) (hK : 0 < K)
    (hSZ : ∀ ℓ < K, ‖zLimb p (samplePt ρ K ℓ)‖ ≤ SZ)
    (hSX : ∀ ℓ < K, ‖xLimb p (samplePt ρ K ℓ)‖ ≤ SX)
    (hHb : ∀ j ≤ J, Hhat γ j ρ ≤ Hb j) (hN : N ≤ NB) {k : ℝ} (hk0 : 0 < k) (hkw : k ≤ w) :
    let Z := elemMax SZ (crudeLimbZ p ρ₂ (1 + ρ₂)) ρ ρ₂ K
    let X := elemMax SX (crudeLimbX p ρ₂ (1 + ρ₂)) ρ ρ₂ K
    let M := (4 * p * Z) ^ (γ + 1) / (2 * (γ + 1)) *
      ∑ j ∈ range (J + 1), Cbound p Z X j * Hb j
    |P_alpha (2 * γ) (zLimbReal p k) p -
        k ^ (γ + 3 / 2) * polyR (taylorR (RfirstReal γ p J)) N k| ≤
      jboundLimb γ p J 0 w + w ^ (γ + 3 / 2) * codeTail (taylorR (RfirstReal γ p J)) w N NB M ρ := by
  intro Z X M
  have hp1' : p < 1 := by linarith
  have hγ1 : -1 < γ := by linarith
  have hρ0 : 0 < ρ := lt_trans hw0 hwρ
  have hρ₂0 : 0 < ρ₂ := lt_trans hρ0 hρρ₂
  have hw1 : w < 1 := lt_trans hwρ hρ1
  have hdW0 : crudeLimbDW p (|(0 : ℝ)| + ρ₂) (|1 - (0 : ℝ)| + ρ₂) < 1 := by
    have e1 : |(0 : ℝ)| + ρ₂ = ρ₂ := by simp
    have e2 : |1 - (0 : ℝ)| + ρ₂ = 1 + ρ₂ := by simp
    rw [e1, e2]
    exact hdW
  -- sample hypotheses in the form of `elemMax_zLimb` / `elemMax_xLimb` (centre `c = 0`)
  have hS0 : ∀ ℓ < K, ‖zLimb p (((0 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * samplePt ρ K ℓ)‖ ≤ SZ := by
    intro ℓ hℓ
    have h := hSZ ℓ hℓ
    simpa using h
  have hX0' : ∀ ℓ < K, ‖xLimb p (((0 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * samplePt ρ K ℓ)‖ ≤ SX := by
    intro ℓ hℓ
    have h := hSX ℓ hℓ
    simpa using h
  have e1 : |(0 : ℝ)| + ρ₂ = ρ₂ := by simp
  have e2 : |1 - (0 : ℝ)| + ρ₂ = 1 + ρ₂ := by simp
  have hsph : (ρ : ℂ) ∈ sphere (0 : ℂ) ρ := by
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  have hZs : ∀ u ∈ sphere (0 : ℂ) ρ, ‖zLimb p u‖ ≤ Z := by
    intro u hu
    have h := elemMax_zLimb (p := p) (c := 0) (σ := 1) (ρ := ρ) (ρ₂ := ρ₂) (S := SZ) (K := K)
      hp.le (by simp) hK hρ0.le hρρ₂ hdW0 hS0 u hu
    rw [e1, e2] at h
    simpa using h
  have hXs : ∀ u ∈ sphere (0 : ℂ) ρ, ‖xLimb p u‖ ≤ X := by
    intro u hu
    have h := elemMax_xLimb (p := p) (c := 0) (σ := 1) (ρ := ρ) (ρ₂ := ρ₂) (S := SX) (K := K)
      hp.le (by simp) hK hρ0.le hρρ₂ hdW0 hX0' u hu
    rw [e1, e2] at h
    simpa using h
  have hZ0 : 0 ≤ Z := (norm_nonneg _).trans (hZs _ hsph)
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hXs _ hsph)
  -- analytic branch of (4pz)^{γ+1} on the disk of radius ρ₂
  have hDball : ∀ k ∈ ball ((0 : ℝ) : ℂ) ρ₂, 4 * p ^ 2 * ‖k‖ * ‖1 - k‖ < 1 := fun k hk =>
    (crudeLimb_valid (c := 0) (r := ρ₂) hp.le hρ₂0.le hdW0 (ball_subset_closedBall hk)).1
  obtain ⟨F, hFd, hFn, hFr⟩ := exists_branch_4pz_limb (γ := γ) (c := 0) (R := ρ₂) hp hp1'
    hDball
  have hFd' : DifferentiableOn ℂ F (ball (0 : ℂ) ρ₂) := by
    simpa using hFd
  have hmemB : ∀ u : ℂ, u ∈ ball (0 : ℂ) ρ₂ → u ∈ ball ((0 : ℝ) : ℂ) ρ₂ := fun u hu => by
    simpa using hu
  have hDu : ∀ u ∈ ball (0 : ℂ) ρ₂, 4 * p ^ 2 * ‖u‖ * ‖1 - u‖ < 1 := fun u hu =>
    hDball u (hmemB u hu)
  -- the disk where the function is differentiable, radius `s > ρ`
  set s : ℝ := min ρ₂ 1 with hs
  have hs0 : 0 < s := lt_min hρ₂0 one_pos
  have hρs : ρ < s := lt_min hρρ₂ hρ1
  have hsρ₂ : s ≤ ρ₂ := min_le_left _ _
  have hs1 : s ≤ 1 := min_le_right _ _
  have hRd : DifferentiableOn ℂ (RfirstC γ p J F) (ball (0 : ℂ) s) := by
    intro u hu
    have hu1 : ‖u‖ < 1 := by
      have := mem_ball_zero_iff.1 hu
      linarith
    have hu2 : u ∈ ball (0 : ℂ) ρ₂ := ball_subset_ball hsρ₂ hu
    exact (e2e_diffAt_RfirstC hγ1 J ((hFd'.differentiableAt (isOpen_ball.mem_nhds hu2)))
      hu1 (hDu u hu2)).differentiableWithinAt
  have hRc : DiffContOnCl ℂ (RfirstC γ p J F) (ball (0 : ℂ) ρ) :=
    hRd.diffContOnCl_ball (closedBall_subset_ball hρs)
  -- circle majorant
  have hM : ∀ u ∈ sphere (0 : ℂ) ρ, ‖RfirstC γ p J F u‖ ≤ M := by
    intro u hu
    have hnu : ‖u‖ = ρ := mem_sphere_zero_iff_norm.1 hu
    have hub : u ∈ ball ((0 : ℝ) : ℂ) ρ₂ := by
      rw [Metric.mem_ball, Complex.ofReal_zero, dist_zero_right, hnu]
      exact hρρ₂
    have hB := e2e_norm_branch_le (γ := γ) (F := F) (u := u) hp hγ1 (hZs u hu) (hFn u hub)
    have hbound := norm_RfirstC_le (B4pz := F) hγ1 hp hρ1 J hnu hB (hZs u hu) (hXs u hu)
    unfold M
    have hpre : 0 ≤ (4 * p * Z) ^ (γ + 1) / (2 * (γ + 1)) :=
      div_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith)
    refine hbound.trans ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) hpre
    have hjJ : j ≤ J := by simp only [Finset.mem_range] at hj; omega
    exact mul_le_mul_of_nonneg_left (hHb j hjJ) (Cbound_nonneg hX0 j)
  -- Taylor coefficients and the real parts
  have hFf : ∀ x : ℝ, |x| < ρ → RfirstC γ p J F (x : ℂ) = ((RfirstReal γ p J x : ℝ) : ℂ) := by
    intro x hx
    have hxρ : x ≤ 1 := by
      have := le_abs_self x
      linarith
    have hxb : (x : ℂ) ∈ ball ((0 : ℝ) : ℂ) ρ₂ := by
      rw [Metric.mem_ball, Complex.ofReal_zero, dist_zero_right, Complex.norm_real,
        Real.norm_eq_abs]
      linarith [le_abs_self x, abs_lt.1 hx, hρρ₂]
    exact e2e_RfirstC_real hγ1 hp hp1' J hxρ (hFr x hxb)
  have hcoef : ∀ n ≤ NB, taylorCoeff (RfirstC γ p J F) n
      = (fun n => ((taylorR (RfirstReal γ p J) n : ℝ) : ℂ)) n := by
    intro n _
    exact taylorCoeff_eq_ofReal_taylorR hρ0 hRc.differentiableOn hFf n
  have hRk : ∀ k : ℝ, 0 < k → k ≤ w →
      PlimbTrunc γ (zLimbReal p k) p J = k ^ (γ + 3 / 2) * (RfirstC γ p J F k).re := by
    intro k hk0 hkw
    have hk1 : k ≤ 1 := by linarith
    have hkb : (k : ℂ) ∈ ball ((0 : ℝ) : ℂ) ρ₂ := by
      rw [Metric.mem_ball, Complex.ofReal_zero, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg hk0.le]
      linarith
    exact RfirstC_ofReal hγ1 hp hp1' J hk0.le hk1 (hFr k hkb)
  -- assemble `thm_contact_first`
  have hzw := zLimbReal_mem_limb hp hp1' hw0 hw1
  have hpw : p < zLimbReal p w := by linarith [hzw.1]
  have hzmz : zLimbReal p w ≤ zLimbReal p k := zLimbReal_anti hp.le hp1' hkw
  have hz0k : zLimbReal p k ≤ zLimbReal p 0 := zLimbReal_anti hp.le hp1' hk0.le
  have hk1 : k < 1 := by linarith
  have hzk := zLimbReal_mem_limb hp hp1' hk0 hk1
  have hrep : P_alpha (2 * γ) (zLimbReal p k) p = PlimbSeries γ (zLimbReal p k) p :=
    P_alpha_eq_PlimbSeries hγ hp (by linarith [hzk.1]) hzk.1 hzk.2
  have key := thm_contact_first (γ := γ) (p := p) (zm := zLimbReal p w) (zp := zLimbReal p 0)
    (kbar := w) (w := w) (ρ := ρ) (M := M) (J := J) (N := N) (NB := NB) (R := RfirstC γ p J F)
    (ftil := fun n => ((taylorR (RfirstReal γ p J) n : ℝ) : ℂ)) hγ1 hp hp1 (k := k) hrep hpw
    hzmz hz0k hkw hw1.le hw0.le hwρ hRc (fun u hu => hM u hu) hcoef hN hk0.le hkw
    (hRk k hk0 hkw)
  have hpoly : (polyEval (fun n => ((taylorR (RfirstReal γ p J) n : ℝ) : ℂ)) N k).re
      = polyR (taylorR (RfirstReal γ p J)) N k := polyEval_ofReal_re _ _ _
  have hcb : cauchyBound (fun n => ((taylorR (RfirstReal γ p J) n : ℝ) : ℂ)) N NB w ρ M 0
      = codeTail (taylorR (RfirstReal γ p J)) w N NB M ρ := by
    rw [cauchyBound_ofReal, add_zero]
  have hz0 : zLimbReal p 0 = 1 + p := (zLimbReal_zero_one hp.le hp1'.le).1
  have hQ : 0 ≤ zLimbReal p 0 * zLimbReal p 0 - p * p := by
    rw [hz0]; nlinarith
  have hEj : EjLimb γ (xVar (zLimbReal p w) p) ((zLimbReal p 0) ^ 2 - p ^ 2) w J
      = jboundLimb γ p J 0 w := by
    have hmin : min w 1 = w := min_eq_left hw1.le
    have hsq : (zLimbReal p 0) ^ 2 - p ^ 2 = |zLimbReal p 0 * zLimbReal p 0 - p * p| := by
      rw [abs_of_nonneg hQ]; ring
    dsimp only [EjLimb, jboundLimb, xVar]
    rw [hmin, hsq]
    have hzp : 0 < zLimbReal p w - p := by linarith [hzw.1]
    have hD : 1 - (1 - (zLimbReal p w - p) ^ 2) ≠ 0 := by
      have : 0 < (zLimbReal p w - p) ^ 2 := by positivity
      intro h0; linarith [h0]
    have hg : (γ + 1) ≠ 0 := by linarith
    field_simp
  rw [hpoly, hcb, hEj] at key
  exact key
  
/-- `1 - (k₀ + v)` lies in the slit plane when `‖v‖ < 1 - k₀`. -/
private lemma e2e_slit_shift {k₀ : ℝ} {v : ℂ} (hv : ‖v‖ < 1 - k₀) :
    (1 - ((k₀ : ℂ) + v)) ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have h : |v.re| < 1 - k₀ := lt_of_le_of_lt (Complex.abs_re_le_norm v) hv
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re]
  linarith [(abs_lt.1 h).2]

/-- Differentiability of the zeta-weighted sums `∑_{j ≤ J} c_j(z(k), x(k)) H_j(k)`. -/
private lemma e2e_diffAt_zetaSum {p : ℝ} (J : ℕ) {Hj : ℕ → ℂ → ℂ} {k : ℂ}
    (hD : 4 * p ^ 2 * ‖k‖ * ‖1 - k‖ < 1) (hH : ∀ j, DifferentiableAt ℂ (Hj j) k) :
    DifferentiableAt ℂ
      (fun v => ∑ j ∈ range (J + 1), zetaC p (zLimb p v) (xLimb p v) j * Hj j v) k := by
  have hz : DifferentiableAt ℂ (fun v => zLimb p v) k := differentiableAt_zLimb hD
  have hx : DifferentiableAt ℂ (fun v => xLimb p v) k := by
    unfold xLimb
    exact ((differentiableAt_const (4 * (p : ℂ))).mul hz).mul differentiableAt_id
  have hzeta : ∀ j : ℕ, DifferentiableAt ℂ (fun v => zetaC p (zLimb p v) (xLimb p v) j) k := by
    intro j
    cases j with
    | zero => simp only [zetaC]; fun_prop
    | succ j => simp only [zetaC]; fun_prop
  apply DifferentiableAt.fun_sum
  intro j _
  exact (hzeta j).mul (hH j)

/-- Differentiability of the limb middle function `PlimbTruncC` (branches `Bx`, `Bs`). -/
private lemma e2e_diffAt_PlimbTruncC {γ p : ℝ} (J : ℕ) {Bx Bs : ℂ → ℂ} {k : ℂ}
    (hBx : DifferentiableAt ℂ Bx k) (hBs : DifferentiableAt ℂ Bs k)
    (hD : 4 * p ^ 2 * ‖k‖ * ‖1 - k‖ < 1) (hH : ∀ j, DifferentiableAt ℂ (Hfun γ j) k) :
    DifferentiableAt ℂ (fun v => PlimbTruncC γ p J Bx Bs v) k := by
  show DifferentiableAt ℂ (fun v => -(Bx v * Bs v) / (2 * ((γ : ℂ) + 1)) *
    ∑ j ∈ range (J + 1), zetaC p (zLimb p v) (xLimb p v) j * Hfun γ j v) k
  exact (((hBx.mul hBs).neg).div_const _).mul (e2e_diffAt_zetaSum J hD hH)

/-- Differentiability of the truncated middle function `PlimbTruncCt` (`H_j` truncated). -/
private lemma e2e_diffAt_PlimbTruncCt {γ p : ℝ} (J nt : ℕ) {Bx Bs : ℂ → ℂ} {k : ℂ}
    (hBx : DifferentiableAt ℂ Bx k) (hBs : DifferentiableAt ℂ Bs k)
    (hD : 4 * p ^ 2 * ‖k‖ * ‖1 - k‖ < 1) :
    DifferentiableAt ℂ (fun v => PlimbTruncCt γ p J nt Bx Bs v) k := by
  have hT : ∀ j : ℕ, DifferentiableAt ℂ (fun v => Htrunc γ j nt v) k := fun j => by
    unfold Htrunc
    fun_prop
  show DifferentiableAt ℂ (fun v => -(Bx v * Bs v) / (2 * ((γ : ℂ) + 1)) *
    ∑ j ∈ range (J + 1), zetaC p (zLimb p v) (xLimb p v) j * Htrunc γ j nt v) k
  exact (((hBx.mul hBs).neg).div_const _).mul
    (e2e_diffAt_zetaSum (Hj := fun j v => Htrunc γ j nt v) J hD hT)

/-- Composition with a translation `v ↦ k₀ + v`. -/
private lemma e2e_diffAt_shift {G : ℂ → ℂ} {k₀ : ℝ} {v : ℂ}
    (hG : DifferentiableAt ℂ G ((k₀ : ℂ) + v)) :
    DifferentiableAt ℂ (fun v : ℂ => G ((k₀ : ℂ) + v)) v :=
  hG.comp v (by fun_prop)

/-- `Htrunc` at a real point is the real truncation. -/
private lemma e2e_Htrunc_ofReal (γ : ℝ) (j nt : ℕ) (t : ℝ) :
    Htrunc γ j nt (t : ℂ) = ((HtruncR γ j nt t : ℝ) : ℂ) := by
  simp only [Htrunc, HtruncR, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]

/-- `(t : ℂ) ^ (1/2) = √t` for real `t ≥ 0` (principal branch). -/
private lemma e2e_cpow_half_ofReal {t : ℝ} (ht : 0 ≤ t) :
    (t : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt t : ℝ) : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow ht,
    Real.sqrt_eq_rpow]

/-- `‖z ^ (1/2)‖ = ‖z‖^{1/2}`. -/
private lemma e2e_norm_cpow_half (z : ℂ) : ‖z ^ (1 / 2 : ℂ)‖ = ‖z‖ ^ (1 / 2 : ℝ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, norm_cpow_real]

/-- Real value of the truncated middle function `PlimbTruncCt` at a real point. -/
private lemma e2e_PlimbTruncCt_ofReal {γ p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (J nt : ℕ) {Bx Bs : ℂ → ℂ} {t : ℝ}
    (hBx : Bx (t : ℂ) = ((xVar (zLimbReal p t) p ^ (γ + 1) : ℝ) : ℂ))
    (hBs : Bs (t : ℂ) = ((Real.sqrt t : ℝ) : ℂ)) :
    PlimbTruncCt γ p J nt Bx Bs (t : ℂ) = ((PlimbTruncRt γ p J nt t : ℝ) : ℂ) := by
  have hp2 : p ^ 2 ≤ 1 := by nlinarith
  have hz := zLimb_ofReal hp2 t
  have hx : xLimb p (t : ℂ) = ((xVar (zLimbReal p t) p : ℝ) : ℂ) := by
    rw [xVar_zLimbReal hp2 t]; unfold xLimb; rw [hz]; push_cast; ring
  have hsum : ∑ j ∈ range (J + 1), zetaC p (zLimb p (t : ℂ)) (xLimb p (t : ℂ)) j
      * Htrunc γ j nt (t : ℂ)
      = ((∑ j ∈ range (J + 1), zetaCoeff (zLimbReal p t) p j * HtruncR γ j nt t : ℝ) : ℂ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    rw [hz, hx, zetaC_ofReal, e2e_Htrunc_ofReal]
  have hPT : PlimbTruncCt γ p J nt Bx Bs (t : ℂ)
      = ((-((xVar (zLimbReal p t) p) ^ (γ + 1) * Real.sqrt t) / (2 * (γ + 1))
        * ∑ j ∈ range (J + 1), zetaCoeff (zLimbReal p t) p j * HtruncR γ j nt t : ℝ) : ℂ) := by
    unfold PlimbTruncCt
    rw [hBx, hBs, hsum]
    push_cast
    ring
  rw [hPT]
  unfold PlimbTruncRt PiLimb jSum
  rw [kVar_zLimbReal hp0 hp1 t]

/-- `Π* = X^{γ+1}/(2(γ+1))` is nonnegative for `X ≥ 0`. -/
private lemma e2e_PiStar_nonneg {γ X : ℝ} (hγ : -1 < γ) (hX : 0 ≤ X) : 0 ≤ PiStar γ X := by
  unfold PiStar
  exact div_nonneg (Real.rpow_nonneg hX _) (by linarith)

/-- Taylor coefficients are linear on functions holomorphic near `0`. -/
private lemma e2e_taylorCoeff_sub {F G : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hF : DifferentiableOn ℂ F (ball 0 ρ)) (hG : DifferentiableOn ℂ G (ball 0 ρ)) (n : ℕ) :
    taylorCoeff (F - G) n = taylorCoeff F n - taylorCoeff G n := by
  have hb : ball (0 : ℂ) ρ ∈ nhds (0 : ℂ) := Metric.ball_mem_nhds 0 hρ
  have hFa : AnalyticAt ℂ F 0 := hF.analyticAt hb
  have hGa : AnalyticAt ℂ G 0 := hG.analyticAt hb
  unfold taylorCoeff
  rw [iteratedDeriv_sub (n := n) hFa.contDiffAt hGa.contDiffAt]
  ring

/-- **Theorem 1, outer middle piece, end to end** (`_do_piece` kind 3: centre `k₀ = s₀`,
`err = jbound + _tail(f̃, w, N, M, ρ) + η/(1 - w/ρ)`, `M = Π* √(k₀+ρ) ∑ C_j Ĥ_j(k₀+ρ)`,
`η = Π* √(k₀+ρ) ∑ C_j Ĥ_j^{>n_t}(k₀+ρ)`; supplement l. 327, Lemma 5 with `e = f - f̃`).

Proof plan (≈ 300 lines). (1) Disk `closedBall k₀ ρ₂` with `0 < k₀ - ρ₂`: Lemma 2 from
`crudeLimb_valid (c := k₀)` (`|k₀| = k₀`, `|1 - k₀| = 1 - k₀`). (2) Branch
`exists_branch_xLimb (c := k₀) (R := ρ₂)` (`ρ₂ ≤ k₀`), principal `√k`
(`differentiableOn_sqrt_of_pos`). (3) `F u := PlimbTruncC γ p J Bx Bs (k₀ + u)`,
`F̃ u := PlimbTruncCt γ p J nt Bx Bs (k₀ + u)`, both holomorphic on `closedBall 0 ρ`
(`k₀ + ρ < 1`, `Htrunc` polynomial). (4) `hM`: `norm_PlimbTruncC_le` with `K₁ = k₀ + ρ`,
`‖Bs k‖ = ‖k‖^{1/2} ≤ √(k₀+ρ)`, `Z`, `X` from `elemMax_zLimb`/`elemMax_xLimb` (`c = k₀`,
`σ = 1`). (5) `he`: `sum_norm_taylorCoeff_le` on `eF = F - F̃` with
`norm_PlimbTruncC_sub_le` (bound `η`), and `taylorCoeff F n = taylorCoeff F̃ n +
taylorCoeff (F - F̃) n` (`iteratedDeriv_sub` for functions analytic at `0`).
(6) `taylorCoeff F̃ n = taylorR f n` (`taylorCoeff_eq_ofReal_taylorR`, real agreement from
`zLimb_ofReal`, `zetaC_ofReal`, `Htrunc` real, branch real values, `kVar_zLimbReal`).
(7) `thm_contact_middleK` with `zm = z(k₀+w)`, `zp = z(k₀-w)`, `kbar = k₀ + w`,
`F u` real part `= PlimbTrunc …` (`PlimbTruncC_ofReal`), `hrep` from
`P_alpha_eq_PlimbSeries` and `zLimbReal_mem_limb`; rewrite to `jboundLimb`, `codeTail`. -/
theorem endToEnd_middleK {γ p k₀ ρ ρ₂ w SZ SX : ℝ} {J N NB K nt : ℕ} {Hb Ht : ℕ → ℝ}
    (hγ : 0 < γ) (hp : 0 < p) (hp1 : p < 1 / 2) (hw0 : 0 < w) (hwρ : w < ρ) (hρρ₂ : ρ < ρ₂)
    (hρ₂k : ρ₂ < k₀) (hk1 : k₀ + ρ < 1) (hdW : crudeLimbDW p (k₀ + ρ₂) (1 - k₀ + ρ₂) < 1)
    (hK : 0 < K) (hSZ : ∀ ℓ < K, ‖zLimb p (k₀ + samplePt ρ K ℓ)‖ ≤ SZ)
    (hSX : ∀ ℓ < K, ‖xLimb p (k₀ + samplePt ρ K ℓ)‖ ≤ SX)
    (hHb : ∀ j ≤ J, Hhat γ j (k₀ + ρ) ≤ Hb j) (hHt : ∀ j ≤ J, HhatTail γ j nt (k₀ + ρ) ≤ Ht j)
    (hN : N ≤ NB) {u : ℝ} (hu : |u| ≤ w) :
    let Z := elemMax SZ (crudeLimbZ p (k₀ + ρ₂) (1 - k₀ + ρ₂)) ρ ρ₂ K
    let X := elemMax SX (crudeLimbX p (k₀ + ρ₂) (1 - k₀ + ρ₂)) ρ ρ₂ K
    let M := PiStar γ X * Real.sqrt (k₀ + ρ) * ∑ j ∈ range (J + 1), Cbound p Z X j * Hb j
    let η := PiStar γ X * Real.sqrt (k₀ + ρ) * ∑ j ∈ range (J + 1), Cbound p Z X j * Ht j
    let f := fun t : ℝ => PlimbTruncRt γ p J nt (k₀ + t)
    |P_alpha (2 * γ) (zLimbReal p (k₀ + u)) p - polyR (taylorR f) N u| ≤
      jboundLimb γ p J (k₀ - w) (k₀ + w) + (codeTail (taylorR f) w N NB M ρ + η / (1 - w / ρ)) := by
  intro Z X M η f
  have hp1' : p < 1 := by linarith
  have hγ1 : -1 < γ := by linarith
  have hρ0 : 0 < ρ := lt_trans hw0 hwρ
  have hρ₂0 : 0 < ρ₂ := lt_trans hρ0 hρρ₂
  have hk₀0 : 0 < k₀ := lt_trans hρ₂0 hρ₂k
  have hρ1' : ρ < 1 - k₀ := by linarith
  have hw1 : w < 1 := by linarith
  have hkw0 : 0 < k₀ - w := by linarith
  have hpos1 : (0 : ℝ) < 1 - k₀ := by linarith
  have hdWk : crudeLimbDW p (|k₀| + ρ₂) (|1 - k₀| + ρ₂) < 1 := by
    rw [abs_of_pos hk₀0, abs_of_pos hpos1]
    exact hdW
  have hDk : ∀ k ∈ ball (k₀ : ℂ) ρ₂, 4 * p ^ 2 * ‖k‖ * ‖1 - k‖ < 1 := fun k hk =>
    (crudeLimb_valid (c := k₀) (r := ρ₂) hp.le hρ₂0.le hdWk (ball_subset_closedBall hk)).1
  have e1 : |k₀| + ρ₂ = k₀ + ρ₂ := by rw [abs_of_pos hk₀0]
  have e2 : |1 - k₀| + ρ₂ = 1 - k₀ + ρ₂ := by rw [abs_of_pos hpos1]
  have hsph : (ρ : ℂ) ∈ sphere (0 : ℂ) ρ := by
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  -- sample hypotheses for `elemMax_zLimb` / `elemMax_xLimb` (centre `k₀`, `σ = 1`)
  have hS0 : ∀ ℓ < K, ‖zLimb p (((k₀ : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * samplePt ρ K ℓ)‖ ≤ SZ := by
    intro ℓ hℓ
    have h := hSZ ℓ hℓ
    simp only [Complex.ofReal_one, one_mul]
    exact h
  have hX0' : ∀ ℓ < K, ‖xLimb p (((k₀ : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * samplePt ρ K ℓ)‖ ≤ SX := by
    intro ℓ hℓ
    have h := hSX ℓ hℓ
    simp only [Complex.ofReal_one, one_mul]
    exact h
  have hZs : ∀ v ∈ sphere (0 : ℂ) ρ, ‖zLimb p ((k₀ : ℂ) + v)‖ ≤ Z := by
    intro v hv
    have h := elemMax_zLimb (p := p) (c := k₀) (σ := 1) (ρ := ρ) (ρ₂ := ρ₂) (S := SZ) (K := K)
      hp.le (by simp) hK hρ0.le hρρ₂ hdWk hS0 v hv
    rw [e1, e2] at h
    simp only [Complex.ofReal_one, one_mul] at h
    exact h
  have hXs : ∀ v ∈ sphere (0 : ℂ) ρ, ‖xLimb p ((k₀ : ℂ) + v)‖ ≤ X := by
    intro v hv
    have h := elemMax_xLimb (p := p) (c := k₀) (σ := 1) (ρ := ρ) (ρ₂ := ρ₂) (S := SX) (K := K)
      hp.le (by simp) hK hρ0.le hρρ₂ hdWk hX0' v hv
    rw [e1, e2] at h
    simp only [Complex.ofReal_one, one_mul] at h
    exact h
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hXs _ hsph)
  -- analytic branches: `x^{γ+1}` on `ball k₀ ρ₂` and `√k`
  obtain ⟨Bx, hBxd, hBxn, hBxr⟩ := exists_branch_xLimb (γ := γ) (p := p) (c := k₀) (R := ρ₂)
    hp hp1' hk₀0 hρ₂k.le hDk
  have hBsd := differentiableOn_sqrt_of_pos (c := k₀) (R := ρ₂) hk₀0 hρ₂k.le
  -- the disk of radius `s > ρ` where the middle functions are holomorphic
  set s : ℝ := min ρ₂ (1 - k₀) with hs
  have hs0 : 0 < s := lt_min hρ₂0 hpos1
  have hρs : ρ < s := lt_min hρρ₂ hρ1'
  have hsρ₂ : s ≤ ρ₂ := min_le_left _ _
  have hs1 : s ≤ 1 - k₀ := min_le_right _ _
  have hmemk : ∀ v : ℂ, ‖v‖ < s → (k₀ : ℂ) + v ∈ ball (k₀ : ℂ) ρ₂ := by
    intro v hv
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    linarith
  have hkS : ∀ v : ℂ, ‖v‖ < s → (1 - ((k₀ : ℂ) + v)) ∈ slitPlane := fun v hv =>
    e2e_slit_shift (lt_of_lt_of_le hv hs1)
  have hBxdiff : ∀ v : ℂ, ‖v‖ < s → DifferentiableAt ℂ Bx ((k₀ : ℂ) + v) := fun v hv =>
    hBxd.differentiableAt (isOpen_ball.mem_nhds (hmemk v hv))
  have hBsdiff : ∀ v : ℂ, ‖v‖ < s → DifferentiableAt ℂ (fun k : ℂ => k ^ (1 / 2 : ℂ))
      ((k₀ : ℂ) + v) := fun v hv =>
    hBsd.differentiableAt (isOpen_ball.mem_nhds (hmemk v hv))
  have hHdiff : ∀ (v : ℂ), ‖v‖ < s → ∀ j : ℕ, DifferentiableAt ℂ (Hfun γ j) ((k₀ : ℂ) + v) :=
    fun v hv j => differentiableAt_Hfun hγ1 j (hkS v hv)
  obtain ⟨F, hFfun⟩ : ∃ F : ℂ → ℂ, F = fun v => PlimbTruncC γ p J Bx (fun k => k ^ (1 / 2 : ℂ))
      ((k₀ : ℂ) + v) := ⟨_, rfl⟩
  obtain ⟨Ft, hFtfun⟩ : ∃ Ft : ℂ → ℂ, Ft = fun v => PlimbTruncCt γ p J nt Bx
      (fun k => k ^ (1 / 2 : ℂ)) ((k₀ : ℂ) + v) := ⟨_, rfl⟩
  have hFv : ∀ v, F v = PlimbTruncC γ p J Bx (fun k => k ^ (1 / 2 : ℂ)) ((k₀ : ℂ) + v) :=
    fun v => by rw [hFfun]
  have hFtv : ∀ v, Ft v = PlimbTruncCt γ p J nt Bx (fun k => k ^ (1 / 2 : ℂ)) ((k₀ : ℂ) + v) :=
    fun v => by rw [hFtfun]
  have hFd : DifferentiableOn ℂ F (ball 0 s) := by
    intro v hv
    have hv' : ‖v‖ < s := by simpa using hv
    rw [hFfun]
    exact (e2e_diffAt_shift (e2e_diffAt_PlimbTruncC J (hBxdiff v hv') (hBsdiff v hv')
      (hDk _ (hmemk v hv')) (hHdiff v hv'))).differentiableWithinAt
  have hFtd : DifferentiableOn ℂ Ft (ball 0 s) := by
    intro v hv
    have hv' : ‖v‖ < s := by simpa using hv
    rw [hFtfun]
    exact (e2e_diffAt_shift (e2e_diffAt_PlimbTruncCt J nt (hBxdiff v hv') (hBsdiff v hv')
      (hDk _ (hmemk v hv')))).differentiableWithinAt
  have hsubρ : closedBall (0 : ℂ) ρ ⊆ ball (0 : ℂ) s := closedBall_subset_ball hρs
  have hFDCO : DiffContOnCl ℂ F (ball 0 ρ) := hFd.diffContOnCl_ball hsubρ
  have hFtDCO : DiffContOnCl ℂ Ft (ball 0 ρ) := hFtd.diffContOnCl_ball hsubρ
  have hFDO : DifferentiableOn ℂ F (ball 0 ρ) := hFd.mono (ball_subset_ball hρs.le)
  have hFtDO : DifferentiableOn ℂ Ft (ball 0 ρ) := hFtd.mono (ball_subset_ball hρs.le)
  -- bounds on the circle `|v| = ρ`
  have hkn : ∀ v ∈ sphere (0 : ℂ) ρ, ‖(k₀ : ℂ) + v‖ ≤ k₀ + ρ := by
    intro v hv
    have h := norm_add_le (k₀ : ℂ) v
    rw [Complex.norm_real, Real.norm_of_nonneg hk₀0.le, mem_sphere_zero_iff_norm.1 hv] at h
    exact h
  have hkmem : ∀ v ∈ sphere (0 : ℂ) ρ, ‖v‖ < s := fun v hv => by
    rw [mem_sphere_zero_iff_norm.1 hv]; exact hρs
  have hBxb : ∀ v ∈ sphere (0 : ℂ) ρ, ‖Bx ((k₀ : ℂ) + v)‖ ≤ X ^ (γ + 1) := by
    intro v hv
    rw [hBxn _ (hmemk v (hkmem v hv))]
    exact Real.rpow_le_rpow (norm_nonneg _) (hXs v hv) (by linarith)
  have hBsb : ∀ v ∈ sphere (0 : ℂ) ρ, ‖(fun k : ℂ => k ^ (1 / 2 : ℂ)) ((k₀ : ℂ) + v)‖
      ≤ Real.sqrt (k₀ + ρ) := by
    intro v hv
    show ‖((k₀ : ℂ) + v) ^ (1 / 2 : ℂ)‖ ≤ _
    rw [e2e_norm_cpow_half, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow (norm_nonneg _) (hkn v hv) (by norm_num)
  have hPk : ∀ v ∈ sphere (0 : ℂ) ρ, 0 ≤ PiStar γ X * Real.sqrt (k₀ + ρ) :=
    fun v _ => mul_nonneg (e2e_PiStar_nonneg hγ1 hX0) (Real.sqrt_nonneg _)
  -- circle majorant for `F` (`M`)
  have hM : ∀ v ∈ sphere (0 : ℂ) ρ, ‖F v‖ ≤ M := by
    intro v hv
    rw [hFv]
    have hbound := norm_PlimbTruncC_le (γ := γ) (p := p) (K₁ := k₀ + ρ) (X := X) (Bx := Bx)
      (Bs := fun k : ℂ => k ^ (1 / 2 : ℂ)) (Z := Z) hγ1 (by linarith)
      J (hkn v hv) (hBxb v hv) (hBsb v hv) (hZs v hv) (hXs v hv)
    refine hbound.trans ?_
    unfold M
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (hPk v hv)
    have hjJ : j ≤ J := by simp only [Finset.mem_range] at hj; omega
    exact mul_le_mul_of_nonneg_left (hHb j hjJ) (Cbound_nonneg hX0 j)
  -- circle bound on the re-centring error `F - Ft`
  have hsub : ∀ v ∈ sphere (0 : ℂ) ρ, ‖(F - Ft) v‖ ≤ η := by
    intro v hv
    show ‖F v - Ft v‖ ≤ η
    rw [hFv, hFtv]
    have hbound := norm_PlimbTruncC_sub_le (γ := γ) (p := p) (K₁ := k₀ + ρ) (X := X) (Bx := Bx)
      (Bs := fun k : ℂ => k ^ (1 / 2 : ℂ)) (Z := Z) hγ1
      (by linarith) J nt (hkn v hv) (hBxb v hv) (hBsb v hv) (hZs v hv) (hXs v hv)
    refine hbound.trans ?_
    unfold η
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (hPk v hv)
    have hjJ : j ≤ J := by simp only [Finset.mem_range] at hj; omega
    exact mul_le_mul_of_nonneg_left (hHt j hjJ) (Cbound_nonneg hX0 j)
  -- real agreement of the truncated function on the real axis
  have hrealmem : ∀ x : ℝ, |x| < ρ₂ → ((k₀ + x : ℝ) : ℂ) ∈ ball (k₀ : ℂ) ρ₂ := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm]
    have e : ((k₀ + x : ℝ) : ℂ) - (k₀ : ℂ) = (x : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    exact hx
  have hFtf : ∀ x : ℝ, |x| < ρ → Ft (x : ℂ) = ((f x : ℝ) : ℂ) := by
    intro x hx
    have hxρ₂ : |x| < ρ₂ := lt_of_lt_of_le (lt_of_lt_of_le hx hρs.le) hsρ₂
    have hpos : 0 ≤ k₀ + x := by
      have := neg_abs_le x
      linarith [le_abs_self x, abs_nonneg x]
    rw [hFtv]
    have e : (k₀ : ℂ) + (x : ℂ) = ((k₀ + x : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    exact e2e_PlimbTruncCt_ofReal hp hp1' J nt (Bs := fun k : ℂ => k ^ (1 / 2 : ℂ))
      (hBxr (k₀ + x) (hrealmem x hxρ₂)) (e2e_cpow_half_ofReal hpos)
  have hcoefT : ∀ n : ℕ, taylorCoeff Ft n = ((taylorR f n : ℝ) : ℂ) :=
    fun n => taylorCoeff_eq_ofReal_taylorR hρ0 hFtDO hFtf n
  have hsplit : ∀ n ≤ NB, taylorCoeff F n
      = ((taylorR f n : ℝ) : ℂ) + (taylorCoeff F n - ((taylorR f n : ℝ) : ℂ)) :=
    fun n _ => by ring
  have he_eq : ∀ n : ℕ, taylorCoeff F n - ((taylorR f n : ℝ) : ℂ) = taylorCoeff (F - Ft) n := by
    intro n
    rw [e2e_taylorCoeff_sub hρ0 hFDO hFtDO n, hcoefT n]
  have hsubDCO : DiffContOnCl ℂ (F - Ft) (ball 0 ρ) := hFDCO.sub hFtDCO
  have he : ∑ n ∈ range (NB + 1), ‖taylorCoeff F n - ((taylorR f n : ℝ) : ℂ)‖ * w ^ n
      ≤ η / (1 - w / ρ) := by
    simp only [he_eq]
    exact sum_norm_taylorCoeff_le hw0.le hwρ hsubDCO hsub NB
  -- the point `u`
  have hpos : 0 < k₀ + u := by linarith [neg_abs_le u]
  have hk1u : k₀ + u < 1 := by linarith [le_abs_self u]
  have hkw' : k₀ + u ≤ k₀ + w := by linarith [le_abs_self u]
  have hkuw : k₀ - w ≤ k₀ + u := by linarith [neg_abs_le u]
  have hkbar1 : k₀ + w ≤ 1 := by linarith
  have hFu : PlimbTrunc γ (zLimbReal p (k₀ + u)) p J = (F (u : ℂ)).re := by
    have hxr := hrealmem u (lt_of_le_of_lt hu (lt_of_lt_of_le hwρ (by linarith)))
    have hBs' : (fun k : ℂ => k ^ (1 / 2 : ℂ)) ((k₀ + u : ℝ) : ℂ)
        = ((Real.sqrt (k₀ + u) : ℝ) : ℂ) := e2e_cpow_half_ofReal hpos.le
    have key := PlimbTruncC_ofReal hγ1 hp hp1' J (Bs := fun k : ℂ => k ^ (1 / 2 : ℂ))
      hpos.le hk1u.le (hBxr (k₀ + u) hxr) hBs'
    rw [hFv]
    have e : (k₀ : ℂ) + (u : ℂ) = ((k₀ + u : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    exact key
  have hzu := zLimbReal_mem_limb hp hp1' hpos hk1u
  have hrep : P_alpha (2 * γ) (zLimbReal p (k₀ + u)) p = PlimbSeries γ (zLimbReal p (k₀ + u)) p :=
    P_alpha_eq_PlimbSeries hγ hp (by linarith [hzu.1]) hzu.1 hzu.2
  have hzw := zLimbReal_mem_limb hp hp1' (by linarith : (0 : ℝ) < k₀ + w) (by linarith)
  have hzm : p < zLimbReal p (k₀ + w) := by linarith [hzw.1]
  have hzm_le : zLimbReal p (k₀ + w) ≤ zLimbReal p (k₀ + u) := zLimbReal_anti hp.le hp1' hkw'
  have hz_le : zLimbReal p (k₀ + u) ≤ zLimbReal p (k₀ - w) := zLimbReal_anti hp.le hp1' hkuw
  have key := thm_contact_middleK (γ := γ) (p := p) (zm := zLimbReal p (k₀ + w))
    (zp := zLimbReal p (k₀ - w)) (kbar := k₀ + w) (k₀ := k₀) (w := w) (ρ := ρ) (M := M)
    (η' := η / (1 - w / ρ)) (J := J) (N := N) (NB := NB) (F := F)
    (ftil := fun n => ((taylorR f n : ℝ) : ℂ))
    (e := fun n => taylorCoeff F n - ((taylorR f n : ℝ) : ℂ))
    hγ1 hp hp1 hrep hzm hzm_le hz_le hpos.le hkw' hkbar1 hw0.le hwρ hFDCO hM hsplit he hN hu hFu
  have hpoly : (polyEval (fun n => ((taylorR f n : ℝ) : ℂ)) N u).re = polyR (taylorR f) N u :=
    polyEval_ofReal_re _ _ _
  have hcb : cauchyBound (fun n => ((taylorR f n : ℝ) : ℂ)) N NB w ρ M (η / (1 - w / ρ))
      = codeTail (taylorR f) w N NB M ρ + η / (1 - w / ρ) :=
    cauchyBound_ofReal _ _ _ _ _ _ _
  have hEj : EjLimb γ (xVar (zLimbReal p (k₀ + w)) p) ((zLimbReal p (k₀ - w)) ^ 2 - p ^ 2)
      (k₀ + w) J = jboundLimb γ p J (k₀ - w) (k₀ + w) := by
    have hzk := zLimbReal_mem_limb hp hp1' hkw0 (by linarith : k₀ - w < 1)
    have hQ : 0 ≤ zLimbReal p (k₀ - w) * zLimbReal p (k₀ - w) - p * p := by
      nlinarith [hzk.1]
    have hsq : (zLimbReal p (k₀ - w)) ^ 2 - p ^ 2
        = |zLimbReal p (k₀ - w) * zLimbReal p (k₀ - w) - p * p| := by
      rw [abs_of_nonneg hQ]; ring
    have hmin : min (k₀ + w) 1 = k₀ + w := min_eq_left hkbar1
    have hzp : 0 < zLimbReal p (k₀ + w) - p := by linarith [hzw.1]
    have hD : 1 - (1 - (zLimbReal p (k₀ + w) - p) ^ 2) ≠ 0 := by
      have : 0 < (zLimbReal p (k₀ + w) - p) ^ 2 := pow_pos hzp 2
      intro h0
      linarith
    have hg : (γ + 1) ≠ 0 := by linarith
    dsimp only [EjLimb, jboundLimb, xVar]
    rw [hmin, hsq]
    field_simp
  rw [hpoly, hcb, hEj] at key
  exact key

/-- `‖samplePt ρ K ℓ‖ = ρ` for `ρ ≥ 0` (the sample points lie on the circle of radius `ρ`). -/
private lemma e2e_norm_samplePt (ρ : ℝ) (K ℓ : ℕ) (hρ : 0 ≤ ρ) : ‖samplePt ρ K ℓ‖ = ρ := by
  unfold samplePt
  have e : 2 * (Real.pi : ℂ) * Complex.I * (ℓ : ℂ) / (K : ℂ)
      = ((2 * Real.pi * ℓ / K : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ, Complex.norm_exp_ofReal_mul_I,
    mul_one]

/-- Non-vacuity: the sample hypotheses of `endToEnd_first` are satisfiable for the code's
typical parameters (`p = 1/10`, `ρ = 1/2`, `ρ₂ = 5/8`, `K = 1024`), e.g. by the crude bounds.

Proof plan: take `SZ = crudeLimbZ (1/10) (5/8) (1 + 5/8)`, `SX = crudeLimbX …`; each sample
point has `‖samplePt‖ = 1/2 ≤ 5/8` (`Complex.norm_exp_ofReal_mul_I`), so `crudeLimb_valid`
(`c = 0`, `r = 5/8`, `hdW` by `norm_num [crudeLimbDW]`) gives the bounds. -/
theorem endToEnd_first_samples_satisfiable :
    crudeLimbDW (1 / 10) (5 / 8) (1 + 5 / 8) < 1 ∧
      ∃ SZ SX : ℝ, (∀ ℓ < 1024, ‖zLimb (1 / 10) (samplePt (1 / 2) 1024 ℓ)‖ ≤ SZ) ∧
        (∀ ℓ < 1024, ‖xLimb (1 / 10) (samplePt (1 / 2) 1024 ℓ)‖ ≤ SX) := by
  have hdW0 : crudeLimbDW (1 / 10) (|(0 : ℝ)| + 5 / 8) (|1 - (0 : ℝ)| + 5 / 8) < 1 := by
    unfold crudeLimbDW
    norm_num
  have hdW : crudeLimbDW (1 / 10) (5 / 8) (1 + 5 / 8) < 1 := by
    unfold crudeLimbDW
    norm_num
  refine ⟨hdW, crudeLimbZ (1 / 10) (|(0 : ℝ)| + 5 / 8) (|1 - (0 : ℝ)| + 5 / 8),
    crudeLimbX (1 / 10) (|(0 : ℝ)| + 5 / 8) (|1 - (0 : ℝ)| + 5 / 8), ?_, ?_⟩
  · intro ℓ _
    refine (crudeLimb_valid (c := 0) (r := 5 / 8) (p := 1 / 10) (by norm_num) (by norm_num)
      hdW0 ?_).2.1
    rw [Metric.mem_closedBall, Complex.ofReal_zero, dist_zero_right,
      e2e_norm_samplePt _ _ _ (by norm_num)]
    norm_num
  · intro ℓ _
    refine (crudeLimb_valid (c := 0) (r := 5 / 8) (p := 1 / 10) (by norm_num) (by norm_num)
      hdW0 ?_).2.2.1
    rw [Metric.mem_closedBall, Complex.ofReal_zero, dist_zero_right,
      e2e_norm_samplePt _ _ _ (by norm_num)]
    norm_num

end Pizzetti.Cert
