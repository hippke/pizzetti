import Pizzetti.Cert.CodeGeom

/-!
# Group C, package E2ESecondExt: Theorem 1 end to end, piece B (audit item 5)

Supplement Theorem `thm:contact` and its proof, second contact outside the disk
(`y = 1 - k ∈ (0, w]`, Eq. `eq:cb`, supplement l. 331-335). Discharges the hypotheses of
`Pizzetti.Contact.thm_contact_secondExt` (`Contact/CertifiedPieces.lean:905`) for the explicit
parts `R = Π ∑ c_j A_j`, `S_L = Π ∑ c_j y^j B_{l,j}`, `S_C = Π ∑ c_j y^j B_{c,j}` built from any
connection splitting `S j` of `H_j` (instances: `Pizzetti.Contact.connectionSplit_Hfun_nonint`,
`connectionSplit_Hfun_nat`, `Contact/Bridge.lean:386, 862`), with `M_R`, `M_L`, `M_C` as in
`far_M` kind 1 (`_proven.py:415-441`: `P = X^{γ+1} √(1+ρ)/(2(γ+1))`, `rj = ρ^j`) and any upper
bounds `Ab j ≥ Â_j(ρ)`, `Lb j ≥ B̂_{l,j}(ρ)`, `Cb j ≥ B̂_{c,j}(ρ)` (the code's `table_maj`).
The error is the code's `_do_piece` kind 1 sum (`_proven.py:620-631`) for one exponent.

Coefficient generation (item 16) and floating-point rounding are out of scope.
-/

set_option autoImplicit false

noncomputable section

open Complex Metric Set Finset Pizzetti Pizzetti.Contact

namespace Pizzetti.Cert

/-! ### Helpers for `endToEnd_secondExt` -/

private lemma e2es_sqrt_ofReal {t : ℝ} (ht : 0 ≤ t) :
    (t : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt t : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ht]
  norm_num

private lemma e2es_serEval_ofReal (a : ℕ → ℝ) (x : ℝ) :
    serEval a (x : ℂ) = ((serEvalR a x : ℝ) : ℂ) := by
  unfold serEval serEvalR
  rw [Complex.ofReal_tsum]
  exact tsum_congr fun n => by push_cast <;> ring

private lemma e2es_zeta_ofReal {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : ℝ) (j : ℕ) :
    zetaC p (zLimb p (1 - (x : ℂ))) (xLimb p (1 - (x : ℂ))) j =
      ((zetaCoeff (zLimbReal p (1 - x)) p j : ℝ) : ℂ) := by
  have hp2 : p ^ 2 ≤ 1 := by nlinarith
  have hk : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast <;> ring
  have hz : zLimb p (1 - (x : ℂ)) = ((zLimbReal p (1 - x) : ℝ) : ℂ) := by
    rw [hk, zLimb_ofReal hp2]
  have hxl : xLimb p (1 - (x : ℂ)) = ((xVar (zLimbReal p (1 - x)) p : ℝ) : ℂ) := by
    rw [xVar_zLimbReal hp2]
    unfold xLimb
    rw [hz]
    push_cast <;> ring
  rw [hz, hxl, zetaC_ofReal]

private lemma e2es_Pf_ofReal {γ p R' x : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {F : ℂ → ℂ} (hFr : ∀ k : ℝ, (k : ℂ) ∈ ball ((1 : ℝ) : ℂ) R' →
      F k = ((xVar (zLimbReal p k) p ^ (γ + 1) : ℝ) : ℂ))
    (hx : |x| < R') (hx1 : x < 1) :
    -(F (1 - (x : ℂ)) * (1 - (x : ℂ)) ^ (1 / 2 : ℂ)) / (2 * ((γ : ℂ) + 1)) =
      ((PiLimb γ (zLimbReal p (1 - x)) p : ℝ) : ℂ) := by
  have hpos : 0 ≤ 1 - x := by linarith
  have hk : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast <;> ring
  have hmem : ((1 - x : ℝ) : ℂ) ∈ ball ((1 : ℝ) : ℂ) R' := by
    rw [Metric.mem_ball, Complex.dist_eq]
    have h : ((1 - x : ℝ) : ℂ) - ((1 : ℝ) : ℂ) = ((-x : ℝ) : ℂ) := by push_cast <;> ring
    rw [h, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    exact hx
  rw [hk, hFr (1 - x) hmem, e2es_sqrt_ofReal hpos]
  unfold PiLimb
  rw [kVar_zLimbReal hp0 hp1 (1 - x)]
  push_cast <;> ring

private lemma e2es_serEval_diff {a : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : Summable (fun n => |a n| * r ^ n)) :
    DifferentiableOn ℂ (serEval a) (ball 0 r) ∧ ContinuousOn (serEval a) (closedBall 0 r) := by
  have h := ConnectionSplit.diffContOnCl_serEval (r := r) ha
  refine ⟨h.differentiableOn, ?_⟩
  have h2 := h.continuousOn
  rwa [closure_ball _ hr.ne'] at h2

private lemma e2es_pow_serEval {a : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : Summable (fun n => |a n| * r ^ n)) (j : ℕ) :
    DifferentiableOn ℂ (fun u : ℂ => u ^ j * serEval a u) (ball 0 r) ∧
      ContinuousOn (fun u : ℂ => u ^ j * serEval a u) (closedBall 0 r) := by
  obtain ⟨hd, hc⟩ := e2es_serEval_diff hr ha
  exact ⟨(differentiableOn_id.pow j).mul hd, (continuousOn_id.pow j).mul hc⟩

private lemma e2es_diffCont {Pf : ℂ → ℂ} {c G : ℕ → ℂ → ℂ} {J : ℕ} {ρ R' r : ℝ}
    (hρ0 : 0 < ρ) (hρR : ρ < R') (hρr : ρ ≤ r)
    (hPf : DifferentiableOn ℂ Pf (ball 0 R'))
    (hc : ∀ j, DifferentiableOn ℂ (c j) (ball 0 R'))
    (hG : ∀ j, DifferentiableOn ℂ (G j) (ball 0 r))
    (hGc : ∀ j, ContinuousOn (G j) (closedBall 0 r)) :
    DiffContOnCl ℂ (fun u => Pf u * ∑ j ∈ Finset.range (J + 1), c j u * G j u) (ball 0 ρ) := by
  have hsub1 : ball (0 : ℂ) ρ ⊆ ball 0 R' := ball_subset_ball hρR.le
  have hsub2 : ball (0 : ℂ) ρ ⊆ ball 0 r := ball_subset_ball hρr
  have hcl1 : closedBall (0 : ℂ) ρ ⊆ ball 0 R' := closedBall_subset_ball hρR
  have hcl2 : closedBall (0 : ℂ) ρ ⊆ closedBall 0 r := closedBall_subset_closedBall hρr
  refine ⟨?_, ?_⟩
  · apply DifferentiableOn.mul (hPf.mono hsub1)
    apply DifferentiableOn.fun_sum
    intro j _
    exact ((hc j).mono hsub1).mul ((hG j).mono hsub2)
  · rw [closure_ball _ hρ0.ne']
    apply ContinuousOn.mul (hPf.continuousOn.mono hcl1)
    apply continuousOn_finsetSum
    intro j _
    exact ((hc j).continuousOn.mono hcl1).mul ((hGc j).mono hcl2)

/-- **Theorem 1, second contact outside, end to end.**

Proof plan (≈ 350 lines). (1) Disk `closedBall 1 ρ₂` in `k`: Lemma 2(a) from `crudeLimb_valid`
(`c = 1`: `|1| + ρ₂`, `|1 - 1| + ρ₂`). (2) Branch `Bx` of `x^{γ+1}` on `ball 1 R'`,
`R' = min ρ₂ 1 > ρ` (`exists_branch_xLimb`, `R' ≤ 1`); `Bs k = k^{1/2}` principal
(`differentiableOn_sqrt_of_pos`). (3) `Pf u = -(Bx (1-u) * Bs (1-u)) / (2(γ+1))`,
`c j u = zetaC p (zLimb p (1-u)) (xLimb p (1-u)) j`; `R := splitR S Pf c J`,
`SL := splitL S Pf c J`, `SC := splitC S Pf c J` (`Contact/CertifiedPieces.lean:744-757`);
holomorphic on `ball 0 ρ`, continuous on `closedBall 0 ρ`
(`ConnectionSplit.diffContOnCl_serEval` at radius `r ≥ ρ`, `zLimb`, branches).
(4) `hMR hML hMC`: `norm_split_le S Pf c J` with `Pdag = PiStar γ X * √(1+ρ)`
(`‖Bx‖ = ‖xLimb‖^{γ+1} ≤ X^{γ+1}`, `‖Bs (1-u)‖ = ‖1-u‖^{1/2} ≤ √(1+ρ)`), `C j = Cbound p Z X j`
(`norm_zetaC_le` with `elemMax_zLimb`, `elemMax_xLimb`, `c = 1`, `σ = -1`), then the bounds
`Ab`, `Lb`, `Cb` (`Finset.sum_le_sum`, `Cbound_nonneg`, `pow_nonneg`).
(5) `hsplit`: `PlimbTruncC_ofReal` at `k = 1 - y` and `sum_eq_split` (`‖y‖ ≤ r`, `Re y > 0`),
real parts with `y^(m:ℂ) = (y^m : ℝ)` (`Complex.ofReal_cpow`), `Complex.ofReal_log`.
(6) `taylorCoeff R n = taylorR (secExtR …) n` etc. (`taylorCoeff_eq_ofReal_taylorR`; on real
`u`, `serEval a u = (serEvalR a u : ℂ)` by `Complex.ofReal_tsum`).
(7) `thm_contact_secondExt` with the code's endpoints (`jbound` kind 1: `slo = 1 - w`,
`shi = 1`): `zm = zLimbReal p 1 = 1 - p`, `zp = zLimbReal p (1 - w)` (`zLimbReal_anti`,
`zLimbReal_zero_one`; `p < 1 - p` from `p < 1/2`), `hrep` from `P_alpha_eq_PlimbSeries` and
`zLimbReal_mem_limb` (`0 < 1 - y < 1`); rewrite `EjLimb γ (xVar zm p) (zp^2 - p^2) 1 J` to
`jboundLimb γ p J (1 - w) 1` (`min_self`, `abs_of_pos`), `polyEval_ofReal_re`,
`cauchyBound_ofReal`. -/
theorem endToEnd_secondExt {γ p ρ ρ₂ r w SZ SX : ℝ} {J NR NL NC NB K : ℕ}
    {Ab Lb Cb : ℕ → ℝ} (S : ∀ j : ℕ, ConnectionSplit (Hfun γ j) (γ + 3 / 2 + (j : ℝ)) r)
    (hγ : 0 < γ) (hp : 0 < p) (hp1 : p < 1 / 2) (hw0 : 0 < w) (hwρ : w < ρ) (hρρ₂ : ρ < ρ₂)
    (hρ1 : ρ < 1) (hρr : ρ ≤ r) (hdW : crudeLimbDW p (1 + ρ₂) ρ₂ < 1) (hK : 0 < K)
    (hSZ : ∀ ℓ < K, ‖zLimb p (1 - samplePt ρ K ℓ)‖ ≤ SZ)
    (hSX : ∀ ℓ < K, ‖xLimb p (1 - samplePt ρ K ℓ)‖ ≤ SX)
    (hAb : ∀ j ≤ J, serHat (S j).a ρ ≤ Ab j) (hLb : ∀ j ≤ J, serHat (S j).bl ρ ≤ Lb j)
    (hCb : ∀ j ≤ J, serHat (S j).bc ρ ≤ Cb j) (hNR : NR ≤ NB) (hNL : NL ≤ NB) (hNC : NC ≤ NB)
    {y : ℝ} (hy0 : 0 < y) (hyw : y ≤ w) :
    let Z := elemMax SZ (crudeLimbZ p (1 + ρ₂) ρ₂) ρ ρ₂ K
    let X := elemMax SX (crudeLimbX p (1 + ρ₂) ρ₂) ρ ρ₂ K
    let Pd := PiStar γ X * Real.sqrt (1 + ρ)
    let MR := Pd * ∑ j ∈ range (J + 1), Cbound p Z X j * Ab j
    let ML := Pd * ∑ j ∈ range (J + 1), Cbound p Z X j * (ρ ^ j * Lb j)
    let MC := Pd * ∑ j ∈ range (J + 1), Cbound p Z X j * (ρ ^ j * Cb j)
    let fR := taylorR (secExtR γ p J (fun j => (S j).a))
    let fL := taylorR (secExtPow γ p J (fun j => (S j).bl))
    let fC := taylorR (secExtPow γ p J (fun j => (S j).bc))
    |P_alpha (2 * γ) (zLimbReal p (1 - y)) p -
        (polyR fR NR y + y ^ (γ + 3 / 2) * (polyR fL NL y * Real.log y + polyR fC NC y))| ≤
      jboundLimb γ p J (1 - w) 1 +
        (codeTail fR w NR NB MR ρ + Lstar (γ + 3 / 2) w * codeTail fL w NL NB ML ρ +
          w ^ (γ + 3 / 2) * codeTail fC w NC NB MC ρ) := by
  intro Z X Pd MR ML MC fR fL fC
  have hρ0 : 0 < ρ := lt_trans hw0 hwρ
  have hr0 : 0 < r := lt_of_lt_of_le hρ0 hρr
  have hp0 : 0 < p := hp
  have hp1' : p < 1 := by linarith
  have hp2 : p ^ 2 ≤ 1 := by nlinarith
  have hγ' : -1 < γ := by linarith
  have hw1 : w < 1 := by linarith
  have hρ₂0 : 0 ≤ ρ₂ := le_trans hρ0.le hρρ₂.le
  obtain ⟨R', hR'⟩ : ∃ R' : ℝ, R' = min ρ₂ 1 := ⟨_, rfl⟩
  have hR'ρ : ρ < R' := by rw [hR']; exact lt_min hρρ₂ hρ1
  have hR'1 : R' ≤ 1 := by rw [hR']; exact min_le_right _ _
  have hR'₂ : R' ≤ ρ₂ := by rw [hR']; exact min_le_left _ _
  have hdW1 : crudeLimbDW p (|(1 : ℝ)| + ρ₂) (|(1 : ℝ) - 1| + ρ₂) < 1 := by simpa using hdW
  -- the disk and the analytic branches of x^{γ+1} and of sqrt
  have hD : ∀ k ∈ ball ((1 : ℝ) : ℂ) R', 4 * p ^ 2 * ‖k‖ * ‖1 - k‖ < 1 := by
    intro k hk
    have hk2 : k ∈ closedBall ((1 : ℝ) : ℂ) ρ₂ :=
      closedBall_subset_closedBall hR'₂ (ball_subset_closedBall hk)
    exact (crudeLimb_valid hp0.le hρ₂0 hdW1 hk2).1
  obtain ⟨F, hFd, hFn, hFr⟩ :=
    exists_branch_xLimb (p := p) (γ := γ) (c := 1) (R := R') hp0 hp1' one_pos hR'1 hD
  have hsqD := differentiableOn_sqrt_of_pos (c := 1) (R := R') one_pos hR'1
  obtain ⟨Pf, hPfdef⟩ : ∃ Pf : ℂ → ℂ,
      Pf = fun u => -(F (1 - u) * (1 - u) ^ (1 / 2 : ℂ)) / (2 * ((γ : ℂ) + 1)) := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ → ℂ → ℂ,
      c = fun j u => zetaC p (zLimb p (1 - u)) (xLimb p (1 - u)) j := ⟨_, rfl⟩
  have hmapsto : Set.MapsTo (fun u : ℂ => 1 - u) (ball 0 R') (ball ((1 : ℝ) : ℂ) R') := by
    intro u hu
    show (1 - u) ∈ ball ((1 : ℝ) : ℂ) R'
    rw [mem_ball_zero_iff] at hu
    rw [Metric.mem_ball, Complex.dist_eq]
    have h : (1 - u) - ((1 : ℝ) : ℂ) = -u := by push_cast <;> ring
    rw [h, norm_neg]
    exact hu
  have hf1 : DifferentiableOn ℂ (fun u : ℂ => 1 - u) (ball 0 R') :=
    (differentiableOn_const (1 : ℂ)).sub differentiableOn_id
  have hPfD : DifferentiableOn ℂ Pf (ball 0 R') := by
    rw [hPfdef]
    apply DifferentiableOn.div_const
    apply DifferentiableOn.neg
    apply DifferentiableOn.mul
    · exact hFd.comp hf1 hmapsto
    · exact hsqD.comp hf1 hmapsto
  have hzD : DifferentiableOn ℂ (fun u : ℂ => zLimb p (1 - u)) (ball 0 R') :=
    (differentiableOn_zLimb hD).comp hf1 hmapsto
  have hxD : DifferentiableOn ℂ (fun u : ℂ => xLimb p (1 - u)) (ball 0 R') :=
    (hzD.const_mul (4 * (p : ℂ))).mul hf1
  have hcD : ∀ j, DifferentiableOn ℂ (c j) (ball 0 R') := by
    intro j
    rw [hcdef]
    show DifferentiableOn ℂ (fun u : ℂ => zetaC p (zLimb p (1 - u)) (xLimb p (1 - u)) j)
      (ball 0 R')
    cases j with
    | zero =>
      simp only [zetaC]
      fun_prop
    | succ j =>
      simp only [zetaC]
      fun_prop
  -- the complex-analytic pieces are holomorphic on the disk of radius ρ
  have hRdiff : DiffContOnCl ℂ (splitR S Pf c J) (ball 0 ρ) :=
    e2es_diffCont (G := fun j u => serEval (S j).a u) hρ0 hR'ρ hρr hPfD hcD
      (fun j => (e2es_serEval_diff hr0 (S j).summable_a).1)
      (fun j => (e2es_serEval_diff hr0 (S j).summable_a).2)
  have hLdiff : DiffContOnCl ℂ (splitL S Pf c J) (ball 0 ρ) :=
    e2es_diffCont (G := fun j u => u ^ j * serEval (S j).bl u) hρ0 hR'ρ hρr hPfD hcD
      (fun j => (e2es_pow_serEval hr0 (S j).summable_bl j).1)
      (fun j => (e2es_pow_serEval hr0 (S j).summable_bl j).2)
  have hCdiff : DiffContOnCl ℂ (splitC S Pf c J) (ball 0 ρ) :=
    e2es_diffCont (G := fun j u => u ^ j * serEval (S j).bc u) hρ0 hR'ρ hρr hPfD hcD
      (fun j => (e2es_pow_serEval hr0 (S j).summable_bc j).1)
      (fun j => (e2es_pow_serEval hr0 (S j).summable_bc j).2)
  -- real agreement on (-ρ, ρ)
  have hPfx : ∀ x : ℝ, |x| < R' → x < 1 →
      Pf (x : ℂ) = ((PiLimb γ (zLimbReal p (1 - x)) p : ℝ) : ℂ) := by
    intro x hx hx1
    rw [hPfdef]
    exact e2es_Pf_ofReal hp0 hp1' hFr hx hx1
  have hcx : ∀ x : ℝ, ∀ j : ℕ,
      c j (x : ℂ) = ((zetaCoeff (zLimbReal p (1 - x)) p j : ℝ) : ℂ) := by
    intro x j
    rw [hcdef]
    exact e2es_zeta_ofReal hp0 hp1' x j
  have hFfR : ∀ x : ℝ, |x| < ρ →
      splitR S Pf c J (x : ℂ) = ((secExtR γ p J (fun j => (S j).a) x : ℝ) : ℂ) := by
    intro x hx
    have hx1 : x < 1 := lt_of_le_of_lt (le_abs_self x) (lt_trans hx hρ1)
    have hxR : |x| < R' := lt_trans hx hR'ρ
    unfold splitR secExtR jSum
    rw [hPfx x hxR hx1]
    simp only [hcx, e2es_serEval_ofReal]
    push_cast <;> ring
  have hFfL : ∀ x : ℝ, |x| < ρ →
      splitL S Pf c J (x : ℂ) = ((secExtPow γ p J (fun j => (S j).bl) x : ℝ) : ℂ) := by
    intro x hx
    have hx1 : x < 1 := lt_of_le_of_lt (le_abs_self x) (lt_trans hx hρ1)
    have hxR : |x| < R' := lt_trans hx hR'ρ
    unfold splitL secExtPow jSum
    rw [hPfx x hxR hx1]
    simp only [hcx, e2es_serEval_ofReal]
    push_cast <;> ring
  have hFfC : ∀ x : ℝ, |x| < ρ →
      splitC S Pf c J (x : ℂ) = ((secExtPow γ p J (fun j => (S j).bc) x : ℝ) : ℂ) := by
    intro x hx
    have hx1 : x < 1 := lt_of_le_of_lt (le_abs_self x) (lt_trans hx hρ1)
    have hxR : |x| < R' := lt_trans hx hR'ρ
    unfold splitC secExtPow jSum
    rw [hPfx x hxR hx1]
    simp only [hcx, e2es_serEval_ofReal]
    push_cast <;> ring
  have hcR : ∀ n ≤ NB, taylorCoeff (splitR S Pf c J) n =
      ((taylorR (secExtR γ p J (fun j => (S j).a)) n : ℝ) : ℂ) :=
    fun n _ => taylorCoeff_eq_ofReal_taylorR (f := secExtR γ p J (fun j => (S j).a)) hρ0
      hRdiff.differentiableOn hFfR n
  have hcL : ∀ n ≤ NB, taylorCoeff (splitL S Pf c J) n =
      ((taylorR (secExtPow γ p J (fun j => (S j).bl)) n : ℝ) : ℂ) :=
    fun n _ => taylorCoeff_eq_ofReal_taylorR (f := secExtPow γ p J (fun j => (S j).bl)) hρ0
      hLdiff.differentiableOn hFfL n
  have hcC : ∀ n ≤ NB, taylorCoeff (splitC S Pf c J) n =
      ((taylorR (secExtPow γ p J (fun j => (S j).bc)) n : ℝ) : ℂ) :=
    fun n _ => taylorCoeff_eq_ofReal_taylorR (f := secExtPow γ p J (fun j => (S j).bc)) hρ0
      hCdiff.differentiableOn hFfC n
  -- majorants on |u| = ρ
  have hXb : ∀ u ∈ sphere (0 : ℂ) ρ, ‖xLimb p (1 - u)‖ ≤ X := by
    intro u hu
    have hS' : ∀ ℓ < K, ‖xLimb p (((1 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * samplePt ρ K ℓ)‖ ≤ SX := by
      intro ℓ hℓ
      have h := hSX ℓ hℓ
      rwa [show ((1 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * samplePt ρ K ℓ = 1 - samplePt ρ K ℓ by
        push_cast <;> ring]
    have h := elemMax_xLimb (c := 1) (σ := -1) (K := K) hp0.le (by norm_num) hK hρ0.le
      hρρ₂ hdW1 hS' u hu
    rw [show ((1 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * u = 1 - u by push_cast <;> ring] at h
    have e : crudeLimbX p (|(1 : ℝ)| + ρ₂) (|(1 : ℝ) - 1| + ρ₂) = crudeLimbX p (1 + ρ₂) ρ₂ := by
      norm_num
    rw [e] at h
    exact h
  have hZb : ∀ u ∈ sphere (0 : ℂ) ρ, ‖zLimb p (1 - u)‖ ≤ Z := by
    intro u hu
    have hS' : ∀ ℓ < K, ‖zLimb p (((1 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * samplePt ρ K ℓ)‖ ≤ SZ := by
      intro ℓ hℓ
      have h := hSZ ℓ hℓ
      rwa [show ((1 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * samplePt ρ K ℓ = 1 - samplePt ρ K ℓ by
        push_cast <;> ring]
    have h := elemMax_zLimb (c := 1) (σ := -1) (K := K) hp0.le (by norm_num) hK hρ0.le
      hρρ₂ hdW1 hS' u hu
    rw [show ((1 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * u = 1 - u by push_cast <;> ring] at h
    have e : crudeLimbZ p (|(1 : ℝ)| + ρ₂) (|(1 : ℝ) - 1| + ρ₂) = crudeLimbZ p (1 + ρ₂) ρ₂ := by
      norm_num
    rw [e] at h
    exact h
  have hX0 : 0 ≤ X := by
    have hmem : (ρ : ℂ) ∈ sphere (0 : ℂ) ρ := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    exact (norm_nonneg _).trans (hXb _ hmem)
  have hPd0 : 0 ≤ Pd := by
    show 0 ≤ PiStar γ X * Real.sqrt (1 + ρ)
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg hX0 _) (by linarith)) (Real.sqrt_nonneg _)
  have hPu : ∀ u ∈ sphere (0 : ℂ) ρ, ‖Pf u‖ ≤ Pd := by
    intro u hu
    have hu' : ‖u‖ = ρ := mem_sphere_zero_iff_norm.mp hu
    have hmem : (1 - u) ∈ ball ((1 : ℝ) : ℂ) R' := by
      rw [Metric.mem_ball, Complex.dist_eq]
      have h : (1 - u) - ((1 : ℝ) : ℂ) = -u := by push_cast <;> ring
      rw [h, norm_neg, hu']
      exact hR'ρ
    have hFb : ‖F (1 - u)‖ ≤ X ^ (γ + 1) := by
      rw [hFn _ hmem]
      exact Real.rpow_le_rpow (norm_nonneg _) (hXb u hu) (by linarith)
    have hsq : ‖(1 - u) ^ (1 / 2 : ℂ)‖ ≤ Real.sqrt (1 + ρ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_real,
        Real.sqrt_eq_rpow]
      apply Real.rpow_le_rpow (norm_nonneg _) _ (by norm_num)
      calc ‖1 - u‖ ≤ ‖(1 : ℂ)‖ + ‖u‖ := norm_sub_le _ _
        _ = 1 + ρ := by rw [norm_one, hu']
    have hden : ‖(2 : ℂ) * ((γ : ℂ) + 1)‖ = 2 * (γ + 1) := by
      have h : (2 : ℂ) * ((γ : ℂ) + 1) = ((2 * (γ + 1) : ℝ) : ℂ) := by push_cast <;> ring
      rw [h, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hX0' : 0 ≤ X ^ (γ + 1) := Real.rpow_nonneg hX0 _
    rw [hPfdef]
    show ‖-(F (1 - u) * (1 - u) ^ (1 / 2 : ℂ)) / (2 * ((γ : ℂ) + 1))‖ ≤
      PiStar γ X * Real.sqrt (1 + ρ)
    rw [norm_div, norm_neg, norm_mul, hden]
    unfold PiStar
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by linarith)]
    exact mul_le_mul hFb hsq (norm_nonneg _) hX0'
  have hcu : ∀ u ∈ sphere (0 : ℂ) ρ, ∀ j, j ≤ J → ‖c j u‖ ≤ Cbound p Z X j := by
    intro u hu j _
    rw [hcdef]
    exact norm_zetaC_le (hZb u hu) (hXb u hu) j
  have hmono : ∀ A B : ℕ → ℝ, (∀ j ≤ J, A j ≤ B j) →
      Pd * ∑ j ∈ Finset.range (J + 1), Cbound p Z X j * A j ≤
        Pd * ∑ j ∈ Finset.range (J + 1), Cbound p Z X j * B j := by
    intro A B hAB
    apply mul_le_mul_of_nonneg_left _ hPd0
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (hAB j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      (Cbound_nonneg hX0 j)
  have hnrm : ∀ u ∈ sphere (0 : ℂ) ρ, ‖splitR S Pf c J u‖ ≤ MR ∧
      ‖splitL S Pf c J u‖ ≤ ML ∧ ‖splitC S Pf c J u‖ ≤ MC := by
    intro u hu
    have hu' : ‖u‖ = ρ := mem_sphere_zero_iff_norm.mp hu
    obtain ⟨h1, h2, h3⟩ := norm_split_le (Pdag := Pd) S Pf c J (C := Cbound p Z X)
      (fun j => Cbound_nonneg hX0 j) hρ0.le hρr hu' (hPu u hu) (fun j hj => hcu u hu j hj)
    refine ⟨h1.trans (hmono (fun j => serHat (S j).a ρ) Ab (fun j hj => hAb j hj)), ?_, ?_⟩
    · exact h2.trans (hmono (fun j => ρ ^ j * serHat (S j).bl ρ) (fun j => ρ ^ j * Lb j)
        (fun j hj => mul_le_mul_of_nonneg_left (hLb j hj) (pow_nonneg hρ0.le j)))
    · exact h3.trans (hmono (fun j => ρ ^ j * serHat (S j).bc ρ) (fun j => ρ ^ j * Cb j)
        (fun j hj => mul_le_mul_of_nonneg_left (hCb j hj) (pow_nonneg hρ0.le j)))
  -- the splitting identity on the real segment (Theorem 1, second contact outside)
  have hyR : ‖(y : ℂ)‖ ≤ r := by
    rw [Complex.norm_real, Real.norm_of_nonneg hy0.le]; linarith
  have hyre : 0 < (y : ℂ).re := by rw [Complex.ofReal_re]; exact hy0
  have hyR' : |y| < R' := by rw [abs_of_pos hy0]; linarith
  have hmem1 : ((1 - y : ℝ) : ℂ) ∈ ball ((1 : ℝ) : ℂ) R' := by
    rw [Metric.mem_ball, Complex.dist_eq]
    have h : ((1 - y : ℝ) : ℂ) - ((1 : ℝ) : ℂ) = ((-y : ℝ) : ℂ) := by push_cast <;> ring
    rw [h, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    exact hyR'
  have hA := PlimbTruncC_ofReal (γ := γ) (p := p) hγ' hp0 hp1' J (Bx := F)
    (Bs := fun k => k ^ (1 / 2 : ℂ)) (k := 1 - y) (by linarith) (by linarith)
    (hFr (1 - y) hmem1) (e2es_sqrt_ofReal (by linarith))
  have hk1y : ((1 - y : ℝ) : ℂ) = 1 - (y : ℂ) := by push_cast <;> ring
  rw [hk1y] at hA
  have hL : PlimbTruncC γ p J F (fun k => k ^ (1 / 2 : ℂ)) (1 - (y : ℂ)) =
      Pf (y : ℂ) * ∑ j ∈ Finset.range (J + 1), c j (y : ℂ) * Hfun γ j (1 - (y : ℂ)) := by
    rw [hPfdef, hcdef]
    rfl
  have hsum_eq := sum_eq_split S Pf c J (u := (y : ℂ)) hyR hyre
  have hsplit : PlimbTrunc γ (zLimbReal p (1 - y)) p J = (splitR S Pf c J (y : ℂ)).re +
      y ^ (γ + 3 / 2) * ((splitL S Pf c J (y : ℂ)).re * Real.log y +
        (splitC S Pf c J (y : ℂ)).re) := by
    rw [hA, hL, hsum_eq, Complex.add_re, ← Complex.ofReal_cpow hy0.le,
      ← Complex.ofReal_log hy0.le]
    congr 1
    simp [Complex.mul_re, Complex.add_re]
  -- the P_alpha representation and the endpoints
  have hy1 : y < 1 := by linarith
  have hk0 : 0 < 1 - y := by linarith
  have hk1 : 1 - y < 1 := by linarith
  have hzm1 := zLimbReal_mem_limb hp0 hp1' hk0 hk1
  have hrep : P_alpha (2 * γ) (zLimbReal p (1 - y)) p = PlimbSeries γ (zLimbReal p (1 - y)) p :=
    P_alpha_eq_PlimbSeries hγ hp0 (by linarith [hzm1.1]) hzm1.1 hzm1.2
  have hzm : p < zLimbReal p 1 := by
    rw [(zLimbReal_zero_one hp0.le hp1'.le).2]; linarith
  have hzm_le : zLimbReal p 1 ≤ zLimbReal p (1 - y) :=
    zLimbReal_anti hp0.le hp1' (by linarith)
  have hz_le : zLimbReal p (1 - y) ≤ zLimbReal p (1 - w) :=
    zLimbReal_anti hp0.le hp1' (by linarith)
  have key := thm_contact_secondExt (γ := γ) (p := p) (zm := zLimbReal p 1)
    (zp := zLimbReal p (1 - w)) (w := w) (ρ := ρ) (MR := MR) (ML := ML) (MC := MC)
    (J := J) (NR := NR) (NL := NL) (NC := NC) (NB := NB) (R := splitR S Pf c J)
    (SL := splitL S Pf c J) (SC := splitC S Pf c J)
    (fR := fun n => ((taylorR (secExtR γ p J (fun j => (S j).a)) n : ℝ) : ℂ))
    (fL := fun n => ((taylorR (secExtPow γ p J (fun j => (S j).bl)) n : ℝ) : ℂ))
    (fC := fun n => ((taylorR (secExtPow γ p J (fun j => (S j).bc)) n : ℝ) : ℂ))
    hγ' hp0 hp1 (y := y) hrep hzm hzm_le hz_le hw0 hw1 hwρ hRdiff hLdiff hCdiff
    (fun u hu => (hnrm u hu).1) (fun u hu => (hnrm u hu).2.1) (fun u hu => (hnrm u hu).2.2)
    hcR hcL hcC hNR hNL hNC hy0 hyw hsplit
  simp only [polyEval_ofReal_re, cauchyBound_ofReal, add_zero] at key
  have hQ : 0 ≤ zLimbReal p (1 - w) * zLimbReal p (1 - w) - p * p := by
    have hzw := zLimbReal_mem_limb hp0 hp1' (by linarith : (0 : ℝ) < 1 - w)
      (by linarith : 1 - w < 1)
    nlinarith [hzw.1]
  have hE : EjLimb γ (xVar (zLimbReal p 1) p) (zLimbReal p (1 - w) ^ 2 - p ^ 2) 1 J =
      jboundLimb γ p J (1 - w) 1 := by
    have hzw := zLimbReal_mem_limb hp0 hp1' (by linarith : (0 : ℝ) < 1 - w)
      (by linarith : 1 - w < 1)
    have hz1 : zLimbReal p 1 = 1 - p := (zLimbReal_zero_one hp0.le hp1'.le).2
    have hx0 : 1 - (zLimbReal p 1 - p) ^ 2 ≠ 0 := by
      rw [hz1]
      have : 0 < 1 - (1 - p - p) ^ 2 := by nlinarith
      exact this.ne'
    have hg : γ + 1 ≠ 0 := by linarith
    unfold EjLimb
    rw [show xVar (zLimbReal p 1) p = 1 - (zLimbReal p 1 - p) ^ 2 from rfl]
    simp only [jboundLimb, min_self, Real.sqrt_one, one_mul]
    rw [abs_of_nonneg hQ]
    field_simp
  rw [hE] at key
  exact key

/-- Non-vacuity: a splitting family exists for every `γ > 0` (non-integer and integer
`γ + 3/2`), and the disk condition holds for typical parameters (`p = 1/10`, `ρ₂ = 0.3`).

Proof plan: by cases on `∃ m : ℕ, γ + 3/2 = m`: `connectionSplit_Hfun_nat` /
`connectionSplit_Hfun_nonint` (for the latter, `γ + 3/2 ≠ k` for all `k : ℤ`: a negative
integer is impossible since `γ + 3/2 > 0`, a natural one is excluded); `norm_num
[crudeLimbDW]`. -/
theorem endToEnd_secondExt_hyps_satisfiable {γ : ℝ} (hγ : 0 < γ) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    Nonempty (∀ j : ℕ, ConnectionSplit (Hfun γ j) (γ + 3 / 2 + (j : ℝ)) r) ∧
      crudeLimbDW (1 / 10) (1 + 3 / 10) (3 / 10) < 1 := by
  refine ⟨?_, by norm_num [crudeLimbDW]⟩
  by_cases hm : ∃ m : ℕ, γ + 3 / 2 = (m : ℝ)
  · obtain ⟨m, hm⟩ := hm
    exact ⟨fun j => connectionSplit_Hfun_nat hγ m hm j hr0 hr1⟩
  · refine ⟨fun j => connectionSplit_Hfun_nonint hγ j hr0 hr1 ?_⟩
    intro k hk
    apply hm
    have hk0 : (0 : ℤ) < k := by
      have : (0 : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast this
    refine ⟨k.toNat, ?_⟩
    have h2 : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk0.le
    rw [hk]
    exact_mod_cast h2.symm

end Pizzetti.Cert
