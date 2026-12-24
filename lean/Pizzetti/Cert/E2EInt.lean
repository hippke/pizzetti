import Pizzetti.Cert.CodeGeom

/-!
# Group C, package E2EInt: Theorem 1 end to end, pieces C and MI (audit item 5)

Supplement Theorem `thm:contact` and its proof, inside the disk: second contact
(`y' = 1 - κ ∈ (0, w]`, Eq. `eq:cc`, l. 331-335) and the inner middle pieces
(`κ = κ₀ + t`, `|t| ≤ w`, l. 329-330 and Eq. `eq:Eneta`). Discharges the hypotheses of
`Pizzetti.Contact.thm_contact_secondInt` / `thm_contact_middleKappa`
(`Contact/CertifiedPieces.lean:942, 882`) for the explicit functions of the code
(`_do_piece` kinds 2 and 4, `far_M`, `_g_shift`, `elem_max`, `jbound`, `_tail`).
Both use a connection splitting `S j` of `𝓕_j = π G_j` (audit item 4; instances
`Pizzetti.Cert.connectionSplit_piGfun_nonint`, `connectionSplit_piGfun_nat` in package
`GSplit`; this file does not depend on them).

* C (kind 2): `P = X^{γ+1}/(2(γ+1))` (`Π† = Π*` inside), `M_R = P ∑ C_j Â_j(ρ)`,
  `M_L = P ∑ C_j ρ^j B̂_{l,j}(ρ)`, `M_C = P ∑ C_j ρ^j B̂_{c,j}(ρ)`.
* MI (kind 4): `M = π Π* ∑ C_j` (Lemma 4(c), `|1 - κ| ≤ 1 - κ₀ + ρ ≤ 1`),
  `η = Π* ∑ C_j [Â_j^{>n_t}(r_y) + r_y^{m+j}(Λ B̂_{l,j}^{>n_t}(r_y) + B̂_{c,j}^{>n_t}(r_y))]`,
  `r_y = 1 - κ₀ + ρ`, `Λ = max(|ln(1-κ₀-ρ)|, |ln r_y|) + π/2` (`_proven.py:419-437`).

The code's `nt` equals `nt + 1` here. Coefficient generation (item 16) and floating-point
rounding are out of scope.
-/

set_option autoImplicit false

noncomputable section

open Complex Metric Set Finset Pizzetti Pizzetti.Contact

namespace Pizzetti.Cert

/-! ### Helpers (the pattern of `E2ESecondExt` and `E2EFirst`, adapted to the interior) -/

private lemma e2ei_serEval_ofReal (a : ℕ → ℝ) (x : ℝ) :
    serEval a (x : ℂ) = ((serEvalR a x : ℝ) : ℂ) := by
  unfold serEval serEvalR
  rw [Complex.ofReal_tsum]
  exact tsum_congr fun n => by push_cast <;> ring

private lemma e2ei_serEval_diff {a : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : Summable (fun n => |a n| * r ^ n)) :
    DifferentiableOn ℂ (serEval a) (ball 0 r) ∧ ContinuousOn (serEval a) (closedBall 0 r) := by
  have h := ConnectionSplit.diffContOnCl_serEval (r := r) ha
  refine ⟨h.differentiableOn, ?_⟩
  have h2 := h.continuousOn
  rwa [closure_ball _ hr.ne'] at h2

private lemma e2ei_pow_serEval {a : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : Summable (fun n => |a n| * r ^ n)) (j : ℕ) :
    DifferentiableOn ℂ (fun u : ℂ => u ^ j * serEval a u) (ball 0 r) ∧
      ContinuousOn (fun u : ℂ => u ^ j * serEval a u) (closedBall 0 r) := by
  obtain ⟨hd, hc⟩ := e2ei_serEval_diff hr ha
  exact ⟨(differentiableOn_id.pow j).mul hd, (continuousOn_id.pow j).mul hc⟩

private lemma e2ei_diffCont {Pf : ℂ → ℂ} {c G : ℕ → ℂ → ℂ} {J : ℕ} {ρ R' r : ℝ}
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

private lemma e2ei_zeta_diff {p : ℝ} {f g : ℂ → ℂ} {x : ℂ} (hf : DifferentiableAt ℂ f x)
    (hg : DifferentiableAt ℂ g x) (j : ℕ) :
    DifferentiableAt ℂ (fun u => zetaC p (f u) (g u) j) x := by
  cases j with
  | zero => simp only [zetaC]; fun_prop
  | succ j => simp only [zetaC]; fun_prop

/-- Real value of the interior `x = 4pz/κ` at a real `κ > 0`. -/
private lemma e2ei_xInt_ofReal {p κ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hκ0 : 0 < κ) :
    xInt p (κ : ℂ) = ((xVar (zIntReal p κ) p : ℝ) : ℂ) := by
  have hp2 : p ^ 2 ≤ 1 := by nlinarith
  have hz := zInt_ofReal hp2 κ
  have hκv := kappaVar_zIntReal hp0 hp1 hκ0
  have hxne : xVar (zIntReal p κ) p ≠ 0 := by
    intro h
    unfold kappaVar at hκv
    rw [h, div_zero] at hκv
    linarith
  have hxv : xVar (zIntReal p κ) p * κ = 4 * zIntReal p κ * p := by
    unfold kappaVar at hκv
    rw [div_eq_iff hxne] at hκv
    linear_combination -hκv
  have h2 : xVar (zIntReal p κ) p = 4 * zIntReal p κ * p / κ := by
    rw [eq_div_iff hκ0.ne']
    exact hxv
  unfold xInt
  rw [hz, h2]
  push_cast
  ring

/-- Real value of the prefactor `-(Bx(1-x))/(2(γ+1))` with the real branch. -/
private lemma e2ei_Pf_ofReal {γ p R' x : ℝ}
    {F : ℂ → ℂ} (hFr : ∀ k : ℝ, (k : ℂ) ∈ ball ((1 : ℝ) : ℂ) R' →
      F k = ((xVar (zIntReal p k) p ^ (γ + 1) : ℝ) : ℂ))
    (hx : |x| < R') :
    -(F (1 - (x : ℂ))) / (2 * ((γ : ℂ) + 1)) = ((PiInt γ (zIntReal p (1 - x)) p : ℝ) : ℂ) := by
  have hk : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast <;> ring
  have hmem : ((1 - x : ℝ) : ℂ) ∈ ball ((1 : ℝ) : ℂ) R' := by
    rw [Metric.mem_ball, Complex.dist_eq]
    have h : ((1 - x : ℝ) : ℂ) - ((1 : ℝ) : ℂ) = ((-x : ℝ) : ℂ) := by push_cast <;> ring
    rw [h, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    exact hx
  rw [hk, hFr (1 - x) hmem]
  unfold PiInt
  push_cast
  ring

/-- Summability at a smaller radius. -/
private lemma e2ei_summable_mono {a : ℕ → ℝ} {r ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρr : ρ ≤ r)
    (ha : Summable (fun n => |a n| * r ^ n)) : Summable (fun n => |a n| * ρ ^ n) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hρ0 n))
    (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 hρr n) (abs_nonneg _)) ha

/-- The splitting restricted to a smaller radius `ry`: its tail bound at radius `ry`. -/
private lemma e2ei_norm_sub_trunc_restrict {F : ℂ → ℂ} {μ r ry : ℝ} (S : ConnectionSplit F μ r)
    (hry0 : 0 < ry) (hryr : ry ≤ r) (nt : ℕ) (hμ : 0 ≤ μ) {y : ℂ} (hy : ‖y‖ ≤ ry)
    (hre : 0 < y.re) {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : ‖Complex.log y‖ ≤ Λ) :
    ‖F (1 - y) - S.trunc nt y‖ ≤
      serTail S.a nt ry + ry ^ μ * (Λ * serTail S.bl nt ry + serTail S.bc nt ry) := by
  let S' : ConnectionSplit F μ ry :=
    { a := S.a, bl := S.bl, bc := S.bc,
      summable_a := e2ei_summable_mono hry0.le hryr S.summable_a,
      summable_bl := e2ei_summable_mono hry0.le hryr S.summable_bl,
      summable_bc := e2ei_summable_mono hry0.le hryr S.summable_bc,
      eq := fun y hy hre => S.eq y (hy.trans hryr) hre }
  exact S'.norm_sub_trunc_le nt hμ hy hre hΛ0 hΛ

/-- The truncation at a real point `1 - κ > 0` is the real truncated connection form. -/
private lemma e2ei_trunc_ofReal {F : ℂ → ℂ} {μ r : ℝ} (S : ConnectionSplit F μ r) (nt : ℕ)
    {y : ℝ} (hy : 0 < y) :
    S.trunc nt ((y : ℝ) : ℂ) = ((splitTruncR S.a S.bl S.bc μ nt y : ℝ) : ℂ) := by
  unfold ConnectionSplit.trunc splitTruncR serTrunc serTruncR
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_cpow hy.le, Complex.ofReal_log hy.le]

/-- Differentiability of the truncated connection form in its argument (`Re y > 0`). -/
private lemma e2ei_diffAt_trunc {μ r : ℝ} {F : ℂ → ℂ} (S : ConnectionSplit F μ r) (nt : ℕ)
    {y : ℂ} (hy : y ∈ slitPlane) :
    DifferentiableAt ℂ (fun y : ℂ => S.trunc nt y) y := by
  have hlog : DifferentiableAt ℂ Complex.log y := Complex.differentiableAt_log hy
  have hpow : DifferentiableAt ℂ (fun y : ℂ => y ^ (μ : ℂ)) y :=
    DifferentiableAt.cpow differentiableAt_id (differentiableAt_const _) hy
  have hS : ∀ b : ℕ → ℝ, DifferentiableAt ℂ (fun y : ℂ => serTrunc b nt y) y := fun b => by
    unfold serTrunc; fun_prop
  unfold ConnectionSplit.trunc
  exact (hS S.a).add (hpow.mul (((hS S.bl).mul hlog).add (hS S.bc)))

/-- Differentiability of the interior `P_{γ,J}` (exact, `Bx` branch and `π G_j`). -/
private lemma e2ei_diffAt_PintTruncC {γ p : ℝ} (J : ℕ) {Bx : ℂ → ℂ} {κ : ℂ}
    (hBx : DifferentiableAt ℂ Bx κ) (hz : DifferentiableAt ℂ (zInt p) κ)
    (hx : DifferentiableAt ℂ (xInt p) κ) (hG : ∀ j, DifferentiableAt ℂ (Gfun γ j) κ) :
    DifferentiableAt ℂ (fun v => PintTruncC γ p J Bx v) κ := by
  show DifferentiableAt ℂ (fun v => -(Bx v) / (2 * ((γ : ℂ) + 1)) *
    ∑ j ∈ range (J + 1), zetaC p (zInt p v) (xInt p v) j * ((Real.pi : ℂ) * Gfun γ j v)) κ
  refine ((hBx.neg).div_const _).mul (DifferentiableAt.fun_sum fun j _ => ?_)
  exact (e2ei_zeta_diff hz hx j).mul ((differentiableAt_const _).mul (hG j))

/-- Differentiability of the interior truncated function `F̃` (`(S j).trunc` at `1 - κ`). -/
private lemma e2ei_diffAt_Gt {γ p r : ℝ} (S : ∀ j : ℕ, ConnectionSplit
      (fun κ : ℂ => (Real.pi : ℂ) * Gfun γ j κ) (γ + 3 / 2 + (j : ℝ)) r)
    (J nt : ℕ) {Bx : ℂ → ℂ} {κ : ℂ}
    (hBx : DifferentiableAt ℂ Bx κ) (hz : DifferentiableAt ℂ (zInt p) κ)
    (hx : DifferentiableAt ℂ (xInt p) κ) (hs : 1 - κ ∈ slitPlane) :
    DifferentiableAt ℂ (fun κ' : ℂ => -(Bx κ') / (2 * ((γ : ℂ) + 1)) *
      ∑ j ∈ range (J + 1), zetaC p (zInt p κ') (xInt p κ') j * (S j).trunc nt (1 - κ')) κ := by
  refine ((hBx.neg).div_const _).mul (DifferentiableAt.fun_sum fun j _ => ?_)
  exact (e2ei_zeta_diff hz hx j).mul
    ((e2ei_diffAt_trunc (S j) nt hs).comp κ (by fun_prop))

/-- Composition with a translation `v ↦ k₀ + v`. -/
private lemma e2ei_diffAt_shift {G : ℂ → ℂ} {k₀ : ℝ} {v : ℂ}
    (hG : DifferentiableAt ℂ G ((k₀ : ℂ) + v)) :
    DifferentiableAt ℂ (fun v : ℂ => G ((k₀ : ℂ) + v)) v :=
  hG.comp v (by fun_prop)

private lemma e2ei_slit_shift {κ₀ : ℝ} {v : ℂ} (hv : ‖v‖ < 1 - κ₀) :
    (1 - ((κ₀ : ℂ) + v)) ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have h : |v.re| < 1 - κ₀ := lt_of_le_of_lt (Complex.abs_re_le_norm v) hv
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re]
  linarith [(abs_lt.1 h).2]

/-- Linearity of the Taylor coefficients for functions holomorphic near `0`. -/
private lemma e2ei_taylorCoeff_sub {F G : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hF : DifferentiableOn ℂ F (ball 0 ρ)) (hG : DifferentiableOn ℂ G (ball 0 ρ)) (n : ℕ) :
    taylorCoeff (F - G) n = taylorCoeff F n - taylorCoeff G n := by
  have hb : ball (0 : ℂ) ρ ∈ nhds (0 : ℂ) := Metric.ball_mem_nhds 0 hρ
  have hFa : AnalyticAt ℂ F 0 := hF.analyticAt hb
  have hGa : AnalyticAt ℂ G 0 := hG.analyticAt hb
  unfold taylorCoeff
  rw [iteratedDeriv_sub (n := n) hFa.contDiffAt hGa.contDiffAt]
  ring

/-- **Theorem 1, second contact inside, end to end** (`_do_piece` kind 2, one exponent).

Proof plan (≈ 350 lines). (1) Disk `closedBall 1 ρ₂` in `κ`: `crudeInt_valid (cen := 1)` gives
`Re V > 0`, `κ ≠ 0`, crude bounds; `hReV : ∀ v ∈ Icc (-1) 1, 0 < reVBracket p 1 ρ₂ v` from
`crudeIntRemin_le_reVBracket`. (2) Branch `Bx` of `x^{γ+1}`: `exists_branch_xInt (κ₀ := 1)
(r := ρ₂)` (`ρ₂ ≤ 1`). (3) `Pf u = -(Bx (1-u))/(2(γ+1))`,
`c j u = zetaC p (zInt p (1-u)) (xInt p (1-u)) j`, `Fj j = fun κ => π * Gfun γ j κ`;
`R := splitR S Pf c J`, `SL := splitL …`, `SC := splitC …`; holomorphy as in
`endToEnd_secondExt` (`differentiableAt_zInt`, `ConnectionSplit.diffContOnCl_serEval`).
(4) `norm_split_le` with `Pdag = PiStar γ X`, `Z`, `X` from `elemMax_zInt`, `elemMax_xInt`
(`cen = 1`, `σ = -1`). (5) `hsplit` from `PintTruncC_ofReal` at `κ = 1 - y` (the sum there is
`∑ zetaC … * (π * Gfun γ j κ)`, i.e. `Fj j (1 - y)`) and `sum_eq_split`.
(6) Taylor coefficients via `taylorCoeff_eq_ofReal_taylorR` (real agreement on `(-ρ, ρ)`:
`zInt_ofReal`, `xInt` real, branch real values, `Complex.ofReal_tsum`).
(7) `thm_contact_secondInt` with `zm = zIntReal p (1 - w)` (`hzlo`), `zp = 1 - p`
(`zIntReal_mono`, `zIntReal_one_and_lt`), `hrep` from `P_alpha_eq_PintSeries`
(`p < z` by `hzlo` and monotonicity, `z + p < 1` by `zIntReal_one_and_lt`); rewrite
`EjInt … = jboundInt γ p J (1 - w) 1` (`if_neg (lt_irrefl 1)`, `abs_of_pos`). -/
theorem endToEnd_secondInt {γ p ρ ρ₂ r w SZ SX : ℝ} {J NR NL NC NB K : ℕ}
    {Ab Lb Cb : ℕ → ℝ}
    (S : ∀ j : ℕ, ConnectionSplit (fun κ => (Real.pi : ℂ) * Gfun γ j κ) (γ + 3 / 2 + (j : ℝ)) r)
    (hγ : 0 < γ) (hp : 0 < p) (hp1 : p < 1 / 2) (hw0 : 0 < w) (hwρ : w < ρ) (hρρ₂ : ρ < ρ₂)
    (hρ₂1 : ρ₂ < 1) (hρr : ρ ≤ r) (hrem : 0 < crudeIntRemin p 1 ρ₂) (hK : 0 < K)
    (hSZ : ∀ ℓ < K, ‖zInt p (1 - samplePt ρ K ℓ)‖ ≤ SZ)
    (hSX : ∀ ℓ < K, ‖xInt p (1 - samplePt ρ K ℓ)‖ ≤ SX)
    (hzlo : p < zIntReal p (1 - w))
    (hAb : ∀ j ≤ J, serHat (S j).a ρ ≤ Ab j) (hLb : ∀ j ≤ J, serHat (S j).bl ρ ≤ Lb j)
    (hCb : ∀ j ≤ J, serHat (S j).bc ρ ≤ Cb j) (hNR : NR ≤ NB) (hNL : NL ≤ NB) (hNC : NC ≤ NB)
    {y : ℝ} (hy0 : 0 < y) (hyw : y ≤ w) :
    let Z := elemMax SZ (crudeIntZ p 1 ρ₂) ρ ρ₂ K
    let X := elemMax SX (crudeIntX p 1 ρ₂) ρ ρ₂ K
    let Pd := PiStar γ X
    let MR := Pd * ∑ j ∈ range (J + 1), Cbound p Z X j * Ab j
    let ML := Pd * ∑ j ∈ range (J + 1), Cbound p Z X j * (ρ ^ j * Lb j)
    let MC := Pd * ∑ j ∈ range (J + 1), Cbound p Z X j * (ρ ^ j * Cb j)
    let fR := taylorR (secIntR γ p J (fun j => (S j).a))
    let fL := taylorR (secIntPow γ p J (fun j => (S j).bl))
    let fC := taylorR (secIntPow γ p J (fun j => (S j).bc))
    |P_alpha (2 * γ) (zIntReal p (1 - y)) p -
        (polyR fR NR y + y ^ (γ + 3 / 2) * (polyR fL NL y * Real.log y + polyR fC NC y))| ≤
      jboundInt γ p J (1 - w) 1 +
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
  have hρ1 : ρ < 1 := lt_trans hρρ₂ hρ₂1
  have hρ₂0 : 0 < ρ₂ := lt_trans hρ0 hρρ₂
  have hkmin : (0 : ℝ) < 1 - ρ₂ := by linarith
  -- the disk around `1` and the analytic branch of `x^{γ+1}`
  have hReV : ∀ v ∈ Icc (-1 : ℝ) 1, 0 < reVBracket p 1 ρ₂ v :=
    fun v hv => lt_of_lt_of_le hrem (crudeIntRemin_le_reVBracket hρ₂0 hv)
  obtain ⟨F, hFd, hFn, hFr⟩ :=
    exists_branch_xInt (p := p) (γ := γ) (κ₀ := 1) (r := ρ₂) hp0 hp1' one_pos hρ₂0 hρ₂1.le hReV
  have hval : ∀ κ ∈ ball ((1 : ℝ) : ℂ) ρ₂,
      0 < (VInt p κ).re ∧ κ ≠ 0 ∧ ‖zInt p κ‖ ≤ crudeIntZ p 1 ρ₂ ∧ ‖xInt p κ‖ ≤ crudeIntX p 1 ρ₂ :=
    fun κ hκ => crudeInt_valid hp0.le hp1'.le hρ₂0 hkmin hrem (ball_subset_closedBall hκ)
  have hzi : ∀ κ ∈ ball ((1 : ℝ) : ℂ) ρ₂, DifferentiableAt ℂ (zInt p) κ :=
    fun κ hκ => differentiableAt_zInt (hval κ hκ).1 (hval κ hκ).2.1
  have hxi : ∀ κ ∈ ball ((1 : ℝ) : ℂ) ρ₂, DifferentiableAt ℂ (xInt p) κ := by
    intro κ hκ
    unfold xInt
    exact ((differentiableAt_const (4 * (p : ℂ))).mul (hzi κ hκ)).div differentiableAt_id
      (hval κ hκ).2.1
  obtain ⟨Pf, hPfdef⟩ : ∃ Pf : ℂ → ℂ,
      Pf = fun u => -(F (1 - u)) / (2 * ((γ : ℂ) + 1)) := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ → ℂ → ℂ,
      c = fun j u => zetaC p (zInt p (1 - u)) (xInt p (1 - u)) j := ⟨_, rfl⟩
  have hmapsto : Set.MapsTo (fun u : ℂ => 1 - u) (ball 0 ρ₂) (ball ((1 : ℝ) : ℂ) ρ₂) := by
    intro u hu
    show (1 - u) ∈ ball ((1 : ℝ) : ℂ) ρ₂
    rw [mem_ball_zero_iff] at hu
    rw [Metric.mem_ball, Complex.dist_eq]
    have h : (1 - u) - ((1 : ℝ) : ℂ) = -u := by push_cast <;> ring
    rw [h, norm_neg]
    exact hu
  have hf1 : DifferentiableOn ℂ (fun u : ℂ => 1 - u) (ball 0 ρ₂) :=
    (differentiableOn_const (1 : ℂ)).sub differentiableOn_id
  have hPfD : DifferentiableOn ℂ Pf (ball 0 ρ₂) := by
    rw [hPfdef]
    apply DifferentiableOn.div_const
    apply DifferentiableOn.neg
    exact hFd.comp hf1 hmapsto
  have hzU : ∀ u ∈ ball (0 : ℂ) ρ₂, DifferentiableAt ℂ (fun u : ℂ => zInt p (1 - u)) u :=
    fun u hu => (hzi (1 - u) (hmapsto hu)).comp u (by fun_prop)
  have hxU : ∀ u ∈ ball (0 : ℂ) ρ₂, DifferentiableAt ℂ (fun u : ℂ => xInt p (1 - u)) u :=
    fun u hu => (hxi (1 - u) (hmapsto hu)).comp u (by fun_prop)
  have hcD : ∀ j, DifferentiableOn ℂ (c j) (ball 0 ρ₂) := by
    intro j
    rw [hcdef]
    show DifferentiableOn ℂ (fun u : ℂ => zetaC p (zInt p (1 - u)) (xInt p (1 - u)) j)
      (ball 0 ρ₂)
    intro u hu
    exact (e2ei_zeta_diff (hzU u hu) (hxU u hu) j).differentiableWithinAt
  -- holomorphy of the three pieces on the disk of radius `ρ`
  have hRdiff : DiffContOnCl ℂ (splitR S Pf c J) (ball 0 ρ) :=
    e2ei_diffCont (G := fun j u => serEval (S j).a u) hρ0 hρρ₂ hρr hPfD hcD
      (fun j => (e2ei_serEval_diff hr0 (S j).summable_a).1)
      (fun j => (e2ei_serEval_diff hr0 (S j).summable_a).2)
  have hLdiff : DiffContOnCl ℂ (splitL S Pf c J) (ball 0 ρ) :=
    e2ei_diffCont (G := fun j u => u ^ j * serEval (S j).bl u) hρ0 hρρ₂ hρr hPfD hcD
      (fun j => (e2ei_pow_serEval hr0 (S j).summable_bl j).1)
      (fun j => (e2ei_pow_serEval hr0 (S j).summable_bl j).2)
  have hCdiff : DiffContOnCl ℂ (splitC S Pf c J) (ball 0 ρ) :=
    e2ei_diffCont (G := fun j u => u ^ j * serEval (S j).bc u) hρ0 hρρ₂ hρr hPfD hcD
      (fun j => (e2ei_pow_serEval hr0 (S j).summable_bc j).1)
      (fun j => (e2ei_pow_serEval hr0 (S j).summable_bc j).2)
  -- real agreement on `(-ρ, ρ)`
  have hPfx : ∀ x : ℝ, |x| < ρ₂ → Pf (x : ℂ) = ((PiInt γ (zIntReal p (1 - x)) p : ℝ) : ℂ) := by
    intro x hx
    rw [hPfdef]
    exact e2ei_Pf_ofReal hFr hx
  have hcx : ∀ x : ℝ, x < 1 → ∀ j : ℕ,
      c j (x : ℂ) = ((zetaCoeff (zIntReal p (1 - x)) p j : ℝ) : ℂ) := by
    intro x hx1 j
    rw [hcdef]
    show zetaC p (zInt p (1 - (x : ℂ))) (xInt p (1 - (x : ℂ))) j = _
    have hk : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast <;> ring
    rw [hk, zInt_ofReal hp2, e2ei_xInt_ofReal hp0 hp1' (by linarith : (0 : ℝ) < 1 - x)]
    exact zetaC_ofReal p _ j
  have hFfR : ∀ x : ℝ, |x| < ρ → splitR S Pf c J (x : ℂ) =
      ((secIntR γ p J (fun j => (S j).a) x : ℝ) : ℂ) := by
    intro x hx
    have hx1 : x < 1 := lt_of_le_of_lt (le_abs_self x) (lt_trans hx hρ1)
    have hxR : |x| < ρ₂ := lt_trans hx hρρ₂
    unfold splitR secIntR jSum
    rw [hPfx x hxR]
    simp only [hcx x hx1, e2ei_serEval_ofReal]
    push_cast
    ring
  have hFfL : ∀ x : ℝ, |x| < ρ → splitL S Pf c J (x : ℂ) =
      ((secIntPow γ p J (fun j => (S j).bl) x : ℝ) : ℂ) := by
    intro x hx
    have hx1 : x < 1 := lt_of_le_of_lt (le_abs_self x) (lt_trans hx hρ1)
    have hxR : |x| < ρ₂ := lt_trans hx hρρ₂
    unfold splitL secIntPow jSum
    rw [hPfx x hxR]
    simp only [hcx x hx1, e2ei_serEval_ofReal]
    push_cast
    ring
  have hFfC : ∀ x : ℝ, |x| < ρ → splitC S Pf c J (x : ℂ) =
      ((secIntPow γ p J (fun j => (S j).bc) x : ℝ) : ℂ) := by
    intro x hx
    have hx1 : x < 1 := lt_of_le_of_lt (le_abs_self x) (lt_trans hx hρ1)
    have hxR : |x| < ρ₂ := lt_trans hx hρρ₂
    unfold splitC secIntPow jSum
    rw [hPfx x hxR]
    simp only [hcx x hx1, e2ei_serEval_ofReal]
    push_cast
    ring
  have hcR : ∀ n ≤ NB, taylorCoeff (splitR S Pf c J) n =
      ((taylorR (secIntR γ p J (fun j => (S j).a)) n : ℝ) : ℂ) :=
    fun n _ => taylorCoeff_eq_ofReal_taylorR (f := secIntR γ p J (fun j => (S j).a)) hρ0
      hRdiff.differentiableOn hFfR n
  have hcL : ∀ n ≤ NB, taylorCoeff (splitL S Pf c J) n =
      ((taylorR (secIntPow γ p J (fun j => (S j).bl)) n : ℝ) : ℂ) :=
    fun n _ => taylorCoeff_eq_ofReal_taylorR (f := secIntPow γ p J (fun j => (S j).bl)) hρ0
      hLdiff.differentiableOn hFfL n
  have hcC : ∀ n ≤ NB, taylorCoeff (splitC S Pf c J) n =
      ((taylorR (secIntPow γ p J (fun j => (S j).bc)) n : ℝ) : ℂ) :=
    fun n _ => taylorCoeff_eq_ofReal_taylorR (f := secIntPow γ p J (fun j => (S j).bc)) hρ0
      hCdiff.differentiableOn hFfC n
  -- majorants on `|u| = ρ`
  have hXb : ∀ u ∈ sphere (0 : ℂ) ρ, ‖xInt p (1 - u)‖ ≤ X := by
    intro u hu
    have hS' : ∀ ℓ < K, ‖xInt p (((1 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * samplePt ρ K ℓ)‖ ≤ SX := by
      intro ℓ hℓ
      have h := hSX ℓ hℓ
      rwa [show ((1 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * samplePt ρ K ℓ = 1 - samplePt ρ K ℓ by
        push_cast <;> ring]
    have h := elemMax_xInt (p := p) (cen := 1) (σ := -1) (ρ := ρ) (ρ₂ := ρ₂) (S := SX)
      (K := K) hp0.le hp1'.le (by norm_num) hK hρ0.le hρρ₂ hkmin hrem hS' u hu
    rw [show ((1 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * u = 1 - u by push_cast <;> ring] at h
    exact h
  have hZb : ∀ u ∈ sphere (0 : ℂ) ρ, ‖zInt p (1 - u)‖ ≤ Z := by
    intro u hu
    have hS' : ∀ ℓ < K, ‖zInt p (((1 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * samplePt ρ K ℓ)‖ ≤ SZ := by
      intro ℓ hℓ
      have h := hSZ ℓ hℓ
      rwa [show ((1 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * samplePt ρ K ℓ = 1 - samplePt ρ K ℓ by
        push_cast <;> ring]
    have h := elemMax_zInt (p := p) (cen := 1) (σ := -1) (ρ := ρ) (ρ₂ := ρ₂) (S := SZ)
      (K := K) hp0.le hp1'.le (by norm_num) hK hρ0.le hρρ₂ hkmin hrem hS' u hu
    rw [show ((1 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * u = 1 - u by push_cast <;> ring] at h
    exact h
  have hX0 : 0 ≤ X := by
    have hmem : (ρ : ℂ) ∈ sphere (0 : ℂ) ρ := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    exact (norm_nonneg _).trans (hXb _ hmem)
  have hPd0 : 0 ≤ Pd := by
    show 0 ≤ PiStar γ X
    exact div_nonneg (Real.rpow_nonneg hX0 _) (by linarith)
  have hden : ‖(2 : ℂ) * ((γ : ℂ) + 1)‖ = 2 * (γ + 1) := by
    have h : (2 : ℂ) * ((γ : ℂ) + 1) = ((2 * (γ + 1) : ℝ) : ℂ) := by push_cast <;> ring
    rw [h, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hPu : ∀ u ∈ sphere (0 : ℂ) ρ, ‖Pf u‖ ≤ Pd := by
    intro u hu
    have hu' : ‖u‖ = ρ := mem_sphere_zero_iff_norm.mp hu
    have hmem : (1 - u) ∈ ball ((1 : ℝ) : ℂ) ρ₂ := by
      rw [Metric.mem_ball, Complex.dist_eq]
      have h : (1 - u) - ((1 : ℝ) : ℂ) = -u := by push_cast <;> ring
      rw [h, norm_neg, hu']
      exact hρρ₂
    have hFb : ‖F (1 - u)‖ ≤ X ^ (γ + 1) := by
      rw [hFn _ hmem]
      exact Real.rpow_le_rpow (norm_nonneg _) (hXb u hu) (by linarith)
    rw [hPfdef]
    show ‖-(F (1 - u)) / (2 * ((γ : ℂ) + 1))‖ ≤ PiStar γ X
    rw [norm_div, norm_neg, hden]
    unfold PiStar
    exact div_le_div_of_nonneg_right hFb (by linarith)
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
  -- the splitting identity on the real segment (Theorem 1, second contact inside)
  have hyR : ‖(y : ℂ)‖ ≤ r := by
    rw [Complex.norm_real, Real.norm_of_nonneg hy0.le]; linarith
  have hyre : 0 < (y : ℂ).re := by rw [Complex.ofReal_re]; exact hy0
  have hyR' : |y| < ρ₂ := by rw [abs_of_pos hy0]; linarith
  have hmem1 : ((1 - y : ℝ) : ℂ) ∈ ball ((1 : ℝ) : ℂ) ρ₂ := by
    rw [Metric.mem_ball, Complex.dist_eq]
    have h : ((1 - y : ℝ) : ℂ) - ((1 : ℝ) : ℂ) = ((-y : ℝ) : ℂ) := by push_cast <;> ring
    rw [h, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    exact hyR'
  have hA := PintTruncC_ofReal (γ := γ) (p := p) hγ' hp0 hp1' J (Bx := F) (κ := 1 - y)
    (by linarith) (by linarith) (hFr (1 - y) hmem1)
  have hk1y : ((1 - y : ℝ) : ℂ) = 1 - (y : ℂ) := by push_cast <;> ring
  rw [hk1y] at hA
  have hL : PintTruncC γ p J F (1 - (y : ℂ)) =
      Pf (y : ℂ) * ∑ j ∈ Finset.range (J + 1),
        c j (y : ℂ) * ((Real.pi : ℂ) * Gfun γ j (1 - (y : ℂ))) := by
    rw [hPfdef, hcdef]
    rfl
  have hsum_eq := sum_eq_split S Pf c J (u := (y : ℂ)) hyR hyre
  have hsplit : PintTrunc γ (zIntReal p (1 - y)) p J = (splitR S Pf c J (y : ℂ)).re +
      y ^ (γ + 3 / 2) * ((splitL S Pf c J (y : ℂ)).re * Real.log y +
        (splitC S Pf c J (y : ℂ)).re) := by
    rw [hA, hL, hsum_eq, Complex.add_re, ← Complex.ofReal_cpow hy0.le,
      ← Complex.ofReal_log hy0.le]
    congr 1
    simp [Complex.mul_re, Complex.add_re]
  -- the point `P_alpha` representation and the endpoints
  have hy1 : y < 1 := by linarith
  have hk0 : 0 < 1 - y := by linarith
  have hk1 : 1 - y < 1 := by linarith
  have hrep : P_alpha (2 * γ) (zIntReal p (1 - y)) p = PintSeries γ (zIntReal p (1 - y)) p := by
    apply P_alpha_eq_PintSeries hγ hp
    · exact lt_of_lt_of_le hzlo (zIntReal_mono hp0 hp1' (by linarith) (by linarith))
    · exact (zIntReal_one_and_lt hp0 hp1' hk0 hk1).2
  have hzm_le : zIntReal p (1 - w) ≤ zIntReal p (1 - y) :=
    zIntReal_mono hp0 hp1' (by linarith) (by linarith)
  have hz_le : zIntReal p (1 - y) ≤ 1 - p := by
    linarith [(zIntReal_one_and_lt hp0 hp1' hk0 hk1).2]
  have key := thm_contact_secondInt (γ := γ) (p := p) (zm := zIntReal p (1 - w))
    (zp := 1 - p) (w := w) (ρ := ρ) (MR := MR) (ML := ML) (MC := MC)
    (J := J) (NR := NR) (NL := NL) (NC := NC) (NB := NB) (R := splitR S Pf c J)
    (SL := splitL S Pf c J) (SC := splitC S Pf c J)
    (fR := fun n => ((taylorR (secIntR γ p J (fun j => (S j).a)) n : ℝ) : ℂ))
    (fL := fun n => ((taylorR (secIntPow γ p J (fun j => (S j).bl)) n : ℝ) : ℂ))
    (fC := fun n => ((taylorR (secIntPow γ p J (fun j => (S j).bc)) n : ℝ) : ℂ))
    hγ' hp0 hp1 (y := y) hrep hzlo hzm_le hz_le hw0 hw1 hwρ hRdiff hLdiff hCdiff
    (fun u hu => (hnrm u hu).1) (fun u hu => (hnrm u hu).2.1) (fun u hu => (hnrm u hu).2.2)
    hcR hcL hcC hNR hNL hNC hy0 hyw hsplit
  simp only [polyEval_ofReal_re, cauchyBound_ofReal, add_zero] at key
  have hQ : 0 < (1 - p) * (1 - p) - p * p := by nlinarith
  have hE : EjInt γ (xVar (zIntReal p (1 - w)) p) ((1 - p) ^ 2 - p ^ 2) J =
      jboundInt γ p J (1 - w) 1 := by
    dsimp only [EjInt, jboundInt, xVar]
    rw [if_neg (lt_irrefl (1 : ℝ)), abs_of_pos hQ]
    have hzl : 0 < zIntReal p (1 - w) - p := by linarith
    have hx0 : 1 - (1 - (zIntReal p (1 - w) - p) ^ 2) ≠ 0 := by
      rw [show 1 - (1 - (zIntReal p (1 - w) - p) ^ 2) = (zIntReal p (1 - w) - p) ^ 2 by ring]
      exact (pow_pos hzl 2).ne'
    have hg : γ + 1 ≠ 0 := (by linarith : (0 : ℝ) < γ + 1).ne'
    field_simp
  rw [hE] at key
  exact key

/-- **Theorem 1, inner middle piece, end to end** (`_do_piece` kind 4, one exponent;
`f̃` = `P_{γ,J}` with `π G_j` replaced by its connection form truncated after `n_t` terms,
re-centred exactly at `κ₀` as `_g_shift` does).

Proof plan (≈ 350 lines). (1) Disk `closedBall κ₀ ρ₂`, `0 < κ₀ - ρ₂`: `crudeInt_valid
(cen := κ₀)`; branch `exists_branch_xInt (κ₀ := κ₀) (r := ρ₂)`. (2) `F t := PintTruncC γ p J Bx
(κ₀ + t)`; `F̃ t` the same with `π * Gfun γ j κ` replaced by `(S j).trunc nt (1 - κ)`
(`ConnectionSplit.trunc`, `Contact/CertifiedPieces.lean:659`); both holomorphic on
`closedBall 0 ρ` (`Re (1 - κ) ≥ 1 - κ₀ - ρ > 0`: `Complex.log`, `cpow` analytic on the slit
plane). (3) `hM`: `norm_PintTruncC_le` (`‖1 - κ‖ ≤ 1 - κ₀ + ρ ≤ 1` since `ρ < κ₀`), `Z`, `X`
from `elemMax_zInt`/`elemMax_xInt` (`cen = κ₀`, `σ = 1`). (4) `η`: on `|t| = ρ`,
`‖F t - F̃ t‖ ≤ Π* ∑ C_j ‖π G_j(κ) - (S j).trunc nt (1-κ)‖` (`norm_prefactor_sum_le`) and
`ConnectionSplit.norm_sub_trunc_le` applied to `S j` restricted to radius `r_y`
(same coefficients; build the restricted structure with summability at the smaller radius as
the private `summable_mono_radius` of `Contact/CertifiedPieces.lean:621`, copy it; `eq` for
`‖y‖ ≤ r_y ≤ r`), with `y = 1 - κ`, `‖y‖ ≤ r_y`, `Re y > 0`,
`Λ` from `norm_log_le_Lambda` (`Contact/Majorants.lean:795`), then `hAt hLt hCt`;
`he` by `sum_norm_taylorCoeff_le` on `F - F̃`. (5) `taylorCoeff F̃ n = taylorR f n`
(real agreement: `serTrunc` of real coefficients at real `y > 0`, `Complex.ofReal_cpow`,
`Complex.ofReal_log`). (6) `thm_contact_middleKappa` with `zm = zIntReal p (κ₀ - w)`
(`hzlo`), `zp = zIntReal p (κ₀ + w)` (`zIntReal_mono`), `hrep` from `P_alpha_eq_PintSeries`
(`zIntReal_one_and_lt`, `κ₀ + t < 1`), `PintTruncC_ofReal`; rewrite to
`jboundInt γ p J (κ₀ - w) (κ₀ + w)` (`if_pos`, `abs_of_pos`). -/
theorem endToEnd_middleKappa {γ p κ₀ ρ ρ₂ r w SZ SX : ℝ} {J N NB K nt : ℕ}
    {At Lt Ct : ℕ → ℝ}
    (S : ∀ j : ℕ, ConnectionSplit (fun κ => (Real.pi : ℂ) * Gfun γ j κ) (γ + 3 / 2 + (j : ℝ)) r)
    (hγ : 0 < γ) (hp : 0 < p) (hp1 : p < 1 / 2) (hw0 : 0 < w) (hwρ : w < ρ) (hρρ₂ : ρ < ρ₂)
    (hρ₂κ : ρ₂ < κ₀) (hκ1 : κ₀ + ρ < 1) (hry : 1 - κ₀ + ρ ≤ r)
    (hrem : 0 < crudeIntRemin p κ₀ ρ₂) (hK : 0 < K)
    (hSZ : ∀ ℓ < K, ‖zInt p (κ₀ + samplePt ρ K ℓ)‖ ≤ SZ)
    (hSX : ∀ ℓ < K, ‖xInt p (κ₀ + samplePt ρ K ℓ)‖ ≤ SX)
    (hzlo : p < zIntReal p (κ₀ - w))
    (hAt : ∀ j ≤ J, serTail (S j).a nt (1 - κ₀ + ρ) ≤ At j)
    (hLt : ∀ j ≤ J, serTail (S j).bl nt (1 - κ₀ + ρ) ≤ Lt j)
    (hCt : ∀ j ≤ J, serTail (S j).bc nt (1 - κ₀ + ρ) ≤ Ct j)
    (hN : N ≤ NB) {t : ℝ} (ht : |t| ≤ w) :
    let Z := elemMax SZ (crudeIntZ p κ₀ ρ₂) ρ ρ₂ K
    let X := elemMax SX (crudeIntX p κ₀ ρ₂) ρ ρ₂ K
    let ry := 1 - κ₀ + ρ
    let Λ := max |Real.log (1 - κ₀ - ρ)| |Real.log ry| + Real.pi / 2
    let M := Real.pi * PiStar γ X * ∑ j ∈ range (J + 1), Cbound p Z X j
    let η := PiStar γ X * ∑ j ∈ range (J + 1),
      Cbound p Z X j * (At j + ry ^ (γ + 3 / 2 + (j : ℝ)) * (Λ * Lt j + Ct j))
    let f := fun s : ℝ => PintSplitTruncR γ p J nt (fun j => (S j).a) (fun j => (S j).bl)
      (fun j => (S j).bc) (κ₀ + s)
    |P_alpha (2 * γ) (zIntReal p (κ₀ + t)) p - polyR (taylorR f) N t| ≤
      jboundInt γ p J (κ₀ - w) (κ₀ + w) + (codeTail (taylorR f) w N NB M ρ + η / (1 - w / ρ)) := by
  intro Z X ry Λ M η f
  have hp0 : 0 < p := hp
  have hρ0 : 0 < ρ := lt_trans hw0 hwρ
  have hρ₂0 : 0 < ρ₂ := lt_trans hρ0 hρρ₂
  have hκ0 : 0 < κ₀ := lt_trans hρ₂0 hρ₂κ
  have hp1' : p < 1 := by linarith
  have hγ1 : -1 < γ := by linarith
  have hw1 : w < 1 := by linarith
  have hρ1 : ρ < 1 - κ₀ := by linarith
  have hkw0 : 0 < κ₀ - w := by linarith
  have hκw1 : κ₀ + w < 1 := by linarith
  have hp2 : p ^ 2 ≤ 1 := by nlinarith
  have hry0 : 0 < ry := by rw [show ry = 1 - κ₀ + ρ from rfl]; linarith
  have hry_le : ry ≤ r := by rw [show ry = 1 - κ₀ + ρ from rfl]; exact hry
  -- the disk of radius `ρ₂` around `κ₀` and the analytic branch of `x^{γ+1}`
  have hReV : ∀ v ∈ Icc (-1 : ℝ) 1, 0 < reVBracket p κ₀ ρ₂ v :=
    fun v hv => lt_of_lt_of_le hrem (crudeIntRemin_le_reVBracket hρ₂0 hv)
  obtain ⟨Bx, hBxd, hBxn, hBxr⟩ :=
    exists_branch_xInt (p := p) (γ := γ) (κ₀ := κ₀) (r := ρ₂) hp0 hp1' hκ0 hρ₂0 hρ₂κ.le hReV
  have hval : ∀ κ ∈ ball (κ₀ : ℂ) ρ₂,
      0 < (VInt p κ).re ∧ κ ≠ 0 ∧ ‖zInt p κ‖ ≤ crudeIntZ p κ₀ ρ₂ ∧
        ‖xInt p κ‖ ≤ crudeIntX p κ₀ ρ₂ :=
    fun κ hκ => crudeInt_valid hp0.le hp1'.le hρ₂0 (by linarith) hrem (ball_subset_closedBall hκ)
  have hzi : ∀ κ ∈ ball (κ₀ : ℂ) ρ₂, DifferentiableAt ℂ (zInt p) κ :=
    fun κ hκ => differentiableAt_zInt (hval κ hκ).1 (hval κ hκ).2.1
  have hxi : ∀ κ ∈ ball (κ₀ : ℂ) ρ₂, DifferentiableAt ℂ (xInt p) κ := by
    intro κ hκ
    unfold xInt
    exact ((differentiableAt_const (4 * (p : ℂ))).mul (hzi κ hκ)).div differentiableAt_id
      (hval κ hκ).2.1
  have hκmem : ∀ v : ℂ, ‖v‖ < ρ₂ → (κ₀ : ℂ) + v ∈ ball (κ₀ : ℂ) ρ₂ := by
    intro v hv
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hv
  have hsph : ∀ v ∈ sphere (0 : ℂ) ρ, ‖v‖ = ρ := fun v hv => mem_sphere_zero_iff_norm.1 hv
  -- sample hypotheses and circle bounds for `z`, `x` (centre `κ₀`, `σ = 1`)
  have hS0Z : ∀ ℓ < K, ‖zInt p (((κ₀ : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * samplePt ρ K ℓ)‖ ≤ SZ := by
    intro ℓ hℓ
    simp only [Complex.ofReal_one, one_mul]
    exact hSZ ℓ hℓ
  have hS0X : ∀ ℓ < K, ‖xInt p (((κ₀ : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * samplePt ρ K ℓ)‖ ≤ SX := by
    intro ℓ hℓ
    simp only [Complex.ofReal_one, one_mul]
    exact hSX ℓ hℓ
  have hZs : ∀ v ∈ sphere (0 : ℂ) ρ, ‖zInt p ((κ₀ : ℂ) + v)‖ ≤ Z := by
    intro v hv
    have h := elemMax_zInt (p := p) (cen := κ₀) (σ := 1) (ρ := ρ) (ρ₂ := ρ₂) (S := SZ)
      (K := K) hp0.le hp1'.le (by simp) hK hρ0.le hρρ₂ (by linarith) hrem hS0Z v hv
    simp only [Complex.ofReal_one, one_mul] at h
    exact h
  have hXs : ∀ v ∈ sphere (0 : ℂ) ρ, ‖xInt p ((κ₀ : ℂ) + v)‖ ≤ X := by
    intro v hv
    have h := elemMax_xInt (p := p) (cen := κ₀) (σ := 1) (ρ := ρ) (ρ₂ := ρ₂) (S := SX)
      (K := K) hp0.le hp1'.le (by simp) hK hρ0.le hρρ₂ (by linarith) hrem hS0X v hv
    simp only [Complex.ofReal_one, one_mul] at h
    exact h
  have hρsph : (ρ : ℂ) ∈ sphere (0 : ℂ) ρ := by
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hXs _ hρsph)
  have hden : ‖(2 : ℂ) * ((γ : ℂ) + 1)‖ = 2 * (γ + 1) := by
    have h : (2 : ℂ) * ((γ : ℂ) + 1) = ((2 * (γ + 1) : ℝ) : ℂ) := by push_cast <;> ring
    rw [h, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hBxb : ∀ v ∈ sphere (0 : ℂ) ρ, ‖Bx ((κ₀ : ℂ) + v)‖ ≤ X ^ (γ + 1) := by
    intro v hv
    rw [hBxn _ (hκmem v (by rw [hsph v hv]; exact hρρ₂))]
    exact Real.rpow_le_rpow (norm_nonneg _) (hXs v hv) (by linarith)
  have hPu : ∀ v ∈ sphere (0 : ℂ) ρ,
      ‖-(Bx ((κ₀ : ℂ) + v)) / (2 * ((γ : ℂ) + 1))‖ ≤ PiStar γ X := by
    intro v hv
    rw [norm_div, norm_neg, hden]
    unfold PiStar
    exact div_le_div_of_nonneg_right (hBxb v hv) (by linarith)
  -- the point `κ₀ + v` on the circle: distance to `1` and to the real axis
  have hnorm_y : ∀ v : ℂ, ‖v‖ ≤ ρ → ‖(1 : ℂ) - ((κ₀ : ℂ) + v)‖ ≤ 1 - κ₀ + ρ := by
    intro v hv
    have e : (1 : ℂ) - ((κ₀ : ℂ) + v) = ((1 - κ₀ : ℝ) : ℂ) - v := by push_cast; ring
    rw [e]
    calc ‖((1 - κ₀ : ℝ) : ℂ) - v‖ ≤ ‖((1 - κ₀ : ℝ) : ℂ)‖ + ‖v‖ := norm_sub_le _ _
      _ ≤ 1 - κ₀ + ρ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  have hκ1v : ∀ v ∈ sphere (0 : ℂ) ρ, ‖(1 : ℂ) - ((κ₀ : ℂ) + v)‖ ≤ 1 := by
    intro v hv
    have h := hnorm_y v (hsph v hv).le
    linarith
  have hre_y : ∀ v : ℂ, ‖v‖ ≤ ρ → 1 - κ₀ - ρ ≤ (1 - ((κ₀ : ℂ) + v)).re := by
    intro v hv
    have h2 := abs_le.1 ((Complex.abs_re_le_norm v).trans hv)
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re]
    linarith [h2.2]
  -- the disk `ball 0 s` where the exact and the truncated middle functions are holomorphic
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min ρ₂ (1 - κ₀) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact lt_min hρ₂0 (by linarith)
  have hρs : ρ < s := by rw [hs]; exact lt_min hρρ₂ hρ1
  have hsρ₂ : s ≤ ρ₂ := by rw [hs]; exact min_le_left _ _
  have hs1 : s ≤ 1 - κ₀ := by rw [hs]; exact min_le_right _ _
  have hslit : ∀ v : ℂ, ‖v‖ < s → (1 - ((κ₀ : ℂ) + v)) ∈ slitPlane := fun v hv =>
    e2ei_slit_shift (lt_of_lt_of_le hv hs1)
  have hBxdiff : ∀ v : ℂ, ‖v‖ < s → DifferentiableAt ℂ Bx ((κ₀ : ℂ) + v) := fun v hv =>
    hBxd.differentiableAt (isOpen_ball.mem_nhds (hκmem v (lt_of_lt_of_le hv hsρ₂)))
  have hzdiff : ∀ v : ℂ, ‖v‖ < s → DifferentiableAt ℂ (zInt p) ((κ₀ : ℂ) + v) := fun v hv =>
    hzi _ (hκmem v (lt_of_lt_of_le hv hsρ₂))
  have hxdiff : ∀ v : ℂ, ‖v‖ < s → DifferentiableAt ℂ (xInt p) ((κ₀ : ℂ) + v) := fun v hv =>
    hxi _ (hκmem v (lt_of_lt_of_le hv hsρ₂))
  -- the exact middle function `F` and its truncation `Ft`
  obtain ⟨F, hFfun⟩ : ∃ F : ℂ → ℂ, F = fun v => PintTruncC γ p J Bx ((κ₀ : ℂ) + v) :=
    ⟨_, rfl⟩
  obtain ⟨Ft, hFtfun⟩ : ∃ Ft : ℂ → ℂ, Ft = fun v =>
      -(Bx ((κ₀ : ℂ) + v)) / (2 * ((γ : ℂ) + 1)) *
        ∑ j ∈ range (J + 1), zetaC p (zInt p ((κ₀ : ℂ) + v)) (xInt p ((κ₀ : ℂ) + v)) j *
          (S j).trunc nt (1 - ((κ₀ : ℂ) + v)) := ⟨_, rfl⟩
  have hFv : ∀ v, F v = PintTruncC γ p J Bx ((κ₀ : ℂ) + v) := fun v => by rw [hFfun]
  have hFtv : ∀ v, Ft v = -(Bx ((κ₀ : ℂ) + v)) / (2 * ((γ : ℂ) + 1)) *
      ∑ j ∈ range (J + 1), zetaC p (zInt p ((κ₀ : ℂ) + v)) (xInt p ((κ₀ : ℂ) + v)) j *
        (S j).trunc nt (1 - ((κ₀ : ℂ) + v)) := fun v => by rw [hFtfun]
  have hFd : DifferentiableOn ℂ F (ball 0 s) := by
    intro v hv
    have hv' : ‖v‖ < s := by simpa using hv
    rw [hFfun]
    exact (e2ei_diffAt_shift (e2ei_diffAt_PintTruncC J (hBxdiff v hv') (hzdiff v hv')
      (hxdiff v hv') (fun j => differentiableAt_Gfun γ j (hslit v hv')))).differentiableWithinAt
  have hFtd : DifferentiableOn ℂ Ft (ball 0 s) := by
    intro v hv
    have hv' : ‖v‖ < s := by simpa using hv
    rw [hFtfun]
    exact (e2ei_diffAt_shift (e2ei_diffAt_Gt S J nt (hBxdiff v hv') (hzdiff v hv')
      (hxdiff v hv') (hslit v hv'))).differentiableWithinAt
  have hFDCO : DiffContOnCl ℂ F (ball 0 ρ) := hFd.diffContOnCl_ball (closedBall_subset_ball hρs)
  have hFtDCO : DiffContOnCl ℂ Ft (ball 0 ρ) :=
    hFtd.diffContOnCl_ball (closedBall_subset_ball hρs)
  have hFDO : DifferentiableOn ℂ F (ball 0 ρ) := hFd.mono (ball_subset_ball hρs.le)
  have hFtDO : DifferentiableOn ℂ Ft (ball 0 ρ) := hFtd.mono (ball_subset_ball hρs.le)
  -- circle majorant for `F`
  have hM : ∀ v ∈ sphere (0 : ℂ) ρ, ‖F v‖ ≤ M := by
    intro v hv
    rw [hFv]
    exact norm_PintTruncC_le hγ1 J (hκ1v v hv) (hBxb v hv) (hZs v hv) (hXs v hv)
  -- circle bound on the re-centring error `F - Ft`
  have hcv : ∀ v ∈ sphere (0 : ℂ) ρ, ∀ j, j ≤ J →
      ‖zetaC p (zInt p ((κ₀ : ℂ) + v)) (xInt p ((κ₀ : ℂ) + v)) j‖ ≤ Cbound p Z X j :=
    fun v hv j _ => norm_zetaC_le (hZs v hv) (hXs v hv) j
  have hdiffb : ∀ v ∈ sphere (0 : ℂ) ρ, ‖(F - Ft) v‖ ≤ η := by
    intro v hv
    have hvρ : ‖v‖ = ρ := hsph v hv
    have hylo : 0 < 1 - κ₀ - ρ := by linarith
    have hΛ : ‖Complex.log (1 - ((κ₀ : ℂ) + v))‖ ≤ Λ :=
      norm_log_le_Lambda hylo (hre_y v hvρ.le) (hnorm_y v hvρ.le)
    have hyre : 0 < (1 - ((κ₀ : ℂ) + v)).re := by linarith [hre_y v hvρ.le]
    have hΛ0 : 0 ≤ Λ := le_trans (norm_nonneg _) hΛ
    have hFj : ∀ j ≤ J,
        ‖(Real.pi : ℂ) * Gfun γ j ((κ₀ : ℂ) + v) - (S j).trunc nt (1 - ((κ₀ : ℂ) + v))‖ ≤
          At j + ry ^ (γ + 3 / 2 + (j : ℝ)) * (Λ * Lt j + Ct j) := by
      intro j hj
      have hμ : 0 ≤ γ + 3 / 2 + (j : ℝ) := by
        have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
        linarith
      have h1 := e2ei_norm_sub_trunc_restrict (S j) hry0 hry_le nt hμ (hnorm_y v hvρ.le)
        hyre hΛ0 hΛ
      simp only [sub_sub_cancel] at h1
      refine h1.trans ?_
      exact add_le_add (hAt j hj)
        (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left (hLt j hj) hΛ0) (hCt j hj))
          (Real.rpow_nonneg hry0.le _))
    have hid : (F - Ft) v = (-(Bx ((κ₀ : ℂ) + v)) / (2 * ((γ : ℂ) + 1))) *
        ∑ j ∈ range (J + 1), zetaC p (zInt p ((κ₀ : ℂ) + v)) (xInt p ((κ₀ : ℂ) + v)) j *
          ((Real.pi : ℂ) * Gfun γ j ((κ₀ : ℂ) + v) -
            (S j).trunc nt (1 - ((κ₀ : ℂ) + v))) := by
      rw [Pi.sub_apply, hFv v, hFtv v]
      unfold PintTruncC
      simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hid]
    have hsum := norm_prefactor_sum_le
      (Pf := -(Bx ((κ₀ : ℂ) + v)) / (2 * ((γ : ℂ) + 1)))
      (c := fun j => zetaC p (zInt p ((κ₀ : ℂ) + v)) (xInt p ((κ₀ : ℂ) + v)) j)
      (F := fun j => (Real.pi : ℂ) * Gfun γ j ((κ₀ : ℂ) + v) -
        (S j).trunc nt (1 - ((κ₀ : ℂ) + v)))
      (Fbar := fun j => At j + ry ^ (γ + 3 / 2 + (j : ℝ)) * (Λ * Lt j + Ct j))
      (C := Cbound p Z X) (Pbar := PiStar γ X) J (hPu v hv)
      (fun j hj => hcv v hv j hj) hFj (fun j _ => Cbound_nonneg hX0 j)
    exact hsum
  -- the real agreement of the truncated function on the real axis
  have hFtf : ∀ x : ℝ, |x| < ρ → Ft (x : ℂ) = ((f x : ℝ) : ℂ) := by
    intro x hx
    have hxρ₂ : |x| < ρ₂ := lt_trans hx hρρ₂
    have hxκ : 0 < κ₀ + x := by linarith [neg_abs_le x]
    have hxκ1 : κ₀ + x < 1 := by linarith [le_abs_self x]
    have hmem : ((κ₀ + x : ℝ) : ℂ) ∈ ball (κ₀ : ℂ) ρ₂ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have e : ((κ₀ + x : ℝ) : ℂ) - (κ₀ : ℂ) = (x : ℂ) := by push_cast; ring
      rw [e, Complex.norm_real, Real.norm_eq_abs]
      exact hxρ₂
    have e : (κ₀ : ℂ) + (x : ℂ) = ((κ₀ + x : ℝ) : ℂ) := by push_cast; ring
    rw [hFtv, e, hBxr (κ₀ + x) hmem]
    have hsum : ∑ j ∈ range (J + 1), zetaC p (zInt p ((κ₀ + x : ℝ) : ℂ))
          (xInt p ((κ₀ + x : ℝ) : ℂ)) j * (S j).trunc nt (1 - ((κ₀ + x : ℝ) : ℂ)) =
        ((∑ j ∈ range (J + 1), zetaCoeff (zIntReal p (κ₀ + x)) p j *
          splitTruncR (S j).a (S j).bl (S j).bc (γ + 3 / 2 + (j : ℝ)) nt (1 - (κ₀ + x)) :
            ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Complex.ofReal_mul, zInt_ofReal hp2, e2ei_xInt_ofReal hp0 hp1' hxκ, zetaC_ofReal,
        show (1 - ((κ₀ + x : ℝ) : ℂ)) = ((1 - (κ₀ + x) : ℝ) : ℂ) by push_cast; ring,
        e2ei_trunc_ofReal (S j) nt (y := 1 - (κ₀ + x)) (by linarith)]
    show _ = ((PintSplitTruncR γ p J nt (fun j => (S j).a) (fun j => (S j).bl)
      (fun j => (S j).bc) (κ₀ + x) : ℝ) : ℂ)
    rw [hsum]
    unfold PintSplitTruncR PiInt jSum
    push_cast
    ring
  have hcoefT : ∀ n : ℕ, taylorCoeff Ft n = ((taylorR f n : ℝ) : ℂ) :=
    fun n => taylorCoeff_eq_ofReal_taylorR hρ0 hFtDO hFtf n
  have hsplit' : ∀ n ≤ NB, taylorCoeff F n
      = ((taylorR f n : ℝ) : ℂ) + (taylorCoeff F n - ((taylorR f n : ℝ) : ℂ)) :=
    fun n _ => by ring
  have he_eq : ∀ n : ℕ, taylorCoeff F n - ((taylorR f n : ℝ) : ℂ) = taylorCoeff (F - Ft) n := by
    intro n
    rw [e2ei_taylorCoeff_sub hρ0 hFDO hFtDO n, hcoefT n]
  have hsubDCO : DiffContOnCl ℂ (F - Ft) (ball 0 ρ) := hFDCO.sub hFtDCO
  have he : ∑ n ∈ range (NB + 1), ‖taylorCoeff F n - ((taylorR f n : ℝ) : ℂ)‖ * w ^ n
      ≤ η / (1 - w / ρ) := by
    simp only [he_eq]
    exact sum_norm_taylorCoeff_le hw0.le hwρ hsubDCO hdiffb NB
  -- the point `t` and the representation of `P_alpha`
  have hFu : PintTrunc γ (zIntReal p (κ₀ + t)) p J = (F (t : ℂ)).re := by
    have hxr : ((κ₀ + t : ℝ) : ℂ) ∈ ball (κ₀ : ℂ) ρ₂ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have e : ((κ₀ + t : ℝ) : ℂ) - (κ₀ : ℂ) = (t : ℂ) := by push_cast; ring
      rw [e, Complex.norm_real, Real.norm_eq_abs]
      exact lt_of_le_of_lt ht (lt_of_lt_of_le hwρ hρρ₂.le)
    have key := PintTruncC_ofReal hγ1 hp0 hp1' J (Bx := Bx) (κ := κ₀ + t)
      (by linarith [neg_abs_le t]) (by linarith [le_abs_self t]) (hBxr (κ₀ + t) hxr)
    rw [hFv]
    have e : (κ₀ : ℂ) + (t : ℂ) = ((κ₀ + t : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    exact key
  have hκt0 : 0 < κ₀ + t := by linarith [neg_abs_le t]
  have hκt1 : κ₀ + t < 1 := by linarith [le_abs_self t]
  have hzt := zIntReal_one_and_lt hp0 hp1' hκt0 hκt1
  have hzlo' : p < zIntReal p (κ₀ + t) :=
    lt_of_lt_of_le hzlo (zIntReal_mono hp0 hp1' hkw0 (by linarith [neg_abs_le t]))
  have hrep : P_alpha (2 * γ) (zIntReal p (κ₀ + t)) p = PintSeries γ (zIntReal p (κ₀ + t)) p :=
    P_alpha_eq_PintSeries hγ hp hzlo' hzt.2
  have hzm_le : zIntReal p (κ₀ - w) ≤ zIntReal p (κ₀ + t) :=
    zIntReal_mono hp0 hp1' hkw0 (by linarith [neg_abs_le t])
  have hz_le : zIntReal p (κ₀ + t) ≤ zIntReal p (κ₀ + w) :=
    zIntReal_mono hp0 hp1' hκt0 (by linarith [le_abs_self t])
  have key := thm_contact_middleKappa (γ := γ) (p := p) (zm := zIntReal p (κ₀ - w))
    (zp := zIntReal p (κ₀ + w)) (κ₀ := κ₀) (w := w) (ρ := ρ) (M := M)
    (η' := η / (1 - w / ρ)) (J := J) (N := N) (NB := NB) (F := F)
    (ftil := fun n => ((taylorR f n : ℝ) : ℂ))
    (e := fun n => taylorCoeff F n - ((taylorR f n : ℝ) : ℂ))
    hγ1 hp0 hp1 hrep hzlo hzm_le hz_le hκt0 hκt1.le hw0.le hwρ hFDCO hM hsplit' he hN ht hFu
  have hpoly : (polyEval (fun n => ((taylorR f n : ℝ) : ℂ)) N t).re = polyR (taylorR f) N t :=
    polyEval_ofReal_re _ _ _
  have hcb : cauchyBound (fun n => ((taylorR f n : ℝ) : ℂ)) N NB w ρ M (η / (1 - w / ρ))
      = codeTail (taylorR f) w N NB M ρ + η / (1 - w / ρ) :=
    cauchyBound_ofReal _ _ _ _ _ _ _
  have hEj : EjInt γ (xVar (zIntReal p (κ₀ - w)) p) ((zIntReal p (κ₀ + w)) ^ 2 - p ^ 2) J =
      jboundInt γ p J (κ₀ - w) (κ₀ + w) := by
    have hzh : p < zIntReal p (κ₀ + w) :=
      lt_of_lt_of_le hzlo (zIntReal_mono hp0 hp1' hkw0 (by linarith))
    have hQ : 0 < zIntReal p (κ₀ + w) * zIntReal p (κ₀ + w) - p * p := by nlinarith
    have hzl : 0 < zIntReal p (κ₀ - w) - p := by linarith
    have hx0 : 1 - (1 - (zIntReal p (κ₀ - w) - p) ^ 2) ≠ 0 := by
      rw [show 1 - (1 - (zIntReal p (κ₀ - w) - p) ^ 2) = (zIntReal p (κ₀ - w) - p) ^ 2 by ring]
      exact (pow_pos hzl 2).ne'
    have hg : γ + 1 ≠ 0 := (by linarith : (0 : ℝ) < γ + 1).ne'
    dsimp only [EjInt, jboundInt, xVar]
    rw [if_pos hκw1, abs_of_pos hQ]
    field_simp
  rw [hpoly, hcb, hEj] at key
  exact key


/-- Non-vacuity of the interior disk conditions for typical parameters (`p = 1/10`; kind 2 with
`ρ₂ = 3/10`; kind 4 with `κ₀ = 0.8`, `ρ₂ = 0.1`) and of the lower end `p < z(1 - w)` for
`w = 1/4`.

Proof plan: `norm_num [crudeIntRemin]` (the clamp evaluates to `-1`, resp. to `-cc/(2r)`
clamped); for `zIntReal`: `unfold zIntReal hSq`, show `√(…) > …` with `Real.lt_sqrt`,
`norm_num`. -/
theorem endToEnd_int_hyps_satisfiable :
    0 < crudeIntRemin (1 / 10) 1 (3 / 10) ∧ 0 < crudeIntRemin (1 / 10) (4 / 5) (1 / 10) ∧
      (1 / 10 : ℝ) < zIntReal (1 / 10) (1 - 1 / 4) := by
  refine ⟨by norm_num [crudeIntRemin, min_def, max_def],
    by norm_num [crudeIntRemin, min_def, max_def], ?_⟩
  unfold zIntReal hSq
  have h : (2 / 10 : ℝ) < Real.sqrt ((1 - 1 / 4 - 2 * (1 / 10) ^ 2) ^ 2 +
      4 * (1 / 10) ^ 2 * (1 - (1 / 10) ^ 2)) :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  rw [lt_div_iff₀ (by norm_num)]
  nlinarith [h]

end Pizzetti.Cert
