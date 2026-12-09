import Mathlib
import Pizzetti.Defs

/-!
# Track 2a: regrouping the interior series by powers of `p` (paper Sect. 5.4)

This file defines the homogeneous terms `T_n` of the interior series (paper Eq. 480), the sky-plane
Laplacian `laplacian2D` and its iterates, and proves

* the radial action of the Laplacian on `(1 - r²)^θ` (paper Eq. 488),
* the iterated Laplacian of `r^{2m}` (supplement, last paragraph of Sect. S1.1),
* an exact finite closed form of `Δⁿ (1 - r²)^γ` (`iterLaplacian2D_powerLaw`),
* the identification `T_n = (p²/4)ⁿ / (n! (n+1)!) Δⁿ (1 - r²)^{α/2} |_{r = z}`
  (`T_n_eq_iterLaplacian2D`), which is a finite algebraic identity, so no uniqueness of power-series
  coefficients is needed,
* the regrouping `∑ₘ w^{α/2} βₘ ⟨εᵐ⟩ = ∑ₙ Tₙ` (`hasSum_T_n`), the uniform sign of `Tₙ` for
  `0 < α < 2`, the `O(p⁶)` expansion Eq. (492) for `α = 1` and the two-term (qpower2) form.

Track 1 results (`lem:moments`, `thm:series`) enter only as the hypotheses `MomentFormula` and
`SeriesFormula` below; they are plugged in once Track 1 is complete.

The blueprint with proof briefs is `plans/track2.md`.
-/

noncomputable section

open Real Finset MeasureTheory Filter Topology

namespace Pizzetti.MeanValue

/-! ### Definitions -/

/-- Homogeneous order-`p^{2n}` term of the interior series (paper Eq. 480):
`T_n = w^{α/2} p^{2n} ∑_{m=n}^{2n} β_m G_{m, 2(m-n)} z^{2(m-n)} v^m`. -/
def T_n (α z p : ℝ) (n : ℕ) : ℝ :=
  (wVar z) ^ (α / 2) * p ^ (2 * n) *
    ∑ m ∈ Finset.Icc n (2 * n),
      betaCoeff α m * Gcoeff m (2 * (m - n)) * z ^ (2 * (m - n)) * (vVar z) ^ m

/-- The `p`-truncated series `S^P_N = ∑_{n ≤ N} T_n` (supplement Sect. S1). -/
def SP_N (α z p : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), T_n α z p n

/-- The sky-plane Laplacian `∂²/∂X² + ∂²/∂Y²`, written with Fréchet derivatives along `1` and `I`.
This is exactly the divergence `fderiv X · 1 + fderiv Y · I` of the gradient field
`(X, Y) = (∂f/∂X, ∂f/∂Y)` that appears in `TauCeti.Green.green_ac_flux`. -/
def laplacian2D (f : ℂ → ℝ) (u : ℂ) : ℝ :=
  fderiv ℝ (fun v => fderiv ℝ f v 1) u 1 +
    fderiv ℝ (fun v => fderiv ℝ f v Complex.I) u Complex.I

/-- The iterated Laplacian `Δⁿ f`. -/
def iterLaplacian2D (n : ℕ) (f : ℂ → ℝ) : ℂ → ℝ :=
  laplacian2D^[n] f

/-- Falling factorial `γ (γ - 1) ⋯ (γ - m + 1)`, so that `betaCoeff α m = (-1)^m F(α/2, m) / m!`. -/
def fallingProd (γ : ℝ) (m : ℕ) : ℝ :=
  ∏ i ∈ Finset.range m, (γ - (i : ℝ))

/-- Coefficients of the closed form `Δⁿ (1-s)^γ = ∑_{k ≤ n} c_{n,k} s^k (1-s)^{γ-n-k}`, `s = r²`:
`c_{n,k} = 4ⁿ (-1)^{n+k} C(n,k) (n!/k!) γ(γ-1)⋯(γ-n-k+1)`. -/
def lapCoeff (γ : ℝ) (n k : ℕ) : ℝ :=
  4 ^ n * (-1 : ℝ) ^ (n + k) * (n.choose k : ℝ) * ((n.factorial : ℝ) / (k.factorial : ℝ)) *
    fallingProd γ (n + k)

/-- Basis functions `s^k (1 - s)^{γ - n - k}` with `s = ‖u‖²`. -/
def lapBasis (γ : ℝ) (n k : ℕ) (u : ℂ) : ℝ :=
  (‖u‖ ^ 2) ^ k * (1 - ‖u‖ ^ 2) ^ (γ - (n : ℝ) - (k : ℝ))

/-- Track 1 hypothesis `lem:moments` (paper Eq. 387), verbatim the conclusion of
`Pizzetti.Interior.diskMoment_eq z hp m`: `⟨εᵐ⟩ = vᵐ ∑_{l ≤ m, l even} G_{m,l} z^l p^{2m-l}`. -/
def MomentFormula (z p : ℝ) : Prop :=
  ∀ m : ℕ, diskMoment z p m =
    vVar z ^ m * ∑ l ∈ (Finset.range (m + 1)).filter Even,
      Gcoeff m l * z ^ l * p ^ (2 * m - l)

/-- Track 1 hypothesis `thm:series` (paper Eq. 399), verbatim the conclusion of
`Pizzetti.Interior.hasSum_D_alpha hα hz hp h`: the binomial series sums to `D_α`. -/
def SeriesFormula (α z p : ℝ) : Prop :=
  HasSum (fun m : ℕ => (wVar z) ^ (α / 2) * (betaCoeff α m * diskMoment z p m))
    (D_alpha α z p)

/-! ### Basic API of the iterated Laplacian -/

@[simp]
theorem iterLaplacian2D_zero (f : ℂ → ℝ) : iterLaplacian2D 0 f = f := rfl

theorem iterLaplacian2D_succ (n : ℕ) (f : ℂ → ℝ) :
    iterLaplacian2D (n + 1) f = laplacian2D (iterLaplacian2D n f) :=
  Function.iterate_succ_apply' laplacian2D n f

theorem iterLaplacian2D_succ' (n : ℕ) (f : ℂ → ℝ) :
    iterLaplacian2D (n + 1) f = iterLaplacian2D n (laplacian2D f) :=
  Function.iterate_succ_apply laplacian2D n f

/-! ### Calculus of `laplacian2D` -/

private theorem diff_fderiv_apply' {f : ℂ → ℝ} {u : ℂ} (hf : ContDiffAt ℝ 2 f u) (e : ℂ) :
    DifferentiableAt ℝ (fun v => fderiv ℝ f v e) u := by
  have hc : DifferentiableAt ℝ (fderiv ℝ f) u :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact hc.clm_apply (differentiableAt_const e)

private theorem eventually_diff_of_contDiffAt {f : ℂ → ℝ} {u : ℂ} (hf : ContDiffAt ℝ 2 f u) :
    ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ f v :=
  (hf.eventually (by simp)).mono fun _ hv => hv.differentiableAt (by norm_num)

private theorem fderiv_add' {f g : ℂ → ℝ} {u : ℂ} (hf : DifferentiableAt ℝ f u)
    (hg : DifferentiableAt ℝ g u) :
    fderiv ℝ (fun v => f v + g v) u = fderiv ℝ f u + fderiv ℝ g u :=
  fderiv_add hf hg

private theorem laplacian2D_const (K : ℝ) : laplacian2D (fun _ => K) = fun _ => 0 := by
  funext u
  simp [laplacian2D]

/-- The Laplacian at `u` only depends on the germ of `f` at `u`. -/
theorem laplacian2D_congr_of_eventuallyEq {f g : ℂ → ℝ} {u : ℂ} (h : f =ᶠ[𝓝 u] g) :
    laplacian2D f u = laplacian2D g u := by
  have h1 : ∀ᶠ v in 𝓝 u, f =ᶠ[𝓝 v] g := h.eventually_nhds
  have hE : ∀ e : ℂ, (fun v => fderiv ℝ f v e) =ᶠ[𝓝 u] (fun v => fderiv ℝ g v e) := by
    intro e
    filter_upwards [h1] with v hv
    show fderiv ℝ f v e = fderiv ℝ g v e
    rw [hv.fderiv_eq]
  unfold laplacian2D
  rw [(hE 1).fderiv_eq, (hE Complex.I).fderiv_eq]

/-- Functions that agree on an open set have Laplacians that agree there. -/
theorem laplacian2D_eqOn_of_eqOn {f g : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U) (h : Set.EqOn f g U) :
    Set.EqOn (laplacian2D f) (laplacian2D g) U := by
  intro u hu
  exact laplacian2D_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hu) h)

theorem laplacian2D_add {f g : ℂ → ℝ} {u : ℂ} (hf : ContDiffAt ℝ 2 f u)
    (hg : ContDiffAt ℝ 2 g u) :
    laplacian2D (fun v => f v + g v) u = laplacian2D f u + laplacian2D g u := by
  have hE : ∀ e : ℂ, (fun v => fderiv ℝ (fun w => f w + g w) v e) =ᶠ[𝓝 u]
      (fun v => fderiv ℝ f v e + fderiv ℝ g v e) := by
    intro e
    filter_upwards [eventually_diff_of_contDiffAt hf, eventually_diff_of_contDiffAt hg]
      with v hfv hgv
    show fderiv ℝ (fun w => f w + g w) v e = fderiv ℝ f v e + fderiv ℝ g v e
    rw [fderiv_add' hfv hgv, add_apply]
  unfold laplacian2D
  rw [(hE 1).fderiv_eq, (hE Complex.I).fderiv_eq,
    fderiv_add' (diff_fderiv_apply' hf 1) (diff_fderiv_apply' hg 1),
    fderiv_add' (diff_fderiv_apply' hf Complex.I) (diff_fderiv_apply' hg Complex.I)]
  simp only [add_apply]
  ring

theorem laplacian2D_const_mul (c : ℝ) {f : ℂ → ℝ} {u : ℂ} (hf : ContDiffAt ℝ 2 f u) :
    laplacian2D (fun v => c * f v) u = c * laplacian2D f u := by
  have hE : ∀ e : ℂ, (fun v => fderiv ℝ (fun w => c * f w) v e) =ᶠ[𝓝 u]
      (fun v => c * fderiv ℝ f v e) := by
    intro e
    filter_upwards [eventually_diff_of_contDiffAt hf] with v hfv
    show fderiv ℝ (fun w => c * f w) v e = c * fderiv ℝ f v e
    rw [fderiv_const_mul hfv c, smul_apply, smul_eq_mul]
  unfold laplacian2D
  rw [(hE 1).fderiv_eq, (hE Complex.I).fderiv_eq,
    fderiv_const_mul (diff_fderiv_apply' hf 1) c,
    fderiv_const_mul (diff_fderiv_apply' hf Complex.I) c]
  simp only [smul_apply, smul_eq_mul]
  ring

theorem laplacian2D_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℝ} {u : ℂ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) u) :
    laplacian2D (fun v => ∑ i ∈ s, f i v) u = ∑ i ∈ s, laplacian2D (f i) u := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp [laplacian2D]
  | insert a s ha ih =>
    intro hf
    have hsum : (fun v => ∑ i ∈ insert a s, f i v) = fun v => f a v + ∑ i ∈ s, f i v := by
      funext v
      rw [Finset.sum_insert ha]
    have hg : ContDiffAt ℝ 2 (fun v => ∑ i ∈ s, f i v) u :=
      ContDiffAt.sum (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [hsum, laplacian2D_add (hf a (Finset.mem_insert_self a s)) hg,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- `laplacian2D` agrees with Mathlib's `Laplacian.laplacian` on `C²` functions. -/
theorem laplacian2D_eq_laplacian {f : ℂ → ℝ} {u : ℂ} (hf : ContDiffAt ℝ 2 f u) :
    laplacian2D f u = Laplacian.laplacian f u := by
  have hc : DifferentiableAt ℝ (fderiv ℝ f) u :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have key : ∀ e e' : ℂ, fderiv ℝ (fun v => fderiv ℝ f v e) u e' =
      fderiv ℝ (fderiv ℝ f) u e' e := by
    intro e e'
    simp [fderiv_clm_apply hc (differentiableAt_const e)]
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane f) u]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  unfold laplacian2D
  rw [key, key]

private theorem contDiffOn_laplacian2D_aux {f : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    {K : WithTop ℕ∞} (hf : ContDiffOn ℝ (K + 2) f U) : ContDiffOn ℝ K (laplacian2D f) U := by
  have hf1 : ContDiffOn ℝ (K + 1) (fun y => fderiv ℝ f y) U :=
    hf.fderiv_of_isOpen hU (le_of_eq (by ring))
  have hX : ContDiffOn ℝ (K + 1) (fun w => fderiv ℝ f w 1) U := hf1.clm_apply contDiffOn_const
  have hY : ContDiffOn ℝ (K + 1) (fun w => fderiv ℝ f w Complex.I) U :=
    hf1.clm_apply contDiffOn_const
  have hXX : ContDiffOn ℝ K (fun v => fderiv ℝ (fun w => fderiv ℝ f w 1) v) U :=
    hX.fderiv_of_isOpen hU le_rfl
  have hYY : ContDiffOn ℝ K (fun v => fderiv ℝ (fun w => fderiv ℝ f w Complex.I) v) U :=
    hY.fderiv_of_isOpen hU le_rfl
  exact (hXX.clm_apply contDiffOn_const).add (hYY.clm_apply contDiffOn_const)

private theorem contDiffOn_iterLaplacian2D_aux {U : Set ℂ} (hU : IsOpen U) (n : ℕ)
    {K : WithTop ℕ∞} : ∀ {f : ℂ → ℝ}, ContDiffOn ℝ (K + 2 * (n : WithTop ℕ∞)) f U →
      ContDiffOn ℝ K (iterLaplacian2D n f) U := by
  induction n with
  | zero =>
    intro f hf
    simpa using hf
  | succ n ih =>
    intro f hf
    rw [iterLaplacian2D_succ']
    apply ih
    apply contDiffOn_laplacian2D_aux hU
    have e : K + 2 * (n : WithTop ℕ∞) + 2 = K + 2 * ((n + 1 : ℕ) : WithTop ℕ∞) := by
      push_cast
      ring
    rw [e]
    exact hf

/-- `Δ` lowers smoothness by two on an open set. -/
theorem contDiffOn_laplacian2D {f : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U) {k : ℕ∞}
    (hf : ContDiffOn ℝ ((k : WithTop ℕ∞) + 2) f U) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (laplacian2D f) U := by
  exact contDiffOn_laplacian2D_aux hU hf

theorem contDiffOn_iterLaplacian2D {f : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U) (n : ℕ) {k : ℕ∞}
    (hf : ContDiffOn ℝ ((k : WithTop ℕ∞) + 2 * (n : WithTop ℕ∞)) f U) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (iterLaplacian2D n f) U := by
  exact contDiffOn_iterLaplacian2D_aux hU n hf

/-- Radial reduction: for `g` twice differentiable at `s = ‖u‖²`,
`Δ [g(‖·‖²)](u) = 4 (s g''(s) + g'(s))`. -/
theorem laplacian2D_comp_normSq {g : ℝ → ℝ} {u : ℂ} (hg : ContDiffAt ℝ 2 g (‖u‖ ^ 2)) :
    laplacian2D (fun v => g (‖v‖ ^ 2)) u =
      4 * (‖u‖ ^ 2 * deriv (deriv g) (‖u‖ ^ 2) + deriv g (‖u‖ ^ 2)) := by
  have hns : ∀ v : ℂ, HasFDerivAt (fun x : ℂ => ‖x‖ ^ 2) (2 • innerSL ℝ v) v :=
    fun v => (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  have hev : ∀ᶠ v in 𝓝 u, ContDiffAt ℝ 2 g (‖v‖ ^ 2) :=
    ((by fun_prop : Continuous fun x : ℂ => ‖x‖ ^ 2).tendsto u).eventually (hg.eventually (by simp))
  have hfirst : ∀ᶠ v in 𝓝 u, fderiv ℝ (fun w => g (‖w‖ ^ 2)) v =
      deriv g (‖v‖ ^ 2) • (2 • innerSL ℝ v) := by
    filter_upwards [hev] with v hv
    have hd : HasDerivAt g (deriv g (‖v‖ ^ 2)) (‖v‖ ^ 2) :=
      (hv.differentiableAt (by norm_num)).hasDerivAt
    exact (hd.comp_hasFDerivAt v (hns v)).fderiv
  have hfirst1 : (fun v => fderiv ℝ (fun w => g (‖w‖ ^ 2)) v 1) =ᶠ[𝓝 u]
      (fun v => deriv g (‖v‖ ^ 2) * (2 * v.re)) := by
    filter_upwards [hfirst] with v hv
    rw [hv]
    simp [Complex.inner]
  have hfirstI : (fun v => fderiv ℝ (fun w => g (‖w‖ ^ 2)) v Complex.I) =ᶠ[𝓝 u]
      (fun v => deriv g (‖v‖ ^ 2) * (2 * v.im)) := by
    filter_upwards [hfirst] with v hv
    rw [hv]
    simp [Complex.inner]
  have hdg : DifferentiableAt ℝ (deriv g) (‖u‖ ^ 2) :=
    (hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hq : HasFDerivAt (deriv g ∘ fun x : ℂ => ‖x‖ ^ 2)
      (deriv (deriv g) (‖u‖ ^ 2) • (2 • innerSL ℝ u)) u :=
    HasDerivAt.comp_hasFDerivAt u hdg.hasDerivAt (hns u)
  have hre : HasFDerivAt (fun v : ℂ => 2 * v.re) ((2 : ℝ) • Complex.reCLM) u :=
    Complex.reCLM.hasFDerivAt.const_mul (2 : ℝ)
  have him : HasFDerivAt (fun v : ℂ => 2 * v.im) ((2 : ℝ) • Complex.imCLM) u :=
    Complex.imCLM.hasFDerivAt.const_mul (2 : ℝ)
  have hL1 : HasFDerivAt (fun v : ℂ => deriv g (‖v‖ ^ 2) * (2 * v.re)) _ u := hq.mul hre
  have hL2 : HasFDerivAt (fun v : ℂ => deriv g (‖v‖ ^ 2) * (2 * v.im)) _ u := hq.mul him
  unfold laplacian2D
  rw [hfirst1.fderiv_eq, hfirstI.fderiv_eq, hL1.fderiv, hL2.fderiv]
  simp [Complex.inner, Complex.sq_norm, Complex.normSq_apply]
  ring

/-! ### Paper Eq. (488) and supplement monomial formula -/

/-- Paper Eq. (488): `Δ (1 - r²)^θ = 4θ(θ-1)(1-r²)^{θ-2} - 4θ²(1-r²)^{θ-1}` for `r < 1`. -/
theorem laplacian2D_one_sub_normSq_rpow (θ : ℝ) {u : ℂ} (hu : ‖u‖ < 1) :
    laplacian2D (fun v => (1 - ‖v‖ ^ 2) ^ θ) u =
      4 * θ * (θ - 1) * (1 - ‖u‖ ^ 2) ^ (θ - 2) - 4 * θ ^ 2 * (1 - ‖u‖ ^ 2) ^ (θ - 1) := by
  have hu1 : 0 < 1 - ‖u‖ ^ 2 := by
    have h0 := norm_nonneg u
    nlinarith
  have hne : (1 - ‖u‖ ^ 2) ≠ 0 := hu1.ne'
  have hg : ContDiffAt ℝ 2 (fun s : ℝ => (1 - s) ^ θ) (‖u‖ ^ 2) :=
    ContDiffAt.rpow_const_of_ne ((contDiff_const.sub contDiff_id).contDiffAt) hne
  rw [laplacian2D_comp_normSq hg]
  have hD1 : ∀ s : ℝ, s < 1 → deriv (fun s : ℝ => (1 - s) ^ θ) s = -θ * (1 - s) ^ (θ - 1) := by
    intro s hs
    have h1 : (1 - s) ≠ 0 := by linarith
    have h := ((hasDerivAt_id' s).const_sub 1).rpow_const (p := θ) (Or.inl h1)
    rw [h.deriv]
    ring
  have hev : (deriv (fun s : ℝ => (1 - s) ^ θ)) =ᶠ[𝓝 (‖u‖ ^ 2)]
      (fun s => -θ * (1 - s) ^ (θ - 1)) := by
    filter_upwards [Iio_mem_nhds (show ‖u‖ ^ 2 < 1 by nlinarith [norm_nonneg u])] with s hs
    exact hD1 s hs
  have hD2 : deriv (deriv (fun s : ℝ => (1 - s) ^ θ)) (‖u‖ ^ 2) =
      θ * (θ - 1) * (1 - ‖u‖ ^ 2) ^ (θ - 2) := by
    rw [hev.deriv_eq]
    have h1 : (1 - ‖u‖ ^ 2) ≠ 0 := hne
    have h := ((((hasDerivAt_id' (‖u‖ ^ 2)).const_sub 1).rpow_const (p := θ - 1)
      (Or.inl h1)).const_mul (-θ))
    rw [h.deriv]
    have e : θ - 1 - 1 = θ - 2 := by ring
    rw [e]
    ring
  rw [hD2, hD1 (‖u‖ ^ 2) (by nlinarith [norm_nonneg u])]
  have hY : (1 - ‖u‖ ^ 2) ^ (θ - 1) = (1 - ‖u‖ ^ 2) ^ (θ - 2) * (1 - ‖u‖ ^ 2) := by
    rw [show θ - 1 = (θ - 2) + 1 by ring, Real.rpow_add_one hne]
  rw [hY]
  ring

/-- One Laplacian step on `c s^k`, `s = ‖u‖²`: `Δ (c s^k) = c · 4k² s^{k-1}`. -/
theorem laplacian2D_const_mul_normSq_pow (c : ℝ) (k : ℕ) :
    laplacian2D (fun v => c * (‖v‖ ^ 2) ^ k) =
      fun u => c * (4 * (k : ℝ) ^ 2) * (‖u‖ ^ 2) ^ (k - 1) := by
  funext u
  have hg : ContDiffAt ℝ 2 (fun s : ℝ => c * s ^ k) (‖u‖ ^ 2) :=
    (by fun_prop : ContDiff ℝ 2 (fun s : ℝ => c * s ^ k)).contDiffAt
  have hd1 : deriv (fun s : ℝ => c * s ^ k) = fun s => c * ((k : ℝ) * s ^ (k - 1)) :=
    funext fun s => ((hasDerivAt_pow k s).const_mul c).deriv
  have hfun : (fun s : ℝ => c * ((k : ℝ) * s ^ (k - 1))) = fun s => (c * k) * s ^ (k - 1) :=
    funext fun s => by ring
  have hd2 : deriv (deriv (fun s : ℝ => c * s ^ k)) (‖u‖ ^ 2) =
      c * k * (((k - 1 : ℕ) : ℝ) * (‖u‖ ^ 2) ^ (k - 1 - 1)) := by
    rw [hd1, hfun]
    exact ((hasDerivAt_pow (k - 1) _).const_mul (c * k)).deriv
  rw [laplacian2D_comp_normSq hg, hd2, hd1]
  rcases k with _ | _ | j
  · simp
  · norm_num <;> ring
  · have e1 : j + 1 + 1 - 1 = j + 1 := by omega
    simp only [e1]
    push_cast
    ring

/-- Iterated form of the previous lemma, as an equality of functions. -/
theorem iterLaplacian2D_const_mul_normSq_pow (c : ℝ) {n m : ℕ} (hnm : n ≤ m) :
    iterLaplacian2D n (fun v => c * (‖v‖ ^ 2) ^ m) =
      fun u => c * (4 ^ n * ((m.factorial : ℝ) / ((m - n).factorial : ℝ)) ^ 2) *
        (‖u‖ ^ 2) ^ (m - n) := by
  induction n generalizing c m with
  | zero =>
    funext u
    have hm : (m.factorial : ℝ) ≠ 0 := by positivity
    simp only [iterLaplacian2D_zero, Nat.sub_zero, pow_zero, one_mul, div_self hm]
    ring
  | succ n ih =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hnm' : n ≤ m' := by omega
    rw [iterLaplacian2D_succ', laplacian2D_const_mul_normSq_pow c (m' + 1)]
    simp only [Nat.add_sub_cancel]
    rw [ih (c * (4 * ((m' + 1 : ℕ) : ℝ) ^ 2)) hnm']
    funext u
    rw [show m' + 1 - (n + 1) = m' - n by omega, Nat.factorial_succ]
    have h1 : (m'.factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((m' - n).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- Supplement Sect. S1.1: `Δⁿ r^{2m} = 4ⁿ (m!/(m-n)!)² r^{2(m-n)}` for `n ≤ m`. -/
theorem iterLaplacian2D_norm_pow {n m : ℕ} (hnm : n ≤ m) (u : ℂ) :
    iterLaplacian2D n (fun v => ‖v‖ ^ (2 * m)) u =
      4 ^ n * ((m.factorial : ℝ) / ((m - n).factorial : ℝ)) ^ 2 * ‖u‖ ^ (2 * (m - n)) := by
  have hF : (fun v : ℂ => ‖v‖ ^ (2 * m)) = fun v => (1 : ℝ) * (‖v‖ ^ 2) ^ m := by
    funext v
    rw [one_mul, ← pow_mul]
  rw [hF, iterLaplacian2D_const_mul_normSq_pow 1 hnm]
  simp only [one_mul, ← pow_mul]

/-- `Δⁿ r^{2m} = 0` for `m < n`. -/
theorem iterLaplacian2D_norm_pow_of_lt {n m : ℕ} (hmn : m < n) (u : ℂ) :
    iterLaplacian2D n (fun v => ‖v‖ ^ (2 * m)) u = 0 := by
  have hF : (fun v : ℂ => ‖v‖ ^ (2 * m)) = fun v => (1 : ℝ) * (‖v‖ ^ 2) ^ m := by
    funext v
    rw [one_mul, ← pow_mul]
  have hc : iterLaplacian2D m (fun v : ℂ => ‖v‖ ^ (2 * m)) =
      fun _ => (1 : ℝ) * (4 ^ m * ((m.factorial : ℝ) / ((m - m).factorial : ℝ)) ^ 2) := by
    rw [hF, iterLaplacian2D_const_mul_normSq_pow 1 le_rfl]
    funext u
    simp
  have hz : iterLaplacian2D (m + 1) (fun v : ℂ => ‖v‖ ^ (2 * m)) = fun _ => 0 := by
    rw [iterLaplacian2D_succ, hc, laplacian2D_const]
  have key : ∀ j : ℕ, iterLaplacian2D (m + 1 + j) (fun v : ℂ => ‖v‖ ^ (2 * m)) = fun _ => 0 := by
    intro j
    induction j with
    | zero => simpa using hz
    | succ j ih =>
      show iterLaplacian2D ((m + 1 + j) + 1) _ = _
      rw [iterLaplacian2D_succ, ih, laplacian2D_const]
  obtain ⟨j, rfl⟩ : ∃ j, n = m + 1 + j := ⟨n - (m + 1), by omega⟩
  rw [key j]

/-! ### Closed form of `Δⁿ (1 - r²)^γ` -/

@[simp]
theorem fallingProd_zero (γ : ℝ) : fallingProd γ 0 = 1 := by
  simp [fallingProd]

theorem fallingProd_succ (γ : ℝ) (m : ℕ) :
    fallingProd γ (m + 1) = fallingProd γ m * (γ - m) := by
  simp [fallingProd, Finset.prod_range_succ]

theorem betaCoeff_eq_fallingProd (α : ℝ) (m : ℕ) :
    betaCoeff α m = (-1 : ℝ) ^ m * fallingProd (α / 2) m / (m.factorial : ℝ) := rfl

theorem lapCoeff_zero_zero (γ : ℝ) : lapCoeff γ 0 0 = 1 := by
  simp [lapCoeff]

theorem lapCoeff_of_lt {γ : ℝ} {n k : ℕ} (h : n < k) : lapCoeff γ n k = 0 := by
  simp [lapCoeff, Nat.choose_eq_zero_of_lt h]

/-- Natural-number identity behind `lapCoeff_succ`:
`(k+1) C(n,k+1) + (2k+1) C(n,k) + k C(n,k-1) = (n+1) C(n+1,k)`. -/
theorem choose_threeTerm (n k : ℕ) :
    (k + 1) * n.choose (k + 1) + (2 * k + 1) * n.choose k + k * n.choose (k - 1) =
      (n + 1) * (n + 1).choose k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.choose_succ_succ n j, Nat.add_sub_cancel]
  by_cases hle : j + 1 ≤ n
  · have A := Nat.choose_succ_right_eq n (j + 1)
    have B := Nat.choose_succ_right_eq n j
    zify [hle, show j ≤ n by omega] at A B ⊢
    linear_combination A + B
  · have hlt : n < j + 1 := by omega
    rcases Nat.lt_or_ge n j with hlt2 | hge
    · simp [Nat.choose_eq_zero_of_lt (show n < j + 2 by omega),
        Nat.choose_eq_zero_of_lt (show n < j + 1 by omega),
        Nat.choose_eq_zero_of_lt (show n < j by omega),
        Nat.choose_eq_zero_of_lt (show n + 1 < j + 1 by omega)]
    · have hnj : n = j := by omega
      subst hnj
      simp [Nat.choose_eq_zero_of_lt]

/-- Three-term recurrence of the coefficients, from one application of `laplacian2D_lapBasis`. -/
theorem lapCoeff_succ (γ : ℝ) (n k : ℕ) :
    lapCoeff γ (n + 1) k =
      4 * (((k : ℝ) + 1) ^ 2 * lapCoeff γ n (k + 1)
        - (γ - n - k) * (2 * k + 1) * lapCoeff γ n k
        + (if k = 0 then 0 else (γ - n - k + 1) * (γ - n - k) * lapCoeff γ n (k - 1))) := by
  have hF : fallingProd γ (n + 1) = fallingProd γ n * (γ - n) := fallingProd_succ γ n
  rcases k with _ | j
  · simp [lapCoeff, hF, Nat.factorial_succ] <;> ring
  · have hR1 : fallingProd γ (n + 1 + (j + 1)) =
        fallingProd γ (n + j) * (γ - ((n + j : ℕ) : ℝ)) * (γ - ((n + j + 1 : ℕ) : ℝ)) := by
      rw [show n + 1 + (j + 1) = n + j + 1 + 1 by ring, fallingProd_succ γ (n + j + 1),
        fallingProd_succ γ (n + j)]
    have hR2 : fallingProd γ (n + (j + 1 + 1)) =
        fallingProd γ (n + j) * (γ - ((n + j : ℕ) : ℝ)) * (γ - ((n + j + 1 : ℕ) : ℝ)) := by
      rw [show n + (j + 1 + 1) = n + j + 1 + 1 by ring, fallingProd_succ γ (n + j + 1),
        fallingProd_succ γ (n + j)]
    have hR3 : fallingProd γ (n + (j + 1)) = fallingProd γ (n + j) * (γ - ((n + j : ℕ) : ℝ)) := by
      rw [show n + (j + 1) = n + j + 1 by ring, fallingProd_succ γ (n + j)]
    have hc0 := choose_threeTerm n (j + 1)
    rw [Nat.add_sub_cancel] at hc0
    have hc : ((j : ℝ) + 1 + 1) * ((n.choose (j + 1 + 1) : ℕ) : ℝ) +
        (2 * ((j : ℝ) + 1) + 1) * ((n.choose (j + 1) : ℕ) : ℝ) +
        ((j : ℝ) + 1) * ((n.choose j : ℕ) : ℝ) =
          ((n : ℝ) + 1) * (((n + 1).choose (j + 1) : ℕ) : ℝ) := by
      exact_mod_cast hc0
    have hC1 : (((n + 1).choose (j + 1) : ℕ) : ℝ) =
        (((j : ℝ) + 1 + 1) * ((n.choose (j + 1 + 1) : ℕ) : ℝ) +
        (2 * ((j : ℝ) + 1) + 1) * ((n.choose (j + 1) : ℕ) : ℝ) +
        ((j : ℝ) + 1) * ((n.choose j : ℕ) : ℝ)) / ((n : ℝ) + 1) := by
      rw [eq_div_iff (by positivity)]
      linear_combination (-1 : ℝ) * hc
    simp only [lapCoeff, if_neg (show j + 1 ≠ 0 by omega), Nat.add_sub_cancel, hR1, hR2, hR3]
    simp only [Nat.factorial_succ]
    push_cast
    rw [hC1]
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    have hj2 : (j : ℝ) + 1 + 1 ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hjf : (j.factorial : ℝ) ≠ 0 := by positivity
    have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

theorem contDiffAt_lapBasis (γ : ℝ) (n k : ℕ) {u : ℂ} (hu : ‖u‖ < 1) (m : WithTop ℕ∞) :
    ContDiffAt ℝ m (lapBasis γ n k) u := by
  have h1 : ContDiffAt ℝ m (fun v : ℂ => ‖v‖ ^ 2) u := (contDiff_norm_sq ℝ).contDiffAt
  have h2 : ContDiffAt ℝ m (fun v : ℂ => (‖v‖ ^ 2) ^ k) u := h1.pow k
  have h3 : ContDiffAt ℝ m (fun v : ℂ => 1 - ‖v‖ ^ 2) u := contDiffAt_const.sub h1
  have hlt2 : ‖u‖ ^ 2 < 1 := by nlinarith [norm_nonneg u]
  have hne : (1 - ‖u‖ ^ 2) ≠ 0 := (by linarith : (0:ℝ) < 1 - ‖u‖ ^ 2).ne'
  have h4 : ContDiffAt ℝ m (fun v : ℂ => (1 - ‖v‖ ^ 2) ^ (γ - (n : ℝ) - (k : ℝ))) u :=
    h3.rpow_const_of_ne hne
  exact h2.mul h4

/-- One Laplacian step on a basis function (`θ = γ - n - k`):
`Δ[s^k(1-s)^θ] = 4 (k² s^{k-1}(1-s)^θ - θ(2k+1) s^k(1-s)^{θ-1} + θ(θ-1) s^{k+1}(1-s)^{θ-2})`. -/
theorem laplacian2D_lapBasis (γ : ℝ) (n k : ℕ) {u : ℂ} (hu : ‖u‖ < 1) :
    laplacian2D (lapBasis γ n k) u =
      4 * ((k : ℝ) ^ 2 * lapBasis γ (n + 1) (k - 1) u
        - (γ - n - k) * (2 * k + 1) * lapBasis γ (n + 1) k u
        + (γ - n - k) * (γ - n - k - 1) * lapBasis γ (n + 1) (k + 1) u) := by
  have hs0 : ‖u‖ ^ 2 < 1 := by nlinarith [norm_nonneg u]
  have hpos : (0 : ℝ) < 1 - ‖u‖ ^ 2 := by linarith
  have hbg : ∀ (e s : ℝ), s < 1 →
      HasDerivAt (fun y : ℝ => (1 - y) ^ e) (-e * (1 - s) ^ (e - 1)) s := by
    intro e s hs
    have h := ((hasDerivAt_id' s).const_sub 1).rpow_const (p := e)
      (Or.inl (by linarith : (0 : ℝ) < 1 - s).ne')
    convert h using 1
    simp
  rcases k with _ | j
  · have hfun : lapBasis γ n 0 = fun v : ℂ => (1 - ‖v‖ ^ 2) ^ (γ - (n : ℝ)) := by
      funext v
      simp [lapBasis]
    rw [hfun, laplacian2D_one_sub_normSq_rpow (γ - (n : ℝ)) hu]
    simp only [lapBasis]
    norm_num
    rw [show γ - ((n : ℝ) + 1) = γ - n - 1 by ring, show γ - (n : ℝ) - 1 - 1 = γ - n - 2 by ring]
    have hY : (1 - ‖u‖ ^ 2) ^ (γ - (n : ℝ) - 1) =
        (1 - ‖u‖ ^ 2) ^ (γ - (n : ℝ) - 2) * (1 - ‖u‖ ^ 2) := by
      rw [← Real.rpow_add_one hpos.ne']
      congr 1
      ring
    rw [hY]
    ring
  · have hsj : ∀ (s : ℝ) (i : ℕ), s * ((i : ℝ) * s ^ (i - 1)) = (i : ℝ) * s ^ i := by
      intro s i
      rcases i with _ | i
      · simp
      · simp only [Nat.add_sub_cancel]
        push_cast
        ring
    have hL : lapBasis γ n (j + 1) = fun v : ℂ =>
        (fun s : ℝ => s ^ (j + 1) * (1 - s) ^ (γ - (n : ℝ) - ((j + 1 : ℕ) : ℝ))) (‖v‖ ^ 2) := rfl
    have hg : ContDiffAt ℝ 2
        (fun s : ℝ => s ^ (j + 1) * (1 - s) ^ (γ - (n : ℝ) - ((j + 1 : ℕ) : ℝ)))
        (‖u‖ ^ 2) :=
      ContDiffAt.mul (contDiffAt_id.pow (j + 1))
        (ContDiffAt.rpow_const_of_ne (contDiffAt_const.sub contDiffAt_id) hpos.ne')
    rw [hL, laplacian2D_comp_normSq hg]
    have hP : ∀ s : ℝ, s < 1 →
        HasDerivAt (fun s : ℝ => s ^ (j + 1) * (1 - s) ^ (γ - (n : ℝ) - ((j + 1 : ℕ) : ℝ)))
          (((j + 1 : ℕ) : ℝ) * s ^ j * (1 - s) ^ (γ - (n : ℝ) - ((j + 1 : ℕ) : ℝ))
            + s ^ (j + 1) * (-(γ - (n : ℝ) - ((j + 1 : ℕ) : ℝ)) *
              (1 - s) ^ (γ - (n : ℝ) - ((j + 1 : ℕ) : ℝ) - 1))) s :=
      fun s hs => (hasDerivAt_pow (j + 1) s).mul (hbg _ s hs)
    have hev : deriv (fun s : ℝ => s ^ (j + 1) * (1 - s) ^ (γ - (n : ℝ) - ((j + 1 : ℕ) : ℝ)))
        =ᶠ[𝓝 (‖u‖ ^ 2)] (fun s : ℝ =>
          ((j + 1 : ℕ) : ℝ) * s ^ j * (1 - s) ^ (γ - (n : ℝ) - ((j + 1 : ℕ) : ℝ))
          + s ^ (j + 1) * (-(γ - (n : ℝ) - ((j + 1 : ℕ) : ℝ)) *
              (1 - s) ^ (γ - (n : ℝ) - ((j + 1 : ℕ) : ℝ) - 1))) :=
      Filter.eventually_of_mem (Iio_mem_nhds hs0) (fun s hs => (hP s hs).deriv)
    rw [hev.deriv_eq]
    have hG : HasDerivAt (fun s : ℝ =>
        ((j + 1 : ℕ) : ℝ) * s ^ j * (1 - s) ^ (γ - (n : ℝ) - ((j + 1 : ℕ) : ℝ))
        + s ^ (j + 1) * (-(γ - (n : ℝ) - ((j + 1 : ℕ) : ℝ)) *
          (1 - s) ^ (γ - (n : ℝ) - ((j + 1 : ℕ) : ℝ) - 1))) _ (‖u‖ ^ 2) :=
      (((hasDerivAt_pow j (‖u‖ ^ 2)).const_mul (((j + 1 : ℕ) : ℝ))).mul
        (hbg (γ - (n : ℝ) - ((j + 1 : ℕ) : ℝ)) (‖u‖ ^ 2) hs0)).add
      ((hasDerivAt_pow (j + 1) (‖u‖ ^ 2)).mul
        ((hbg (γ - (n : ℝ) - ((j + 1 : ℕ) : ℝ) - 1) (‖u‖ ^ 2) hs0).const_mul
          (-(γ - (n : ℝ) - ((j + 1 : ℕ) : ℝ)))))
    rw [(hP (‖u‖ ^ 2) hs0).deriv, hG.deriv]
    have hR0 : lapBasis γ (n + 1) (j + 1 - 1) u =
        (‖u‖ ^ 2) ^ j * (1 - ‖u‖ ^ 2) ^ (γ - (n : ℝ) - ((j + 1 : ℕ) : ℝ)) := by
      simp only [lapBasis, Nat.add_sub_cancel]
      congr 2
      push_cast
      ring
    have hR1 : lapBasis γ (n + 1) (j + 1) u =
        (‖u‖ ^ 2) ^ (j + 1) * (1 - ‖u‖ ^ 2) ^ (γ - (n : ℝ) - ((j + 1 : ℕ) : ℝ) - 1) := by
      simp only [lapBasis]
      congr 2
      push_cast
      ring
    have hR2 : lapBasis γ (n + 1) (j + 1 + 1) u =
        (‖u‖ ^ 2) ^ (j + 1 + 1) * (1 - ‖u‖ ^ 2) ^ (γ - (n : ℝ) - ((j + 1 : ℕ) : ℝ) - 1 - 1) := by
      simp only [lapBasis]
      congr 2
      push_cast
      ring
    rw [hR0, hR1, hR2]
    have h := hsj (‖u‖ ^ 2) j
    simp only [Nat.add_sub_cancel]
    generalize (1 - ‖u‖ ^ 2) ^ (γ - (n : ℝ) - ((j + 1 : ℕ) : ℝ)) = B
    generalize (1 - ‖u‖ ^ 2) ^ (γ - (n : ℝ) - ((j + 1 : ℕ) : ℝ) - 1) = Y
    generalize (1 - ‖u‖ ^ 2) ^ (γ - (n : ℝ) - ((j + 1 : ℕ) : ℝ) - 1 - 1) = X
    generalize ‖u‖ ^ 2 = s at h ⊢
    push_cast
    linear_combination (4 * ((j : ℝ) + 1) * B) * h

/-- Reindexing of a three-term recurrence: a finite-sum lemma used in the induction step of
`iterLaplacian2D_powerLaw`. -/
theorem sum_threeTerm_regroup (n : ℕ) (a A B C e : ℕ → ℝ) (hA : A 0 = 0) :
    ∑ k ∈ Finset.range (n + 1), a k * (A k * e (k - 1) + B k * e k + C k * e (k + 1)) =
      ∑ j ∈ Finset.range (n + 2),
        ((if j + 1 ≤ n then a (j + 1) * A (j + 1) else 0) +
          (if j ≤ n then a j * B j else 0) +
          (if j = 0 then 0 else a (j - 1) * C (j - 1))) * e j := by
  have L1 : ∑ k ∈ Finset.range (n + 1), a k * (A k * e (k - 1)) =
      ∑ j ∈ Finset.range (n + 2), (if j + 1 ≤ n then a (j + 1) * A (j + 1) else 0) * e j := by
    rw [Finset.sum_range_succ' _ n, Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ _ n]
    rw [if_neg (by omega : ¬ (n + 1 + 1 ≤ n)), if_neg (by omega : ¬ (n + 1 ≤ n))]
    simp only [hA, zero_mul, mul_zero, zero_add, add_zero, Nat.add_sub_cancel, zero_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [if_pos (by omega : j + 1 ≤ n)]
    ring
  have L2 : ∑ k ∈ Finset.range (n + 1), a k * (B k * e k) =
      ∑ j ∈ Finset.range (n + 2), (if j ≤ n then a j * B j else 0) * e j := by
    rw [Finset.sum_range_succ _ (n + 1)]
    rw [if_neg (by omega : ¬ (n + 1 ≤ n)), zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [if_pos (by omega : k ≤ n)]
    ring
  have L3 : ∑ k ∈ Finset.range (n + 1), a k * (C k * e (k + 1)) =
      ∑ j ∈ Finset.range (n + 2), (if j = 0 then 0 else a (j - 1) * C (j - 1)) * e j := by
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [if_true, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  rw [L1, L2, L3]

private theorem ite_eq_of_zero {p : Prop} [Decidable p] {x : ℝ} (h : ¬p → x = 0) :
    (if p then x else 0) = x := by
  by_cases hp : p
  · simp [hp]
  · simp [hp, h hp]

/-- Exact finite closed form of the iterated Laplacian of the power law on the open unit disk. -/
theorem iterLaplacian2D_powerLaw (γ : ℝ) (n : ℕ) :
    Set.EqOn (iterLaplacian2D n (fun v => (1 - ‖v‖ ^ 2) ^ γ))
      (fun u => ∑ k ∈ Finset.range (n + 1), lapCoeff γ n k * lapBasis γ n k u)
      (Metric.ball 0 1) := by
  induction n with
  | zero =>
    intro u _
    simp [lapBasis, lapCoeff_zero_zero]
  | succ n ih =>
    intro u hu
    have hu' : ‖u‖ < 1 := by simpa using hu
    rw [iterLaplacian2D_succ, laplacian2D_eqOn_of_eqOn Metric.isOpen_ball ih hu]
    have hS : ∀ k ∈ Finset.range (n + 1),
        ContDiffAt ℝ 2 (fun v => lapCoeff γ n k * lapBasis γ n k v) u :=
      fun k _ => contDiffAt_const.mul (contDiffAt_lapBasis γ n k hu' 2)
    show laplacian2D (fun v => ∑ k ∈ Finset.range (n + 1), lapCoeff γ n k * lapBasis γ n k v) u =
      _
    rw [laplacian2D_sum (Finset.range (n + 1))
      (f := fun k v => lapCoeff γ n k * lapBasis γ n k v) hS]
    have hLap : ∀ k ∈ Finset.range (n + 1),
        laplacian2D (fun v => lapCoeff γ n k * lapBasis γ n k v) u =
        lapCoeff γ n k * (4 * ((k : ℝ) ^ 2 * lapBasis γ (n + 1) (k - 1) u
          - (γ - n - k) * (2 * k + 1) * lapBasis γ (n + 1) k u
          + (γ - n - k) * (γ - n - k - 1) * lapBasis γ (n + 1) (k + 1) u)) := by
      intro k _
      rw [laplacian2D_const_mul _ (contDiffAt_lapBasis γ n k hu' 2), laplacian2D_lapBasis γ n k hu']
    rw [Finset.sum_congr rfl hLap]
    have key := sum_threeTerm_regroup n (fun k => lapCoeff γ n k) (fun k => 4 * (k : ℝ) ^ 2)
      (fun k => -(4 * (γ - n - k) * (2 * k + 1))) (fun k => 4 * (γ - n - k) * (γ - n - k - 1))
      (fun j => lapBasis γ (n + 1) j u) (by simp)
    have lhs_eq : ∑ k ∈ Finset.range (n + 1),
        lapCoeff γ n k * (4 * ((k : ℝ) ^ 2 * lapBasis γ (n + 1) (k - 1) u
          - (γ - n - k) * (2 * k + 1) * lapBasis γ (n + 1) k u
          + (γ - n - k) * (γ - n - k - 1) * lapBasis γ (n + 1) (k + 1) u)) =
        ∑ k ∈ Finset.range (n + 1), lapCoeff γ n k * (4 * (k : ℝ) ^ 2 * lapBasis γ (n + 1) (k - 1) u
          + -(4 * (γ - n - k) * (2 * k + 1)) * lapBasis γ (n + 1) k u
          + 4 * (γ - n - k) * (γ - n - k - 1) * lapBasis γ (n + 1) (k + 1) u) :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [lhs_eq, key]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    have hA : (if j + 1 ≤ n then lapCoeff γ n (j + 1) * (4 * ((j + 1 : ℕ) : ℝ) ^ 2) else 0) =
        lapCoeff γ n (j + 1) * (4 * ((j + 1 : ℕ) : ℝ) ^ 2) :=
      ite_eq_of_zero (fun h => by rw [lapCoeff_of_lt (show n < j + 1 by omega), zero_mul])
    have hB : (if j ≤ n then lapCoeff γ n j * -(4 * (γ - n - (j : ℝ)) * (2 * (j : ℝ) + 1)) else 0) =
        lapCoeff γ n j * -(4 * (γ - n - (j : ℝ)) * (2 * (j : ℝ) + 1)) :=
      ite_eq_of_zero (fun h => by rw [lapCoeff_of_lt (show n < j by omega), zero_mul])
    rw [hA, hB]
    rcases j with _ | i
    · rw [lapCoeff_succ]
      simp <;> ring
    · rw [lapCoeff_succ]
      simp <;> ring

/-! ### Identification of `T_n` with the mean-value term -/

/-- Coefficient identity `c_{n,k} = 4ⁿ n! (n+1)! β_{n+k}(α) G_{n+k, 2k}` for `k ≤ n`. -/
theorem lapCoeff_eq_betaCoeff_mul_Gcoeff (α : ℝ) {n k : ℕ} (hk : k ≤ n) :
    lapCoeff (α / 2) n k =
      4 ^ n * (n.factorial : ℝ) * ((n + 1).factorial : ℝ) * betaCoeff α (n + k) *
        Gcoeff (n + k) (2 * k) := by
  have hC1 : ((n + k).choose (2 * k) : ℝ) =
      ((n + k).factorial : ℝ) / (((2 * k).factorial : ℝ) * ((n - k).factorial : ℝ)) := by
    rw [Nat.cast_choose ℝ (by omega : 2 * k ≤ n + k), show n + k - 2 * k = n - k by omega]
  have hC2 : ((Nat.choose (2 * k) (2 * k / 2)) : ℝ) =
      ((2 * k).factorial : ℝ) / ((k.factorial : ℝ) * (k.factorial : ℝ)) := by
    rw [show 2 * k / 2 = k by omega, Nat.cast_choose ℝ (by omega : k ≤ 2 * k),
      show 2 * k - k = k by omega]
  have hC3 : ((n.choose k : ℕ) : ℝ) =
      (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) :=
    Nat.cast_choose ℝ hk
  unfold lapCoeff betaCoeff Gcoeff fallingProd
  rw [show 2 * k / 2 = k by omega] at *
  rw [hC1, hC2, hC3]
  have hden : (2 * ((n + k : ℕ) : ℝ) - ((2 * k : ℕ) : ℝ) + 2) = 2 * ((n : ℝ) + 1) := by
    push_cast
    ring
  rw [hden, Nat.factorial_succ, show n + 1 = n + 1 from rfl]
  have hk0 : (k.factorial : ℝ) ≠ 0 := by positivity
  have hn0 : ((n - k).factorial : ℝ) ≠ 0 := by positivity
  have hn1 : ((n + k).factorial : ℝ) ≠ 0 := by positivity
  have hk2 : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  have hnn : (n.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- The basis functions on the real axis, in the variables `w = 1 - z²`, `v = 1/w`. -/
theorem lapBasis_ofReal (γ : ℝ) (n k : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    lapBasis γ n k (z : ℂ) = z ^ (2 * k) * (wVar z) ^ γ * (vVar z) ^ (n + k) := by
  unfold lapBasis
  rw [Complex.norm_real, Real.norm_of_nonneg hz0]
  have hw : 0 < 1 - z ^ 2 := by
    have : z ^ 2 < 1 := by nlinarith
    linarith
  unfold wVar vVar
  have e : γ - (n : ℝ) - (k : ℝ) = γ - ((n + k : ℕ) : ℝ) := by
    push_cast
    ring
  rw [e, Real.rpow_sub hw, Real.rpow_natCast, ← pow_mul, inv_pow]
  ring

/-- `T_n` reindexed by `k = m - n ∈ [0, n]`. -/
theorem T_n_eq_sum_range (α z p : ℝ) (n : ℕ) :
    T_n α z p n = (wVar z) ^ (α / 2) * p ^ (2 * n) *
      ∑ k ∈ Finset.range (n + 1),
        betaCoeff α (n + k) * Gcoeff (n + k) (2 * k) * z ^ (2 * k) * (vVar z) ^ (n + k) := by
  unfold T_n
  congr 1
  refine Finset.sum_nbij' (fun m => m - n) (fun k => n + k) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
    omega
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    omega
  · intro k _
    omega
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    simp only [show n + (m - n) = m by omega]

/-- Paper Sect. 5.4: the `n`-th term of the mean-value series (Eq. 484) for `f = (1-r²)^{α/2}` is
exactly `T_n`. -/
theorem T_n_eq_iterLaplacian2D (α : ℝ) {z : ℝ} (p : ℝ) (n : ℕ) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    T_n α z p n = (p ^ 2 / 4) ^ n / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) *
      iterLaplacian2D n (fun u => (1 - ‖u‖ ^ 2) ^ (α / 2)) (z : ℂ) := by
  rw [T_n_eq_sum_range]
  have hz : (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hz0]
    simpa using hz1
  have h := iterLaplacian2D_powerLaw (α / 2) n hz
  simp only at h
  rw [h]
  rw [Finset.mul_sum, Finset.mul_sum]
  have hp4 : (p ^ 2 / 4) ^ n * 4 ^ n = p ^ (2 * n) := by
    rw [← mul_pow, div_mul_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0), ← pow_mul]
  have hfac : (n.factorial : ℝ) * ((n + 1).factorial : ℝ) ≠ 0 := by positivity
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [lapCoeff_eq_betaCoeff_mul_Gcoeff α (by omega : k ≤ n), lapBasis_ofReal (α / 2) n k hz0 hz1]
  rw [← hp4]
  field_simp

/-- `S^P_N` is the `N`-th partial sum of the mean-value series of `(1 - r²)^{α/2}`. -/
theorem SP_N_eq_sum_iterLaplacian2D (α : ℝ) {z : ℝ} (p : ℝ) (N : ℕ) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    SP_N α z p N = ∑ n ∈ Finset.range (N + 1),
      (p ^ 2 / 4) ^ n / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) *
        iterLaplacian2D n (fun u => (1 - ‖u‖ ^ 2) ^ (α / 2)) (z : ℂ) := by
  unfold SP_N
  exact Finset.sum_congr rfl (fun n _ => T_n_eq_iterLaplacian2D α p n hz0 hz1)

/-! ### Signs -/

/-- For `0 < γ < 1` and `m ≥ 1`, `(-1)^m γ(γ-1)⋯(γ-m+1) < 0`. -/
theorem neg_one_pow_mul_fallingProd_neg {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {m : ℕ}
    (hm : 1 ≤ m) : (-1 : ℝ) ^ m * fallingProd γ m < 0 := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp [fallingProd]
    linarith
  | succ m hm ih =>
    have h1 : (γ - (m : ℝ)) < 0 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have e : (-1 : ℝ) ^ (m + 1) * fallingProd γ (m + 1) =
        -(γ - (m : ℝ)) * ((-1 : ℝ) ^ m * fallingProd γ m) := by
      rw [fallingProd_succ]
      ring
    rw [e]
    exact mul_neg_of_pos_of_neg (by linarith) ih

/-- Paper Thm. `thm:series`, sign part: `β_m(α) < 0` for `0 < α < 2`, `m ≥ 1`. -/
theorem betaCoeff_neg {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {m : ℕ} (hm : 1 ≤ m) :
    betaCoeff α m < 0 := by
  rw [betaCoeff_eq_fallingProd]
  have h := neg_one_pow_mul_fallingProd_neg (γ := α / 2) (by linarith) (by linarith) hm
  exact div_neg_of_neg_of_pos h (by positivity)

theorem Gcoeff_nonneg (m l : ℕ) : 0 ≤ Gcoeff m l := by
  unfold Gcoeff
  by_cases h : m < l
  · simp [Nat.choose_eq_zero_of_lt h]
  · rw [not_lt] at h
    have hl : (l : ℝ) ≤ m := by exact_mod_cast h
    have hpos : (0 : ℝ) < 2 * (m : ℝ) - l + 2 := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg (by norm_num) hpos.le)

/-- Paper Sect. 5.4: every `T_n` with `n ≥ 1` inherits the sign of `β_m`, `m ≥ 1`. -/
theorem T_n_nonpos {α z p : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hw : 0 < wVar z) {n : ℕ}
    (hn : 1 ≤ n) : T_n α z p n ≤ 0 := by
  unfold T_n
  have hw0 : 0 < (wVar z) ^ (α / 2) := Real.rpow_pos_of_pos hw _
  have hp : 0 ≤ p ^ (2 * n) := by
    rw [pow_mul]
    positivity
  have hv : 0 ≤ vVar z := by
    unfold vVar
    have : 0 < 1 - z ^ 2 := hw
    exact (inv_pos.mpr this).le
  have hS : ∑ m ∈ Finset.Icc n (2 * n),
      betaCoeff α m * Gcoeff m (2 * (m - n)) * z ^ (2 * (m - n)) * (vVar z) ^ m ≤ 0 := by
    apply Finset.sum_nonpos
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hβ : betaCoeff α m < 0 := betaCoeff_neg hα0 hα2 (by omega)
    have hG : 0 ≤ Gcoeff m (2 * (m - n)) := Gcoeff_nonneg _ _
    have hZ : 0 ≤ z ^ (2 * (m - n)) := by
      rw [pow_mul]
      positivity
    have hV : 0 ≤ (vVar z) ^ m := pow_nonneg hv m
    have key : 0 ≤ (-betaCoeff α m) * Gcoeff m (2 * (m - n)) * z ^ (2 * (m - n)) * (vVar z) ^ m :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hG) hZ) hV
    linarith
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hw0.le hp) hS

theorem T_n_zero (α z p : ℝ) : T_n α z p 0 = (wVar z) ^ (α / 2) := by
  simp [T_n, betaCoeff, Gcoeff]

/-- Homogeneity: `T_n(z, p) = (p²)ⁿ T_n(z, 1)`. -/
theorem T_n_homog (α z p : ℝ) (n : ℕ) : T_n α z p n = (p ^ 2) ^ n * T_n α z 1 n := by
  unfold T_n
  rw [one_pow, ← pow_mul]
  ring

/-! ### Regrouping theorem -/

/-- Reindexing `l = 2k` of the even-`l` sums in `MomentFormula`. -/
theorem sum_filter_even_eq_sum_range_half (m : ℕ) (F : ℕ → ℝ) :
    ∑ l ∈ (Finset.range (m + 1)).filter Even, F l = ∑ k ∈ Finset.range (m / 2 + 1), F (2 * k) := by
  have h : (Finset.range (m + 1)).filter Even =
      (Finset.range (m / 2 + 1)).image (fun k => 2 * k) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Nat.even_iff]
    constructor
    · rintro ⟨hl, he⟩
      exact ⟨l / 2, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨by omega, by omega⟩
  rw [h, Finset.sum_image (fun a _ b _ hab => by omega)]

/-- Absolute summability of the binomial series from the moment formula alone (`z + p < 1`). -/
theorem summable_abs_betaCoeff_mul_diskMoment {α z p : ℝ} (hα : 0 < α) (hz : 0 ≤ z)
    (hp : 0 ≤ p) (hzp : z + p < 1) (hmom : MomentFormula z p) :
    Summable fun m : ℕ => |betaCoeff α m| * diskMoment z p m := by
  have hw : 0 < wVar z := by
    unfold wVar
    nlinarith
  have hv : 0 < vVar z := by
    unfold vVar
    exact inv_pos.mpr hw
  have hε0 : 0 ≤ epsMax z p := by
    unfold epsMax
    exact div_nonneg (by nlinarith [mul_nonneg hz hp, sq_nonneg p]) hw.le
  have hε1 : epsMax z p < 1 := by
    unfold epsMax
    rw [div_lt_one hw]
    unfold wVar
    nlinarith
  have hεeq : epsMax z p = vVar z * (p * (2 * z + p)) := by
    unfold epsMax vVar wVar
    ring
  have hmomb : ∀ m : ℕ, |diskMoment z p m| ≤ epsMax z p ^ m := by
    intro m
    rw [hmom m, hεeq, mul_pow]
    have hterm : ∀ l ∈ Finset.range (m + 1),
        Gcoeff m l * z ^ l * p ^ (2 * m - l) ≤
          (2 * z) ^ l * p ^ (m - l) * (m.choose l : ℝ) * p ^ m := by
      intro l hl
      rw [Finset.mem_range] at hl
      have hc1 : (l.choose (l / 2) : ℝ) ≤ 2 ^ l := by
        exact_mod_cast Nat.choose_le_two_pow l (l / 2)
      have hlm : (l : ℝ) ≤ m := by exact_mod_cast (by omega : l ≤ m)
      have hden : (0 : ℝ) < 2 * (m : ℝ) - l + 2 := by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      have hc2 : (2 : ℝ) / (2 * (m : ℝ) - l + 2) ≤ 1 := by
        rw [div_le_one hden]
        linarith
      have hG : Gcoeff m l ≤ (m.choose l : ℝ) * 2 ^ l := by
        unfold Gcoeff
        have h0 : (0 : ℝ) ≤ (m.choose l : ℝ) * (l.choose (l / 2) : ℝ) := by positivity
        calc (m.choose l : ℝ) * (l.choose (l / 2) : ℝ) * (2 / (2 * (m : ℝ) - l + 2))
            ≤ (m.choose l : ℝ) * (l.choose (l / 2) : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left hc2 h0
          _ ≤ (m.choose l : ℝ) * 2 ^ l * 1 :=
              by gcongr
          _ = (m.choose l : ℝ) * 2 ^ l := mul_one _
      have hpow : p ^ (2 * m - l) = p ^ (m - l) * p ^ m := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow]
      calc Gcoeff m l * z ^ l * (p ^ (m - l) * p ^ m)
          ≤ ((m.choose l : ℝ) * 2 ^ l) * z ^ l * (p ^ (m - l) * p ^ m) := by
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg (pow_nonneg hp _) (pow_nonneg hp _))
            exact mul_le_mul_of_nonneg_right hG (pow_nonneg hz l)
        _ = (2 * z) ^ l * p ^ (m - l) * (m.choose l : ℝ) * p ^ m := by
            rw [mul_pow]
            ring
    have hS0 : 0 ≤ ∑ l ∈ (Finset.range (m + 1)).filter Even,
        Gcoeff m l * z ^ l * p ^ (2 * m - l) :=
      Finset.sum_nonneg fun l _ =>
        mul_nonneg (mul_nonneg (Gcoeff_nonneg _ _) (pow_nonneg hz _)) (pow_nonneg hp _)
    have hSle : ∑ l ∈ (Finset.range (m + 1)).filter Even, Gcoeff m l * z ^ l * p ^ (2 * m - l) ≤
        ∑ l ∈ Finset.range (m + 1), (2 * z) ^ l * p ^ (m - l) * (m.choose l : ℝ) * p ^ m := by
      refine le_trans (Finset.sum_le_sum fun l hl => hterm l (Finset.mem_range.mpr ?_)) ?_
      · exact (Finset.mem_range.mp (Finset.mem_filter.mp hl).1)
      · refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
        intro l _ _
        exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _)
          (pow_nonneg hp _)) (Nat.cast_nonneg _)) (pow_nonneg hp _)
    have hsum_eq : ∑ l ∈ Finset.range (m + 1), (2 * z) ^ l * p ^ (m - l) * (m.choose l : ℝ) * p ^ m
        = (p * (2 * z + p)) ^ m := by
      rw [← Finset.sum_mul, ← add_pow, mul_pow, mul_comm]
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg hv.le m) hS0)]
    exact mul_le_mul_of_nonneg_left (le_trans hSle (le_of_eq hsum_eq)) (pow_nonneg hv.le m)
  have hratio : Summable (fun m : ℕ => |betaCoeff α m| * epsMax z p ^ m) := by
    have hr1 : (1 + epsMax z p) / 2 < 1 := by linarith
    have hεr : epsMax z p < (1 + epsMax z p) / 2 := by linarith
    have hpos : 0 < (1 + epsMax z p) / 2 - epsMax z p := by linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (epsMax z p * α / (2 * ((1 + epsMax z p) / 2 - epsMax z p)))
    apply summable_of_ratio_norm_eventually_le hr1
    filter_upwards [eventually_ge_atTop N] with m hm
    have hm' : (N : ℝ) ≤ m := by exact_mod_cast hm
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hβ : |betaCoeff α (m + 1)| = |betaCoeff α m| * (|α / 2 - m| / ((m : ℝ) + 1)) := by
      unfold betaCoeff
      rw [Finset.prod_range_succ, Nat.factorial_succ]
      simp only [Nat.cast_mul, Nat.cast_succ]
      have hm1 : |(m : ℝ) + 1| = (m : ℝ) + 1 := abs_of_nonneg (by positivity)
      have hf : |(m.factorial : ℝ)| = (m.factorial : ℝ) := abs_of_nonneg (by positivity)
      simp only [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hm1, hf]
      rw [div_mul_div_comm, mul_comm ((m : ℝ) + 1) (m.factorial : ℝ)]
    show ‖|betaCoeff α (m + 1)| * epsMax z p ^ (m + 1)‖ ≤
      (1 + epsMax z p) / 2 * ‖|betaCoeff α m| * epsMax z p ^ m‖
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hε0 _)),
      Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hε0 _)), hβ, pow_succ]
    have h1 : |α / 2 - m| ≤ (m : ℝ) + α / 2 := by
      rw [abs_le]
      constructor <;> linarith
    have hN' : epsMax z p * α / (2 * ((1 + epsMax z p) / 2 - epsMax z p)) < m :=
      lt_of_lt_of_le hN hm'
    rw [div_lt_iff₀ (by linarith)] at hN'
    have hq : |α / 2 - m| / ((m : ℝ) + 1) * epsMax z p ≤ (1 + epsMax z p) / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right h1 hε0]
    have hT : 0 ≤ |betaCoeff α m| * epsMax z p ^ m :=
      mul_nonneg (abs_nonneg _) (pow_nonneg hε0 _)
    calc |betaCoeff α m| * (|α / 2 - m| / ((m : ℝ) + 1)) * (epsMax z p ^ m * epsMax z p)
        = (|betaCoeff α m| * epsMax z p ^ m) * (|α / 2 - m| / ((m : ℝ) + 1) * epsMax z p) := by ring
      _ ≤ (|betaCoeff α m| * epsMax z p ^ m) * ((1 + epsMax z p) / 2) :=
          mul_le_mul_of_nonneg_left hq hT
      _ = (1 + epsMax z p) / 2 * (|betaCoeff α m| * epsMax z p ^ m) := by ring
  exact Summable.of_norm_bounded hratio (fun m => by
    rw [Real.norm_eq_abs, abs_mul, abs_abs]
    exact mul_le_mul_of_nonneg_left (hmomb m) (abs_nonneg _))

/-- Paper Sect. 5.4: absolute convergence justifies regrouping the series by powers of `p`. -/
theorem hasSum_T_n {α z p : ℝ} (hz : 0 ≤ z) (hp : 0 ≤ p) (hw : 0 < wVar z)
    (hmom : MomentFormula z p)
    (habs : Summable fun m : ℕ => |betaCoeff α m| * diskMoment z p m) :
    HasSum (T_n α z p) (∑' m : ℕ, (wVar z) ^ (α / 2) * (betaCoeff α m * diskMoment z p m)) := by
  classical
  set w' : ℝ := (wVar z) ^ (α / 2) with hw'
  have hw'0 : 0 < w' := Real.rpow_pos_of_pos hw _
  have hv : 0 ≤ vVar z := by
    unfold vVar
    exact (inv_pos.mpr hw).le
  let c : ℕ → ℕ → ℝ := fun m k =>
    if 2 * k ≤ m then Gcoeff m (2 * k) * z ^ (2 * k) * p ^ (2 * (m - k)) * (vVar z) ^ m else 0
  have hc0 : ∀ m k, 0 ≤ c m k := by
    intro m k
    simp only [c]
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg (Gcoeff_nonneg _ _) (pow_nonneg hz _))
        (pow_nonneg hp _)) (pow_nonneg hv _)
    · exact le_rfl
  have hcfib : ∀ m, HasSum (fun k => c m k) (diskMoment z p m) := by
    intro m
    have hz0 : ∀ k ∉ Finset.range (m / 2 + 1), c m k = 0 := by
      intro k hk
      simp only [Finset.mem_range] at hk
      simp only [c]
      rw [if_neg (by omega)]
    have h1 : HasSum (fun k => c m k) (∑ k ∈ Finset.range (m / 2 + 1), c m k) :=
      hasSum_sum_of_ne_finset_zero hz0
    convert h1 using 1
    rw [hmom m, sum_filter_even_eq_sum_range_half, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hk
    simp only [c]
    rw [if_pos (by omega), show 2 * m - 2 * k = 2 * (m - k) by omega]
    ring
  let b : ℕ × ℕ → ℝ := fun x => w' * betaCoeff α x.1 * c x.1 x.2
  have hnorm : ∀ x, ‖b x‖ = w' * |betaCoeff α x.1| * c x.1 x.2 := by
    intro x
    simp only [b]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hw'0.le, Real.norm_eq_abs,
      Real.norm_of_nonneg (hc0 _ _)]
  have hbs : Summable fun x => ‖b x‖ := by
    refine (summable_prod_of_nonneg (fun x => norm_nonneg _)).mpr ⟨?_, ?_⟩
    · intro m
      have := (hcfib m).summable.mul_left (w' * |betaCoeff α m|)
      refine this.congr fun k => ?_
      rw [hnorm]
    · have h2 : ∀ m, ∑' k, ‖b (m, k)‖ = w' * (|betaCoeff α m| * diskMoment z p m) := by
        intro m
        have : ∀ k, ‖b (m, k)‖ = (w' * |betaCoeff α m|) * c m k := fun k => hnorm (m, k)
        simp only [this]
        rw [tsum_mul_left, (hcfib m).tsum_eq]
        ring
      simp only [h2]
      exact habs.mul_left w'
  have hb : HasSum b (∑' x, b x) := (hbs.of_norm).hasSum
  have hbm : HasSum (fun m : ℕ => w' * (betaCoeff α m * diskMoment z p m)) (∑' x, b x) := by
    refine hb.prod_fiberwise fun m => ?_
    have := (hcfib m).mul_left (w' * betaCoeff α m)
    convert this using 1
    ring
  let φ : ℕ × ℕ → ℕ × ℕ := fun x => (x.1 + x.2, x.2)
  have hinj : Function.Injective φ := by
    intro x y hxy
    simp only [φ, Prod.mk.injEq] at hxy
    exact Prod.ext (by omega) hxy.2
  have hrange : ∀ x, x ∉ Set.range φ → b x = 0 := by
    intro x hx
    obtain ⟨m, k⟩ := x
    by_cases hk : 2 * k ≤ m
    · exact absurd ⟨(m - k, k), by simp only [φ]; ext <;> simp <;> omega⟩ hx
    · simp only [b, c]
      rw [if_neg hk]
      ring
  have ha : HasSum (b ∘ φ) (∑' x, b x) := (hinj.hasSum_iff hrange).mpr hb
  have hT : HasSum (T_n α z p) (∑' x, b x) := by
    refine ha.prod_fiberwise fun n => ?_
    have hz0 : ∀ k ∉ Finset.range (n + 1), (b ∘ φ) (n, k) = 0 := by
      intro k hk
      simp only [Finset.mem_range] at hk
      simp only [Function.comp, b, φ, c]
      rw [if_neg (by omega)]
      ring
    have h1 : HasSum (fun k => (b ∘ φ) (n, k)) (∑ k ∈ Finset.range (n + 1), (b ∘ φ) (n, k)) :=
      hasSum_sum_of_ne_finset_zero hz0
    convert h1 using 1
    rw [T_n_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hk
    simp only [Function.comp, b, φ, c]
    rw [if_pos (by omega), show 2 * (n + k - k) = 2 * n by omega]
    ring
  rw [hbm.tsum_eq]
  exact hT

/-- The regrouped series sums to `D_α` (combining `hasSum_T_n` with Track 1's `thm:series`). -/
theorem hasSum_T_n_D_alpha {α z p : ℝ} (hα : 0 < α) (hz : 0 ≤ z) (hp : 0 < p) (hzp : z + p < 1)
    (hmom : MomentFormula z p) (hser : SeriesFormula α z p) :
    HasSum (T_n α z p) (D_alpha α z p) := by
  have hw : 0 < wVar z := by
    unfold wVar
    nlinarith
  have habs := summable_abs_betaCoeff_mul_diskMoment hα hz hp.le hzp hmom
  have h := hasSum_T_n hz hp.le hw hmom habs
  rw [hser.tsum_eq] at h
  exact h

/-! ### Explicit low orders for `α = 1` (paper Eq. 492) and the two-term form -/

theorem T_n_one_zero (z p : ℝ) : T_n 1 z p 0 = (wVar z) ^ ((1 : ℝ) / 2) := by
  rw [T_n_zero]

theorem T_n_one_one {z : ℝ} (p : ℝ) (hw : wVar z ≠ 0) :
    T_n 1 z p 1 = (wVar z) ^ ((1 : ℝ) / 2) * (-(p ^ 2 / 8) * (vVar z + vVar z ^ 2)) := by
  have hs : Finset.Icc 1 (2 * 1) = {1, 2} := by decide
  have hv0 : vVar z ≠ 0 := inv_ne_zero hw
  have hz2 : z ^ 2 = 1 - (vVar z)⁻¹ := by
    have : (vVar z)⁻¹ = 1 - z ^ 2 := by
      unfold vVar
      rw [inv_inv]
    rw [this]
    ring
  unfold T_n
  rw [hs, Finset.sum_pair (by norm_num)]
  norm_num [betaCoeff, Gcoeff, Nat.choose]
  rw [hz2]
  field_simp
  ring

theorem T_n_one_two {z : ℝ} (p : ℝ) (hw : wVar z ≠ 0) :
    T_n 1 z p 2 = (wVar z) ^ ((1 : ℝ) / 2) *
      (p ^ 4 / 192 * (vVar z ^ 2 + 6 * vVar z ^ 3 - 15 * vVar z ^ 4)) := by
  have hs : Finset.Icc 2 (2 * 2) = {2, 3, 4} := by decide
  have hv0 : vVar z ≠ 0 := inv_ne_zero hw
  have hz2 : z ^ 2 = 1 - (vVar z)⁻¹ := by
    have : (vVar z)⁻¹ = 1 - z ^ 2 := by
      unfold vVar
      rw [inv_inv]
    rw [this]
    ring
  unfold T_n
  rw [hs]
  norm_num [Finset.sum_insert, betaCoeff, Gcoeff, Nat.choose]
  simp only [show z ^ 4 = (z ^ 2) ^ 2 by ring, hz2]
  field_simp
  ring

theorem T_n_one_three {z : ℝ} (p : ℝ) (hw : wVar z ≠ 0) :
    T_n 1 z p 3 = (wVar z) ^ ((1 : ℝ) / 2) *
      (-(p ^ 6 / 1024) *
        (vVar z ^ 3 + 15 * vVar z ^ 4 - 105 * vVar z ^ 5 + 105 * vVar z ^ 6)) := by
  have hs : Finset.Icc 3 (2 * 3) = {3, 4, 5, 6} := by decide
  have hv0 : vVar z ≠ 0 := inv_ne_zero hw
  have hz2 : z ^ 2 = 1 - (vVar z)⁻¹ := by
    have : (vVar z)⁻¹ = 1 - z ^ 2 := by
      unfold vVar
      rw [inv_inv]
    rw [this]
    ring
  unfold T_n
  rw [hs]
  norm_num [Finset.sum_insert, betaCoeff, Gcoeff, Nat.choose]
  simp only [show z ^ 6 = (z ^ 2) ^ 3 by ring, show z ^ 4 = (z ^ 2) ^ 2 by ring, hz2]
  field_simp
  ring

/-- Paper Eq. (492): the `p`-truncation of `D_1` through `O(p⁶)`. -/
theorem SP_N_one_three {z : ℝ} (p : ℝ) (hw : wVar z ≠ 0) :
    SP_N 1 z p 3 = (wVar z) ^ ((1 : ℝ) / 2) *
      (1 - p ^ 2 / 8 * (vVar z + vVar z ^ 2)
        + p ^ 4 / 192 * (vVar z ^ 2 + 6 * vVar z ^ 3 - 15 * vVar z ^ 4)
        - p ^ 6 / 1024 *
          (vVar z ^ 3 + 15 * vVar z ^ 4 - 105 * vVar z ^ 5 + 105 * vVar z ^ 6)) := by
  unfold SP_N
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [T_n_one_zero z p, T_n_one_one p hw, T_n_one_two p hw, T_n_one_three p hw]
  ring

/-- The `n = 1` term is the mean-value correction `(p²/8) Δ I` at the occulter centre. -/
theorem T_n_one_eq_laplacian2D (α : ℝ) {z : ℝ} (p : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    T_n α z p 1 =
      p ^ 2 / 8 * laplacian2D (fun u => (1 - ‖u‖ ^ 2) ^ (α / 2)) (z : ℂ) := by
  rw [T_n_eq_iterLaplacian2D α p 1 hz0 hz1]
  simp only [iterLaplacian2D, Function.iterate_one]
  congr 1
  norm_num [Nat.factorial]
  ring

/-- Paper Sect. 5.4 (Ohta et al. 2005, qpower2): the first two terms are `I(z) + (p²/8) ΔI(z)`
with the radial Laplacian `ΔI = I'' + I'/r` of the intensity profile `I(r) = (1 - r²)^{α/2}`. -/
theorem T_n_zero_add_T_n_one_eq_radial (α : ℝ) {z : ℝ} (p : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    T_n α z p 0 + T_n α z p 1 =
      (1 - z ^ 2) ^ (α / 2) +
        p ^ 2 / 8 * (deriv (deriv fun r : ℝ => (1 - r ^ 2) ^ (α / 2)) z +
          deriv (fun r : ℝ => (1 - r ^ 2) ^ (α / 2)) z / z) := by
  have hz2 : 0 < 1 - z ^ 2 := by nlinarith
  have hzc : ‖(z : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hz0.le]
    exact hz1
  have hpow : ∀ (e r : ℝ), 0 < 1 - r ^ 2 →
      HasDerivAt (fun r : ℝ => (1 - r ^ 2) ^ e) (-(2 * e * r) * (1 - r ^ 2) ^ (e - 1)) r := by
    intro e r hr
    have h1 : HasDerivAt (fun r : ℝ => 1 - r ^ 2) (-(2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).const_sub 1
    have h2 := h1.rpow_const (p := e) (Or.inl hr.ne')
    convert h2 using 1
    ring
  have hc : Continuous fun r : ℝ => 1 - r ^ 2 := by fun_prop
  have hev : ∀ᶠ r in 𝓝 z, 0 < 1 - r ^ 2 := (hc.tendsto z).eventually (lt_mem_nhds hz2)
  have hd1 : deriv (fun r : ℝ => (1 - r ^ 2) ^ (α / 2)) =ᶠ[𝓝 z]
      (fun r : ℝ => -(2 * (α / 2) * r) * (1 - r ^ 2) ^ (α / 2 - 1)) :=
    hev.mono fun r hr => (hpow (α / 2) r hr).deriv
  have hlin : HasDerivAt (fun r : ℝ => -(2 * (α / 2) * r)) (-(2 * (α / 2) * 1)) z :=
    ((hasDerivAt_id' z).const_mul (2 * (α / 2))).neg
  have hG : HasDerivAt (fun r : ℝ => -(2 * (α / 2) * r) * (1 - r ^ 2) ^ (α / 2 - 1))
      _ z := hlin.mul (hpow (α / 2 - 1) z hz2)
  rw [T_n_zero, T_n_one_eq_laplacian2D α p hz0.le hz1, laplacian2D_one_sub_normSq_rpow (α / 2) hzc,
    hd1.deriv_eq, hG.deriv, (hpow (α / 2) z hz2).deriv]
  rw [Complex.norm_real, Real.norm_of_nonneg hz0.le]
  unfold wVar
  rw [show α / 2 - 1 - 1 = α / 2 - 2 by ring]
  have hY : (1 - z ^ 2) ^ (α / 2 - 1) = (1 - z ^ 2) ^ (α / 2 - 2) * (1 - z ^ 2) := by
    rw [← Real.rpow_add_one hz2.ne']
    congr 1
    ring
  rw [hY]
  have hz0' : z ≠ 0 := hz0.ne'
  field_simp
  ring

end Pizzetti.MeanValue
