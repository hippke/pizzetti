import Mathlib
import TauCeti.Analysis.Green.IndexOne
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Analysis.Contour.Curve.Circle.Basic
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle
import TauCeti.MeasureTheory.Integral.Disc
import TauCeti.MeasureTheory.Integral.PolarCoord
import Pizzetti.Defs
import Pizzetti.MeanValue.Regroup

/-!
# Track 2b: mean-value expansion with remainder (supplement Prop. 1, Sect. S1.1)

Circle means `m_f(ρ)`, the log-kernel operator `(𝒯 g)(ρ) = ∫₀^ρ s log(ρ/s) g(s) ds`, Green's
identity `2πρ m_f'(ρ) = ∫_{|x - c| ≤ ρ} Δf dA` (via `TauCeti.Green.green_ac_flux`), the recursion
`m_f = f(c) + 𝒯 m_{Δf}`, the two-sided bound of the remainder, and supplement Proposition 1
(`prop_lagrange`, Eq. S5). For `f = (1 - r²)^γ`, `0 < γ < 1`, we prove `Δⁿ f ≤ 0` and that
`|Δⁿ f|` increases with `r` (`n ≥ 1`), which gives the two-sided remainder bound between
`r = max(0, z-p)` and `r = z + p`.

The remainder bound is derived without an explicit kernel: `𝒯` is monotone, and its action on
`s^{2j}` is explicit, so an induction on `N` gives
`mn · a_{N+1} ρ^{2N+2} ≤ m_f(ρ) - ∑_{j ≤ N} a_j ρ^{2j} Δʲf(c) ≤ mx · a_{N+1} ρ^{2N+2}`.

The blueprint with proof briefs is `plans/track2.md`.
-/

noncomputable section

open Real Finset MeasureTheory Filter Topology Metric

namespace Pizzetti.MeanValue

/-! ### Definitions -/

/-- Circle mean `m_f(ρ) = (2π)⁻¹ ∫₀^{2π} f(c + ρ e^{iφ}) dφ`. -/
def circleAvg (c : ℂ) (ρ : ℝ) (f : ℂ → ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ φ in (0 : ℝ)..2 * π, f (c + ρ * Complex.exp (φ * Complex.I))

/-- The log-kernel operator `(𝒯 g)(ρ) = ∫₀^ρ s log(ρ/s) g(s) ds` (supplement Sect. S1.1). -/
def T_op (g : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..ρ, s * Real.log (ρ / s) * g s

/-- Area mean over the closed disk of radius `ρ` about an arbitrary centre `c`. -/
def ballAvg (c : ℂ) (ρ : ℝ) (f : ℂ → ℝ) : ℝ :=
  (π * ρ ^ 2)⁻¹ * ∫ u in Metric.closedBall c ρ, f u

theorem diskAvg_eq_ballAvg (z p : ℝ) (f : ℂ → ℝ) : diskAvg z p f = ballAvg (z : ℂ) p f := rfl

theorem circleAvg_eq_circleAverage (c : ℂ) (ρ : ℝ) (f : ℂ → ℝ) :
    circleAvg c ρ f = Real.circleAverage f c ρ := by
  rw [Real.circleAverage_def, smul_eq_mul]
  rfl

/-! ### Circle means -/

@[simp]
theorem circleAvg_zero (c : ℂ) (f : ℂ → ℝ) : circleAvg c 0 f = f c := by
  have hπ : (2 * π) ≠ 0 := by positivity
  simp only [circleAvg, Complex.ofReal_zero, zero_mul, add_zero, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hπ, one_mul]

theorem continuousOn_circleAvg {f : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hf : ContinuousOn f (Metric.ball c R)) :
    ContinuousOn (fun r => circleAvg c r f) (Set.Ico 0 R) := by
  have hsub : ContinuousOn f {z : ℂ | ‖z - c‖ ∈ Set.Ico 0 R} := by
    apply hf.mono
    intro z hz
    show dist z c < R
    rw [dist_eq_norm]
    exact hz.2
  have h : ContinuousOn (circleAverage f c) (Set.Ico 0 R) :=
    ContinuousOn.circleAverage hsub (fun r hr => hr.1)
  have hfun : (fun r => circleAvg c r f) = circleAverage f c :=
    funext fun r => circleAvg_eq_circleAverage c r f
  rw [hfun]
  exact h

/-- A point of the circle of radius `ρ ≥ 0` about `c`, parametrised by `φ`, lies in the ball. -/
private lemma circlePt_mem_closedBall {c : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (φ : ℝ) :
    c + ρ * Complex.exp (φ * Complex.I) ∈ Metric.closedBall c ρ := by
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ]

/-- A point of the circle of radius `ρ ≥ 0` about `c`, parametrised by `φ`, lies on the sphere. -/
private lemma circlePt_mem_sphere {c : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (φ : ℝ) :
    c + ρ * Complex.exp (φ * Complex.I) ∈ Metric.sphere c ρ := by
  rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ]

/-- Circle integrability of a function continuous on the closed disc. -/
private lemma intervalIntegrable_circle {f : ℂ → ℝ} {c : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hf : ContinuousOn f (Metric.closedBall c ρ)) :
    IntervalIntegrable (fun φ : ℝ => f (c + ρ * Complex.exp (φ * Complex.I)))
      MeasureTheory.volume 0 (2 * π) := by
  apply ContinuousOn.intervalIntegrable
  have hcont : ContinuousOn (fun φ : ℝ => c + ρ * Complex.exp (φ * Complex.I))
      (Set.uIcc 0 (2 * π)) := by
    apply Continuous.continuousOn
    fun_prop
  exact hf.comp hcont (fun φ _ => circlePt_mem_closedBall hρ φ)

theorem circleAvg_le_of_forall_le {f : ℂ → ℝ} {c : ℂ} {ρ a : ℝ} (hρ : 0 ≤ ρ)
    (hf : ContinuousOn f (Metric.closedBall c ρ)) (h : ∀ u ∈ Metric.sphere c ρ, f u ≤ a) :
    circleAvg c ρ f ≤ a := by
  have hint := intervalIntegrable_circle hρ hf
  have hle : ∫ φ in (0 : ℝ)..2 * π, f (c + ρ * Complex.exp (φ * Complex.I)) ≤
      ∫ φ in (0 : ℝ)..2 * π, a :=
    intervalIntegral.integral_mono_on (by positivity) hint intervalIntegrable_const
      (fun φ _ => h _ (circlePt_mem_sphere hρ φ))
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
  have hpi : (2 * π) ≠ 0 := by positivity
  have h2 : (2 * π)⁻¹ * (2 * π * a) = a := by
    rw [← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
  unfold circleAvg
  calc _ ≤ (2 * π)⁻¹ * (2 * π * a) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = a := h2

theorem le_circleAvg_of_forall_le {f : ℂ → ℝ} {c : ℂ} {ρ a : ℝ} (hρ : 0 ≤ ρ)
    (hf : ContinuousOn f (Metric.closedBall c ρ)) (h : ∀ u ∈ Metric.sphere c ρ, a ≤ f u) :
    a ≤ circleAvg c ρ f := by
  have hint := intervalIntegrable_circle hρ hf
  have hle : ∫ φ in (0 : ℝ)..2 * π, a ≤
      ∫ φ in (0 : ℝ)..2 * π, f (c + ρ * Complex.exp (φ * Complex.I)) :=
    intervalIntegral.integral_mono_on (by positivity) intervalIntegrable_const hint
      (fun φ _ => h _ (circlePt_mem_sphere hρ φ))
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
  have hpi : (2 * π) ≠ 0 := by positivity
  have h2 : (2 * π)⁻¹ * (2 * π * a) = a := by
    rw [← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
  unfold circleAvg
  calc a = (2 * π)⁻¹ * (2 * π * a) := h2.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)

/-- Polar coordinates about `c`: `∫_{|u-c| ≤ ρ} g = 2π ∫₀^ρ s m_g(s) ds`. -/
theorem integral_closedBall_eq_integral_circleAvg {g : ℂ → ℝ} {c : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hg : ContinuousOn g (Metric.closedBall c ρ)) :
    ∫ u in Metric.closedBall c ρ, g u = 2 * π * ∫ s in (0 : ℝ)..ρ, s * circleAvg c s g := by
  have hset : {z : ℂ | 0 ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ ρ} = Metric.closedBall c ρ := by
    ext z
    simp [Metric.mem_closedBall, dist_eq_norm]
  have hint : IntegrableOn g {z : ℂ | 0 ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ ρ} := by
    rw [hset]
    exact hg.integrableOn_compact (isCompact_closedBall c ρ)
  have h := TauCeti.integral_annulus_eq_integral_circleMap (f := g) (z₀ := c) (a := 0) (b := ρ)
    le_rfl hρ hint
  rw [hset] at h
  rw [h]
  have key : ∀ r : ℝ, r • ∫ θ in -π..π, g (circleMap c r θ) =
      2 * π * (r * circleAvg c r g) := by
    intro r
    have hper : Function.Periodic (fun θ : ℝ => g (circleMap c r θ)) (2 * π) := by
      intro θ
      show g (circleMap c r (θ + 2 * π)) = g (circleMap c r θ)
      rw [(periodic_circleMap c r) θ]
    have h2 := hper.intervalIntegral_add_eq (-π) 0
    rw [show -π + 2 * π = π by ring, zero_add] at h2
    have h3 : circleAvg c r g = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, g (circleMap c r θ) := rfl
    rw [smul_eq_mul, h2, h3]
    have hpi : (2 * π) ≠ 0 := by positivity
    field_simp
  simp only [key]
  rw [intervalIntegral.integral_const_mul]

/-- The area mean as a radial average of circle means: `⟨g⟩ = (2/ρ²) ∫₀^ρ s m_g(s) ds`. -/
theorem ballAvg_eq_integral_circleAvg {g : ℂ → ℝ} {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : ContinuousOn g (Metric.closedBall c ρ)) :
    ballAvg c ρ g = 2 / ρ ^ 2 * ∫ s in (0 : ℝ)..ρ, s * circleAvg c s g := by
  unfold ballAvg
  rw [integral_closedBall_eq_integral_circleAvg hρ.le hg]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hρ0 : ρ ≠ 0 := hρ.ne'
  field_simp

/-! ### Green's identity for circle means -/

/-- The outward flux integrand of `(∂f/∂X, ∂f/∂Y)` through `circleMap c ρ` is `ρ ∂_r f`. -/
theorem flux_integrand_circleMap (f : ℂ → ℝ) (c : ℂ) (ρ t : ℝ) :
    fderiv ℝ f (circleMap c ρ t) 1 * (deriv (circleMap c ρ) t).im -
        fderiv ℝ f (circleMap c ρ t) Complex.I * (deriv (circleMap c ρ) t).re =
      ρ * fderiv ℝ f (circleMap c ρ t) (Complex.exp (t * Complex.I)) := by
  have hexp : Complex.exp (t * Complex.I) = Real.cos t • (1 : ℂ) + Real.sin t • Complex.I := by
    apply Complex.ext <;>
      simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.add_re,
        Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.one_re, Complex.one_im,
        Complex.I_re, Complex.I_im, smul_eq_mul] <;> ring
  have hz_re : (circleMap 0 ρ t).re = ρ * Real.cos t := by
    simp [circleMap, Complex.exp_ofReal_mul_I_re]
  have hz_im : (circleMap 0 ρ t).im = ρ * Real.sin t := by
    simp [circleMap, Complex.exp_ofReal_mul_I_im]
  rw [deriv_circleMap, hexp, map_add, map_smul, map_smul]
  simp only [Complex.mul_I_im, Complex.mul_I_re, hz_re, hz_im, smul_eq_mul]
  ring

/-- Green's theorem on the disk `|u - c| ≤ ρ` (via `TauCeti.Green.green_ac_flux`):
`∫₀^{2π} ρ ∂_r f(c + ρ e^{it}) dt = ∫_{|u-c| ≤ ρ} Δf dA`. -/
theorem integral_flux_circleMap_eq_integral_laplacian2D {f : ℂ → ℝ} {c : ℂ} {R ρ : ℝ}
    (hf : ContDiffOn ℝ 2 f (Metric.ball c R)) (hρ : 0 < ρ) (hρR : ρ < R) :
    ∫ t in (0 : ℝ)..2 * π, ρ * fderiv ℝ f (circleMap c ρ t) (Complex.exp (t * Complex.I)) =
      ∫ u in Metric.closedBall c ρ, laplacian2D f u := by
  have hper := periodic_circleMap c ρ 0
  rw [zero_add] at hper
  have hsub : TauCeti.filledHull (circleMap c ρ '' Set.uIcc 0 (2 * π)) ⊆ Metric.ball c R := by
    rw [Complex.image_circleMap_uIcc, abs_of_pos hρ, TauCeti.filledHull_sphere c hρ.le]
    exact Metric.closedBall_subset_ball hρR
  have hD : ContDiffOn ℝ 1 (fderiv ℝ f) (Metric.ball c R) :=
    hf.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  have hX : ContDiffOn ℝ 1 (fun v => fderiv ℝ f v 1) (Metric.ball c R) :=
    hD.clm_apply contDiffOn_const
  have hY : ContDiffOn ℝ 1 (fun v => fderiv ℝ f v Complex.I) (Metric.ball c R) :=
    hD.clm_apply contDiffOn_const
  have hindex : ∀ z ∈ TauCeti.filledHull (circleMap c ρ '' Set.uIcc 0 (2 * π)) \
      circleMap c ρ '' Set.uIcc 0 (2 * π),
      TauCeti.Contour.windingNumber (circleMap c ρ) 0 (2 * π) z = 1 := by
    intro z hz
    have h1 : z ∈ Metric.closedBall c ρ := by
      have := hz.1
      rwa [Complex.image_circleMap_uIcc, abs_of_pos hρ, TauCeti.filledHull_sphere c hρ.le] at this
    have h2 : z ∉ Metric.sphere c ρ := by
      have := hz.2
      rwa [Complex.image_circleMap_uIcc, abs_of_pos hρ] at this
    have h3 : z ∈ Metric.ball c ρ := by
      rw [← Metric.closedBall_sdiff_sphere]
      exact ⟨h1, h2⟩
    exact TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt (Metric.mem_ball.mp h3)
  have hG := (TauCeti.Green.green_ac_flux (γ := circleMap c ρ) (a := 0) (b := 2 * π)
    (U := Metric.ball c R) (X := fun v => fderiv ℝ f v 1)
    (Y := fun v => fderiv ℝ f v Complex.I) (by positivity)
    (TauCeti.absolutelyContinuousOnInterval_circleMap c ρ 0 (2 * π)) hper.symm
    Metric.isOpen_ball hsub hX hY hindex).2.2
  have hset2 : TauCeti.filledHull (circleMap c ρ '' Set.uIcc 0 (2 * π)) \
      circleMap c ρ '' Set.uIcc 0 (2 * π) = Metric.ball c ρ := by
    rw [Complex.image_circleMap_uIcc, abs_of_pos hρ, TauCeti.filledHull_sphere c hρ.le,
      Metric.closedBall_sdiff_sphere]
  have hG' : ∫ t in (0 : ℝ)..2 * π, (fderiv ℝ f (circleMap c ρ t) 1 *
        (deriv (circleMap c ρ) t).im - fderiv ℝ f (circleMap c ρ t) Complex.I *
        (deriv (circleMap c ρ) t).re) =
      ∫ z in Metric.ball c ρ, laplacian2D f z := by
    have := hG
    rw [hset2] at this
    exact this
  have hball : ∫ z in Metric.ball c ρ, laplacian2D f z =
      ∫ u in Metric.closedBall c ρ, laplacian2D f u :=
    setIntegral_congr_set (MeasureTheory.Measure.addHaar_closedBall_ae_eq_ball
      MeasureTheory.volume c ρ).symm
  calc ∫ t in (0 : ℝ)..2 * π, ρ * fderiv ℝ f (circleMap c ρ t) (Complex.exp (t * Complex.I))
      = ∫ t in (0 : ℝ)..2 * π, (fderiv ℝ f (circleMap c ρ t) 1 *
          (deriv (circleMap c ρ) t).im - fderiv ℝ f (circleMap c ρ t) Complex.I *
          (deriv (circleMap c ρ) t).re) :=
        intervalIntegral.integral_congr (fun t _ => (flux_integrand_circleMap f c ρ t).symm)
    _ = ∫ z in Metric.ball c ρ, laplacian2D f z := hG'
    _ = ∫ u in Metric.closedBall c ρ, laplacian2D f u := hball

/-- Differentiation of the circle mean in the radius. -/
theorem hasDerivAt_circleAvg {f : ℂ → ℝ} {c : ℂ} {R ρ : ℝ}
    (hf : ContDiffOn ℝ 1 f (Metric.ball c R)) (hρ : 0 < ρ) (hρR : ρ < R) :
    HasDerivAt (fun r => circleAvg c r f)
      ((2 * π)⁻¹ *
        ∫ t in (0 : ℝ)..2 * π, fderiv ℝ f (circleMap c ρ t) (Complex.exp (t * Complex.I))) ρ := by
  set ρ' : ℝ := (ρ + R) / 2 with hρ'
  have hρρ' : ρ < ρ' := by rw [hρ']; linarith
  have hρ'R : ρ' < R := by rw [hρ']; linarith
  have hcont' : ContinuousOn (fderiv ℝ f) (Metric.ball c R) :=
    hf.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
  obtain ⟨C, hC⟩ := (isCompact_closedBall c ρ').exists_bound_of_continuousOn
    (hcont'.mono (Metric.closedBall_subset_ball hρ'R))
  have hs_mem : Set.Ioo (ρ / 2) ρ' ∈ 𝓝 ρ := Ioo_mem_nhds (by linarith) hρρ'
  have hρmem : ρ ∈ Set.Ioo (ρ / 2) ρ' := ⟨by linarith, hρρ'⟩
  have hnorm_e : ∀ t : ℝ, ‖Complex.exp (t * Complex.I)‖ = 1 :=
    fun t => Complex.norm_exp_ofReal_mul_I t
  have hpt : ∀ x ∈ Set.Ioo (ρ / 2) ρ', ∀ t : ℝ,
      c + (x : ℂ) * Complex.exp (t * Complex.I) ∈ Metric.ball c R := by
    intro x hx t
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hnorm_e, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by linarith [hx.1])]
    linarith [hx.2]
  have hcontF : ∀ x ∈ Set.Ioo (ρ / 2) ρ',
      Continuous (fun t : ℝ => f (c + (x : ℂ) * Complex.exp (t * Complex.I))) := by
    intro x hx
    exact hf.continuousOn.comp_continuous (by fun_prop) (fun t => hpt x hx t)
  have hcD : Continuous (fun t : ℝ => fderiv ℝ f (c + (ρ : ℂ) * Complex.exp (t * Complex.I))) :=
    hcont'.comp_continuous (by fun_prop) (fun t => hpt ρ hρmem t)
  have hcDe : Continuous (fun t : ℝ => fderiv ℝ f (c + (ρ : ℂ) * Complex.exp (t * Complex.I))
      (Complex.exp (t * Complex.I))) :=
    hcD.clm_apply (by fun_prop)
  have hb : ∀ x ∈ Set.Ioo (ρ / 2) ρ', ∀ t : ℝ,
      ‖fderiv ℝ f (c + (x : ℂ) * Complex.exp (t * Complex.I))
        (Complex.exp (t * Complex.I))‖ ≤ C := by
    intro x hx t
    have hmem : c + (x : ℂ) * Complex.exp (t * Complex.I) ∈ Metric.closedBall c ρ' := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, hnorm_e, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by linarith [hx.1])]
      linarith [hx.2]
    exact ((fderiv ℝ f _).le_opNorm _).trans (by rw [hnorm_e, mul_one]; exact hC _ hmem)
  have hdx : ∀ x ∈ Set.Ioo (ρ / 2) ρ', ∀ t : ℝ,
      HasDerivAt (fun y : ℝ => f (c + (y : ℂ) * Complex.exp (t * Complex.I)))
        (fderiv ℝ f (c + (x : ℂ) * Complex.exp (t * Complex.I))
          (Complex.exp (t * Complex.I))) x := by
    intro x hx t
    have hlin : HasDerivAt (fun y : ℝ => c + (y : ℂ) * Complex.exp (t * Complex.I))
        (Complex.exp (t * Complex.I)) x := by
      have h2 := ((hasDerivAt_id x).ofReal_comp).mul_const (Complex.exp (t * Complex.I))
      have h3 := h2.const_add c
      simpa using h3
    have hfd : HasFDerivAt f (fderiv ℝ f (c + (x : ℂ) * Complex.exp (t * Complex.I)))
        (c + (x : ℂ) * Complex.exp (t * Complex.I)) :=
      ((hf.differentiableOn (by norm_num)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (hpt x hx t))).hasFDerivAt
    exact hfd.comp_hasDerivAt x hlin
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := 0) (b := 2 * π)
    (F := fun (x : ℝ) (t : ℝ) => f (c + (x : ℂ) * Complex.exp (t * Complex.I)))
    (F' := fun (x : ℝ) (t : ℝ) => fderiv ℝ f (c + (x : ℂ) * Complex.exp (t * Complex.I))
      (Complex.exp (t * Complex.I)))
    (bound := fun _ => C) hs_mem
    (Filter.eventually_of_mem hs_mem (fun x hx => (hcontF x hx).aestronglyMeasurable))
    ((hcontF ρ hρmem).intervalIntegrable _ _)
    hcDe.aestronglyMeasurable
    (MeasureTheory.ae_of_all _ (fun t _ x hx => hb x hx t))
    intervalIntegrable_const
    (MeasureTheory.ae_of_all _ (fun t _ x hx => hdx x hx t))
  exact key.2.const_mul (2 * π)⁻¹

/-- Supplement Sect. S1.1, first display: `2πρ m_f'(ρ) = ∫_{|x-c| ≤ ρ} Δf dA`. -/
theorem green_circleAvg {f : ℂ → ℝ} {c : ℂ} {R ρ : ℝ}
    (hf : ContDiffOn ℝ 2 f (Metric.ball c R)) (hρ : 0 < ρ) (hρR : ρ < R) :
    2 * π * ρ * deriv (fun r => circleAvg c r f) ρ =
      ∫ u in Metric.closedBall c ρ, laplacian2D f u := by
  have hd := hasDerivAt_circleAvg (ContDiffOn.of_le hf (by norm_num)) hρ hρR
  have h := integral_flux_circleMap_eq_integral_laplacian2D hf hρ hρR
  rw [hd.deriv, ← h, intervalIntegral.integral_const_mul]
  generalize (∫ t in (0 : ℝ)..2 * π,
    (fderiv ℝ f (circleMap c ρ t)) (Complex.exp (t * Complex.I))) = J
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Supplement Sect. S1.1, first display, right equality: `ρ m_f'(ρ) = ∫₀^ρ s m_{Δf}(s) ds`. -/
theorem deriv_circleAvg_eq {f : ℂ → ℝ} {c : ℂ} {R ρ : ℝ}
    (hf : ContDiffOn ℝ 2 f (Metric.ball c R)) (hρ : 0 < ρ) (hρR : ρ < R) :
    ρ * deriv (fun r => circleAvg c r f) ρ =
      ∫ s in (0 : ℝ)..ρ, s * circleAvg c s (laplacian2D f) := by
  have hΔ : ContinuousOn (laplacian2D f) (Metric.closedBall c ρ) := by
    have h0 : ContDiffOn ℝ ((0 : ℕ∞) : WithTop ℕ∞) (laplacian2D f) (Metric.ball c R) :=
      contDiffOn_laplacian2D Metric.isOpen_ball (by simpa using hf)
    exact h0.continuousOn.mono (Metric.closedBall_subset_ball hρR)
  have hG := green_circleAvg hf hρ hρR
  rw [integral_closedBall_eq_integral_circleAvg hρ.le hΔ] at hG
  have hpi : (2 * π) ≠ 0 := by positivity
  apply mul_left_cancel₀ hpi
  linear_combination hG

/-! ### The operator `𝒯` -/

@[simp]
theorem T_op_zero (g : ℝ → ℝ) : T_op g 0 = 0 := by
  simp [T_op]

/-- The kernel `s ↦ s log(ρ/s)` is continuous on `[0, ρ]` (its value at `0` is `0`). -/
theorem continuousOn_T_op_kernel {ρ : ℝ} (hρ : 0 < ρ) :
    ContinuousOn (fun s : ℝ => s * Real.log (ρ / s)) (Set.Icc 0 ρ) := by
  have heq : ∀ s : ℝ, 0 ≤ s → s * Real.log (ρ / s) = s * Real.log ρ - s * Real.log s := by
    intro s hs
    rcases eq_or_lt_of_le hs with h | h
    · subst h
      simp
    · rw [Real.log_div hρ.ne' h.ne']
      ring
  have hc : ContinuousOn (fun s : ℝ => s * Real.log ρ - s * Real.log s) (Set.Icc 0 ρ) :=
    (((continuous_id.mul continuous_const : Continuous fun s : ℝ => s * Real.log ρ)).sub
      Real.continuous_mul_log).continuousOn
  exact hc.congr (fun s hs => heq s hs.1)

/-- The log kernel is continuous on `[0, ρ]` for every `ρ ≥ 0`. -/
private lemma kernel_continuousOn_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ContinuousOn (fun s : ℝ => s * Real.log (ρ / s)) (Set.Icc 0 ρ) := by
  rcases hρ.eq_or_lt with h | h
  · subst h
    rw [Set.Icc_self]
    exact continuousOn_singleton _ _
  · exact continuousOn_T_op_kernel h

theorem T_op_kernel_nonneg {ρ s : ℝ} (hs : s ∈ Set.Icc 0 ρ) : 0 ≤ s * Real.log (ρ / s) := by
  rcases eq_or_lt_of_le hs.1 with h | h
  · subst h
    simp
  · apply mul_nonneg hs.1
    apply Real.log_nonneg
    rw [le_div_iff₀ h, one_mul]
    exact hs.2

/-- Auxiliary: `𝒯` of `s^{2j}` (same content as `T_op_pow`, placed early for reuse). -/
private lemma T_op_pow_aux (j : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    T_op (fun s => s ^ (2 * j)) ρ = ρ ^ (2 * j + 2) / (2 * (j : ℝ) + 2) ^ 2 := by
  rcases hρ.eq_or_lt with h | h
  · subst h
    simp
  · have hG : Continuous (fun s : ℝ => s * Real.log ρ - s * Real.log s) :=
      ((continuous_id.mul continuous_const : Continuous fun s : ℝ => s * Real.log ρ)).sub
        Real.continuous_mul_log
    have hFc : Continuous (fun s : ℝ => s ^ (2 * j + 1) * (s * Real.log ρ - s * Real.log s) /
        (2 * (j : ℝ) + 2) + s ^ (2 * j + 2) / (2 * (j : ℝ) + 2) ^ 2) :=
      ((((continuous_pow _).mul hG).div_const _).add ((continuous_pow _).div_const _))
    have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) ρ,
        HasDerivAt (fun s : ℝ => s ^ (2 * j + 1) * (s * Real.log ρ - s * Real.log s) /
          (2 * (j : ℝ) + 2) + s ^ (2 * j + 2) / (2 * (j : ℝ) + 2) ^ 2)
          (x * Real.log (ρ / x) * x ^ (2 * j)) x := by
      intro x hx
      have hx0 : x ≠ 0 := hx.1.ne'
      have hp1 := hasDerivAt_pow (2 * j + 1) x
      have hG' : HasDerivAt (fun s : ℝ => s * Real.log ρ - s * Real.log s)
          (1 * Real.log ρ - (1 * Real.log x + x * x⁻¹)) x :=
        ((hasDerivAt_id x).mul_const (Real.log ρ)).sub
          ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx0))
      have hp2 := hasDerivAt_pow (2 * j + 2) x
      have hF := ((hp1.mul hG').div_const (2 * (j : ℝ) + 2)).add
        (hp2.div_const ((2 * (j : ℝ) + 2) ^ 2))
      refine hF.congr_deriv ?_
      have e1 : 2 * j + 1 - 1 = 2 * j := by omega
      have e2 : 2 * j + 2 - 1 = 2 * j + 1 := by omega
      rw [e1, e2, Real.log_div h.ne' hx0]
      push_cast
      field_simp
      ring
    have hint : IntervalIntegrable (fun s : ℝ => s * Real.log (ρ / s) * s ^ (2 * j))
        MeasureTheory.volume 0 ρ := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le h.le]
      exact (kernel_continuousOn_of_nonneg hρ).mul (continuous_pow (2 * j)).continuousOn
    have hFtc : ∫ s in (0 : ℝ)..ρ, s * Real.log (ρ / s) * s ^ (2 * j) =
        (fun s : ℝ => s ^ (2 * j + 1) * (s * Real.log ρ - s * Real.log s) /
          (2 * (j : ℝ) + 2) + s ^ (2 * j + 2) / (2 * (j : ℝ) + 2) ^ 2) ρ -
        (fun s : ℝ => s ^ (2 * j + 1) * (s * Real.log ρ - s * Real.log s) /
          (2 * (j : ℝ) + 2) + s ^ (2 * j + 2) / (2 * (j : ℝ) + 2) ^ 2) 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.le hFc.continuousOn hderiv hint
    show ∫ s in (0 : ℝ)..ρ, s * Real.log (ρ / s) * s ^ (2 * j) = _
    rw [hFtc]
    simp

/-- Auxiliary: constant factors pass through `𝒯`. -/
private lemma T_op_const_aux (a : ℝ) (g : ℝ → ℝ) (ρ : ℝ) :
    T_op (fun s => a * g s) ρ = a * T_op g ρ := by
  unfold T_op
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext s
  ring

/-- Auxiliary: `𝒯` is monotone (same content as `T_op_mono`). -/
private lemma T_op_mono_aux {g h : ℝ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hg : ContinuousOn g (Set.Icc 0 ρ))
    (hh : ContinuousOn h (Set.Icc 0 ρ)) (hle : ∀ s ∈ Set.Icc 0 ρ, g s ≤ h s) :
    T_op g ρ ≤ T_op h ρ := by
  unfold T_op
  have hk := kernel_continuousOn_of_nonneg hρ
  have hgi : IntervalIntegrable (fun s => s * Real.log (ρ / s) * g s) volume 0 ρ := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hρ]
    exact hk.mul hg
  have hhi : IntervalIntegrable (fun s => s * Real.log (ρ / s) * h s) volume 0 ρ := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hρ]
    exact hk.mul hh
  apply intervalIntegral.integral_mono_on hρ hgi hhi
  intro s hs
  exact mul_le_mul_of_nonneg_left (hle s hs) (T_op_kernel_nonneg hs)

/-- Auxiliary: additivity of `𝒯` (same content as `T_op_add`). -/
private lemma T_op_add_aux {g h : ℝ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hg : ContinuousOn g (Set.Icc 0 ρ))
    (hh : ContinuousOn h (Set.Icc 0 ρ)) :
    T_op (fun s => g s + h s) ρ = T_op g ρ + T_op h ρ := by
  unfold T_op
  have hk := kernel_continuousOn_of_nonneg hρ
  have hgi : IntervalIntegrable (fun s => s * Real.log (ρ / s) * g s) volume 0 ρ := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hρ]
    exact hk.mul hg
  have hhi : IntervalIntegrable (fun s => s * Real.log (ρ / s) * h s) volume 0 ρ := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hρ]
    exact hk.mul hh
  rw [← intervalIntegral.integral_add hgi hhi]
  congr 1
  funext s
  ring

/-- The log-difference form of `𝒯` for `r > 0`. -/
private lemma T_op_eq_log_sub {g : ℝ → ℝ} {R r : ℝ} (hg : ContinuousOn g (Set.Ico 0 R))
    (hr : 0 < r) (hrR : r < R) :
    T_op g r = Real.log r * (∫ s in (0 : ℝ)..r, s * g s) -
      ∫ s in (0 : ℝ)..r, s * Real.log s * g s := by
  have hgc : ContinuousOn g (Set.Icc 0 r) := hg.mono (Set.Icc_subset_Ico_right hrR)
  have hi1 : IntervalIntegrable (fun s => s * g s) volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hr.le]
    exact continuousOn_id.mul hgc
  have hi2 : IntervalIntegrable (fun s => s * Real.log s * g s) volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hr.le]
    exact (Real.continuous_mul_log.continuousOn).mul hgc
  have hi3 : IntervalIntegrable (fun s => Real.log r * (s * g s)) volume 0 r :=
    hi1.const_mul _
  unfold T_op
  have hcongr : ∫ s in (0 : ℝ)..r, s * Real.log (r / s) * g s =
      ∫ s in (0 : ℝ)..r, (Real.log r * (s * g s) - s * Real.log s * g s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hr.le] at hs
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · subst h0
      simp
    · dsimp only
      rw [Real.log_div hr.ne' h0.ne']
      ring
  rw [hcongr, intervalIntegral.integral_sub hi3 hi2, intervalIntegral.integral_const_mul]

/-- Auxiliary: a local bound `|g| ≤ M` on `[0, s]` gives `|𝒯 g(s)| ≤ M s²/4`. -/
private lemma T_op_bound_near_zero {g : ℝ → ℝ} {M s : ℝ} (hs : 0 ≤ s)
    (hgc : ContinuousOn g (Set.Icc 0 s)) (hgM : ∀ x ∈ Set.Icc 0 s, |g x| ≤ M) :
    |T_op g s| ≤ M * s ^ 2 / 4 := by
  have hpow : ∀ c : ℝ, T_op (fun x => c * x ^ (2 * 0)) s = c * (s ^ 2 / 4) := by
    intro c
    rw [T_op_const_aux, T_op_pow_aux 0 hs]
    norm_num
  have hlo : T_op (fun x => -M * x ^ (2 * 0)) s ≤ T_op g s := by
    apply T_op_mono_aux hs (by fun_prop) hgc
    intro x hx
    have := abs_le.mp (hgM x hx)
    simp only [mul_zero, pow_zero, mul_one]
    linarith [this.1]
  have hhi : T_op g s ≤ T_op (fun x => M * x ^ (2 * 0)) s := by
    apply T_op_mono_aux hs hgc (by fun_prop)
    intro x hx
    have := abs_le.mp (hgM x hx)
    simp only [mul_zero, pow_zero, mul_one]
    linarith [this.2]
  rw [hpow (-M)] at hlo
  rw [hpow M] at hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem hasDerivAt_T_op {g : ℝ → ℝ} {R ρ : ℝ} (hg : ContinuousOn g (Set.Ico 0 R))
    (hρ : 0 < ρ) (hρR : ρ < R) :
    HasDerivAt (T_op g) ((∫ s in (0 : ℝ)..ρ, s * g s) / ρ) ρ := by
  have hgo : ContinuousOn g (Set.Ioo 0 R) := hg.mono Set.Ioo_subset_Ico_self
  have hmem : Set.Ioo (0 : ℝ) R ∈ 𝓝 ρ := Ioo_mem_nhds hρ hρR
  have hρmem : ρ ∈ Set.Ioo (0 : ℝ) R := ⟨hρ, hρR⟩
  have hρgc : ContinuousAt g ρ := hgo.continuousAt hmem
  have hi1 : IntervalIntegrable (fun s => s * g s) volume 0 ρ := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hρ.le]
    exact continuousOn_id.mul (hg.mono (Set.Icc_subset_Ico_right hρR))
  have hi2 : IntervalIntegrable (fun s => s * Real.log s * g s) volume 0 ρ := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hρ.le]
    exact (Real.continuous_mul_log.continuousOn).mul (hg.mono (Set.Icc_subset_Ico_right hρR))
  have hH : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, s * g s) (ρ * g ρ) ρ :=
    intervalIntegral.integral_hasDerivAt_right hi1
      ((continuousOn_id.mul hgo).stronglyMeasurableAtFilter isOpen_Ioo ρ hρmem)
      (continuousAt_id.mul hρgc)
  have hK : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, s * Real.log s * g s)
      (ρ * Real.log ρ * g ρ) ρ :=
    intervalIntegral.integral_hasDerivAt_right hi2
      ((Real.continuous_mul_log.continuousOn.mul hgo).stronglyMeasurableAtFilter isOpen_Ioo ρ
        hρmem)
      (Real.continuous_mul_log.continuousAt.mul hρgc)
  have hL := (Real.hasDerivAt_log hρ.ne').mul hH
  have hD : HasDerivAt
      (fun y => Real.log y * (∫ s in (0 : ℝ)..y, s * g s) -
        ∫ s in (0 : ℝ)..y, s * Real.log s * g s)
      ((∫ s in (0 : ℝ)..ρ, s * g s) / ρ) ρ := by
    convert hL.sub hK using 1
    field_simp
    ring
  have hEq : T_op g =ᶠ[𝓝 ρ] (fun y => Real.log y * (∫ s in (0 : ℝ)..y, s * g s) -
      ∫ s in (0 : ℝ)..y, s * Real.log s * g s) := by
    filter_upwards [hmem] with r hr
    exact T_op_eq_log_sub hg hr.1 hr.2
  exact hD.congr_of_eventuallyEq hEq

theorem continuousOn_T_op {g : ℝ → ℝ} {R : ℝ} (hg : ContinuousOn g (Set.Ico 0 R)) :
    ContinuousOn (T_op g) (Set.Ico 0 R) := by
  intro r hr
  rcases hr.1.eq_or_lt with h0 | h0
  · subst h0
    have hR : 0 < R := hr.2
    have hgc2 : ContinuousOn g (Set.Icc 0 (R / 2)) :=
      hg.mono (Set.Icc_subset_Ico_right (by linarith))
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc2
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), s < R / 2 := eventually_lt_nhds (by linarith)
    have hbd : ∀ᶠ s in 𝓝[Set.Ico 0 R] (0 : ℝ), ‖T_op g s‖ ≤ M * s ^ 2 / 4 := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hev, self_mem_nhdsWithin]
        with s hs1 hs2
      have hgc : ContinuousOn g (Set.Icc 0 s) :=
        hg.mono (Set.Icc_subset_Ico_right (by linarith [hs2.2]))
      have hgM : ∀ x ∈ Set.Icc 0 s, |g x| ≤ M := fun x hx => by
        rw [← Real.norm_eq_abs]
        exact hM x ⟨hx.1, hx.2.trans hs1.le⟩
      rw [Real.norm_eq_abs]
      exact T_op_bound_near_zero hs2.1 hgc hgM
    have hlim : Tendsto (fun s : ℝ => M * s ^ 2 / 4) (𝓝[Set.Ico 0 R] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ => M * s ^ 2 / 4) := by fun_prop
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hT : Tendsto (T_op g) (𝓝[Set.Ico 0 R] (0 : ℝ)) (𝓝 0) := squeeze_zero_norm' hbd hlim
    show Tendsto (T_op g) (𝓝[Set.Ico 0 R] (0 : ℝ)) (𝓝 (T_op g 0))
    rw [T_op_zero]
    exact hT
  · exact (hasDerivAt_T_op hg h0 hr.2).continuousAt.continuousWithinAt

/-- `𝒯` maps `s^{2j}` to `ρ^{2j+2} / (2j+2)²`. -/
theorem T_op_pow (j : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    T_op (fun s => s ^ (2 * j)) ρ = ρ ^ (2 * j + 2) / (2 * (j : ℝ) + 2) ^ 2 :=
  T_op_pow_aux j hρ

/-- `𝒯` of an even polynomial. -/
theorem T_op_evenPoly (N : ℕ) (a : ℕ → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    T_op (fun s => ∑ j ∈ Finset.range (N + 1), a j * s ^ (2 * j)) ρ =
      ∑ j ∈ Finset.range (N + 1), a j * (ρ ^ (2 * j + 2) / (2 * (j : ℝ) + 2) ^ 2) := by
  induction N with
  | zero =>
    simp only [zero_add, Finset.sum_range_one]
    rw [T_op_const_aux, T_op_pow_aux 0 hρ]
  | succ N ih =>
    have hg : ContinuousOn (fun s : ℝ => ∑ j ∈ Finset.range (N + 1), a j * s ^ (2 * j))
        (Set.Icc 0 ρ) :=
      (by fun_prop : Continuous (fun s : ℝ =>
        ∑ j ∈ Finset.range (N + 1), a j * s ^ (2 * j))).continuousOn
    have hh : ContinuousOn (fun s : ℝ => a (N + 1) * s ^ (2 * (N + 1))) (Set.Icc 0 ρ) :=
      (by fun_prop : Continuous (fun s : ℝ => a (N + 1) * s ^ (2 * (N + 1)))).continuousOn
    have hadd : T_op (fun s => (∑ j ∈ Finset.range (N + 1), a j * s ^ (2 * j)) +
        a (N + 1) * s ^ (2 * (N + 1))) ρ =
        T_op (fun s => ∑ j ∈ Finset.range (N + 1), a j * s ^ (2 * j)) ρ +
          T_op (fun s => a (N + 1) * s ^ (2 * (N + 1))) ρ :=
      T_op_add_aux hρ hg hh
    have hsplit : (fun s : ℝ => ∑ j ∈ Finset.range (N + 1 + 1), a j * s ^ (2 * j)) =
        fun s => (∑ j ∈ Finset.range (N + 1), a j * s ^ (2 * j)) +
          a (N + 1) * s ^ (2 * (N + 1)) := by
      funext s
      rw [Finset.sum_range_succ]
    rw [hsplit, hadd, ih, T_op_const_aux, T_op_pow_aux (N + 1) hρ,
      Finset.sum_range_succ (fun j => a j * (ρ ^ (2 * j + 2) / (2 * (j : ℝ) + 2) ^ 2)) (N + 1)]

theorem T_op_add {g h : ℝ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hg : ContinuousOn g (Set.Icc 0 ρ))
    (hh : ContinuousOn h (Set.Icc 0 ρ)) :
    T_op (fun s => g s + h s) ρ = T_op g ρ + T_op h ρ := by
  unfold T_op
  have hk := kernel_continuousOn_of_nonneg hρ
  have hgi : IntervalIntegrable (fun s => s * Real.log (ρ / s) * g s) volume 0 ρ := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hρ]
    exact hk.mul hg
  have hhi : IntervalIntegrable (fun s => s * Real.log (ρ / s) * h s) volume 0 ρ := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hρ]
    exact hk.mul hh
  rw [← intervalIntegral.integral_add hgi hhi]
  congr 1
  funext s
  ring

theorem T_op_const_mul (a : ℝ) (g : ℝ → ℝ) (ρ : ℝ) :
    T_op (fun s => a * g s) ρ = a * T_op g ρ := by
  unfold T_op
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext s
  ring

/-- `𝒯` has a non-negative kernel, hence is monotone. -/
theorem T_op_mono {g h : ℝ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hg : ContinuousOn g (Set.Icc 0 ρ))
    (hh : ContinuousOn h (Set.Icc 0 ρ)) (hle : ∀ s ∈ Set.Icc 0 ρ, g s ≤ h s) :
    T_op g ρ ≤ T_op h ρ := by
  unfold T_op
  have hk := kernel_continuousOn_of_nonneg hρ
  have hgi : IntervalIntegrable (fun s => s * Real.log (ρ / s) * g s) volume 0 ρ := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hρ]
    exact hk.mul hg
  have hhi : IntervalIntegrable (fun s => s * Real.log (ρ / s) * h s) volume 0 ρ := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hρ]
    exact hk.mul hh
  apply intervalIntegral.integral_mono_on hρ hgi hhi
  intro s hs
  exact mul_le_mul_of_nonneg_left (hle s hs) (T_op_kernel_nonneg hs)

/-- Supplement Sect. S1.1: `m_f(ρ) = f(c) + (𝒯 m_{Δf})(ρ)`. -/
theorem circleAvg_eq_add_T_op {f : ℂ → ℝ} {c : ℂ} {R ρ : ℝ}
    (hf : ContDiffOn ℝ 2 f (Metric.ball c R)) (hρ : 0 ≤ ρ) (hρR : ρ < R) :
    circleAvg c ρ f = f c + T_op (fun s => circleAvg c s (laplacian2D f)) ρ := by
  rcases hρ.eq_or_lt with h | h
  · subst h
    simp
  · have hΔ : ContinuousOn (laplacian2D f) (Metric.ball c R) :=
      (contDiffOn_laplacian2D Metric.isOpen_ball (k := 0) (by simpa using hf)).continuousOn
    have hmc : ContinuousOn (fun s => circleAvg c s (laplacian2D f)) (Set.Ico 0 R) :=
      continuousOn_circleAvg hΔ
    have hf1 : ContDiffOn ℝ 1 f (Metric.ball c R) := hf.of_le (by norm_num)
    have hcf : ContinuousOn (fun r => circleAvg c r f) (Set.Ico 0 R) :=
      continuousOn_circleAvg hf.continuousOn
    have hcont : ContinuousOn
        (fun r => circleAvg c r f - f c - T_op (fun s => circleAvg c s (laplacian2D f)) r)
        (Set.Icc 0 ρ) :=
      ((hcf.mono (Set.Icc_subset_Ico_right hρR)).sub continuousOn_const).sub
        ((continuousOn_T_op hmc).mono (Set.Icc_subset_Ico_right hρR))
    have hderiv : ∀ x ∈ Set.Ioo 0 ρ, HasDerivAt
        (fun r => circleAvg c r f - f c - T_op (fun s => circleAvg c s (laplacian2D f)) r) 0 x := by
      intro x hx
      have hx0 : 0 < x := hx.1
      have hxR : x < R := lt_trans hx.2 hρR
      have hD := hasDerivAt_circleAvg hf1 hx0 hxR
      have hdv := deriv_circleAvg_eq hf hx0 hxR
      rw [hD.deriv] at hdv
      have hT : HasDerivAt (T_op (fun s => circleAvg c s (laplacian2D f)))
          ((∫ s in (0 : ℝ)..x, s * circleAvg c s (laplacian2D f)) / x) x :=
        hasDerivAt_T_op hmc hx0 hxR
      have hsub := (hD.sub_const (f c)).sub hT
      refine hsub.congr_deriv ?_
      rw [sub_eq_zero, eq_div_iff hx0.ne']
      linear_combination hdv
    obtain ⟨x, _, hx'⟩ := exists_hasDerivAt_eq_slope
      (fun r => circleAvg c r f - f c - T_op (fun s => circleAvg c s (laplacian2D f)) r)
      (fun _ => (0 : ℝ)) h hcont hderiv
    have h0 : circleAvg c 0 f - f c - T_op (fun s => circleAvg c s (laplacian2D f)) 0 = 0 := by
      simp
    have hΦρ : circleAvg c ρ f - f c - T_op (fun s => circleAvg c s (laplacian2D f)) ρ = 0 := by
      have hx'' : (0 : ℝ) = (circleAvg c ρ f - f c - T_op (fun s => circleAvg c s (laplacian2D f)) ρ
          - (circleAvg c 0 f - f c - T_op (fun s => circleAvg c s (laplacian2D f)) 0)) /
          (ρ - 0) := hx'
      rw [h0, sub_zero, sub_zero] at hx''
      rcases div_eq_zero_iff.mp hx''.symm with h1 | h1
      · exact h1
      · exact absurd h1 h.ne'
    linarith

/-! ### Remainder bounds and supplement Proposition 1 -/

/-- Lower polynomial comparison for `𝒯`. -/
private lemma T_op_poly_le {m : ℝ → ℝ} {ρ : ℝ} (N : ℕ) (b : ℕ → ℝ) (cc : ℝ) (hρ : 0 ≤ ρ)
    (hm : ContinuousOn m (Set.Icc 0 ρ))
    (hle : ∀ s ∈ Set.Icc 0 ρ,
      ∑ j ∈ Finset.range (N + 1), b j * s ^ (2 * j) + cc * s ^ (2 * (N + 1)) ≤ m s) :
    ∑ j ∈ Finset.range (N + 1), b j * (ρ ^ (2 * j + 2) / (2 * (j : ℝ) + 2) ^ 2) +
      cc * (ρ ^ (2 * (N + 1) + 2) / (2 * ((N + 1 : ℕ) : ℝ) + 2) ^ 2) ≤ T_op m ρ := by
  have hc1 : ContinuousOn (fun s : ℝ => ∑ j ∈ Finset.range (N + 1), b j * s ^ (2 * j))
      (Set.Icc 0 ρ) :=
    (by fun_prop : Continuous (fun s : ℝ =>
      ∑ j ∈ Finset.range (N + 1), b j * s ^ (2 * j))).continuousOn
  have hc2 : ContinuousOn (fun s : ℝ => cc * s ^ (2 * (N + 1))) (Set.Icc 0 ρ) :=
    (by fun_prop : Continuous (fun s : ℝ => cc * s ^ (2 * (N + 1)))).continuousOn
  have hadd : T_op (fun s => (∑ j ∈ Finset.range (N + 1), b j * s ^ (2 * j)) +
      cc * s ^ (2 * (N + 1))) ρ =
      T_op (fun s => ∑ j ∈ Finset.range (N + 1), b j * s ^ (2 * j)) ρ +
        T_op (fun s => cc * s ^ (2 * (N + 1))) ρ :=
    T_op_add_aux hρ hc1 hc2
  have hev : T_op (fun s => ∑ j ∈ Finset.range (N + 1), b j * s ^ (2 * j)) ρ =
      ∑ j ∈ Finset.range (N + 1), b j * (ρ ^ (2 * j + 2) / (2 * (j : ℝ) + 2) ^ 2) :=
    T_op_evenPoly N b hρ
  have hc : T_op (fun s => cc * s ^ (2 * (N + 1))) ρ = cc * T_op (fun s => s ^ (2 * (N + 1))) ρ :=
    T_op_const_aux cc _ ρ
  have hp : T_op (fun s => s ^ (2 * (N + 1))) ρ =
      ρ ^ (2 * (N + 1) + 2) / (2 * ((N + 1 : ℕ) : ℝ) + 2) ^ 2 :=
    T_op_pow (N + 1) hρ
  have hL : T_op (fun s => (∑ j ∈ Finset.range (N + 1), b j * s ^ (2 * j)) +
      cc * s ^ (2 * (N + 1))) ρ =
      ∑ j ∈ Finset.range (N + 1), b j * (ρ ^ (2 * j + 2) / (2 * (j : ℝ) + 2) ^ 2) +
        cc * (ρ ^ (2 * (N + 1) + 2) / (2 * ((N + 1 : ℕ) : ℝ) + 2) ^ 2) := by
    rw [hadd, hev, hc, hp]
  rw [← hL]
  exact T_op_mono hρ (hc1.add hc2) hm hle

/-- Upper polynomial comparison for `𝒯`. -/
private lemma T_op_poly_ge {m : ℝ → ℝ} {ρ : ℝ} (N : ℕ) (b : ℕ → ℝ) (cc : ℝ) (hρ : 0 ≤ ρ)
    (hm : ContinuousOn m (Set.Icc 0 ρ))
    (hle : ∀ s ∈ Set.Icc 0 ρ,
      m s ≤ ∑ j ∈ Finset.range (N + 1), b j * s ^ (2 * j) + cc * s ^ (2 * (N + 1))) :
    T_op m ρ ≤
      ∑ j ∈ Finset.range (N + 1), b j * (ρ ^ (2 * j + 2) / (2 * (j : ℝ) + 2) ^ 2) +
        cc * (ρ ^ (2 * (N + 1) + 2) / (2 * ((N + 1 : ℕ) : ℝ) + 2) ^ 2) := by
  have hc1 : ContinuousOn (fun s : ℝ => ∑ j ∈ Finset.range (N + 1), b j * s ^ (2 * j))
      (Set.Icc 0 ρ) :=
    (by fun_prop : Continuous (fun s : ℝ =>
      ∑ j ∈ Finset.range (N + 1), b j * s ^ (2 * j))).continuousOn
  have hc2 : ContinuousOn (fun s : ℝ => cc * s ^ (2 * (N + 1))) (Set.Icc 0 ρ) :=
    (by fun_prop : Continuous (fun s : ℝ => cc * s ^ (2 * (N + 1)))).continuousOn
  have hadd : T_op (fun s => (∑ j ∈ Finset.range (N + 1), b j * s ^ (2 * j)) +
      cc * s ^ (2 * (N + 1))) ρ =
      T_op (fun s => ∑ j ∈ Finset.range (N + 1), b j * s ^ (2 * j)) ρ +
        T_op (fun s => cc * s ^ (2 * (N + 1))) ρ :=
    T_op_add_aux hρ hc1 hc2
  have hev : T_op (fun s => ∑ j ∈ Finset.range (N + 1), b j * s ^ (2 * j)) ρ =
      ∑ j ∈ Finset.range (N + 1), b j * (ρ ^ (2 * j + 2) / (2 * (j : ℝ) + 2) ^ 2) :=
    T_op_evenPoly N b hρ
  have hc : T_op (fun s => cc * s ^ (2 * (N + 1))) ρ = cc * T_op (fun s => s ^ (2 * (N + 1))) ρ :=
    T_op_const_aux cc _ ρ
  have hp : T_op (fun s => s ^ (2 * (N + 1))) ρ =
      ρ ^ (2 * (N + 1) + 2) / (2 * ((N + 1 : ℕ) : ℝ) + 2) ^ 2 :=
    T_op_pow (N + 1) hρ
  have hL : T_op (fun s => (∑ j ∈ Finset.range (N + 1), b j * s ^ (2 * j)) +
      cc * s ^ (2 * (N + 1))) ρ =
      ∑ j ∈ Finset.range (N + 1), b j * (ρ ^ (2 * j + 2) / (2 * (j : ℝ) + 2) ^ 2) +
        cc * (ρ ^ (2 * (N + 1) + 2) / (2 * ((N + 1 : ℕ) : ℝ) + 2) ^ 2) := by
    rw [hadd, hev, hc, hp]
  rw [← hL]
  exact T_op_mono hρ hm (hc1.add hc2) hle

/-- Coefficient identity for one step of the `𝒯`-integration. -/
private lemma coef_step_id (j : ℕ) (Δ ρ : ℝ) :
    Δ / (4 ^ j * ((j.factorial : ℕ) : ℝ) ^ 2) * (ρ ^ (2 * j + 2) / (2 * (j : ℝ) + 2) ^ 2) =
      ρ ^ (2 * (j + 1)) / (4 ^ (j + 1) * (((j + 1).factorial : ℕ) : ℝ) ^ 2) * Δ := by
  have hf : ((j.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- Coefficient identity for the top term of the induction. -/
private lemma last_step_id (N : ℕ) (mn ρ : ℝ) :
    mn / (4 ^ (N + 1) * (((N + 1).factorial : ℕ) : ℝ) ^ 2) *
        (ρ ^ (2 * (N + 1) + 2) / (2 * ((N + 1 : ℕ) : ℝ) + 2) ^ 2) =
      mn * (ρ ^ (2 * (N + 1 + 1)) / (4 ^ (N + 1 + 1) * (((N + 1 + 1).factorial : ℕ) : ℝ) ^ 2)) := by
  have hf : (((N + 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Nat.factorial_succ (N + 1)]
  push_cast
  field_simp
  ring

/-- Iterated circle-mean expansion with a two-sided remainder bound. -/
theorem circleAvg_sub_sum_bounds (N : ℕ) {f : ℂ → ℝ} {c : ℂ} {R ρ mn mx : ℝ}
    (hf : ContDiffOn ℝ ((2 * N + 2 : ℕ) : WithTop ℕ∞) f (Metric.ball c R))
    (hρ : 0 ≤ ρ) (hρR : ρ < R)
    (hmn : ∀ u ∈ Metric.closedBall c ρ, mn ≤ iterLaplacian2D (N + 1) f u)
    (hmx : ∀ u ∈ Metric.closedBall c ρ, iterLaplacian2D (N + 1) f u ≤ mx) :
    mn * (ρ ^ (2 * (N + 1)) / (4 ^ (N + 1) * ((N + 1).factorial : ℝ) ^ 2)) ≤
        circleAvg c ρ f - ∑ j ∈ Finset.range (N + 1),
          ρ ^ (2 * j) / (4 ^ j * (j.factorial : ℝ) ^ 2) * iterLaplacian2D j f c ∧
      circleAvg c ρ f - ∑ j ∈ Finset.range (N + 1),
          ρ ^ (2 * j) / (4 ^ j * (j.factorial : ℝ) ^ 2) * iterLaplacian2D j f c ≤
        mx * (ρ ^ (2 * (N + 1)) / (4 ^ (N + 1) * ((N + 1).factorial : ℝ) ^ 2)) := by
  induction N generalizing f mn mx ρ with
  | zero =>
    have hf2 : ContDiffOn ℝ 2 f (Metric.ball c R) := by simpa using hf
    have hΔR : ContinuousOn (laplacian2D f) (Metric.ball c R) :=
      (contDiffOn_laplacian2D Metric.isOpen_ball (k := 0) (by simpa using hf2)).continuousOn
    have hΔc : ContinuousOn (laplacian2D f) (Metric.closedBall c ρ) :=
      hΔR.mono (Metric.closedBall_subset_ball hρR)
    have e1 : iterLaplacian2D (0 + 1) f = laplacian2D f := by
      rw [iterLaplacian2D_succ, iterLaplacian2D_zero]
    have hmn' : ∀ u ∈ Metric.closedBall c ρ, mn ≤ laplacian2D f u := fun u hu => by
      have := hmn u hu
      rwa [e1] at this
    have hmx' : ∀ u ∈ Metric.closedBall c ρ, laplacian2D f u ≤ mx := fun u hu => by
      have := hmx u hu
      rwa [e1] at this
    have hlo : ∀ s ∈ Set.Icc (0 : ℝ) ρ, mn ≤ circleAvg c s (laplacian2D f) := fun s hs =>
      le_circleAvg_of_forall_le hs.1 (hΔc.mono (Metric.closedBall_subset_closedBall hs.2))
        (fun u hu => hmn' u (Metric.closedBall_subset_closedBall hs.2
          (Metric.sphere_subset_closedBall hu)))
    have hup : ∀ s ∈ Set.Icc (0 : ℝ) ρ, circleAvg c s (laplacian2D f) ≤ mx := fun s hs =>
      circleAvg_le_of_forall_le hs.1 (hΔc.mono (Metric.closedBall_subset_closedBall hs.2))
        (fun u hu => hmx' u (Metric.closedBall_subset_closedBall hs.2
          (Metric.sphere_subset_closedBall hu)))
    have hm : ContinuousOn (fun s => circleAvg c s (laplacian2D f)) (Set.Icc 0 ρ) :=
      (continuousOn_circleAvg hΔR).mono (Set.Icc_subset_Ico_right hρR)
    have hTlo : mn * (ρ ^ (2 * 0 + 2) / (2 * ((0 : ℕ) : ℝ) + 2) ^ 2) ≤
        T_op (fun s => circleAvg c s (laplacian2D f)) ρ := by
      have h1 := T_op_mono (g := fun s => mn * s ^ (2 * 0))
        (h := fun s => circleAvg c s (laplacian2D f)) hρ (by fun_prop) hm
        (fun s hs => by
          simp only [mul_zero, pow_zero, mul_one]
          exact hlo s hs)
      rw [T_op_const_mul, T_op_pow 0 hρ] at h1
      exact h1
    have hTup : T_op (fun s => circleAvg c s (laplacian2D f)) ρ ≤
        mx * (ρ ^ (2 * 0 + 2) / (2 * ((0 : ℕ) : ℝ) + 2) ^ 2) := by
      have h1 := T_op_mono (g := fun s => circleAvg c s (laplacian2D f))
        (h := fun s => mx * s ^ (2 * 0)) hρ hm (by fun_prop)
        (fun s hs => by
          simp only [mul_zero, pow_zero, mul_one]
          exact hup s hs)
      rw [T_op_const_mul, T_op_pow 0 hρ] at h1
      exact h1
    have hcirc := circleAvg_eq_add_T_op hf2 hρ hρR
    have hs0 : ∑ j ∈ Finset.range (0 + 1), ρ ^ (2 * j) / (4 ^ j * (j.factorial : ℝ) ^ 2) *
        iterLaplacian2D j f c = f c := by
      simp
    have hcoef : ρ ^ (2 * (0 + 1)) / (4 ^ (0 + 1) * ((0 + 1).factorial : ℝ) ^ 2) =
        ρ ^ (2 * 0 + 2) / (2 * ((0 : ℕ) : ℝ) + 2) ^ 2 := by
      norm_num [Nat.factorial]
    rw [hs0, hcoef, hcirc]
    constructor <;> linarith
  | succ N ih =>
    have hf2 : ContDiffOn ℝ 2 f (Metric.ball c R) :=
      hf.of_le (by exact_mod_cast (show 2 ≤ 2 * (N + 1) + 2 by omega))
    have hk : ((2 * (N + 1) + 2 : ℕ) : WithTop ℕ∞) =
        (((2 * N + 2 : ℕ) : ℕ∞) : WithTop ℕ∞) + 2 := by
      rw [show 2 * (N + 1) + 2 = (2 * N + 2) + 2 by ring]
      norm_cast
    have hfg : ContDiffOn ℝ ((2 * N + 2 : ℕ) : WithTop ℕ∞) (laplacian2D f) (Metric.ball c R) := by
      have := contDiffOn_laplacian2D Metric.isOpen_ball (k := ((2 * N + 2 : ℕ) : ℕ∞))
        (by rw [← hk]; exact hf)
      exact_mod_cast this
    have hcirc := circleAvg_eq_add_T_op hf2 hρ hρR
    have hm : ContinuousOn (fun s => circleAvg c s (laplacian2D f)) (Set.Icc 0 ρ) :=
      (continuousOn_circleAvg hfg.continuousOn).mono (Set.Icc_subset_Ico_right hρR)
    have hmnΔ : ∀ s, 0 ≤ s → s ≤ ρ → ∀ u ∈ Metric.closedBall c s,
        mn ≤ iterLaplacian2D (N + 1) (laplacian2D f) u := by
      intro s _ hsρ u hu
      rw [← iterLaplacian2D_succ' (N + 1) f]
      exact hmn u (Metric.closedBall_subset_closedBall hsρ hu)
    have hmxΔ : ∀ s, 0 ≤ s → s ≤ ρ → ∀ u ∈ Metric.closedBall c s,
        iterLaplacian2D (N + 1) (laplacian2D f) u ≤ mx := by
      intro s _ hsρ u hu
      rw [← iterLaplacian2D_succ' (N + 1) f]
      exact hmx u (Metric.closedBall_subset_closedBall hsρ hu)
    have hlow : ∀ s ∈ Set.Icc (0 : ℝ) ρ,
        ∑ j ∈ Finset.range (N + 1), iterLaplacian2D (j + 1) f c / (4 ^ j * (j.factorial : ℝ) ^ 2) *
            s ^ (2 * j) +
          mn / (4 ^ (N + 1) * ((N + 1).factorial : ℝ) ^ 2) * s ^ (2 * (N + 1)) ≤
        circleAvg c s (laplacian2D f) := by
      intro s hs
      have ih1 := (ih (f := laplacian2D f) (mn := mn) (mx := mx) (ρ := s) hfg hs.1
        (lt_of_le_of_lt hs.2 hρR) (hmnΔ s hs.1 hs.2) (hmxΔ s hs.1 hs.2)).1
      have hsum : ∑ j ∈ Finset.range (N + 1), iterLaplacian2D (j + 1) f c /
            (4 ^ j * (j.factorial : ℝ) ^ 2) * s ^ (2 * j) =
          ∑ j ∈ Finset.range (N + 1), s ^ (2 * j) / (4 ^ j * (j.factorial : ℝ) ^ 2) *
            iterLaplacian2D j (laplacian2D f) c :=
        Finset.sum_congr rfl (fun j _ => by
          rw [← iterLaplacian2D_succ' j f]
          ring)
      have hcl : mn / (4 ^ (N + 1) * ((N + 1).factorial : ℝ) ^ 2) * s ^ (2 * (N + 1)) =
          mn * (s ^ (2 * (N + 1)) / (4 ^ (N + 1) * ((N + 1).factorial : ℝ) ^ 2)) := by
        ring
      rw [hsum, hcl]
      linarith [ih1]
    have hupp : ∀ s ∈ Set.Icc (0 : ℝ) ρ,
        circleAvg c s (laplacian2D f) ≤
        ∑ j ∈ Finset.range (N + 1), iterLaplacian2D (j + 1) f c / (4 ^ j * (j.factorial : ℝ) ^ 2) *
            s ^ (2 * j) +
          mx / (4 ^ (N + 1) * ((N + 1).factorial : ℝ) ^ 2) * s ^ (2 * (N + 1)) := by
      intro s hs
      have ih2 := (ih (f := laplacian2D f) (mn := mn) (mx := mx) (ρ := s) hfg hs.1
        (lt_of_le_of_lt hs.2 hρR) (hmnΔ s hs.1 hs.2) (hmxΔ s hs.1 hs.2)).2
      have hsum : ∑ j ∈ Finset.range (N + 1), iterLaplacian2D (j + 1) f c /
            (4 ^ j * (j.factorial : ℝ) ^ 2) * s ^ (2 * j) =
          ∑ j ∈ Finset.range (N + 1), s ^ (2 * j) / (4 ^ j * (j.factorial : ℝ) ^ 2) *
            iterLaplacian2D j (laplacian2D f) c :=
        Finset.sum_congr rfl (fun j _ => by
          rw [← iterLaplacian2D_succ' j f]
          ring)
      have hcl : mx / (4 ^ (N + 1) * ((N + 1).factorial : ℝ) ^ 2) * s ^ (2 * (N + 1)) =
          mx * (s ^ (2 * (N + 1)) / (4 ^ (N + 1) * ((N + 1).factorial : ℝ) ^ 2)) := by
        ring
      rw [hsum, hcl]
      linarith [ih2]
    have hTlow := T_op_poly_le (m := fun s => circleAvg c s (laplacian2D f)) N
      (fun j => iterLaplacian2D (j + 1) f c / (4 ^ j * (j.factorial : ℝ) ^ 2))
      (mn / (4 ^ (N + 1) * ((N + 1).factorial : ℝ) ^ 2)) hρ hm hlow
    have hTup := T_op_poly_ge (m := fun s => circleAvg c s (laplacian2D f)) N
      (fun j => iterLaplacian2D (j + 1) f c / (4 ^ j * (j.factorial : ℝ) ^ 2))
      (mx / (4 ^ (N + 1) * ((N + 1).factorial : ℝ) ^ 2)) hρ hm hupp
    have hid1 : ∑ j ∈ Finset.range (N + 1),
          iterLaplacian2D (j + 1) f c / (4 ^ j * (j.factorial : ℝ) ^ 2) *
            (ρ ^ (2 * j + 2) / (2 * (j : ℝ) + 2) ^ 2) =
        ∑ j ∈ Finset.range (N + 1),
          ρ ^ (2 * (j + 1)) / (4 ^ (j + 1) * ((j + 1).factorial : ℝ) ^ 2) *
            iterLaplacian2D (j + 1) f c :=
      Finset.sum_congr rfl (fun j _ => coef_step_id j _ ρ)
    have hid2l := last_step_id N mn ρ
    have hid2u := last_step_id N mx ρ
    have h0term : ρ ^ (2 * 0) / (4 ^ 0 * ((0 : ℕ).factorial : ℝ) ^ 2) *
        iterLaplacian2D 0 f c = f c := by
      simp
    rw [Finset.sum_range_succ', h0term, hcirc]
    constructor
    · linarith [hTlow, hid1, hid2l]
    · linarith [hTup, hid1, hid2u]

/-- `∫₀^p s · (even polynomial) ds` in closed form. -/
private lemma integral_poly_id (N : ℕ) (c : ℕ → ℝ) (d p : ℝ) :
    ∫ s in (0 : ℝ)..p, s * (∑ j ∈ Finset.range (N + 1), c j * s ^ (2 * j) + d * s ^ (2 * (N + 1))) =
      ∑ j ∈ Finset.range (N + 1), c j * (p ^ (2 * j + 2) / (2 * (j : ℝ) + 2)) +
        d * (p ^ (2 * (N + 1) + 2) / (2 * ((N + 1 : ℕ) : ℝ) + 2)) := by
  have hpt : ∀ s : ℝ, s * (∑ j ∈ Finset.range (N + 1), c j * s ^ (2 * j) +
      d * s ^ (2 * (N + 1))) =
      ∑ j ∈ Finset.range (N + 1), c j * s ^ (2 * j + 1) + d * s ^ (2 * (N + 1) + 1) := by
    intro s
    rw [mul_add, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      ring
    · ring
  simp only [hpt]
  have hS : IntervalIntegrable (fun s : ℝ => ∑ j ∈ Finset.range (N + 1), c j * s ^ (2 * j + 1))
      MeasureTheory.volume 0 p :=
    (by fun_prop : Continuous (fun s : ℝ =>
      ∑ j ∈ Finset.range (N + 1), c j * s ^ (2 * j + 1))).intervalIntegrable _ _
  have hD : IntervalIntegrable (fun s : ℝ => d * s ^ (2 * (N + 1) + 1)) MeasureTheory.volume 0 p :=
    (by fun_prop : Continuous (fun s : ℝ => d * s ^ (2 * (N + 1) + 1))).intervalIntegrable _ _
  have hI1 : ∀ j ∈ Finset.range (N + 1),
      IntervalIntegrable (fun s : ℝ => c j * s ^ (2 * j + 1)) MeasureTheory.volume 0 p :=
    fun j _ => (by fun_prop : Continuous (fun s : ℝ =>
      c j * s ^ (2 * j + 1))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hS hD, intervalIntegral.integral_finsetSum hI1]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp only [zero_pow (by omega : 2 * j + 1 + 1 ≠ 0), sub_zero]
    push_cast
    ring
  · rw [intervalIntegral.integral_const_mul, integral_pow]
    simp only [zero_pow (by omega : 2 * (N + 1) + 1 + 1 ≠ 0), sub_zero]
    push_cast
    ring

/-- Area-mean version of `circleAvg_sub_sum_bounds`, with the coefficients of Eq. (S1). -/
theorem ballAvg_sub_sum_bounds (N : ℕ) {f : ℂ → ℝ} {c : ℂ} {R p mn mx : ℝ}
    (hf : ContDiffOn ℝ ((2 * N + 2 : ℕ) : WithTop ℕ∞) f (Metric.ball c R))
    (hp : 0 < p) (hpR : p < R)
    (hmn : ∀ u ∈ Metric.closedBall c p, mn ≤ iterLaplacian2D (N + 1) f u)
    (hmx : ∀ u ∈ Metric.closedBall c p, iterLaplacian2D (N + 1) f u ≤ mx) :
    mn * ((p ^ 2 / 4) ^ (N + 1) / (((N + 1).factorial : ℝ) * ((N + 2).factorial : ℝ))) ≤
        ballAvg c p f - ∑ n ∈ Finset.range (N + 1),
          (p ^ 2 / 4) ^ n / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) *
            iterLaplacian2D n f c ∧
      ballAvg c p f - ∑ n ∈ Finset.range (N + 1),
          (p ^ 2 / 4) ^ n / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) *
            iterLaplacian2D n f c ≤
        mx * ((p ^ 2 / 4) ^ (N + 1) / (((N + 1).factorial : ℝ) * ((N + 2).factorial : ℝ))) := by
  have hcontB : ContinuousOn f (Metric.closedBall c p) :=
    hf.continuousOn.mono (Metric.closedBall_subset_ball hpR)
  have hbal := ballAvg_eq_integral_circleAvg hp hcontB
  have hmc : ContinuousOn (fun s => circleAvg c s f) (Set.Icc 0 p) :=
    (continuousOn_circleAvg hf.continuousOn).mono (Set.Icc_subset_Ico_right hpR)
  have hmsc : ContinuousOn (fun s : ℝ => s * circleAvg c s f) (Set.Icc 0 p) :=
    continuousOn_id.mul hmc
  have hbd : ∀ s ∈ Set.Icc (0 : ℝ) p,
      ∑ j ∈ Finset.range (N + 1),
        iterLaplacian2D j f c / (4 ^ j * (j.factorial : ℝ) ^ 2) * s ^ (2 * j)
        + mn / (4 ^ (N + 1) * ((N + 1).factorial : ℝ) ^ 2) * s ^ (2 * (N + 1)) ≤ circleAvg c s f ∧
      circleAvg c s f ≤
        ∑ j ∈ Finset.range (N + 1),
          iterLaplacian2D j f c / (4 ^ j * (j.factorial : ℝ) ^ 2) * s ^ (2 * j)
        + mx / (4 ^ (N + 1) * ((N + 1).factorial : ℝ) ^ 2) * s ^ (2 * (N + 1)) := by
    intro s hs
    have hsR : s < R := lt_of_le_of_lt hs.2 hpR
    have hcb := circleAvg_sub_sum_bounds N hf hs.1 hsR
      (fun u hu => hmn u (Metric.closedBall_subset_closedBall hs.2 hu))
      (fun u hu => hmx u (Metric.closedBall_subset_closedBall hs.2 hu))
    have hsum : ∑ j ∈ Finset.range (N + 1),
        iterLaplacian2D j f c / (4 ^ j * (j.factorial : ℝ) ^ 2) * s ^ (2 * j) =
        ∑ j ∈ Finset.range (N + 1), s ^ (2 * j) / (4 ^ j * (j.factorial : ℝ) ^ 2) *
          iterLaplacian2D j f c :=
      Finset.sum_congr rfl (fun j _ => by ring)
    have hdl : mn / (4 ^ (N + 1) * ((N + 1).factorial : ℝ) ^ 2) * s ^ (2 * (N + 1)) =
        mn * (s ^ (2 * (N + 1)) / (4 ^ (N + 1) * ((N + 1).factorial : ℝ) ^ 2)) := by
      ring
    have hdh : mx / (4 ^ (N + 1) * ((N + 1).factorial : ℝ) ^ 2) * s ^ (2 * (N + 1)) =
        mx * (s ^ (2 * (N + 1)) / (4 ^ (N + 1) * ((N + 1).factorial : ℝ) ^ 2)) := by
      ring
    rw [hsum, hdl, hdh]
    constructor <;> linarith [hcb.1, hcb.2]
  have hI_lo : ∫ s in (0 : ℝ)..p, s * (∑ j ∈ Finset.range (N + 1),
      iterLaplacian2D j f c / (4 ^ j * (j.factorial : ℝ) ^ 2) * s ^ (2 * j) +
        mn / (4 ^ (N + 1) * ((N + 1).factorial : ℝ) ^ 2) * s ^ (2 * (N + 1))) ≤
      ∫ s in (0 : ℝ)..p, s * circleAvg c s f := by
    apply intervalIntegral.integral_mono_on hp.le
    · exact (by fun_prop : Continuous (fun s : ℝ => s * (∑ j ∈ Finset.range (N + 1),
        iterLaplacian2D j f c / (4 ^ j * (j.factorial : ℝ) ^ 2) * s ^ (2 * j) +
          mn / (4 ^ (N + 1) * ((N + 1).factorial : ℝ) ^ 2) * s ^ (2 * (N + 1))))).intervalIntegrable
        _ _
    · exact hmsc.intervalIntegrable_of_Icc hp.le
    · intro s hs
      exact mul_le_mul_of_nonneg_left (hbd s hs).1 hs.1
  have hI_hi : ∫ s in (0 : ℝ)..p, s * circleAvg c s f ≤
      ∫ s in (0 : ℝ)..p, s * (∑ j ∈ Finset.range (N + 1),
        iterLaplacian2D j f c / (4 ^ j * (j.factorial : ℝ) ^ 2) * s ^ (2 * j) +
          mx / (4 ^ (N + 1) * ((N + 1).factorial : ℝ) ^ 2) * s ^ (2 * (N + 1))) := by
    apply intervalIntegral.integral_mono_on hp.le
    · exact hmsc.intervalIntegrable_of_Icc hp.le
    · exact (by fun_prop : Continuous (fun s : ℝ => s * (∑ j ∈ Finset.range (N + 1),
        iterLaplacian2D j f c / (4 ^ j * (j.factorial : ℝ) ^ 2) * s ^ (2 * j) +
          mx / (4 ^ (N + 1) * ((N + 1).factorial : ℝ) ^ 2) * s ^ (2 * (N + 1))))).intervalIntegrable
        _ _
    · intro s hs
      exact mul_le_mul_of_nonneg_left (hbd s hs).2 hs.1
  have hI := integral_poly_id N (fun j => iterLaplacian2D j f c / (4 ^ j * (j.factorial : ℝ) ^ 2))
    (mn / (4 ^ (N + 1) * ((N + 1).factorial : ℝ) ^ 2)) p
  have hIx := integral_poly_id N (fun j => iterLaplacian2D j f c / (4 ^ j * (j.factorial : ℝ) ^ 2))
    (mx / (4 ^ (N + 1) * ((N + 1).factorial : ℝ) ^ 2)) p
  rw [hI] at hI_lo
  rw [hIx] at hI_hi
  have hS : 2 / p ^ 2 * ∑ j ∈ Finset.range (N + 1),
      iterLaplacian2D j f c / (4 ^ j * (j.factorial : ℝ) ^ 2) *
        (p ^ (2 * j + 2) / (2 * (j : ℝ) + 2)) =
      ∑ n ∈ Finset.range (N + 1), (p ^ 2 / 4) ^ n / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) *
        iterLaplacian2D n f c := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hj : ((j.factorial : ℕ) : ℝ) ≠ 0 := by positivity
    have hp0 : p ≠ 0 := hp.ne'
    rw [Nat.factorial_succ, div_pow]
    push_cast
    field_simp
    ring
  have hT : 2 / p ^ 2 * (mn / (4 ^ (N + 1) * ((N + 1).factorial : ℝ) ^ 2) *
      (p ^ (2 * (N + 1) + 2) / (2 * ((N + 1 : ℕ) : ℝ) + 2))) =
      mn * ((p ^ 2 / 4) ^ (N + 1) / (((N + 1).factorial : ℝ) * ((N + 2).factorial : ℝ))) := by
    have hf2 : ((N + 2).factorial : ℝ) = ((N : ℝ) + 2) * ((N + 1).factorial : ℝ) := by
      rw [show N + 2 = (N + 1) + 1 by ring, Nat.factorial_succ]
      push_cast
      ring
    have hp0 : p ≠ 0 := hp.ne'
    have hF : ((N + 1).factorial : ℝ) ≠ 0 := by positivity
    rw [hf2, div_pow]
    push_cast
    field_simp
    ring
  have hTx : 2 / p ^ 2 * (mx / (4 ^ (N + 1) * ((N + 1).factorial : ℝ) ^ 2) *
      (p ^ (2 * (N + 1) + 2) / (2 * ((N + 1 : ℕ) : ℝ) + 2))) =
      mx * ((p ^ 2 / 4) ^ (N + 1) / (((N + 1).factorial : ℝ) * ((N + 2).factorial : ℝ))) := by
    have hf2 : ((N + 2).factorial : ℝ) = ((N : ℝ) + 2) * ((N + 1).factorial : ℝ) := by
      rw [show N + 2 = (N + 1) + 1 by ring, Nat.factorial_succ]
      push_cast
      ring
    have hp0 : p ≠ 0 := hp.ne'
    have hF : ((N + 1).factorial : ℝ) ≠ 0 := by positivity
    rw [hf2, div_pow]
    push_cast
    field_simp
    ring
  have hp2 : (0 : ℝ) ≤ 2 / p ^ 2 := by positivity
  have hmono := mul_le_mul_of_nonneg_left hI_lo hp2
  have hmonox := mul_le_mul_of_nonneg_left hI_hi hp2
  rw [mul_add, hS, hT] at hmono
  rw [mul_add, hS, hTx] at hmonox
  rw [hbal]
  constructor
  · linarith [hmono]
  · linarith [hmonox]

/-- **Supplement Proposition 1** (`prop:lagrange`, Eq. S5), for a disk about any centre `c`. -/
theorem prop_lagrange (N : ℕ) {f : ℂ → ℝ} {c : ℂ} {R p : ℝ}
    (hf : ContDiffOn ℝ ((2 * N + 2 : ℕ) : WithTop ℕ∞) f (Metric.ball c R))
    (hp : 0 < p) (hpR : p < R) :
    ∃ ξ ∈ Metric.closedBall c p,
      ballAvg c p f - ∑ n ∈ Finset.range (N + 1),
          (p ^ 2 / 4) ^ n / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) *
            iterLaplacian2D n f c =
        (p ^ 2 / 4) ^ (N + 1) / (((N + 1).factorial : ℝ) * ((N + 2).factorial : ℝ)) *
          iterLaplacian2D (N + 1) f ξ := by
  have hk : ((2 * N + 2 : ℕ) : WithTop ℕ∞) =
      ((0 : ℕ∞) : WithTop ℕ∞) + 2 * ((N + 1 : ℕ) : WithTop ℕ∞) := by
    norm_num
    ring
  have hgc : ContinuousOn (iterLaplacian2D (N + 1) f) (Metric.closedBall c p) := by
    have h := contDiffOn_iterLaplacian2D Metric.isOpen_ball (N + 1) (k := 0)
      (by rw [← hk]; exact hf)
    exact h.continuousOn.mono (Metric.closedBall_subset_ball hpR)
  have hne : (Metric.closedBall c p).Nonempty := ⟨c, Metric.mem_closedBall_self hp.le⟩
  obtain ⟨uLo, huLo, hmin⟩ := (isCompact_closedBall c p).exists_isMinOn hne hgc
  obtain ⟨uHi, huHi, hmax⟩ := (isCompact_closedBall c p).exists_isMaxOn hne hgc
  have hb := ballAvg_sub_sum_bounds N hf hp hpR
    (mn := iterLaplacian2D (N + 1) f uLo) (mx := iterLaplacian2D (N + 1) f uHi)
    (fun u hu => isMinOn_iff.mp hmin u hu) (fun u hu => isMaxOn_iff.mp hmax u hu)
  have hApos : 0 < (p ^ 2 / 4) ^ (N + 1) / (((N + 1).factorial : ℝ) * ((N + 2).factorial : ℝ)) := by
    positivity
  have hmem : (ballAvg c p f - ∑ n ∈ Finset.range (N + 1),
        (p ^ 2 / 4) ^ n / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) *
          iterLaplacian2D n f c) /
        ((p ^ 2 / 4) ^ (N + 1) / (((N + 1).factorial : ℝ) * ((N + 2).factorial : ℝ))) ∈
      Set.Icc (iterLaplacian2D (N + 1) f uLo) (iterLaplacian2D (N + 1) f uHi) := by
    constructor
    · rw [le_div_iff₀ hApos]
      linarith [hb.1]
    · rw [div_le_iff₀ hApos]
      linarith [hb.2]
  obtain ⟨ξ, hξ, hξeq⟩ :=
    (convex_closedBall c p).isPreconnected.intermediate_value huLo huHi hgc hmem
  refine ⟨ξ, hξ, ?_⟩
  rw [hξeq]
  field_simp

/-- **Supplement Proposition 1** for the occulting disk of `Pizzetti.Defs` (centre `(z, 0)`). -/
theorem prop_lagrange_diskAvg (N : ℕ) {f : ℂ → ℝ} {z R p : ℝ}
    (hf : ContDiffOn ℝ ((2 * N + 2 : ℕ) : WithTop ℕ∞) f (Metric.ball (z : ℂ) R))
    (hp : 0 < p) (hpR : p < R) :
    ∃ ξ ∈ occulterDisk z p,
      diskAvg z p f - ∑ n ∈ Finset.range (N + 1),
          (p ^ 2 / 4) ^ n / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) *
            iterLaplacian2D n f (z : ℂ) =
        (p ^ 2 / 4) ^ (N + 1) / (((N + 1).factorial : ℝ) * ((N + 2).factorial : ℝ)) *
          iterLaplacian2D (N + 1) f ξ := by
  obtain ⟨ξ, hξ, heq⟩ := prop_lagrange N hf hp hpR
  exact ⟨ξ, hξ, by rw [diskAvg_eq_ballAvg]; exact heq⟩

/-! ### Sign and radial monotonicity of `Δⁿ (1 - r²)^γ` -/

theorem contDiffOn_powerLaw (γ : ℝ) (m : WithTop ℕ∞) :
    ContDiffOn ℝ m (fun u : ℂ => (1 - ‖u‖ ^ 2) ^ γ) (Metric.ball 0 1) := by
  intro u hu
  have hu1 : ‖u‖ < 1 := by simpa using hu
  have hpos : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have hc : ContDiff ℝ m (fun x : ℂ => 1 - ‖x‖ ^ 2) :=
    contDiff_const.sub (contDiff_norm_sq ℝ)
  exact ((hc.contDiffAt (x := u)).rpow_const_of_ne hpos.ne').contDiffWithinAt

theorem lapCoeff_neg {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    lapCoeff γ n k < 0 := by
  have hF := neg_one_pow_mul_fallingProd_neg hγ0 hγ1 (m := n + k) (by omega)
  have hC : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hf : (0 : ℝ) < (n.factorial : ℝ) / (k.factorial : ℝ) := by positivity
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  have hpos : 0 < 4 ^ n * (n.choose k : ℝ) * ((n.factorial : ℝ) / (k.factorial : ℝ)) :=
    mul_pos (mul_pos h4 hC) hf
  have key : lapCoeff γ n k = (4 ^ n * (n.choose k : ℝ) * ((n.factorial : ℝ) / (k.factorial : ℝ)))
      * ((-1 : ℝ) ^ (n + k) * fallingProd γ (n + k)) := by
    unfold lapCoeff
    ring
  rw [key]
  exact mul_neg_of_pos_of_neg hpos hF

theorem lapBasis_nonneg (γ : ℝ) (n k : ℕ) {u : ℂ} (hu : ‖u‖ < 1) : 0 ≤ lapBasis γ n k u := by
  unfold lapBasis
  apply mul_nonneg (pow_nonneg (sq_nonneg _) k)
  apply Real.rpow_nonneg
  nlinarith [norm_nonneg u]

/-- For `γ ≤ n + k`, `s^k (1-s)^{γ-n-k}` is non-decreasing in `s = ‖u‖² ∈ [0, 1)`. -/
theorem lapBasis_mono {γ : ℝ} {n k : ℕ} (hγ : γ ≤ n + k) {u v : ℂ} (huv : ‖u‖ ≤ ‖v‖)
    (hv : ‖v‖ < 1) : lapBasis γ n k u ≤ lapBasis γ n k v := by
  unfold lapBasis
  have hu0 : 0 ≤ ‖u‖ := norm_nonneg u
  have hs : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ hu0 huv 2
  have hsv : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have hsu : 1 - ‖v‖ ^ 2 ≤ 1 - ‖u‖ ^ 2 := by linarith
  have hexp : γ - (n : ℝ) - (k : ℝ) ≤ 0 := by linarith
  have hA : (‖u‖ ^ 2) ^ k ≤ (‖v‖ ^ 2) ^ k := pow_le_pow_left₀ (sq_nonneg _) hs k
  have hC : (1 - ‖u‖ ^ 2) ^ (γ - (n : ℝ) - (k : ℝ)) ≤ (1 - ‖v‖ ^ 2) ^ (γ - (n : ℝ) - (k : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hsv hsu hexp
  apply mul_le_mul hA hC
  · exact Real.rpow_nonneg (by linarith) _
  · exact pow_nonneg (sq_nonneg _) k

/-- Supplement Prop. 1: `Δⁿ (1 - r²)^γ ≤ 0` for `0 < γ < 1`, `n ≥ 1`. -/
theorem iterLaplacian2D_powerLaw_nonpos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {n : ℕ}
    (hn : 1 ≤ n) {u : ℂ} (hu : ‖u‖ < 1) :
    iterLaplacian2D n (fun v => (1 - ‖v‖ ^ 2) ^ γ) u ≤ 0 := by
  have hu' : u ∈ Metric.ball (0 : ℂ) 1 := by simpa using hu
  rw [iterLaplacian2D_powerLaw γ n hu']
  apply Finset.sum_nonpos
  intro k hk
  have hkn : k ≤ n := by
    have := Finset.mem_range.mp hk
    omega
  exact mul_nonpos_iff.mpr (Or.inr ⟨(lapCoeff_neg hγ0 hγ1 hn hkn).le, lapBasis_nonneg γ n k hu⟩)

/-- Supplement Prop. 1: `|Δⁿ (1 - r²)^γ|` increases with `r` (`Δⁿ f` decreases). -/
theorem iterLaplacian2D_powerLaw_antitone {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {n : ℕ}
    (hn : 1 ≤ n) {u v : ℂ} (huv : ‖u‖ ≤ ‖v‖) (hv : ‖v‖ < 1) :
    iterLaplacian2D n (fun w => (1 - ‖w‖ ^ 2) ^ γ) v ≤
      iterLaplacian2D n (fun w => (1 - ‖w‖ ^ 2) ^ γ) u := by
  have hv' : v ∈ Metric.ball (0 : ℂ) 1 := by simpa using hv
  have hu' : u ∈ Metric.ball (0 : ℂ) 1 := by simpa using huv.trans_lt hv
  rw [iterLaplacian2D_powerLaw γ n hv', iterLaplacian2D_powerLaw γ n hu']
  apply Finset.sum_le_sum
  intro k hk
  have hkn : k ≤ n := by
    have := Finset.mem_range.mp hk
    omega
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (0 : ℝ) ≤ k := by positivity
  have hγn : γ ≤ (n : ℝ) + (k : ℝ) := by linarith
  exact mul_le_mul_of_nonpos_left (lapBasis_mono hγn huv hv) (lapCoeff_neg hγ0 hγ1 hn hkn).le

/-- Supplement Prop. 1, last sentence: the remainder of the `p`-truncated mean-value series of
`(1 - r²)^γ` lies between the Lagrange term evaluated at `r = z + p` and at `r = max(0, z - p)`;
in particular it is non-positive. -/
theorem powerLaw_remainder_bounds {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {z p : ℝ} (hz : 0 ≤ z)
    (hp : 0 < p) (hzp : z + p < 1) (N : ℕ) :
    (p ^ 2 / 4) ^ (N + 1) / (((N + 1).factorial : ℝ) * ((N + 2).factorial : ℝ)) *
          iterLaplacian2D (N + 1) (fun u => (1 - ‖u‖ ^ 2) ^ γ) ((z + p : ℝ) : ℂ) ≤
        diskAvg z p (fun u => (1 - ‖u‖ ^ 2) ^ γ) - ∑ n ∈ Finset.range (N + 1),
          (p ^ 2 / 4) ^ n / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) *
            iterLaplacian2D n (fun u => (1 - ‖u‖ ^ 2) ^ γ) (z : ℂ) ∧
      diskAvg z p (fun u => (1 - ‖u‖ ^ 2) ^ γ) - ∑ n ∈ Finset.range (N + 1),
          (p ^ 2 / 4) ^ n / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) *
            iterLaplacian2D n (fun u => (1 - ‖u‖ ^ 2) ^ γ) (z : ℂ) ≤
        (p ^ 2 / 4) ^ (N + 1) / (((N + 1).factorial : ℝ) * ((N + 2).factorial : ℝ)) *
          iterLaplacian2D (N + 1) (fun u => (1 - ‖u‖ ^ 2) ^ γ) ((max 0 (z - p) : ℝ) : ℂ) ∧
      diskAvg z p (fun u => (1 - ‖u‖ ^ 2) ^ γ) - ∑ n ∈ Finset.range (N + 1),
          (p ^ 2 / 4) ^ n / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) *
            iterLaplacian2D n (fun u => (1 - ‖u‖ ^ 2) ^ γ) (z : ℂ) ≤ 0 := by
  have hsub : Metric.ball (z : ℂ) (1 - z) ⊆ Metric.ball (0 : ℂ) 1 := by
    intro ξ hξ
    rw [Metric.mem_ball, dist_eq_norm] at hξ
    rw [Metric.mem_ball, dist_zero_right]
    have h1 := norm_add_le (ξ - (z : ℂ)) (z : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg hz] at h1
    linarith
  have hf : ContDiffOn ℝ ((2 * N + 2 : ℕ) : WithTop ℕ∞) (fun u : ℂ => (1 - ‖u‖ ^ 2) ^ γ)
      (Metric.ball (z : ℂ) (1 - z)) :=
    (contDiffOn_powerLaw γ _).mono hsub
  obtain ⟨ξ, hξ, heq⟩ := prop_lagrange_diskAvg N hf hp (by linarith)
  have hξ' : dist ξ (z : ℂ) ≤ p := hξ
  have hnξ : ‖ξ‖ ≤ z + p := by
    have h1 := norm_add_le (ξ - (z : ℂ)) (z : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg hz] at h1
    rw [dist_eq_norm] at hξ'
    linarith
  have hnξ' : max 0 (z - p) ≤ ‖ξ‖ := by
    apply max_le (norm_nonneg ξ)
    have h1 := norm_sub_norm_le (z : ℂ) ξ
    rw [Complex.norm_real, Real.norm_of_nonneg hz, norm_sub_rev] at h1
    have h2 : ‖ξ - (z : ℂ)‖ ≤ p := by
      rw [← dist_eq_norm]
      exact hξ'
    linarith
  have hξ1 : ‖ξ‖ < 1 := by linarith
  have hA : 0 ≤ (p ^ 2 / 4) ^ (N + 1) / (((N + 1).factorial : ℝ) * ((N + 2).factorial : ℝ)) := by
    positivity
  have hneg : iterLaplacian2D (N + 1) (fun u : ℂ => (1 - ‖u‖ ^ 2) ^ γ) ξ ≤ 0 :=
    iterLaplacian2D_powerLaw_nonpos hγ0 hγ1 (by omega) hξ1
  have hlow : iterLaplacian2D (N + 1) (fun u : ℂ => (1 - ‖u‖ ^ 2) ^ γ) ((z + p : ℝ) : ℂ) ≤
      iterLaplacian2D (N + 1) (fun u : ℂ => (1 - ‖u‖ ^ 2) ^ γ) ξ := by
    apply iterLaplacian2D_powerLaw_antitone hγ0 hγ1 (by omega)
    · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact hnξ
    · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
  have hup : iterLaplacian2D (N + 1) (fun u : ℂ => (1 - ‖u‖ ^ 2) ^ γ) ξ ≤
      iterLaplacian2D (N + 1) (fun u : ℂ => (1 - ‖u‖ ^ 2) ^ γ) ((max 0 (z - p) : ℝ) : ℂ) := by
    apply iterLaplacian2D_powerLaw_antitone hγ0 hγ1 (by omega)
    · rw [Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
      exact hnξ'
    · exact hξ1
  refine ⟨?_, ?_, ?_⟩
  · rw [heq]
    exact mul_le_mul_of_nonneg_left hlow hA
  · rw [heq]
    exact mul_le_mul_of_nonneg_left hup hA
  · rw [heq]
    exact mul_nonpos_iff.mpr (Or.inl ⟨hA, hneg⟩)

/-- The same bound in the notation of the paper: `S^P_N - D_α` for `0 < α < 2`. -/
theorem SP_N_sub_D_alpha_bounds {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {z p : ℝ} (hz : 0 ≤ z)
    (hp : 0 < p) (hzp : z + p < 1) (N : ℕ) :
    0 ≤ SP_N α z p N - D_alpha α z p ∧
      -((p ^ 2 / 4) ^ (N + 1) / (((N + 1).factorial : ℝ) * ((N + 2).factorial : ℝ)) *
          iterLaplacian2D (N + 1) (fun u => (1 - ‖u‖ ^ 2) ^ (α / 2)) ((max 0 (z - p) : ℝ) : ℂ))
        ≤ SP_N α z p N - D_alpha α z p ∧
      SP_N α z p N - D_alpha α z p ≤
        -((p ^ 2 / 4) ^ (N + 1) / (((N + 1).factorial : ℝ) * ((N + 2).factorial : ℝ)) *
          iterLaplacian2D (N + 1) (fun u => (1 - ‖u‖ ^ 2) ^ (α / 2)) ((z + p : ℝ) : ℂ)) := by
  have hz1 : z < 1 := by linarith
  have hS := SP_N_eq_sum_iterLaplacian2D α p N hz hz1
  have hD : D_alpha α z p = diskAvg z p (fun u => (1 - ‖u‖ ^ 2) ^ (α / 2)) := rfl
  obtain ⟨h1, h2, h3⟩ := powerLaw_remainder_bounds (γ := α / 2) (by linarith) (by linarith)
    hz hp hzp N
  rw [hS, hD]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Paper Eq. (492) is an asymptotic expansion: `D_1 - S^P_3 = O(p⁸)` as `p → 0⁺`. -/
theorem D_alpha_one_sub_SP_N_three_isBigO {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (fun p => D_alpha 1 z p - SP_N 1 z p 3) =O[𝓝[>] 0] (fun p => p ^ 8) := by
  have hv1 : (1 + z) / 2 < 1 := by linarith
  have hv0 : 0 ≤ (1 + z) / 2 := by linarith
  have hΔv : iterLaplacian2D (3 + 1) (fun u : ℂ => (1 - ‖u‖ ^ 2) ^ ((1 : ℝ) / 2))
      (((1 + z) / 2 : ℝ) : ℂ) ≤ 0 :=
    iterLaplacian2D_powerLaw_nonpos (by norm_num) (by norm_num) (by norm_num)
      (by rw [Complex.norm_real, Real.norm_of_nonneg hv0]; exact hv1)
  have hpos : 0 < (1 - z) / 2 := by linarith
  have hev := Ioo_mem_nhdsGT hpos
  apply Asymptotics.IsBigO.of_bound
    (-(iterLaplacian2D (3 + 1) (fun u : ℂ => (1 - ‖u‖ ^ 2) ^ ((1 : ℝ) / 2))
      (((1 + z) / 2 : ℝ) : ℂ)) / (256 * 24 * 120))
  filter_upwards [hev] with p hp
  have hp0 : 0 < p := hp.1
  have hpv : p < (1 - z) / 2 := hp.2
  have hzp : z + p < 1 := by linarith
  have hb := SP_N_sub_D_alpha_bounds (α := 1) one_pos (by norm_num) hz0 hp0 hzp 3
  have hanti := iterLaplacian2D_powerLaw_antitone (γ := (1 : ℝ) / 2) (by norm_num) (by norm_num)
    (n := 3 + 1) (by norm_num) (u := ((z + p : ℝ) : ℂ)) (v := (((1 + z) / 2 : ℝ) : ℂ))
    (by rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        Real.norm_of_nonneg hv0]; linarith)
    (by rw [Complex.norm_real, Real.norm_of_nonneg hv0]; exact hv1)
  obtain ⟨hb1, _, hb3⟩ := hb
  have hA : (p ^ 2 / 4) ^ (3 + 1) / (((3 + 1).factorial : ℝ) * ((3 + 2).factorial : ℝ)) =
      p ^ 8 / (256 * 24 * 120) := by
    simp only [Nat.factorial]
    norm_num
    ring
  have hAnn : 0 ≤ (p ^ 2 / 4) ^ (3 + 1) / (((3 + 1).factorial : ℝ) * ((3 + 2).factorial : ℝ)) :=
    by positivity
  have h5 := mul_le_mul_of_nonneg_left
    (show -(iterLaplacian2D (3 + 1) (fun u : ℂ => (1 - ‖u‖ ^ 2) ^ ((1 : ℝ) / 2))
        ((z + p : ℝ) : ℂ)) ≤ -(iterLaplacian2D (3 + 1) (fun u : ℂ => (1 - ‖u‖ ^ 2) ^ ((1 : ℝ) / 2))
        (((1 + z) / 2 : ℝ) : ℂ)) by linarith) hAnn
  have h6 : SP_N 1 z p 3 - D_alpha 1 z p ≤
      (p ^ 2 / 4) ^ (3 + 1) / (((3 + 1).factorial : ℝ) * ((3 + 2).factorial : ℝ)) *
        -(iterLaplacian2D (3 + 1) (fun u : ℂ => (1 - ‖u‖ ^ 2) ^ ((1 : ℝ) / 2))
          (((1 + z) / 2 : ℝ) : ℂ)) := by
    linarith [hb3, h5]
  rw [hA] at h6
  have hnn : |D_alpha 1 z p - SP_N 1 z p 3| = SP_N 1 z p 3 - D_alpha 1 z p := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hb1])]
  have h7 : p ^ 8 / (256 * 24 * 120) *
      -(iterLaplacian2D (3 + 1) (fun u : ℂ => (1 - ‖u‖ ^ 2) ^ ((1 : ℝ) / 2))
          (((1 + z) / 2 : ℝ) : ℂ)) =
      (-(iterLaplacian2D (3 + 1) (fun u : ℂ => (1 - ‖u‖ ^ 2) ^ ((1 : ℝ) / 2))
          (((1 + z) / 2 : ℝ) : ℂ)) / (256 * 24 * 120)) * p ^ 8 := by
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hp0.le 8), hnn]
  linarith [h6, h7]

end Pizzetti.MeanValue
