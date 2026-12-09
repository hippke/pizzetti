import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Contour.Residue.Rectangle

/-!
# Exponential convergence of the trapezoid rule for strip-analytic integrands

Track 4, part 2 (general analysis, independent of the transit geometry). For `f` holomorphic on
the strip `|Im z| < a` and decaying along it, the uniform trapezoid rule on `ℝ` with step `h`
satisfies (Trefethen–Weideman 2014, Thm 5.1)

`‖h ∑_{n ∈ ℤ} f(n h) - ∫_ℝ f‖ ≤ 2 M / (exp (2π a / h) - 1)`,

where `M` bounds `∫_ℝ ‖f(t + i s)‖ dt` for `|s| < a`. When `f` has finitely many simple poles
`p` inside the strip (off the real axis), the error acquires the explicit correction
`∑_p poleCorrection h p (Res_p f)` and the remainder bound holds with `M` taken over the lines
beyond the poles.

Proof (see `plans/track4.md`, Part T): Poisson summation
(`Real.tsum_eq_tsum_fourier_of_rpow_decay`) turns the trapezoid error into
`∑_{k ≠ 0} f̂(k / h)`; a Cauchy shift of the Fourier integral to `Im t = ∓ s`
(`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`) gives
`‖f̂(ξ)‖ ≤ M exp (-2π s |ξ|)`; poles crossed by the shift contribute their residues.
-/

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology Real

namespace Pizzetti.Limb

/-- The open horizontal strip `{z | |Im z| < a}`. -/
def strip (a : ℝ) : Set ℂ := {z : ℂ | |z.im| < a}

/-- Bi-infinite uniform trapezoid sum `h ∑_{n ∈ ℤ} f(n h)`. -/
def trapezoidSum (f : ℂ → ℂ) (h : ℝ) : ℂ :=
  h * ∑' n : ℤ, f (((n : ℝ) * h : ℝ) : ℂ)

/-- Fourier integral `f̂(ξ) = ∫ exp (-2π i t ξ) f(t) dt` of the restriction of `f` to `ℝ`. -/
def fourierOnReal (f : ℂ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ t : ℝ, exp (-2 * π * I * t * ξ) * f t

/-- Contribution of a simple pole `p` (residue `r`) to the trapezoid error:
`2πi r e^{2πip/h} / (1 - e^{2πip/h})` for `Im p > 0` and
`-2πi r e^{-2πip/h} / (1 - e^{-2πip/h})` for `Im p < 0`. For `p = ± iθ` this is
`± 2πi r / (exp (2πθ/h) - 1)`. -/
def poleCorrection (h : ℝ) (p r : ℂ) : ℂ :=
  if 0 < p.im then
    2 * π * I * r * exp (2 * π * I * p / h) / (1 - exp (2 * π * I * p / h))
  else
    -(2 * π * I * r * exp (-2 * π * I * p / h) / (1 - exp (-2 * π * I * p / h)))

/-- Uniform polynomial decay along closed sub-strips; it gives integrability on every horizontal
line and kills the vertical sides of the Cauchy rectangles. -/
def StripDecay (f : ℂ → ℂ) (a : ℝ) : Prop :=
  ∀ a' < a, ∃ C b : ℝ, 1 < b ∧ ∀ z : ℂ, |z.im| ≤ a' → ‖f z‖ ≤ C * (1 + |z.re|) ^ (-b)


/-! ### Auxiliary lemmas: kernel bounds, integrability, and the contour shift -/

/-- The Fourier kernel `exp (-2π i z ξ)` has modulus at most `exp (2π a' |ξ|)` on `|Im z| ≤ a'`. -/
private lemma norm_fourierKernel_le {a' ξ : ℝ} {z : ℂ} (hz : |z.im| ≤ a') :
    ‖exp (-2 * π * I * z * ξ)‖ ≤ Real.exp (2 * π * a' * |ξ|) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hre : (-2 * π * I * z * ξ).re = 2 * π * ξ * z.im := by
    simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [hre]
  have h1 : ξ * z.im ≤ |ξ| * a' := by
    calc ξ * z.im ≤ |ξ * z.im| := le_abs_self _
      _ = |ξ| * |z.im| := abs_mul _ _
      _ ≤ |ξ| * a' := mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * π)
  nlinarith

/-- Weak polynomial decay on the real line, continuous, gives integrability. -/
private lemma integrable_of_weak_decay {g : ℝ → ℂ} (hg : Continuous g) {C b R : ℝ} (hb : 1 < b)
    (hbd : ∀ t : ℝ, R ≤ |t| → ‖g t‖ ≤ C * (1 + |t|) ^ (-b)) :
    Integrable g := by
  set R' := max R 0 with hR'
  have hR'0 : 0 ≤ R' := le_max_right _ _
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R') (b := R')).exists_bound_of_continuousOn
    hg.continuousOn
  have hpow : Integrable (fun t : ℝ => (1 + |t|) ^ (-b)) := by
    have := integrable_one_add_norm (μ := (volume : Measure ℝ)) (r := b)
      (by simpa using hb)
    simpa [Real.norm_eq_abs] using this
  have hdom : Integrable (fun t : ℝ => (|C| + |B| * (1 + R') ^ b) * (1 + |t|) ^ (-b)) :=
    hpow.const_mul _
  refine Integrable.mono' hdom hg.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  have h2 : 0 ≤ (1 + |t|) ^ (-b) := by positivity
  by_cases ht : R ≤ |t|
  · have h1 := hbd t ht
    have hBn : 0 ≤ |B| * (1 + R') ^ b := by positivity
    calc ‖g t‖ ≤ C * (1 + |t|) ^ (-b) := h1
      _ ≤ |C| * (1 + |t|) ^ (-b) := mul_le_mul_of_nonneg_right (le_abs_self C) h2
      _ ≤ (|C| + |B| * (1 + R') ^ b) * (1 + |t|) ^ (-b) :=
          mul_le_mul_of_nonneg_right (by linarith) h2
  · push Not at ht
    have htR : |t| ≤ R' := le_trans ht.le (le_max_left _ _)
    have hmem : t ∈ Icc (-R') R' := abs_le.mp htR
    have hgB : ‖g t‖ ≤ |B| := (hB t hmem).trans (le_abs_self B)
    have hfac : 1 ≤ (1 + R') ^ b * (1 + |t|) ^ (-b) := by
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, one_le_div (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by linarith [le_abs_self t]) (by linarith)
    calc ‖g t‖ ≤ |B| := hgB
      _ ≤ |B| * ((1 + R') ^ b * (1 + |t|) ^ (-b)) :=
          le_mul_of_one_le_right (abs_nonneg B) hfac
      _ = |B| * (1 + R') ^ b * (1 + |t|) ^ (-b) := by ring
      _ ≤ (|C| + |B| * (1 + R') ^ b) * (1 + |t|) ^ (-b) :=
          mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C]) h2

/-- Weak polynomial decay on the real line gives the `cocompact` big-O bound. -/
private lemma isBigO_of_weak_decay {g : ℝ → ℂ} {C b R : ℝ} (hb : 0 < b)
    (hbd : ∀ t : ℝ, R ≤ |t| → ‖g t‖ ≤ C * (1 + |t|) ^ (-b)) :
    g =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-b)) := by
  refine Asymptotics.IsBigO.of_bound |C| ?_
  filter_upwards [(isCompact_Icc (a := -(max R 1)) (b := max R 1)).compl_mem_cocompact]
    with t ht
  have hM : max R 1 < |t| := by
    by_contra hcon
    push Not at hcon
    exact ht ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have hRt : R ≤ |t| := le_trans (le_max_left _ _) hM.le
  have hpos : 0 < |t| := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hM.le)
  have h1 := hbd t hRt
  have h2 : (1 + |t|) ^ (-b) ≤ |t| ^ (-b) :=
    Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by linarith)
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖g t‖ ≤ C * (1 + |t|) ^ (-b) := h1
    _ ≤ |C| * (1 + |t|) ^ (-b) := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * |t| ^ (-b) := mul_le_mul_of_nonneg_left h2 (abs_nonneg C)

/-- Strip decay gives the decay hypothesis of the shift lemma, with no excluded disc. -/
private lemma weak_decay_of_stripDecay {f : ℂ → ℂ} {a : ℝ} (hdec : StripDecay f a) {a' : ℝ}
    (ha' : a' < a) :
    ∃ C b R : ℝ, 1 < b ∧ ∀ z : ℂ, |z.im| ≤ a' → R ≤ |z.re| → ‖f z‖ ≤ C * (1 + |z.re|) ^ (-b) := by
  obtain ⟨C, b, hb, h⟩ := hdec a' ha'
  exact ⟨C, b, 0, hb, fun z hz _ => h z hz⟩

/-- **Shift identity.** Shift a function `G` holomorphic in the closed horizontal band
`t₁ ≤ Im z ≤ t₂` off the finite set `P` of poles (all strictly inside the band) from the line
`Im = t₁` to the line `Im = t₂`; the difference is `2πi` times the sum of residues. -/
private lemma shift_identity {G : ℂ → ℂ} {t₁ t₂ : ℝ} {P : Finset ℂ} (ht : t₁ ≤ t₂)
    (hP : ∀ p ∈ P, t₁ < p.im ∧ p.im < t₂)
    (hc : ContinuousOn G ({z : ℂ | t₁ ≤ z.im ∧ z.im ≤ t₂} \ P))
    (hd : DifferentiableOn ℂ G ({z : ℂ | t₁ < z.im ∧ z.im < t₂} \ P))
    (hmer : ∀ p ∈ P, MeromorphicAt G p)
    (hdec : ∃ C b R : ℝ, 1 < b ∧ ∀ z : ℂ, |z.im| ≤ max |t₁| |t₂| → R ≤ |z.re| →
      ‖G z‖ ≤ C * (1 + |z.re|) ^ (-b)) :
    (∫ x : ℝ, G ((x : ℂ) + (t₁ : ℂ) * I)) - (∫ x : ℝ, G ((x : ℂ) + (t₂ : ℂ) * I)) =
      2 * π * I * ∑ p ∈ P, TauCeti.Contour.residue G p := by
  obtain ⟨C, b, R₀, hb, hdecG⟩ := hdec
  have hb0 : (0 : ℝ) < b := by linarith
  -- every point of the band has imaginary part at most `max |t₁| |t₂|`
  have hband : ∀ y : ℝ, t₁ ≤ y → y ≤ t₂ → |y| ≤ max |t₁| |t₂| := by
    intro y h1 h2
    exact abs_le.mpr ⟨by linarith [neg_abs_le t₁, le_max_left |t₁| |t₂|],
      by linarith [le_abs_self t₂, le_max_right |t₁| |t₂|]⟩
  -- the two horizontal lines are integrable
  have hline : ∀ t : ℝ, (t = t₁ ∨ t = t₂) → Integrable fun x : ℝ => G ((x : ℂ) + (t : ℂ) * I) := by
    intro t ht'
    have hbt : t₁ ≤ t ∧ t ≤ t₂ := by
      rcases ht' with h' | h' <;> rw [h'] <;> constructor <;> linarith
    have hmemline : ∀ x : ℝ, ((x : ℂ) + (t : ℂ) * I) ∈
        ({z : ℂ | t₁ ≤ z.im ∧ z.im ≤ t₂} \ (P : Set ℂ)) := by
      intro x
      refine ⟨by simp [hbt.1, hbt.2], fun hz => ?_⟩
      have h := hP _ (Finset.mem_coe.mp hz)
      have him : ((x : ℂ) + (t : ℂ) * I).im = t := by simp
      rw [him] at h
      rcases ht' with h' | h' <;> rw [h'] at h <;> linarith [h.1, h.2]
    have hcont : Continuous fun x : ℝ => G ((x : ℂ) + (t : ℂ) * I) :=
      hc.comp_continuous (by fun_prop) hmemline
    refine integrable_of_weak_decay (C := C) (b := b) (R := R₀) hcont hb fun x hx => ?_
    have h := hdecG ((x : ℂ) + (t : ℂ) * I) (by simpa using hband t hbt.1 hbt.2)
      (by simpa using hx)
    simpa using h
  -- vertical sides: the integral over the side at real part `X` is bounded by `C (1+|X|)^(-b)`
  have hV : ∀ X : ℝ, R₀ ≤ |X| → ‖∫ y : ℝ in t₁..t₂, G ((X : ℂ) + (y : ℂ) * I)‖ ≤
      C * (1 + |X|) ^ (-b) * |t₂ - t₁| := by
    intro X hX
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun y hy => ?_)
    rw [Set.uIoc_of_le ht] at hy
    have h := hdecG ((X : ℂ) + (y : ℂ) * I) (by simpa using hband y hy.1.le hy.2)
      (by simpa using hX)
    simpa using h
  have hpow : Tendsto (fun R : ℝ => (1 + R) ^ (-b)) atTop (𝓝 0) := by
    have h : Tendsto (fun R : ℝ => (1 + R) ^ (-b)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hb0).comp (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
    exact h
  have hbound : Tendsto (fun R : ℝ => C * (1 + R) ^ (-b) * |t₂ - t₁|) atTop (𝓝 0) := by
    simpa using (hpow.const_mul C).mul_const |t₂ - t₁|
  have hVp : Tendsto (fun R : ℝ => ∫ y : ℝ in t₁..t₂, G (((R : ℝ) : ℂ) + (y : ℂ) * I))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [eventually_ge_atTop (max R₀ 0)] with R hR
    have hR0 : 0 ≤ R := le_trans (le_max_right _ _) hR
    have hR1 : R₀ ≤ |R| := by rw [abs_of_nonneg hR0]; exact le_trans (le_max_left _ _) hR
    have h := hV R hR1
    rwa [abs_of_nonneg hR0] at h
  have hVm : Tendsto (fun R : ℝ => ∫ y : ℝ in t₁..t₂, G ((((-R : ℝ)) : ℂ) + (y : ℂ) * I))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [eventually_ge_atTop (max R₀ 0)] with R hR
    have hR0 : 0 ≤ R := le_trans (le_max_right _ _) hR
    have hR1 : R₀ ≤ |-R| := by
      rw [abs_neg, abs_of_nonneg hR0]; exact le_trans (le_max_left _ _) hR
    have h := hV (-R) hR1
    rwa [abs_neg, abs_of_nonneg hR0] at h
  -- the horizontal integrals over `[-R, R]` converge
  have hH₁ : Tendsto (fun R : ℝ => ∫ x : ℝ in -R..R, G ((x : ℂ) + (t₁ : ℂ) * I)) atTop
      (𝓝 (∫ x : ℝ, G ((x : ℂ) + (t₁ : ℂ) * I))) :=
    intervalIntegral_tendsto_integral (hline t₁ (Or.inl rfl)) tendsto_neg_atTop_atBot tendsto_id
  have hH₂ : Tendsto (fun R : ℝ => ∫ x : ℝ in -R..R, G ((x : ℂ) + (t₂ : ℂ) * I)) atTop
      (𝓝 (∫ x : ℝ, G ((x : ℂ) + (t₂ : ℂ) * I))) :=
    intervalIntegral_tendsto_integral (hline t₂ (Or.inr rfl)) tendsto_neg_atTop_atBot tendsto_id
  -- a radius containing all poles
  set R₁ : ℝ := 1 + ∑ p ∈ P, |p.re| with hR₁
  have hpoleRe : ∀ p ∈ P, |p.re| < R₁ := by
    intro p hp
    have := Finset.single_le_sum (f := fun q : ℂ => |q.re|) (fun q _ => abs_nonneg _) hp
    linarith
  have hT : ∀ R : ℝ, max R₁ (max R₀ 0) ≤ R →
      (∫ x : ℝ in -R..R, G ((x : ℂ) + (t₁ : ℂ) * I)) -
        (∫ x : ℝ in -R..R, G ((x : ℂ) + (t₂ : ℂ) * I))
        + (I * ∫ y : ℝ in t₁..t₂, G (((R : ℝ) : ℂ) + (y : ℂ) * I))
        - I * (∫ y : ℝ in t₁..t₂, G ((((-R : ℝ)) : ℂ) + (y : ℂ) * I))
      = 2 * π * I * ∑ p ∈ P, TauCeti.Contour.residue G p := by
    intro R hR
    have hR0 : 0 ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
    have hR1 : R₁ ≤ R := le_trans (le_max_left _ _) hR
    have hPin : ∀ p ∈ P, p ∈ Set.Ioo (-R) R ×ℂ Set.Ioo t₁ t₂ := by
      intro p hp
      rw [Complex.mem_reProdIm]
      have h1 := abs_lt.mp (hpoleRe p hp)
      exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, (hP p hp).1, (hP p hp).2⟩
    have hcon : ContinuousOn G (Set.Icc (-R) R ×ℂ Set.Icc t₁ t₂ \ (P : Set ℂ)) := by
      refine hc.mono fun z hz => ⟨?_, hz.2⟩
      have hzi := Complex.mem_reProdIm.mp hz.1
      exact ⟨hzi.2.1, hzi.2.2⟩
    have hdiff : DifferentiableOn ℂ G (Set.Ioo (-R) R ×ℂ Set.Ioo t₁ t₂ \ (P : Set ℂ)) := by
      refine hd.mono fun z hz => ⟨?_, hz.2⟩
      have hzi := Complex.mem_reProdIm.mp hz.1
      exact ⟨hzi.2.1, hzi.2.2⟩
    have hrect := TauCeti.Contour.rectangle_boundary_integral_eq_residues (f := G)
      (σ₁ := -R) (σ₂ := R) (t₁ := t₁) (t₂ := t₂) (by linarith) ht hPin hcon hdiff hmer
    exact hrect
  have hΦ : (fun R : ℝ => (∫ x : ℝ in -R..R, G ((x : ℂ) + (t₁ : ℂ) * I)) -
      (∫ x : ℝ in -R..R, G ((x : ℂ) + (t₂ : ℂ) * I)) +
      (I * ∫ y : ℝ in t₁..t₂, G (((R : ℝ) : ℂ) + (y : ℂ) * I)) -
      I * (∫ y : ℝ in t₁..t₂, G ((((-R : ℝ)) : ℂ) + (y : ℂ) * I))) =ᶠ[atTop]
      fun _ => 2 * π * I * ∑ p ∈ P, TauCeti.Contour.residue G p := by
    filter_upwards [eventually_ge_atTop (max R₁ (max R₀ 0))] with R hR
    exact hT R hR
  have hVp' : Tendsto (fun R : ℝ => I * ∫ y : ℝ in t₁..t₂, G (((R : ℝ) : ℂ) + (y : ℂ) * I))
      atTop (𝓝 (I * 0)) := tendsto_const_nhds.mul hVp
  have hVm' : Tendsto (fun R : ℝ => I * ∫ y : ℝ in t₁..t₂, G ((((-R : ℝ)) : ℂ) + (y : ℂ) * I))
      atTop (𝓝 (I * 0)) := tendsto_const_nhds.mul hVm
  have hlim := ((hH₁.sub hH₂).add hVp').sub hVm'
  have hc := Tendsto.congr' hΦ hlim
  have hL := tendsto_nhds_unique tendsto_const_nhds hc
  rw [hL]
  simp

/-- The Fourier kernel times a strip-decaying function keeps the strip decay
(with a new constant). -/
private lemma decay_of_kernel {f : ℂ → ℂ} {a' ξ : ℝ}
    (h : ∃ C b R : ℝ, 1 < b ∧ ∀ z : ℂ, |z.im| ≤ a' → R ≤ |z.re| → ‖f z‖ ≤ C * (1 + |z.re|) ^ (-b)) :
    ∃ C b R : ℝ, 1 < b ∧ ∀ z : ℂ, |z.im| ≤ a' → R ≤ |z.re| →
      ‖exp (-2 * π * I * z * ξ) * f z‖ ≤ C * (1 + |z.re|) ^ (-b) := by
  obtain ⟨C, b, R, hb, hf⟩ := h
  refine ⟨Real.exp (2 * π * a' * |ξ|) * C, b, R, hb, fun z hz hR => ?_⟩
  rw [norm_mul]
  calc ‖exp (-2 * π * I * z * ξ)‖ * ‖f z‖
      ≤ Real.exp (2 * π * a' * |ξ|) * (C * (1 + |z.re|) ^ (-b)) :=
        mul_le_mul (norm_fourierKernel_le hz) (hf z hz hR) (norm_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp (2 * π * a' * |ξ|) * C * (1 + |z.re|) ^ (-b) := by ring

/-- The line integral of the Fourier kernel times `f` on `Im = σ` is bounded by the
`L¹` norm of `f` on that line, weighted by the kernel's modulus `exp (2π σ ξ)`. -/
private lemma norm_integral_fourierKernel_le (f : ℂ → ℂ) (σ ξ : ℝ) :
    ‖∫ x : ℝ, exp (-2 * π * I * ((x : ℂ) + (σ : ℂ) * I) * ξ) * f ((x : ℂ) + (σ : ℂ) * I)‖ ≤
      Real.exp (2 * π * σ * ξ) * ∫ x : ℝ, ‖f ((x : ℂ) + (σ : ℂ) * I)‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  rw [← integral_const_mul]
  congr 1
  funext x
  have hre : (-2 * π * I * ((x : ℂ) + (σ : ℂ) * I) * ξ).re = 2 * π * σ * ξ := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [norm_mul, Complex.norm_exp, hre]

/-- **No-pole shift.** For `f` holomorphic on the strip `|Im z| < a` and strip-decaying, the
Fourier integral `∫ exp(-2π i t ξ) f(t) dt` equals its shifted version on `Im = σ`, `|σ| < a`. -/
private lemma shift_no_poles {f : ℂ → ℂ} {a : ℝ} (hf : DifferentiableOn ℂ f (strip a))
    (hdec : ∀ a' < a, ∃ C b R : ℝ, 1 < b ∧ ∀ z : ℂ, |z.im| ≤ a' → R ≤ |z.re| →
      ‖f z‖ ≤ C * (1 + |z.re|) ^ (-b))
    {σ : ℝ} (hσ : |σ| < a) (ξ : ℝ) :
    ∫ x : ℝ, exp (-2 * π * I * (x : ℂ) * ξ) * f (x : ℂ) =
      ∫ x : ℝ, exp (-2 * π * I * ((x : ℂ) + (σ : ℂ) * I) * ξ) * f ((x : ℂ) + (σ : ℂ) * I) := by
  set G : ℂ → ℂ := fun z => exp (-2 * π * I * z * ξ) * f z with hG
  have hGd : DifferentiableOn ℂ G (strip a) := by
    refine DifferentiableOn.mul ?_ hf
    fun_prop
  have key : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → |t₁| < a → |t₂| < a →
      (∫ x : ℝ, G ((x : ℂ) + (t₁ : ℂ) * I)) = ∫ x : ℝ, G ((x : ℂ) + (t₂ : ℂ) * I) := by
    intro t₁ t₂ ht h₁ h₂
    have hmaxa : max |t₁| |t₂| < a := max_lt h₁ h₂
    have hsub : ∀ y : ℝ, t₁ ≤ y → y ≤ t₂ → |y| < a := fun y h1 h2 =>
      lt_of_le_of_lt (abs_le.mpr ⟨by linarith [neg_abs_le t₁, le_max_left |t₁| |t₂|],
        by linarith [le_abs_self t₂, le_max_right |t₁| |t₂|]⟩) hmaxa
    have hS : ({z : ℂ | t₁ ≤ z.im ∧ z.im ≤ t₂} \ ((∅ : Finset ℂ) : Set ℂ)) ⊆ strip a := by
      intro z hz
      exact hsub z.im hz.1.1 hz.1.2
    have hS' : ({z : ℂ | t₁ < z.im ∧ z.im < t₂} \ ((∅ : Finset ℂ) : Set ℂ)) ⊆ strip a := by
      intro z hz
      exact hsub z.im hz.1.1.le hz.1.2.le
    have hsh := shift_identity (G := G) (P := ∅) ht (fun p hp => absurd hp (Finset.notMem_empty p))
      (hGd.mono hS).continuousOn (hGd.mono hS')
      (fun p hp => absurd hp (Finset.notMem_empty p))
      (decay_of_kernel (hdec _ hmaxa))
    simp only [Finset.sum_empty, mul_zero, sub_eq_zero] at hsh
    exact hsh
  have h0 : ∫ x : ℝ, G ((x : ℂ) + ((0 : ℝ) : ℂ) * I) =
      ∫ x : ℝ, exp (-2 * π * I * (x : ℂ) * ξ) * f (x : ℂ) := by
    simp only [hG, ofReal_zero, zero_mul, add_zero]
  rw [← h0]
  rcases le_total 0 σ with hσ0 | hσ0
  · have h1 : |(0 : ℝ)| < a := by
      rw [abs_zero]; exact lt_of_le_of_lt (abs_nonneg σ) hσ
    exact key 0 σ hσ0 h1 hσ
  · have h1 : |(0 : ℝ)| < a := by
      rw [abs_zero]; exact lt_of_le_of_lt (abs_nonneg σ) hσ
    exact (key σ 0 hσ0 hσ h1).symm

/-- Residue of the Fourier kernel times a simple pole `f z = g z / (z - p)`. -/
private lemma meromorphic_residue_kernel {f : ℂ → ℂ} {p r : ℂ} (ξ : ℝ) {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g p) (hgp : g p = r) (hfg : ∀ᶠ z in 𝓝[≠] p, f z = g z / (z - p)) :
    MeromorphicAt (fun z => exp (-2 * π * I * z * ξ) * f z) p ∧
      TauCeti.Contour.residue (fun z => exp (-2 * π * I * z * ξ) * f z) p =
        exp (-2 * π * I * p * ξ) * r := by
  set H : ℂ → ℂ := fun z => exp (-2 * π * I * z * ξ) * g z with hH
  have hHa : AnalyticAt ℂ H p := by
    refine AnalyticAt.mul ?_ hg
    fun_prop
  have hfH : ∀ᶠ z in 𝓝[≠] p, exp (-2 * π * I * z * ξ) * f z = (z - p) ^ (-1 : ℤ) • H z := by
    filter_upwards [hfg, self_mem_nhdsWithin] with z hz hzp
    have hzp' : z - p ≠ 0 := sub_ne_zero.mpr hzp
    simp only [hH, hz, zpow_neg_one, smul_eq_mul]
    field_simp
  refine ⟨MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mpr ⟨-1, H, hHa, hfH⟩, ?_⟩
  have hres := TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (f := fun z =>
    exp (-2 * π * I * z * ξ) * f z) (g := H) (z₀ := p) (n := -1) le_rfl hHa hfH
  rw [hres]
  simp [hH, hgp]

/-- **Shift across simple poles.** Shifting the Fourier integral from `Im = t₁` to `Im = t₂`
picks up `2πi r_p e^{-2πipξ}` for each simple pole `p` strictly between the two lines. -/
private lemma shift_poles {f : ℂ → ℂ} {a : ℝ} {P : Finset ℂ} {r : ℂ → ℂ} {ξ t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) (hf : DifferentiableOn ℂ f (strip a \ (P : Set ℂ)))
    (hpole : ∀ p ∈ P, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ g p = r p ∧
      ∀ᶠ z in 𝓝[≠] p, f z = g z / (z - p))
    (hdec : ∀ a' < a, ∃ C b R : ℝ, 1 < b ∧ ∀ z : ℂ, |z.im| ≤ a' → R ≤ |z.re| →
      ‖f z‖ ≤ C * (1 + |z.re|) ^ (-b))
    (ha₁ : |t₁| < a) (ha₂ : |t₂| < a) (hPt : ∀ p ∈ P, p.im ≠ t₁ ∧ p.im ≠ t₂) :
    (∫ x : ℝ, exp (-2 * π * I * ((x : ℂ) + (t₁ : ℂ) * I) * ξ) * f ((x : ℂ) + (t₁ : ℂ) * I)) -
      (∫ x : ℝ, exp (-2 * π * I * ((x : ℂ) + (t₂ : ℂ) * I) * ξ) * f ((x : ℂ) + (t₂ : ℂ) * I)) =
      2 * π * I * ∑ p ∈ P.filter (fun p => t₁ < p.im ∧ p.im < t₂),
        exp (-2 * π * I * p * ξ) * r p := by
  set G : ℂ → ℂ := fun z => exp (-2 * π * I * z * ξ) * f z with hG
  have hGd : DifferentiableOn ℂ G (strip a \ (P : Set ℂ)) := by
    refine DifferentiableOn.mul ?_ hf
    fun_prop
  have hmax : max |t₁| |t₂| < a := max_lt ha₁ ha₂
  have hsub : ∀ y : ℝ, t₁ ≤ y → y ≤ t₂ → |y| < a := fun y h1 h2 =>
    lt_of_le_of_lt (abs_le.mpr ⟨by linarith [neg_abs_le t₁, le_max_left |t₁| |t₂|],
      by linarith [le_abs_self t₂, le_max_right |t₁| |t₂|]⟩) hmax
  set Q := P.filter (fun p => t₁ < p.im ∧ p.im < t₂) with hQ
  -- a pole of `P` in the closed band, not on its boundary, lies in `Q`
  have hPQ : ∀ z : ℂ, z ∈ (P : Set ℂ) → t₁ ≤ z.im → z.im ≤ t₂ → z ∈ (Q : Set ℂ) := by
    intro z hz h1 h2
    have hz' : z ∈ P := Finset.mem_coe.mp hz
    have hne := hPt z hz'
    rw [Finset.mem_coe, hQ, Finset.mem_filter]
    exact ⟨hz', lt_of_le_of_ne h1 (Ne.symm hne.1), lt_of_le_of_ne h2 hne.2⟩
  have hS : ({z : ℂ | t₁ ≤ z.im ∧ z.im ≤ t₂} \ (Q : Set ℂ)) ⊆ strip a \ (P : Set ℂ) := by
    intro z hz
    refine ⟨show |z.im| < a from hsub z.im hz.1.1 hz.1.2, fun hzP => hz.2 ?_⟩
    exact hPQ z hzP hz.1.1 hz.1.2
  have hS' : ({z : ℂ | t₁ < z.im ∧ z.im < t₂} \ (Q : Set ℂ)) ⊆ strip a \ (P : Set ℂ) := by
    intro z hz
    refine ⟨show |z.im| < a from hsub z.im hz.1.1.le hz.1.2.le, fun hzP => hz.2 ?_⟩
    exact hPQ z hzP hz.1.1.le hz.1.2.le
  have hmer : ∀ p ∈ Q, MeromorphicAt G p := by
    intro p hp
    obtain ⟨g, hg, hgp, hfg⟩ := hpole p (Finset.mem_filter.mp hp).1
    exact (meromorphic_residue_kernel ξ hg hgp hfg).1
  have hsh := shift_identity (G := G) (P := Q) ht
    (fun p hp => (Finset.mem_filter.mp hp).2) (hGd.mono hS).continuousOn (hGd.mono hS')
    hmer (decay_of_kernel (hdec _ hmax))
  rw [show (∑ p ∈ Q, TauCeti.Contour.residue (fun z => exp (-2 * π * I * z * ξ) * f z) p) =
      ∑ p ∈ Q, exp (-2 * π * I * p * ξ) * r p from Finset.sum_congr rfl fun p hp => by
        obtain ⟨g, hg, hgp, hfg⟩ := hpole p (Finset.mem_filter.mp hp).1
        exact (meromorphic_residue_kernel ξ hg hgp hfg).2] at hsh
  exact hsh

/-- **T4a with the lower bound `-a < s`.** This is the statement of
`fourierOnReal_eq_integral_shift_sub_residues` with the extra hypothesis `-a < s`; without it the
statement is false (see the report on that theorem). -/
private lemma fourierOnReal_shift_sub_residues_of_gt {f : ℂ → ℂ} {a : ℝ} {P : Finset ℂ}
    {r : ℂ → ℂ} (hP : ∀ p ∈ P, p.im ≠ 0 ∧ |p.im| < a)
    (hf : DifferentiableOn ℂ f (strip a \ (P : Set ℂ)))
    (hpole : ∀ p ∈ P, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ g p = r p ∧
      ∀ᶠ z in 𝓝[≠] p, f z = g z / (z - p))
    (hdec : ∀ a' < a, ∃ C b R : ℝ, 1 < b ∧ ∀ z : ℂ, |z.im| ≤ a' → R ≤ |z.re| →
      ‖f z‖ ≤ C * (1 + |z.re|) ^ (-b))
    {s : ℝ} (hs : s < a) (hs' : -a < s) (hsP : ∀ p ∈ P, |p.im| < s) {ξ : ℝ} :
    fourierOnReal f ξ =
      (∫ t : ℝ, exp (-2 * π * I * (t - s * I) * ξ) * f (t - s * I)) -
        ∑ p ∈ P with p.im < 0, 2 * π * I * r p * exp (-2 * π * I * p * ξ) := by
  rcases le_or_gt 0 s with hs0 | hs0
  · have hmaxs : |-s| < a := by rw [abs_neg, abs_of_nonneg hs0]; exact hs
    have ha0 : |(0 : ℝ)| < a := by rw [abs_zero]; linarith
    have hPt : ∀ p ∈ P, p.im ≠ -s ∧ p.im ≠ 0 := fun p hp =>
      ⟨fun h => by
        have h1 := hsP p hp
        rw [h, abs_neg, abs_of_nonneg hs0] at h1
        exact lt_irrefl _ h1, (hP p hp).1⟩
    have hsh := shift_poles (f := f) (P := P) (r := r) (ξ := ξ) (t₁ := -s) (t₂ := 0)
      (by linarith) hf hpole hdec hmaxs ha0 hPt
    have hfilt : P.filter (fun p => -s < p.im ∧ p.im < 0) = P.filter (fun p => p.im < 0) :=
      Finset.filter_congr fun p hp => ⟨fun h => h.2, fun h => ⟨(abs_lt.mp (hsP p hp)).1, h⟩⟩
    rw [hfilt] at hsh
    have hsum : 2 * π * I * ∑ p ∈ P.filter (fun p => p.im < 0),
        exp (-2 * π * I * p * ξ) * r p =
        ∑ p ∈ P with p.im < 0, 2 * π * I * r p * exp (-2 * π * I * p * ξ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    have hA : (∫ x : ℝ, exp (-2 * π * I * (((x : ℂ) + ((-s : ℝ) : ℂ) * I)) * ξ) *
        f ((x : ℂ) + ((-s : ℝ) : ℂ) * I)) =
        ∫ t : ℝ, exp (-2 * π * I * (t - s * I) * ξ) * f (t - s * I) := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only
      rw [show (t : ℂ) + ((-s : ℝ) : ℂ) * I = (t : ℂ) - (s : ℂ) * I by push_cast; ring]
    have hB : fourierOnReal f ξ = ∫ x : ℝ, exp (-2 * π * I * ((x : ℂ) + ((0 : ℝ) : ℂ) * I) * ξ) *
        f ((x : ℂ) + ((0 : ℝ) : ℂ) * I) := by
      unfold fourierOnReal
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only [ofReal_zero, zero_mul, add_zero]
    linear_combination hB + hA - hsh - hsum
  · have hPe : P = ∅ := by
      ext p
      simp only [Finset.notMem_empty, iff_false]
      intro hp
      have h1 := hsP p hp
      have h2 := abs_nonneg p.im
      linarith
    subst hPe
    have hσ : |-s| < a := by rw [abs_neg, abs_of_neg hs0]; linarith
    have hB := shift_no_poles (f := f) (by simpa using hf) hdec hσ ξ
    have hA : (∫ x : ℝ, exp (-2 * π * I * (((x : ℂ) + ((-s : ℝ) : ℂ) * I)) * ξ) *
        f ((x : ℂ) + ((-s : ℝ) : ℂ) * I)) =
        ∫ t : ℝ, exp (-2 * π * I * (t - s * I) * ξ) * f (t - s * I) := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only
      rw [show (t : ℂ) + ((-s : ℝ) : ℂ) * I = (t : ℂ) - (s : ℂ) * I by push_cast; ring]
    have hF : fourierOnReal f ξ = ∫ x : ℝ, exp (-2 * π * I * (x : ℂ) * ξ) * f (x : ℂ) := rfl
    simp only [Finset.filter_empty, Finset.sum_empty, sub_zero]
    linear_combination hF + hB + hA

/-- Rescaling the argument by a nonzero constant preserves the `cocompact` power-law bound. -/
private lemma isBigO_mul_const_rpow (c : ℝ) (b : ℝ) :
    (fun t : ℝ => |t * c| ^ (-b)) =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-b)) := by
  refine Asymptotics.IsBigO.of_bound (|c| ^ (-b)) (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_mul,
    Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  exact le_of_eq (mul_comm _ _)

/-- Exponential decay in `|ξ|` is dominated by any power law at `cocompact`. -/
private lemma isBigO_exp_neg_abs {k b : ℝ} (hk : 0 < k) :
    (fun ξ : ℝ => Real.exp (-k * |ξ|)) =O[cocompact ℝ] (fun ξ : ℝ => |ξ| ^ (-b)) := by
  have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero b k hk
  have hev : ∀ᶠ x in atTop, x ^ b * Real.exp (-k * x) < 1 := (tendsto_order.1 hlim).2 1 one_pos
  obtain ⟨M0, hM0⟩ := eventually_atTop.mp hev
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [(isCompact_Icc (a := -(max M0 1)) (b := max M0 1)).compl_mem_cocompact]
    with ξ hξ
  have hlt : max M0 1 < |ξ| := by
    by_contra hcon
    push Not at hcon
    exact hξ ⟨by linarith [neg_abs_le ξ], by linarith [le_abs_self ξ]⟩
  have hpos : 0 < |ξ| := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hlt.le)
  have h1 := hM0 |ξ| (le_trans (le_max_left _ _) hlt.le)
  have hxb : 0 < |ξ| ^ b := Real.rpow_pos_of_pos hpos b
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
    one_mul, Real.rpow_neg hpos.le, ← one_div, le_div_iff₀ hxb]
  rw [mul_comm]
  exact h1.le

/-- The bi-infinite sum of `exp (-k |m|)` over `m : ℤ` is summable. -/
private lemma summable_exp_abs_int {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ => Real.exp (-c * |(k : ℝ)|)) := by
  have hq0 : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hq1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeo : Summable (fun n : ℕ => Real.exp (-c) ^ n) := summable_geometric_of_lt_one hq0 hq1
  have hpow : ∀ n : ℕ, Real.exp (-c * n) = Real.exp (-c) ^ n := fun n => by
    rw [← Real.exp_natCast_mul]; ring_nf
  have hA : Summable (fun n : ℕ => Real.exp (-c * |((n : ℤ) : ℝ)|)) := by
    refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => le_of_eq ?_) hgeo
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), hpow]
  have hB : Summable (fun n : ℕ => Real.exp (-c * |(((-((n : ℤ) + 1)) : ℤ) : ℝ)|)) := by
    refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => le_of_eq ?_)
      (hgeo.mul_left (Real.exp (-c)))
    have habs : |(((-((n : ℤ) + 1)) : ℤ) : ℝ)| = (n : ℝ) + 1 := by
      push_cast
      rw [abs_neg, abs_of_nonneg (by positivity)]
    rw [habs, show -c * ((n : ℝ) + 1) = -c + -c * n by ring, Real.exp_add, hpow]
  exact (HasSum.of_nat_of_neg_add_one hA.hasSum hB.hasSum).summable

/-- The sum of `M exp (-c |k|)` over the nonzero integers `k`, in closed form. -/
private lemma tsum_exp_abs_int_ne_zero (M : ℝ) {c : ℝ} (hc : 0 < c) :
    ∑' k : ℤ, (if k = 0 then (0 : ℝ) else M * Real.exp (-c * |(k : ℝ)|)) =
      2 * M / (Real.exp c - 1) := by
  set q := Real.exp (-c) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by rw [hq]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hpow : ∀ n : ℕ, Real.exp (-c * n) = q ^ n := fun n => by
    rw [hq, ← Real.exp_natCast_mul]; ring_nf
  set v : ℤ → ℝ := fun k => if k = 0 then (0 : ℝ) else M * Real.exp (-c * |(k : ℝ)|) with hv
  have hvn : ∀ n : ℕ, v (n : ℤ) = if n = 0 then (0 : ℝ) else M * q ^ n := by
    intro n
    by_cases hn : n = 0
    · simp [hv, hn]
    · have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn
      simp only [hv, hn, ite_false, hn', Int.cast_natCast,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      rw [hpow]
  have hvm : ∀ n : ℕ, v (-((n : ℤ) + 1)) = M * q ^ (n + 1) := by
    intro n
    have hne : -((n : ℤ) + 1) ≠ 0 := by omega
    have habs : |(((-((n : ℤ) + 1)) : ℤ) : ℝ)| = (n : ℝ) + 1 := by
      push_cast
      rw [abs_neg, abs_of_nonneg (by positivity)]
    simp only [hv, hne, ite_false, habs]
    rw [show -c * ((n : ℝ) + 1) = -c + -c * n by ring, Real.exp_add, hpow, ← hq]
    ring
  have hA : Summable (fun n : ℕ => v n) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => |M| * q ^ n)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left |M|) fun n => ?_
    rw [hvn n]
    split_ifs with hn
    · simp only [norm_zero]
      exact mul_nonneg (abs_nonneg M) (pow_nonneg hq0 n)
    · rw [norm_mul, norm_pow, Real.norm_of_nonneg hq0, Real.norm_eq_abs]
  have hB : Summable (fun n : ℕ => v (-((n : ℤ) + 1))) := by
    simp only [hvm]
    have : (fun n : ℕ => M * q ^ (n + 1)) = fun n : ℕ => (M * q) * q ^ n := by
      funext n; ring
    rw [this]
    exact (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hA' : ∑' n : ℕ, v n = M * q * (1 - q)⁻¹ := by
    rw [hA.tsum_eq_zero_add]
    have h0 : v ((0 : ℕ) : ℤ) = 0 := by simp [hv]
    rw [h0, zero_add]
    have : ∀ n : ℕ, v ((n + 1 : ℕ) : ℤ) = M * q * q ^ n := fun n => by
      rw [hvn (n + 1), if_neg (Nat.succ_ne_zero n), pow_succ]; ring
    simp only [this]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  have hB' : ∑' n : ℕ, v (-((n : ℤ) + 1)) = M * q * (1 - q)⁻¹ := by
    have : ∀ n : ℕ, v (-((n : ℤ) + 1)) = M * q * q ^ n := fun n => by
      rw [hvm n, pow_succ]; ring
    simp only [this]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  rw [tsum_of_nat_of_neg_add_one hA hB, hA', hB']
  have he : 1 < Real.exp c := Real.one_lt_exp_iff.mpr hc
  have hE0 : Real.exp c ≠ 0 := (Real.exp_pos c).ne'
  have hE1 : Real.exp c - 1 ≠ 0 := by linarith
  have hq' : q = (Real.exp c)⁻¹ := by rw [hq, Real.exp_neg]
  have hq'' : 1 - q ≠ 0 := by linarith
  rw [hq']
  field_simp
  ring

/-! ### Step T1: Poisson summation for the trapezoid sum -/

/-- **T1.** Poisson summation: `h ∑ f(n h) = ∑_k f̂(k / h)`, assuming polynomial decay of `f`
and of `f̂` on `ℝ`. -/
theorem trapezoidSum_eq_tsum_fourierOnReal {f : ℂ → ℂ} {h : ℝ} (hh : 0 < h)
    (hc : Continuous fun t : ℝ => f t) {b : ℝ} (hb : 1 < b)
    (hf : (fun t : ℝ => f t) =O[cocompact ℝ] (|·| ^ (-b)))
    (hFf : (fourierOnReal f) =O[cocompact ℝ] (|·| ^ (-b))) :
    trapezoidSum f h = ∑' k : ℤ, fourierOnReal f (k / h) := by
  have hgc : Continuous fun t : ℝ => f (((t * h : ℝ)) : ℂ) :=
    hc.comp (continuous_id.mul continuous_const)
  have hgO : (fun t : ℝ => f (((t * h : ℝ)) : ℂ)) =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-b)) :=
    (hf.comp_tendsto (tendsto_cocompact_mul_right₀ hh.ne')).trans
      (isBigO_mul_const_rpow h b)
  -- Fourier transform of the rescaled function, in terms of `fourierOnReal`
  have hFg : ∀ w : ℝ, FourierTransform.fourier (fun t : ℝ => f (((t * h : ℝ)) : ℂ)) w =
      ((h⁻¹ : ℝ) : ℂ) * fourierOnReal f (w / h) := by
    intro w
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hcomp : (fun v : ℝ => cexp (↑(-2 * π * v * w) * I) • f (((v * h : ℝ)) : ℂ)) =
        (fun v : ℝ => (fun y : ℝ => cexp (↑(-2 * π * (y / h) * w) * I) • f (y : ℂ)) (v * h)) := by
      funext v
      simp only [mul_div_cancel_right₀ v hh.ne']
    have key := MeasureTheory.Measure.integral_comp_mul_right
      (fun y : ℝ => cexp (↑(-2 * π * (y / h) * w) * I) • f (y : ℂ)) h
    rw [hcomp, key, abs_of_pos (inv_pos.mpr hh), Complex.real_smul]
    unfold fourierOnReal
    refine congrArg (fun z : ℂ => ((h⁻¹ : ℝ) : ℂ) * z) ?_
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have e : ((-2 * π * (y / h) * w : ℝ) : ℂ) * I =
        -2 * π * I * (y : ℂ) * ((w / h : ℝ) : ℂ) := by
      push_cast
      ring
    simp only [smul_eq_mul]
    rw [e]
  have hFgO : (fun w : ℝ => FourierTransform.fourier
      (fun t : ℝ => f (((t * h : ℝ)) : ℂ)) w) =O[cocompact ℝ]
      (fun t : ℝ => |t| ^ (-b)) := by
    have hA : (fun w : ℝ => fourierOnReal f (w / h)) =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-b)) := by
      have h3 : (fun w : ℝ => fourierOnReal f (w / h)) =
          (fourierOnReal f) ∘ (fun w : ℝ => w * h⁻¹) := by
        funext w
        simp [div_eq_mul_inv]
      rw [h3]
      exact (hFf.comp_tendsto (tendsto_cocompact_mul_right₀ (inv_ne_zero hh.ne'))).trans
        (isBigO_mul_const_rpow h⁻¹ b)
    have h4 : (fun w : ℝ => FourierTransform.fourier (fun t : ℝ => f (((t * h : ℝ)) : ℂ)) w) =
        fun w : ℝ => ((h⁻¹ : ℝ) : ℂ) * fourierOnReal f (w / h) := funext hFg
    rw [h4]
    exact hA.const_mul_left _
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay hgc hb hgO hFgO 0
  have hfour0 : ∀ n : ℤ, (fourier n : UnitAddCircle → ℂ) ((0 : ℝ) : UnitAddCircle) = 1 := by
    intro n
    simp
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hcoef : (h : ℂ) * ((h⁻¹ : ℝ) : ℂ) = 1 := by
    push_cast
    field_simp
  unfold trapezoidSum
  calc h * ∑' n : ℤ, f (((n : ℝ) * h : ℝ) : ℂ)
      = h * ∑' n : ℤ, (fun t : ℝ => f (((t * h : ℝ)) : ℂ)) ((0 : ℝ) + (n : ℝ)) := by
        simp
    _ = h * ∑' n : ℤ, FourierTransform.fourier (fun t : ℝ => f (((t * h : ℝ)) : ℂ)) (n : ℝ) *
          (fourier n : UnitAddCircle → ℂ) ((0 : ℝ) : UnitAddCircle) := by
        rw [hP]
    _ = h * ∑' n : ℤ, ((h⁻¹ : ℝ) : ℂ) * fourierOnReal f ((n : ℝ) / h) := by
        congr 1
        refine tsum_congr fun n => ?_
        rw [hfour0 n, mul_one, hFg]
    _ = ∑' n : ℤ, fourierOnReal f ((n : ℝ) / h) := by
        rw [tsum_mul_left, ← mul_assoc, hcoef, one_mul]

/-! ### Step T2: Cauchy shift of the Fourier integral -/

/-- **T2a.** Shifting the Fourier integral to the line `Im t = s` inside the strip:
`f̂(ξ) = ∫ exp (-2π i (t + i s) ξ) f(t + i s) dt`. -/
theorem fourierOnReal_eq_integral_shift {f : ℂ → ℂ} {a : ℝ}
    (hf : DifferentiableOn ℂ f (strip a)) (hdec : StripDecay f a) {s : ℝ} (hs : |s| < a)
    (ξ : ℝ) :
    fourierOnReal f ξ = ∫ t : ℝ, exp (-2 * π * I * (t + s * I) * ξ) * f (t + s * I) := by
  unfold fourierOnReal
  exact shift_no_poles hf (fun a' ha' => weak_decay_of_stripDecay hdec ha') hs ξ

/-- **T2b.** Exponential decay of the Fourier transform of a strip-analytic function. -/
theorem norm_fourierOnReal_le {f : ℂ → ℂ} {a M : ℝ} (hf : DifferentiableOn ℂ f (strip a))
    (hdec : StripDecay f a) (hM : ∀ s : ℝ, |s| < a → ∫ t : ℝ, ‖f (t + s * I)‖ ≤ M)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s < a) (ξ : ℝ) :
    ‖fourierOnReal f ξ‖ ≤ M * Real.exp (-2 * π * s * |ξ|) := by
  have hdec' : ∀ a' < a, ∃ C b R : ℝ, 1 < b ∧ ∀ z : ℂ, |z.im| ≤ a' → R ≤ |z.re| →
      ‖f z‖ ≤ C * (1 + |z.re|) ^ (-b) := fun a' ha' => weak_decay_of_stripDecay hdec ha'
  rcases le_total 0 ξ with hξ | hξ
  · have hσ : |-s| < a := by rw [abs_neg, abs_of_nonneg hs0]; exact hs
    have h1 := hM (-s) hσ
    have h2 : Real.exp (2 * π * (-s) * ξ) = Real.exp (-2 * π * s * |ξ|) := by
      rw [abs_of_nonneg hξ]; congr 1; ring
    unfold fourierOnReal
    rw [shift_no_poles hf hdec' hσ ξ]
    refine (norm_integral_fourierKernel_le f (-s) ξ).trans ?_
    rw [h2, mul_comm M]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
  · have hσ : |s| < a := by rw [abs_of_nonneg hs0]; exact hs
    have h1 := hM s hσ
    have h2 : Real.exp (2 * π * s * ξ) = Real.exp (-2 * π * s * |ξ|) := by
      rw [abs_of_nonpos hξ]; congr 1; ring
    unfold fourierOnReal
    rw [shift_no_poles hf hdec' hσ ξ]
    refine (norm_integral_fourierKernel_le f s ξ).trans ?_
    rw [h2, mul_comm M]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)

/-- The trapezoid error bound for a single width `0 < s < a`. -/
private lemma norm_trapezoidSum_sub_integral_of_pos {f : ℂ → ℂ} {a M h s : ℝ} (ha : 0 < a)
    (hh : 0 < h) (hf : DifferentiableOn ℂ f (strip a)) (hdec : StripDecay f a)
    (hM : ∀ s : ℝ, |s| < a → ∫ t : ℝ, ‖f (t + s * I)‖ ≤ M) (hs0 : 0 < s) (hs : s < a) :
    ‖trapezoidSum f h - ∫ t : ℝ, f t‖ ≤ 2 * M / (Real.exp (2 * π * s / h) - 1) := by
  obtain ⟨C0, b, hb, hC0⟩ := hdec 0 ha
  have hfO : (fun t : ℝ => f t) =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-b)) :=
    isBigO_of_weak_decay (C := C0) (R := 0) (by linarith) fun t _ => by
      simpa using hC0 (t : ℂ) (by simp)
  have hc : Continuous fun t : ℝ => f t := by
    refine hf.continuousOn.comp_continuous (by fun_prop : Continuous fun t : ℝ => (t : ℂ))
      fun t => ?_
    show |((t : ℂ)).im| < a
    simp [ha]
  -- the Fourier transform decays like every power, since it decays exponentially
  have hFO : fourierOnReal f =O[cocompact ℝ] (fun ξ : ℝ => |ξ| ^ (-b)) := by
    have h1 : fourierOnReal f =O[cocompact ℝ]
        (fun ξ : ℝ => Real.exp (-(2 * π * (a / 2)) * |ξ|)) := by
      refine Asymptotics.IsBigO.of_bound M (Filter.Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      have hb2 := norm_fourierOnReal_le hf hdec hM (s := a / 2) (by linarith) (by linarith) ξ
      rw [show -(2 * π * (a / 2)) * |ξ| = -2 * π * (a / 2) * |ξ| by ring]
      exact hb2.trans (le_of_eq (by ring))
    exact h1.trans (isBigO_exp_neg_abs (by positivity))
  have hP := trapezoidSum_eq_tsum_fourierOnReal hh hc hb hfO hFO
  set c : ℝ := 2 * π * s / h with hcdef
  have hc0 : 0 < c := by positivity
  have hu : ∀ k : ℤ, ‖fourierOnReal f ((k : ℝ) / h)‖ ≤ M * Real.exp (-c * |(k : ℝ)|) := by
    intro k
    have hb2 := norm_fourierOnReal_le hf hdec hM (s := s) hs0.le hs ((k : ℝ) / h)
    have e : -2 * π * s * |(k : ℝ) / h| = -c * |(k : ℝ)| := by
      rw [abs_div, abs_of_pos hh, hcdef]
      field_simp
    rw [e] at hb2
    exact hb2
  have hsumg : Summable (fun k : ℤ => M * Real.exp (-c * |(k : ℝ)|)) :=
    (summable_exp_abs_int hc0).mul_left M
  have hsu : Summable (fun k : ℤ => fourierOnReal f ((k : ℝ) / h)) :=
    Summable.of_norm_bounded hsumg hu
  have hsplit := hsu.tsum_eq_add_tsum_ite 0
  have hu0 : fourierOnReal f (((0 : ℤ) : ℝ) / h) = ∫ t : ℝ, f t := by
    simp [fourierOnReal]
  have key : trapezoidSum f h - ∫ t : ℝ, f t =
      ∑' n : ℤ, (if n = 0 then (0 : ℂ) else fourierOnReal f ((n : ℝ) / h)) := by
    rw [hP, hsplit, hu0]
    ring
  have hvpt : ∀ n : ℤ, ‖(if n = 0 then (0 : ℂ) else fourierOnReal f ((n : ℝ) / h))‖ ≤
      (if n = 0 then (0 : ℝ) else M * Real.exp (-c * |(n : ℝ)|)) := by
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ite_false]
      exact hu n
  have hvsum : Summable (fun n : ℤ => (if n = 0 then (0 : ℝ) else M * Real.exp (-c * |(n : ℝ)|))) :=
    Summable.of_norm_bounded (g := fun n : ℤ => |M| * Real.exp (-c * |(n : ℝ)|))
      ((summable_exp_abs_int hc0).mul_left |M|) fun n => by
        by_cases hn : n = 0
        · simp [hn]
        · simp only [hn, ite_false, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact le_of_eq rfl
  have hnsum : Summable (fun n : ℤ =>
      ‖(if n = 0 then (0 : ℂ) else fourierOnReal f ((n : ℝ) / h))‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hvpt hvsum
  rw [key]
  calc ‖∑' n : ℤ, (if n = 0 then (0 : ℂ) else fourierOnReal f ((n : ℝ) / h))‖
      ≤ ∑' n : ℤ, ‖(if n = 0 then (0 : ℂ) else fourierOnReal f ((n : ℝ) / h))‖ :=
        norm_tsum_le_tsum_norm hnsum
    _ ≤ ∑' n : ℤ, (if n = 0 then (0 : ℝ) else M * Real.exp (-c * |(n : ℝ)|)) :=
        Summable.tsum_le_tsum hvpt hnsum hvsum
    _ = 2 * M / (Real.exp c - 1) := tsum_exp_abs_int_ne_zero M hc0

/-! ### Step T3: the error bound -/

/-- **Exponential convergence of the trapezoid rule** (Trefethen–Weideman, Thm 5.1). -/
theorem norm_trapezoidSum_sub_integral_le {f : ℂ → ℂ} {a M h : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hf : DifferentiableOn ℂ f (strip a)) (hdec : StripDecay f a)
    (hM : ∀ s : ℝ, |s| < a → ∫ t : ℝ, ‖f (t + s * I)‖ ≤ M) :
    ‖trapezoidSum f h - ∫ t : ℝ, f t‖ ≤ 2 * M / (Real.exp (2 * π * a / h) - 1) := by
  have hlim : Tendsto (fun s : ℝ => 2 * M / (Real.exp (2 * π * s / h) - 1)) (𝓝[<] a)
      (𝓝 (2 * M / (Real.exp (2 * π * a / h) - 1))) := by
    have hne : Real.exp (2 * π * a / h) - 1 ≠ 0 := by
      have : 1 < Real.exp (2 * π * a / h) := Real.one_lt_exp_iff.mpr (by positivity)
      exact ne_of_gt (by linarith)
    have hcont1 : Continuous (fun s : ℝ => Real.exp (2 * π * s / h) - 1) := by fun_prop
    have hcont : ContinuousAt (fun s : ℝ => 2 * M / (Real.exp (2 * π * s / h) - 1)) a :=
      ContinuousAt.div continuousAt_const hcont1.continuousAt hne
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT ha] with s hs
  exact norm_trapezoidSum_sub_integral_of_pos ha hh hf hdec hM hs.1 hs.2

/-- The `k`-th term of the pole corrections: for `k ≥ 1` only poles below the real axis
contribute, for `k ≤ -1` only poles above it; `k = 0` contributes nothing. -/
private def poleKernelTerm (h : ℝ) (p r : ℂ) (k : ℤ) : ℂ :=
  if k = 0 then 0
  else if 0 < k then
    (if p.im < 0 then -(2 * π * I * r * exp (-2 * π * I * p * ((k : ℝ) / h))) else 0)
  else
    (if 0 < p.im then 2 * π * I * r * exp (-2 * π * I * p * ((k : ℝ) / h)) else 0)

/-- Summing the pole kernel over `k ∈ ℤ` for a pole below the real axis (only `k ≥ 1`). -/
private lemma tsum_poleKernelTerm_of_im_neg {p r : ℂ} {h : ℝ} (hh : 0 < h) (hneg : p.im < 0) :
    ∑' k : ℤ, poleKernelTerm h p r k = poleCorrection h p r := by
  set w : ℂ := -2 * π * I * p / h with hw
  have hwre : w.re = 2 * π * p.im / h := by
    rw [hw]
    simp [Complex.div_ofReal_re, Complex.mul_re, Complex.mul_im]
  have hqn : ‖exp w‖ < 1 := by
    rw [Complex.norm_exp]
    apply Real.exp_lt_one_iff.mpr
    rw [hwre]
    exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hh
  have hterm : ∀ n : ℕ, poleKernelTerm h p r ((n + 1 : ℕ) : ℤ) =
      -(2 * π * I * r) * exp w ^ (n + 1) := by
    intro n
    have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
    have hpos : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by omega
    have e : -2 * π * I * p * ((((n + 1 : ℕ) : ℤ) : ℝ) / h) = ((n + 1 : ℕ) : ℂ) * w := by
      rw [hw]; push_cast; ring
    unfold poleKernelTerm
    rw [if_neg hne, if_pos hpos, if_pos hneg, e, Complex.exp_natCast_mul]
    ring
  have hzero0 : poleKernelTerm h p r ((0 : ℕ) : ℤ) = 0 := by
    unfold poleKernelTerm
    rw [if_pos (by simp)]
  have hneg' : ∀ n : ℕ, poleKernelTerm h p r (-((n : ℤ) + 1)) = 0 := by
    intro n
    have hne : -((n : ℤ) + 1) ≠ 0 := by omega
    have hlt : ¬ (0 : ℤ) < -((n : ℤ) + 1) := by omega
    unfold poleKernelTerm
    rw [if_neg hne, if_neg hlt, if_neg (not_lt.mpr hneg.le)]
  have hgeom : Summable (fun n : ℕ => exp w ^ (n + 1)) := by
    have := (summable_geometric_of_norm_lt_one hqn).mul_left (exp w)
    convert this using 1
    funext n
    ring
  have hA : Summable (fun n : ℕ => poleKernelTerm h p r ((n : ℕ) : ℤ)) := by
    rw [← summable_nat_add_iff 1]
    have : (fun n : ℕ => poleKernelTerm h p r (((n + 1 : ℕ)) : ℤ)) =
        fun n : ℕ => -(2 * π * I * r) * exp w ^ (n + 1) := funext hterm
    simp only [Nat.cast_add, Nat.cast_one] at this ⊢
    rw [this]
    exact hgeom.mul_left _
  have hB : Summable (fun n : ℕ => poleKernelTerm h p r (-((n : ℤ) + 1))) := by
    simp only [hneg']
    exact summable_zero
  have hB0 : ∑' n : ℕ, poleKernelTerm h p r (-((n : ℤ) + 1)) = 0 := by
    simp only [hneg', tsum_zero]
  have hA0 : ∑' n : ℕ, poleKernelTerm h p r ((n : ℕ) : ℤ) =
      -(2 * π * I * r) * (exp w * (1 - exp w)⁻¹) := by
    rw [hA.tsum_eq_zero_add, hzero0, zero_add]
    have : (fun n : ℕ => poleKernelTerm h p r (((n + 1 : ℕ)) : ℤ)) =
        fun n : ℕ => -(2 * π * I * r) * exp w ^ (n + 1) := funext hterm
    simp only [Nat.cast_add, Nat.cast_one] at this ⊢
    rw [this]
    simp only [pow_succ]
    rw [tsum_mul_left, tsum_mul_right, tsum_geometric_of_norm_lt_one hqn]
    ring
  rw [tsum_of_nat_of_neg_add_one hA hB, hB0, hA0, add_zero]
  unfold poleCorrection
  rw [if_neg (not_lt.mpr hneg.le)]
  ring

/-- Summing the pole kernel over `k ∈ ℤ` for a pole above the real axis (only `k ≤ -1`). -/
private lemma tsum_poleKernelTerm_of_im_pos {p r : ℂ} {h : ℝ} (hh : 0 < h) (hpos : 0 < p.im) :
    ∑' k : ℤ, poleKernelTerm h p r k = poleCorrection h p r := by
  set w : ℂ := 2 * π * I * p / h with hw
  have hwre : w.re = -(2 * π * p.im / h) := by
    rw [hw]
    simp [Complex.div_ofReal_re, Complex.mul_re, Complex.mul_im]
    ring
  have hqn : ‖exp w‖ < 1 := by
    rw [Complex.norm_exp]
    apply Real.exp_lt_one_iff.mpr
    rw [hwre]
    have : 0 < 2 * π * p.im / h := by positivity
    linarith
  have hterm : ∀ n : ℕ, poleKernelTerm h p r (-((n : ℤ) + 1)) =
      2 * π * I * r * exp w ^ (n + 1) := by
    intro n
    have hne : -((n : ℤ) + 1) ≠ 0 := by omega
    have hlt : ¬ (0 : ℤ) < -((n : ℤ) + 1) := by omega
    have e : -2 * π * I * p * ((((-((n : ℤ) + 1)) : ℤ) : ℝ) / h) = ((n + 1 : ℕ) : ℂ) * w := by
      rw [hw]; push_cast; ring
    unfold poleKernelTerm
    rw [if_neg hne, if_neg hlt, if_pos hpos, e, Complex.exp_natCast_mul]
  have hzero : ∀ n : ℕ, poleKernelTerm h p r ((n : ℕ) : ℤ) = 0 := by
    intro n
    by_cases hn : n = 0
    · subst hn
      unfold poleKernelTerm
      rw [if_pos (by simp)]
    · have hn' : ((n : ℕ) : ℤ) ≠ 0 := by omega
      have hpos' : (0 : ℤ) < ((n : ℕ) : ℤ) := by omega
      unfold poleKernelTerm
      rw [if_neg hn', if_pos hpos', if_neg (not_lt.mpr hpos.le)]
  have hgeom : Summable (fun n : ℕ => exp w ^ (n + 1)) := by
    have := (summable_geometric_of_norm_lt_one hqn).mul_left (exp w)
    convert this using 1
    funext n
    ring
  have hA : Summable (fun n : ℕ => poleKernelTerm h p r ((n : ℕ) : ℤ)) := by
    simp only [hzero]
    exact summable_zero
  have hB : Summable (fun n : ℕ => poleKernelTerm h p r (-((n : ℤ) + 1))) := by
    have : (fun n : ℕ => poleKernelTerm h p r (-((n : ℤ) + 1))) =
        fun n : ℕ => 2 * π * I * r * exp w ^ (n + 1) := funext hterm
    rw [this]
    exact hgeom.mul_left _
  have hA0 : ∑' n : ℕ, poleKernelTerm h p r ((n : ℕ) : ℤ) = 0 := by
    simp only [hzero, tsum_zero]
  have hB0 : ∑' n : ℕ, poleKernelTerm h p r (-((n : ℤ) + 1)) =
      2 * π * I * r * (exp w * (1 - exp w)⁻¹) := by
    have : (fun n : ℕ => poleKernelTerm h p r (-((n : ℤ) + 1))) =
        fun n : ℕ => 2 * π * I * r * exp w ^ (n + 1) := funext hterm
    rw [this]
    simp only [pow_succ]
    rw [tsum_mul_left, tsum_mul_right, tsum_geometric_of_norm_lt_one hqn]
    ring
  rw [tsum_of_nat_of_neg_add_one hA hB, hA0, hB0, zero_add]
  unfold poleCorrection
  rw [if_pos hpos]
  ring

/-- Summing the pole kernel over `k ∈ ℤ`: the simple-pole correction. -/
private lemma tsum_poleKernelTerm {p r : ℂ} {h : ℝ} (hh : 0 < h) (hp : p.im ≠ 0) :
    ∑' k : ℤ, poleKernelTerm h p r k = poleCorrection h p r := by
  rcases lt_or_gt_of_ne hp with hneg | hpos
  · exact tsum_poleKernelTerm_of_im_neg hh hneg
  · exact tsum_poleKernelTerm_of_im_pos hh hpos

/-- A finite set of nonzero imaginary parts has a uniform positive lower bound on `|Im p|`. -/
private lemma exists_pos_le_abs_im (P : Finset ℂ) (hP : ∀ p ∈ P, p.im ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ P, δ ≤ |p.im| := by
  induction P using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert q S hq ih =>
    obtain ⟨δ, hδ, hδS⟩ := ih (fun p hp => hP p (Finset.mem_insert_of_mem hp))
    refine ⟨min δ |q.im|, lt_min hδ (abs_pos.mpr (hP q (Finset.mem_insert_self q S))),
      fun p hp => ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hδS p hp')

/-- **Downward shift across the poles.** For every `ξ`, the Fourier integral equals the integral
on the line `Im = -s` plus the residue terms of the poles below the real axis. -/
private lemma fourier_pole_down {f : ℂ → ℂ} {a s : ℝ} {P : Finset ℂ} {r : ℂ → ℂ}
    (hP : ∀ p ∈ P, p.im ≠ 0 ∧ |p.im| < a)
    (hf : DifferentiableOn ℂ f (strip a \ (P : Set ℂ)))
    (hpole : ∀ p ∈ P, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ g p = r p ∧
      ∀ᶠ z in 𝓝[≠] p, f z = g z / (z - p))
    (hdec : ∀ a' < a, ∃ C b R : ℝ, 1 < b ∧ ∀ z : ℂ, |z.im| ≤ a' → R ≤ |z.re| →
      ‖f z‖ ≤ C * (1 + |z.re|) ^ (-b))
    (hs0 : 0 < s) (hsa : |-s| < a) (hsP : ∀ p ∈ P, |p.im| < s) (ξ : ℝ) :
    fourierOnReal f ξ =
      (∫ x : ℝ, exp (-2 * π * I * ((x : ℂ) + ((-s : ℝ) : ℂ) * I) * ξ) *
        f ((x : ℂ) + ((-s : ℝ) : ℂ) * I)) +
      ∑ p ∈ P, (if p.im < 0 then -(2 * π * I * r p * exp (-2 * π * I * p * ξ)) else 0) := by
  have hPt : ∀ p ∈ P, p.im ≠ -s ∧ p.im ≠ 0 := fun p hp => by
    refine ⟨fun h => ?_, (hP p hp).1⟩
    have h1 := hsP p hp
    rw [h, abs_neg, abs_of_pos hs0] at h1
    exact lt_irrefl _ h1
  have ha0 : |(0 : ℝ)| < a := by
    rw [abs_zero]
    have := abs_nonneg (-s)
    linarith
  have hsh := shift_poles (f := f) (P := P) (r := r) (ξ := ξ) (t₁ := -s) (t₂ := 0)
    (by linarith) hf hpole hdec hsa ha0 hPt
  have hfilt : P.filter (fun p => -s < p.im ∧ p.im < 0) = P.filter (fun p => p.im < 0) :=
    Finset.filter_congr fun p hp => ⟨fun h => h.2, fun h => ⟨(abs_lt.mp (hsP p hp)).1, h⟩⟩
  rw [hfilt] at hsh
  have hF : fourierOnReal f ξ = ∫ x : ℝ, exp (-2 * π * I * ((x : ℂ) + ((0 : ℝ) : ℂ) * I) * ξ) *
      f ((x : ℂ) + ((0 : ℝ) : ℂ) * I) := by
    unfold fourierOnReal
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [ofReal_zero, zero_mul, add_zero]
  have hsum : ∑ p ∈ P, (if p.im < 0 then -(2 * π * I * r p * exp (-2 * π * I * p * ξ)) else 0) =
      -(2 * π * I * ∑ p ∈ P.filter (fun p => p.im < 0), exp (-2 * π * I * p * ξ) * r p) := by
    rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> ring
  rw [hsum, hF]
  linear_combination (-1 : ℂ) * hsh

/-- **Upward shift across the poles.** For every `ξ`, the Fourier integral equals the integral
on the line `Im = s` minus the residue terms of the poles above the real axis (with sign). -/
private lemma fourier_pole_up {f : ℂ → ℂ} {a s : ℝ} {P : Finset ℂ} {r : ℂ → ℂ}
    (hP : ∀ p ∈ P, p.im ≠ 0 ∧ |p.im| < a)
    (hf : DifferentiableOn ℂ f (strip a \ (P : Set ℂ)))
    (hpole : ∀ p ∈ P, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ g p = r p ∧
      ∀ᶠ z in 𝓝[≠] p, f z = g z / (z - p))
    (hdec : ∀ a' < a, ∃ C b R : ℝ, 1 < b ∧ ∀ z : ℂ, |z.im| ≤ a' → R ≤ |z.re| →
      ‖f z‖ ≤ C * (1 + |z.re|) ^ (-b))
    (hs0 : 0 < s) (hsa : |s| < a) (hsP : ∀ p ∈ P, |p.im| < s) (ξ : ℝ) :
    fourierOnReal f ξ =
      (∫ x : ℝ, exp (-2 * π * I * ((x : ℂ) + (s : ℂ) * I) * ξ) * f ((x : ℂ) + (s : ℂ) * I)) +
      ∑ p ∈ P, (if 0 < p.im then 2 * π * I * r p * exp (-2 * π * I * p * ξ) else 0) := by
  have hPt : ∀ p ∈ P, p.im ≠ 0 ∧ p.im ≠ s := fun p hp => by
    refine ⟨(hP p hp).1, fun h => ?_⟩
    have h1 := hsP p hp
    rw [h, abs_of_pos hs0] at h1
    exact lt_irrefl _ h1
  have ha0 : |(0 : ℝ)| < a := by
    rw [abs_zero]
    have := abs_nonneg s
    linarith
  have hsh := shift_poles (f := f) (P := P) (r := r) (ξ := ξ) (t₁ := 0) (t₂ := s)
    (by linarith) hf hpole hdec ha0 hsa (fun p hp => ⟨(hPt p hp).1, (hPt p hp).2⟩)
  have hfilt : P.filter (fun p => 0 < p.im ∧ p.im < s) = P.filter (fun p => 0 < p.im) :=
    Finset.filter_congr fun p hp => ⟨fun h => h.1, fun h => ⟨h, (abs_lt.mp (hsP p hp)).2⟩⟩
  rw [hfilt] at hsh
  have hF : fourierOnReal f ξ = ∫ x : ℝ, exp (-2 * π * I * ((x : ℂ) + ((0 : ℝ) : ℂ) * I) * ξ) *
      f ((x : ℂ) + ((0 : ℝ) : ℂ) * I) := by
    unfold fourierOnReal
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [ofReal_zero, zero_mul, add_zero]
  have hsum : ∑ p ∈ P, (if 0 < p.im then 2 * π * I * r p * exp (-2 * π * I * p * ξ) else 0) =
      2 * π * I * ∑ p ∈ P.filter (fun p => 0 < p.im), exp (-2 * π * I * p * ξ) * r p := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> ring
  rw [hsum, hF]
  linear_combination hsh

/-- The modulus of the pole kernel `exp (-2π i p ξ)` is `exp (2π Im p ξ)`. -/
private lemma norm_exp_pole_kernel (p : ℂ) (ξ : ℝ) :
    ‖exp (-2 * π * I * p * ξ)‖ = Real.exp (2 * π * p.im * ξ) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

/-- Summability of a single pole's kernel terms over `k ∈ ℤ`. -/
private lemma summable_poleKernelTerm {p r : ℂ} {h : ℝ} (hh : 0 < h) (hp : p.im ≠ 0) :
    Summable (fun k : ℤ => poleKernelTerm h p r k) := by
  rcases lt_or_gt_of_ne hp with hneg | hpos
  · set w : ℂ := -2 * π * I * p / h with hw
    have hwre : w.re = 2 * π * p.im / h := by
      rw [hw]
      simp [Complex.div_ofReal_re, Complex.mul_re, Complex.mul_im]
    have hqn : ‖exp w‖ < 1 := by
      rw [Complex.norm_exp]
      apply Real.exp_lt_one_iff.mpr
      rw [hwre]
      exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hh
    have hgeom : Summable (fun n : ℕ => exp w ^ (n + 1)) := by
      have := (summable_geometric_of_norm_lt_one hqn).mul_left (exp w)
      convert this using 1
      funext n
      ring
    have hA : Summable (fun n : ℕ => poleKernelTerm h p r ((n : ℕ) : ℤ)) := by
      rw [← summable_nat_add_iff 1]
      have : (fun n : ℕ => poleKernelTerm h p r (((n + 1 : ℕ)) : ℤ)) =
          fun n : ℕ => -(2 * π * I * r) * exp w ^ (n + 1) := by
        funext n
        have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
        have hpos' : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by omega
        have e : -2 * π * I * p * ((((n + 1 : ℕ) : ℤ) : ℝ) / h) = ((n + 1 : ℕ) : ℂ) * w := by
          rw [hw]; push_cast; ring
        unfold poleKernelTerm
        rw [if_neg hne, if_pos hpos', if_pos hneg, e, Complex.exp_natCast_mul]
        ring
      simp only [Nat.cast_add, Nat.cast_one] at this ⊢
      rw [this]
      exact hgeom.mul_left _
    have hB : Summable (fun n : ℕ => poleKernelTerm h p r (-((n : ℤ) + 1))) := by
      have : (fun n : ℕ => poleKernelTerm h p r (-((n : ℤ) + 1))) = fun _ => 0 := by
        funext n
        have hne : -((n : ℤ) + 1) ≠ 0 := by omega
        have hlt : ¬ (0 : ℤ) < -((n : ℤ) + 1) := by omega
        unfold poleKernelTerm
        rw [if_neg hne, if_neg hlt, if_neg (not_lt.mpr hneg.le)]
      rw [this]
      exact summable_zero
    exact (HasSum.of_nat_of_neg_add_one hA.hasSum hB.hasSum).summable
  · set w : ℂ := 2 * π * I * p / h with hw
    have hwre : w.re = -(2 * π * p.im / h) := by
      rw [hw]
      simp [Complex.div_ofReal_re, Complex.mul_re, Complex.mul_im]
      ring
    have hqn : ‖exp w‖ < 1 := by
      rw [Complex.norm_exp]
      apply Real.exp_lt_one_iff.mpr
      rw [hwre]
      have : 0 < 2 * π * p.im / h := by positivity
      linarith
    have hgeom : Summable (fun n : ℕ => exp w ^ (n + 1)) := by
      have := (summable_geometric_of_norm_lt_one hqn).mul_left (exp w)
      convert this using 1
      funext n
      ring
    have hA : Summable (fun n : ℕ => poleKernelTerm h p r ((n : ℕ) : ℤ)) := by
      have : (fun n : ℕ => poleKernelTerm h p r ((n : ℕ) : ℤ)) = fun _ => 0 := by
        funext n
        by_cases hn : n = 0
        · subst hn
          unfold poleKernelTerm
          rw [if_pos (by simp)]
        · have hn' : ((n : ℕ) : ℤ) ≠ 0 := by omega
          have hpos' : (0 : ℤ) < ((n : ℕ) : ℤ) := by omega
          unfold poleKernelTerm
          rw [if_neg hn', if_pos hpos', if_neg (not_lt.mpr hpos.le)]
      rw [this]
      exact summable_zero
    have hB : Summable (fun n : ℕ => poleKernelTerm h p r (-((n : ℤ) + 1))) := by
      have : (fun n : ℕ => poleKernelTerm h p r (-((n : ℤ) + 1))) =
          fun n : ℕ => 2 * π * I * r * exp w ^ (n + 1) := by
        funext n
        have hne : -((n : ℤ) + 1) ≠ 0 := by omega
        have hlt : ¬ (0 : ℤ) < -((n : ℤ) + 1) := by omega
        have e : -2 * π * I * p * ((((-((n : ℤ) + 1)) : ℤ) : ℝ) / h) = ((n + 1 : ℕ) : ℂ) * w := by
          rw [hw]; push_cast; ring
        unfold poleKernelTerm
        rw [if_neg hne, if_neg hlt, if_pos hpos, e, Complex.exp_natCast_mul]
      rw [this]
      exact hgeom.mul_left _
    exact (HasSum.of_nat_of_neg_add_one hA.hasSum hB.hasSum).summable

private lemma norm_two_pi_mul_I : ‖(2 : ℂ) * (π : ℂ)‖ = 2 * π := by
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- Bound for the residue term of a pole below the real axis, for `ξ ≥ 0`. -/
private lemma norm_neg_pole_term_le {p r : ℂ} {ξ κ : ℝ} (hpl : p.im < 0)
    (hκ : κ ≤ 2 * π * |p.im|) (hξ : 0 ≤ ξ) :
    ‖-(2 * π * I * r * exp (-2 * π * I * p * ξ))‖ ≤ 2 * π * ‖r‖ * Real.exp (-κ * ξ) := by
  rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_exp_pole_kernel, Complex.norm_I, mul_one,
    norm_two_pi_mul_I]
  rw [abs_of_neg hpl] at hκ
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [Real.pi_pos]

/-- Bound for the residue term of a pole above the real axis, for `ξ ≤ 0`. -/
private lemma norm_pos_pole_term_le {p r : ℂ} {ξ κ : ℝ} (hpl : 0 < p.im)
    (hκ : κ ≤ 2 * π * |p.im|) (hξ : ξ ≤ 0) :
    ‖2 * π * I * r * exp (-2 * π * I * p * ξ)‖ ≤ 2 * π * ‖r‖ * Real.exp (-κ * |ξ|) := by
  rw [norm_mul, norm_mul, norm_mul, norm_exp_pole_kernel, Complex.norm_I, mul_one,
    norm_two_pi_mul_I]
  rw [abs_of_pos hpl] at hκ
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  rw [abs_of_nonpos hξ]
  nlinarith [Real.pi_pos]

/-- A two-sided exponentially decaying sequence vanishing at `0` has sum bounded by the closed
form `2M/(exp c - 1)`. -/
private lemma norm_tsum_le_exp_abs {ρ : ℤ → ℂ} {M c : ℝ} (hc : 0 < c) (h0 : ρ 0 = 0)
    (hbd : ∀ k : ℤ, k ≠ 0 → ‖ρ k‖ ≤ M * Real.exp (-c * |(k : ℝ)|)) :
    ‖∑' k : ℤ, ρ k‖ ≤ 2 * M / (Real.exp c - 1) := by
  have hvsum : Summable (fun n : ℤ => (if n = 0 then (0 : ℝ) else M * Real.exp (-c * |(n : ℝ)|))) :=
    Summable.of_norm_bounded (g := fun n : ℤ => |M| * Real.exp (-c * |(n : ℝ)|))
      ((summable_exp_abs_int hc).mul_left |M|) fun n => by
        by_cases hn : n = 0
        · simp [hn]
        · simp only [hn, ite_false, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact le_of_eq rfl
  have hpt : ∀ n : ℤ, ‖ρ n‖ ≤ (if n = 0 then (0 : ℝ) else M * Real.exp (-c * |(n : ℝ)|)) := by
    intro n
    by_cases hn : n = 0
    · simp [hn, h0]
    · simp only [hn, ite_false]
      exact hbd n hn
  have hnsum : Summable (fun n : ℤ => ‖ρ n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hpt hvsum
  calc ‖∑' k : ℤ, ρ k‖ ≤ ∑' k : ℤ, ‖ρ k‖ := norm_tsum_le_tsum_norm hnsum
    _ ≤ ∑' n : ℤ, (if n = 0 then (0 : ℝ) else M * Real.exp (-c * |(n : ℝ)|)) :=
        Summable.tsum_le_tsum hpt hnsum hvsum
    _ = 2 * M / (Real.exp c - 1) := tsum_exp_abs_int_ne_zero M hc

/-- **Trapezoid error with poles, for one width `s` above all `|Im p|`.** -/
private lemma norm_pole_trapezoid_sub_le_of_lt {f : ℂ → ℂ} {a M h s : ℝ} {P : Finset ℂ}
    {r : ℂ → ℂ} (ha : 0 < a) (hh : 0 < h) (hP : ∀ p ∈ P, p.im ≠ 0 ∧ |p.im| < a)
    (hf : DifferentiableOn ℂ f (strip a \ (P : Set ℂ)))
    (hpole : ∀ p ∈ P, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ g p = r p ∧
      ∀ᶠ z in 𝓝[≠] p, f z = g z / (z - p))
    (hdec : ∀ a' < a, ∃ C b R : ℝ, 1 < b ∧ ∀ z : ℂ, |z.im| ≤ a' → R ≤ |z.re| →
      ‖f z‖ ≤ C * (1 + |z.re|) ^ (-b))
    (hs0 : 0 < s) (hsa : s < a) (hsP : ∀ p ∈ P, |p.im| < s)
    (hMp : ∫ t : ℝ, ‖f (t + (s : ℂ) * I)‖ ≤ M)
    (hMm : ∫ t : ℝ, ‖f (t + ((-s : ℝ) : ℂ) * I)‖ ≤ M) :
    ‖trapezoidSum f h - (∫ t : ℝ, f t) - ∑ p ∈ P, poleCorrection h p (r p)‖ ≤
      2 * M / (Real.exp (2 * π * s / h) - 1) := by
  have hsabs : |s| < a := by rw [abs_of_pos hs0]; exact hsa
  have hnsabs : |-s| < a := by rw [abs_neg]; exact hsabs
  -- the real line: continuity and power-law decay
  obtain ⟨C0, b, R0, hb, hC0⟩ := hdec 0 ha
  have hfO : (fun t : ℝ => f t) =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-b)) :=
    isBigO_of_weak_decay (C := C0) (R := R0) (by linarith) fun t ht => by
      simpa using hC0 (t : ℂ) (by simp) (by simpa using ht)
  have hc : Continuous fun t : ℝ => f t := by
    refine hf.continuousOn.comp_continuous (by fun_prop : Continuous fun t : ℝ => (t : ℂ))
      fun t => ⟨?_, ?_⟩
    · show |((t : ℂ)).im| < a
      simp [ha]
    · intro hmem
      have h1 := hP _ (Finset.mem_coe.mp hmem)
      simp at h1
  -- exponential decay of the Fourier transform off the real axis
  obtain ⟨δ, hδ, hδP⟩ := exists_pos_le_abs_im P (fun p hp => (hP p hp).1)
  set κ : ℝ := 2 * π * min s δ with hκ
  have hκpos : 0 < κ := mul_pos (by positivity) (lt_min hs0 hδ)
  have hκs : κ ≤ 2 * π * s := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  have hκp : ∀ p ∈ P, κ ≤ 2 * π * |p.im| := fun p hp =>
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (hδP p hp)) (by positivity)
  set K : ℝ := |M| + ∑ p ∈ P, 2 * π * ‖r p‖ with hK
  have hbound : ∀ ξ : ℝ, 1 ≤ |ξ| → ‖fourierOnReal f ξ‖ ≤ K * Real.exp (-κ * |ξ|) := by
    intro ξ hξ
    rcases le_total 0 ξ with hξ0 | hξ0
    · rw [abs_of_nonneg hξ0] at hξ ⊢
      rw [fourier_pole_down hP hf hpole hdec hs0 hnsabs hsP ξ]
      refine (norm_add_le _ _).trans ?_
      have hA : ‖∫ x : ℝ, exp (-2 * π * I * ((x : ℂ) + ((-s : ℝ) : ℂ) * I) * ξ) *
          f ((x : ℂ) + ((-s : ℝ) : ℂ) * I)‖ ≤ |M| * Real.exp (-κ * ξ) := by
        have h1 := norm_integral_fourierKernel_le f (-s) ξ
        have h3 : Real.exp (2 * π * (-s) * ξ) ≤ Real.exp (-κ * ξ) :=
          Real.exp_le_exp.mpr (by linarith [mul_nonneg (sub_nonneg.mpr hκs) hξ0])
        have hpos : 0 ≤ Real.exp (2 * π * (-s) * ξ) := (Real.exp_pos _).le
        calc _ ≤ Real.exp (2 * π * (-s) * ξ) * ∫ x : ℝ, ‖f ((x : ℂ) + ((-s : ℝ) : ℂ) * I)‖ := h1
          _ ≤ Real.exp (2 * π * (-s) * ξ) * M :=
              mul_le_mul_of_nonneg_left hMm hpos
          _ ≤ Real.exp (2 * π * (-s) * ξ) * |M| :=
              mul_le_mul_of_nonneg_left (le_abs_self M) hpos
          _ ≤ Real.exp (-κ * ξ) * |M| := mul_le_mul_of_nonneg_right h3 (abs_nonneg M)
          _ = |M| * Real.exp (-κ * ξ) := mul_comm _ _
      have hS : ‖∑ p ∈ P, (if p.im < 0 then -(2 * π * I * r p * exp (-2 * π * I * p * ξ)) else 0)‖
          ≤ (∑ p ∈ P, 2 * π * ‖r p‖) * Real.exp (-κ * ξ) := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun p hp => ?_
        by_cases hpl : p.im < 0
        · rw [if_pos hpl]
          exact norm_neg_pole_term_le hpl (hκp p hp) hξ0
        · rw [if_neg hpl, norm_zero]
          positivity
      calc _ ≤ |M| * Real.exp (-κ * ξ) + (∑ p ∈ P, 2 * π * ‖r p‖) * Real.exp (-κ * ξ) :=
            add_le_add hA hS
        _ = K * Real.exp (-κ * ξ) := by rw [hK]; ring
    · rw [fourier_pole_up hP hf hpole hdec hs0 hsabs hsP ξ]
      refine (norm_add_le _ _).trans ?_
      have hB : ‖∫ x : ℝ, exp (-2 * π * I * ((x : ℂ) + (s : ℂ) * I) * ξ) *
          f ((x : ℂ) + (s : ℂ) * I)‖ ≤ |M| * Real.exp (-κ * |ξ|) := by
        have h1 := norm_integral_fourierKernel_le f s ξ
        have h3 : Real.exp (2 * π * s * ξ) ≤ Real.exp (-κ * |ξ|) := by
          refine Real.exp_le_exp.mpr ?_
          rw [abs_of_nonpos hξ0]
          linarith [mul_nonneg (sub_nonneg.mpr hκs) (neg_nonneg.mpr hξ0)]
        have hpos : 0 ≤ Real.exp (2 * π * s * ξ) := (Real.exp_pos _).le
        calc _ ≤ Real.exp (2 * π * s * ξ) * ∫ x : ℝ, ‖f ((x : ℂ) + (s : ℂ) * I)‖ := h1
          _ ≤ Real.exp (2 * π * s * ξ) * M := mul_le_mul_of_nonneg_left hMp hpos
          _ ≤ Real.exp (2 * π * s * ξ) * |M| :=
              mul_le_mul_of_nonneg_left (le_abs_self M) hpos
          _ ≤ Real.exp (-κ * |ξ|) * |M| := mul_le_mul_of_nonneg_right h3 (abs_nonneg M)
          _ = |M| * Real.exp (-κ * |ξ|) := mul_comm _ _
      have hS : ‖∑ p ∈ P, (if 0 < p.im then 2 * π * I * r p * exp (-2 * π * I * p * ξ) else 0)‖
          ≤ (∑ p ∈ P, 2 * π * ‖r p‖) * Real.exp (-κ * |ξ|) := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun p hp => ?_
        by_cases hpl : 0 < p.im
        · rw [if_pos hpl]
          exact norm_pos_pole_term_le hpl (hκp p hp) hξ0
        · rw [if_neg hpl, norm_zero]
          positivity
      calc _ ≤ |M| * Real.exp (-κ * |ξ|) + (∑ p ∈ P, 2 * π * ‖r p‖) * Real.exp (-κ * |ξ|) :=
            add_le_add hB hS
        _ = K * Real.exp (-κ * |ξ|) := by rw [hK]; ring
  -- the Fourier transform is `O(|ξ|^(-b))` at infinity
  have hFO : fourierOnReal f =O[cocompact ℝ] (fun ξ : ℝ => |ξ| ^ (-b)) := by
    have h1 : fourierOnReal f =O[cocompact ℝ] (fun ξ : ℝ => Real.exp (-κ * |ξ|)) := by
      refine Asymptotics.IsBigO.of_bound K ?_
      filter_upwards [(isCompact_Icc (a := -1) (b := 1)).compl_mem_cocompact] with ξ hξ
      have hξ1 : 1 ≤ |ξ| := by
        by_contra hcon
        push Not at hcon
        exact hξ ⟨by linarith [neg_abs_le ξ], by linarith [le_abs_self ξ]⟩
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hbound ξ hξ1
    exact h1.trans (isBigO_exp_neg_abs hκpos)
  -- the decomposition of the Fourier values at the lattice points `k / h`
  set c : ℝ := 2 * π * s / h with hcdef
  have hc0 : 0 < c := by positivity
  have hM0 : 0 ≤ M := le_trans (integral_nonneg fun t => norm_nonneg _) hMm
  set A : ℝ → ℂ := fun ξ => ∫ x : ℝ, exp (-2 * π * I * ((x : ℂ) + ((-s : ℝ) : ℂ) * I) * ξ) *
    f ((x : ℂ) + ((-s : ℝ) : ℂ) * I) with hAdef
  set B : ℝ → ℂ := fun ξ => ∫ x : ℝ, exp (-2 * π * I * ((x : ℂ) + (s : ℂ) * I) * ξ) *
    f ((x : ℂ) + (s : ℂ) * I) with hBdef
  set ρ : ℤ → ℂ := fun k => if k = 0 then 0 else if 0 < k then A ((k : ℝ) / h) else B ((k : ℝ) / h)
    with hρdef
  have hAbd : ∀ ξ : ℝ, ‖A ξ‖ ≤ Real.exp (2 * π * (-s) * ξ) * M := by
    intro ξ
    have h1 := norm_integral_fourierKernel_le f (-s) ξ
    calc ‖A ξ‖ ≤ Real.exp (2 * π * (-s) * ξ) * ∫ x : ℝ, ‖f ((x : ℂ) + ((-s : ℝ) : ℂ) * I)‖ := h1
      _ ≤ Real.exp (2 * π * (-s) * ξ) * M :=
          mul_le_mul_of_nonneg_left hMm (Real.exp_pos _).le
  have hBbd : ∀ ξ : ℝ, ‖B ξ‖ ≤ Real.exp (2 * π * s * ξ) * M := by
    intro ξ
    have h1 := norm_integral_fourierKernel_le f s ξ
    calc ‖B ξ‖ ≤ Real.exp (2 * π * s * ξ) * ∫ x : ℝ, ‖f ((x : ℂ) + (s : ℂ) * I)‖ := h1
      _ ≤ Real.exp (2 * π * s * ξ) * M := mul_le_mul_of_nonneg_left hMp (Real.exp_pos _).le
  have hρbd : ∀ k : ℤ, ‖ρ k‖ ≤ M * Real.exp (-c * |(k : ℝ)|) := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      simp [hρdef, hM0]
    · by_cases hkpos : 0 < k
      · have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
        have hρk : ρ k = A ((k : ℝ) / h) := by simp only [hρdef, if_neg hk0, if_pos hkpos]
        rw [hρk]
        refine (hAbd _).trans (le_of_eq ?_)
        rw [abs_of_pos hkR, mul_comm]
        congr 2
        rw [hcdef]
        ring
      · have hkR : (k : ℝ) < 0 := by
          have : k < 0 := by omega
          exact_mod_cast this
        have hρk : ρ k = B ((k : ℝ) / h) := by simp only [hρdef, if_neg hk0, if_neg hkpos]
        rw [hρk]
        refine (hBbd _).trans (le_of_eq ?_)
        rw [abs_of_neg hkR, mul_comm]
        congr 2
        rw [hcdef]
        ring
  have hρ0 : ρ 0 = 0 := by simp [hρdef]
  have hρsum : Summable ρ :=
    Summable.of_norm_bounded ((summable_exp_abs_int hc0).mul_left M) hρbd
  -- the pointwise decomposition
  have hdecomp : ∀ k : ℤ, fourierOnReal f ((k : ℝ) / h) =
      ρ k + (if k = 0 then ∫ t : ℝ, f t else 0) + ∑ p ∈ P, poleKernelTerm h p (r p) k := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      have h0 : fourierOnReal f 0 = ∫ t : ℝ, f t := by
        simp [fourierOnReal]
      simp [h0, hρ0, poleKernelTerm]
    · by_cases hkpos : 0 < k
      · have hρk : ρ k = A ((k : ℝ) / h) := by simp only [hρdef, if_neg hk0, if_pos hkpos]
        have hsum_eq : ∑ p ∈ P, (if p.im < 0 then
            -(2 * π * I * r p * exp (-2 * π * I * p * (((k : ℝ) / h : ℝ) : ℂ))) else 0) =
            ∑ p ∈ P, poleKernelTerm h p (r p) k := by
          refine Finset.sum_congr rfl fun p _ => ?_
          unfold poleKernelTerm
          rw [if_neg hk0, if_pos hkpos]
          push_cast
          rfl
        rw [fourier_pole_down hP hf hpole hdec hs0 hnsabs hsP ((k : ℝ) / h), hsum_eq, hρk,
          if_neg hk0, add_zero]
      · have hρk : ρ k = B ((k : ℝ) / h) := by simp only [hρdef, if_neg hk0, if_neg hkpos]
        have hsum_eq : ∑ p ∈ P, (if 0 < p.im then
            2 * π * I * r p * exp (-2 * π * I * p * (((k : ℝ) / h : ℝ) : ℂ)) else 0) =
            ∑ p ∈ P, poleKernelTerm h p (r p) k := by
          refine Finset.sum_congr rfl fun p _ => ?_
          unfold poleKernelTerm
          rw [if_neg hk0, if_neg hkpos]
          push_cast
          rfl
        rw [fourier_pole_up hP hf hpole hdec hs0 hsabs hsP ((k : ℝ) / h), hsum_eq, hρk,
          if_neg hk0, add_zero]
  -- summability of the pieces
  have hδsum : Summable (fun k : ℤ => if k = 0 then ∫ t : ℝ, f t else 0) :=
    (hasSum_ite_eq 0 _).summable
  have hpsum : ∀ p ∈ P, Summable (fun k : ℤ => poleKernelTerm h p (r p) k) :=
    fun p hp => summable_poleKernelTerm hh (hP p hp).1
  -- Poisson summation on the lattice
  have htrap := trapezoidSum_eq_tsum_fourierOnReal hh hc hb hfO hFO
  have hsum_p : ∑' k : ℤ, ∑ p ∈ P, poleKernelTerm h p (r p) k =
      ∑ p ∈ P, poleCorrection h p (r p) := by
    rw [Summable.tsum_finsetSum fun p hp => hpsum p hp]
    exact Finset.sum_congr rfl fun p hp => tsum_poleKernelTerm hh (hP p hp).1
  have hsum_ρδ : ∑' k : ℤ, (ρ k + (if k = 0 then ∫ t : ℝ, f t else 0)) =
      (∑' k : ℤ, ρ k) + ∫ t : ℝ, f t := by
    rw [Summable.tsum_add hρsum hδsum, tsum_ite_eq]
  have hsplit : ∑' k : ℤ, fourierOnReal f ((k : ℝ) / h) =
      (∑' k : ℤ, ρ k) + (∫ t : ℝ, f t) + ∑ p ∈ P, poleCorrection h p (r p) := by
    rw [tsum_congr hdecomp, Summable.tsum_add (hρsum.add hδsum)
      (summable_sum fun p hp => hpsum p hp), hsum_ρδ, hsum_p]
  have hfinal : trapezoidSum f h - (∫ t : ℝ, f t) - ∑ p ∈ P, poleCorrection h p (r p) =
      ∑' k : ℤ, ρ k := by
    rw [htrap, hsplit]
    ring
  rw [hfinal]
  exact norm_tsum_le_exp_abs hc0 hρ0 fun k hk => hρbd k
/-! ### Step T4: simple poles inside the strip -/

/-- **T4a.** Shifting the Fourier integral across simple poles. For `ξ > 0` the shift goes down to
`Im t = -s`, picking up `-2πi r_p e^{-2πipξ}` for each pole with `-s < Im p < 0`. -/
theorem fourierOnReal_eq_integral_shift_sub_residues {f : ℂ → ℂ} {a : ℝ} {P : Finset ℂ}
    {r : ℂ → ℂ} (hP : ∀ p ∈ P, p.im ≠ 0 ∧ |p.im| < a)
    (hf : DifferentiableOn ℂ f (strip a \ (P : Set ℂ)))
    (hpole : ∀ p ∈ P, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ g p = r p ∧
      ∀ᶠ z in 𝓝[≠] p, f z = g z / (z - p))
    (hdec : ∀ a' < a, ∃ C b R : ℝ, 1 < b ∧ ∀ z : ℂ, |z.im| ≤ a' → R ≤ |z.re| →
      ‖f z‖ ≤ C * (1 + |z.re|) ^ (-b))
    {s : ℝ} (hs : s < a) (hs' : -a < s) (hsP : ∀ p ∈ P, |p.im| < s) {ξ : ℝ} (_hξ : 0 < ξ) :
    fourierOnReal f ξ =
      (∫ t : ℝ, exp (-2 * π * I * (t - s * I) * ξ) * f (t - s * I)) -
        ∑ p ∈ P with p.im < 0, 2 * π * I * r p * exp (-2 * π * I * p * ξ) := by
  exact fourierOnReal_shift_sub_residues_of_gt hP hf hpole hdec hs hs' hsP

/-- **Trapezoid rule with simple-pole correction at a single shifted height `s`.**
Requires only the `L¹` bound `M` on the two shifted lines `Im z = ±s` strictly above all poles,
avoiding the logarithmic divergence as `|s|` approaches a pole height. -/
theorem norm_trapezoidSum_sub_integral_sub_poleCorrection_le_of_height {f : ℂ → ℂ} {a M h s : ℝ}
    (ha : 0 < a) (hh : 0 < h) {P : Finset ℂ} {r : ℂ → ℂ}
    (hP : ∀ p ∈ P, p.im ≠ 0 ∧ |p.im| < a)
    (hf : DifferentiableOn ℂ f (strip a \ (P : Set ℂ)))
    (hpole : ∀ p ∈ P, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ g p = r p ∧
      ∀ᶠ z in 𝓝[≠] p, f z = g z / (z - p))
    (hdec : ∀ a' < a, ∃ C b R : ℝ, 1 < b ∧ ∀ z : ℂ, |z.im| ≤ a' → R ≤ |z.re| →
      ‖f z‖ ≤ C * (1 + |z.re|) ^ (-b))
    (hs0 : 0 < s) (hsa : s < a) (hsP : ∀ p ∈ P, |p.im| < s)
    (hMp : ∫ t : ℝ, ‖f (t + (s : ℂ) * I)‖ ≤ M)
    (hMm : ∫ t : ℝ, ‖f (t + ((-s : ℝ) : ℂ) * I)‖ ≤ M) :
    ‖trapezoidSum f h - (∫ t : ℝ, f t) - ∑ p ∈ P, poleCorrection h p (r p)‖ ≤
      2 * M / (Real.exp (2 * π * s / h) - 1) :=
  norm_pole_trapezoid_sub_le_of_lt ha hh hP hf hpole hdec hs0 hsa hsP hMp hMm

/-- **Trapezoid rule with simple-pole correction.** If `f` is holomorphic on the strip except for
simple poles `p ∈ P` off the real axis with residues `r p`, then
`‖h ∑ f(n h) - ∫ f - ∑_p poleCorrection h p (r p)‖ ≤ 2 M / (exp (2π a / h) - 1)`, with `M` bounding
the line integrals beyond all poles. -/
theorem norm_trapezoidSum_sub_integral_sub_poleCorrection_le {f : ℂ → ℂ} {a M h : ℝ}
    (ha : 0 < a) (hh : 0 < h) {P : Finset ℂ} {r : ℂ → ℂ}
    (hP : ∀ p ∈ P, p.im ≠ 0 ∧ |p.im| < a)
    (hf : DifferentiableOn ℂ f (strip a \ (P : Set ℂ)))
    (hpole : ∀ p ∈ P, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ g p = r p ∧
      ∀ᶠ z in 𝓝[≠] p, f z = g z / (z - p))
    (hdec : ∀ a' < a, ∃ C b R : ℝ, 1 < b ∧ ∀ z : ℂ, |z.im| ≤ a' → R ≤ |z.re| →
      ‖f z‖ ≤ C * (1 + |z.re|) ^ (-b))
    (hM : ∀ s : ℝ, |s| < a → (∀ p ∈ P, |p.im| < |s|) → ∫ t : ℝ, ‖f (t + s * I)‖ ≤ M) :
    ‖trapezoidSum f h - (∫ t : ℝ, f t) - ∑ p ∈ P, poleCorrection h p (r p)‖ ≤
      2 * M / (Real.exp (2 * π * a / h) - 1) := by
  have hlim : Tendsto (fun s : ℝ => 2 * M / (Real.exp (2 * π * s / h) - 1)) (𝓝[<] a)
      (𝓝 (2 * M / (Real.exp (2 * π * a / h) - 1))) := by
    have hne : Real.exp (2 * π * a / h) - 1 ≠ 0 := by
      have : 1 < Real.exp (2 * π * a / h) := Real.one_lt_exp_iff.mpr (by positivity)
      exact ne_of_gt (by linarith)
    have hcont1 : Continuous (fun s : ℝ => Real.exp (2 * π * s / h) - 1) := by fun_prop
    have hcont : ContinuousAt (fun s : ℝ => 2 * M / (Real.exp (2 * π * s / h) - 1)) a :=
      ContinuousAt.div continuousAt_const hcont1.continuousAt hne
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT ha, (Filter.eventually_all_finset P).2
    fun p hp => Ioo_mem_nhdsLT (hP p hp).2] with s hs hall
  have hsabs : |s| < a := by rw [abs_of_pos hs.1]; exact hs.2
  have hnsabs : |-s| < a := by rw [abs_neg]; exact hsabs
  have hPs : ∀ p ∈ P, |p.im| < |s| := fun p hp => by
    rw [abs_of_pos hs.1]; exact (hall p hp).1
  have hPns : ∀ p ∈ P, |p.im| < |-s| := fun p hp => by
    rw [abs_neg, abs_of_pos hs.1]; exact (hall p hp).1
  exact norm_pole_trapezoid_sub_le_of_lt ha hh hP hf hpole hdec hs.1 hs.2
    (fun p hp => (hall p hp).1) (hM s hsabs hPs) (hM (-s) hnsabs hPns)

end Pizzetti.Limb
