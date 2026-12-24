import Mathlib
import Pizzetti.Fit.Defs

/-!
# Jacobians of the sampling coordinates: `T_14` and the grazing strata (item 9)

Fit paper `/astro/papers/pizzetti_fit/paper.tex`:
* Sect. 4.1, lines 615-622: `(a/R⋆)² = b² + ((1+p)² - b²)/sin²(π T_14/P)`, sampled in `T_14` with
  the Jacobian `|∂(a/R⋆)/∂T_14|` to keep the prior uniform in `a/R⋆`.
  Code `_marginal.py:1081-1093` (`a_logjac_from_T14`): `x = π T14/per`, valid for `Q > 0`,
  `0 < x < π/2`; `a = √(b² + Q/sin²x)`, `log|da/dT14| = log(Q cos x π/(a sin³x per))`.
  The `T_14` coordinates cover exactly `a > 1 + p` (audit fine point "Jacobian support
  a ≥ 1+p": prior mass at `a ≤ 1 + p` is not reachable).
* App. C (`app:sampler`), lines 1209-1215, Sect. 5.2 (`sec:strata`), lines 734-760: the split at
  `γ = (1-b)/p = 1`; non-grazing side `(p, β)`, `β = b/(1-p)`, Jacobian `1 - p`; grazing side
  `(ln λ, v)`, `λ = p²(1+γ)`, `v = (ln p - ln p_0)/(ln p_max - ln p_0)`,
  `p_0 = max(√(λ/2), p_min)`, Jacobian `λ ln(p_max/p_0)`; the two strata partition the domain.
  Code `marginal.py:361-421` (`_StratumCoords`; `to_x`: `beta`: `b = q(1-p)`, `lj = log(1-p)`;
  `graze`: `r = exp(ln r0 + q·span)`, `b = 1 - exp(p)/r + r`, `lj = p + log(span)`), with the
  eccentric conjunction factor `g = 1` (circular orbit; for fixed `e, ω` it is a constant factor).
Numerical checks: `/tmp/claude-1000/pizlean/archF/check3.py`.
-/

noncomputable section

open MeasureTheory Real Set
open scoped ENNReal

namespace Pizzetti.Fit

/-- Bounds on `x = π T / P` for `T ∈ (0, P/2)`. -/
private lemma T14_x_bounds {P T : ℝ} (hP : 0 < P) (hT : T ∈ Ioo 0 (P / 2)) :
    0 < π * T / P ∧ π * T / P < π / 2 := by
  obtain ⟨hT0, hT1⟩ := hT
  refine ⟨div_pos (mul_pos pi_pos hT0) hP, ?_⟩
  rw [div_lt_iff₀ hP]
  nlinarith [pi_pos]

/-- `sin x > 0` and `cos x > 0` on the `T_14` range. -/
private lemma T14_sin_cos_pos {P T : ℝ} (hP : 0 < P) (hT : T ∈ Ioo 0 (P / 2)) :
    0 < sin (π * T / P) ∧ 0 < cos (π * T / P) := by
  obtain ⟨h0, h1⟩ := T14_x_bounds hP hT
  exact ⟨sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos]),
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩⟩

/-! ### `T_14` reparametrisation -/

/-- `a/R⋆` from the duration (lines 618-619; `_marginal.py:1093`). -/
def aOfT14 (P p b T : ℝ) : ℝ :=
  √(b ^ 2 + ((1 + p) ^ 2 - b ^ 2) / sin (π * T / P) ^ 2)

/-- The Jacobian `|da/dT_14| = Q π cos x / (a sin³x P)` (`_marginal.py:1094`). -/
def jacT14 (P p b T : ℝ) : ℝ :=
  ((1 + p) ^ 2 - b ^ 2) * cos (π * T / P) * π / (aOfT14 P p b T * sin (π * T / P) ^ 3 * P)

/-- The derivative of `a(T_14)` is `-jacT14` (decreasing) on `0 < T_14 < P/2`, `Q > 0`.
Proof plan: `x = πT/P ∈ (0, π/2)`, `sin x > 0` (`Real.sin_pos_of_pos_of_lt_pi`); the radicand is
positive; `HasDerivAt.sqrt`, `HasDerivAt.div` of `Q / sin² x` (`Real.hasDerivAt_sin`,
chain rule with `π/P`); `field_simp`; `ring`. -/
theorem hasDerivAt_aOfT14 {P p b T : ℝ} (hP : 0 < P) (hQ : b ^ 2 < (1 + p) ^ 2)
    (hT : T ∈ Ioo 0 (P / 2)) :
    HasDerivAt (aOfT14 P p b) (-jacT14 P p b T) T := by
  obtain ⟨hs, hc⟩ := T14_sin_cos_pos hP hT
  have hQpos : 0 < (1 + p) ^ 2 - b ^ 2 := sub_pos.mpr hQ
  have hQne : (1 + p) ^ 2 - b ^ 2 ≠ 0 := hQpos.ne'
  have hlin : HasDerivAt (fun T : ℝ => π * T / P) (π / P) T := by
    have h := ((hasDerivAt_id' T).const_mul π).div_const P
    convert h using 1
    ring
  have hsin : HasDerivAt (fun T : ℝ => sin (π * T / P) ^ 2)
      (↑(2 : ℕ) * sin (π * T / P) ^ (2 - 1) * (cos (π * T / P) * (π / P))) T :=
    (hlin.sin).pow 2
  have hX : HasDerivAt (fun T : ℝ => b ^ 2 + ((1 + p) ^ 2 - b ^ 2) / sin (π * T / P) ^ 2)
      (0 + (0 * sin (π * T / P) ^ 2 - ((1 + p) ^ 2 - b ^ 2) *
        (↑(2 : ℕ) * sin (π * T / P) ^ (2 - 1) * (cos (π * T / P) * (π / P)))) /
        (sin (π * T / P) ^ 2) ^ 2) T :=
    (hasDerivAt_const T (b ^ 2)).add
      ((hasDerivAt_const T ((1 + p) ^ 2 - b ^ 2)).div hsin (pow_pos hs 2).ne')
  have hXpos : 0 < b ^ 2 + ((1 + p) ^ 2 - b ^ 2) / sin (π * T / P) ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg b) (div_pos hQpos (pow_pos hs 2))
  have hsqrt := hX.sqrt hXpos.ne'
  have hsne : sin (π * T / P) ≠ 0 := hs.ne'
  have hsqne : √(b ^ 2 + ((1 + p) ^ 2 - b ^ 2) / sin (π * T / P) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hXpos).ne'
  show HasDerivAt (fun T : ℝ => √(b ^ 2 + ((1 + p) ^ 2 - b ^ 2) / sin (π * T / P) ^ 2))
    (-jacT14 P p b T) T
  unfold jacT14 aOfT14
  convert hsqrt using 1
  field_simp
  ring

/-- The Jacobian is positive there. Proof plan: `cos x > 0` (`Real.cos_pos_of_mem_Ioo`),
`sin x > 0`, `a > 0`; `positivity`-style `div_pos`/`mul_pos`. -/
theorem jacT14_pos {P p b T : ℝ} (hP : 0 < P) (hQ : b ^ 2 < (1 + p) ^ 2)
    (hT : T ∈ Ioo 0 (P / 2)) : 0 < jacT14 P p b T := by
  obtain ⟨hs, hc⟩ := T14_sin_cos_pos hP hT
  have hQpos : 0 < (1 + p) ^ 2 - b ^ 2 := sub_pos.mpr hQ
  have hX : 0 < b ^ 2 + ((1 + p) ^ 2 - b ^ 2) / sin (π * T / P) ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg b) (div_pos hQpos (pow_pos hs 2))
  have ha : 0 < aOfT14 P p b T := Real.sqrt_pos.mpr hX
  unfold jacT14
  exact div_pos (mul_pos (mul_pos hQpos hc) pi_pos) (mul_pos (mul_pos ha (pow_pos hs 3)) hP)

/-- The `T_14` coordinates cover exactly `a > 1 + p` (lines 618-619): `T_14 ↦ a` maps
`(0, P/2)` onto `(1 + p, ∞)` (at `T_14 → P/2`, `sin x → 1`, `a → √(b² + Q) = 1 + p`; at
`T_14 → 0`, `a → ∞`).
Proof plan: strictly antitone (`hasDerivAt_aOfT14`, `jacT14_pos`, `strictAntiOn_of_deriv_neg`);
continuity; intermediate value theorem (`intermediate_value_Ioo'` with the limits
`Filter.Tendsto` at `0⁺` (`Real.tendsto_sin_nhdsGT_zero`-type, `sin → 0⁺`) and at `(P/2)⁻`);
`Real.sqrt` of `(1+p)²` is `1 + p` (`hp : 0 ≤ p`). -/
theorem image_aOfT14 {P p b : ℝ} (hP : 0 < P) (hp : 0 ≤ p) (hQ : b ^ 2 < (1 + p) ^ 2) :
    aOfT14 P p b '' Ioo 0 (P / 2) = Ioi (1 + p) := by
  ext y
  constructor
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨hs, hc⟩ := T14_sin_cos_pos hP hT
    have hQpos : 0 < (1 + p) ^ 2 - b ^ 2 := sub_pos.mpr hQ
    have hs2 : sin (π * T / P) ^ 2 < 1 := by
      nlinarith [sin_sq_add_cos_sq (π * T / P), mul_pos hc hc]
    have hlt : (1 + p) ^ 2 - b ^ 2 < ((1 + p) ^ 2 - b ^ 2) / sin (π * T / P) ^ 2 := by
      rw [lt_div_iff₀ (pow_pos hs 2)]
      nlinarith [mul_pos hQpos (sub_pos.mpr hs2)]
    show 1 + p < aOfT14 P p b T
    unfold aOfT14
    apply Real.lt_sqrt_of_sq_lt
    linarith
  · intro hy
    have hy' : 1 + p < y := hy
    have hp1 : 0 < 1 + p := by linarith
    have hy0 : 0 < y := by linarith
    have hQpos : 0 < (1 + p) ^ 2 - b ^ 2 := sub_pos.mpr hQ
    have hQne : (1 + p) ^ 2 - b ^ 2 ≠ 0 := hQpos.ne'
    have hyQ : (1 + p) ^ 2 < y ^ 2 := by nlinarith
    have hD : 0 < y ^ 2 - b ^ 2 := by nlinarith
    have hDne : y ^ 2 - b ^ 2 ≠ 0 := hD.ne'
    have hr0 : 0 < ((1 + p) ^ 2 - b ^ 2) / (y ^ 2 - b ^ 2) := div_pos hQpos hD
    have hr1 : ((1 + p) ^ 2 - b ^ 2) / (y ^ 2 - b ^ 2) < 1 :=
      (div_lt_one hD).mpr (by linarith)
    have hu0 : 0 < √(((1 + p) ^ 2 - b ^ 2) / (y ^ 2 - b ^ 2)) := Real.sqrt_pos.mpr hr0
    have hu2 : √(((1 + p) ^ 2 - b ^ 2) / (y ^ 2 - b ^ 2)) ^ 2 =
        ((1 + p) ^ 2 - b ^ 2) / (y ^ 2 - b ^ 2) := Real.sq_sqrt hr0.le
    generalize hu : √(((1 + p) ^ 2 - b ^ 2) / (y ^ 2 - b ^ 2)) = u at hu0 hu2
    have hu1 : u < 1 := by nlinarith
    have hA : 0 < arcsin u := arcsin_pos.mpr hu0
    have hA' : arcsin u < π / 2 := arcsin_lt_pi_div_two.mpr hu1
    refine ⟨P / π * arcsin u, ⟨mul_pos (div_pos hP pi_pos) hA, ?_⟩, ?_⟩
    · have h := mul_lt_mul_of_pos_left hA' (div_pos hP pi_pos)
      have e : P / π * (π / 2) = P / 2 := by field_simp
      linarith
    · have hx : π * (P / π * arcsin u) / P = arcsin u := by
        field_simp
      have hQu : ((1 + p) ^ 2 - b ^ 2) / u ^ 2 = y ^ 2 - b ^ 2 := by
        rw [hu2]
        field_simp
      unfold aOfT14
      rw [hx, sin_arcsin (by linarith) hu1.le, hQu,
        show b ^ 2 + (y ^ 2 - b ^ 2) = y ^ 2 by ring]
      exact Real.sqrt_sq hy0.le

/-- Uniform prior in `a/R⋆` ⟺ the `T_14` density with the Jacobian (line 621): for every
non-negative measurable `g`, `∫_{a > 1+p} g(a) da = ∫_0^{P/2} |da/dT| g(a(T)) dT`.
Proof plan: `image_aOfT14`, `lintegral_image_eq_lintegral_abs_deriv_mul` (`measurableSet_Ioo`,
`hasDerivAt_aOfT14 ... |>.hasDerivWithinAt`, injectivity from strict antitonicity),
`abs_neg`, `abs_of_pos (jacT14_pos ..)`. -/
theorem lintegral_T14 {P p b : ℝ} (hP : 0 < P) (hp : 0 ≤ p) (hQ : b ^ 2 < (1 + p) ^ 2)
    (g : ℝ → ℝ≥0∞) :
    ∫⁻ a in Ioi (1 + p), g a =
      ∫⁻ T in Ioo 0 (P / 2), ENNReal.ofReal (jacT14 P p b T) * g (aOfT14 P p b T) := by
  have hstrict : StrictAntiOn (aOfT14 P p b) (Ioo 0 (P / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) ?_ ?_
    · intro T hT
      exact (hasDerivAt_aOfT14 hP hQ hT).continuousAt.continuousWithinAt
    · intro T hT
      rw [interior_Ioo] at hT
      rw [(hasDerivAt_aOfT14 hP hQ hT).deriv]
      linarith [jacT14_pos hP hQ hT]
  have hdiff : ∀ T ∈ Ioo 0 (P / 2),
      HasDerivWithinAt (aOfT14 P p b) (-jacT14 P p b T) (Ioo 0 (P / 2)) T :=
    fun T hT => (hasDerivAt_aOfT14 hP hQ hT).hasDerivWithinAt
  rw [← image_aOfT14 hP hp hQ,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hdiff hstrict.injOn]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro T hT
  simp only [abs_neg, abs_of_pos (jacT14_pos hP hQ hT)]

/-! ### Strata at the grazing boundary -/

/-- The non-grazing stratum `γ > 1`, i.e. `0 ≤ b < 1 - p`, with `p ∈ (p_min, p_max)`
(`marginal.py:417`). -/
def nonGrazeRegion (plo phi : ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 ∈ Ioo plo phi ∧ 0 ≤ x.2 ∧ x.2 < 1 - x.1}

/-- The grazing stratum `-1 < γ < 1`, i.e. `1 - p < b < 1 + p` (`marginal.py:417`). -/
def grazeRegion (plo phi : ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 ∈ Ioo plo phi ∧ 1 - x.1 < x.2 ∧ x.2 < 1 + x.1}

/-- The whole transiting domain `0 ≤ b < 1 + p`. -/
def transitRegion (plo phi : ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 ∈ Ioo plo phi ∧ 0 ≤ x.2 ∧ x.2 < 1 + x.1}

/-- The non-grazing map `(p, β) ↦ (p, β(1-p))` (`marginal.py:385`). -/
def betaMap (y : ℝ × ℝ) : ℝ × ℝ :=
  (y.1, y.2 * (1 - y.1))

/-- `p_0 = max(√(λ/2), p_min)` with `λ = e^L` (`marginal.py:378-379`, in log form). -/
def r0Graze (plo L : ℝ) : ℝ :=
  max (√(exp L / 2)) plo

/-- The grazing map `(L, v) = (ln λ, v) ↦ (p, b)` (`marginal.py:387-390`):
`p = exp(ln p_0 + v (ln p_max - ln p_0))`, `b = 1 - λ/p + p`. -/
def grazeMap (plo phi : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (exp (Real.log (r0Graze plo y.1) + y.2 * (Real.log phi - Real.log (r0Graze plo y.1))),
    1 - exp y.1 / exp (Real.log (r0Graze plo y.1) +
      y.2 * (Real.log phi - Real.log (r0Graze plo y.1))) +
      exp (Real.log (r0Graze plo y.1) + y.2 * (Real.log phi - Real.log (r0Graze plo y.1))))

/-- The grazing Jacobian `λ ln(p_max/p_0)` (line 1213). -/
def grazeJac (plo phi L : ℝ) : ℝ :=
  exp L * Real.log (phi / r0Graze plo L)

/-- The two strata partition the transiting domain up to the null line `b = 1 - p` (line 760:
"the sum of the two integrals gives the total").
The hypotheses `0 ≤ p_min`, `p_max ≤ 1` are needed (for `p < 0` the set `b < 1 - p` exceeds
`b < 1 + p`; for `p > 1` the grazing set contains `b < 0`).
Proof plan: `transitRegion = nonGrazeRegion ∪ grazeRegion ∪ {b = 1 - p}` (disjoint);
`lintegral_union` twice (measurability: `measurableSet_lt`, `measurableSet_le`, `measurableSet_Ioo`
preimages); the graph `{x | x.2 = 1 - x.1}` is null (`MeasureTheory.Measure.prod_apply`,
or `Measure.addHaar_affineSubspace` for the proper affine subspace in `ℝ × ℝ`). -/
theorem lintegral_transit_split {plo phi : ℝ} (hlo : 0 ≤ plo) (hhi : phi ≤ 1)
    (g : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ x in transitRegion plo phi, g x =
      (∫⁻ x in nonGrazeRegion plo phi, g x) + ∫⁻ x in grazeRegion plo phi, g x := by
  have hm1 : MeasurableSet {x : ℝ × ℝ | x.1 ∈ Ioo plo phi} :=
    measurable_fst measurableSet_Ioo
  have hm2 : MeasurableSet {x : ℝ × ℝ | 0 ≤ x.2} :=
    measurableSet_le measurable_const measurable_snd
  have hm3 : MeasurableSet {x : ℝ × ℝ | x.2 < 1 - x.1} :=
    measurableSet_lt measurable_snd (measurable_const.sub measurable_fst)
  have hm4 : MeasurableSet {x : ℝ × ℝ | 1 - x.1 < x.2} :=
    measurableSet_lt (measurable_const.sub measurable_fst) measurable_snd
  have hm5 : MeasurableSet {x : ℝ × ℝ | x.2 < 1 + x.1} :=
    measurableSet_lt measurable_snd (measurable_const.add measurable_fst)
  have hng : MeasurableSet (nonGrazeRegion plo phi) := hm1.inter (hm2.inter hm3)
  have hgr : MeasurableSet (grazeRegion plo phi) := hm1.inter (hm4.inter hm5)
  have hdisj : Disjoint (nonGrazeRegion plo phi) (grazeRegion plo phi) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, _, h1⟩ ⟨_, h2, _⟩
    linarith
  have hdiag : volume {x : ℝ × ℝ | x.2 = 1 - x.1} = 0 := by
    have hms : MeasurableSet {x : ℝ × ℝ | x.2 = 1 - x.1} :=
      measurableSet_eq_fun measurable_snd (measurable_const.sub measurable_fst)
    rw [Measure.volume_eq_prod, Measure.measure_prod_null hms]
    refine Filter.Eventually.of_forall (fun x => ?_)
    simp only [Pi.zero_apply]
    refine measure_mono_null (t := {1 - x}) ?_ (measure_singleton _)
    intro y hy
    have hy' : y = 1 - x := hy
    exact hy'
  have hae : transitRegion plo phi =ᵐ[volume] (nonGrazeRegion plo phi ∪ grazeRegion plo phi) := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null ?_ hdiag
      rintro x ⟨hx, hnot⟩
      show x.2 = 1 - x.1
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hnot (Or.inl ⟨hx.1, hx.2.1, h⟩)
      · exact hnot (Or.inr ⟨hx.1, h, hx.2.2⟩)
    · have hsub : nonGrazeRegion plo phi ∪ grazeRegion plo phi ⊆ transitRegion plo phi := by
        rintro x (⟨hx, h0, h1⟩ | ⟨hx, h0, h1⟩)
        · exact ⟨hx, h0, by linarith [hx.1]⟩
        · exact ⟨hx, by linarith [hx.2], h1⟩
      rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
  rw [setLIntegral_congr hae, lintegral_union hgr hdisj]

/-- The linear map of `ℝ × ℝ` with matrix `[[a, b], [c, d]]`. -/
noncomputable def jacLin (a b c d : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    ((a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ).prod
      (c • LinearMap.fst ℝ ℝ ℝ + d • LinearMap.snd ℝ ℝ ℝ))

/-- Determinant of `jacLin a b c d` is `a d - b c`. -/
lemma det_jacLin (a b c d : ℝ) : (jacLin a b c d).det = a * d - b * c := by
  unfold ContinuousLinearMap.det jacLin
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one]

/-- Derivative of `betaMap` (line 1210-1213): matrix `[[1, 0], [-β, 1 - p]]`. -/
lemma hasFDerivAt_betaMap (y : ℝ × ℝ) :
    HasFDerivAt betaMap (jacLin 1 0 (-y.2) (1 - y.1)) y := by
  have hfun : betaMap = fun z : ℝ × ℝ => (z.1, z.2 * (1 - z.1)) := funext fun z => rfl
  rw [hfun]
  have h1 : HasFDerivAt (fun z : ℝ × ℝ => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) y :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun z : ℝ × ℝ => z.2 * (1 - z.1))
      (y.2 • (-ContinuousLinearMap.fst ℝ ℝ ℝ) + (1 - y.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
    have hs : HasFDerivAt (fun z : ℝ × ℝ => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) y :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have ho : HasFDerivAt (fun z : ℝ × ℝ => 1 - z.1) (-ContinuousLinearMap.fst ℝ ℝ ℝ) y :=
      h1.const_sub 1
    exact hs.mul ho
  convert h1.prodMk h2 using 1
  refine ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_
  · simp [jacLin]
  · simp [jacLin]

/-- Non-grazing stratum (lines 1210-1213): `(p, β)`, `b = β(1-p)`, Jacobian `1 - p`.
Proof plan: `betaMap '' (Ioo plo phi ×ˢ Ico 0 1) = nonGrazeRegion plo phi` (`1 - p > 0` as
`phi ≤ 1`); `lintegral_image_eq_lintegral_abs_det_fderiv_mul` with derivative
`[[1, 0], [-β, 1-p]]` (det `1 - p`), injectivity (`1 - p ≠ 0`); or Tonelli
(`Measure.volume_eq_prod`, `lintegral_prod`) and the 1-D scaling `b = (1-p)β` at fixed `p`
(`lintegral_comp_mul_left`-type lemmas). -/
theorem lintegral_nonGraze {plo phi : ℝ} (hlo : 0 < plo) (hhi : phi ≤ 1) (g : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ x in nonGrazeRegion plo phi, g x =
      ∫⁻ y in Ioo plo phi ×ˢ Ico 0 1, ENNReal.ofReal (1 - y.1) * g (betaMap y) := by
  have hs : MeasurableSet (Ioo plo phi ×ˢ Ico (0 : ℝ) 1) := measurableSet_Ioo.prod measurableSet_Ico
  have hinj : InjOn betaMap (Ioo plo phi ×ˢ Ico (0 : ℝ) 1) := by
    rintro ⟨p1, b1⟩ ⟨hp1, _⟩ ⟨p2, b2⟩ ⟨hp2, _⟩ h
    have hp1' : p1 < phi := hp1.2
    have hpos : 0 < 1 - p1 := by linarith
    simp only [betaMap, Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    have hb : b1 = b2 := mul_right_cancel₀ hpos.ne' h2
    rw [hb]
  have himg : betaMap '' (Ioo plo phi ×ˢ Ico (0 : ℝ) 1) = nonGrazeRegion plo phi := by
    ext ⟨p, b⟩
    constructor
    · rintro ⟨⟨p', β⟩, hmem, h⟩
      have hp : p' ∈ Ioo plo phi := hmem.1
      have hβ0 : 0 ≤ β := hmem.2.1
      have hβ1 : β < 1 := hmem.2.2
      simp only [betaMap, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hpos : 0 < 1 - p' := by linarith [hp.2]
      exact ⟨hp, mul_nonneg hβ0 hpos.le, mul_lt_of_lt_one_left hpos hβ1⟩
    · rintro ⟨hp, hb0, hb1⟩
      have hpphi : p < phi := hp.2
      have hb1' : b < 1 - p := hb1
      have hb0' : 0 ≤ b := hb0
      have hpos : 0 < 1 - p := by linarith
      refine ⟨(p, b / (1 - p)), ⟨hp, div_nonneg hb0' hpos.le, (div_lt_one hpos).mpr hb1'⟩, ?_⟩
      show (p, b / (1 - p) * (1 - p)) = (p, b)
      rw [div_mul_cancel₀ b hpos.ne']
  have hderiv : ∀ y ∈ Ioo plo phi ×ˢ Ico 0 1,
      HasFDerivWithinAt betaMap (jacLin 1 0 (-y.2) (1 - y.1)) (Ioo plo phi ×ˢ Ico (0 : ℝ) 1) y :=
    fun y _ => (hasFDerivAt_betaMap y).hasFDerivWithinAt
  rw [← himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume) hs hderiv hinj]
  apply setLIntegral_congr_fun hs
  intro y hy
  have hy1 : y.1 < phi := hy.1.2
  have hdet : (jacLin 1 0 (-y.2) (1 - y.1)).det = 1 - y.1 := by
    rw [det_jacLin]
    ring
  dsimp only
  rw [hdet, abs_of_pos (by linarith : (0 : ℝ) < 1 - y.1)]

/-- Determinant of a continuous linear map of `ℝ × ℝ`, read off on the unit vectors. -/
lemma det_eq_basis (M : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    M.det = (M (1, 0)).1 * (M (0, 1)).2 - (M (0, 1)).1 * (M (1, 0)).2 := by
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one]

/-- The grazing map written with `p = exp (A w)` and `e^L / p = exp (w.1 - A w)`. -/
noncomputable def grazePhi (A : ℝ × ℝ → ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (exp (A w), 1 - exp (w.1 - A w) + exp (A w))

/-- Derivative of `grazePhi A` at `z`; its determinant is `∂_v A · e^L` (lines 1211-1213). -/
lemma exists_grazePhi_deriv (A : ℝ × ℝ → ℝ) (ℓA : ℝ × ℝ →L[ℝ] ℝ) (z : ℝ × ℝ)
    (hA : HasFDerivAt A ℓA z) :
    ∃ M : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt (grazePhi A) M z ∧
      M.det = ℓA (0, 1) * exp z.1 := by
  have h1 : HasFDerivAt (fun w : ℝ × ℝ => w.1 - A w)
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ℓA) z :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.sub hA
  have hE := h1.exp
  have hP := hA.exp
  have hB := ((hasFDerivAt_const (1 : ℝ) z).sub hE).add hP
  refine ⟨(exp (A z) • ℓA).prod
    ((0 - exp (z.1 - A z) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ℓA)) + exp (A z) • ℓA), ?_, ?_⟩
  · exact hP.prodMk hB
  · have hPne : exp (A z) ≠ 0 := (Real.exp_pos _).ne'
    rw [det_eq_basis, Real.exp_sub]
    simp
    field_simp
    ring

/-- Exponent of the grazing map: `log p = log r_0 + v (log p_max - log r_0)` (`marginal.py:387`). -/
noncomputable def grazeA (plo phi : ℝ) (y : ℝ × ℝ) : ℝ :=
  Real.log (r0Graze plo y.1) + y.2 * (Real.log phi - Real.log (r0Graze plo y.1))

lemma grazeMap_eq_phi (plo phi : ℝ) : grazeMap plo phi = grazePhi (grazeA plo phi) := by
  funext y
  simp only [grazeMap, grazePhi, grazeA, Real.exp_sub]

lemma grazePhi_congr {A B : ℝ × ℝ → ℝ} {y : ℝ × ℝ} (h : A y = B y) :
    grazePhi A y = grazePhi B y := by
  simp only [grazePhi, h]

/-- Exponent on the piece `L < log(2 p_min²)`, where `r_0 = p_min`. -/
noncomputable def grazeA1 (plo phi : ℝ) (w : ℝ × ℝ) : ℝ :=
  Real.log plo + (Real.log phi - Real.log plo) * w.2

/-- Exponent on the piece `L > log(2 p_min²)`, where `log r_0 = L/2 - (log 2)/2`. -/
noncomputable def grazeA2 (phi : ℝ) (w : ℝ × ℝ) : ℝ :=
  (w.1 / 2 - Real.log 2 / 2) + w.2 * (Real.log phi - (w.1 / 2 - Real.log 2 / 2))

lemma hasFDerivAt_grazeA1 (plo phi : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (grazeA1 plo phi)
      ((Real.log phi - Real.log plo) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have h := (hasFDerivAt_const (Real.log plo) z).add
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul (Real.log phi - Real.log plo))
  convert h using 1
  · funext w
    simp [grazeA1]
  · simp

lemma hasFDerivAt_grazeA2 (phi : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (grazeA2 phi)
      ((1 / 2 - z.2 / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Real.log phi - (z.1 / 2 - Real.log 2 / 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have hf1 : HasFDerivAt (fun w : ℝ × ℝ => w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hw : HasFDerivAt (fun w : ℝ × ℝ => w.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hu := (hf1.const_mul (1 / 2 : ℝ)).sub_const (Real.log 2 / 2)
  have hv := (hasFDerivAt_const (Real.log phi) z).sub hu
  have h := hu.add (hw.mul hv)
  convert h using 1
  · funext w
    simp only [grazeA2, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    ring
  · refine ContinuousLinearMap.ext fun v => ?_
    simp
    ring

/-- `r_0 = p_min` for `L < log(2 p_min²)`. -/
lemma r0Graze_of_lt {plo : ℝ} (hlo : 0 < plo) {L : ℝ} (hL : L < Real.log (2 * plo ^ 2)) :
    r0Graze plo L = plo := by
  have hexp : exp L < 2 * plo ^ 2 := (Real.lt_log_iff_exp_lt (by positivity)).mp hL
  have hle : √(exp L / 2) ≤ plo := by
    calc √(exp L / 2) ≤ √(plo ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = plo := Real.sqrt_sq hlo.le
  unfold r0Graze
  exact max_eq_right hle

/-- `log r_0 = L/2 - (log 2)/2` for `L > log(2 p_min²)`. -/
lemma r0Graze_log_of_gt {plo : ℝ} (hlo : 0 < plo) {L : ℝ} (hL : Real.log (2 * plo ^ 2) < L) :
    Real.log (r0Graze plo L) = L / 2 - Real.log 2 / 2 := by
  have hexp0 : exp (Real.log (2 * plo ^ 2)) = 2 * plo ^ 2 := Real.exp_log (by positivity)
  have hexpL : 2 * plo ^ 2 < exp L := by
    have := Real.exp_lt_exp.mpr hL
    rw [hexp0] at this
    exact this
  have hge : plo ≤ √(exp L / 2) := by
    rw [Real.le_sqrt hlo.le (by positivity)]
    linarith
  unfold r0Graze
  rw [max_eq_left hge, Real.log_sqrt (by positivity),
    Real.log_div (Real.exp_pos L).ne' two_ne_zero, Real.log_exp]
  ring

lemma grazeA_eq_one {plo phi : ℝ} (hlo : 0 < plo) {y : ℝ × ℝ}
    (hy : y.1 < Real.log (2 * plo ^ 2)) : grazeA plo phi y = grazeA1 plo phi y := by
  have hr := r0Graze_of_lt hlo hy
  unfold grazeA grazeA1
  rw [hr]
  ring

lemma grazeA_eq_two {plo phi : ℝ} (hlo : 0 < plo) {y : ℝ × ℝ}
    (hy : Real.log (2 * plo ^ 2) < y.1) : grazeA plo phi y = grazeA2 phi y := by
  have hr := r0Graze_log_of_gt hlo hy
  unfold grazeA grazeA2
  rw [hr]

lemma r0Graze_pos {plo : ℝ} (hlo : 0 < plo) (L : ℝ) : 0 < r0Graze plo L :=
  lt_of_lt_of_le hlo (le_max_right _ _)

lemma r0Graze_lt {plo phi : ℝ} (hlo : 0 < plo) (hlohi : plo < phi) {L : ℝ}
    (hL : L < Real.log (2 * phi ^ 2)) : r0Graze plo L < phi := by
  have hphi : 0 < phi := by linarith
  have hexp : exp L < 2 * phi ^ 2 := (Real.lt_log_iff_exp_lt (by positivity)).mp hL
  have hsq : √(exp L / 2) < phi := by
    rw [Real.sqrt_lt' hphi]
    linarith
  exact max_lt hsq hlohi

/-- The grazing map is injective on the parameter strip. -/
lemma grazeMap_injOn {plo phi : ℝ} (hlo : 0 < plo) (hlohi : plo < phi) :
    InjOn (grazeMap plo phi) (Iio (Real.log (2 * phi ^ 2)) ×ˢ Ioo (0 : ℝ) 1) := by
  rintro ⟨L1, v1⟩ ⟨hL1, hv1⟩ ⟨L2, v2⟩ ⟨hL2, hv2⟩ h
  have hL1' : L1 < Real.log (2 * phi ^ 2) := hL1
  rw [grazeMap_eq_phi] at h
  have h' : grazePhi (grazeA plo phi) (L1, v1) = grazePhi (grazeA plo phi) (L2, v2) := h
  simp only [grazePhi, Prod.mk.injEq] at h'
  obtain ⟨hp, hb⟩ := h'
  have hA : grazeA plo phi (L1, v1) = grazeA plo phi (L2, v2) := Real.exp_injective hp
  have hX : exp (L1 - grazeA plo phi (L1, v1)) = exp (L2 - grazeA plo phi (L2, v2)) := by
    linarith
  have hL : L1 = L2 := by
    have h2 := Real.exp_injective hX
    linarith
  subst hL
  have hs : 0 < Real.log phi - Real.log (r0Graze plo L1) := by
    have := Real.log_lt_log (r0Graze_pos hlo L1) (r0Graze_lt hlo hlohi hL1')
    linarith
  have hA2 : Real.log (r0Graze plo L1) + v1 * (Real.log phi - Real.log (r0Graze plo L1)) =
      Real.log (r0Graze plo L1) + v2 * (Real.log phi - Real.log (r0Graze plo L1)) := hA
  have hv : v1 = v2 := by
    have h' : v1 * (Real.log phi - Real.log (r0Graze plo L1)) =
        v2 * (Real.log phi - Real.log (r0Graze plo L1)) := by linarith
    exact mul_right_cancel₀ hs.ne' h'
  rw [hv]

/-- The grazing map sends the parameter strip onto the grazing stratum. -/
lemma grazeMap_image {plo phi : ℝ} (hlo : 0 < plo) (hlohi : plo < phi) :
    grazeMap plo phi '' (Iio (Real.log (2 * phi ^ 2)) ×ˢ Ioo (0 : ℝ) 1) =
      grazeRegion plo phi := by
  ext ⟨p, b⟩
  constructor
  · rintro ⟨⟨L, v⟩, ⟨hL, hv⟩, h⟩
    have hL' : L < Real.log (2 * phi ^ 2) := hL
    have hv0 : 0 < v := hv.1
    have hv1 : v < 1 := hv.2
    have hr0 : 0 < r0Graze plo L := r0Graze_pos hlo L
    have hrphi : r0Graze plo L < phi := r0Graze_lt hlo hlohi hL'
    have hrplo : plo ≤ r0Graze plo L := le_max_right _ _
    have hsq : √(exp L / 2) ≤ r0Graze plo L := le_max_left _ _
    have hs0 : 0 < Real.log phi - Real.log (r0Graze plo L) := by
      have := Real.log_lt_log hr0 hrphi
      linarith
    rw [grazeMap_eq_phi] at h
    have h' : grazePhi (grazeA plo phi) (L, v) = (p, b) := h
    simp only [grazePhi, Prod.mk.injEq] at h'
    obtain ⟨hpA, hbB⟩ := h'
    rw [hpA] at hbB
    have hA : grazeA plo phi (L, v) = Real.log (r0Graze plo L) +
        v * (Real.log phi - Real.log (r0Graze plo L)) := rfl
    have hlogp : Real.log (r0Graze plo L) < grazeA plo phi (L, v) ∧
        grazeA plo phi (L, v) < Real.log phi := by
      rw [hA]
      constructor
      · nlinarith [mul_pos hv0 hs0]
      · nlinarith [mul_lt_mul_of_pos_right hv1 hs0]
    have hp_lo : r0Graze plo L < p := by
      have h1 : exp (Real.log (r0Graze plo L)) < exp (grazeA plo phi (L, v)) :=
        Real.exp_lt_exp.mpr hlogp.1
      rw [Real.exp_log hr0, hpA] at h1
      exact h1
    have hp_hi : p < phi := by
      have h1 : exp (grazeA plo phi (L, v)) < exp (Real.log phi) :=
        Real.exp_lt_exp.mpr hlogp.2
      rw [Real.exp_log (by linarith), hpA] at h1
      exact h1
    have hp0 : 0 < p := by linarith
    have hEb : exp (L - grazeA plo phi (L, v)) = exp L / p := by
      rw [Real.exp_sub, hpA]
    have hexpL : exp L < 2 * p ^ 2 := by
      have hlt : √(exp L / 2) < p := lt_of_le_of_lt hsq hp_lo
      rw [Real.sqrt_lt' hp0] at hlt
      linarith
    have hbB' : 1 - exp L / p + p = b := by
      rw [← hEb]
      exact hbB
    have hb1 : 1 - p < b := by
      have hd : exp L / p < 2 * p := by
        rw [div_lt_iff₀ hp0]
        nlinarith
      linarith
    have hb2 : b < 1 + p := by
      have hd : 0 < exp L / p := div_pos (Real.exp_pos L) hp0
      linarith
    exact ⟨⟨lt_of_le_of_lt hrplo hp_lo, hp_hi⟩, hb1, hb2⟩
  · rintro ⟨⟨hplo, hphi⟩, hb1, hb2⟩
    have hplo' : plo < p := hplo
    have hphi' : p < phi := hphi
    have hb1' : 1 - p < b := hb1
    have hb2' : b < 1 + p := hb2
    have hp0 : 0 < p := by linarith
    set lam := p * (1 + p - b) with hlam
    have hlam0 : 0 < lam := mul_pos hp0 (by linarith)
    have hexplam : exp (Real.log lam) = lam := Real.exp_log hlam0
    have hsqlt : √(lam / 2) < p := by
      rw [Real.sqrt_lt' hp0, hlam]
      nlinarith [mul_pos hp0 (by linarith : (0 : ℝ) < p - 1 + b)]
    have hr_lt : r0Graze plo (Real.log lam) < p := by
      unfold r0Graze
      rw [hexplam]
      exact max_lt hsqlt hplo'
    have h2phi : (0 : ℝ) < 2 * phi ^ 2 := mul_pos two_pos (pow_pos (by linarith) 2)
    have hL : Real.log lam < Real.log (2 * phi ^ 2) := by
      rw [Real.lt_log_iff_exp_lt h2phi, hexplam, hlam]
      nlinarith [mul_pos hp0 (by linarith : (0 : ℝ) < 2 * p - (1 + p - b)),
        mul_lt_mul_of_pos_left hphi' hp0]
    have hr0 : 0 < r0Graze plo (Real.log lam) := r0Graze_pos hlo _
    have hlogr : Real.log (r0Graze plo (Real.log lam)) < Real.log p :=
      Real.log_lt_log hr0 hr_lt
    have hlogphi : Real.log p < Real.log phi := Real.log_lt_log hp0 hphi'
    have hden : 0 < Real.log phi - Real.log (r0Graze plo (Real.log lam)) := by linarith
    set v := (Real.log p - Real.log (r0Graze plo (Real.log lam))) /
      (Real.log phi - Real.log (r0Graze plo (Real.log lam))) with hv
    have hv0 : 0 < v := div_pos (by linarith) hden
    have hv1 : v < 1 := (div_lt_one hden).mpr (by linarith)
    refine ⟨(Real.log lam, v), ⟨hL, hv0, hv1⟩, ?_⟩
    have hAv : grazeA plo phi (Real.log lam, v) = Real.log p := by
      show Real.log (r0Graze plo (Real.log lam)) +
        v * (Real.log phi - Real.log (r0Graze plo (Real.log lam))) = Real.log p
      rw [hv, div_mul_cancel₀ _ hden.ne']
      ring
    rw [grazeMap_eq_phi]
    simp only [grazePhi, Prod.mk.injEq]
    constructor
    · rw [hAv, Real.exp_log hp0]
    · rw [hAv, Real.exp_sub, Real.exp_log hlam0, Real.exp_log hp0]
      have key : lam / p = 1 + p - b := by
        rw [div_eq_iff hp0.ne', hlam]
        ring
      rw [key]
      ring

/-- Measurability of the image of a measurable set under an injective map with derivatives. -/
lemma measurableSet_image_of_hasFDerivWithinAt {s : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ × ℝ}
    {f' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ)} (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf : InjOn f s) :
    MeasurableSet (f '' s) := by
  have he := measurableEmbedding_of_fderivWithin hs hf' hf
  have h : (s.domRestrict f) '' Set.univ = f '' s := by
    ext x
    constructor
    · rintro ⟨⟨a, ha⟩, _, rfl⟩
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, trivial, rfl⟩
  rw [← h]
  exact (he.measurableSet_image).mpr MeasurableSet.univ

/-- Grazing stratum (lines 1211-1213): coordinates `(ln λ, v)` on `L < ln(2 p_max²)`, `0 < v < 1`,
Jacobian `λ ln(p_max/p_0)`, so that the integral is unchanged. The determinant does not depend on
`∂p_0/∂λ`: `∂(p,b)/∂(L,v)` has determinant `(∂p/∂v)·λ/p = λ ln(p_max/p_0)` (checked numerically,
`check3.py`).
Proof plan: Tonelli in two 1-D substitutions (avoids the kink of `p_0` at `λ = 2 p_min²`):
(i) at fixed `p`, `b = 1 + p - e^L/p` maps `L ∈ (-∞, ln(2p²))` onto `(1 - p, 1 + p)` with
`|db/dL| = e^L/p` (`lintegral_image_eq_lintegral_abs_deriv_mul`); (ii) swap the order
(`lintegral_lintegral_swap`); at fixed `L`, `p = p_0 (p_max/p_0)^v` maps `v ∈ (0,1)` onto
`(p_0, p_max)` with `dp/dv = p ln(p_max/p_0)`; the region `{p_min < p < p_max, L < ln(2p²)}` is
`{L < ln(2 p_max²), p_0(L) < p < p_max}`; multiply the Jacobians `(e^L/p)·p ln(p_max/p_0)`. -/
theorem lintegral_graze {plo phi : ℝ} (hlo : 0 < plo) (hlohi : plo < phi) (g : ℝ × ℝ → ℝ≥0∞)
    (hg : Measurable g) :
    ∫⁻ x in grazeRegion plo phi, g x =
      ∫⁻ y in Iio (Real.log (2 * phi ^ 2)) ×ˢ Ioo 0 1,
        ENNReal.ofReal (grazeJac plo phi y.1) * g (grazeMap plo phi y) := by
  have hℓ : Real.log (2 * plo ^ 2) < Real.log (2 * phi ^ 2) :=
    Real.log_lt_log (by positivity) (by nlinarith)
  set S := Iio (Real.log (2 * phi ^ 2)) ×ˢ Ioo (0 : ℝ) 1 with hS
  set S1 := Iio (Real.log (2 * plo ^ 2)) ×ˢ Ioo (0 : ℝ) 1 with hS1
  set S2 := Ioo (Real.log (2 * plo ^ 2)) (Real.log (2 * phi ^ 2)) ×ˢ Ioo (0 : ℝ) 1 with hS2
  set K := ({Real.log (2 * plo ^ 2)} : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 with hK
  have hS1S : S1 ⊆ S := Set.prod_mono (Iio_subset_Iio hℓ.le) subset_rfl
  have hS2S : S2 ⊆ S := Set.prod_mono Ioo_subset_Iio_self subset_rfl
  have hS1m : MeasurableSet S1 := measurableSet_Iio.prod measurableSet_Ioo
  have hS2m : MeasurableSet S2 := measurableSet_Ioo.prod measurableSet_Ioo
  have hdisj12 : Disjoint S1 S2 := by
    rw [Set.disjoint_left]
    rintro ⟨L, v⟩ h1 h2
    have h1' : L < Real.log (2 * plo ^ 2) := h1.1
    have h2' : Real.log (2 * plo ^ 2) < L := h2.1.1
    linarith
  have hcover : ∀ y ∈ S, y ∈ S1 ∨ y ∈ S2 ∨ y ∈ K := by
    rintro ⟨L, v⟩ ⟨hL, hv⟩
    have hL' : L < Real.log (2 * phi ^ 2) := hL
    rcases lt_trichotomy L (Real.log (2 * plo ^ 2)) with h | h | h
    · exact Or.inl ⟨h, hv⟩
    · exact Or.inr (Or.inr ⟨Set.mem_singleton_iff.mpr h, hv⟩)
    · exact Or.inr (Or.inl ⟨⟨h, hL'⟩, hv⟩)
  have hK0 : volume K = 0 := by
    rw [hK, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hG0 : volume {x : ℝ × ℝ | x.2 = 1 - 2 * plo ^ 2 / x.1 + x.1} = 0 := by
    have hm : MeasurableSet {x : ℝ × ℝ | x.2 = 1 - 2 * plo ^ 2 / x.1 + x.1} :=
      measurableSet_eq_fun measurable_snd
        ((measurable_const.sub (measurable_const.div measurable_fst)).add measurable_fst)
    rw [Measure.volume_eq_prod, Measure.measure_prod_null hm]
    refine Filter.Eventually.of_forall (fun a => ?_)
    simp only [Pi.zero_apply]
    refine measure_mono_null (t := {1 - 2 * plo ^ 2 / a + a}) ?_ (measure_singleton _)
    intro b hb
    have hb' : b = 1 - 2 * plo ^ 2 / a + a := hb
    exact hb'
  have hFK : grazeMap plo phi '' K ⊆ {x : ℝ × ℝ | x.2 = 1 - 2 * plo ^ 2 / x.1 + x.1} := by
    rintro _ ⟨⟨L, v⟩, hLv, rfl⟩
    have hL : L = Real.log (2 * plo ^ 2) := hLv.1
    have hexpL : exp L = 2 * plo ^ 2 := by
      rw [hL, Real.exp_log (by positivity)]
    show (grazeMap plo phi (L, v)).2 =
      1 - 2 * plo ^ 2 / (grazeMap plo phi (L, v)).1 + (grazeMap plo phi (L, v)).1
    rw [grazeMap_eq_phi]
    simp only [grazePhi, Real.exp_sub, hexpL]
  have hM1 : ∀ y : ℝ × ℝ, ∃ M : ℝ × ℝ →L[ℝ] ℝ × ℝ,
      HasFDerivAt (grazePhi (grazeA1 plo phi)) M y ∧
        M.det = (Real.log phi - Real.log plo) * exp y.1 := by
    intro y
    obtain ⟨M, hM, hdet⟩ :=
      exists_grazePhi_deriv (grazeA1 plo phi) _ y (hasFDerivAt_grazeA1 plo phi y)
    exact ⟨M, hM, by rw [hdet]; simp⟩
  choose M1 hM1d hM1det using hM1
  have hM2 : ∀ y : ℝ × ℝ, ∃ M : ℝ × ℝ →L[ℝ] ℝ × ℝ,
      HasFDerivAt (grazePhi (grazeA2 phi)) M y ∧
        M.det = (Real.log phi - (y.1 / 2 - Real.log 2 / 2)) * exp y.1 := by
    intro y
    obtain ⟨M, hM, hdet⟩ :=
      exists_grazePhi_deriv (grazeA2 phi) _ y (hasFDerivAt_grazeA2 phi y)
    exact ⟨M, hM, by rw [hdet]; simp⟩
  choose M2 hM2d hM2det using hM2
  have hD1 : ∀ y ∈ S1, HasFDerivWithinAt (grazeMap plo phi) (M1 y) S1 y := by
    intro y hy
    have hEq : ∀ w ∈ S1, grazeMap plo phi w = grazePhi (grazeA1 plo phi) w := fun w hw => by
      rw [grazeMap_eq_phi]
      exact grazePhi_congr (grazeA_eq_one hlo hw.1)
    exact (hM1d y).hasFDerivWithinAt.congr hEq (hEq y hy)
  have hD2 : ∀ y ∈ S2, HasFDerivWithinAt (grazeMap plo phi) (M2 y) S2 y := by
    intro y hy
    have hEq : ∀ w ∈ S2, grazeMap plo phi w = grazePhi (grazeA2 phi) w := fun w hw => by
      rw [grazeMap_eq_phi]
      exact grazePhi_congr (grazeA_eq_two hlo hw.1.1)
    exact (hM2d y).hasFDerivWithinAt.congr hEq (hEq y hy)
  have hc1 : 0 < Real.log phi - Real.log plo := by
    have := Real.log_lt_log hlo hlohi
    linarith
  have hphi0 : phi ≠ 0 := (show (0 : ℝ) < phi by linarith).ne'
  have hplo0 : plo ≠ 0 := hlo.ne'
  have hJ1 : ∀ y ∈ S1, |(M1 y).det| = grazeJac plo phi y.1 := by
    intro y hy
    have hy1 : y.1 < Real.log (2 * plo ^ 2) := hy.1
    have hr := r0Graze_of_lt hlo hy1
    rw [hM1det y, abs_of_pos (mul_pos hc1 (Real.exp_pos _))]
    unfold grazeJac
    rw [hr, Real.log_div hphi0 hplo0]
    ring
  have hJ2 : ∀ y ∈ S2, |(M2 y).det| = grazeJac plo phi y.1 := by
    intro y hy
    have hy1 : Real.log (2 * plo ^ 2) < y.1 := hy.1.1
    have hy2 : y.1 < Real.log (2 * phi ^ 2) := hy.1.2
    have hr := r0Graze_log_of_gt hlo hy1
    have hlt : Real.log (r0Graze plo y.1) < Real.log phi :=
      Real.log_lt_log (r0Graze_pos hlo _) (r0Graze_lt hlo hlohi hy2)
    have hc2 : 0 < Real.log phi - (y.1 / 2 - Real.log 2 / 2) := by
      rw [← hr]
      linarith
    rw [hM2det y, abs_of_pos (mul_pos hc2 (Real.exp_pos _))]
    unfold grazeJac
    rw [Real.log_div hphi0 (r0Graze_pos hlo _).ne', hr]
    ring
  have hinj : InjOn (grazeMap plo phi) S := grazeMap_injOn hlo hlohi
  have hm1 : MeasurableSet (grazeMap plo phi '' S1) :=
    measurableSet_image_of_hasFDerivWithinAt hS1m hD1 (hinj.mono hS1S)
  have hm2 : MeasurableSet (grazeMap plo phi '' S2) :=
    measurableSet_image_of_hasFDerivWithinAt hS2m hD2 (hinj.mono hS2S)
  have hdisjImg : Disjoint (grazeMap plo phi '' S1) (grazeMap plo phi '' S2) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have hab' : a = b := hinj (hS1S ha) (hS2S hb) hab.symm
    subst hab'
    exact (Set.disjoint_left.mp hdisj12) ha hb
  have hI1 : ∫⁻ x in grazeMap plo phi '' S1, g x =
      ∫⁻ y in S1, ENNReal.ofReal (grazeJac plo phi y.1) * g (grazeMap plo phi y) := by
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume) hS1m hD1 (hinj.mono hS1S)]
    apply setLIntegral_congr_fun hS1m
    intro y hy
    simp only [hJ1 y hy]
  have hI2 : ∫⁻ x in grazeMap plo phi '' S2, g x =
      ∫⁻ y in S2, ENNReal.ofReal (grazeJac plo phi y.1) * g (grazeMap plo phi y) := by
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume) hS2m hD2 (hinj.mono hS2S)]
    apply setLIntegral_congr_fun hS2m
    intro y hy
    simp only [hJ2 y hy]
  have hFS : grazeMap plo phi '' S = grazeRegion plo phi := grazeMap_image hlo hlohi
  have hae1 : grazeMap plo phi '' S =ᵐ[volume] grazeMap plo phi '' S1 ∪ grazeMap plo phi '' S2 := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun x hx => ?_) hG0
      obtain ⟨y, hyS, rfl⟩ := hx.1
      rcases hcover y hyS with h | h | h
      · exact (hx.2 (Set.mem_union_left _ ⟨y, h, rfl⟩)).elim
      · exact (hx.2 (Set.mem_union_right _ ⟨y, h, rfl⟩)).elim
      · exact hFK ⟨y, h, rfl⟩
    · rw [Set.sdiff_eq_empty.mpr (Set.union_subset (Set.image_mono hS1S)
        (Set.image_mono hS2S)), measure_empty]
  have hae2 : S =ᵐ[volume] S1 ∪ S2 := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun y hy => ?_) hK0
      rcases hcover y hy.1 with h | h | h
      · exact (hy.2 (Set.mem_union_left _ h)).elim
      · exact (hy.2 (Set.mem_union_right _ h)).elim
      · exact h
    · rw [Set.sdiff_eq_empty.mpr (Set.union_subset hS1S hS2S), measure_empty]
  rw [← hFS, setLIntegral_congr hae1, lintegral_union hm2 hdisjImg, hI1, hI2,
    ← lintegral_union hS2m hdisj12]
  exact (setLIntegral_congr hae2).symm

/-- The code's log-Jacobian `lj = ln λ + log(span)` (`marginal.py:390`), `span = ln p_max - ln p_0`.
Proof plan: `grazeJac`, `Real.log_mul` (`exp_pos`, `span > 0` from `p_0 < p_max`), `Real.log_exp`,
`Real.log_div` (`r0Graze > 0`). -/
theorem log_grazeJac {plo phi L : ℝ} (hlo : 0 < plo) (hL : L < Real.log (2 * phi ^ 2))
    (hlohi : plo < phi) :
    Real.log (grazeJac plo phi L) =
      L + Real.log (Real.log phi - Real.log (r0Graze plo L)) := by
  have hphi : 0 < phi := by linarith
  have hexp : exp L < 2 * phi ^ 2 := (Real.lt_log_iff_exp_lt (by positivity)).mp hL
  have hsq : √(exp L / 2) < phi := by
    rw [Real.sqrt_lt' hphi]
    linarith
  have hr0pos : 0 < r0Graze plo L := lt_of_lt_of_le hlo (le_max_right _ _)
  have hr0lt : r0Graze plo L < phi := max_lt hsq hlohi
  have hratio : 1 < phi / r0Graze plo L := (one_lt_div hr0pos).mpr hr0lt
  have hlogpos : 0 < Real.log (phi / r0Graze plo L) := Real.log_pos hratio
  unfold grazeJac
  rw [Real.log_mul (exp_pos L).ne' hlogpos.ne', Real.log_exp,
    Real.log_div hphi.ne' hr0pos.ne']

end Pizzetti.Fit
