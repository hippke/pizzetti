import Mathlib
import Pizzetti.Fit.Defs

/-!
# Equivalence of the cone prior to Kipping's prior (item 3)

Fit paper `/astro/papers/pizzetti_fit/paper.tex`:
* App. A (`app:kipping`), lines 1105-1120: Kipping's `(q_1,q_2) ↦ (u_1,u_2)` (uniform in `q` ⟺
  uniform on the `u`-triangle), the linear map to the ratios `(c_0/c_2, c_1/c_2)` (density 2 on the
  ratio triangle of area 1/2), `d³c = c_2² dc_2 d(c_0/c_2) d(c_1/c_2)`, `df_0 = (f_0/c_2) dc_2`,
  hence
  `df_0 d(c_0/c_2) d(c_1/c_2) = (f_0/c_2³) d³c` (Eq. `weight`, line 318).
* Lines 1119-1120: the Kish efficiency `84%` of the weight at fixed `f_0` (here exactly `90/107`).
* Sect. 7, lines 1036-1044: evidence `(2/Δf_0) ∫ π ∫_𝒞 L w d³c dθ` for a uniform baseline prior of
  width `Δf_0`; lines 862-865: direct integration constant `2(2π)^{3/2}` (that part, which needs the
  Gaussian integral, is `direct_integration_constant` in `Pizzetti/Fit/Marg.lean`).
* Sect. 3.2 lines 262-266: Kipping's map `(v_1, v_2) = (√q_1 q_2, 1 - √q_1)`, i.e.
  `u_1 = 2√q_1 q_2`, `u_2 = √q_1 (1 - 2q_2)` (Kipping 2013, Eqs. 15-16).

Code: `marginal.py:1092-1096` (`logw = log f0 - K log I1`), `marginal.py:1236-1243` (`b0 = c0/c2`,
`b1 = c1/c2`, `u1 = 2(1 - b1)`, `u2 = 1 - u1 - b0`, `logw = log f0 - 3 log c2`),
`marginal.py:1617-1636` (`_lnz_from_ld`: `+ ln 2`, "uniform density on the triangle of beta0, beta1,
of area 1/2"); check script `/astro/pizzetti/paper_work/scripts/revision/eq6.py`.

All triangles are open (they differ from the closed ones of the paper by null sets).
-/

noncomputable section

open MeasureTheory Real Set
open scoped ENNReal

namespace Pizzetti.Fit

/-- Kipping's map `u_1 = 2√q_1 q_2`, `u_2 = √q_1 (1 - 2q_2)` (lines 262-266). -/
def kipU (q : ℝ × ℝ) : ℝ × ℝ :=
  (2 * √q.1 * q.2, √q.1 * (1 - 2 * q.2))

/-- Kipping's (open) triangle `u_1 > 0`, `u_1 + u_2 < 1`, `u_1 + 2u_2 > 0` (lines 210-213). -/
def kipTriangle : Set (ℝ × ℝ) :=
  {u | 0 < u.1 ∧ u.1 + u.2 < 1 ∧ 0 < u.1 + 2 * u.2}

/-- The (open) triangle of ratios `0 < c_0/c_2 < c_1/c_2 < 1` (line 263, line 1112). -/
def ratioTriangle : Set (ℝ × ℝ) :=
  {r | 0 < r.1 ∧ r.1 < r.2 ∧ r.2 < 1}

/-- Ratios from `u` by Eq. (`bern`): `c_0/c_2 = 1 - u_1 - u_2`, `c_1/c_2 = 1 - u_1/2`. -/
def ratiosOfU (u : ℝ × ℝ) : ℝ × ℝ :=
  (1 - u.1 - u.2, 1 - u.1 / 2)

/-- `u` from the ratios (code `marginal.py:1237-1238`: `u1 = 2(1 - b1)`, `u2 = 1 - u1 - b0`). -/
def uOfRatios (r : ℝ × ℝ) : ℝ × ℝ :=
  (2 * (1 - r.2), 1 - 2 * (1 - r.2) - r.1)

/-- The coefficient vector with baseline `f_0` and ratios `r`:
`c = (f_0 / s(r)) (r_0, r_1, 1)`, `s(r) = r_0/6 + r_1/3 + 1/2` (lines 1113-1114). -/
def cOfRatios (f0 : ℝ) (r : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (f0 / baseFlux r.1 r.2 1) • WithLp.toLp 2 ![r.1, r.2, 1]

/-- The coefficient vector of Kipping's parameters `(q_1, q_2)` and the baseline `f_0`. -/
def cOfKipping (q : ℝ × ℝ) (f0 : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  cOfRatios f0 (ratiosOfU (kipU q))

/-- The 2×2 linear map with matrix `[[a, b], [c, d]]` on `ℝ × ℝ`. -/
private def kipLin2 (a b c d : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![a, b; c, d])

private lemma kipLin2_apply (a b c d x y : ℝ) :
    kipLin2 a b c d (x, y) = (a * x + b * y, c * x + d * y) := by
  simp [kipLin2]

private lemma kipLin2_det (a b c d : ℝ) : (kipLin2 a b c d).det = a * d - b * c := by
  simp [kipLin2, Matrix.det_fin_two_of]

/-- The derivative of Kipping's map at `q` (rows `∂u_1, ∂u_2`, columns `∂q_1, ∂q_2`). -/
private def kipDeriv (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  kipLin2 (q.2 / √q.1) (2 * √q.1) ((1 - 2 * q.2) / (2 * √q.1)) (-(2 * √q.1))

/-- The two coordinate maps are inverse. Proof plan: `ext <;> simp [ratiosOfU, uOfRatios]; ring`. -/
theorem ratiosOfU_uOfRatios (r : ℝ × ℝ) : ratiosOfU (uOfRatios r) = r := by
  obtain ⟨r1, r2⟩ := r
  simp only [ratiosOfU, uOfRatios, Prod.mk.injEq]
  constructor <;> ring

/-- `f_0` of `cOfRatios f0 r` is `f0` (line 1114: at fixed ratios `f_0 ∝ c_2`).
Proof plan: unfold; `PiLp.smul_apply`, `Matrix.cons_val_*`; `field_simp`. -/
theorem baseFlux_cOfRatios (f0 : ℝ) {r : ℝ × ℝ} (hr : baseFlux r.1 r.2 1 ≠ 0) :
    baseFlux (cOfRatios f0 r 0) (cOfRatios f0 r 1) (cOfRatios f0 r 2) = f0 := by
  have h0 : cOfRatios f0 r 0 = (f0 / baseFlux r.1 r.2 1) * r.1 := by simp [cOfRatios]
  have h1 : cOfRatios f0 r 1 = (f0 / baseFlux r.1 r.2 1) * r.2 := by simp [cOfRatios]
  have h2 : cOfRatios f0 r 2 = (f0 / baseFlux r.1 r.2 1) * 1 := by simp [cOfRatios]
  rw [h0, h1, h2]
  have key : baseFlux (f0 / baseFlux r.1 r.2 1 * r.1) (f0 / baseFlux r.1 r.2 1 * r.2)
      (f0 / baseFlux r.1 r.2 1 * 1) = f0 / baseFlux r.1 r.2 1 * baseFlux r.1 r.2 1 := by
    unfold baseFlux
    ring
  rw [key, div_mul_cancel₀ f0 hr]

/-- Kipping's map sends the open unit square onto the open triangle (line 1110).
Proof plan: (⊆) `√q_1 ∈ (0,1)`: `u_1 + u_2 = √q_1`, `u_1 + 2u_2 = 2√q_1(1-q_2)`. (⊇) preimage
`q_1 = (u_1+u_2)²`, `q_2 = u_1 / (2(u_1+u_2))` (`Real.sqrt_sq`). -/
theorem image_kipU : kipU '' (Ioo 0 1 ×ˢ Ioo 0 1) = kipTriangle := by
  ext u
  constructor
  · rintro ⟨⟨q1, q2⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
    have hs1 : 0 < √q1 := Real.sqrt_pos.2 h1
    have hs2 : √q1 < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using h2
    have e1 : 2 * √q1 * q2 + √q1 * (1 - 2 * q2) = √q1 := by ring
    have e2 : 2 * √q1 * q2 + 2 * (√q1 * (1 - 2 * q2)) = 2 * √q1 * (1 - q2) := by ring
    simp only [kipU, kipTriangle, Set.mem_setOf_eq]
    refine ⟨mul_pos (mul_pos two_pos hs1) h3, by linarith, ?_⟩
    rw [e2]
    exact mul_pos (mul_pos two_pos hs1) (by linarith)
  · rintro ⟨hu1, hu2, hu3⟩
    have hs : 0 < u.1 + u.2 := by linarith
    refine ⟨((u.1 + u.2) ^ 2, u.1 / (2 * (u.1 + u.2))), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
    · exact pow_pos hs 2
    · nlinarith
    · exact div_pos hu1 (by linarith)
    · rw [div_lt_one (by linarith)]
      linarith
    · have hsq : √((u.1 + u.2) ^ 2) = u.1 + u.2 := Real.sqrt_sq hs.le
      show kipU ((u.1 + u.2) ^ 2, u.1 / (2 * (u.1 + u.2))) = u
      unfold kipU
      simp only [hsq]
      ext
      · field_simp
      · field_simp
        ring

/-- Uniform in `(q_1,q_2)` ⟺ uniform on Kipping's triangle (line 1110):
`|∂(u_1,u_2)/∂(q_1,q_2)| = 1`
(the determinant is `-2q_2 - (1 - 2q_2) = -1`).
Proof plan: `image_kipU`, then `lintegral_image_eq_lintegral_abs_det_fderiv_mul volume` on
`E = ℝ × ℝ` with `s = Ioo 0 1 ×ˢ Ioo 0 1` (open, measurable), `f' q` the matrix
`[[q_2/√q_1, 2√q_1], [(1-2q_2)/(2√q_1), -2√q_1]]` as a `ContinuousLinearMap` (build with
`ContinuousLinearMap.prod`, `fst`, `snd`), derivative from `Real.hasDerivAt_sqrt` and
`HasFDerivAt.prodMk`; `LinearMap.det` via `LinearMap.det_toMatrix` in the basis
`Basis.finTwoProd`, value `-1`, `|-1| = 1`; injectivity from the explicit inverse. -/
private lemma hasFDerivAt_kipU (q : ℝ × ℝ) (hq : 0 < q.1) : HasFDerivAt kipU (kipDeriv q) q := by
  have hs : HasDerivAt (fun x : ℝ => √x) (1 / (2 * √q.1)) q.1 := Real.hasDerivAt_sqrt hq.ne'
  have hsq : HasFDerivAt (fun p : ℝ × ℝ => √p.1)
      ((1 / (2 * √q.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hs.comp_hasFDerivAt q hasFDerivAt_fst
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => 2 * √p.1 * p.2) _ q :=
    (hsq.const_mul 2).mul hasFDerivAt_snd
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => √p.1 * (1 - 2 * p.2)) _ q :=
    hsq.mul ((hasFDerivAt_const (1 : ℝ) q).sub (hasFDerivAt_snd.const_mul 2))
  refine (h1.prodMk h2).congr_fderiv ?_
  have hq0 : √q.1 ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  refine ContinuousLinearMap.ext fun ⟨x, y⟩ => Prod.ext ?_ ?_
  · simp [kipDeriv, kipLin2_apply]
    field_simp
    ring
  · simp [kipDeriv, kipLin2_apply]
    field_simp
    ring

private lemma kipDeriv_det (q : ℝ × ℝ) (hq : 0 < q.1) : (kipDeriv q).det = -1 := by
  have hq0 : √q.1 ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  rw [kipDeriv, kipLin2_det]
  field_simp
  ring

theorem lintegral_kipU (g : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ q in Ioo 0 1 ×ˢ Ioo 0 1, g (kipU q) = ∫⁻ u in kipTriangle, g u := by
  have hs : MeasurableSet (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hd : ∀ q ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1,
      HasFDerivWithinAt kipU (kipDeriv q) (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) q := by
    intro q hq
    exact (hasFDerivAt_kipU q hq.1.1).hasFDerivWithinAt
  have hinj : InjOn kipU (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) := by
    rintro ⟨a1, a2⟩ ⟨⟨ha1, -⟩, -⟩ ⟨b1, b2⟩ ⟨⟨hb1, -⟩, -⟩ heq
    simp only [kipU, Prod.mk.injEq] at heq
    obtain ⟨e1, e2⟩ := heq
    have ka : 2 * √a1 * a2 + √a1 * (1 - 2 * a2) = √a1 := by ring
    have kb : 2 * √b1 * b2 + √b1 * (1 - 2 * b2) = √b1 := by ring
    have hsab : √a1 = √b1 := by linear_combination kb - ka + e1 + e2
    have hab : a1 = b1 := (Real.sqrt_inj ha1.le hb1.le).1 hsab
    have hne : 2 * √b1 ≠ 0 := by have := Real.sqrt_pos.2 hb1; positivity
    have h2 : a2 = b2 := by
      rw [hab] at e1
      exact mul_left_cancel₀ hne e1
    rw [hab, h2]
  have key := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hd hinj g
  rw [image_kipU] at key
  rw [key]
  refine setLIntegral_congr_fun hs (fun q hq => ?_)
  rw [kipDeriv_det q hq.1.1, abs_neg, abs_one, ENNReal.ofReal_one, one_mul]

/-- Uniform on the `u`-triangle ⟺ density 2 on the ratio triangle (line 1111; code
`marginal.py:1621`, `+ ln 2`): the affine map `uOfRatios` has `|det| = 2`.
Proof plan: `uOfRatios '' ratioTriangle = kipTriangle` (explicit inverse `ratiosOfU`); then
`lintegral_image_eq_lintegral_abs_det_fderiv_mul` with the constant derivative
`[[0, -2], [-1, 2]]` (determinant `-2`). -/
private lemma image_uOfRatios : uOfRatios '' ratioTriangle = kipTriangle := by
  ext u
  constructor
  · rintro ⟨⟨r1, r2⟩, ⟨h1, h2, h3⟩, rfl⟩
    simp only [uOfRatios, kipTriangle, Set.mem_setOf_eq]
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hu1, hu2, hu3⟩
    refine ⟨ratiosOfU u, ⟨by simp only [ratiosOfU]; linarith, ?_, ?_⟩, ?_⟩
    · simp only [ratiosOfU]
      linarith
    · simp only [ratiosOfU]
      linarith
    · simp only [ratiosOfU, uOfRatios]
      ext
      · simp
        ring
      · simp
        ring

private lemma hasFDerivAt_uOfRatios (r : ℝ × ℝ) : HasFDerivAt uOfRatios (kipLin2 0 (-2) (-1) 2) r := by
  have haff : uOfRatios = fun p : ℝ × ℝ => (2, -1) + kipLin2 0 (-2) (-1) 2 p := by
    funext p
    obtain ⟨x, y⟩ := p
    simp only [uOfRatios, kipLin2_apply, Prod.mk_add_mk]
    congr 1 <;> ring
  rw [haff]
  exact (kipLin2 0 (-2) (-1) 2).hasFDerivAt.const_add (2, -1)

theorem lintegral_uOfRatios (g : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ u in kipTriangle, g u = 2 * ∫⁻ r in ratioTriangle, g (uOfRatios r) := by
  have hT : MeasurableSet ratioTriangle := by
    have e : ratioTriangle = {r : ℝ × ℝ | 0 < r.1} ∩ ({r | r.1 < r.2} ∩ {r | r.2 < 1}) := rfl
    rw [e]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const))
  have hd : ∀ r ∈ ratioTriangle,
      HasFDerivWithinAt uOfRatios (kipLin2 0 (-2) (-1) 2) ratioTriangle r :=
    fun r _ => (hasFDerivAt_uOfRatios r).hasFDerivWithinAt
  have hinj : InjOn uOfRatios ratioTriangle := by
    intro a _ b _ h
    have := congrArg ratiosOfU h
    rwa [ratiosOfU_uOfRatios, ratiosOfU_uOfRatios] at this
  have key := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hT hd hinj g
  have hdet : ENNReal.ofReal |(kipLin2 0 (-2) (-1) 2).det| = 2 := by
    rw [kipLin2_det]
    norm_num
  rw [image_uOfRatios] at key
  rw [key]
  simp only [hdet]
  rw [lintegral_const_mul' 2 _ (by norm_num)]

private lemma measurableSet_ratioTriangle : MeasurableSet ratioTriangle := by
  have e : ratioTriangle = {r : ℝ × ℝ | 0 < r.1} ∩ ({r | r.1 < r.2} ∩ {r | r.2 < 1}) := rfl
  rw [e]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const))

private lemma baseFlux_pos_of_ratioTriangle {r : ℝ × ℝ} (hr : r ∈ ratioTriangle) :
    0 < baseFlux r.1 r.2 1 := by
  obtain ⟨h1, h2, h3⟩ := hr
  unfold baseFlux
  linarith

/-- The open cone `0 < c_0 < c_1 < c_2` (the image of the cone map). -/
private def coneOpen : Set (EuclideanSpace ℝ (Fin 3)) :=
  {c | 0 < c 0 ∧ c 0 < c 1 ∧ c 1 < c 2}

/-- The domain `(f_0, r_0, r_1)` of the cone map: `f_0 > 0`, `(r_0, r_1)` in the ratio triangle. -/
private def coneS : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | 0 < p 0 ∧ (p 1, p 2) ∈ ratioTriangle}

/-- The cone map `(f_0, r_0, r_1) ↦ c = cOfRatios f_0 (r_0, r_1)`. -/
private def coneMap (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  cOfRatios (p 0) (p 1, p 2)

/-- The denominator `s = r_0/6 + r_1/3 + 1/2` of the cone map. -/
private def ratS (p : EuclideanSpace ℝ (Fin 3)) : ℝ := p 1 / 6 + p 2 / 3 + 1 / 2

/-- Jacobian matrix of the cone map (columns `∂/∂f_0`, `∂/∂r_0`, `∂/∂r_1`). -/
private def jacM (p : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![p 1 / ratS p, p 0 / ratS p - p 0 * p 1 / (6 * ratS p ^ 2), -(p 0 * p 1) / (3 * ratS p ^ 2);
    p 2 / ratS p, -(p 0 * p 2) / (6 * ratS p ^ 2), p 0 / ratS p - p 0 * p 2 / (3 * ratS p ^ 2);
    1 / ratS p, -p 0 / (6 * ratS p ^ 2), -p 0 / (3 * ratS p ^ 2)]

/-- The linear part `q ↦ (q_1, q_2, 0)` of the vector `(1, q_1, q_2)`. -/
private def shiftCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (!![(0:ℝ), 1, 0; 0, 0, 1; 0, 0, 0]))

/-- The derivative of the cone map as a continuous linear map. -/
private def dConeMap (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (jacM p))

/-- The coordinate functional `c ↦ c_i` on `ℝ³`. -/
private def pr3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i

private lemma det_dConeMap (p : EuclideanSpace ℝ (Fin 3)) (hp : 0 < p 0) (hs : ratS p ≠ 0) :
    (dConeMap p).det = p 0 ^ 2 / ratS p ^ 3 := by
  unfold dConeMap
  rw [LinearMap.det_toContinuousLinearMap, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.det_toLin, Matrix.det_fin_three]
  simp only [jacM, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
    Matrix.head_fin_const, Matrix.tail_cons]
  field_simp
  ring

private lemma hasFDerivAt_coneMap (p : EuclideanSpace ℝ (Fin 3)) (hs : ratS p ≠ 0) :
    HasFDerivAt coneMap (dConeMap p) p := by
  have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q 0) (pr3 0) p :=
    (pr3 0).hasFDerivAt
  have hL : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => (1 / 6 : ℝ) * q 1 + (1 / 3 : ℝ) * q 2)
      ((1 / 6 : ℝ) • pr3 1 + (1 / 3 : ℝ) • pr3 2) p :=
    ((1 / 6 : ℝ) • pr3 1 + (1 / 3 : ℝ) • pr3 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hS : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => ratS q)
      ((1 / 6 : ℝ) • pr3 1 + (1 / 3 : ℝ) • pr3 2) p := by
    have h : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => (1 / 2 : ℝ) +
        ((1 / 6 : ℝ) * q 1 + (1 / 3 : ℝ) * q 2))
        ((1 / 6 : ℝ) • pr3 1 + (1 / 3 : ℝ) • pr3 2) p := hL.const_add _
    have hfun : (fun q : EuclideanSpace ℝ (Fin 3) => ratS q) = fun q =>
        (1 / 2 : ℝ) + ((1 / 6 : ℝ) * q 1 + (1 / 3 : ℝ) * q 2) := by
      funext q
      simp only [ratS]
      ring
    rw [hfun]
    exact h
  have hInv := (hasFDerivAt_inv hs).comp p hS
  have hA := h0.mul hInv
  have hVl : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => (WithLp.toLp 2 ![q 1, q 2, 1] :
      EuclideanSpace ℝ (Fin 3))) shiftCLM p := by
    have h : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) =>
        (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3)) + shiftCLM q) shiftCLM p :=
      HasFDerivAt.const_add _ shiftCLM.hasFDerivAt
    have hfun : (fun q : EuclideanSpace ℝ (Fin 3) => (WithLp.toLp 2 ![q 1, q 2, 1] :
        EuclideanSpace ℝ (Fin 3))) = fun q =>
        (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3)) + shiftCLM q := by
      funext q
      ext i
      fin_cases i <;> simp [shiftCLM, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
    rw [hfun]
    exact h
  have hP := hA.smul hVl
  refine hP.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun x => ?_
  ext i
  fin_cases i <;> simp [dConeMap, jacM, shiftCLM, pr3, ratS, Matrix.toEuclideanLin, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three] <;> field_simp <;> ring

private lemma volume_hyperplane_zero (φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (hφ : φ ≠ 0) :
    volume {c : EuclideanSpace ℝ (Fin 3) | φ c = 0} = 0 := by
  have hset : {c : EuclideanSpace ℝ (Fin 3) | φ c = 0} =
      ((LinearMap.ker φ.toLinearMap : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) := rfl
  rw [hset]
  apply Measure.addHaar_submodule
  intro htop
  apply hφ
  refine ContinuousLinearMap.ext fun x => ?_
  have hx : x ∈ LinearMap.ker φ.toLinearMap := by
    rw [htop]
    exact Submodule.mem_top
  simpa using hx

private lemma cone_diff_coneOpen_null : volume (cone \ coneOpen) = 0 := by
  have h0 : volume {c : EuclideanSpace ℝ (Fin 3) | pr3 0 c = 0} = 0 := by
    apply volume_hyperplane_zero
    intro h
    have := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (EuclideanSpace.single 0 1)) h
    simp [pr3] at this
  have h1 : volume {c : EuclideanSpace ℝ (Fin 3) | (pr3 0 - pr3 1) c = 0} = 0 := by
    apply volume_hyperplane_zero
    intro h
    have := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (EuclideanSpace.single 0 1)) h
    simp [pr3] at this
  have h2 : volume {c : EuclideanSpace ℝ (Fin 3) | (pr3 1 - pr3 2) c = 0} = 0 := by
    apply volume_hyperplane_zero
    intro h
    have := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (EuclideanSpace.single 1 1)) h
    simp [pr3] at this
  refine measure_mono_null ?_ (measure_union_null (measure_union_null h0 h1) h2)
  intro c hc
  obtain ⟨⟨k0, k1, k2⟩, hn⟩ := hc
  have hcase : c 0 = 0 ∨ c 0 = c 1 ∨ c 1 = c 2 := by
    by_contra hcon
    push_neg at hcon
    apply hn
    exact ⟨lt_of_le_of_ne k0 (Ne.symm hcon.1), lt_of_le_of_ne k1 hcon.2.1,
      lt_of_le_of_ne k2 hcon.2.2⟩
  rcases hcase with h | h | h
  · left; left
    show pr3 0 c = 0
    simp [pr3, h]
  · left; right
    show (pr3 0 - pr3 1) c = 0
    simp [pr3, h]
  · right
    show (pr3 1 - pr3 2) c = 0
    simp [pr3, h]

private lemma coneS_pos {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ coneS) :
    0 < p 0 ∧ 0 < p 1 ∧ p 1 < p 2 ∧ p 2 < 1 := by
  obtain ⟨hp0, hT⟩ := hp
  have t1 : 0 < p 1 := hT.1
  have t2 : p 1 < p 2 := hT.2.1
  have t3 : p 2 < 1 := hT.2.2
  exact ⟨hp0, t1, t2, t3⟩

private lemma ratS_pos {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ coneS) : 0 < ratS p := by
  obtain ⟨h0, h1, h2, -⟩ := coneS_pos hp
  unfold ratS
  linarith

private lemma measurableSet_coneS : MeasurableSet coneS := by
  have m0 : Measurable (fun p : EuclideanSpace ℝ (Fin 3) => p 0) := (pr3 0).continuous.measurable
  have m1 : Measurable (fun p : EuclideanSpace ℝ (Fin 3) => p 1) := (pr3 1).continuous.measurable
  have m2 : Measurable (fun p : EuclideanSpace ℝ (Fin 3) => p 2) := (pr3 2).continuous.measurable
  have e : coneS = {p : EuclideanSpace ℝ (Fin 3) | 0 < p 0} ∩
      ((fun p : EuclideanSpace ℝ (Fin 3) => (p 1, p 2)) ⁻¹' ratioTriangle) := rfl
  rw [e]
  exact (measurableSet_lt measurable_const m0).inter
    ((measurableSet_ratioTriangle).preimage (m1.prodMk m2))

private lemma coneMap_apply_zero (p : EuclideanSpace ℝ (Fin 3)) :
    coneMap p 0 = p 0 / baseFlux (p 1) (p 2) 1 * p 1 := by
  simp [coneMap, cOfRatios]

private lemma coneMap_apply_one (p : EuclideanSpace ℝ (Fin 3)) :
    coneMap p 1 = p 0 / baseFlux (p 1) (p 2) 1 * p 2 := by
  simp [coneMap, cOfRatios]

private lemma coneMap_apply_two (p : EuclideanSpace ℝ (Fin 3)) :
    coneMap p 2 = p 0 / baseFlux (p 1) (p 2) 1 := by
  simp [coneMap, cOfRatios]

private lemma image_coneS : coneMap '' coneS = coneOpen := by
  ext c
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨h0, h1, h2, h3⟩ := coneS_pos hp
    have hs : 0 < baseFlux (p 1) (p 2) 1 := by
      have := ratS_pos hp
      unfold ratS at this
      unfold baseFlux
      linarith
    have hk : 0 < p 0 / baseFlux (p 1) (p 2) 1 := div_pos h0 hs
    refine ⟨?_, ?_, ?_⟩
    · rw [coneMap_apply_zero]; exact mul_pos hk h1
    · rw [coneMap_apply_zero, coneMap_apply_one]
      exact mul_lt_mul_of_pos_left h2 hk
    · rw [coneMap_apply_one, coneMap_apply_two]
      have : p 2 * (p 0 / baseFlux (p 1) (p 2) 1) < 1 * (p 0 / baseFlux (p 1) (p 2) 1) :=
        mul_lt_mul_of_pos_right h3 hk
      linarith
  · rintro ⟨h0, h1, h2⟩
    have hc2 : 0 < c 2 := by linarith
    have hpos : 0 < baseFlux (c 0) (c 1) (c 2) := by
      unfold baseFlux
      linarith
    let p : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![baseFlux (c 0) (c 1) (c 2), c 0 / c 2, c 1 / c 2]
    have hp0 : p 0 = baseFlux (c 0) (c 1) (c 2) := rfl
    have hp1 : p 1 = c 0 / c 2 := rfl
    have hp2 : p 2 = c 1 / c 2 := rfl
    have hT : (p 1, p 2) ∈ ratioTriangle := by
      rw [hp1, hp2]
      refine ⟨div_pos (by linarith) hc2, div_lt_div_of_pos_right (by linarith) hc2, ?_⟩
      rw [div_lt_one hc2]
      exact h2
    refine ⟨p, ⟨by rw [hp0]; exact hpos, hT⟩, ?_⟩
    ext i
    fin_cases i
    · show coneMap p 0 = c 0
      rw [coneMap_apply_zero, hp0, hp1, hp2]
      have hB : baseFlux (c 0 / c 2) (c 1 / c 2) 1 = baseFlux (c 0) (c 1) (c 2) / c 2 := by
        unfold baseFlux
        field_simp
      rw [hB]
      field_simp
    · show coneMap p 1 = c 1
      rw [coneMap_apply_one, hp0, hp1, hp2]
      have hB : baseFlux (c 0 / c 2) (c 1 / c 2) 1 = baseFlux (c 0) (c 1) (c 2) / c 2 := by
        unfold baseFlux
        field_simp
      rw [hB]
      field_simp
    · show coneMap p 2 = c 2
      rw [coneMap_apply_two, hp0, hp1, hp2]
      have hB : baseFlux (c 0 / c 2) (c 1 / c 2) 1 = baseFlux (c 0) (c 1) (c 2) / c 2 := by
        unfold baseFlux
        field_simp
      rw [hB]
      field_simp

/-- Splitting `Fin 3 → ℝ` as `(x_1, x_2), x_0`: a measurable equivalence onto `(ℝ × ℝ) × ℝ`. -/
private def coneGall : (Fin 3 → ℝ) ≃ᵐ (ℝ × ℝ) × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow).trans
      MeasurableEquiv.prodComm)

private lemma coneGall_mp : MeasurePreserving coneGall volume volume := by
  have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) 0
  have h2 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)
      (volume : Measure (ℝ × (Fin 2 → ℝ))) (volume : Measure (ℝ × (ℝ × ℝ))) :=
    (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
  have h3 : MeasurePreserving (MeasurableEquiv.prodComm)
      (volume : Measure (ℝ × (ℝ × ℝ))) (volume : Measure ((ℝ × ℝ) × ℝ)) := by
    rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.volume_eq_prod (ℝ × ℝ) ℝ]
    exact Measure.measurePreserving_swap
  exact h3.comp (h2.comp h1)

private lemma coneGall_symm_apply (x : (ℝ × ℝ) × ℝ) :
    coneGall.symm x = ![x.2, x.1.1, x.1.2] := by
  rw [MeasurableEquiv.symm_apply_eq]
  obtain ⟨⟨a, b⟩, f⟩ := x
  rfl

/-- The map `(a, b), f ↦ (f, a, b)` from `(ℝ × ℝ) × ℝ` to `ℝ³`, measure preserving. -/
private def coneE (x : (ℝ × ℝ) × ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (coneGall.symm x)

private lemma coneE_mp : MeasurePreserving coneE volume volume :=
  (PiLp.volume_preserving_toLp (Fin 3)).comp (MeasurePreserving.symm coneGall coneGall_mp)

private lemma coneE_preimage_coneS : coneE ⁻¹' coneS = ratioTriangle ×ˢ Ioi 0 := by
  ext x
  constructor
  · rintro ⟨h0, hT⟩
    exact ⟨hT, h0⟩
  · rintro ⟨hT, h0⟩
    exact ⟨h0, hT⟩

private lemma coneMap_coneE (x : (ℝ × ℝ) × ℝ) : coneMap (coneE x) = cOfRatios x.2 x.1 := rfl

private lemma coneMap_inv {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ coneS) :
    p 0 = baseFlux (coneMap p 0) (coneMap p 1) (coneMap p 2) ∧
      p 1 = coneMap p 0 / coneMap p 2 ∧ p 2 = coneMap p 1 / coneMap p 2 := by
  have hB : baseFlux (p 1) (p 2) 1 ≠ 0 := (ratS_pos hp).ne'
  have h0 : p 0 ≠ 0 := (coneS_pos hp).1.ne'
  refine ⟨(baseFlux_cOfRatios (p 0) hB).symm, ?_, ?_⟩
  · rw [coneMap_apply_zero, coneMap_apply_two]
    field_simp
  · rw [coneMap_apply_one, coneMap_apply_two]
    field_simp

private lemma coneMap_injOn : InjOn coneMap coneS := by
  intro p hp q hq h
  obtain ⟨a0, a1, a2⟩ := coneMap_inv hp
  obtain ⟨b0, b1, b2⟩ := coneMap_inv hq
  rw [h] at a0 a1 a2
  ext i
  fin_cases i
  · exact a0.trans b0.symm
  · exact a1.trans b1.symm
  · exact a2.trans b2.symm

private lemma kippingWeight_mul_det (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ coneS) :
    kippingWeight (coneMap p) * |(dConeMap p).det| = 1 := by
  have hs : ratS p ≠ 0 := (ratS_pos hp).ne'
  have hp0 : 0 < p 0 := (coneS_pos hp).1
  have hdet := det_dConeMap p hp0 hs
  have hpos : 0 < p 0 ^ 2 / ratS p ^ 3 := div_pos (pow_pos hp0 2) (pow_pos (ratS_pos hp) 3)
  rw [hdet, abs_of_pos hpos]
  have hw : kippingWeight (coneMap p) = p 0 / (p 0 / ratS p) ^ 3 := by
    unfold kippingWeight
    rw [← (coneMap_inv hp).1, coneMap_apply_two]
    rfl
  rw [hw]
  field_simp

private lemma integrand_pointwise (g : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) (p : EuclideanSpace ℝ (Fin 3))
    (hp : p ∈ coneS) :
    ENNReal.ofReal |(dConeMap p).det| *
        (ENNReal.ofReal (kippingWeight (coneMap p)) * g (coneMap p)) = g (coneMap p) := by
  have hw := kippingWeight_mul_det p hp
  have h1 : ENNReal.ofReal |(dConeMap p).det| * ENNReal.ofReal (kippingWeight (coneMap p)) = 1 := by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_comm, hw, ENNReal.ofReal_one]
  rw [← mul_assoc, h1, one_mul]

/-- The volume element of App. A (lines 1112-1115): `d³c = c_2² dc_2 dr`, `df_0 = (f_0/c_2) dc_2`,
so `w(c) d³c = df_0 dr` with `w = f_0/c_2³` (Eq. `weight`).
Proof plan: the map `Φ(f_0, r) = cOfRatios f_0 r` on `Ioi 0 ×ˢ ratioTriangle` is injective with
inverse `c ↦ (baseFlux c, c_0/c_2, c_1/c_2)` and image the open cone `0 < c_0 < c_1 < c_2`
(`cone` minus three null hyperplanes: `Measure.addHaar_submodule`); its Jacobian determinant is
`c_2³/f_0 = f_0²/s(r)³` (numerically checked, `check1.py`). Transfer `EuclideanSpace ℝ (Fin 3)` to
`ℝ × ℝ × ℝ` with `PiLp.volume_preserving_ofLp` and
`MeasureTheory.volume_preserving_finTwoArrow`-style
equivalences (`MeasurableEquiv.piFinSuccAbove`), apply
`lintegral_image_eq_lintegral_abs_det_fderiv_mul`, cancel `w(Φ(f_0,r)) · c_2³/f_0 = 1`, and finish
with `lintegral_prod` (Tonelli, `Measure.prod_restrict`, `Measure.volume_eq_prod`). -/
theorem lintegral_cone_weight (g : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ c in cone, ENNReal.ofReal (kippingWeight c) * g c =
      ∫⁻ r in ratioTriangle, ∫⁻ f0 in Ioi 0, g (cOfRatios f0 r) := by
  have hae : cone =ᵐ[volume] coneOpen := by
    rw [ae_eq_set]
    refine ⟨cone_diff_coneOpen_null, ?_⟩
    have hsub : coneOpen ⊆ cone := fun c hc => ⟨hc.1.le, hc.2.1.le, hc.2.2.le⟩
    rw [Set.sdiff_eq_empty.2 hsub, measure_empty]
  rw [Measure.restrict_congr_set hae, ← image_coneS]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_coneS
    (fun p hp => (hasFDerivAt_coneMap p (ratS_pos hp).ne').hasFDerivWithinAt) coneMap_injOn
    (fun c => ENNReal.ofReal (kippingWeight c) * g c)]
  rw [setLIntegral_congr_fun measurableSet_coneS (fun p hp => integrand_pointwise g p hp)]
  have hmeasC : Measurable coneMap := by
    unfold coneMap cOfRatios baseFlux
    fun_prop
  have hmeasG : Measurable (fun p => g (coneMap p)) := hg.comp hmeasC
  rw [← coneE_mp.setLIntegral_comp_preimage measurableSet_coneS hmeasG, coneE_preimage_coneS,
    Measure.volume_eq_prod (ℝ × ℝ) ℝ]
  have hF : Measurable (fun z : (ℝ × ℝ) × ℝ => g (coneMap (coneE z))) :=
    hmeasG.comp coneE_mp.measurable
  rw [setLIntegral_prod _ hF.aemeasurable]
  rfl

/-- App. A as one identity (lines 1108-1116): Kipping's prior (uniform `q` on the unit square) with
a flat baseline `f_0 > 0` equals `2 ×` the flat cone prior reweighted by `w(c)`.
Proof plan: `lintegral_kipU` (inner `f_0` integral as `g`, measurable by
`Measurable.lintegral_prod_right'`), `lintegral_uOfRatios`, `ratiosOfU_uOfRatios`,
`lintegral_cone_weight`. -/
theorem lintegral_kipping_prior (g : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ q in Ioo 0 1 ×ˢ Ioo 0 1, ∫⁻ f0 in Ioi 0, g (cOfKipping q f0) =
      2 * ∫⁻ c in cone, ENNReal.ofReal (kippingWeight c) * g c := by
  rw [lintegral_cone_weight g hg]
  refine (lintegral_kipU (fun u => ∫⁻ f0 in Ioi 0, g (cOfRatios f0 (ratiosOfU u)))).trans
    ((lintegral_uOfRatios _).trans ?_)
  congr 1
  refine setLIntegral_congr_fun measurableSet_ratioTriangle (fun r _ => ?_)
  simp only [ratiosOfU_uOfRatios]

/-- Evidence with a uniform baseline prior on `[a, b]` of width `Δf_0 = b - a` (lines 1036-1040):
`(1/Δf_0) ∫_q ∫_{f_0 ∈ [a,b]} L = (2/Δf_0) ∫_{𝒞, f_0(c) ∈ [a,b]} L w d³c`. The paper writes
`∫_𝒞`; it is exact with the restriction `f_0(c) ∈ [a,b]` (or for `L` negligible outside).
Proof plan: `lintegral_kipping_prior` with `g c = indicator {f_0(c) ∈ Icc a b} L`, the identity
`baseFlux_cOfRatios` (`s(r) > 0` on the ratio triangle), `setLIntegral_indicator`,
`lintegral_const_mul`. -/
theorem evidence_box {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (L : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) (hL : Measurable L) :
    ENNReal.ofReal (b - a)⁻¹ *
        ∫⁻ q in Ioo 0 1 ×ˢ Ioo 0 1, ∫⁻ f0 in Icc a b, L (cOfKipping q f0) =
      ENNReal.ofReal (2 / (b - a)) *
        ∫⁻ c in cone ∩ {c | baseFlux (c 0) (c 1) (c 2) ∈ Icc a b},
          ENNReal.ofReal (kippingWeight c) * L c := by
  have hmeasB : Measurable (fun c : EuclideanSpace ℝ (Fin 3) => baseFlux (c 0) (c 1) (c 2)) := by
    unfold baseFlux
    fun_prop
  have hA : MeasurableSet {c : EuclideanSpace ℝ (Fin 3) | baseFlux (c 0) (c 1) (c 2) ∈ Icc a b} :=
    hmeasB measurableSet_Icc
  set A := {c : EuclideanSpace ℝ (Fin 3) | baseFlux (c 0) (c 1) (c 2) ∈ Icc a b} with hAdef
  have hgm : Measurable (A.indicator L) := hL.indicator hA
  have key := lintegral_kipping_prior (A.indicator L) hgm
  have hLHS : ∀ q ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1,
      ∫⁻ f0 in Ioi 0, A.indicator L (cOfKipping q f0) = ∫⁻ f0 in Icc a b, L (cOfKipping q f0) := by
    intro q hq
    have hr : ratiosOfU (kipU q) ∈ ratioTriangle := by
      have hk : kipU q ∈ kipTriangle := by
        rw [← image_kipU]
        exact ⟨q, hq, rfl⟩
      rw [← image_uOfRatios] at hk
      obtain ⟨r, hr, hreq⟩ := hk
      rw [← hreq, ratiosOfU_uOfRatios]
      exact hr
    have hbf : ∀ f0 : ℝ,
        baseFlux (cOfKipping q f0 0) (cOfKipping q f0 1) (cOfKipping q f0 2) = f0 :=
      fun f0 => baseFlux_cOfRatios f0 (baseFlux_pos_of_ratioTriangle hr).ne'
    have hpt : ∀ f0 ∈ Ioi (0:ℝ), A.indicator L (cOfKipping q f0) =
        (Icc a b).indicator (fun f0 => L (cOfKipping q f0)) f0 := by
      intro f0 _
      by_cases h : f0 ∈ Icc a b
      · have hm : cOfKipping q f0 ∈ A := by
          show baseFlux _ _ _ ∈ Icc a b
          rw [hbf f0]
          exact h
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem h]
      · have hm : cOfKipping q f0 ∉ A := by
          show ¬ (baseFlux _ _ _ ∈ Icc a b)
          rw [hbf f0]
          exact h
        rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem h]
    have hsub : Icc a b ⊆ Ioi (0:ℝ) := fun x hx => lt_of_lt_of_le ha hx.1
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt, lintegral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.2 hsub]
  have hL2 : ∫⁻ q in Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1, ∫⁻ f0 in Icc a b, L (cOfKipping q f0) =
      ∫⁻ q in Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1, ∫⁻ f0 in Ioi 0, A.indicator L (cOfKipping q f0) :=
    setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
      (fun q hq => (hLHS q hq).symm)
  have hRHS : ∫⁻ c in cone, ENNReal.ofReal (kippingWeight c) * A.indicator L c =
      ∫⁻ c in cone ∩ A, ENNReal.ofReal (kippingWeight c) * L c := by
    have hpt : ∀ c, ENNReal.ofReal (kippingWeight c) * A.indicator L c =
        A.indicator (fun c => ENNReal.ofReal (kippingWeight c) * L c) c := by
      intro c
      by_cases h : c ∈ A
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    rw [lintegral_congr hpt, lintegral_indicator hA, Measure.restrict_restrict hA, Set.inter_comm]
  have h2 : ENNReal.ofReal (2 / (b - a)) = 2 * ENNReal.ofReal (b - a)⁻¹ := by
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  rw [hL2, key, ← hRHS, h2]
  ring

/-- Square-to-triangle map `(a, b) ↦ (ab, a)`; its image of `(0,1)²` is the ratio triangle. -/
private def ratioPsi (p : ℝ × ℝ) : ℝ × ℝ := (p.1 * p.2, p.1)

private lemma image_ratioPsi : ratioPsi '' (Ioo 0 1 ×ˢ Ioo 0 1) = ratioTriangle := by
  ext r
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩, rfl⟩
    simp only [ratioPsi, ratioTriangle, Set.mem_setOf_eq]
    refine ⟨mul_pos ha0 hb0, ?_, ha1⟩
    nlinarith
  · rintro ⟨hr0, hr1, hr2⟩
    have h2pos : 0 < r.2 := by linarith
    refine ⟨(r.2, r.1 / r.2), ⟨⟨h2pos, hr2⟩, ⟨div_pos hr0 h2pos, ?_⟩⟩, ?_⟩
    · rw [div_lt_one h2pos]
      exact hr1
    · simp only [ratioPsi]
      refine Prod.ext ?_ rfl
      show r.2 * (r.1 / r.2) = r.1
      field_simp

private lemma hasFDerivAt_ratioPsi (p : ℝ × ℝ) : HasFDerivAt ratioPsi (kipLin2 p.2 p.1 1 0) p := by
  have hf1 : HasFDerivAt (fun x : ℝ × ℝ => x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have hf2 : HasFDerivAt (fun x : ℝ × ℝ => x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have h1 : HasFDerivAt (fun x : ℝ × ℝ => x.1 * x.2) _ p := hf1.mul hf2
  have h2 : HasFDerivAt (fun x : ℝ × ℝ => x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hf1
  refine (h1.prodMk h2).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨x, y⟩ => Prod.ext ?_ ?_
  · simp [kipLin2_apply]
    ring
  · simp [kipLin2_apply]

private lemma ratioPsi_det (p : ℝ × ℝ) : (kipLin2 p.2 p.1 1 0).det = -p.1 := by
  rw [kipLin2_det]
  ring

/-- The change of variables `r = (ab, a)` (Jacobian `a`) from the unit square to the ratio
triangle. -/
private lemma integral_ratioTriangle_eq (F : ℝ × ℝ → ℝ) :
    ∫ r in ratioTriangle, F r = ∫ p in Ioo 0 1 ×ˢ Ioo 0 1, p.1 * F (ratioPsi p) := by
  have hs : MeasurableSet (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hd : ∀ p ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1,
      HasFDerivWithinAt ratioPsi (kipLin2 p.2 p.1 1 0) (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) p :=
    fun p _ => (hasFDerivAt_ratioPsi p).hasFDerivWithinAt
  have hinj : InjOn ratioPsi (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) := by
    rintro ⟨a, b⟩ ⟨⟨ha, -⟩, -⟩ ⟨c, d⟩ ⟨⟨hc, -⟩, -⟩ heq
    simp only [ratioPsi, Prod.mk.injEq] at heq
    obtain ⟨e1, e2⟩ := heq
    subst e2
    have hbd : b = d := mul_left_cancel₀ ha.ne' e1
    rw [hbd]
  rw [← image_ratioPsi, integral_image_eq_integral_abs_det_fderiv_smul volume hs hd hinj F]
  refine setIntegral_congr_fun hs (fun p hp => ?_)
  rw [ratioPsi_det, abs_neg, abs_of_pos hp.1.1, smul_eq_mul]

private lemma integral_Ioo01_eq (f : ℝ → ℝ) : ∫ y in Ioo (0:ℝ) 1, f y = ∫ y in (0:ℝ)..1, f y := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- `α ∫_0^1 (αy + β)^n dy = ((α+β)^{n+1} - β^{n+1})/(n+1)` (all `α`). -/
private lemma kip_mul_integral_affine_pow (α β : ℝ) (n : ℕ) :
    α * ∫ y in (0:ℝ)..1, (α * y + β) ^ n = ((α + β) ^ (n + 1) - β ^ (n + 1)) / (n + 1) := by
  by_cases hα : α = 0
  · subst hα
    simp
  · rw [intervalIntegral.integral_comp_mul_add (fun x : ℝ => x ^ n) hα β]
    simp only [integral_pow, smul_eq_mul, mul_zero, mul_one, zero_add]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp

/-- `α ∫_0^1 (αy + β)^{-3} dy = (β^{-2} - (α+β)^{-2})/2` for `β > 0`, `α + β > 0`. -/
private lemma kip_mul_integral_inv_cube (α β : ℝ) (hβ : 0 < β) (hαβ : 0 < α + β) :
    α * ∫ y in (0:ℝ)..1, ((α * y + β) ^ 3)⁻¹ = ((β ^ 2)⁻¹ - ((α + β) ^ 2)⁻¹) / 2 := by
  by_cases hα : α = 0
  · subst hα
    simp
  · have hne : ∀ y ∈ Set.uIcc (0:ℝ) 1, α * y + β ≠ 0 := by
      intro y hy
      rw [Set.uIcc_of_le zero_le_one] at hy
      obtain ⟨hy0, hy1⟩ := hy
      rcases lt_or_gt_of_ne hα with h | h
      · nlinarith
      · nlinarith
    have hderiv : ∀ y ∈ Set.uIcc (0:ℝ) 1,
        HasDerivAt (fun y => -(1 / (2 * α)) * ((α * y + β) ^ 2)⁻¹) ((α * y + β) ^ 3)⁻¹ y := by
      intro y hy
      have hy' := hne y hy
      have h1 : HasDerivAt (fun y : ℝ => (α * y + β) ^ 2) (2 * (α * y + β) * α) y :=
        (((hasDerivAt_id' y).const_mul α).add_const β |>.pow 2).congr_deriv (by norm_num)
      have h2 := (h1.inv (pow_ne_zero 2 hy')).const_mul (-(1 / (2 * α)))
      refine h2.congr_deriv ?_
      field_simp
    have hc : Continuous (fun y : ℝ => (α * y + β) ^ 3) := by fun_prop
    have hint : IntervalIntegrable (fun y : ℝ => ((α * y + β) ^ 3)⁻¹) MeasureTheory.volume 0 1 :=
      (hc.continuousOn.inv₀ (fun y hy => pow_ne_zero _ (hne y hy))).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [mul_zero, mul_one, zero_add]
    have key : α * (-(1 / (2 * α)) * ((α + β) ^ 2)⁻¹ - -(1 / (2 * α)) * (β ^ 2)⁻¹)
        = ((β ^ 2)⁻¹ - ((α + β) ^ 2)⁻¹) / 2 := by
      field_simp
      ring
    exact key

/-- `∫_𝒯 s(r)⁻³ dr = 6/5` with `s(r) = r_0/6 + r_1/3 + 1/2` (lines 1119-1120).
Proof plan: `ratioTriangle` as `{r | r.1 ∈ Ioo 0 1, r.2 ∈ Ioo r.1 1}`; `setIntegral_prod` /
`MeasureTheory.integral_prod` with indicator, inner integral by FTC
(`integral_eq_sub_of_hasDerivAt`, antiderivative `-(3/2)(t + r_1/3)⁻²`), value
`(3/2)(4/(1+r_0)² - 36/(5+r_0)²)`, outer integral `3/2 (2 - 6/5) = 6/5`. -/
private lemma integral_square_fubini (F : ℝ → ℝ → ℝ)
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1)) :
    ∫ p in Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1, F p.1 p.2 =
      ∫ x in Ioo (0:ℝ) 1, ∫ y in Ioo (0:ℝ) 1, F x y := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact setIntegral_prod (fun p : ℝ × ℝ => F p.1 p.2)
    ((hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))

theorem integral_ratioTriangle_inv_cube :
    ∫ r in ratioTriangle, (baseFlux r.1 r.2 1 ^ 3)⁻¹ = 6 / 5 := by
  have hQ : MeasurableSet (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hc : ContinuousOn (fun p : ℝ × ℝ => (p.1 * p.2 / 6 + p.1 / 3 + 1 / 2) ^ 3)
      (Icc 0 1 ×ˢ Icc 0 1) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 * p.2 / 6 + p.1 / 3 + 1 / 2) ^ 3).continuousOn
  have hne : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, (p.1 * p.2 / 6 + p.1 / 3 + 1 / 2) ^ 3 ≠ 0 := by
    intro p hp
    have h1 : 0 ≤ p.1 := hp.1.1
    have h3 : 0 < p.1 * p.2 / 6 + p.1 / 3 + 1 / 2 := by
      have := hp.2.1
      nlinarith [mul_nonneg h1 this]
    exact pow_ne_zero 3 h3.ne'
  have hF : ContinuousOn (fun p : ℝ × ℝ => p.1 * ((p.1 * p.2 / 6 + p.1 / 3 + 1 / 2) ^ 3)⁻¹)
      (Icc 0 1 ×ˢ Icc 0 1) :=
    continuousOn_fst.mul (hc.inv₀ hne)
  have e : ∀ p : ℝ × ℝ, p.1 * (baseFlux (ratioPsi p).1 (ratioPsi p).2 1 ^ 3)⁻¹ =
      p.1 * ((p.1 * p.2 / 6 + p.1 / 3 + 1 / 2) ^ 3)⁻¹ := fun p => rfl
  have inner : ∀ x ∈ Ioo (0:ℝ) 1, ∫ y in Ioo (0:ℝ) 1, x * ((x * y / 6 + x / 3 + 1 / 2) ^ 3)⁻¹
      = 3 * ((x / 3 + 1 / 2) ^ 2)⁻¹ - 3 * (((1 + x) / 2) ^ 2)⁻¹ := by
    intro x hx
    have hx0 : 0 < x := hx.1
    rw [integral_Ioo01_eq]
    have hfun : (fun y : ℝ => x * ((x * y / 6 + x / 3 + 1 / 2) ^ 3)⁻¹) =
        fun y => 6 * ((x / 6) * ((((x / 6) * y + (x / 3 + 1 / 2)) ^ 3)⁻¹)) := by
      funext y
      have hy : x * y / 6 + x / 3 + 1 / 2 = (x / 6) * y + (x / 3 + 1 / 2) := by ring
      rw [hy]
      ring
    have hβ : (0:ℝ) < x / 3 + 1 / 2 := by linarith
    have hαβ : (0:ℝ) < x / 6 + (x / 3 + 1 / 2) := by linarith
    rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      kip_mul_integral_inv_cube _ _ hβ hαβ]
    have e2 : x / 6 + (x / 3 + 1 / 2) = (1 + x) / 2 := by ring
    rw [e2]
    ring
  rw [integral_ratioTriangle_eq]
  refine (setIntegral_congr_fun hQ (fun p _ => e p)).trans ?_
  refine (integral_square_fubini (fun x y : ℝ => x * ((x * y / 6 + x / 3 + 1 / 2) ^ 3)⁻¹)
    hF).trans ?_
  refine (setIntegral_congr_fun measurableSet_Ioo (fun x hx => inner x hx)).trans ?_
  rw [integral_Ioo01_eq]
  have hA : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt
      (fun x : ℝ => -9 * (x / 3 + 1 / 2)⁻¹ + 6 * ((1 + x) / 2)⁻¹)
      (3 * ((x / 3 + 1 / 2) ^ 2)⁻¹ - 3 * (((1 + x) / 2) ^ 2)⁻¹) x := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hp1 : (0:ℝ) < x / 3 + 1 / 2 := by linarith [hx.1]
    have hp2 : (0:ℝ) < (1 + x) / 2 := by linarith [hx.1]
    have d1 : HasDerivAt (fun x : ℝ => x / 3 + 1 / 2) (1 / 3) x :=
      ((hasDerivAt_id' x).div_const 3).add_const (1 / 2)
    have d2 : HasDerivAt (fun x : ℝ => (1 + x) / 2) (1 / 2) x :=
      ((hasDerivAt_id' x).const_add 1).div_const 2
    have d3 := (d1.inv hp1.ne').const_mul (-9)
    have d4 := (d2.inv hp2.ne').const_mul 6
    exact (d3.add d4).congr_deriv (by field_simp; ring)
  have hint : IntervalIntegrable
      (fun x : ℝ => 3 * ((x / 3 + 1 / 2) ^ 2)⁻¹ - 3 * (((1 + x) / 2) ^ 2)⁻¹) MeasureTheory.volume
      0 1 := by
    have c1 : ContinuousOn (fun x : ℝ => (x / 3 + 1 / 2) ^ 2) (Set.uIcc 0 1) :=
      (by fun_prop : Continuous fun x : ℝ => (x / 3 + 1 / 2) ^ 2).continuousOn
    have c2 : ContinuousOn (fun x : ℝ => ((1 + x) / 2) ^ 2) (Set.uIcc 0 1) :=
      (by fun_prop : Continuous fun x : ℝ => ((1 + x) / 2) ^ 2).continuousOn
    have n1 : ∀ x ∈ Set.uIcc (0:ℝ) 1, (x / 3 + 1 / 2) ^ 2 ≠ 0 := by
      intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      exact pow_ne_zero 2 (by linarith [hx.1] : (0:ℝ) < x / 3 + 1 / 2).ne'
    have n2 : ∀ x ∈ Set.uIcc (0:ℝ) 1, ((1 + x) / 2) ^ 2 ≠ 0 := by
      intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      exact pow_ne_zero 2 (by linarith [hx.1] : (0:ℝ) < (1 + x) / 2).ne'
    refine ContinuousOn.intervalIntegrable ?_
    exact ContinuousOn.sub (ContinuousOn.mul continuousOn_const (c1.inv₀ n1))
      (ContinuousOn.mul continuousOn_const (c2.inv₀ n2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hA hint]
  norm_num

/-- `∫_𝒯 s(r)³ dr = 107/432`. Proof plan: as above, polynomial integrand
(`integral_pow`, `ring_nf`, `norm_num`). -/
theorem integral_ratioTriangle_cube :
    ∫ r in ratioTriangle, baseFlux r.1 r.2 1 ^ 3 = 107 / 432 := by
  have hQ : MeasurableSet (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have e : ∀ p : ℝ × ℝ, p.1 * baseFlux (ratioPsi p).1 (ratioPsi p).2 1 ^ 3 =
      p.1 * (p.1 * p.2 / 6 + p.1 / 3 + 1 / 2) ^ 3 := fun p => rfl
  have inner : ∀ x ∈ Ioo (0:ℝ) 1, ∫ y in Ioo (0:ℝ) 1, x * (x * y / 6 + x / 3 + 1 / 2) ^ 3
      = 3 / 2 * ((x / 2 + 1 / 2) ^ 4 - (x / 3 + 1 / 2) ^ 4) := by
    intro x _
    rw [integral_Ioo01_eq]
    have hfun : (fun y : ℝ => x * (x * y / 6 + x / 3 + 1 / 2) ^ 3) =
        fun y => 6 * ((x / 6) * ((x / 6) * y + (x / 3 + 1 / 2)) ^ 3) := by
      funext y
      ring
    rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      kip_mul_integral_affine_pow]
    have e2 : x / 6 + (x / 3 + 1 / 2) = x / 2 + 1 / 2 := by ring
    rw [e2]
    norm_num
    ring
  rw [integral_ratioTriangle_eq]
  refine (setIntegral_congr_fun hQ (fun p _ => e p)).trans ?_
  refine (integral_square_fubini (fun x y : ℝ => x * (x * y / 6 + x / 3 + 1 / 2) ^ 3)
    (Continuous.continuousOn (by fun_prop))).trans ?_
  refine (setIntegral_congr_fun measurableSet_Ioo (fun x hx => inner x hx)).trans ?_
  rw [integral_Ioo01_eq]
  have hA : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt
      (fun x : ℝ => 3 / 2 * ((2 / 5) * (x / 2 + 1 / 2) ^ 5 - (3 / 5) * (x / 3 + 1 / 2) ^ 5))
      (3 / 2 * ((x / 2 + 1 / 2) ^ 4 - (x / 3 + 1 / 2) ^ 4)) x := by
    intro x _
    have d1 : HasDerivAt (fun x : ℝ => x / 2 + 1 / 2) (1 / 2) x :=
      ((hasDerivAt_id' x).div_const 2).add_const (1 / 2)
    have d2 : HasDerivAt (fun x : ℝ => x / 3 + 1 / 2) (1 / 3) x :=
      ((hasDerivAt_id' x).div_const 3).add_const (1 / 2)
    have d3 := ((d1.pow 5).const_mul (2 / 5)).sub ((d2.pow 5).const_mul (3 / 5))
    exact (d3.const_mul (3 / 2)).congr_deriv (by norm_num; ring)
  have hint : IntervalIntegrable
      (fun x : ℝ => 3 / 2 * ((x / 2 + 1 / 2) ^ 4 - (x / 3 + 1 / 2) ^ 4)) MeasureTheory.volume
      0 1 :=
    (by fun_prop : Continuous fun x : ℝ =>
      3 / 2 * ((x / 2 + 1 / 2) ^ 4 - (x / 3 + 1 / 2) ^ 4)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hA hint]
  norm_num

private lemma integral_ratioTriangle_one : ∫ r in ratioTriangle, (1 : ℝ) = 1 / 2 := by
  have hQ : MeasurableSet (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have e : ∀ p : ℝ × ℝ, p.1 * (1 : ℝ) = p.1 := fun p => mul_one _
  rw [integral_ratioTriangle_eq]
  simp only [mul_one]
  rw [integral_square_fubini (fun x _ : ℝ => x) (Continuous.continuousOn (by fun_prop))]
  have inner : ∀ x ∈ Ioo (0:ℝ) 1, ∫ y in Ioo (0:ℝ) 1, x = x := by
    intro x _
    simp
  rw [setIntegral_congr_fun measurableSet_Ioo (fun x hx => inner x hx), integral_Ioo01_eq]
  norm_num

/-- The Kish efficiency of the weight at fixed `f_0` (lines 1118-1120, "84%"): the flat cone prior
at
fixed `f_0` has density `∝ s⁻³` on `𝒯` (`d³c = f_0² s⁻³ df_0 dr`) and the weight is `∝ s³`, so the
efficiency `(E_p w)² / E_p w²` is `|𝒯|² / (∫ s⁻³ ∫ s³) = (1/4)/((6/5)(107/432)) = 90/107 ≈ 0.841`.
Proof plan: `s⁻³ · s³ = 1` and `s⁻³ · (s³)² = s³` on `𝒯` (`s > 0`), `setIntegral_congr_fun`;
`volume.real ratioTriangle = 1/2`; the two lemmas above; `norm_num`. -/
theorem kish_efficiency :
    (∫ r in ratioTriangle, (baseFlux r.1 r.2 1 ^ 3)⁻¹ * baseFlux r.1 r.2 1 ^ 3) ^ 2 /
      ((∫ r in ratioTriangle, (baseFlux r.1 r.2 1 ^ 3)⁻¹) *
        ∫ r in ratioTriangle, (baseFlux r.1 r.2 1 ^ 3)⁻¹ * (baseFlux r.1 r.2 1 ^ 3) ^ 2) =
      90 / 107 := by
  have h1 : ∫ r in ratioTriangle, (baseFlux r.1 r.2 1 ^ 3)⁻¹ * baseFlux r.1 r.2 1 ^ 3 = 1 / 2 := by
    have : ∫ r in ratioTriangle, (baseFlux r.1 r.2 1 ^ 3)⁻¹ * baseFlux r.1 r.2 1 ^ 3
        = ∫ r in ratioTriangle, (1 : ℝ) :=
      setIntegral_congr_fun measurableSet_ratioTriangle (fun r hr => by
        have hs := (baseFlux_pos_of_ratioTriangle hr).ne'
        field_simp)
    rw [this, integral_ratioTriangle_one]
  have h2 : ∫ r in ratioTriangle, (baseFlux r.1 r.2 1 ^ 3)⁻¹ * (baseFlux r.1 r.2 1 ^ 3) ^ 2
      = 107 / 432 := by
    have : ∫ r in ratioTriangle, (baseFlux r.1 r.2 1 ^ 3)⁻¹ * (baseFlux r.1 r.2 1 ^ 3) ^ 2
        = ∫ r in ratioTriangle, baseFlux r.1 r.2 1 ^ 3 :=
      setIntegral_congr_fun measurableSet_ratioTriangle (fun r hr => by
        have hs := (baseFlux_pos_of_ratioTriangle hr).ne'
        field_simp)
    rw [this, integral_ratioTriangle_cube]
  rw [h1, integral_ratioTriangle_inv_cube, h2]
  norm_num

end Pizzetti.Fit
