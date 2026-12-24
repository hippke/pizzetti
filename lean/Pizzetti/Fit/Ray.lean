import Mathlib
import Pizzetti.Fit.Marg

/-!
# The ray integral for the cone probability, Eq. (ray) (item 6)

Fit paper `/astro/papers/pizzetti_fit/paper.tex`, App. D (`app:orthant`), "Ray integral",
lines 1254-1276, Eq. (`ray`):
* every point of the cone in `θ = (f_0, c_1, c_2)` is `θ = f_0 (1, v_1, v_2)` with `(v_1, v_2)` in
  the triangle `𝒯` with vertices `(0,2)`, `(1,1)`, `(6/5,6/5)`, and `d³θ = f_0² df_0 d²v`;
* along a ray the exponent is `ν (f_0 - f̃)² + Q` with `ν = rᵀ G r`, `f̃ = rᵀ G θ̂ / ν`,
  `ζ = √ν f̃`,
  `Q = θ̂ᵀ G θ̂ - ν f̃²`;
* `∫_0^∞ x² e^{-(x-ζ)²/2} dx = √(2π)(1+ζ²)Ψ(ζ) + ζ e^{-ζ²/2}`;
* `P = |G|^{1/2}/(2π)^{3/2} ∫_𝒯 e^{-Q/2} ν^{-3/2} [√(2π)(1+ζ²)Ψ(ζ) + ζ e^{-ζ²/2}] d²v`.

Code: `_marginal.py:393-403` (`_log_m2`: `log ∫_0^∞ x² exp(-α(x-μ)²/2) dx`), `:413-423`
(`_ray_log_g`), `:483-577` (`log_cone_integral`), `:677-678` (`lP`), `_TRI` (the triangle).
Numerical check of the whole formula against a Gaussian orthant probability:
`/tmp/claude-1000/pizlean/archF/check2.py` (agreement 6e-6, limited by the reference).
-/

noncomputable section

open MeasureTheory Real ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal Matrix
open Filter Topology

namespace Pizzetti.Fit

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- `ν = rᵀ G r` (line 1266). -/
def rayNu (G : Matrix (Fin 3) (Fin 3) ℝ) (v : ℝ × ℝ) : ℝ :=
  ⟪rayVec v, G.toEuclideanLin (rayVec v)⟫

/-- `f̃ = rᵀ G θ̂ / ν` (line 1267). -/
def rayF (G : Matrix (Fin 3) (Fin 3) ℝ) (th : EuclideanSpace ℝ (Fin 3)) (v : ℝ × ℝ) : ℝ :=
  ⟪rayVec v, G.toEuclideanLin th⟫ / rayNu G v

/-- `ζ = √ν f̃` (line 1268). -/
def rayZeta (G : Matrix (Fin 3) (Fin 3) ℝ) (th : EuclideanSpace ℝ (Fin 3)) (v : ℝ × ℝ) : ℝ :=
  √(rayNu G v) * rayF G th v

/-- `Q = θ̂ᵀ G θ̂ - ν f̃²` (line 1269). -/
def rayQ (G : Matrix (Fin 3) (Fin 3) ℝ) (th : EuclideanSpace ℝ (Fin 3)) (v : ℝ × ℝ) : ℝ :=
  ⟪th, G.toEuclideanLin th⟫ - rayNu G v * rayF G th v ^ 2

/-- The vertices of `𝒯` (lines 1262-1264) are the three extreme rays `c_0 = c_1 = 0`,
`c_0 = c_1 = c_2`, `c_0 = 0, c_1 = c_2` at `f_0 = 1`. Proof plan: `simp [rayTriangle]; norm_num`. -/
theorem rayTriangle_vertices :
    ((0 : ℝ), (2 : ℝ)) ∈ rayTriangle ∧ ((1 : ℝ), (1 : ℝ)) ∈ rayTriangle ∧
      ((6 / 5 : ℝ), (6 / 5 : ℝ)) ∈ rayTriangle := by
  norm_num [rayTriangle]

lemma ray_gauss_shift (ζ : ℝ) :
    ∫ x in Ioi (0:ℝ), exp (-(x - ζ) ^ 2 / 2) = √(2 * π) * Psi ζ := by
  have h1 : ∀ x : ℝ, Set.indicator (Ioi (0:ℝ)) (fun x => exp (-(x - ζ) ^ 2 / 2)) x
      = Set.indicator (Ioi (-ζ)) (fun y => exp (-y ^ 2 / 2)) (x - ζ) := by
    intro x
    by_cases hx : x ∈ Ioi (0:ℝ)
    · have hy : x - ζ ∈ Ioi (-ζ) := by simp only [mem_Ioi] at hx ⊢; linarith
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
    · have hy : x - ζ ∉ Ioi (-ζ) := by simp only [mem_Ioi, not_lt] at hx ⊢; linarith
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy]
  have h2 : ∫ x in Ioi (0:ℝ), exp (-(x - ζ) ^ 2 / 2) = ∫ y in Ioi (-ζ), exp (-y ^ 2 / 2) := by
    calc ∫ x in Ioi (0:ℝ), exp (-(x - ζ) ^ 2 / 2)
        = ∫ x, Set.indicator (Ioi (0:ℝ)) (fun x => exp (-(x - ζ) ^ 2 / 2)) x :=
          (integral_indicator measurableSet_Ioi).symm
      _ = ∫ x, Set.indicator (Ioi (-ζ)) (fun y => exp (-y ^ 2 / 2)) (x - ζ) :=
          integral_congr_ae (Filter.Eventually.of_forall h1)
      _ = ∫ y, Set.indicator (Ioi (-ζ)) (fun y => exp (-y ^ 2 / 2)) y :=
          integral_sub_right_eq_self _ ζ
      _ = ∫ y in Ioi (-ζ), exp (-y ^ 2 / 2) := integral_indicator measurableSet_Ioi
  have h3 := integral_comp_neg_Ioi (-ζ) (fun y : ℝ => exp (-y ^ 2 / 2))
  simp only [neg_neg, neg_sq] at h3
  have hpos : (√(2 * π)) ≠ 0 := by positivity
  rw [h2, h3, Psi, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul]

lemma ray_integrable_gauss_mul (ζ : ℝ) :
    Integrable (fun x : ℝ => x ^ 2 * exp (-(x - ζ) ^ 2 / 2)) := by
  have hb : (0:ℝ) < 1 / 2 := by norm_num
  have A := integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
  simp only [Real.rpow_two] at A
  have B := integrable_mul_exp_neg_mul_sq hb
  have C := integrable_exp_neg_mul_sq hb
  have A' := A.comp_sub_right ζ
  have B' := B.comp_sub_right ζ
  have C' := C.comp_sub_right ζ
  have S := (A'.add (B'.const_mul (2 * ζ))).add (C'.const_mul (ζ ^ 2))
  refine S.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply]
  ring_nf

lemma ray_integrable_gauss (ζ : ℝ) :
    Integrable (fun x : ℝ => exp (-(x - ζ) ^ 2 / 2)) := by
  have C := integrable_exp_neg_mul_sq (show (0:ℝ) < 1 / 2 by norm_num)
  have C' := C.comp_sub_right ζ
  refine C'.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only
  ring_nf

lemma ray_hasDeriv (ζ : ℝ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => -(x + ζ) * exp (-(x - ζ) ^ 2 / 2))
      (x ^ 2 * exp (-(x - ζ) ^ 2 / 2) - (1 + ζ ^ 2) * exp (-(x - ζ) ^ 2 / 2)) x := by
  have h1 : HasDerivAt (fun x : ℝ => -(x - ζ) ^ 2 / 2) (-(x - ζ)) x := by
    have h := (((hasDerivAt_id' x).sub_const ζ).pow 2).neg.div_const 2
    convert h using 1
    ring
  have ha : HasDerivAt (fun x : ℝ => -(x + ζ)) (-1) x :=
    ((hasDerivAt_id' x).add_const ζ).neg
  have h2 : HasDerivAt (fun x : ℝ => -(x + ζ) * exp (-(x - ζ) ^ 2 / 2))
      ((-1) * exp (-(x - ζ) ^ 2 / 2) + (-(x + ζ)) * (exp (-(x - ζ) ^ 2 / 2) * (-(x - ζ))))
      x := ha.mul h1.exp
  convert h2 using 1
  ring

lemma ray_tendsto_H (ζ : ℝ) :
    Tendsto (fun x : ℝ => -(x + ζ) * exp (-(x - ζ) ^ 2 / 2)) atTop (𝓝 0) := by
  have hu : Tendsto (fun x : ℝ => x - ζ) atTop (cocompact ℝ) := by
    have := tendsto_atTop_add_const_right atTop (-ζ) tendsto_id
    simpa [sub_eq_add_neg] using this.mono_right atTop_le_cocompact
  have hA := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (by norm_num : (0:ℝ) < 1 / 2) 1).comp hu
  have hB := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (by norm_num : (0:ℝ) < 1 / 2) 0).comp hu
  have hexp : ∀ x : ℝ, -(1 / 2 : ℝ) * (x - ζ) ^ 2 = -(x - ζ) ^ 2 / 2 := fun x => by ring
  refine squeeze_zero_norm (a := fun x : ℝ =>
      |x - ζ| * exp (-(x - ζ) ^ 2 / 2) + 2 * |ζ| * exp (-(x - ζ) ^ 2 / 2)) (fun x => ?_) ?_
  · have hE := exp_pos (-(x - ζ) ^ 2 / 2)
    rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg hE.le]
    have h := abs_add_le (x - ζ) (2 * ζ)
    rw [show x - ζ + 2 * ζ = x + ζ by ring, abs_mul, abs_two] at h
    have := mul_le_mul_of_nonneg_right h hE.le
    nlinarith [this]
  · have := hA.add (hB.const_mul (2 * |ζ|))
    simp only [Function.comp_def, Real.rpow_one, Real.rpow_zero, one_mul, hexp, mul_zero,
      add_zero] at this
    exact this

lemma ray_integrable_gauss_mul_Ioi (ζ : ℝ) :
    IntegrableOn
      (fun x : ℝ => x ^ 2 * exp (-(x - ζ) ^ 2 / 2) - (1 + ζ ^ 2) * exp (-(x - ζ) ^ 2 / 2))
      (Ioi (0:ℝ)) :=
  ((ray_integrable_gauss_mul ζ).sub ((ray_integrable_gauss ζ).const_mul (1 + ζ ^ 2))).integrableOn

/-- The radial closed form (line 1273, code `_log_m2`).
Proof plan: substitute `x = t + ζ`, split `x² = (t² ) + 2ζ t + ζ²` on `t > -ζ`; antiderivatives:
`d/dt[-t e^{-t²/2}] = (t² - 1)e^{-t²/2}`, `d/dt[-e^{-t²/2}] = t e^{-t²/2}`; then
`∫_{-ζ}^∞ e^{-t²/2} = √(2π) Ψ(ζ)` (symmetry `t ↦ -t`, `integral_comp_neg_Ioi`, `Psi`, and
`integral_gaussian` for the total mass). Use `integral_Ioi_of_hasDerivAt_of_tendsto` with
`tendsto` of `t e^{-t²/2}` (`tendsto_pow_mul_exp_neg_atTop_nhds_zero` after `t² /2` substitution)
and `integrable_exp_neg_mul_sq`, `integrable_mul_exp_neg_mul_sq`,
`integrable_rpow_mul_exp_neg_mul_sq`. -/
theorem integral_radial (ζ : ℝ) :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * exp (-(x - ζ) ^ 2 / 2) = radialM2 ζ := by
  have hD : ∫ x in Ioi (0:ℝ),
      (x ^ 2 * exp (-(x - ζ) ^ 2 / 2) - (1 + ζ ^ 2) * exp (-(x - ζ) ^ 2 / 2))
      = 0 - (-(0 + ζ) * exp (-(0 - ζ) ^ 2 / 2)) :=
    integral_Ioi_of_hasDerivAt_of_tendsto (ray_hasDeriv ζ 0).continuousAt.continuousWithinAt
      (fun x _ => ray_hasDeriv ζ x) (ray_integrable_gauss_mul_Ioi ζ) (ray_tendsto_H ζ)
  have hsplit : ∫ x in Ioi (0:ℝ),
      (x ^ 2 * exp (-(x - ζ) ^ 2 / 2) - (1 + ζ ^ 2) * exp (-(x - ζ) ^ 2 / 2))
      = (∫ x in Ioi (0:ℝ), x ^ 2 * exp (-(x - ζ) ^ 2 / 2))
        - (1 + ζ ^ 2) * ∫ x in Ioi (0:ℝ), exp (-(x - ζ) ^ 2 / 2) := by
    rw [integral_sub (ray_integrable_gauss_mul ζ).integrableOn
      ((ray_integrable_gauss ζ).const_mul (1 + ζ ^ 2)).integrableOn, integral_const_mul]
  rw [hsplit, ray_gauss_shift] at hD
  have e0 : exp (-(0 - ζ) ^ 2 / 2) = exp (-ζ ^ 2 / 2) := by ring_nf
  rw [e0] at hD
  unfold radialM2
  linarith [hD]

/-- Scaled form (lines 1265-1271): `∫_0^∞ f² e^{-ν(f-f̃)²/2} df = ν^{-3/2} radialM2(√ν f̃)`.
Proof plan: `x = √ν f` (`Measure.integral_comp_mul_left` restricted to `Ioi 0`, or
`integral_comp_mul_left_Ioi`), `integral_radial`, `Real.rpow_neg`, `Real.sqrt` algebra. -/
theorem integral_radial_scaled {ν : ℝ} (hν : 0 < ν) (f : ℝ) :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * exp (-(ν * (x - f) ^ 2) / 2) =
      ν ^ (-(3 : ℝ) / 2) * radialM2 (√ν * f) := by
  set s := √ν with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 hν
  have hs2 : s ^ 2 = ν := Real.sq_sqrt hν.le
  have hpt : ∀ x : ℝ, (s * x) ^ 2 * exp (-(s * x - s * f) ^ 2 / 2)
      = s ^ 2 * (x ^ 2 * exp (-(ν * (x - f) ^ 2) / 2)) := by
    intro x
    have h1 : -(s * x - s * f) ^ 2 / 2 = -(ν * (x - f) ^ 2) / 2 := by
      rw [← hs2]; ring
    rw [h1]; ring
  have hmain := integral_comp_mul_left_Ioi (fun y : ℝ => y ^ 2 * exp (-(y - s * f) ^ 2 / 2)) 0 hs
  simp only [mul_zero] at hmain
  rw [integral_radial (s * f)] at hmain
  simp only [hpt, integral_const_mul] at hmain
  have hpow : ν ^ (-(3 : ℝ) / 2) = (s ^ 3)⁻¹ := by
    rw [← hs2, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    have e : ((2:ℕ):ℝ) * (-(3:ℝ) / 2) = -((3:ℕ):ℝ) := by norm_num
    rw [e, Real.rpow_neg hs.le, Real.rpow_natCast]
  rw [hpow, smul_eq_mul] at *
  have h3 : s ^ 3 * ∫ x in Ioi (0 : ℝ), x ^ 2 * exp (-(ν * (x - f) ^ 2) / 2)
      = radialM2 (s * f) := by
    have e2 : s ^ 3 * ∫ x in Ioi (0 : ℝ), x ^ 2 * exp (-(ν * (x - f) ^ 2) / 2)
        = s * (s ^ 2 * ∫ x in Ioi (0 : ℝ), x ^ 2 * exp (-(ν * (x - f) ^ 2) / 2)) := by ring
    rw [e2, hmain]
    field_simp
  rw [← h3, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- `ν > 0` for positive definite `G` (the ray vector is nonzero, first entry 1).
Proof plan: `Matrix.PosDef` gives `0 < star x ⬝ᵥ (G *ᵥ x)` for `x ≠ 0`; translate the inner
product (`EuclideanSpace.inner_eq_star_dotProduct`, `Matrix.toEuclideanLin` = `mulVec`);
`rayVec v ≠ 0`
since its entry `0` is `1`. -/
theorem rayNu_pos {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef) (v : ℝ × ℝ) : 0 < rayNu G v := by
  unfold rayNu
  have hx : rayVec v ≠ 0 := by
    intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => WithLp.ofLp x 0) h
    simp [rayVec] at this
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact hG.dotProduct_mulVec_pos (fun h => hx (by ext i; exact congrFun h i))

/-- Completing the square along a ray (lines 1265-1269):
`(f r - θ̂)ᵀ G (f r - θ̂) = ν (f - f̃)² + Q`.
Proof plan: expand with `inner_sub_left/right`, `inner_smul_left/right`, `map_smul`, `map_sub`; the
symmetric cross terms agree (`hG.isHermitian`: `⟪x, G y⟫ = ⟪G x, y⟫` for `Gᵀ = G`); `field_simp`
with `rayNu_pos`; `ring`. -/
theorem ray_quadratic {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef)
    (th : EuclideanSpace ℝ (Fin 3)) (v : ℝ × ℝ) (f : ℝ) :
    ⟪f • rayVec v - th, G.toEuclideanLin (f • rayVec v - th)⟫ =
      rayNu G v * (f - rayF G th v) ^ 2 + rayQ G th v := by
  have hν := rayNu_pos hG v
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hG.1
  have hsym' : ⟪th, G.toEuclideanLin (rayVec v)⟫ = ⟪rayVec v, G.toEuclideanLin th⟫ := by
    rw [← hsym th (rayVec v), real_inner_comm]
  simp only [rayNu, rayF, rayQ] at hν ⊢
  set r := rayVec v
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [hsym']
  set b := ⟪r, G.toEuclideanLin th⟫ with hb
  set ν := ⟪r, G.toEuclideanLin r⟫ with hνdef
  field_simp
  ring

/-- The polar map `(f, v_1, v_2) ↦ (f, f v_1, f v_2)` on `Fin 3 → ℝ`. -/
noncomputable def ray_polarMap (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p 0, p 0 * p 1, p 0 * p 2]

/-- Its Jacobian matrix. -/
def ray_polarJac (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; p 1, p 0, 0; p 2, 0, p 0]

lemma ray_polar_hasFDerivAt (p : Fin 3 → ℝ) :
    HasFDerivAt ray_polarMap
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (ray_polarJac p))) p := by
  let φ : Fin 3 → ((Fin 3 → ℝ) → ℝ) := ![fun x => x 0, fun x => x 0 * x 1, fun x => x 0 * x 2]
  let φ' : Fin 3 → ((Fin 3 → ℝ) →L[ℝ] ℝ) :=
    ![ContinuousLinearMap.proj 0,
      p 0 • ContinuousLinearMap.proj 1 + p 1 • ContinuousLinearMap.proj 0,
      p 0 • ContinuousLinearMap.proj 2 + p 2 • ContinuousLinearMap.proj 0]
  have hφ : ∀ i, HasFDerivAt (φ i) (φ' i) p := by
    intro i
    fin_cases i
    · exact hasFDerivAt_apply 0 p
    · exact (hasFDerivAt_apply 0 p).mul (hasFDerivAt_apply 1 p)
    · exact (hasFDerivAt_apply 0 p).mul (hasFDerivAt_apply 2 p)
  have key : HasFDerivAt (fun x : Fin 3 → ℝ => fun i => φ i x) (ContinuousLinearMap.pi φ') p :=
    hasFDerivAt_pi.2 hφ
  have hfun : ray_polarMap = (fun x : Fin 3 → ℝ => fun i => φ i x) := by
    funext x i; fin_cases i <;> rfl
  rw [hfun]
  refine key.congr_fderiv ?_
  ext v i
  fin_cases i <;> simp [φ', ray_polarJac, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three] <;> ring

lemma ray_polar_det (p : Fin 3 → ℝ) :
    (LinearMap.toContinuousLinearMap (Matrix.toLin' (ray_polarJac p))).det = p 0 ^ 2 := by
  have h : ((LinearMap.toContinuousLinearMap (Matrix.toLin' (ray_polarJac p)) :
      (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) =
        Matrix.toLin' (ray_polarJac p) :=
    LinearMap.ext fun v => rfl
  change LinearMap.det _ = _
  rw [h, LinearMap.det_toLin', Matrix.det_fin_three]
  simp [ray_polarJac]
  ring


lemma ray_toLp_polar (p : Fin 3 → ℝ) :
    (WithLp.toLp 2 (ray_polarMap p) : EuclideanSpace ℝ (Fin 3)) = p 0 • rayVec (p 1, p 2) := by
  ext i
  fin_cases i <;> simp [ray_polarMap, rayVec]

lemma ray_polarMap_zero (p : Fin 3 → ℝ) : ray_polarMap p 0 = p 0 := rfl
lemma ray_polarMap_one (p : Fin 3 → ℝ) : ray_polarMap p 1 = p 0 * p 1 := rfl
lemma ray_polarMap_two (p : Fin 3 → ℝ) : ray_polarMap p 2 = p 0 * p 2 := rfl

lemma ray_polar_injOn : Set.InjOn ray_polarMap {p : Fin 3 → ℝ | 0 < p 0} := by
  intro p hp q hq h
  simp only [Set.mem_ofPred_eq] at hp hq
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  rw [ray_polarMap_zero, ray_polarMap_zero] at h0
  rw [ray_polarMap_one, ray_polarMap_one] at h1
  rw [ray_polarMap_two, ray_polarMap_two] at h2
  have e1 : p 1 = q 1 := mul_left_cancel₀ hp.ne' (h0 ▸ h1)
  have e2 : p 2 = q 2 := mul_left_cancel₀ hp.ne' (h0 ▸ h2)
  funext i
  fin_cases i
  · exact h0
  · exact e1
  · exact e2

lemma ray_thetaCone_closed : IsClosed thetaCone := by
  unfold thetaCone
  simp only [Set.ofPred_and]
  refine (isClosed_le continuous_const ?_).inter ((isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_)) <;>
    fun_prop

lemma ray_polar_image :
    ray_polarMap '' {p : Fin 3 → ℝ | 0 < p 0 ∧ (p 1, p 2) ∈ rayTriangle} =
      {x : Fin 3 → ℝ | WithLp.toLp 2 x ∈ thetaCone} ∩ {x | 0 < x 0} := by
  ext x
  constructor
  · rintro ⟨p, ⟨hp0, hpT⟩, rfl⟩
    obtain ⟨a1, a2, a3⟩ := hpT
    refine ⟨?_, ?_⟩
    · show 0 ≤ 6 * ray_polarMap p 0 - 2 * ray_polarMap p 1 - 3 * ray_polarMap p 2 ∧
        6 * ray_polarMap p 0 - 2 * ray_polarMap p 1 - 3 * ray_polarMap p 2 ≤ ray_polarMap p 1 ∧
        ray_polarMap p 1 ≤ ray_polarMap p 2
      rw [ray_polarMap_zero, ray_polarMap_one, ray_polarMap_two]
      refine ⟨?_, ?_, ?_⟩
      · nlinarith
      · nlinarith
      · nlinarith
    · rw [Set.mem_ofPred_eq, ray_polarMap_zero]
      exact hp0
  · rintro ⟨hX, hx0⟩
    obtain ⟨b1, b2, b3⟩ := hX
    have b1' : 0 ≤ 6 * x 0 - 2 * x 1 - 3 * x 2 := b1
    have b2' : 6 * x 0 - 2 * x 1 - 3 * x 2 ≤ x 1 := b2
    have b3' : x 1 ≤ x 2 := b3
    clear b1 b2 b3
    have hpos : (0 : ℝ) < x 0 := hx0
    set a := x 1 / x 0 with ha
    set b := x 2 / x 0 with hb
    have hx1 : x 1 = x 0 * a := by rw [ha]; field_simp
    have hx2 : x 2 = x 0 * b := by rw [hb]; field_simp
    rw [hx1, hx2] at b1' b2' b3'
    refine ⟨![x 0, a, b], ⟨hpos, ?_⟩, ?_⟩
    · show 0 ≤ 6 - 2 * a - 3 * b ∧ 6 - 2 * a - 3 * b ≤ a ∧ a ≤ b
      refine ⟨?_, ?_, ?_⟩
      · exact (mul_nonneg_iff_of_pos_left hpos).1 (by linarith)
      · exact le_of_mul_le_mul_left (by linarith : x 0 * (6 - 2 * a - 3 * b) ≤ x 0 * a) hpos
      · exact le_of_mul_le_mul_left (by linarith : x 0 * a ≤ x 0 * b) hpos
    · funext i
      fin_cases i
      · rfl
      · exact (hx1.symm)
      · exact (hx2.symm)


lemma ray_thetaCone_zero (x : Fin 3 → ℝ) (hx : WithLp.toLp 2 x ∈ thetaCone) (h0 : ¬ 0 < x 0) :
    x = 0 := by
  obtain ⟨b1, b2, b3⟩ := hx
  have b1' : 0 ≤ 6 * x 0 - 2 * x 1 - 3 * x 2 := b1
  have b2' : 6 * x 0 - 2 * x 1 - 3 * x 2 ≤ x 1 := b2
  have b3' : x 1 ≤ x 2 := b3
  have h0' : x 0 ≤ 0 := not_lt.1 h0
  have e0 : x 0 = 0 := by linarith
  have e1 : x 1 = 0 := by linarith
  have e2 : x 2 = 0 := by linarith
  funext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

def ray_kappa (x : Fin 3 → ℝ) : ℝ × (ℝ × ℝ) := (x 0, (x 1, x 2))

lemma ray_kappa_mp' : MeasurePreserving ray_kappa volume volume := by
  have h1 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h2 := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  have h := h2.comp h1
  convert h using 1
  funext x
  rfl

lemma ray_rayVec_continuous : Continuous rayVec := by
  unfold rayVec
  exact (PiLp.continuous_toLp 2 _).comp (by fun_prop)


/-- The polar change of variables `θ = f_0 (1, v_1, v_2)`, `d³θ = f_0² df_0 d²v` (lines 1259-1265):
for every non-negative measurable `g`,
`∫_{θ-cone} g = ∫_𝒯 ∫_0^∞ f_0² g(f_0 r(v)) df_0 d²v`.
Proof plan: points of `thetaCone` have `θ_0 ≥ 0` with equality only at `0`
(`θ_0 = f_0 = (c_0 + 2c_1 +
3c_2)/6`), so up to the null set `{θ_0 =
0}` (`Measure.addHaar_submodule`) `thetaCone` is the image of
`Ioi 0 ×ˢ rayTriangle` under `Φ(f, v) = f • rayVec v`, injective with inverse
`θ ↦ (θ_0, (θ_1/θ_0, θ_2/θ_0))`, Jacobian determinant `f²`
(`[[1,0,0],[v_1,f,0],[v_2,0,f]]`). Transfer to `ℝ × (ℝ × ℝ)` with `PiLp.volume_preserving_ofLp` and
`MeasurableEquiv.piFinSuccAbove`/`volume_preserving_finTwoArrow`; apply
`lintegral_image_eq_lintegral_abs_det_fderiv_mul`; Tonelli (`lintegral_prod`, swap order with
`lintegral_lintegral_swap`). Alternative: Tonelli first in `θ_0`, and for fixed `θ_0 = f > 0` the
scaling `(θ_1, θ_2) = f (v_1, v_2)` on `ℝ × ℝ` (`Measure.addHaar_smul`, `lintegral_comp_smul`-type
lemmas: `MeasureTheory.Measure.lintegral_comp_smul`). -/
theorem lintegral_thetaCone_polar (g : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ θ in thetaCone, g θ =
      ∫⁻ v in rayTriangle, ∫⁻ f in Ioi (0 : ℝ), ENNReal.ofReal (f ^ 2) * g (f • rayVec v) := by
  have hTC : MeasurableSet thetaCone := ray_thetaCone_closed.measurableSet
  have hT : MeasurableSet rayTriangle := by
    unfold rayTriangle
    simp only [Set.ofPred_and]
    refine (measurableSet_le measurable_const (by fun_prop)).inter
      ((measurableSet_le (by fun_prop) (by fun_prop)).inter
        (measurableSet_le (by fun_prop) (by fun_prop)))
  have hSXm : MeasurableSet {x : Fin 3 → ℝ | WithLp.toLp 2 x ∈ thetaCone} :=
    (PiLp.continuous_toLp 2 _).measurable hTC
  have hS3m : MeasurableSet {p : Fin 3 → ℝ | 0 < p 0 ∧ (p 1, p 2) ∈ rayTriangle} :=
    ray_kappa_mp'.measurable ((measurableSet_Ioi (a := (0 : ℝ))).prod hT)
  have hHm : Measurable
      (fun q : ℝ × (ℝ × ℝ) => ENNReal.ofReal (q.1 ^ 2) * g (q.1 • rayVec q.2)) := by
    apply Measurable.mul
    · exact ENNReal.measurable_ofReal.comp (by fun_prop)
    · refine hg.comp ?_
      exact (continuous_fst.smul (ray_rayVec_continuous.comp continuous_snd)).measurable
  -- Step A: transfer to the coordinates `Fin 3 → ℝ`
  have hA : ∫⁻ θ in thetaCone, g θ =
      ∫⁻ x in {x : Fin 3 → ℝ | WithLp.toLp 2 x ∈ thetaCone}, g (WithLp.toLp 2 x) := by
    have hind : Measurable (thetaCone.indicator g) := hg.indicator hTC
    calc ∫⁻ θ in thetaCone, g θ = ∫⁻ θ, thetaCone.indicator g θ :=
          (lintegral_indicator hTC _).symm
      _ = ∫⁻ x, thetaCone.indicator g (WithLp.toLp 2 x) :=
          ((PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp hind).symm
      _ = ∫⁻ x, Set.indicator {x : Fin 3 → ℝ | WithLp.toLp 2 x ∈ thetaCone}
            (fun x => g (WithLp.toLp 2 x)) x := rfl
      _ = _ := lintegral_indicator hSXm _
  -- Step B: remove the null set `{x_0 = 0}`
  have hB : ∫⁻ x in {x : Fin 3 → ℝ | WithLp.toLp 2 x ∈ thetaCone}, g (WithLp.toLp 2 x) =
      ∫⁻ x in {x : Fin 3 → ℝ | WithLp.toLp 2 x ∈ thetaCone} ∩ {x | 0 < x 0},
        g (WithLp.toLp 2 x) := by
    have hB0 : MeasurableSet {x : Fin 3 → ℝ | 0 < x 0} :=
      measurableSet_lt measurable_const (measurable_pi_apply 0)
    rw [← lintegral_inter_add_sdiff _ _ hB0]
    have hsub : {x : Fin 3 → ℝ | WithLp.toLp 2 x ∈ thetaCone} \ {x | 0 < x 0} ⊆ {0} := by
      rintro x ⟨hx, hx0⟩
      exact ray_thetaCone_zero x hx hx0
    have hz : ∫⁻ x in {x : Fin 3 → ℝ | WithLp.toLp 2 x ∈ thetaCone} \ {x | 0 < x 0},
        g (WithLp.toLp 2 x) = 0 :=
      setLIntegral_measure_zero _ _ (measure_mono_null hsub (measure_singleton _))
    rw [hz, add_zero]
  -- Step C: the Jacobian of the polar map
  have hImg := ray_polar_image
  have hinj : Set.InjOn ray_polarMap {p : Fin 3 → ℝ | 0 < p 0 ∧ (p 1, p 2) ∈ rayTriangle} :=
    ray_polar_injOn.mono (fun p hp => hp.1)
  have hC : ∫⁻ x in {x : Fin 3 → ℝ | WithLp.toLp 2 x ∈ thetaCone} ∩ {x | 0 < x 0},
        g (WithLp.toLp 2 x) =
      ∫⁻ p in {p : Fin 3 → ℝ | 0 < p 0 ∧ (p 1, p 2) ∈ rayTriangle},
        ENNReal.ofReal (p 0 ^ 2) * g (WithLp.toLp 2 (ray_polarMap p)) := by
    rw [← hImg, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS3m
      (f' := fun p => LinearMap.toContinuousLinearMap (Matrix.toLin' (ray_polarJac p)))
      (fun p _ => (ray_polar_hasFDerivAt p).hasFDerivWithinAt) hinj]
    refine lintegral_congr fun p => ?_
    rw [ray_polar_det, abs_of_nonneg (sq_nonneg _)]
  have hQm : MeasurableSet (Ioi (0 : ℝ) ×ˢ rayTriangle) := measurableSet_Ioi.prod hT
  have hD : ∫⁻ p in {p : Fin 3 → ℝ | 0 < p 0 ∧ (p 1, p 2) ∈ rayTriangle},
        ENNReal.ofReal (p 0 ^ 2) * g (WithLp.toLp 2 (ray_polarMap p)) =
      ∫⁻ q in Ioi (0 : ℝ) ×ˢ rayTriangle, ENNReal.ofReal (q.1 ^ 2) * g (q.1 • rayVec q.2) := by
    have hFH : ∀ p : Fin 3 → ℝ, ENNReal.ofReal (p 0 ^ 2) * g (WithLp.toLp 2 (ray_polarMap p)) =
        (fun q : ℝ × (ℝ × ℝ) => ENNReal.ofReal (q.1 ^ 2) * g (q.1 • rayVec q.2)) (ray_kappa p) := by
      intro p
      rw [ray_toLp_polar]
      rfl
    have hind : ∀ p : Fin 3 → ℝ,
        {p : Fin 3 → ℝ | 0 < p 0 ∧ (p 1, p 2) ∈ rayTriangle}.indicator
            (fun p : Fin 3 → ℝ => ENNReal.ofReal (p 0 ^ 2) * g (WithLp.toLp 2 (ray_polarMap p))) p =
        (Ioi (0 : ℝ) ×ˢ rayTriangle).indicator
            (fun q : ℝ × (ℝ × ℝ) => ENNReal.ofReal (q.1 ^ 2) * g (q.1 • rayVec q.2))
            (ray_kappa p) := by
      intro p
      by_cases hp : 0 < p 0 ∧ (p 1, p 2) ∈ rayTriangle
      · have hq : ray_kappa p ∈ Ioi (0 : ℝ) ×ˢ rayTriangle := hp
        rw [Set.indicator_of_mem hp, Set.indicator_of_mem hq, hFH p]
      · have hq : ray_kappa p ∉ Ioi (0 : ℝ) ×ˢ rayTriangle := hp
        rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hq]
    have hQind : Measurable ((Ioi (0 : ℝ) ×ˢ rayTriangle).indicator
        (fun q : ℝ × (ℝ × ℝ) => ENNReal.ofReal (q.1 ^ 2) * g (q.1 • rayVec q.2))) :=
      hHm.indicator hQm
    calc ∫⁻ p in {p : Fin 3 → ℝ | 0 < p 0 ∧ (p 1, p 2) ∈ rayTriangle},
          ENNReal.ofReal (p 0 ^ 2) * g (WithLp.toLp 2 (ray_polarMap p))
        = ∫⁻ p, {p : Fin 3 → ℝ | 0 < p 0 ∧ (p 1, p 2) ∈ rayTriangle}.indicator
            (fun p : Fin 3 → ℝ =>
              ENNReal.ofReal (p 0 ^ 2) * g (WithLp.toLp 2 (ray_polarMap p))) p :=
          (lintegral_indicator hS3m _).symm
      _ = ∫⁻ p, (Ioi (0 : ℝ) ×ˢ rayTriangle).indicator
            (fun q : ℝ × (ℝ × ℝ) => ENNReal.ofReal (q.1 ^ 2) * g (q.1 • rayVec q.2))
            (ray_kappa p) := lintegral_congr fun p => hind p
      _ = ∫⁻ q, (Ioi (0 : ℝ) ×ˢ rayTriangle).indicator
            (fun q : ℝ × (ℝ × ℝ) => ENNReal.ofReal (q.1 ^ 2) * g (q.1 • rayVec q.2)) q :=
          ray_kappa_mp'.lintegral_comp hQind
      _ = _ := lintegral_indicator hQm _
  have hE : ∫⁻ q in Ioi (0 : ℝ) ×ˢ rayTriangle, ENNReal.ofReal (q.1 ^ 2) * g (q.1 • rayVec q.2) =
      ∫⁻ v in rayTriangle, ∫⁻ f in Ioi (0 : ℝ), ENNReal.ofReal (f ^ 2) * g (f • rayVec v) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hHm.aemeasurable]
    rw [lintegral_lintegral_swap hHm.aemeasurable]
  rw [hA, hB, hC, hD]
  exact hE


lemma ray_integrable_sq_gauss (b c : ℝ) (hb : 0 < b) :
    Integrable (fun x : ℝ => x ^ 2 * exp (-b * (x - c) ^ 2)) := by
  have A := integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
  simp only [Real.rpow_two] at A
  have B := integrable_mul_exp_neg_mul_sq hb
  have C := integrable_exp_neg_mul_sq hb
  have A' := A.comp_sub_right c
  have B' := B.comp_sub_right c
  have C' := C.comp_sub_right c
  have S := (A'.add (B'.const_mul (2 * c))).add (C'.const_mul (c ^ 2))
  refine S.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply]
  ring_nf

lemma ray_integrable_gauss_scaled {ν : ℝ} (hν : 0 < ν) (f : ℝ) :
    Integrable (fun x : ℝ => x ^ 2 * exp (-(ν * (x - f) ^ 2) / 2)) := by
  refine (ray_integrable_sq_gauss (ν / 2) f (by positivity)).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only
  ring_nf

lemma ray_Psi_mono : Monotone Psi := by
  intro a b hab
  have hI : Integrable (fun t : ℝ => exp (-t ^ 2 / 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
      (Filter.Eventually.of_forall fun t => by simp only; ring_nf)
  unfold Psi
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact setIntegral_mono_set hI.integrableOn (Filter.Eventually.of_forall fun t => (exp_pos _).le)
    (Filter.Eventually.of_forall (Iic_subset_Iic.2 hab))

lemma ray_radialM2_measurable : Measurable radialM2 := by
  have hP : Measurable Psi := ray_Psi_mono.measurable
  unfold radialM2
  fun_prop

lemma ray_radialM2_nonneg (ζ : ℝ) : 0 ≤ radialM2 ζ := by
  rw [← integral_radial ζ]
  exact integral_nonneg fun x => by positivity

/-- The cone integral as the two-dimensional ray integral (lines 1270-1274, before the
normalisation).
Proof plan: `lintegral_thetaCone_polar` with `g = ofReal ∘ gaussKernel G th`; `ray_quadratic`
inside `gaussKernel` (`exp_add`: `exp(-(ν(f-f̃)² + Q)/2) = exp(-Q/2) exp(-ν(f-f̃)²/2)`),
`integral_radial_scaled` with `rayNu_pos` (pass between `∫⁻` and `∫` with
`ofReal_integral_eq_lintegral_ofReal`; integrability of `x² e^{-ν(x-f)²/2}` on `Ioi 0`); finally
`integral_eq_lintegral_of_nonneg_ae` on both sides (`radialM2 ≥ 0` follows from the integral form).
-/
theorem setIntegral_thetaCone_ray {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef)
    (th : EuclideanSpace ℝ (Fin 3)) :
    ∫ θ in thetaCone, gaussKernel G th θ =
      ∫ v in rayTriangle, exp (-rayQ G th v / 2) * rayNu G v ^ (-(3 : ℝ) / 2) *
        radialM2 (rayZeta G th v) := by
  have hν : ∀ v : ℝ × ℝ, 0 < rayNu G v := fun v => rayNu_pos hG v
  have hνc : Continuous (rayNu G) := by
    unfold rayNu
    exact ray_rayVec_continuous.inner
      ((G.toEuclideanLin.continuous_of_finiteDimensional).comp ray_rayVec_continuous)
  have hFc : Continuous (rayF G th) := by
    unfold rayF
    exact (ray_rayVec_continuous.inner continuous_const).div hνc (fun v => (hν v).ne')
  have hQc : Continuous (rayQ G th) := by
    unfold rayQ
    exact continuous_const.sub (hνc.mul (hFc.pow 2))
  have hζc : Continuous (rayZeta G th) := by
    unfold rayZeta
    exact hνc.sqrt.mul hFc
  have hgKc : Continuous (fun θ : EuclideanSpace ℝ (Fin 3) => gaussKernel G th θ) := by
    unfold gaussKernel
    fun_prop
  set Φ : ℝ × ℝ → ℝ := fun v =>
    exp (-rayQ G th v / 2) * rayNu G v ^ (-(3 : ℝ) / 2) * radialM2 (rayZeta G th v) with hΦ
  have hΦnn : ∀ v, 0 ≤ Φ v := fun v => by
    simp only [hΦ]
    exact mul_nonneg (mul_nonneg (exp_pos _).le (Real.rpow_nonneg (hν v).le _))
      (ray_radialM2_nonneg _)
  have hΦm : Measurable Φ := by
    simp only [hΦ]
    exact ((Real.continuous_exp.comp (hQc.neg.div_const 2)).measurable.mul
      (hνc.measurable.pow_const _)).mul
      (ray_radialM2_measurable.comp hζc.measurable)
  -- Step 1: the cone integral as a Lebesgue integral
  have hgK_nn : ∀ θ : EuclideanSpace ℝ (Fin 3), 0 ≤ gaussKernel G th θ :=
    fun θ => by unfold gaussKernel; exact (exp_pos _).le
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hgK_nn)
    hgKc.aestronglyMeasurable]
  -- Step 2: polar coordinates
  rw [lintegral_thetaCone_polar (fun θ => ENNReal.ofReal (gaussKernel G th θ))
    hgKc.measurable.ennreal_ofReal]
  -- Step 3: the radial integral for each ray
  have hinner : ∀ v : ℝ × ℝ,
      ∫⁻ f in Ioi (0 : ℝ), ENNReal.ofReal (f ^ 2) * ENNReal.ofReal (gaussKernel G th (f • rayVec v))
        = ENNReal.ofReal (Φ v) := by
    intro v
    have hq : ∀ f : ℝ, gaussKernel G th (f • rayVec v) =
        exp (-rayQ G th v / 2) * exp (-(rayNu G v * (f - rayF G th v) ^ 2) / 2) := by
      intro f
      unfold gaussKernel
      rw [ray_quadratic hG th v f, ← exp_add]
      congr 1
      ring
    have hI : ∀ f : ℝ, ENNReal.ofReal (f ^ 2) * ENNReal.ofReal (gaussKernel G th (f • rayVec v))
        = ENNReal.ofReal (exp (-rayQ G th v / 2) *
            (f ^ 2 * exp (-(rayNu G v * (f - rayF G th v) ^ 2) / 2))) := by
      intro f
      rw [hq f, ← ENNReal.ofReal_mul (sq_nonneg f)]
      congr 1
      ring
    rw [lintegral_congr hI]
    have hint : IntegrableOn (fun f : ℝ => exp (-rayQ G th v / 2) *
        (f ^ 2 * exp (-(rayNu G v * (f - rayF G th v) ^ 2) / 2))) (Ioi (0 : ℝ)) :=
      ((ray_integrable_gauss_scaled (hν v) (rayF G th v)).const_mul _).integrableOn
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun f : ℝ => exp (-rayQ G th v / 2) *
        (f ^ 2 * exp (-(rayNu G v * (f - rayF G th v) ^ 2) / 2)) :=
      Filter.Eventually.of_forall fun f => by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    congr 1
    rw [integral_const_mul, integral_radial_scaled (hν v) (rayF G th v)]
    simp only [hΦ, rayZeta]
    ring
  rw [lintegral_congr hinner]
  -- Step 4: back to a Lebesgue integral over the triangle
  rw [integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict rayTriangle)
    (Filter.Eventually.of_forall hΦnn) hΦm.aestronglyMeasurable]

/-- Eq. (`ray`) (lines 1270-1274): the cone probability of Eq. (`marg`) as the ray integral, with
`G = Mᵀ F M` the precision and `θ̂ = M⁻¹ ĉ` the mean in `θ = (f_0, c_1, c_2)`.
Proof plan: `coneProb_theta A hF y`, then `setIntegral_thetaCone_ray` with `G.PosDef` (from
`fisher_theta`, `Matrix.PosDef.conjTranspose_mul_mul_same hF`, `thetaM` invertible: `det_thetaM`).
-/
theorem coneProb_eq_ray {W : Matrix N N ℝ} (A : Matrix N (Fin 3) ℝ) (hF : (fisher W A).PosDef)
    (y : EuclideanSpace ℝ N) :
    coneProb W A y =
      (fisher W (A * thetaM)).det ^ ((1 : ℝ) / 2) / (2 * π) ^ ((3 : ℝ) / 2) *
        ∫ v in rayTriangle,
          exp (-rayQ (fisher W (A * thetaM)) (chat W (A * thetaM) y) v / 2) *
            rayNu (fisher W (A * thetaM)) v ^ (-(3 : ℝ) / 2) *
              radialM2 (rayZeta (fisher W (A * thetaM)) (chat W (A * thetaM) y) v) := by
  have hinj : Function.Injective (thetaM.mulVec) := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, det_thetaM]
    norm_num
  have hG : (fisher W (A * thetaM)).PosDef := by
    rw [fisher_theta]
    have := Matrix.PosDef.conjTranspose_mul_mul_same hF (B := thetaM) hinj
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  rw [coneProb_theta A hF y, setIntegral_thetaCone_ray hG (chat W (A * thetaM) y)]
  rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * π)]
  ring

end Pizzetti.Fit
