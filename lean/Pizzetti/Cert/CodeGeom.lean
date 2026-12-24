import Pizzetti.Cert.Defs

/-!
# Group C, package CodeGeom: the proven-mode geometry code as Lean lemmas (audit item 5)

* `_crude` (`_proven.py:270-326`): the code's analyticity checks and crude bounds on the closed
  disk `|u| ≤ r` imply the hypotheses of supplement Lemma 2 (`lem:geom`, l. 248-262) and the
  crude bounds of l. 270 (`crudeLimb_valid`, `crudeInt_valid`); `Re √W ≥ √(1 - dW)`
  (`sqrt_one_sub_le_re_cpow_half`) justifies the code's extra check `zlo > 0`;
  `remin` is the minimum of the bracket of Eq. `eq:ReV` (`crudeIntRemin_le_reVBracket`).
* `elem_max` (`_proven.py:329-351`): `K` samples on `|u| = ρ` plus the Cauchy derivative bound
  on `|u| ≤ ρ₂` (supplement Lemma 3, `lem:sample`, l. 272-280) for `z` and `x`
  (`elemMax_bound` and the four instances).
* Real/complex Taylor coefficients (`taylorCoeff_eq_ofReal_taylorR`), the code's `_tail` as
  `cauchyBound` (`cauchyBound_ofReal`), and the maximum-modulus step for the parts shared by
  all exponents (supplement l. 337-339, `norm_sum_le_of_le_on_spheres`).
* Monotonicity of `z(k)`, `z(κ)` (used to bound the `j`-remainder by the piece endpoints, as
  `jbound` does).

Floating-point rounding is out of scope. Numerical checks: `/tmp/claude-1000/pizlean/archC/
chkgeom.py` (monotonicity, `Re √W ≥ √(1-d)` on 1e5 random points, `remin` is the minimum).
-/

set_option autoImplicit false

noncomputable section

open Complex Metric Set Finset Pizzetti Pizzetti.Contact

namespace Pizzetti.Cert

/-! ### Helpers (`codegeom_*`, private) -/

private lemma codegeom_norm_WLimb_sub_one_eq (p : ℝ) (k : ℂ) :
    ‖WLimb p k - 1‖ = 4 * p ^ 2 * ‖k‖ * ‖1 - k‖ := by
  have e : WLimb p k - 1 = -(4 * (p : ℂ) ^ 2 * k * (1 - k)) := by unfold WLimb; ring
  rw [e, norm_neg]
  simp [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_assoc]

private lemma codegeom_norm_le_closedBall {c r : ℝ} (hr : 0 ≤ r) {k : ℂ}
    (hk : k ∈ closedBall (c : ℂ) r) : ‖k‖ ≤ |c| + r ∧ ‖1 - k‖ ≤ |1 - c| + r := by
  have h1 : ‖k - (c : ℂ)‖ ≤ r := by
    rw [mem_closedBall, dist_eq_norm] at hk
    exact hk
  have hc : ‖(c : ℂ)‖ = |c| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hc1 : ‖(1 : ℂ) - (c : ℂ)‖ = |1 - c| := by
    have e : (1 : ℂ) - (c : ℂ) = ((1 - c : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
  constructor
  · have h := norm_add_le (k - (c : ℂ)) (c : ℂ)
    rw [sub_add_cancel, hc] at h
    linarith
  · have h := norm_sub_le ((1 : ℂ) - (c : ℂ)) (k - (c : ℂ))
    rw [show (1 : ℂ) - (c : ℂ) - (k - (c : ℂ)) = 1 - k by ring, hc1] at h
    linarith

private lemma codegeom_clamp_prod {vs v u : ℝ} (hv1 : -1 ≤ v) (hv2 : v ≤ 1)
    (hu : u = min 1 (max (-1) vs)) : 0 ≤ (v - u) * (v + u - 2 * vs) := by
  subst hu
  rcases le_total vs (-1) with h | h
  · rw [max_eq_left h, min_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    nlinarith
  · rcases le_total vs 1 with h' | h'
    · rw [max_eq_right h, min_eq_right h']
      nlinarith [sq_nonneg (v - vs)]
    · rw [max_eq_right h, min_eq_left h']
      nlinarith

private lemma codegeom_dInt_eq (p cen : ℝ) (hp : p ^ 2 ≤ 1) : dInt p cen = crudeIntD p cen := by
  have hS0 : 0 ≤ hSq p := by
    unfold hSq
    exact mul_nonneg (by positivity) (by linarith)
  have hsq : Real.sqrt (hSq p) * Real.sqrt (hSq p) = hSq p := Real.mul_self_sqrt hS0
  have hsq' : Real.sqrt (hSq p) * Real.sqrt (hSq p) = 4 * p * p * (1 - p * p) := by
    rw [hsq]
    unfold hSq
    ring
  have hp2c : ((p : ℂ) ^ 2).re = p ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hp2i : ((p : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
  have hre : ((cen : ℂ) - 2 * (p : ℂ) ^ 2 - Complex.I * (Real.sqrt (hSq p) : ℂ)).re
      = cen - 2 * p * p := by
    simp [hp2c, hp2i]
    ring
  have him : ((cen : ℂ) - 2 * (p : ℂ) ^ 2 - Complex.I * (Real.sqrt (hSq p) : ℂ)).im
      = -Real.sqrt (hSq p) := by
    simp [hp2i]
  unfold dInt crudeIntD
  rw [Complex.norm_def, Complex.normSq_apply, hre, him]
  congr 1
  linear_combination hsq'

private lemma codegeom_mem_closedBall_affine (c : ℝ) {σ ρ₂ : ℝ} (hσ : |σ| = 1) {u : ℂ}
    (hu : u ∈ closedBall (0 : ℂ) ρ₂) : (c : ℂ) + (σ : ℂ) * u ∈ closedBall (c : ℂ) ρ₂ := by
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, hσ, one_mul]
  exact mem_closedBall_zero_iff.mp hu

private lemma codegeom_zIntReal_key {p κ : ℝ} (hp : p ^ 2 ≤ 1) (hκ : κ ≠ 0) :
    κ * (1 - (zIntReal p κ - p) ^ 2) = 4 * p * zIntReal p κ := by
  have hS0 : 0 ≤ hSq p := by
    unfold hSq
    exact mul_nonneg (by positivity) (by linarith)
  have hV0 : 0 ≤ (κ - 2 * p ^ 2) ^ 2 + hSq p := add_nonneg (sq_nonneg _) hS0
  have hs : Real.sqrt ((κ - 2 * p ^ 2) ^ 2 + hSq p) ^ 2 = (κ - 2 * p ^ 2) ^ 2 + hSq p :=
    Real.sq_sqrt hV0
  have hz : κ * zIntReal p κ = Real.sqrt ((κ - 2 * p ^ 2) ^ 2 + hSq p) - p * (2 - κ) := by
    unfold zIntReal
    field_simp
  unfold hSq at hs hz
  have hE : κ * (κ * (1 - (zIntReal p κ - p) ^ 2) - 4 * p * zIntReal p κ) = 0 := by
    linear_combination (-1 : ℝ) * hs - (Real.sqrt ((κ - 2 * p ^ 2) ^ 2 + 4 * p ^ 2 * (1 - p ^ 2))
      + κ * zIntReal p κ + p * (2 - κ)) * hz
  have hκ' : κ * (1 - (zIntReal p κ - p) ^ 2) - 4 * p * zIntReal p κ = 0 :=
    (mul_eq_zero.mp hE).resolve_left hκ
  linarith

private lemma codegeom_zLimbReal_strict {p k k' : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hkk : k < k') : zLimbReal p k' < zLimbReal p k := by
  unfold zLimbReal
  have hd : 0 < 2 * (k' - k) := by linarith
  have hA : 0 ≤ p ^ 2 * (1 - 2 * k) ^ 2 + 1 - p ^ 2 := by
    nlinarith [sq_nonneg (p * (1 - 2 * k))]
  have hAps : -(p * (1 - 2 * k)) < Real.sqrt (p ^ 2 * (1 - 2 * k) ^ 2 + 1 - p ^ 2) := by
    have h1 : |p * (1 - 2 * k)| < Real.sqrt (p ^ 2 * (1 - 2 * k) ^ 2 + 1 - p ^ 2) := by
      rw [Real.lt_sqrt (abs_nonneg _), sq_abs]
      nlinarith
    linarith [neg_le_abs (p * (1 - 2 * k))]
  have hsq := Real.sq_sqrt hA
  have hmain : Real.sqrt (p ^ 2 * (1 - 2 * k') ^ 2 + 1 - p ^ 2)
      < Real.sqrt (p ^ 2 * (1 - 2 * k) ^ 2 + 1 - p ^ 2) + p * (2 * (k' - k)) := by
    have hpos : 0 < p * (2 * (k' - k))
        * (Real.sqrt (p ^ 2 * (1 - 2 * k) ^ 2 + 1 - p ^ 2) + p * (1 - 2 * k)) :=
      mul_pos (mul_pos hp0 hd) (by linarith)
    have hR : 0 < Real.sqrt (p ^ 2 * (1 - 2 * k) ^ 2 + 1 - p ^ 2) + p * (2 * (k' - k)) := by
      nlinarith [Real.sqrt_nonneg (p ^ 2 * (1 - 2 * k) ^ 2 + 1 - p ^ 2), mul_pos hp0 hd]
    rw [Real.sqrt_lt' hR]
    nlinarith [hpos, hsq]
  linarith [hmain]

private lemma codegeom_cross_sign {p a b κ κ' : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a)
    (hb : 0 < b) (hκ : 0 < κ) (hκ' : 0 < κ')
    (hka : κ * (1 - (a - p) ^ 2) = 4 * p * a) (hkb : κ' * (1 - (b - p) ^ 2) = 4 * p * b) :
    (b ≤ a → κ' ≤ κ) ∧ (b < a → κ' < κ) := by
  have hX : 0 < 1 - (a - p) ^ 2 := by nlinarith [mul_pos hp0 ha, hka, hκ]
  have hY : 0 < 1 - (b - p) ^ 2 := by nlinarith [mul_pos hp0 hb, hkb, hκ']
  have hid : 4 * p * (a - b) * (1 + a * b - p ^ 2)
      = (1 - (a - p) ^ 2) * (1 - (b - p) ^ 2) * (κ - κ') := by
    linear_combination (-(1 - (b - p) ^ 2)) * hka + (1 - (a - p) ^ 2) * hkb
  have h1 : 0 < 1 + a * b - p ^ 2 := by nlinarith [mul_pos ha hb]
  constructor
  · intro hba
    by_contra h
    push_neg at h
    have hL : 0 ≤ 4 * p * (a - b) * (1 + a * b - p ^ 2) :=
      mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.2 hba)) h1.le
    have hR : (1 - (a - p) ^ 2) * (1 - (b - p) ^ 2) * (κ - κ') < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hX hY) (sub_neg.2 h)
    linarith
  · intro hba
    by_contra h
    push_neg at h
    have hL : 0 < 4 * p * (a - b) * (1 + a * b - p ^ 2) :=
      mul_pos (mul_pos (mul_pos (by norm_num) hp0) (sub_pos.2 hba)) h1
    have hR : 0 ≤ (1 - (a - p) ^ 2) * (1 - (b - p) ^ 2) * (κ' - κ) :=
      mul_nonneg (mul_pos hX hY).le (sub_nonneg.2 h)
    linarith


/-! ### `_crude`: limb kinds 0, 1, 3 -/

/-- `Re √W ≥ √(1 - d)` for `|W - 1| ≤ d < 1` (principal root).

Proof plan: `|W| ≥ 1 - d` and `Re W ≥ 1 - d`; `Re √W = √((|W| + Re W)/2)`
(`Complex.cpow_half`-type formula: write `W ^ (1/2) = √|W| e^{i arg W / 2}`, `Re =
√|W| cos(arg W / 2)`, `cos² (θ/2) = (1 + cos θ)/2`), so `Re √W ≥ √((1-d+1-d)/2)`.
Alternatively: `s = W^(1/2)` has `s² = W` (`Complex.cpow_natCast`, `← cpow_mul`), `Re s ≥ 0`
(`Complex.cpow_ofReal_re`/`arg` bound `|arg s| ≤ π/2`), and
`(Re s)² = (|W| + Re W)/2` from `s² = W`, `|s|² = |W|`; then `Real.le_sqrt`/`Real.sqrt_le_sqrt`. -/
theorem sqrt_one_sub_le_re_cpow_half {W : ℂ} {d : ℝ} (hd : d < 1) (hW : ‖W - 1‖ ≤ d) :
    Real.sqrt (1 - d) ≤ (W ^ (1 / 2 : ℂ)).re := by
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hW
  have hW0 : W ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg, norm_one] at hW
    linarith
  have hre0 : 0 ≤ (W ^ (1 / 2 : ℂ)).re := by
    have hz : (Complex.log W * (1 / 2 : ℂ)).im = W.arg / 2 := by
      rw [Complex.mul_im, Complex.log_im]
      norm_num
      ring
    rw [Complex.cpow_def_of_ne_zero hW0, Complex.exp_re, hz]
    apply mul_nonneg (Real.exp_pos _).le
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    · linarith [Complex.neg_pi_lt_arg W]
    · linarith [Complex.arg_le_pi W]
  set s := W ^ (1 / 2 : ℂ) with hs_def
  have hs2 : s * s = W := by
    have h2 : (1 / 2 : ℂ) = (2 : ℂ)⁻¹ := by norm_num
    rw [hs_def, ← sq, h2]
    exact Complex.cpow_ofNat_inv_pow _ 2
  have hWre : W.re = s.re * s.re - s.im * s.im := by
    rw [← hs2, Complex.mul_re]
  have hWn : ‖W‖ = s.re * s.re + s.im * s.im := by
    have h1 : ‖s‖ * ‖s‖ = s.re * s.re + s.im * s.im := by
      rw [Complex.norm_def, Real.mul_self_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply]
    rw [← hs2, norm_mul]
    exact h1
  have hkey : s.re ^ 2 = (‖W‖ + W.re) / 2 := by
    rw [hWn, hWre]
    ring
  have hnorm : 1 - d ≤ ‖W‖ := by
    have h := norm_sub_norm_le (1 : ℂ) W
    rw [norm_one, norm_sub_rev] at h
    linarith
  have hre : 1 - d ≤ W.re := by
    have h2 := Complex.abs_re_le_norm (W - 1)
    rw [Complex.sub_re, Complex.one_re] at h2
    have h3 := (abs_le.mp (h2.trans hW)).1
    linarith
  apply Real.sqrt_le_iff.mpr
  refine ⟨hre0, ?_⟩
  linarith

/-- **`_crude`, limb.** On the closed disk `|k - c| ≤ r` (`c` real; the code's kinds 0, 1, 3
have `c = 0, 1, s₀` and `kmax = |c| + r`, `km1 = |1 - c| + r`): if `dW < 1` then Lemma 2(a)'s
condition holds, `|z| ≤ zc`, `|x| ≤ xc` (supplement l. 270), and `|z| ≥ zlo`.

Proof plan: `‖k‖ ≤ |c| + r`, `‖1 - k‖ ≤ |1 - c| + r` (`norm_sub_le`, `Complex.norm_real`);
first claim by `mul_le_mul` and `crudeLimbDW` (`p * p = p ^ 2`). Second and third:
`Pizzetti.Contact.norm_zLimb_le`, `norm_xLimb`, `Real.sqrt_le_sqrt` and monotonicity.
Fourth: `‖zLimb p k‖ ≥ Re (zLimb p k) = p * Re (1 - 2k) + Re √W`
(`Complex.re_le_norm`), `|Re (p(1-2k))| ≤ p (1 + 2‖k‖)`, `‖W - 1‖ = 4p²‖k‖‖1-k‖ ≤ dW`
(`Pizzetti.Contact.WLimb`), `sqrt_one_sub_le_re_cpow_half`. -/
theorem crudeLimb_valid {p c r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hdW : crudeLimbDW p (|c| + r) (|1 - c| + r) < 1) {k : ℂ} (hk : k ∈ closedBall (c : ℂ) r) :
    4 * p ^ 2 * ‖k‖ * ‖1 - k‖ < 1 ∧ ‖zLimb p k‖ ≤ crudeLimbZ p (|c| + r) (|1 - c| + r) ∧
      ‖xLimb p k‖ ≤ crudeLimbX p (|c| + r) (|1 - c| + r) ∧
      crudeLimbZlo p (|c| + r) (|1 - c| + r) ≤ ‖zLimb p k‖ := by
  obtain ⟨hk1, hk2⟩ := codegeom_norm_le_closedBall hr hk
  have hk0 : 0 ≤ ‖k‖ := norm_nonneg _
  have hk10 : 0 ≤ ‖1 - k‖ := norm_nonneg _
  have hdW' : 4 * p ^ 2 * ‖k‖ * ‖1 - k‖ ≤ crudeLimbDW p (|c| + r) (|1 - c| + r) := by
    unfold crudeLimbDW
    have h := mul_le_mul_of_nonneg_left (mul_le_mul hk1 hk2 hk10 (hk0.trans hk1))
      (by positivity : (0 : ℝ) ≤ 4 * p * p)
    nlinarith [h]
  have hd1 : 4 * p ^ 2 * ‖k‖ * ‖1 - k‖ < 1 := lt_of_le_of_lt hdW' hdW
  have hzc : ‖zLimb p k‖ ≤ crudeLimbZ p (|c| + r) (|1 - c| + r) := by
    unfold crudeLimbZ
    have hs : Real.sqrt (1 + 4 * p ^ 2 * ‖k‖ * ‖1 - k‖)
        ≤ Real.sqrt (1 + crudeLimbDW p (|c| + r) (|1 - c| + r)) :=
      Real.sqrt_le_sqrt (by linarith)
    have hp2 : p * (1 + 2 * ‖k‖) ≤ p * (1 + 2 * (|c| + r)) :=
      mul_le_mul_of_nonneg_left (by linarith) hp
    linarith [norm_zLimb_le hp k]
  have hzc0 : 0 ≤ crudeLimbZ p (|c| + r) (|1 - c| + r) := (norm_nonneg _).trans hzc
  refine ⟨hd1, hzc, ?_, ?_⟩
  · rw [norm_xLimb p hp k]
    unfold crudeLimbX
    exact mul_le_mul (mul_le_mul_of_nonneg_left hzc (by linarith)) hk1 hk0
      (mul_nonneg (mul_nonneg (by norm_num) hp) hzc0)
  · have hW1 : ‖WLimb p k - 1‖ ≤ 4 * p ^ 2 * ‖k‖ * ‖1 - k‖ :=
      le_of_eq (codegeom_norm_WLimb_sub_one_eq p k)
    have hsq : Real.sqrt (1 - 4 * p ^ 2 * ‖k‖ * ‖1 - k‖) ≤ (WLimb p k ^ (1 / 2 : ℂ)).re :=
      sqrt_one_sub_le_re_cpow_half hd1 hW1
    have hsq' : Real.sqrt (1 - crudeLimbDW p (|c| + r) (|1 - c| + r))
        ≤ (WLimb p k ^ (1 / 2 : ℂ)).re :=
      le_trans (Real.sqrt_le_sqrt (by linarith)) hsq
    have hre : (zLimb p k).re = p * (1 - 2 * k.re) + (WLimb p k ^ (1 / 2 : ℂ)).re := by
      unfold zLimb
      rw [Complex.add_re]
      congr 1
      simp [Complex.mul_re]
    have hkre : k.re ≤ |c| + r := (Complex.re_le_norm k).trans hk1
    have hpk : p * k.re ≤ p * (|c| + r) := mul_le_mul_of_nonneg_left hkre hp
    have hlow : -(p * (1 + 2 * (|c| + r))) ≤ p * (1 - 2 * k.re) := by nlinarith
    have hz := Complex.re_le_norm (zLimb p k)
    rw [hre] at hz
    unfold crudeLimbZlo
    linarith

/-! ### `_crude`: interior kinds 2, 4 -/

/-- `remin` is the minimum over `v ∈ [-1, 1]` of the bracket of Eq. `eq:ReV`.

Proof plan: the bracket is `B(v) = 2r²v² + 2 cc r v + const`, convex in `v` with vertex
`v* = -cc/(2r)`; `u = clamp(v*)`. `unfold crudeIntRemin reVBracket hSq`; case split on
`v* ≤ -1`, `v* ≥ 1`, else (`min_def`, `max_def`, `split_ifs`); in each case
`B(v) - B(u) = 2r²(v-u)(v+u-2v*) ≥ 0` (`nlinarith [sq_nonneg (v - u)]`). -/
theorem crudeIntRemin_le_reVBracket {p cen r v : ℝ} (hr : 0 < r) (hv : v ∈ Icc (-1 : ℝ) 1) :
    crudeIntRemin p cen r ≤ reVBracket p cen r v := by
  obtain ⟨hv1, hv2⟩ := hv
  have hr0 : r ≠ 0 := hr.ne'
  have hprod := codegeom_clamp_prod (vs := -(cen - 2 * p * p) / (2 * r))
    (u := min 1 (max (-1) (-(cen - 2 * p * p) / (2 * r)))) hv1 hv2 rfl
  have hcc : cen - 2 * p * p + 2 * r * (-(cen - 2 * p * p) / (2 * r)) = 0 := by
    field_simp
    ring
  have hRem : crudeIntRemin p cen r
      = (cen - 2 * p * p) * (cen - 2 * p * p) + 4 * p * p * (1 - p * p) - r * r
        + 2 * (cen - 2 * p * p) * r * (min 1 (max (-1) (-(cen - 2 * p * p) / (2 * r))))
        + 2 * r * r * (min 1 (max (-1) (-(cen - 2 * p * p) / (2 * r))))
          * (min 1 (max (-1) (-(cen - 2 * p * p) / (2 * r)))) := rfl
  rw [hRem]
  unfold reVBracket hSq
  generalize min 1 (max (-1) (-(cen - 2 * p * p) / (2 * r))) = u at hprod ⊢
  generalize -(cen - 2 * p * p) / (2 * r) = vs at hprod hcc ⊢
  have key : 0 ≤ 2 * r ^ 2 * ((v - u) * (v + u - 2 * vs)) := mul_nonneg (by positivity) hprod
  have e2 : 2 * r * (v - u) * (cen - 2 * p * p + 2 * r * vs) = 0 := by
    rw [hcc]
    ring
  nlinarith [key, e2]

/-- **`_crude`, interior.** On the closed disk `|κ - cen| ≤ r`: if `kmin = cen - r > 0` and
`remin > 0`, then `Re V > 0` (Lemma 2(b), Eq. `eq:ReV`), `κ ≠ 0`, `|z| ≤ zc`, `|x| ≤ xc`
(supplement l. 270). (The code's further check `r < d` is implied and not needed.)

Proof plan: `Re V > 0`: `Pizzetti.Contact.exists_reVBracket_le hr hκ` gives `v` with
`bracket ≤ Re V`, and `crudeIntRemin_le_reVBracket`. `κ ≠ 0`: `‖κ‖ ≥ cen - r > 0`.
`dInt p cen = crudeIntD p cen` (`Complex.norm_def`/`Complex.abs_apply`, `normSq`,
`Real.sq_sqrt` with `hSq p ≥ 0` from `p ≤ 1`). Then `Pizzetti.Contact.norm_zInt_le`,
`‖κ‖ ≤ cen + r`, `‖κ‖ ≥ cen - r`, `Real.sqrt_sq`, `div_le_div` (numerator up, denominator
down); `norm_xInt` for the last claim. -/
theorem crudeInt_valid {p cen r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr : 0 < r)
    (hkmin : 0 < cen - r) (hrem : 0 < crudeIntRemin p cen r) {κ : ℂ}
    (hκ : κ ∈ closedBall (cen : ℂ) r) :
    0 < (VInt p κ).re ∧ κ ≠ 0 ∧ ‖zInt p κ‖ ≤ crudeIntZ p cen r ∧
      ‖xInt p κ‖ ≤ crudeIntX p cen r := by
  have hp2 : p ^ 2 ≤ 1 := by nlinarith
  have hReV : ∀ v ∈ Icc (-1 : ℝ) 1, 0 < reVBracket p cen r v := fun v hv =>
    lt_of_lt_of_le hrem (crudeIntRemin_le_reVBracket hr hv)
  have hre : 0 < (VInt p κ).re := VInt_re_pos hr hReV hκ
  have hκd : ‖κ - (cen : ℂ)‖ ≤ r := by
    rw [mem_closedBall, dist_eq_norm] at hκ
    exact hκ
  have hcenpos : 0 < cen := by linarith
  have hcenC : ‖(cen : ℂ)‖ = cen := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcenpos]
  have hk_up : ‖κ‖ ≤ cen + r := by
    have h := norm_add_le (κ - (cen : ℂ)) (cen : ℂ)
    rw [sub_add_cancel, hcenC] at h
    linarith
  have hk_lo : cen - r ≤ ‖κ‖ := by
    have h := norm_sub_norm_le (cen : ℂ) κ
    rw [hcenC, norm_sub_rev] at h
    linarith
  have hκ0 : κ ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg, hcenC] at hκd
    linarith
  have hdI := codegeom_dInt_eq p cen hp2
  have hz := norm_zInt_le hp0 hp2 hr.le hκ
  rw [hdI] at hz
  have hD0 : 0 ≤ crudeIntD p cen := by
    unfold crudeIntD
    exact Real.sqrt_nonneg _
  have hzle : ‖zInt p κ‖ ≤ crudeIntZ p cen r := by
    refine hz.trans ?_
    unfold crudeIntZ
    rw [Real.sqrt_sq (by linarith : (0 : ℝ) ≤ crudeIntD p cen + r)]
    have hp4 : p * (2 + ‖κ‖) ≤ p * (2 + (cen + r)) :=
      mul_le_mul_of_nonneg_left (by linarith) hp0
    have hpn : 0 ≤ p * (2 + (cen + r)) := mul_nonneg hp0 (by linarith)
    exact div_le_div₀ (by linarith) (by linarith) (by linarith) hk_lo
  refine ⟨hre, hκ0, hzle, ?_⟩
  have hzc0 : 0 ≤ crudeIntZ p cen r := (norm_nonneg _).trans hzle
  rw [norm_xInt p hp0]
  unfold crudeIntX
  exact div_le_div₀ (mul_nonneg (mul_nonneg (by norm_num) hp0) hzc0)
    (mul_le_mul_of_nonneg_left hzle (by linarith)) (by linarith) hk_lo

/-! ### `elem_max` -/

/-- **`elem_max` = Lemma 3.** `max_{|u|=ρ} |f| ≤ elemMax S C ρ ρ₂ K`.

Proof plan: `Pizzetti.Contact.norm_le_samples_add hK hρ hρρ₂ hf hC` with
`hS` (`samplePt` unfolds to the sample point of that lemma); then
`S + π ρ C / (K (ρ₂ - ρ)) = elemMax S C ρ ρ₂ K` by `unfold elemMax; field_simp; ring`
(`ρ₂ - ρ > 0`, `K > 0`). -/
theorem elemMax_bound {f : ℂ → ℂ} {ρ ρ₂ C S : ℝ} {K : ℕ} (hK : 0 < K) (hρ : 0 ≤ ρ)
    (hρρ₂ : ρ < ρ₂) (hf : DifferentiableOn ℂ f (closedBall 0 ρ₂))
    (hC : ∀ u ∈ closedBall (0 : ℂ) ρ₂, ‖f u‖ ≤ C) (hS : ∀ ℓ < K, ‖f (samplePt ρ K ℓ)‖ ≤ S) :
    ∀ u ∈ sphere (0 : ℂ) ρ, ‖f u‖ ≤ elemMax S C ρ ρ₂ K := by
  intro u hu
  have h := norm_le_samples_add hK hρ hρρ₂ hf hC hS u hu
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
  have hd : ρ₂ - ρ ≠ 0 := (sub_pos.2 hρρ₂).ne'
  have e : S + Real.pi * ρ * C / (K * (ρ₂ - ρ)) = elemMax S C ρ ρ₂ K := by
    unfold elemMax
    field_simp
  rw [← e]
  exact h

/-- `elem_max` for `z` across the limb, `k = c + σ u` (`σ = 1` kinds 0, 3; `σ = -1` kind 1).

Proof plan: `elemMax_bound` with `f u = zLimb p (c + σ u)`; differentiability on
`closedBall 0 ρ₂` from `Pizzetti.Contact.differentiableAt_zLimb` and the first claim of
`crudeLimb_valid` (the point `c + σ u` lies in `closedBall c ρ₂` since `|σ| = 1`), composed
with the affine map (`DifferentiableAt.comp`, `fun_prop`); `hC` from the second claim. -/
theorem elemMax_zLimb {p c σ ρ ρ₂ S : ℝ} {K : ℕ} (hp : 0 ≤ p) (hσ : |σ| = 1) (hK : 0 < K)
    (hρ : 0 ≤ ρ) (hρρ₂ : ρ < ρ₂) (hdW : crudeLimbDW p (|c| + ρ₂) (|1 - c| + ρ₂) < 1)
    (hS : ∀ ℓ < K, ‖zLimb p ((c : ℂ) + (σ : ℂ) * samplePt ρ K ℓ)‖ ≤ S) :
    ∀ u ∈ sphere (0 : ℂ) ρ, ‖zLimb p ((c : ℂ) + (σ : ℂ) * u)‖ ≤
      elemMax S (crudeLimbZ p (|c| + ρ₂) (|1 - c| + ρ₂)) ρ ρ₂ K := by
  have hρ₂ : 0 ≤ ρ₂ := hρ.trans hρρ₂.le
  have hD : ∀ u ∈ closedBall (0 : ℂ) ρ₂,
      DifferentiableAt ℂ (fun u : ℂ => zLimb p ((c : ℂ) + (σ : ℂ) * u)) u := by
    intro u hu
    have h1 := (crudeLimb_valid hp hρ₂ hdW (codegeom_mem_closedBall_affine c hσ hu)).1
    exact DifferentiableAt.comp (f := fun u : ℂ => (c : ℂ) + (σ : ℂ) * u) u
      (differentiableAt_zLimb h1) (by fun_prop)
  exact elemMax_bound (f := fun u : ℂ => zLimb p ((c : ℂ) + (σ : ℂ) * u)) hK hρ hρρ₂
    (fun u hu => (hD u hu).differentiableWithinAt)
    (fun u hu => (crudeLimb_valid hp hρ₂ hdW (codegeom_mem_closedBall_affine c hσ hu)).2.1) hS

/-- `elem_max` for `x = 4pzk` across the limb.

Proof plan: as `elemMax_zLimb`, with `xLimb p k = 4 p zLimb p k * k` (differentiable as a
product) and the third claim of `crudeLimb_valid`. -/
theorem elemMax_xLimb {p c σ ρ ρ₂ S : ℝ} {K : ℕ} (hp : 0 ≤ p) (hσ : |σ| = 1) (hK : 0 < K)
    (hρ : 0 ≤ ρ) (hρρ₂ : ρ < ρ₂) (hdW : crudeLimbDW p (|c| + ρ₂) (|1 - c| + ρ₂) < 1)
    (hS : ∀ ℓ < K, ‖xLimb p ((c : ℂ) + (σ : ℂ) * samplePt ρ K ℓ)‖ ≤ S) :
    ∀ u ∈ sphere (0 : ℂ) ρ, ‖xLimb p ((c : ℂ) + (σ : ℂ) * u)‖ ≤
      elemMax S (crudeLimbX p (|c| + ρ₂) (|1 - c| + ρ₂)) ρ ρ₂ K := by
  have hρ₂ : 0 ≤ ρ₂ := hρ.trans hρρ₂.le
  have hD : ∀ u ∈ closedBall (0 : ℂ) ρ₂,
      DifferentiableAt ℂ (fun u : ℂ => xLimb p ((c : ℂ) + (σ : ℂ) * u)) u := by
    intro u hu
    have h1 := (crudeLimb_valid hp hρ₂ hdW (codegeom_mem_closedBall_affine c hσ hu)).1
    have hx : DifferentiableAt ℂ (xLimb p) ((c : ℂ) + (σ : ℂ) * u) := by
      unfold xLimb
      exact ((differentiableAt_const (4 * (p : ℂ))).mul (differentiableAt_zLimb h1)).mul
        differentiableAt_id
    exact DifferentiableAt.comp (f := fun u : ℂ => (c : ℂ) + (σ : ℂ) * u) u hx (by fun_prop)
  exact elemMax_bound (f := fun u : ℂ => xLimb p ((c : ℂ) + (σ : ℂ) * u)) hK hρ hρρ₂
    (fun u hu => (hD u hu).differentiableWithinAt)
    (fun u hu => (crudeLimb_valid hp hρ₂ hdW (codegeom_mem_closedBall_affine c hσ hu)).2.2.1) hS

/-- `elem_max` for `z` inside the disk, `κ = cen + σ u` (`σ = -1`, `cen = 1` kind 2;
`σ = 1`, `cen = κ₀` kind 4).

Proof plan: `elemMax_bound`; differentiability from `Pizzetti.Contact.differentiableAt_zInt`
with `Re V > 0` and `κ ≠ 0` from `crudeInt_valid` at radius `ρ₂`; `hC` from its third
claim. -/
theorem elemMax_zInt {p cen σ ρ ρ₂ S : ℝ} {K : ℕ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hσ : |σ| = 1)
    (hK : 0 < K) (hρ : 0 ≤ ρ) (hρρ₂ : ρ < ρ₂) (hkmin : 0 < cen - ρ₂)
    (hrem : 0 < crudeIntRemin p cen ρ₂)
    (hS : ∀ ℓ < K, ‖zInt p ((cen : ℂ) + (σ : ℂ) * samplePt ρ K ℓ)‖ ≤ S) :
    ∀ u ∈ sphere (0 : ℂ) ρ, ‖zInt p ((cen : ℂ) + (σ : ℂ) * u)‖ ≤
      elemMax S (crudeIntZ p cen ρ₂) ρ ρ₂ K := by
  have hρ₂ : 0 < ρ₂ := lt_of_le_of_lt hρ hρρ₂
  have hD : ∀ u ∈ closedBall (0 : ℂ) ρ₂,
      DifferentiableAt ℂ (fun u : ℂ => zInt p ((cen : ℂ) + (σ : ℂ) * u)) u := by
    intro u hu
    have hc := crudeInt_valid hp0 hp1 hρ₂ hkmin hrem (codegeom_mem_closedBall_affine cen hσ hu)
    exact DifferentiableAt.comp (f := fun u : ℂ => (cen : ℂ) + (σ : ℂ) * u) u
      (differentiableAt_zInt hc.1 hc.2.1) (by fun_prop)
  exact elemMax_bound (f := fun u : ℂ => zInt p ((cen : ℂ) + (σ : ℂ) * u)) hK hρ hρρ₂
    (fun u hu => (hD u hu).differentiableWithinAt)
    (fun u hu => (crudeInt_valid hp0 hp1 hρ₂ hkmin hrem
      (codegeom_mem_closedBall_affine cen hσ hu)).2.2.1) hS

/-- `elem_max` for `x = 4pz/κ` inside the disk.

Proof plan: as `elemMax_zInt`, with `xInt p κ = 4 p zInt p κ / κ` (`DifferentiableAt.div`,
`κ ≠ 0`) and the fourth claim of `crudeInt_valid`. -/
theorem elemMax_xInt {p cen σ ρ ρ₂ S : ℝ} {K : ℕ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hσ : |σ| = 1)
    (hK : 0 < K) (hρ : 0 ≤ ρ) (hρρ₂ : ρ < ρ₂) (hkmin : 0 < cen - ρ₂)
    (hrem : 0 < crudeIntRemin p cen ρ₂)
    (hS : ∀ ℓ < K, ‖xInt p ((cen : ℂ) + (σ : ℂ) * samplePt ρ K ℓ)‖ ≤ S) :
    ∀ u ∈ sphere (0 : ℂ) ρ, ‖xInt p ((cen : ℂ) + (σ : ℂ) * u)‖ ≤
      elemMax S (crudeIntX p cen ρ₂) ρ ρ₂ K := by
  have hρ₂ : 0 < ρ₂ := lt_of_le_of_lt hρ hρρ₂
  have hD : ∀ u ∈ closedBall (0 : ℂ) ρ₂,
      DifferentiableAt ℂ (fun u : ℂ => xInt p ((cen : ℂ) + (σ : ℂ) * u)) u := by
    intro u hu
    have hc := crudeInt_valid hp0 hp1 hρ₂ hkmin hrem (codegeom_mem_closedBall_affine cen hσ hu)
    have hx : DifferentiableAt ℂ (xInt p) ((cen : ℂ) + (σ : ℂ) * u) := by
      unfold xInt
      exact ((differentiableAt_const (4 * (p : ℂ))).mul
        (differentiableAt_zInt hc.1 hc.2.1)).div differentiableAt_id hc.2.1
    exact DifferentiableAt.comp (f := fun u : ℂ => (cen : ℂ) + (σ : ℂ) * u) u hx (by fun_prop)
  exact elemMax_bound (f := fun u : ℂ => xInt p ((cen : ℂ) + (σ : ℂ) * u)) hK hρ hρρ₂
    (fun u hu => (hD u hu).differentiableWithinAt)
    (fun u hu => (crudeInt_valid hp0 hp1 hρ₂ hkmin hrem
      (codegeom_mem_closedBall_affine cen hσ hu)).2.2.2) hS

/-- The code's sample maxima can always be chosen: the hypotheses `hS` above are satisfiable
(e.g. by the crude bound at radius `ρ`); typical parameters of the code satisfy the disk
conditions (`p = 0.1`; kind 0 with `ρ₂ = 0.625`; kind 2 with `cen = 1`, `ρ₂ = 0.3`).

Proof plan: `norm_num [crudeLimbDW]`; for the interior: `unfold crudeIntRemin`, the clamp is
`-1` (`-cc/(2r) = -0.98/0.6 < -1`), `norm_num`. -/
theorem crude_typical :
    crudeLimbDW (1 / 10) (|0| + 5 / 8) (|1 - 0| + 5 / 8) < 1 ∧
      0 < (1 : ℝ) - 3 / 10 ∧ 0 < crudeIntRemin (1 / 10) 1 (3 / 10) := by
  refine ⟨?_, by norm_num, ?_⟩
  · unfold crudeLimbDW
    norm_num
  · unfold crudeIntRemin
    norm_num [max_def, min_def]

/-! ### Real Taylor coefficients, `_tail`, maximum modulus -/

/-- Taylor coefficients of a holomorphic extension of a real function are the real ones.

Proof plan: induction on `n` proving, for `x : ℝ` with `|x| < ρ`,
`iteratedDeriv n F x = ((iteratedDeriv n f x : ℝ) : ℂ)`: the complex iterated derivatives
are holomorphic on the ball (`DifferentiableOn.iteratedDeriv`-type lemma via
`AnalyticOnNhd.iteratedDeriv`, `DifferentiableOn.analyticOnNhd`), and for `G` holomorphic
near `x` with `G` real on reals, `HasDerivAt.real_of_complex` gives
`HasDerivAt (fun t : ℝ => (G t).re) (deriv G x).re x`, and `(deriv G x).im = 0`
(limit of real difference quotients). `iteratedDeriv_succ`; local equality of real functions
on `(-ρ, ρ)` (`Filter.EventuallyEq.deriv_eq`). Then `taylorCoeff`, `taylorR`, `push_cast`. -/
theorem taylorCoeff_eq_ofReal_taylorR {F : ℂ → ℂ} {f : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hF : DifferentiableOn ℂ F (ball 0 ρ)) (hFf : ∀ x : ℝ, |x| < ρ → F x = (f x : ℂ))
    (n : ℕ) : taylorCoeff F n = ((taylorR f n : ℝ) : ℂ) := by
  have hdiff : ∀ m : ℕ, DifferentiableOn ℂ (iteratedDeriv m F) (ball 0 ρ) := by
    intro m
    induction m with
    | zero => simpa using hF
    | succ m ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv Metric.isOpen_ball
  have key : ∀ m : ℕ, ∀ t : ℝ, |t| < ρ →
      iteratedDeriv m F (t : ℂ) = ((iteratedDeriv m f t : ℝ) : ℂ) := by
    intro m
    induction m with
    | zero =>
      intro t ht
      rw [iteratedDeriv_zero, iteratedDeriv_zero]
      exact hFf t ht
    | succ m ih =>
      intro t ht
      have hmem : (t : ℂ) ∈ ball (0 : ℂ) ρ := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
        exact ht
      have hHt : DifferentiableAt ℂ (iteratedDeriv m F) (t : ℂ) :=
        (hdiff m _ hmem).differentiableAt (Metric.isOpen_ball.mem_nhds hmem)
      have hD : HasDerivAt (iteratedDeriv m F) (deriv (iteratedDeriv m F) (t : ℂ)) (t : ℂ) :=
        hHt.hasDerivAt
      have hev : ∀ᶠ s in nhds t, |s| < ρ :=
        (isOpen_lt continuous_abs continuous_const).mem_nhds ht
      have hEq : ∀ᶠ (s : ℝ) in nhds t,
          iteratedDeriv m F (s : ℂ) = ((iteratedDeriv m f s : ℝ) : ℂ) := by
        filter_upwards [hev] with s hs
        exact ih s hs
      have hgR : HasDerivAt (iteratedDeriv m f) (deriv (iteratedDeriv m F) (t : ℂ)).re t := by
        apply hD.real_of_complex.congr_of_eventuallyEq
        filter_upwards [hEq] with s hs
        rw [hs, Complex.ofReal_re]
      have hL : HasDerivAt (fun s : ℝ => ((iteratedDeriv m f s : ℝ) : ℂ))
          (deriv (iteratedDeriv m F) (t : ℂ)) t := by
        apply hD.comp_ofReal.congr_of_eventuallyEq
        filter_upwards [hEq] with s hs
        exact hs.symm
      have hgC := hgR.ofReal_comp
      have hEqD : deriv (iteratedDeriv m F) (t : ℂ)
          = (((deriv (iteratedDeriv m F) (t : ℂ)).re : ℝ) : ℂ) :=
        hL.unique hgC
      rw [iteratedDeriv_succ, iteratedDeriv_succ, hgR.deriv]
      exact hEqD
  have h0 := key n 0 (by rw [abs_zero]; exact hρ)
  simp only [Complex.ofReal_zero] at h0
  unfold taylorCoeff taylorR
  rw [h0]
  push_cast
  ring

/-- `Re P̂(x)` for real coefficients and real `x` is the code's Horner value.

Proof plan: `unfold polyEval polyR`; `Complex.re_sum`, `← Complex.ofReal_pow`,
`← Complex.ofReal_mul`, `Complex.ofReal_re`. -/
theorem polyEval_ofReal_re (a : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    (polyEval (fun n => (a n : ℂ)) N x).re = polyR a N x := by
  unfold polyEval polyR
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  show ((a n : ℂ) * (x : ℂ) ^ n).re = a n * x ^ n
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Eq. `eq:cauchy` with real coefficients is the code's `_tail` plus `η'`.

Proof plan: `unfold cauchyBound codeTail`; `Complex.norm_real`, `Real.norm_eq_abs`; `ring`. -/
theorem cauchyBound_ofReal (a : ℕ → ℝ) (N NB : ℕ) (w ρ M η' : ℝ) :
    cauchyBound (fun n => (a n : ℂ)) N NB w ρ M η' = codeTail a w N NB M ρ + η' := by
  unfold cauchyBound codeTail
  simp only [Complex.norm_real, Real.norm_eq_abs]

/-- **Shared parts** (supplement l. 337-339): with `ρ = min_i ρ_i`, `M = ∑ |c_i| M_i` bounds
`∑ c_i f_i` on `|u| = ρ` (maximum principle).

Proof plan: for `u` with `‖u‖ = ρ ≤ ρ_i`, `‖f_i u‖ ≤ M_i` by the maximum modulus principle
`Complex.norm_le_of_forall_mem_frontier_norm_le` on `ball 0 ρ_i` (bounded;
`frontier_ball`, `DiffContOnCl` gives the hypotheses; `closure_ball`); then
`norm_sum_le`, `norm_mul`, `Complex.norm_real`, `Finset.sum_le_sum`. -/
theorem norm_sum_le_of_le_on_spheres {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    {c M ρi : ι → ℝ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ∀ i ∈ s, ρ ≤ ρi i)
    (hf : ∀ i ∈ s, DiffContOnCl ℂ (f i) (ball 0 (ρi i)))
    (hM : ∀ i ∈ s, ∀ u ∈ sphere (0 : ℂ) (ρi i), ‖f i u‖ ≤ M i) :
    ∀ u ∈ sphere (0 : ℂ) ρ, ‖∑ i ∈ s, (c i : ℂ) * f i u‖ ≤ ∑ i ∈ s, |c i| * M i := by
  intro u hu
  have hu' : ‖u‖ = ρ := by
    rw [mem_sphere_zero_iff_norm] at hu
    exact hu
  have hbound : ∀ i ∈ s, ‖f i u‖ ≤ M i := by
    intro i hi
    have hρi : 0 < ρi i := lt_of_lt_of_le hρ0 (hρ i hi)
    have hmem : u ∈ closure (ball (0 : ℂ) (ρi i)) := by
      rw [closure_ball _ hρi.ne', mem_closedBall_zero_iff, hu']
      exact hρ i hi
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball (hf i hi) ?_ hmem
    intro z hz
    rw [frontier_ball _ hρi.ne'] at hz
    exact hM i hi z hz
  calc ‖∑ i ∈ s, (c i : ℂ) * f i u‖ ≤ ∑ i ∈ s, ‖(c i : ℂ) * f i u‖ := norm_sum_le _ _
    _ = ∑ i ∈ s, |c i| * ‖f i u‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ i ∈ s, |c i| * M i := by
        refine Finset.sum_le_sum fun i hi => ?_
        exact mul_le_mul_of_nonneg_left (hbound i hi) (abs_nonneg _)

/-! ### Monotonicity of the geometry (piece endpoints in `jbound`) -/

/-- `z(k)` does not increase with `k` (real `k`, `0 ≤ p < 1`).

Proof plan: with `s = 1 - 2k`, `z = p s + √(p² s² + 1 - p²)`; for `s ≤ s'`,
`√(p²s'²+q) - √(p²s²+q) ≥ -p (s' - s)` because `|d/ds √(p²s²+q)| = p²|s|/√(…) < p`; or
algebraically: `zLimbReal` is the positive root of `z² - 2psz - (1-p²) = 0`; compare via
`Real.sqrt_le_sqrt`, `Real.sqrt_lt'` and `nlinarith`. -/
theorem zLimbReal_anti {p k k' : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hkk : k ≤ k') :
    zLimbReal p k' ≤ zLimbReal p k := by
  rcases hp0.eq_or_lt with h | h
  · subst h
    simp [zLimbReal]
  · rcases hkk.eq_or_lt with h' | h'
    · rw [h']
    · exact (codegeom_zLimbReal_strict h hp1 h').le

/-- `z(0) = 1 + p`, `z(1) = 1 - p`.

Proof plan: `unfold zLimbReal; norm_num`; `Real.sqrt_eq_iff`/`Real.sqrt_sq` with
`p² + 1 - p² = 1`. -/
theorem zLimbReal_zero_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    zLimbReal p 0 = 1 + p ∧ zLimbReal p 1 = 1 - p := by
  unfold zLimbReal
  constructor
  · have e : (1 : ℝ) ^ 2 * 0 = 0 := by ring
    have e0 : p ^ 2 * (1 - 2 * (0 : ℝ)) ^ 2 + 1 - p ^ 2 = 1 := by ring
    rw [e0, Real.sqrt_one]
    ring
  · have e1 : p ^ 2 * (1 - 2 * (1 : ℝ)) ^ 2 + 1 - p ^ 2 = 1 := by ring
    rw [e1, Real.sqrt_one]
    ring

/-- Across the limb, `1 - p < z(k) < 1 + p` for `0 < k < 1` (hypotheses of
`P_alpha_eq_PlimbSeries`).

Proof plan: strict versions of `zLimbReal_anti` (or `kVar_zLimbReal` with `kVar_anti`) and
`zLimbReal_zero_one`. -/
theorem zLimbReal_mem_limb {p k : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hk0 : 0 < k) (hk1 : k < 1) :
    1 - p < zLimbReal p k ∧ zLimbReal p k < 1 + p := by
  obtain ⟨h0, h1⟩ := zLimbReal_zero_one hp0.le hp1.le
  constructor
  · have := codegeom_zLimbReal_strict hp0 hp1 hk1
    linarith
  · have := codegeom_zLimbReal_strict hp0 hp1 hk0
    linarith

/-- `z(κ)` does not decrease with `κ` on `(0, ∞)` (`0 < p < 1`).

Proof plan: `Pizzetti.Contact.kappaVar_zIntReal` and `xVar`: for `p < z`,
`κ(z) = 4zp / (1 - (z-p)²)` is increasing in `z`; `zIntReal` is its inverse. Argue by
contradiction: if `z(κ') < z(κ)` with `κ < κ'`, apply monotonicity of `kappaVar` (prove it by
`div_le_div` on `(p, 1+p)`, including `z ≤ p` where `κ ≤ 4p²`), using
`zIntReal_lt_one_add`, `zIntReal_pos`. -/
theorem zIntReal_mono {p κ κ' : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hκ0 : 0 < κ) (hκκ : κ ≤ κ') :
    zIntReal p κ ≤ zIntReal p κ' := by
  have hκ'0 : 0 < κ' := lt_of_lt_of_le hκ0 hκκ
  have ha := zIntReal_pos hp0 hp1 hκ0
  have hb := zIntReal_pos hp0 hp1 hκ'0
  have hp2 : p ^ 2 ≤ 1 := by nlinarith
  have hka := codegeom_zIntReal_key hp2 hκ0.ne'
  have hkb := codegeom_zIntReal_key hp2 hκ'0.ne'
  have key := codegeom_cross_sign hp0 hp1 ha hb hκ0 hκ'0 hka hkb
  by_contra h
  push_neg at h
  have := key.2 h
  linarith

/-- `z(κ = 1) = 1 - p`, and inside the disk `z + p < 1` for `0 < κ < 1` (hypothesis of
`P_alpha_eq_PintSeries`).

Proof plan: `unfold zIntReal hSq`, `(1-2p²)² + 4p²(1-p²) = 1`, `Real.sqrt_one`. Strictness:
`kappaVar_zIntReal` with `κ < 1` and `kappaVar = 1 ↔ z = 1 - p` (for `p < z`;
`(z+p)² = 1` from `4zp = 1 - (z-p)²`), plus `zIntReal_mono`. -/
theorem zIntReal_one_and_lt {p κ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    zIntReal p 1 = 1 - p ∧ zIntReal p κ + p < 1 := by
  have hp2 : p ^ 2 ≤ 1 := by nlinarith
  have h1 : zIntReal p 1 = 1 - p := by
    have e : (1 - 2 * p ^ 2) ^ 2 + hSq p = 1 := by
      unfold hSq
      ring
    unfold zIntReal
    rw [e, Real.sqrt_one]
    ring
  refine ⟨h1, ?_⟩
  have ha := zIntReal_pos hp0 hp1 hκ0
  have hb := zIntReal_pos hp0 hp1 one_pos
  have hka := codegeom_zIntReal_key hp2 hκ0.ne'
  have hkb := codegeom_zIntReal_key hp2 one_ne_zero
  have key := codegeom_cross_sign hp0 hp1 ha hb hκ0 one_pos hka hkb
  by_contra h
  push_neg at h
  have := key.1 (by rw [h1]; linarith)
  linarith

end Pizzetti.Cert
