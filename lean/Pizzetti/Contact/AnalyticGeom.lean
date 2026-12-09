import Mathlib
import Pizzetti.Defs

/-!
# Track 5, part 2: analytic continuation of the geometry (Supplement Lemmas 2–3, Eq. S17)

Supplement Sect. S4.3 (`lem:geom`, the crude bounds after it, `lem:sample`, `eq:Cj`).

* Limb: `z(k) = p(1-2k) + W^{1/2}` with `W = 1 - 4p²k(1-k)` (`zLimb`), `x = 4pzk` (`xLimb`).
* Inside: `z(κ) = (V^{1/2} - p(2-κ)) / κ` with `V = (κ-2p²)² + h²`, `h² = 4p²(1-p²)` (`zInt`),
  `x = 4pz/κ` (`xInt`).
* `exists_log_branch`, `exists_branch_rpow`: analytic branches of `f^λ` with `|f^λ| = |f|^λ` for
  nonvanishing holomorphic `f` on a disk centred on the real axis and positive on its real points.
* Lemma 3 (`norm_le_samples_add`): the `K`-point circle sampling bound.
* Eq. S17 (`norm_zetaC_le`): `|c₀| ≤ 1 + Q`, `|c_j| ≤ Q X^j`, `Q = p² + Z²`.

All square roots are principal: `w ^ (1 / 2 : ℂ)`.
Proof briefs: `plans/track5.md`, items `A1`–`A39`.
-/

noncomputable section

open Complex Metric Set

namespace Pizzetti.Contact

/-! ### Helpers -/

/-- Principal square root of a nonnegative real, computed in `ℂ`. -/
private lemma cpow_half_ofReal {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt x : ℝ) : ℂ) := by
  have e : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [e, ← Complex.ofReal_cpow hx, Real.sqrt_eq_rpow]

/-- The identity map on `ℂ` is differentiable (local name; avoids a Mathlib name clash). -/
private lemma differentiableAt_idC (x : ℂ) : DifferentiableAt ℂ (fun k : ℂ => k) x :=
  differentiableAt_id

/-- Membership of a real point in a complex disk centred on the real axis. -/
private lemma real_of_mem_ball_iff {c R x : ℝ} :
    (x : ℂ) ∈ ball (c : ℂ) R ↔ c - R < x ∧ x < c + R := by
  rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_sub_lt_iff]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-! ### Limb geometry (Lemma 2a) -/

/-- `W = 1 - 4p²k(1-k)`. -/
def WLimb (p : ℝ) (k : ℂ) : ℂ := 1 - 4 * (p : ℂ) ^ 2 * k * (1 - k)

/-- `z(k) = p(1-2k) + W^{1/2}` (principal root). -/
def zLimb (p : ℝ) (k : ℂ) : ℂ := (p : ℂ) * (1 - 2 * k) + WLimb p k ^ (1 / 2 : ℂ)

/-- Real `z(k) = p(1-2k) + √(p²(1-2k)² + 1 - p²)` (Eq. `eq:zk`). -/
def zLimbReal (p k : ℝ) : ℝ := p * (1 - 2 * k) + Real.sqrt (p ^ 2 * (1 - 2 * k) ^ 2 + 1 - p ^ 2)

/-- `x = 4pzk` across the limb. -/
def xLimb (p : ℝ) (k : ℂ) : ℂ := 4 * (p : ℂ) * zLimb p k * k

/-- `‖W - 1‖ < 1` on `4p²|k||1-k| < 1`. -/
theorem norm_WLimb_sub_one_lt {p : ℝ} {k : ℂ} (h : 4 * p ^ 2 * ‖k‖ * ‖1 - k‖ < 1) :
    ‖WLimb p k - 1‖ < 1 := by
  have : WLimb p k - 1 = -(4 * (p : ℂ) ^ 2 * k * (1 - k)) := by unfold WLimb; ring
  rw [this, norm_neg]
  simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

theorem WLimb_re_pos {p : ℝ} {k : ℂ} (h : 4 * p ^ 2 * ‖k‖ * ‖1 - k‖ < 1) :
    0 < (WLimb p k).re := by
  have h1 := norm_WLimb_sub_one_lt h
  have := Complex.abs_re_le_norm (WLimb p k - 1)
  rw [Complex.sub_re, Complex.one_re] at this
  linarith [abs_lt.mp (lt_of_le_of_lt this h1)]

theorem WLimb_mem_slitPlane {p : ℝ} {k : ℂ} (h : 4 * p ^ 2 * ‖k‖ * ‖1 - k‖ < 1) :
    WLimb p k ∈ slitPlane :=
  Complex.mem_slitPlane_iff.2 (Or.inl (WLimb_re_pos h))

theorem differentiableAt_zLimb {p : ℝ} {k : ℂ} (h : 4 * p ^ 2 * ‖k‖ * ‖1 - k‖ < 1) :
    DifferentiableAt ℂ (zLimb p) k := by
  have hW : DifferentiableAt ℂ (fun k : ℂ => WLimb p k) k := by
    unfold WLimb; fun_prop
  have hc : DifferentiableAt ℂ (fun k : ℂ => WLimb p k ^ (1 / 2 : ℂ)) k :=
    DifferentiableAt.cpow_const (c := (1 / 2 : ℂ)) hW (WLimb_mem_slitPlane h)
  have hl : DifferentiableAt ℂ (fun k : ℂ => (p : ℂ) * (1 - 2 * k)) k := by fun_prop
  have e : zLimb p = fun k : ℂ => (p : ℂ) * (1 - 2 * k) + WLimb p k ^ (1 / 2 : ℂ) := rfl
  rw [e]
  exact hl.add hc

theorem differentiableOn_zLimb {p : ℝ} {D : Set ℂ} (hD : ∀ k ∈ D, 4 * p ^ 2 * ‖k‖ * ‖1 - k‖ < 1) :
    DifferentiableOn ℂ (zLimb p) D :=
  fun k hk => (differentiableAt_zLimb (hD k hk)).differentiableWithinAt

/-- `W = p²(1-2k)² + 1 - p²` (polynomial identity). -/
theorem WLimb_eq (p : ℝ) (k : ℂ) :
    WLimb p k = (p : ℂ) ^ 2 * (1 - 2 * k) ^ 2 + 1 - (p : ℂ) ^ 2 := by
  unfold WLimb; ring

/-- `(W^{1/2} + p(1-2k)) (W^{1/2} - p(1-2k)) = 1 - p²`. -/
theorem zLimb_mul_identity (p : ℝ) (k : ℂ) :
    (WLimb p k ^ (1 / 2 : ℂ) + p * (1 - 2 * k)) * (WLimb p k ^ (1 / 2 : ℂ) - p * (1 - 2 * k)) =
      1 - (p : ℂ) ^ 2 := by
  have hs : (WLimb p k ^ (1 / 2 : ℂ)) ^ 2 = WLimb p k := by
    have h2 : (1 / 2 : ℂ) = (2 : ℂ)⁻¹ := by norm_num
    rw [h2]
    exact Complex.cpow_ofNat_inv_pow _ 2
  linear_combination hs + WLimb_eq p k

/-- `z` has no zero (for every complex `k`) when `p² ≠ 1`. -/
theorem zLimb_ne_zero {p : ℝ} (hp : p ^ 2 ≠ 1) (k : ℂ) : zLimb p k ≠ 0 := by
  intro h0
  have h1 : WLimb p k ^ (1 / 2 : ℂ) + p * (1 - 2 * k) = 0 := by
    unfold zLimb at h0
    linear_combination h0
  have h2 := zLimb_mul_identity p k
  rw [h1, zero_mul] at h2
  apply hp
  have h3 : ((p ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
    push_cast
    linear_combination h2
  exact_mod_cast h3

/-- Identity `x = 1 - (z-p)² = 4pzk` for the real limb root (proof of `xVar_zLimbReal`). -/
private lemma xVar_zLimbReal_aux {p : ℝ} (hp : p ^ 2 ≤ 1) (k : ℝ) :
    xVar (zLimbReal p k) p = 4 * p * zLimbReal p k * k := by
  have hnn : 0 ≤ p ^ 2 * (1 - 2 * k) ^ 2 + 1 - p ^ 2 := by
    nlinarith [sq_nonneg (p * (1 - 2 * k))]
  have hs : Real.sqrt (p ^ 2 * (1 - 2 * k) ^ 2 + 1 - p ^ 2) ^ 2
      = p ^ 2 * (1 - 2 * k) ^ 2 + 1 - p ^ 2 := Real.sq_sqrt hnn
  unfold xVar zLimbReal
  linear_combination (-1 : ℝ) * hs

/-- The principal branch agrees with Eq. `eq:zk` on the real axis. -/
theorem zLimb_ofReal {p : ℝ} (hp : p ^ 2 ≤ 1) (k : ℝ) : zLimb p k = (zLimbReal p k : ℂ) := by
  have hnn : 0 ≤ p ^ 2 * (1 - 2 * k) ^ 2 + 1 - p ^ 2 := by
    nlinarith [sq_nonneg (p * (1 - 2 * k))]
  have hW : WLimb p (k : ℂ) = ((p ^ 2 * (1 - 2 * k) ^ 2 + 1 - p ^ 2 : ℝ) : ℂ) := by
    rw [WLimb_eq]
    push_cast
    ring
  unfold zLimb zLimbReal
  rw [hW, cpow_half_ofReal hnn]
  push_cast
  try ring

theorem zLimbReal_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (k : ℝ) : 0 < zLimbReal p k := by
  unfold zLimbReal
  have hp2 : p ^ 2 < 1 := by nlinarith
  have hlt : |p * (1 - 2 * k)| < Real.sqrt (p ^ 2 * (1 - 2 * k) ^ 2 + 1 - p ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_lt_sqrt (sq_nonneg _)
    have e : (p * (1 - 2 * k)) ^ 2 = p ^ 2 * (1 - 2 * k) ^ 2 := by ring
    rw [e]
    linarith
  have := neg_abs_le (p * (1 - 2 * k))
  linarith

/-- For `k ≥ 0`, `z(k) ≤ 1 + p` (since `x = 4pzk ≥ 0`). -/
theorem zLimbReal_le_one_add {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) {k : ℝ} (hk : 0 ≤ k) :
    zLimbReal p k ≤ 1 + p := by
  have hz := zLimbReal_pos hp0 hp1 k
  have hp2 : p ^ 2 ≤ 1 := by nlinarith
  have hx := xVar_zLimbReal_aux hp2 k
  have hnn : 0 ≤ 4 * p * zLimbReal p k * k := by
    have h1 : 0 ≤ p * zLimbReal p k := mul_nonneg hp0 hz.le
    nlinarith
  unfold xVar at hx
  nlinarith

/-- `z(k)` inverts `k = x / (4zp)`. -/
theorem kVar_zLimbReal {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℝ) :
    kVar (zLimbReal p k) p = k := by
  have hz := zLimbReal_pos hp0.le hp1 k
  have hp2 : p ^ 2 ≤ 1 := by nlinarith
  have hx := xVar_zLimbReal_aux hp2 k
  unfold kVar
  rw [hx, div_eq_iff (mul_ne_zero (mul_ne_zero four_ne_zero hz.ne') hp0.ne')]
  ring

theorem xVar_zLimbReal {p : ℝ} (hp : p ^ 2 ≤ 1) (k : ℝ) :
    xVar (zLimbReal p k) p = 4 * p * zLimbReal p k * k :=
  xVar_zLimbReal_aux hp k

/-- Crude bound (supplement l. 270): `|z| ≤ p(1 + 2|k|) + (1 + 4p²|k||1-k|)^{1/2}`. -/
theorem norm_zLimb_le {p : ℝ} (hp : 0 ≤ p) (k : ℂ) :
    ‖zLimb p k‖ ≤ p * (1 + 2 * ‖k‖) + Real.sqrt (1 + 4 * p ^ 2 * ‖k‖ * ‖1 - k‖) := by
  have h1 : ‖(p : ℂ) * (1 - 2 * k)‖ ≤ p * (1 + 2 * ‖k‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
    apply mul_le_mul_of_nonneg_left _ hp
    calc ‖(1 : ℂ) - 2 * k‖ ≤ ‖(1 : ℂ)‖ + ‖2 * k‖ := norm_sub_le _ _
      _ = 1 + 2 * ‖k‖ := by rw [norm_one, norm_mul]; norm_num
  have hWn : ‖WLimb p k‖ ≤ 1 + 4 * p ^ 2 * ‖k‖ * ‖1 - k‖ := by
    unfold WLimb
    calc ‖(1 : ℂ) - 4 * (p : ℂ) ^ 2 * k * (1 - k)‖
        ≤ ‖(1 : ℂ)‖ + ‖4 * (p : ℂ) ^ 2 * k * (1 - k)‖ := norm_sub_le _ _
      _ = 1 + 4 * p ^ 2 * ‖k‖ * ‖1 - k‖ := by
        simp [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_assoc]
  have hpow : ‖WLimb p k ^ (1 / 2 : ℂ)‖ = ‖WLimb p k‖ ^ (1 / 2 : ℝ) := by
    have e : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [e, Complex.norm_cpow_real]
  have h2 : ‖WLimb p k ^ (1 / 2 : ℂ)‖ ≤ Real.sqrt (1 + 4 * p ^ 2 * ‖k‖ * ‖1 - k‖) := by
    rw [hpow, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow (norm_nonneg _) hWn (by norm_num)
  unfold zLimb
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

theorem norm_xLimb (p : ℝ) (hp : 0 ≤ p) (k : ℂ) :
    ‖xLimb p k‖ = 4 * p * ‖zLimb p k‖ * ‖k‖ := by
  simp [xLimb, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp, mul_assoc]

/-! ### Interior geometry (Lemma 2b) -/

/-- `h² = 4p²(1-p²)`. -/
def hSq (p : ℝ) : ℝ := 4 * p ^ 2 * (1 - p ^ 2)

/-- `V = (κ - 2p²)² + h²`. -/
def VInt (p : ℝ) (κ : ℂ) : ℂ := (κ - 2 * (p : ℂ) ^ 2) ^ 2 + (hSq p : ℂ)

/-- `z(κ) = (V^{1/2} - p(2-κ)) / κ` (principal root). -/
def zInt (p : ℝ) (κ : ℂ) : ℂ := (VInt p κ ^ (1 / 2 : ℂ) - (p : ℂ) * (2 - κ)) / κ

/-- Real `z(κ) = (√((κ-2p²)² + h²) - p(2-κ)) / κ`. -/
def zIntReal (p κ : ℝ) : ℝ := (Real.sqrt ((κ - 2 * p ^ 2) ^ 2 + hSq p) - p * (2 - κ)) / κ

/-- `x = 4pz/κ` inside the disk. -/
def xInt (p : ℝ) (κ : ℂ) : ℂ := 4 * (p : ℂ) * zInt p κ / κ

/-- The bracket of Eq. `eq:ReV`: `c² + h² - r² + 2crv + 2r²v²`, `c = κ₀ - 2p²`. -/
def reVBracket (p κ₀ r v : ℝ) : ℝ :=
  (κ₀ - 2 * p ^ 2) ^ 2 + hSq p - r ^ 2 + 2 * (κ₀ - 2 * p ^ 2) * r * v + 2 * r ^ 2 * v ^ 2

/-- `Re V` on the closed disk is bounded below by the bracket of Eq. `eq:ReV` at some
`v ∈ [-1, 1]` (elementary form of the minimum principle). -/
theorem exists_reVBracket_le {p κ₀ r : ℝ} (hr : 0 < r) {κ : ℂ}
    (hκ : κ ∈ closedBall (κ₀ : ℂ) r) :
    ∃ v ∈ Icc (-1 : ℝ) 1, reVBracket p κ₀ r v ≤ (VInt p κ).re := by
  have hκ' : dist κ (κ₀ : ℂ) ≤ r := hκ
  rw [Complex.dist_eq] at hκ'
  have h2 : ‖κ - (κ₀ : ℂ)‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hκ' 2
  rw [Complex.sq_norm, Complex.normSq_apply] at h2
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
    sub_zero] at h2
  have ha : (κ.re - κ₀) ^ 2 ≤ r ^ 2 := by nlinarith [mul_self_nonneg κ.im]
  have hVeq : VInt p κ = (κ - ((2 * p ^ 2 : ℝ) : ℂ)) ^ 2 + ((hSq p : ℝ) : ℂ) := by
    unfold VInt
    push_cast
    ring
  have hV : (VInt p κ).re = (κ.re - 2 * p ^ 2) ^ 2 - κ.im ^ 2 + hSq p := by
    rw [hVeq]
    simp only [Complex.add_re, sq, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hlo : -r ≤ κ.re - κ₀ := by nlinarith
  have hhi : κ.re - κ₀ ≤ r := by nlinarith
  refine ⟨(κ.re - κ₀) / r, ⟨?_, ?_⟩, ?_⟩
  · rw [le_div_iff₀ hr]
    linarith
  · rw [div_le_iff₀ hr]
    linarith
  · unfold reVBracket
    rw [hV]
    have e1 : 2 * (κ₀ - 2 * p ^ 2) * r * ((κ.re - κ₀) / r)
        = 2 * (κ₀ - 2 * p ^ 2) * (κ.re - κ₀) := by
      field_simp
    have e2 : 2 * r ^ 2 * ((κ.re - κ₀) / r) ^ 2 = 2 * (κ.re - κ₀) ^ 2 := by
      field_simp
    rw [e1, e2]
    nlinarith [h2]

/-- Condition (`eq:ReV`) gives `Re V > 0` on the closed disk. -/
theorem VInt_re_pos {p κ₀ r : ℝ} (hr : 0 < r)
    (hReV : ∀ v ∈ Icc (-1 : ℝ) 1, 0 < reVBracket p κ₀ r v) {κ : ℂ}
    (hκ : κ ∈ closedBall (κ₀ : ℂ) r) : 0 < (VInt p κ).re := by
  obtain ⟨v, hv, hle⟩ := exists_reVBracket_le hr hκ
  linarith [hReV v hv]

/-- `(V^{1/2} - p(2-κ)) (V^{1/2} + p(2-κ)) = (1-p²) κ²`. -/
theorem zInt_mul_identity (p : ℝ) (κ : ℂ) :
    (VInt p κ ^ (1 / 2 : ℂ) - p * (2 - κ)) * (VInt p κ ^ (1 / 2 : ℂ) + p * (2 - κ)) =
      (1 - (p : ℂ) ^ 2) * κ ^ 2 := by
  have hs : (VInt p κ ^ (1 / 2 : ℂ)) ^ 2 = VInt p κ := by
    have h2 : (1 / 2 : ℂ) = (2 : ℂ)⁻¹ := by norm_num
    rw [h2]
    exact Complex.cpow_ofNat_inv_pow _ 2
  have hV : VInt p κ = (κ - 2 * (p : ℂ) ^ 2) ^ 2 + 4 * (p : ℂ) ^ 2 * (1 - (p : ℂ) ^ 2) := by
    unfold VInt hSq
    push_cast
    ring
  linear_combination hs + hV

theorem zInt_ne_zero {p : ℝ} (hp : p ^ 2 ≠ 1) {κ : ℂ} (hκ : κ ≠ 0) : zInt p κ ≠ 0 := by
  intro h0
  unfold zInt at h0
  have hk : VInt p κ ^ (1 / 2 : ℂ) - (p : ℂ) * (2 - κ) = 0 := by
    rcases div_eq_zero_iff.mp h0 with h | h
    · exact h
    · exact absurd h hκ
  have h2 := zInt_mul_identity p κ
  rw [hk, zero_mul] at h2
  have hp' : (1 - (p : ℂ) ^ 2) ≠ 0 := by
    intro h
    apply hp
    have : ((p ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      push_cast
      linear_combination -h
    exact_mod_cast this
  have h3 : κ ^ 2 = 0 := by
    have := h2.symm
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hp'
    · exact h
  exact hκ (pow_eq_zero_iff two_ne_zero |>.mp h3)

theorem differentiableAt_zInt {p : ℝ} {κ : ℂ} (hV : 0 < (VInt p κ).re) (hκ : κ ≠ 0) :
    DifferentiableAt ℂ (zInt p) κ := by
  have hVd : DifferentiableAt ℂ (fun κ : ℂ => VInt p κ) κ := by
    unfold VInt; fun_prop
  have hc : DifferentiableAt ℂ (fun κ : ℂ => VInt p κ ^ (1 / 2 : ℂ)) κ :=
    DifferentiableAt.cpow_const (c := (1 / 2 : ℂ)) hVd
      (Complex.mem_slitPlane_iff.2 (Or.inl hV))
  have hnum : DifferentiableAt ℂ
      (fun κ : ℂ => VInt p κ ^ (1 / 2 : ℂ) - (p : ℂ) * (2 - κ)) κ :=
    hc.sub (by fun_prop)
  have e : zInt p = fun κ : ℂ => (VInt p κ ^ (1 / 2 : ℂ) - (p : ℂ) * (2 - κ)) / κ := rfl
  rw [e]
  exact hnum.div (differentiableAt_idC κ) hκ

theorem zInt_ofReal {p : ℝ} (hp : p ^ 2 ≤ 1) (κ : ℝ) : zInt p κ = (zIntReal p κ : ℂ) := by
  have hS0 : 0 ≤ hSq p := by
    unfold hSq
    exact mul_nonneg (by positivity) (by linarith)
  have hnn : 0 ≤ (κ - 2 * p ^ 2) ^ 2 + hSq p := add_nonneg (sq_nonneg _) hS0
  have hV : VInt p κ = (((κ - 2 * p ^ 2) ^ 2 + hSq p : ℝ) : ℂ) := by
    unfold VInt
    push_cast
    try ring
  unfold zInt zIntReal
  rw [hV, cpow_half_ofReal hnn]
  push_cast
  try ring

/-- Real `z(κ)` on the interior is positive for `κ > 0`. -/
theorem zIntReal_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {κ : ℝ} (hκ : 0 < κ) :
    0 < zIntReal p κ := by
  unfold zIntReal
  apply div_pos _ hκ
  rw [sub_pos]
  have hp2 : p ^ 2 < 1 := by nlinarith
  have h1p : 0 < 1 - p ^ 2 := by linarith
  have hkey : (p * (2 - κ)) ^ 2 < (κ - 2 * p ^ 2) ^ 2 + hSq p := by
    unfold hSq
    nlinarith [mul_pos h1p (pow_pos hκ 2)]
  calc p * (2 - κ) ≤ |p * (2 - κ)| := le_abs_self _
    _ = Real.sqrt ((p * (2 - κ)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ < Real.sqrt ((κ - 2 * p ^ 2) ^ 2 + hSq p) := Real.sqrt_lt_sqrt (sq_nonneg _) hkey

/-- Key identity for the real interior root: `κ (1 - (z-p)²) = 4pz` with `z = zIntReal p κ`. -/
private lemma zIntReal_key {p κ : ℝ} (hp : p ^ 2 ≤ 1) (hκ : κ ≠ 0) :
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

/-- `x = 1 - (z-p)²` on the interior, as `4pz/κ`. -/
private lemma xVar_zIntReal_eq {p κ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hκ : 0 < κ) :
    xVar (zIntReal p κ) p = 4 * p * zIntReal p κ / κ := by
  have hk := zIntReal_key (by nlinarith : p ^ 2 ≤ 1) hκ.ne'
  unfold xVar
  rw [eq_div_iff hκ.ne']
  linear_combination hk

theorem zIntReal_lt_one_add {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {κ : ℝ} (hκ : 0 < κ) :
    zIntReal p κ < 1 + p := by
  have hz := zIntReal_pos hp0 hp1 hκ
  have hk := zIntReal_key (by nlinarith : p ^ 2 ≤ 1) hκ.ne'
  have hpos : 0 < κ * (1 - (zIntReal p κ - p) ^ 2) := by
    rw [hk]
    nlinarith [mul_pos hp0 hz]
  have h1 : 0 < 1 - (zIntReal p κ - p) ^ 2 := by
    by_contra hc
    push_neg at hc
    nlinarith
  nlinarith

/-- `z(κ)` inverts `κ = 4zp / x`. -/
theorem kappaVar_zIntReal {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {κ : ℝ} (hκ : 0 < κ) :
    kappaVar (zIntReal p κ) p = κ := by
  have hz := zIntReal_pos hp0 hp1 hκ
  rw [kappaVar, xVar_zIntReal_eq hp0 hp1 hκ]
  field_simp

/-- `d = |κ₀ - 2p² - ih|`, `h = √(h²)`. -/
def dInt (p κ₀ : ℝ) : ℝ := ‖(κ₀ : ℂ) - 2 * (p : ℂ) ^ 2 - I * (Real.sqrt (hSq p) : ℂ)‖

/-- `|V| ≤ (d + r)²` on the closed disk. -/
theorem norm_VInt_le {p κ₀ r : ℝ} (hp : p ^ 2 ≤ 1) {κ : ℂ} (hκ : κ ∈ closedBall (κ₀ : ℂ) r) :
    ‖VInt p κ‖ ≤ (dInt p κ₀ + r) ^ 2 := by
  have hκ' : dist κ (κ₀ : ℂ) ≤ r := hκ
  have hr0 : 0 ≤ r := dist_nonneg.trans hκ'
  have hκd : ‖κ - (κ₀ : ℂ)‖ ≤ r := by rwa [dist_eq_norm] at hκ'
  have hS0 : 0 ≤ hSq p := by
    unfold hSq
    exact mul_nonneg (by positivity) (by linarith)
  have hsq : ((Real.sqrt (hSq p) : ℝ) : ℂ) ^ 2 = ((hSq p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hS0]
  have hV : VInt p κ = ((κ - 2 * (p : ℂ) ^ 2) - I * (Real.sqrt (hSq p) : ℂ))
      * ((κ - 2 * (p : ℂ) ^ 2) + I * (Real.sqrt (hSq p) : ℂ)) := by
    unfold VInt
    linear_combination (-1 : ℂ) * hsq + ((Real.sqrt (hSq p) : ℂ)) ^ 2 * Complex.I_sq
  have hd0 : 0 ≤ dInt p κ₀ := by
    unfold dInt
    exact norm_nonneg _
  have hconj : ‖(κ₀ : ℂ) - 2 * (p : ℂ) ^ 2 + I * (Real.sqrt (hSq p) : ℂ)‖ = dInt p κ₀ := by
    unfold dInt
    have e : (starRingEnd ℂ) ((κ₀ : ℂ) - 2 * (p : ℂ) ^ 2 - I * (Real.sqrt (hSq p) : ℂ))
        = (κ₀ : ℂ) - 2 * (p : ℂ) ^ 2 + I * (Real.sqrt (hSq p) : ℂ) := by
      simp only [map_sub, map_mul, map_pow, map_neg, Complex.conj_ofReal, Complex.conj_I,
        map_ofNat, mul_neg, neg_mul, sub_neg_eq_add]
    rw [← e, Complex.norm_conj]
  have hd1 : ‖(κ - 2 * (p : ℂ) ^ 2) - I * (Real.sqrt (hSq p) : ℂ)‖ ≤ dInt p κ₀ + r := by
    have e : (κ - 2 * (p : ℂ) ^ 2) - I * (Real.sqrt (hSq p) : ℂ)
        = (((κ₀ : ℂ) - 2 * (p : ℂ) ^ 2) - I * (Real.sqrt (hSq p) : ℂ)) + (κ - (κ₀ : ℂ)) := by
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    unfold dInt
    exact add_le_add le_rfl hκd
  have hd2 : ‖(κ - 2 * (p : ℂ) ^ 2) + I * (Real.sqrt (hSq p) : ℂ)‖ ≤ dInt p κ₀ + r := by
    have e : (κ - 2 * (p : ℂ) ^ 2) + I * (Real.sqrt (hSq p) : ℂ)
        = (((κ₀ : ℂ) - 2 * (p : ℂ) ^ 2) + I * (Real.sqrt (hSq p) : ℂ)) + (κ - (κ₀ : ℂ)) := by
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [hconj]
    linarith
  rw [hV, norm_mul, show (dInt p κ₀ + r) ^ 2 = (dInt p κ₀ + r) * (dInt p κ₀ + r) by ring]
  exact mul_le_mul hd1 hd2 (norm_nonneg _) (by linarith)

/-- Crude bound (supplement l. 270): `|z| ≤ (d + r + p(2 + |κ|)) / |κ|`. -/
theorem norm_zInt_le {p κ₀ r : ℝ} (hp0 : 0 ≤ p) (hp : p ^ 2 ≤ 1) (hr : 0 ≤ r) {κ : ℂ}
    (hκ : κ ∈ closedBall (κ₀ : ℂ) r) :
    ‖zInt p κ‖ ≤ (dInt p κ₀ + r + p * (2 + ‖κ‖)) / ‖κ‖ := by
  have hV := norm_VInt_le hp hκ
  have hd0 : 0 ≤ dInt p κ₀ := by
    unfold dInt
    exact norm_nonneg _
  have h1 : ‖VInt p κ ^ (1 / 2 : ℂ)‖ ≤ dInt p κ₀ + r := by
    have e : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [e, Complex.norm_cpow_real]
    calc ‖VInt p κ‖ ^ (1 / 2 : ℝ) ≤ ((dInt p κ₀ + r) ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg _) hV (by norm_num)
      _ = dInt p κ₀ + r := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by linarith)]
  have h2 : ‖(p : ℂ) * (2 - κ)‖ ≤ p * (2 + ‖κ‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp0]
    apply mul_le_mul_of_nonneg_left _ hp0
    calc ‖(2 : ℂ) - κ‖ ≤ ‖(2 : ℂ)‖ + ‖κ‖ := norm_sub_le _ _
      _ = 2 + ‖κ‖ := by norm_num
  unfold zInt
  rw [norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖VInt p κ ^ (1 / 2 : ℂ) - (p : ℂ) * (2 - κ)‖
      ≤ ‖VInt p κ ^ (1 / 2 : ℂ)‖ + ‖(p : ℂ) * (2 - κ)‖ := norm_sub_le _ _
    _ ≤ dInt p κ₀ + r + p * (2 + ‖κ‖) := add_le_add h1 h2

theorem norm_xInt (p : ℝ) (hp : 0 ≤ p) (κ : ℂ) :
    ‖xInt p κ‖ = 4 * p * ‖zInt p κ‖ / ‖κ‖ := by
  simp [xInt, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp,
    mul_assoc]

/-! ### Analytic branches of powers (Lemma 2, last clause) -/

/-- A nonvanishing holomorphic function on a disk centred on the real axis, positive on its real
points, has a holomorphic logarithm that is real (`= Real.log`) on the real points. -/
theorem exists_log_branch {c R : ℝ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (c : ℂ) R))
    (hf0 : ∀ u ∈ ball (c : ℂ) R, f u ≠ 0)
    (hreal : ∀ x : ℝ, (x : ℂ) ∈ ball (c : ℂ) R → (f x).im = 0 ∧ 0 < (f x).re) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball (c : ℂ) R) ∧
      (∀ u ∈ ball (c : ℂ) R, exp (L u) = f u) ∧
      ∀ x : ℝ, (x : ℂ) ∈ ball (c : ℂ) R → L x = (Real.log (f x).re : ℂ) := by
  rcases le_or_gt R 0 with hR | hR
  · have hE : ball (c : ℂ) R = ∅ := Metric.ball_eq_empty.2 hR
    refine ⟨fun _ => 0, differentiableOn_const _, ?_, ?_⟩
    · intro u hu
      simp [hE] at hu
    · intro x hx
      simp [hE] at hx
  · have hcB : (c : ℂ) ∈ ball (c : ℂ) R := Metric.mem_ball_self hR
    have hdiff : ∀ u ∈ ball (c : ℂ) R, DifferentiableAt ℂ f u := fun u hu =>
      (hf u hu).differentiableAt (isOpen_ball.mem_nhds hu)
    have hg : DifferentiableOn ℂ (fun u => deriv f u / f u) (ball (c : ℂ) R) :=
      (hf.deriv isOpen_ball).div hf hf0
    obtain ⟨G, hGc, hG⟩ := (hg.isExactOn_ball).with_val_at (c : ℂ) (Complex.log (f (c : ℂ)))
    have hGd : ∀ u ∈ ball (c : ℂ) R, HasDerivAt G (deriv f u / f u) u := fun u hu => hG u hu
    have hGdiff : DifferentiableOn ℂ G (ball (c : ℂ) R) :=
      fun u hu => (hGd u hu).differentiableAt.differentiableWithinAt
    have hexp : ∀ u ∈ ball (c : ℂ) R, Complex.exp (G u) = f u := by
      have hconst_deriv : ∀ u ∈ ball (c : ℂ) R,
          HasDerivAt (fun u => f u * Complex.exp (-G u)) 0 u := by
        intro u hu
        have h1 := (hdiff u hu).hasDerivAt
        have h2 := ((hGd u hu).neg).cexp
        have h3 := h1.mul h2
        convert h3 using 1
        have hdf : f u * (deriv f u / f u) = deriv f u := by
          field_simp [hf0 u hu]
        linear_combination (Complex.exp (-G u)) * hdf
      have hcst : ∀ u ∈ ball (c : ℂ) R,
          f (c : ℂ) * Complex.exp (-G (c : ℂ)) = f u * Complex.exp (-G u) := fun u hu =>
        (isOpen_ball).is_const_of_deriv_eq_zero (convex_ball (c : ℂ) R).isPreconnected
          (fun y hy => (hconst_deriv y hy).differentiableAt.differentiableWithinAt)
          (fun y hy => (hconst_deriv y hy).deriv) hcB hu
      intro u hu
      have hc1 : f (c : ℂ) * Complex.exp (-G (c : ℂ)) = 1 := by
        rw [hGc, Complex.exp_neg, Complex.exp_log (hf0 _ hcB), mul_inv_cancel₀ (hf0 _ hcB)]
      have h1 := hcst u hu
      have h2 : f u * Complex.exp (-G u) = 1 := by
        linear_combination hc1 - h1
      have h3 : Complex.exp (G u) * Complex.exp (-G u) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      linear_combination (-(Complex.exp (G u))) * h2 + (f u) * h3
    refine ⟨G, hGdiff, hexp, ?_⟩
    intro x hx
    have hxI : x ∈ Set.Ioo (c - R) (c + R) := real_of_mem_ball_iff.1 hx
    have hcI : c ∈ Set.Ioo (c - R) (c + R) := ⟨by linarith, by linarith⟩
    have hφ : ∀ y ∈ Set.Ioo (c - R) (c + R),
        HasDerivAt (fun t : ℝ => G (t : ℂ) - Complex.log (f (t : ℂ))) 0 y := by
      intro y hy
      have hyb : (y : ℂ) ∈ ball (c : ℂ) R := real_of_mem_ball_iff.2 hy
      have hG' : HasDerivAt (fun t : ℝ => G (t : ℂ)) (deriv f (y : ℂ) / f (y : ℂ)) y :=
        (hGd _ hyb).comp_ofReal
      have hf' : HasDerivAt (fun t : ℝ => f (t : ℂ)) (deriv f (y : ℂ)) y :=
        (hdiff _ hyb).hasDerivAt.comp_ofReal
      have hlog : HasDerivAt (fun t : ℝ => Complex.log (f (t : ℂ)))
          (deriv f (y : ℂ) / f (y : ℂ)) y :=
        hf'.clog_real (Complex.mem_slitPlane_iff.2 (Or.inl (hreal y hyb).2))
      convert hG'.sub hlog using 1
      ring
    have hconst := (isOpen_Ioo : IsOpen (Set.Ioo (c - R) (c + R))).is_const_of_deriv_eq_zero
      isPreconnected_Ioo
      (fun y hy => (hφ y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hφ y hy).deriv) hxI hcI
    have hφx : G (x : ℂ) - Complex.log (f (x : ℂ)) = G (c : ℂ) - Complex.log (f (c : ℂ)) :=
      hconst
    have hGx : G (x : ℂ) = Complex.log (f (x : ℂ)) := by
      linear_combination hφx + hGc
    have hre : f (x : ℂ) = ((f (x : ℂ)).re : ℂ) :=
      Complex.ext (by simp) (by simp [(hreal x hx).1])
    rw [hGx, Complex.ofReal_log (hreal x hx).2.le]
    congr 1

/-- Analytic branch `F = f^λ` with `|F| = |f|^λ`, agreeing with the real power on real points. -/
theorem exists_branch_rpow {c R : ℝ} (lam : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (c : ℂ) R)) (hf0 : ∀ u ∈ ball (c : ℂ) R, f u ≠ 0)
    (hreal : ∀ x : ℝ, (x : ℂ) ∈ ball (c : ℂ) R → (f x).im = 0 ∧ 0 < (f x).re) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball (c : ℂ) R) ∧
      (∀ u ∈ ball (c : ℂ) R, ‖F u‖ = ‖f u‖ ^ lam) ∧
      ∀ x : ℝ, (x : ℂ) ∈ ball (c : ℂ) R → F x = (((f x).re ^ lam : ℝ) : ℂ) := by
  obtain ⟨L, hLd, hL, hLr⟩ := exists_log_branch hf hf0 hreal
  refine ⟨fun u => Complex.exp ((lam : ℂ) * L u), ?_, ?_, ?_⟩
  · exact (hLd.const_mul (lam : ℂ)).cexp
  · intro u hu
    have hnorm : ‖f u‖ = Real.exp (L u).re := by
      rw [← hL u hu, Complex.norm_exp]
    show ‖Complex.exp ((lam : ℂ) * L u)‖ = ‖f u‖ ^ lam
    rw [Complex.norm_exp, Complex.re_ofReal_mul, hnorm, ← Real.exp_mul]
    congr 1
    ring
  · intro x hx
    have hr := (hreal x hx).2
    show Complex.exp ((lam : ℂ) * L x) = (((f x).re ^ lam : ℝ) : ℂ)
    rw [hLr x hx, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.rpow_def_of_pos hr]
    congr 1
    rw [mul_comm]

/-- On a disk with `4p²|k||1-k| < 1`, `(4pz)^{γ+1}` has an analytic branch. -/
theorem exists_branch_4pz_limb {p γ c R : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hD : ∀ k ∈ ball (c : ℂ) R, 4 * p ^ 2 * ‖k‖ * ‖1 - k‖ < 1) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball (c : ℂ) R) ∧
      (∀ k ∈ ball (c : ℂ) R, ‖F k‖ = ‖4 * (p : ℂ) * zLimb p k‖ ^ (γ + 1)) ∧
      ∀ k : ℝ, (k : ℂ) ∈ ball (c : ℂ) R → F k = (((4 * p * zLimbReal p k) ^ (γ + 1) : ℝ) : ℂ) := by
  have hp2 : p ^ 2 ≤ 1 := by nlinarith
  have hpsq : p ^ 2 ≠ 1 := ne_of_lt (by nlinarith)
  have hfz : ∀ k : ℝ, 4 * (p : ℂ) * zLimb p k = ((4 * p * zLimbReal p k : ℝ) : ℂ) := by
    intro k
    rw [zLimb_ofReal hp2 k]
    push_cast
    try ring
  have hdiff : DifferentiableOn ℂ (fun k => 4 * (p : ℂ) * zLimb p k) (ball (c : ℂ) R) :=
    (differentiableOn_zLimb hD).const_mul (4 * (p : ℂ))
  have hne : ∀ k ∈ ball (c : ℂ) R, 4 * (p : ℂ) * zLimb p k ≠ 0 := fun k _ =>
    mul_ne_zero (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) (Complex.ofReal_ne_zero.mpr hp0.ne'))
      (zLimb_ne_zero hpsq k)
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ ball (c : ℂ) R →
      (4 * (p : ℂ) * zLimb p x).im = 0 ∧ 0 < (4 * (p : ℂ) * zLimb p x).re := by
    intro x _
    rw [hfz x, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, mul_pos (mul_pos (by norm_num) hp0) (zLimbReal_pos hp0.le hp1 x)⟩
  obtain ⟨F, hFd, hFn, hFr⟩ := exists_branch_rpow (c := c) (R := R) (γ + 1) hdiff hne hreal
  refine ⟨F, hFd, hFn, fun k hk => ?_⟩
  have hre : (4 * (p : ℂ) * zLimb p k).re = 4 * p * zLimbReal p k := by
    rw [hfz k, Complex.ofReal_re]
  rw [hFr k hk]
  simp only [hre]

/-- If moreover `0 ∉ D` and `c > 0`, `x^{γ+1} = (4pzk)^{γ+1}` has an analytic branch. -/
theorem exists_branch_xLimb {p γ c R : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hc : 0 < c) (hRc : R ≤ c)
    (hD : ∀ k ∈ ball (c : ℂ) R, 4 * p ^ 2 * ‖k‖ * ‖1 - k‖ < 1) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball (c : ℂ) R) ∧
      (∀ k ∈ ball (c : ℂ) R, ‖F k‖ = ‖xLimb p k‖ ^ (γ + 1)) ∧
      ∀ k : ℝ, (k : ℂ) ∈ ball (c : ℂ) R → F k = ((xVar (zLimbReal p k) p ^ (γ + 1) : ℝ) : ℂ) := by
  have hp2 : p ^ 2 ≤ 1 := by nlinarith
  have hpsq : p ^ 2 ≠ 1 := ne_of_lt (by nlinarith)
  have hk0 : ∀ k ∈ ball (c : ℂ) R, k ≠ 0 := by
    intro k hk h0
    have h1 : dist k (c : ℂ) < R := hk
    rw [h0, Complex.dist_eq, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hc] at h1
    linarith
  have hxr : ∀ x : ℝ, xLimb p (x : ℂ) = ((4 * p * zLimbReal p x * x : ℝ) : ℂ) := by
    intro x
    unfold xLimb
    rw [zLimb_ofReal hp2 x]
    push_cast
    try ring
  have hpos : ∀ x : ℝ, (x : ℂ) ∈ ball (c : ℂ) R → 0 < x := by
    intro x hx
    have := (real_of_mem_ball_iff.1 hx).1
    linarith
  have hdiff : DifferentiableOn ℂ (fun k => xLimb p k) (ball (c : ℂ) R) := by
    unfold xLimb
    exact ((differentiableOn_zLimb hD).const_mul (4 * (p : ℂ))).mul differentiableOn_id
  have hne : ∀ k ∈ ball (c : ℂ) R, xLimb p k ≠ 0 := by
    intro k hk
    unfold xLimb
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) (Complex.ofReal_ne_zero.mpr hp0.ne'))
      (zLimb_ne_zero hpsq k)) (hk0 k hk)
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ ball (c : ℂ) R →
      (xLimb p x).im = 0 ∧ 0 < (xLimb p x).re := by
    intro x hx
    rw [hxr x, Complex.ofReal_im, Complex.ofReal_re]
    have hx0 := hpos x hx
    have hz := zLimbReal_pos hp0.le hp1 x
    exact ⟨rfl, mul_pos (mul_pos (mul_pos (by norm_num) hp0) hz) hx0⟩
  obtain ⟨F, hFd, hFn, hFr⟩ := exists_branch_rpow (c := c) (R := R) (γ + 1) hdiff hne hreal
  refine ⟨F, hFd, hFn, fun k hk => ?_⟩
  have hre : (xLimb p k).re = 4 * p * zLimbReal p k * k := by
    rw [hxr k, Complex.ofReal_re]
  rw [hFr k hk, xVar_zLimbReal hp2 k]
  simp only [hre]

/-- If `0 ∉ D` and `c > 0`, the principal `√k` is analytic on `D` (no branch choice needed). -/
theorem differentiableOn_sqrt_of_pos {c R : ℝ} (hc : 0 < c) (hRc : R ≤ c) :
    DifferentiableOn ℂ (fun k : ℂ => k ^ (1 / 2 : ℂ)) (ball (c : ℂ) R) := by
  intro k hk
  have hk' : dist k (c : ℂ) < R := hk
  rw [Complex.dist_eq] at hk'
  have h1 : |k.re - c| ≤ ‖k - (c : ℂ)‖ := by
    have := Complex.abs_re_le_norm (k - (c : ℂ))
    simpa using this
  have h2 : |k.re - c| < R := lt_of_le_of_lt h1 hk'
  have hre : 0 < k.re := by
    have := (abs_lt.1 h2).1
    linarith
  exact ((differentiableAt_idC k).cpow_const (c := (1 / 2 : ℂ))
    (Complex.mem_slitPlane_iff.2 (Or.inl hre))).differentiableWithinAt

/-- Inside the disk: `x^{γ+1} = (4pz/κ)^{γ+1}` has an analytic branch under (`eq:ReV`). -/
theorem exists_branch_xInt {p γ κ₀ r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hκ₀ : 0 < κ₀)
    (hr : 0 < r) (hrκ : r ≤ κ₀) (hReV : ∀ v ∈ Icc (-1 : ℝ) 1, 0 < reVBracket p κ₀ r v) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball (κ₀ : ℂ) r) ∧
      (∀ κ ∈ ball (κ₀ : ℂ) r, ‖F κ‖ = ‖xInt p κ‖ ^ (γ + 1)) ∧
      ∀ κ : ℝ, (κ : ℂ) ∈ ball (κ₀ : ℂ) r →
        F κ = ((xVar (zIntReal p κ) p ^ (γ + 1) : ℝ) : ℂ) := by
  have hp2 : p ^ 2 ≤ 1 := by nlinarith
  have hpsq : p ^ 2 ≠ 1 := ne_of_lt (by nlinarith)
  have hsub : ball (κ₀ : ℂ) r ⊆ closedBall (κ₀ : ℂ) r := ball_subset_closedBall
  have hk0 : ∀ κ ∈ ball (κ₀ : ℂ) r, κ ≠ 0 := by
    intro κ hκ h0
    have h1 : dist κ (κ₀ : ℂ) < r := hκ
    rw [h0, Complex.dist_eq, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hκ₀] at h1
    linarith
  have hVre : ∀ κ ∈ ball (κ₀ : ℂ) r, 0 < (VInt p κ).re := fun κ hκ =>
    VInt_re_pos hr hReV (hsub hκ)
  have hdiff : DifferentiableOn ℂ (fun κ => xInt p κ) (ball (κ₀ : ℂ) r) := by
    intro κ hκ
    unfold xInt
    exact (((differentiableAt_zInt (hVre κ hκ) (hk0 κ hκ)).const_mul (4 * (p : ℂ))).div
      (differentiableAt_idC κ) (hk0 κ hκ)).differentiableWithinAt
  have hne : ∀ κ ∈ ball (κ₀ : ℂ) r, xInt p κ ≠ 0 := by
    intro κ hκ
    unfold xInt
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) (Complex.ofReal_ne_zero.mpr hp0.ne'))
      (zInt_ne_zero hpsq (hk0 κ hκ))) (hk0 κ hκ)
  have hpos : ∀ κ : ℝ, (κ : ℂ) ∈ ball (κ₀ : ℂ) r → 0 < κ := by
    intro κ hκ
    have := (real_of_mem_ball_iff.1 hκ).1
    linarith
  have hxr : ∀ κ : ℝ, (κ : ℂ) ∈ ball (κ₀ : ℂ) r →
      xInt p κ = ((4 * p * zIntReal p κ / κ : ℝ) : ℂ) := by
    intro κ hκ
    unfold xInt
    rw [zInt_ofReal hp2 κ]
    push_cast
    try ring
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ ball (κ₀ : ℂ) r →
      (xInt p x).im = 0 ∧ 0 < (xInt p x).re := by
    intro x hx
    rw [hxr x hx, Complex.ofReal_im, Complex.ofReal_re]
    have hx0 := hpos x hx
    exact ⟨rfl, div_pos (mul_pos (mul_pos (by norm_num) hp0) (zIntReal_pos hp0 hp1 hx0)) hx0⟩
  obtain ⟨F, hFd, hFn, hFr⟩ := exists_branch_rpow (c := κ₀) (R := r) (γ + 1) hdiff hne hreal
  refine ⟨F, hFd, hFn, fun κ hκ => ?_⟩
  have hκpos := hpos κ hκ
  have hre : (xInt p κ).re = xVar (zIntReal p κ) p := by
    rw [hxr κ hκ, Complex.ofReal_re, xVar_zIntReal_eq hp0 hp1 hκpos]
  rw [hFr κ hκ, hre]

/-! ### Lemma 3: circle sampling -/

/-- Cauchy's estimate for `f'` on the inner closed disk. -/
theorem norm_deriv_le_of_closedBall {f : ℂ → ℂ} {ρ ρ₂ C : ℝ} (hρρ₂ : ρ < ρ₂)
    (hf : DifferentiableOn ℂ f (closedBall 0 ρ₂)) (hC : ∀ u ∈ closedBall (0 : ℂ) ρ₂, ‖f u‖ ≤ C)
    {u : ℂ} (hu : ‖u‖ ≤ ρ) : ‖deriv f u‖ ≤ C / (ρ₂ - ρ) := by
  have hcb : closedBall u (ρ₂ - ρ) ⊆ closedBall (0 : ℂ) ρ₂ := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [mem_closedBall_zero_iff]
    have h := norm_add_le u (z - u)
    simp only [add_sub_cancel] at h
    linarith [norm_sub_le z u]
  have hcl : closure (ball u (ρ₂ - ρ)) ⊆ closedBall (0 : ℂ) ρ₂ :=
    closure_minimal (ball_subset_closedBall.trans hcb) isClosed_closedBall
  have hdc : DiffContOnCl ℂ f (ball u (ρ₂ - ρ)) :=
    (hf.mono hcl).diffContOnCl
  have hR : 0 < ρ₂ - ρ := by linarith
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hdc
    (fun z hz => hC z (hcb (sphere_subset_closedBall hz)))

/-- Every point of the circle `|u| = ρ` lies within `πρ/K` of one of the `K` sample points. -/
theorem exists_sample_near {ρ : ℝ} (hρ : 0 ≤ ρ) {K : ℕ} (hK : 0 < K) {u : ℂ}
    (hu : u ∈ sphere (0 : ℂ) ρ) :
    ∃ ℓ < K, ‖u - (ρ : ℂ) * exp (2 * Real.pi * I * (ℓ : ℂ) / (K : ℂ))‖ ≤ Real.pi * ρ / K := by
  have hnorm : ‖u‖ = ρ := by simpa using hu
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hu_eq : u = (ρ : ℂ) * exp (Complex.arg u * I) := by
    have := Complex.norm_mul_exp_arg_mul_I u
    rw [hnorm] at this
    exact this.symm
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = round (Complex.arg u * K / (2 * Real.pi)) := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, (ℓ : ℤ) = n % (K : ℤ) :=
    ⟨(n % (K : ℤ)).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hK.ne'))⟩
  have hℓK : ℓ < K := by
    have h1 : (ℓ : ℤ) < (K : ℤ) := by
      rw [hℓ]
      exact Int.emod_lt_of_pos _ (by exact_mod_cast hK)
    exact_mod_cast h1
  obtain ⟨q, hq⟩ : ∃ q : ℤ, n = (ℓ : ℤ) + (K : ℤ) * q :=
    ⟨n / (K : ℤ), by rw [hℓ, Int.emod_def]; ring⟩
  refine ⟨ℓ, hℓK, ?_⟩
  have hexp_eq : exp (2 * Real.pi * I * (ℓ : ℂ) / (K : ℂ))
      = exp (((2 * Real.pi * n / K : ℝ) : ℂ) * I) := by
    have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
    have hn' : (n : ℂ) = (ℓ : ℂ) + (K : ℂ) * (q : ℂ) := by exact_mod_cast hq
    have h1 : ((2 * Real.pi * n / K : ℝ) : ℂ) * I
        = 2 * Real.pi * I * (ℓ : ℂ) / (K : ℂ) + (q : ℂ) * (2 * Real.pi * I) := by
      push_cast
      rw [hn']
      field_simp
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hA : |Complex.arg u - 2 * Real.pi * n / K| ≤ Real.pi / K := by
    have hround : |Complex.arg u * K / (2 * Real.pi) - n| ≤ 1 / 2 := by
      rw [hn]
      exact abs_sub_round _
    have e : Complex.arg u - 2 * Real.pi * n / K
        = (2 * Real.pi / K) * (Complex.arg u * K / (2 * Real.pi) - n) := by
      field_simp
    rw [e, abs_mul, abs_of_pos (div_pos (by positivity) hKpos)]
    calc 2 * Real.pi / K * |Complex.arg u * K / (2 * Real.pi) - n|
        ≤ 2 * Real.pi / K * (1 / 2) :=
          mul_le_mul_of_nonneg_left hround (div_nonneg (by positivity) hKpos.le)
      _ = Real.pi / K := by ring
  have hsample : u - (ρ : ℂ) * exp (2 * Real.pi * I * (ℓ : ℂ) / (K : ℂ))
      = (ρ : ℂ) * exp (Complex.arg u * I)
        - (ρ : ℂ) * exp (((2 * Real.pi * n / K : ℝ) : ℂ) * I) := by
    rw [hexp_eq]
    linear_combination hu_eq
  have hsplit : exp (Complex.arg u * I)
      = exp (((2 * Real.pi * n / K : ℝ) : ℂ) * I)
        * exp (((Complex.arg u - 2 * Real.pi * n / K : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hbound : ‖exp (((Complex.arg u - 2 * Real.pi * n / K : ℝ) : ℂ) * I) - 1‖
      ≤ Real.pi / K := by
    have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le
      (x := Complex.arg u - 2 * Real.pi * n / K)
    have e5 : exp (((Complex.arg u - 2 * Real.pi * n / K : ℝ) : ℂ) * I)
        = exp (I * ((Complex.arg u - 2 * Real.pi * n / K : ℝ) : ℂ)) := by
      rw [mul_comm]
    rw [e5]
    calc _ ≤ ‖Complex.arg u - 2 * Real.pi * n / K‖ := h1
      _ = |Complex.arg u - 2 * Real.pi * n / K| := Real.norm_eq_abs _
      _ ≤ Real.pi / K := hA
  have hE' : ‖exp (((2 * Real.pi * n / K : ℝ) : ℂ) * I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _
  rw [hsample, hsplit]
  have e4 : (ρ : ℂ) * (exp (((2 * Real.pi * n / K : ℝ) : ℂ) * I)
        * exp (((Complex.arg u - 2 * Real.pi * n / K : ℝ) : ℂ) * I))
      - (ρ : ℂ) * exp (((2 * Real.pi * n / K : ℝ) : ℂ) * I)
      = (ρ : ℂ) * exp (((2 * Real.pi * n / K : ℝ) : ℂ) * I)
        * (exp (((Complex.arg u - 2 * Real.pi * n / K : ℝ) : ℂ) * I) - 1) := by
    ring
  rw [e4, norm_mul, norm_mul, hE', Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ,
    mul_one]
  calc ρ * ‖exp (((Complex.arg u - 2 * Real.pi * n / K : ℝ) : ℂ) * I) - 1‖
      ≤ ρ * (Real.pi / K) := mul_le_mul_of_nonneg_left hbound hρ
    _ = Real.pi * ρ / K := by ring

/-- **Supplement Lemma 3** (`lem:sample`). -/
theorem norm_le_samples_add {f : ℂ → ℂ} {ρ ρ₂ C S : ℝ} {K : ℕ} (hK : 0 < K) (hρ : 0 ≤ ρ)
    (hρρ₂ : ρ < ρ₂) (hf : DifferentiableOn ℂ f (closedBall 0 ρ₂))
    (hC : ∀ u ∈ closedBall (0 : ℂ) ρ₂, ‖f u‖ ≤ C)
    (hS : ∀ ℓ < K, ‖f ((ρ : ℂ) * exp (2 * Real.pi * I * (ℓ : ℂ) / (K : ℂ)))‖ ≤ S) :
    ∀ u ∈ sphere (0 : ℂ) ρ, ‖f u‖ ≤ S + Real.pi * ρ * C / (K * (ρ₂ - ρ)) := by
  intro u hu
  obtain ⟨ℓ, hℓ, hdist⟩ := exists_sample_near hρ hK hu
  have hnormexp : ‖exp (2 * Real.pi * I * (ℓ : ℂ) / (K : ℂ))‖ = 1 := by
    have e : 2 * (Real.pi : ℂ) * I * (ℓ : ℂ) / (K : ℂ)
        = ((2 * Real.pi * ℓ / K : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [e, Complex.norm_exp_ofReal_mul_I]
  have hsc : (ρ : ℂ) * exp (2 * Real.pi * I * (ℓ : ℂ) / (K : ℂ)) ∈ closedBall (0 : ℂ) ρ := by
    rw [mem_closedBall_zero_iff, norm_mul, hnormexp, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hρ]
  have hsu : u ∈ closedBall (0 : ℂ) ρ := by
    rw [mem_closedBall_zero_iff]
    exact (mem_sphere_zero_iff_norm.1 hu).le
  have hfo : DifferentiableOn ℂ f (ball (0 : ℂ) ρ₂) := hf.mono ball_subset_closedBall
  have hdiffρ : ∀ x ∈ closedBall (0 : ℂ) ρ, DifferentiableAt ℂ f x := by
    intro x hx
    have hxb : x ∈ ball (0 : ℂ) ρ₂ := by
      rw [mem_closedBall_zero_iff] at hx
      rw [mem_ball_zero_iff]
      linarith
    exact (hfo x hxb).differentiableAt (isOpen_ball.mem_nhds hxb)
  have hder : ∀ x ∈ closedBall (0 : ℂ) ρ, ‖deriv f x‖ ≤ C / (ρ₂ - ρ) := by
    intro x hx
    exact norm_deriv_le_of_closedBall hρρ₂ hf hC (mem_closedBall_zero_iff.1 hx)
  have hfu : ‖f u - f ((ρ : ℂ) * exp (2 * Real.pi * I * (ℓ : ℂ) / (K : ℂ)))‖
      ≤ C / (ρ₂ - ρ) * ‖u - (ρ : ℂ) * exp (2 * Real.pi * I * (ℓ : ℂ) / (K : ℂ))‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le hdiffρ hder (convex_closedBall (0 : ℂ) ρ) hsc hsu
  have hCnn : 0 ≤ C := by
    have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) ρ₂ := mem_closedBall_self (by linarith)
    exact (norm_nonneg _).trans (hC 0 h0)
  have hρ₂ : 0 ≤ ρ₂ - ρ := by linarith
  have htri : ‖f u‖ ≤ ‖f ((ρ : ℂ) * exp (2 * Real.pi * I * (ℓ : ℂ) / (K : ℂ)))‖
      + ‖f u - f ((ρ : ℂ) * exp (2 * Real.pi * I * (ℓ : ℂ) / (K : ℂ)))‖ := by
    have := norm_sub_norm_le (f u) (f ((ρ : ℂ) * exp (2 * Real.pi * I * (ℓ : ℂ) / (K : ℂ))))
    linarith
  calc ‖f u‖ ≤ ‖f ((ρ : ℂ) * exp (2 * Real.pi * I * (ℓ : ℂ) / (K : ℂ)))‖
      + ‖f u - f ((ρ : ℂ) * exp (2 * Real.pi * I * (ℓ : ℂ) / (K : ℂ)))‖ := htri
    _ ≤ S + C / (ρ₂ - ρ) * (Real.pi * ρ / K) :=
        add_le_add (hS ℓ hℓ) (hfu.trans (mul_le_mul_of_nonneg_left hdist
          (div_nonneg hCnn hρ₂)))
    _ = S + Real.pi * ρ * C / (K * (ρ₂ - ρ)) := by rw [div_mul_div_comm]; ring

/-! ### Eq. S17: bounds on the coefficients `c_j` -/

/-- Complex coefficients `c₀ = 1 + p² - z²`, `c_j = (p² - z²) x^j`. -/
def zetaC (p : ℝ) (z x : ℂ) : ℕ → ℂ
  | 0 => 1 + (p : ℂ) ^ 2 - z ^ 2
  | j + 1 => ((p : ℂ) ^ 2 - z ^ 2) * x ^ (j + 1)

/-- `C₀ = 1 + Q`, `C_j = Q X^j`, `Q = p² + Z²` (Eq. `eq:Cj`). -/
def Cbound (p Z X : ℝ) : ℕ → ℝ
  | 0 => 1 + (p ^ 2 + Z ^ 2)
  | j + 1 => (p ^ 2 + Z ^ 2) * X ^ (j + 1)

theorem zetaC_ofReal (p z : ℝ) (j : ℕ) :
    zetaC p z (xVar z p) j = (zetaCoeff z p j : ℂ) := by
  cases j with
  | zero =>
    simp only [zetaC, zetaCoeff]
    push_cast
    try ring
  | succ j =>
    simp only [zetaC, zetaCoeff]
    push_cast
    try ring

theorem Cbound_nonneg {p Z X : ℝ} (hX : 0 ≤ X) (j : ℕ) : 0 ≤ Cbound p Z X j := by
  cases j with
  | zero =>
    simp only [Cbound]
    positivity
  | succ j =>
    simp only [Cbound]
    exact mul_nonneg (by positivity) (pow_nonneg hX _)

/-- Eq. `eq:Cj`. -/
theorem norm_zetaC_le {p Z X : ℝ} {z x : ℂ} (hz : ‖z‖ ≤ Z) (hx : ‖x‖ ≤ X) (j : ℕ) :
    ‖zetaC p z x j‖ ≤ Cbound p Z X j := by
  have hz2 : ‖z‖ ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
  have hpn : ‖(p : ℂ) ^ 2‖ = p ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hzn : ‖z ^ 2‖ = ‖z‖ ^ 2 := norm_pow _ _
  have hDn : ‖(p : ℂ) ^ 2 - z ^ 2‖ ≤ p ^ 2 + Z ^ 2 := by
    calc ‖(p : ℂ) ^ 2 - z ^ 2‖ ≤ ‖(p : ℂ) ^ 2‖ + ‖z ^ 2‖ := norm_sub_le _ _
      _ = p ^ 2 + ‖z‖ ^ 2 := by rw [hpn, hzn]
      _ ≤ p ^ 2 + Z ^ 2 := by linarith
  cases j with
  | zero =>
    simp only [zetaC, Cbound]
    have h1 : ‖(1 : ℂ) + (p : ℂ) ^ 2‖ ≤ 1 + p ^ 2 := by
      calc ‖(1 : ℂ) + (p : ℂ) ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ 2‖ := norm_add_le _ _
        _ = 1 + p ^ 2 := by rw [norm_one, hpn]
    calc ‖1 + (p : ℂ) ^ 2 - z ^ 2‖ ≤ ‖(1 : ℂ) + (p : ℂ) ^ 2‖ + ‖z ^ 2‖ := norm_sub_le _ _
      _ ≤ (1 + p ^ 2) + Z ^ 2 := by linarith [hzn, hz2]
      _ = 1 + (p ^ 2 + Z ^ 2) := by ring
  | succ j =>
    simp only [zetaC, Cbound]
    rw [norm_mul, norm_pow]
    exact mul_le_mul hDn (pow_le_pow_left₀ (norm_nonneg _) hx _)
      (pow_nonneg (norm_nonneg _) _) (by positivity)

end Pizzetti.Contact
