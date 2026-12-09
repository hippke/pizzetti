import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Analytic.Constructions
import Pizzetti.Defs
import Pizzetti.Limb.Connection
import Pizzetti.Limb.Bartky

/-!
# Integral decomposition of the limb integral at second contact (paper Eqs. 537, 541)

Track 4, part 4. Fix `0 < p < 1/2`. Along the transit chord the separation `z`, the incursion
`x = 1 - (z - p)²` and `q = p² - z²` are analytic functions of `y = 1 - k` near second contact
`y = 0` (`zChord`, `xChord`, `qChord`), so the limb integral is a function of `y` alone:
`K(y) = K_bartky α (q y) y (x y)` (`K_chord`). With `ν = (α + 3)/2`:

* **Eq. (541)** `K_sing(y) = -K(k; -x y / k) / (k^ν sin πν)`, `k = 1 - y`;
* **Eq. (537)** `K(y) = K_reg(y) + y^ν K_sing(y)` with `K_reg`, `K_sing` analytic at `y = 0`;
* **interior** (`y < 0`): `Re K(y - i0) = K_reg(y) + cos(πν) |y|^ν K_sing(y)`;
* **odd integer `α`** (`ν = m ∈ ℕ`): `y^ν ↦ y^m log |y|`, `sin πν ↦ (-1)^m π`.

`K_reg` is *defined* as `K_chord - y ^ ν * K_sing` with Mathlib's real power. For `y < 0`, Mathlib's
`Real.rpow_def_of_neg` gives `y ^ ν = |y| ^ ν * cos (π ν)`, and `K_bartky α q y x` with `y < 0`
equals the truncated integral `∫_0^{β*}`, which is `Re K(y - i0)` (Lemma D9). Hence the single
statement `AnalyticAt ℝ (K_reg α p) 0` contains both the exterior decomposition and the interior
formula; `K_chord_eq_of_neg` restates the latter explicitly.

Proof route (plans/track4.md, Part D): expand `1/(cosh² β - w)` geometrically to get
`K = J_ν + q ∑_j w^j J_{ν+j}` with `J_μ(u) = K_bartky (2μ - 3) 0 u 0` an Euler integral
`½ B(½, μ + ½) ₂F₁(½, ½; μ + 1; 1 - u)`, apply DLMF 15.8.4 (`Connection.lean`) termwise, and
identify the singular sum with Eq. (541) via Euler's transformation and the reflection formula.
The interior side follows from the identity theorem on the slit disk plus boundary values.
-/

noncomputable section

open Real Filter Set MeasureTheory
open scoped Topology

namespace Pizzetti.Limb

/-! ### The transit chord near second contact -/

/-- Exponent `ν = (α + 3) / 2` of the second-contact singularity. -/
def nuOf (α : ℝ) : ℝ := (α + 3) / 2

/-- Separation `z(y)` solving `kVar z p = 1 - y`, i.e. `z² + 2p(1 - 2y) z - (1 - p²) = 0`. -/
def zChord (p y : ℝ) : ℝ := -p * (1 - 2 * y) + Real.sqrt (p ^ 2 * (1 - 2 * y) ^ 2 + 1 - p ^ 2)

/-- Incursion `x(y) = 1 - (z(y) - p)²` along the chord. -/
def xChord (p y : ℝ) : ℝ := xVar (zChord p y) p

/-- `q(y) = p² - z(y)²` along the chord. -/
def qChord (p y : ℝ) : ℝ := p ^ 2 - zChord p y ^ 2

/-- The limb integral as a function of `y` along the chord, `K(y) ≡ K(y; x(y))`. For `y < 0` this
is the truncated integral, equal to `Re K(y - i0)` (Lemma D9). -/
def K_chord (α p y : ℝ) : ℝ := K_bartky α (qChord p y) y (xChord p y)

/-- **Eq. (541)** `K_sing(y) = -K(k; -x y / k) / (k^ν sin πν)` with `k = 1 - y`, `p² - z²` fixed
at its physical value. -/
def K_sing (α p y : ℝ) : ℝ :=
  -K_bartky α (qChord p y) (1 - y) (-(xChord p y) * y / (1 - y)) /
    ((1 - y) ^ nuOf α * Real.sin (π * nuOf α))

/-- **Eq. (537)** regular part `K_reg = K - y^ν K_sing` (Mathlib real power, see module doc). -/
def K_reg (α p y : ℝ) : ℝ := K_chord α p y - y ^ nuOf α * K_sing α p y

/-- Odd-integer `α` (`ν = m`): `K_sing` with `sin πν` replaced by `(-1)^m π`. -/
def K_singLog (α p : ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  -K_bartky α (qChord p y) (1 - y) (-(xChord p y) * y / (1 - y)) /
    ((1 - y) ^ m * ((-1) ^ m * π))

/-- Odd-integer `α`: `K_reg = K - y^m log y K_sing` (`Real.log y = log |y|`, also for `y < 0`). -/
def K_regLog (α p : ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  K_chord α p y - y ^ m * Real.log y * K_singLog α p m y

/-! ### Step D1: the chord is analytic at second contact -/

theorem zChord_zero (p : ℝ) : zChord p 0 = 1 - p := by
  have h : p ^ 2 * (1 - 2 * (0 : ℝ)) ^ 2 + 1 - p ^ 2 = 1 := by ring
  unfold zChord
  rw [h, Real.sqrt_one]
  ring

theorem xChord_zero (p : ℝ) : xChord p 0 = 4 * p * (1 - p) := by
  unfold xChord xVar
  rw [zChord_zero]
  ring

theorem xChord_zero_lt_one {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) : xChord p 0 < 1 := by
  rw [xChord_zero]
  have h : 0 < 1 - 2 * p := by linarith
  nlinarith [mul_pos h h]

/-- The quadratic relation `z² + 2p(1 - 2y) z = 1 - p²` satisfied by `zChord`. -/
private lemma zChord_quadratic {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1) (y : ℝ) :
    zChord p y ^ 2 + 2 * p * (1 - 2 * y) * zChord p y = 1 - p ^ 2 := by
  have hD : 0 ≤ p ^ 2 * (1 - 2 * y) ^ 2 + 1 - p ^ 2 := by
    nlinarith [sq_nonneg (p * (1 - 2 * y)), mul_nonneg (sub_nonneg.2 hp.le)
      (by linarith : (0 : ℝ) ≤ 1 + p)]
  have hs := Real.sq_sqrt hD
  unfold zChord
  linear_combination hs

/-- Along the chord, `y` is indeed `1 - k`. -/
theorem yVar_zChord {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    ∀ᶠ y in 𝓝 (0 : ℝ), yVar (zChord p y) p = y := by
  refine Filter.Eventually.of_forall fun y => ?_
  have hq := zChord_quadratic hp0.le (by linarith) y
  set z := zChord p y with hz_def
  have hz : z ≠ 0 := by
    intro h0
    rw [h0] at hq
    nlinarith
  have hx : xVar z p = 4 * z * p * (1 - y) := by
    unfold xVar
    linear_combination (-1 : ℝ) * hq
  have hne : 4 * z * p ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hz) hp0.ne'
  unfold yVar kVar
  rw [hx, mul_div_cancel_left₀ _ hne]
  ring

theorem analyticAt_zChord {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    AnalyticAt ℝ (zChord p) 0 := by
  have hsqrt : AnalyticAt ℝ (fun x : ℝ => (1 + x) ^ (1 / 2 : ℝ)) 0 :=
    one_add_rpow_hasFPowerSeriesAt_zero.analyticAt
  have hD : AnalyticAt ℝ (fun y : ℝ => p ^ 2 * (1 - 2 * y) ^ 2 + 1 - p ^ 2 - 1) 0 := by
    fun_prop
  have hcomp : AnalyticAt ℝ
      (fun y : ℝ => (1 + (p ^ 2 * (1 - 2 * y) ^ 2 + 1 - p ^ 2 - 1)) ^ (1 / 2 : ℝ)) 0 :=
    hsqrt.comp_of_eq hD (by simp)
  have hlin : AnalyticAt ℝ (fun y : ℝ => -p * (1 - 2 * y)) 0 := by
    fun_prop
  refine (hlin.add hcomp).congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [Pi.add_apply]
  unfold zChord
  rw [Real.sqrt_eq_rpow]
  ring_nf

theorem analyticAt_xChord {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    AnalyticAt ℝ (xChord p) 0 := by
  have h := analyticAt_zChord hp0 hp
  have e : xChord p = fun y => 1 - (zChord p y - p) ^ 2 := rfl
  rw [e]
  exact analyticAt_const.sub ((h.sub analyticAt_const).pow 2)

theorem analyticAt_qChord {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    AnalyticAt ℝ (qChord p) 0 := by
  have h := analyticAt_zChord hp0 hp
  have e : qChord p = fun y => p ^ 2 - zChord p y ^ 2 := rfl
  rw [e]
  exact analyticAt_const.sub (h.pow 2)

/-! ### Step D2: the `j`-series in Euler integrals `J_μ` -/

/-- `J_μ(u) = ∫_0^∞ cosh^{-2μ} β (1 + u sinh² β)^{-1/2} dβ = K_bartky (2μ - 3) 0 u 0`. -/
def J_bartky (μ u : ℝ) : ℝ := K_bartky (2 * μ - 3) 0 u 0

/-- `cosh^{-s}` is integrable on the half line for `s > 0` (`cosh β ≥ e^β / 2`). -/
private lemma integrableOn_cosh_rpow_neg {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun β : ℝ => Real.cosh β ^ (-s)) (Set.Ioi 0) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hs).const_mul ((2 : ℝ) ^ s)) ?_ ?_
  · exact (Real.continuous_cosh.rpow_const
      (fun _ => Or.inl (Real.cosh_pos _).ne')).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with β hβ
    have hβ0 : (0 : ℝ) < β := hβ
    have hexp : 0 < Real.exp β / 2 := by positivity
    have hle : Real.exp β / 2 ≤ Real.cosh β := by
      rw [Real.cosh_eq]
      have := Real.exp_pos (-β)
      linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.cosh_pos β).le _)]
    calc Real.cosh β ^ (-s) ≤ (Real.exp β / 2) ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos hexp hle (by linarith)
      _ = (2 : ℝ) ^ s * Real.exp (-s * β) := by
          have e : β * -s = -s * β := by ring
          rw [Real.div_rpow (Real.exp_pos β).le (by norm_num),
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.exp_mul, e, div_inv_eq_mul]
          ring

/-- `cosh^{-2n} = ((cosh²)⁻¹)^n` for `cosh > 0` and `n : ℕ`. -/
private lemma rpow_neg_two_mul_nat {c : ℝ} (hc : 0 < c) (n : ℕ) :
    c ^ (-(2 * (n : ℝ))) = ((c ^ 2)⁻¹) ^ n := by
  rw [Real.rpow_neg hc.le, Real.rpow_mul hc.le, Real.rpow_two, Real.rpow_natCast, inv_pow]

/-- The `j`-th Euler integral `J_{ν+j}` is the `j`-th term `cosh^{-(α+3)} ((cosh²)⁻¹)^j` of
the geometric series, integrated. -/
private lemma J_bartky_add_nat_eq (α u : ℝ) (j : ℕ) :
    J_bartky (nuOf α + j) u = ∫ β in Set.Ioi (0 : ℝ),
      Real.cosh β ^ (-(α + 3)) / Real.sqrt (1 + u * Real.sinh β ^ 2) *
        ((Real.cosh β ^ 2)⁻¹) ^ j := by
  unfold J_bartky K_bartky
  refine setIntegral_congr_fun measurableSet_Ioi (fun β _ => ?_)
  have hc : 0 < Real.cosh β := Real.cosh_pos β
  have e : Real.cosh β ^ (-((2 * (nuOf α + (j : ℝ)) - 3) + 3)) =
      Real.cosh β ^ (-(α + 3)) * ((Real.cosh β ^ 2)⁻¹) ^ j := by
    rw [← rpow_neg_two_mul_nat hc j, ← Real.rpow_add hc]
    congr 1
    unfold nuOf
    ring
  rw [e]
  simp only [zero_mul, zero_div, add_zero, mul_one]
  ring

/-- Measurability of the base integrand `cosh^{-s} / √(1 + u sinh²)`. -/
private lemma measurable_J_integrand (s u : ℝ) :
    Measurable fun β : ℝ => Real.cosh β ^ (-s) / Real.sqrt (1 + u * Real.sinh β ^ 2) :=
  (Real.continuous_cosh.rpow_const fun _ => Or.inl (Real.cosh_pos _).ne').measurable.div
    ((continuous_const.add (continuous_const.mul (Real.continuous_sinh.pow 2))).sqrt).measurable

/-- Integrability of the base integrand for `u ≥ 0` (`√(1 + u sinh²) ≥ 1`). -/
private lemma integrableOn_J_integrand_of_nonneg {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) :
    IntegrableOn (fun β : ℝ => Real.cosh β ^ (-s) / Real.sqrt (1 + u * Real.sinh β ^ 2))
      (Set.Ioi 0) := by
  have hnn : ∀ β : ℝ, 0 ≤ Real.cosh β ^ (-s) / Real.sqrt (1 + u * Real.sinh β ^ 2) :=
    fun β => div_nonneg (Real.rpow_nonneg (Real.cosh_pos β).le _) (Real.sqrt_nonneg _)
  refine Integrable.mono' (integrableOn_cosh_rpow_neg hs)
    (measurable_J_integrand s u).aestronglyMeasurable (ae_of_all _ fun β => ?_)
  rw [Real.norm_of_nonneg (hnn β)]
  have h0 : 0 ≤ u * Real.sinh β ^ 2 := mul_nonneg hu (sq_nonneg _)
  have h1 : 1 ≤ Real.sqrt (1 + u * Real.sinh β ^ 2) := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + u * Real.sinh β ^ 2 by linarith)
    rwa [Real.sqrt_one] at h
  exact div_le_self (Real.rpow_nonneg (Real.cosh_pos β).le _) h1

/-- **D2a** with a `HasSum`, given integrability of the base integrand. -/
private lemma K_bartky_hasSum_J_of_int {α : ℝ} (q : ℝ) (u : ℝ) {w : ℝ} (hw : |w| < 1)
    (hfint : IntegrableOn (fun β : ℝ =>
      Real.cosh β ^ (-(α + 3)) / Real.sqrt (1 + u * Real.sinh β ^ 2)) (Set.Ioi 0)) :
    ∃ S : ℝ, HasSum (fun j : ℕ => w ^ j * J_bartky (nuOf α + j) u) S ∧
      K_bartky α q u w = J_bartky (nuOf α) u + q * S := by
  have hw1 : w < 1 := (abs_lt.1 hw).2
  have hsq1 : ∀ β : ℝ, 1 ≤ Real.cosh β ^ 2 := fun β => by
    nlinarith [Real.one_le_cosh β]
  have hfnn : ∀ β : ℝ, 0 ≤ Real.cosh β ^ (-(α + 3)) / Real.sqrt (1 + u * Real.sinh β ^ 2) :=
    fun β => div_nonneg (Real.rpow_nonneg (Real.cosh_pos β).le _) (Real.sqrt_nonneg _)
  have hfm := measurable_J_integrand (α + 3) u
  have hgc : Continuous fun β : ℝ => Real.cosh β ^ 2 / (Real.cosh β ^ 2 - w) := by
    refine Continuous.div ((Real.continuous_cosh.pow 2)) ((Real.continuous_cosh.pow 2).sub
      continuous_const) fun β => ?_
    exact (sub_pos.2 (show w < Real.cosh β ^ 2 by linarith [hsq1 β])).ne'
  have hg_nonneg : ∀ β : ℝ, 0 ≤ Real.cosh β ^ 2 / (Real.cosh β ^ 2 - w) := fun β =>
    div_nonneg (by linarith [hsq1 β]) (by linarith [hsq1 β])
  have hg_le : ∀ β : ℝ, Real.cosh β ^ 2 / (Real.cosh β ^ 2 - w) ≤ 1 / (1 - |w|) := fun β => by
    have h1 := hsq1 β
    have hpos1 : 0 < 1 - |w| := by linarith
    have hpos2 : 0 < Real.cosh β ^ 2 - w := by linarith
    rw [div_le_div_iff₀ hpos2 hpos1]
    nlinarith [le_abs_self w, abs_nonneg w, mul_nonneg (sub_nonneg.2 h1) (abs_nonneg w)]
  have hgeom : ∀ β : ℝ, HasSum (fun j : ℕ => w ^ j * ((Real.cosh β ^ 2)⁻¹) ^ j)
      (Real.cosh β ^ 2 / (Real.cosh β ^ 2 - w)) := by
    intro β
    have h1 := hsq1 β
    have hc2pos : 0 < Real.cosh β ^ 2 := by linarith
    have hc2 : Real.cosh β ^ 2 ≠ 0 := hc2pos.ne'
    have hinv0 : 0 ≤ (Real.cosh β ^ 2)⁻¹ := inv_nonneg.2 hc2pos.le
    have hinv1 : (Real.cosh β ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    have hnorm : ‖w * (Real.cosh β ^ 2)⁻¹‖ < 1 := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hinv0]
      have := mul_le_of_le_one_right (abs_nonneg w) hinv1
      linarith
    have h := hasSum_geometric_of_norm_lt_one hnorm
    have e : (1 - w * (Real.cosh β ^ 2)⁻¹)⁻¹ = Real.cosh β ^ 2 / (Real.cosh β ^ 2 - w) := by
      rw [show 1 - w * (Real.cosh β ^ 2)⁻¹ = (Real.cosh β ^ 2 - w) / Real.cosh β ^ 2 by
        field_simp, inv_div]
    rw [e] at h
    simpa only [mul_pow] using h
  have hfgint : IntegrableOn (fun β : ℝ =>
      Real.cosh β ^ (-(α + 3)) / Real.sqrt (1 + u * Real.sinh β ^ 2) *
        (Real.cosh β ^ 2 / (Real.cosh β ^ 2 - w))) (Set.Ioi 0) :=
    Integrable.mono' (hfint.const_mul (1 / (1 - |w|)))
      (hfm.aestronglyMeasurable.mul hgc.aestronglyMeasurable)
      (ae_of_all _ fun β => by
        rw [Real.norm_of_nonneg (mul_nonneg (hfnn β) (hg_nonneg β))]
        exact (mul_le_mul_of_nonneg_left (hg_le β) (hfnn β)).trans_eq (mul_comm _ _))
  have hK : K_bartky α q u w =
      (∫ β in Set.Ioi 0, Real.cosh β ^ (-(α + 3)) / Real.sqrt (1 + u * Real.sinh β ^ 2)) +
        q * ∫ β in Set.Ioi 0, Real.cosh β ^ (-(α + 3)) /
          Real.sqrt (1 + u * Real.sinh β ^ 2) *
            (Real.cosh β ^ 2 / (Real.cosh β ^ 2 - w)) := by
    have hsplit : K_bartky α q u w = ∫ β in Set.Ioi 0,
        (Real.cosh β ^ (-(α + 3)) / Real.sqrt (1 + u * Real.sinh β ^ 2) +
          q * (Real.cosh β ^ (-(α + 3)) / Real.sqrt (1 + u * Real.sinh β ^ 2) *
            (Real.cosh β ^ 2 / (Real.cosh β ^ 2 - w)))) := by
      unfold K_bartky
      congr 1
      funext β
      ring
    rw [hsplit, integral_add hfint (hfgint.const_mul q), integral_const_mul]
  have hF_sum : HasSum
      (fun j : ℕ => ∫ β in Set.Ioi 0,
        w ^ j * (Real.cosh β ^ (-(α + 3)) / Real.sqrt (1 + u * Real.sinh β ^ 2) *
          ((Real.cosh β ^ 2)⁻¹) ^ j))
      (∫ β in Set.Ioi 0, Real.cosh β ^ (-(α + 3)) / Real.sqrt (1 + u * Real.sinh β ^ 2) *
          (Real.cosh β ^ 2 / (Real.cosh β ^ 2 - w))) := by
    refine hasSum_integral_of_dominated_convergence
      (F := fun (j : ℕ) (β : ℝ) => w ^ j * (Real.cosh β ^ (-(α + 3)) /
          Real.sqrt (1 + u * Real.sinh β ^ 2) * ((Real.cosh β ^ 2)⁻¹) ^ j))
      (fun (j : ℕ) (β : ℝ) => |w| ^ j * (Real.cosh β ^ (-(α + 3)) /
          Real.sqrt (1 + u * Real.sinh β ^ 2))) ?_ ?_ ?_ ?_ ?_
    · intro j
      have hcinv : Continuous fun β : ℝ => (Real.cosh β ^ 2)⁻¹ :=
        (Real.continuous_cosh.pow 2).inv₀ (fun β => (pow_pos (Real.cosh_pos β) 2).ne')
      exact (measurable_const.mul (hfm.mul (hcinv.pow j).measurable)).aestronglyMeasurable
    · intro j
      refine ae_of_all _ fun β => ?_
      have hinv0 : 0 ≤ (Real.cosh β ^ 2)⁻¹ := inv_nonneg.2 (pow_nonneg (Real.cosh_pos β).le 2)
      have hinv1 : (Real.cosh β ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hsq1 β)
      have hpow : ((Real.cosh β ^ 2)⁻¹) ^ j ≤ 1 := pow_le_one₀ hinv0 hinv1
      have hf0 := hfnn β
      simp only [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg hf0, abs_of_nonneg hinv0]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hf0 hpow)
        (pow_nonneg (abs_nonneg w) j)
    · exact ae_of_all _ fun β => (summable_geometric_of_lt_one (abs_nonneg w) hw).mul_right _
    · refine (hfint.const_mul ((1 - |w|)⁻¹)).congr (ae_of_all _ fun β => ?_)
      show (1 - |w|)⁻¹ * (Real.cosh β ^ (-(α + 3)) / Real.sqrt (1 + u * Real.sinh β ^ 2)) =
        ∑' n : ℕ, |w| ^ n * (Real.cosh β ^ (-(α + 3)) / Real.sqrt (1 + u * Real.sinh β ^ 2))
      rw [tsum_mul_right, tsum_geometric_of_lt_one (abs_nonneg w) hw]
    · refine ae_of_all _ fun β => ?_
      have h := (hgeom β).mul_left
        (Real.cosh β ^ (-(α + 3)) / Real.sqrt (1 + u * Real.sinh β ^ 2))
      convert h using 1
      funext j
      ring
  have hJterm : ∀ j : ℕ, (∫ β in Set.Ioi (0 : ℝ), w ^ j * (Real.cosh β ^ (-(α + 3)) /
      Real.sqrt (1 + u * Real.sinh β ^ 2) * ((Real.cosh β ^ 2)⁻¹) ^ j)) =
      w ^ j * J_bartky (nuOf α + j) u := by
    intro j
    rw [integral_const_mul, J_bartky_add_nat_eq]
  have hJ0 : J_bartky (nuOf α) u = ∫ β in Set.Ioi (0 : ℝ),
      Real.cosh β ^ (-(α + 3)) / Real.sqrt (1 + u * Real.sinh β ^ 2) := by
    have h0 := J_bartky_add_nat_eq α u 0
    simp only [Nat.cast_zero, add_zero, pow_zero, mul_one] at h0
    exact h0
  refine ⟨_, hF_sum.congr_fun fun j => (hJterm j).symm, ?_⟩
  rw [hK, hJ0]


/-- **D2a.** Geometric expansion of `1/(cosh² β - w)`:
`K(u; w) = J_ν(u) + q ∑_j w^j J_{ν+j}(u)` for `|w| < 1`, `0 ≤ u`. -/
theorem K_bartky_eq_J_tsum {α : ℝ} (hα : -3 < α) (q : ℝ) {u w : ℝ} (hu : 0 ≤ u) (hw : |w| < 1) :
    K_bartky α q u w = J_bartky (nuOf α) u + q * ∑' j : ℕ, w ^ j * J_bartky (nuOf α + j) u := by
  obtain ⟨S, hS, hK⟩ := K_bartky_hasSum_J_of_int (α := α) q u hw
    (integrableOn_J_integrand_of_nonneg (by linarith) hu)
  rw [hK, hS.tsum_eq]

private lemma sin_sq_image : (fun ϑ : ℝ => Real.sin ϑ ^ 2) '' Set.Ioo 0 (π / 2) = Set.Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨ϑ, ⟨h1, h2⟩, rfl⟩
    have hs : 0 < Real.sin ϑ := Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos])
    have hc : 0 < Real.cos ϑ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2⟩
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sin_sq_add_cos_sq ϑ, mul_pos hc hc]
  · rintro ⟨h1, h2⟩
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 h1
    have hs1 : Real.sqrt t < 1 := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt h1.le h2
    refine ⟨Real.arcsin (Real.sqrt t), ⟨Real.arcsin_pos.2 hs, ?_⟩, ?_⟩
    · have := Real.arcsin_lt_pi_div_two.2 hs1
      exact this
    · simp only
      rw [Real.sin_arcsin (by linarith) hs1.le, Real.sq_sqrt h1.le]

private lemma injOn_sin_sq : Set.InjOn (fun ϑ : ℝ => Real.sin ϑ ^ 2) (Set.Ioo 0 (π / 2)) := by
  intro a ha b hb hab
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha.1 (by linarith [Real.pi_pos, ha.2])
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb.1 (by linarith [Real.pi_pos, hb.2])
  have : Real.sin a = Real.sin b := by
    have := hab
    simp only at this
    nlinarith [sq_nonneg (Real.sin a - Real.sin b), sq_nonneg (Real.sin a + Real.sin b)]
  exact Real.injOn_sin ⟨by linarith [ha.1, Real.pi_pos], ha.2.le⟩
    ⟨by linarith [hb.1, Real.pi_pos], hb.2.le⟩ this

/-- Beta-integral form of `J_μ`. -/
private lemma J_bartky_eq_beta {μ u : ℝ} (hu : 0 < u) :
    J_bartky μ u = (1 / 2) * ∫ t in (0:ℝ)..1,
      t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (μ - 1 / 2) * (1 - (1 - u) * t) ^ (-(1 / 2 : ℝ)) := by
  unfold J_bartky
  rw [← K_legendre_eq_K_bartky]
  unfold K_legendre
  rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← sin_sq_image,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (f := fun ϑ : ℝ => Real.sin ϑ ^ 2) (f' := fun ϑ => 2 * Real.sin ϑ * Real.cos ϑ)
      (fun ϑ _ => by
        have h : HasDerivAt (fun x : ℝ => Real.sin x ^ 2) (2 * Real.sin ϑ * Real.cos ϑ) ϑ := by
          have := (Real.hasDerivAt_sin ϑ).pow 2
          convert this using 1
          simp
        exact h.hasDerivWithinAt) injOn_sin_sq, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun ϑ hϑ => ?_)
  have hs : 0 < Real.sin ϑ := Real.sin_pos_of_pos_of_lt_pi hϑ.1 (by linarith [Real.pi_pos, hϑ.2])
  have hc : 0 < Real.cos ϑ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hϑ.1], hϑ.2⟩
  simp only [smul_eq_mul]
  rw [abs_of_pos (by positivity)]
  have hcs : Real.cos ϑ ^ 2 = 1 - Real.sin ϑ ^ 2 := by linarith [Real.sin_sq_add_cos_sq ϑ]
  have e1 : (Real.sin ϑ ^ 2) ^ (-(1 / 2 : ℝ)) = (Real.sin ϑ)⁻¹ := by
    rw [← Real.rpow_two, ← Real.rpow_mul hs.le]
    norm_num [Real.rpow_neg_one]
  have e2 : (1 - Real.sin ϑ ^ 2) ^ (μ - 1 / 2) = Real.cos ϑ ^ (2 * μ - 1) := by
    rw [← hcs, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    congr 1; push_cast; ring
  have e3 : Real.cos ϑ ^ (2 * μ - 3 + 3) = Real.cos ϑ ^ (2 * μ - 1) * Real.cos ϑ := by
    rw [show 2 * μ - 3 + 3 = (2 * μ - 1) + 1 by ring, Real.rpow_add_one hc.ne']
  have hpos : 0 < 1 - (1 - u) * Real.sin ϑ ^ 2 := by
    nlinarith [mul_pos hu (pow_pos hs 2), mul_pos hc hc]
  simp only [add_zero, zero_mul, sub_zero, div_one, mul_one, mul_zero]
  rw [e1, e2, e3, Real.sqrt_eq_rpow, Real.rpow_neg hpos.le]
  have hne : (1 - (1 - u) * Real.sin ϑ ^ 2) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  field_simp

/-- **D2b.** Euler-integral evaluation (`t = tanh² β`):
`J_μ(u) = ½ √π Γ(μ + ½) / Γ(μ + 1) · ₂F₁(½, ½; μ + 1; 1 - u)` for `0 < u < 2`. -/
theorem J_bartky_eq_hypergeometric {μ : ℝ} (hμ : 0 < μ) {u : ℝ} (hu0 : 0 < u) (hu2 : u < 2) :
    (J_bartky μ u : ℂ) =
      (1 / 2 : ℂ) * Real.sqrt π * Complex.Gamma ((μ : ℂ) + 1 / 2) / Complex.Gamma ((μ : ℂ) + 1) *
        ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) ((μ : ℂ) + 1) (1 - (u : ℂ)) := by
  have hb : 0 < ((1 / 2 : ℂ)).re := by norm_num
  have hbc : ((1 / 2 : ℂ)).re < ((μ : ℂ) + 1).re := by simp; linarith
  have hz : ‖(1 - (u : ℂ))‖ < 1 := by
    rw [show (1 - (u : ℂ)) = ((1 - u : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have hc : ∀ k : ℕ, ((μ : ℂ) + 1) ≠ -(k : ℂ) := by
    intro k h
    have := congrArg Complex.re h
    simp at this
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have h1 := Complex.ordinaryHypergeometric_div_Gamma_eq (a := (1 / 2 : ℂ)) (b := (1 / 2 : ℂ))
    (z := 1 - (u : ℂ)) hc
  rw [Complex.regularizedGaussHGFun_eq_eulerIntegral _ hb hbc hz, Complex.eulerIntegral_def] at h1
  have hG1 : Complex.Gamma ((μ : ℂ) + 1) ≠ 0 := Complex.Gamma_ne_zero hc
  have hGb : Complex.Gamma (1 / 2 : ℂ) = Real.sqrt π := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
      Real.Gamma_one_half_eq]
  have hint : (∫ t : ℝ in (0:ℝ)..1, (t : ℂ) ^ ((1 / 2 : ℂ) - 1) *
      (1 - (t : ℂ)) ^ (((μ : ℂ) + 1) - (1 / 2 : ℂ) - 1) * (1 - (1 - (u : ℂ)) * t) ^ (-(1 / 2 : ℂ))) =
      ((∫ t in (0:ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (μ - 1 / 2) *
        (1 - (1 - u) * t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [uIcc_of_le zero_le_one] at ht
    have h0 : 0 ≤ t := ht.1
    have h1t : 0 ≤ 1 - t := by linarith [ht.2]
    have h2t : 0 ≤ 1 - (1 - u) * t := by nlinarith [ht.2]
    push_cast
    rw [Complex.ofReal_cpow h0, Complex.ofReal_cpow h1t, Complex.ofReal_cpow h2t]
    push_cast
    rw [show (1 / 2 : ℂ) - 1 = -(1 / 2) by ring, show (μ : ℂ) + 1 - 1 / 2 - 1 = μ - 1 / 2 by ring]
  rw [hint] at h1
  rw [J_bartky_eq_beta hu0]
  generalize (∫ t in (0:ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (μ - 1 / 2) *
        (1 - (1 - u) * t) ^ (-(1 / 2 : ℝ))) = I at h1 ⊢
  rw [hGb] at h1
  have hGm : Complex.Gamma ((μ : ℂ) + 1 / 2) ≠ 0 := by
    refine Complex.Gamma_ne_zero_of_re_pos ?_
    simp; linarith
  have hsq : (Real.sqrt π : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; exact (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [show (μ : ℂ) + 1 - 1 / 2 = (μ : ℂ) + 1 / 2 by ring] at h1
  rw [div_eq_iff hG1] at h1
  rw [h1]
  generalize Complex.Gamma ((μ : ℂ) + 1 / 2) = g at hGm ⊢
  generalize Complex.Gamma ((μ : ℂ) + 1) = g1 at hG1 ⊢
  push_cast
  field_simp

/-! ### Step D3: termwise connection formula -/

/-- Regular part of `J_μ` at `u = y`: `√π Γ(μ) / (2 Γ(μ + ½)) · ₂F₁(½, ½; 1 - μ; y)`. -/
def regPart (μ : ℝ) (y : ℂ) : ℂ :=
  Real.sqrt π * Complex.Gamma (μ : ℂ) / (2 * Complex.Gamma ((μ : ℂ) + 1 / 2)) *
    ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) (1 - (μ : ℂ)) y

/-- Singular part of `J_μ` at `u = y`: `Γ(μ + ½) Γ(-μ) / (2 √π) · ₂F₁(μ + ½, μ + ½; 1 + μ; y)`. -/
def singPart (μ : ℝ) (y : ℂ) : ℂ :=
  Complex.Gamma ((μ : ℂ) + 1 / 2) * Complex.Gamma (-(μ : ℂ)) / (2 * Real.sqrt π) *
    ordinaryHypergeometric ((μ : ℂ) + 1 / 2) ((μ : ℂ) + 1 / 2) (1 + (μ : ℂ)) y

/-- **D3a.** DLMF 15.8.4 for `J_μ`: `J_μ(y) = regPart μ y + y^μ singPart μ y`, `0 < y < 1`. -/
theorem J_bartky_connection {μ : ℝ} (hμ : 0 < μ) (hμZ : ∀ k : ℤ, μ ≠ k) {y : ℝ} (hy0 : 0 < y)
    (hy1 : y < 1) :
    (J_bartky μ y : ℂ) = regPart μ y + ((y : ℂ) ^ (μ : ℂ)) * singPart μ y := by
  have h := ordinaryHypergeometric_one_sub_eq_connection_ofReal (a := 1 / 2) (b := 1 / 2)
    (c := μ + 1) (by norm_num) (by norm_num) (by linarith)
    (fun k => by
      have := hμZ k
      intro h; apply this; linarith) hy0 hy1
  have e1 : ((μ + 1 - 1 / 2 - 1 / 2 : ℝ) : ℂ) = (μ : ℂ) := by push_cast; ring
  have e2 : (((μ + 1 : ℝ) : ℂ)) = (μ : ℂ) + 1 := by push_cast; ring
  have e3 : (((1 / 2 : ℝ) : ℂ)) = 1 / 2 := by push_cast; ring
  simp only [e1, e2, e3] at h
  unfold connReg connSing connRegCoeff connSingCoeff at h
  have e5 : (μ : ℂ) + 1 - 1 / 2 = (μ : ℂ) + 1 / 2 := by ring
  have e6 : (μ : ℂ) + 1 / 2 - 1 / 2 = μ := by ring
  simp only [e5, e6] at h
  rw [J_bartky_eq_hypergeometric hμ hy0 (by linarith), h]
  unfold regPart singPart
  have hG1 : Complex.Gamma ((μ : ℂ) + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hGm : Complex.Gamma ((μ : ℂ) + 1 / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hGb : Complex.Gamma (1 / 2 : ℂ) = Real.sqrt π := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
      Real.Gamma_one_half_eq]
  have hsq : (Real.sqrt π : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; exact (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [hGb]
  generalize Complex.Gamma ((μ : ℂ) + 1 / 2) = g at *
  generalize Complex.Gamma ((μ : ℂ) + 1) = g1 at *
  field_simp

/-- **D3b** on `(-1, 1)`. -/
private lemma singPart_eq_J_bartky' {μ : ℝ} (hμ : 0 < μ) (hμZ : ∀ k : ℤ, μ ≠ k) {y : ℝ}
    (hy0 : -1 < y) (hy1 : y < 1) :
    singPart μ y = ((-J_bartky μ (1 - y) / ((1 - y) ^ μ * Real.sin (π * μ)) : ℝ) : ℂ) := by
  have hEu := ordinaryHypergeometric_eq_one_sub_cpow_mul (a := 1 / 2) (b := 1 / 2)
    (c := (μ : ℂ) + 1) (z := (y : ℂ)) (by norm_num) (by simp; linarith) (by norm_num)
    (by simp; linarith)
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 ⟨hy0, hy1⟩)
  have hJ := J_bartky_eq_hypergeometric hμ (u := 1 - y) (by linarith) (by linarith)
  have e1 : (1 : ℂ) - ((1 - y : ℝ) : ℂ) = (y : ℂ) := by push_cast; ring
  rw [e1] at hJ
  have e2 : (μ : ℂ) + 1 - 1 / 2 - 1 / 2 = (μ : ℂ) := by ring
  have e3 : (μ : ℂ) + 1 - 1 / 2 = (μ : ℂ) + 1 / 2 := by ring
  rw [e2, e3] at hEu
  have hsin : Real.sin (π * μ) ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
    apply hμZ n
    have : (n : ℝ) * π = μ * π := by rw [hn]; ring
    exact (mul_right_cancel₀ Real.pi_ne_zero this).symm
  have h1y : (0 : ℝ) < 1 - y := by linarith
  have hpow : (((1 - y : ℝ) ^ μ : ℝ) : ℂ) = ((1 - y : ℝ) : ℂ) ^ (μ : ℂ) :=
    Complex.ofReal_cpow h1y.le μ
  have hrefl := Complex.Gamma_mul_Gamma_one_sub (-(μ : ℂ))
  have hG1 : Complex.Gamma ((μ : ℂ) + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hGm : Complex.Gamma ((μ : ℂ) + 1 / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hsq : (Real.sqrt π : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; exact (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hsq2 : (Real.sqrt π : ℂ) * Real.sqrt π = π := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hsinC : Complex.sin (π * (-(μ : ℂ))) = -(Real.sin (π * μ) : ℂ) := by
    have h : Complex.sin ((π : ℂ) * (μ : ℂ)) = ((Real.sin (π * μ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sin]; push_cast; ring_nf
    rw [mul_neg, Complex.sin_neg, h]
  rw [hsinC, show (1 : ℂ) - -(μ : ℂ) = (μ : ℂ) + 1 by ring] at hrefl
  have hpow' : ((1 : ℂ) - y) ^ (μ : ℂ) = (((1 - y : ℝ) ^ μ : ℝ) : ℂ) := by
    rw [hpow]; push_cast; rfl
  rw [hpow'] at hEu
  have hA : (((1 - y : ℝ) ^ μ : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; exact (Real.rpow_pos_of_pos h1y _).ne'
  have hsC : ((Real.sin (π * μ) : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; exact hsin
  have hF : ordinaryHypergeometric ((μ : ℂ) + 1 / 2) ((μ : ℂ) + 1 / 2) ((μ : ℂ) + 1) (y : ℂ) =
      ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) ((μ : ℂ) + 1) (y : ℂ) /
        (((1 - y : ℝ) ^ μ : ℝ) : ℂ) := by
    rw [hEu]; field_simp
  have hΓ : Complex.Gamma (-(μ : ℂ)) = -(π : ℂ) / (((Real.sin (π * μ) : ℝ) : ℂ) *
      Complex.Gamma ((μ : ℂ) + 1)) := by
    have : Complex.Gamma (-(μ : ℂ)) * Complex.Gamma ((μ : ℂ) + 1) =
        -(π : ℂ) / ((Real.sin (π * μ) : ℝ) : ℂ) := by rw [hrefl]; ring
    field_simp
    field_simp at this
    linear_combination this
  unfold singPart
  rw [add_comm (1 : ℂ) (μ : ℂ), hF, hΓ]
  simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul]
  rw [hJ, ← hsq2]
  generalize (((1 - y : ℝ) ^ μ : ℝ) : ℂ) = A at *
  generalize ((Real.sin (π * μ) : ℝ) : ℂ) = s at *
  generalize Complex.Gamma ((μ : ℂ) + 1 / 2) = g at *
  generalize Complex.Gamma ((μ : ℂ) + 1) = g1 at *
  field_simp

/-- **D3b.** Euler transformation + reflection: `singPart μ y = -J_μ(1 - y) / ((1-y)^μ sin πμ)`. -/
theorem singPart_eq_J_bartky {μ : ℝ} (hμ : 0 < μ) (hμZ : ∀ k : ℤ, μ ≠ k) {y : ℝ} (hy0 : 0 < y)
    (hy1 : y < 1) :
    singPart μ y = ((-J_bartky μ (1 - y) / ((1 - y) ^ μ * Real.sin (π * μ)) : ℝ) : ℂ) :=
  singPart_eq_J_bartky' hμ hμZ (by linarith) hy1

/-- Real rising factorial `(x)ₙ = ∏_{i<n} (x + i)`. -/
private def pochR (x : ℝ) (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, (x + i)

private lemma pochR_zero (x : ℝ) : pochR x 0 = 1 := by simp [pochR]

private lemma pochR_succ (x : ℝ) (n : ℕ) : pochR x (n + 1) = pochR x n * (x + n) := by
  simp [pochR, Finset.prod_range_succ]

private lemma pochR_succ' (x : ℝ) (n : ℕ) : pochR x (n + 1) = x * pochR (x + 1) n := by
  unfold pochR
  rw [Finset.prod_range_succ', mul_comm]
  simp only [Nat.cast_zero, add_zero]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  push_cast; ring

private lemma pochR_add (x : ℝ) (a b : ℕ) : pochR x (a + b) = pochR x a * pochR (x + a) b := by
  simp only [pochR]
  rw [Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  push_cast; ring

private lemma ascPochhammer_ofReal (x : ℝ) (n : ℕ) :
    (ascPochhammer ℂ n).eval (x : ℂ) = (pochR x n : ℂ) := by
  induction n with
  | zero => simp [pochR_zero]
  | succ n ih => rw [ascPochhammer_succ_eval, ih, pochR_succ]; push_cast; ring

private lemma pochR_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ pochR x n :=
  Finset.prod_nonneg fun i _ => by positivity

private lemma pochR_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < pochR x n :=
  Finset.prod_pos fun i _ => by positivity

private lemma pochR_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) : pochR x n ≤ pochR y n :=
  Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => by linarith

private lemma pochR_one (n : ℕ) : pochR 1 n = n.factorial := by
  induction n with
  | zero => simp [pochR_zero]
  | succ n ih => rw [pochR_succ, ih, Nat.factorial_succ]; push_cast; ring

private lemma pochR_reflect (x : ℝ) (a : ℕ) : pochR x a = (-1) ^ a * pochR (1 - x - a) a := by
  induction a with
  | zero => simp [pochR_zero]
  | succ a ih =>
    rw [pochR_succ, ih, pochR_succ' (1 - x - ((a + 1 : ℕ) : ℝ)),
      show 1 - x - ((a + 1 : ℕ) : ℝ) + 1 = 1 - x - a by push_cast; ring]
    push_cast
    ring

private lemma pochR_succ_ge {g : ℝ} (hg : 0 < g) (n : ℕ) :
    g * n.factorial ≤ pochR g (n + 1) := by
  induction n with
  | zero => simp [pochR_succ, pochR_zero]
  | succ n ih =>
    rw [pochR_succ, Nat.factorial_succ]
    push_cast
    have h1 : (0 : ℝ) ≤ g * n.factorial := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma pochR_ge {g : ℝ} (hg : 0 < g) (n : ℕ) :
    min g 1 * n.factorial ≤ (n + 1) * pochR g n := by
  cases n with
  | zero => simp [pochR_zero]
  | succ m =>
    have h := pochR_succ_ge hg m
    have hp : 0 ≤ pochR g (m + 1) := (pochR_pos hg _).le
    rw [Nat.factorial_succ]
    push_cast
    have : min g 1 ≤ g := min_le_left _ _
    have hf : (0 : ℝ) ≤ m.factorial := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) m, mul_nonneg hf (Nat.cast_nonneg (α := ℝ) m)]

/-- Lower bound for the Pochhammer product at `x = f - N` with `0 < f < 1`. -/
private lemma pochR_abs_lower {f : ℝ} (h0 : 0 < f) (h1 : f < 1) (N n : ℕ) :
    (min f (1 - f)) ^ 2 * n.factorial ≤ ((n : ℝ) + 1) ^ 2 * 2 ^ n * |pochR (f - N) n| := by
  set D := min f (1 - f) with hD
  have hD0 : 0 < D := lt_min h0 (by linarith)
  have hD1 : D ≤ 1 := (min_le_left _ _).trans h1.le
  have hDf : D ≤ f := min_le_left _ _
  have hDf' : D ≤ 1 - f := min_le_right _ _
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rcases le_or_gt n N with hn | hn
  · -- all factors negative
    have hg : 0 < 1 - f + N - n := by
      have : (n : ℝ) ≤ N := by exact_mod_cast hn
      linarith
    have habs : |pochR (f - N) n| = pochR (1 - f + N - n) n := by
      rw [pochR_reflect, show 1 - (f - N) - (n : ℝ) = 1 - f + N - n by ring, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (pochR_pos hg n).le]
    rw [habs]
    have h := pochR_ge hg n
    have hmin : D ≤ min (1 - f + N - n) 1 := by
      refine le_min ?_ hD1
      have : (n : ℝ) ≤ N := by exact_mod_cast hn
      linarith
    have hpn : 0 ≤ pochR (1 - f + N - n) n := (pochR_pos hg n).le
    have h2 : D * n.factorial ≤ (n + 1) * pochR (1 - f + N - n) n :=
      (mul_le_mul_of_nonneg_right hmin hfac.le).trans h
    have hn1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * 2 ^ n := by
      have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hDD : D ^ 2 ≤ D := by nlinarith
    calc D ^ 2 * n.factorial ≤ D * n.factorial := mul_le_mul_of_nonneg_right hDD hfac.le
      _ ≤ (n + 1) * pochR (1 - f + N - n) n := h2
      _ ≤ ((n : ℝ) + 1) ^ 2 * 2 ^ n * pochR (1 - f + N - n) n := by
          have : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 * 2 ^ n := by
            nlinarith [Nat.cast_nonneg (α := ℝ) n]
          exact mul_le_mul_of_nonneg_right this hpn
  · -- sign change
    obtain ⟨b, rfl⟩ : ∃ b, n = N + b := ⟨n - N, by omega⟩
    have hb : 0 < b := by omega
    rw [pochR_add]
    have e1 : pochR (f - N) N = (-1) ^ N * pochR (1 - f) N := by
      rw [pochR_reflect, show 1 - (f - N) - (N : ℝ) = 1 - f by ring]
    rw [e1, show f - N + (N : ℝ) = f by ring, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (pochR_pos (by linarith : 0 < 1 - f) N).le,
      abs_of_nonneg (pochR_pos h0 b).le]
    have hA := pochR_ge (by linarith : 0 < 1 - f) N
    have hB := pochR_ge h0 b
    have hAm : D ≤ min (1 - f) 1 := le_min hDf' hD1
    have hBm : D ≤ min f 1 := le_min hDf hD1
    have hA' : D * N.factorial ≤ (N + 1) * pochR (1 - f) N :=
      (mul_le_mul_of_nonneg_right hAm (by positivity)).trans hA
    have hB' : D * b.factorial ≤ (b + 1) * pochR f b :=
      (mul_le_mul_of_nonneg_right hBm (by positivity)).trans hB
    have hchoose : ((N + b).factorial : ℝ) ≤ 2 ^ (N + b) * (N.factorial * b.factorial) := by
      have h := Nat.add_choose_mul_factorial_mul_factorial N b
      have hc : (N + b).choose b ≤ 2 ^ (N + b) := Nat.choose_le_two_pow _ _
      have : (N + b).factorial ≤ 2 ^ (N + b) * (N.factorial * b.factorial) := by
        rw [← h]
        calc (N + b).choose b * N.factorial * b.factorial
            = (N + b).choose b * (N.factorial * b.factorial) := by ring
          _ ≤ 2 ^ (N + b) * (N.factorial * b.factorial) := Nat.mul_le_mul_right _ hc
      exact_mod_cast this
    have hpA : 0 ≤ pochR (1 - f) N := (pochR_pos (by linarith) N).le
    have hpB : 0 ≤ pochR f b := (pochR_pos h0 b).le
    have hprod : D ^ 2 * (N.factorial * b.factorial) ≤
        ((N : ℝ) + 1) * pochR (1 - f) N * (((b : ℝ) + 1) * pochR f b) := by
      calc D ^ 2 * (N.factorial * b.factorial) = (D * N.factorial) * (D * b.factorial) := by ring
        _ ≤ ((N + 1) * pochR (1 - f) N) * ((b + 1) * pochR f b) :=
            mul_le_mul hA' hB' (by positivity) (by positivity)
        _ = _ := by ring
    have hNb : ((N : ℝ) + 1) * ((b : ℝ) + 1) ≤ ((N + b : ℕ) + 1 : ℝ) ^ 2 := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) b]
    have h2n : (0 : ℝ) < 2 ^ (N + b) := by positivity
    calc D ^ 2 * ((N + b).factorial : ℝ) ≤ D ^ 2 * (2 ^ (N + b) * (N.factorial * b.factorial)) := by
          exact mul_le_mul_of_nonneg_left hchoose (by positivity)
      _ = 2 ^ (N + b) * (D ^ 2 * (N.factorial * b.factorial)) := by ring
      _ ≤ 2 ^ (N + b) * (((N : ℝ) + 1) * pochR (1 - f) N * (((b : ℝ) + 1) * pochR f b)) :=
          mul_le_mul_of_nonneg_left hprod h2n.le
      _ = 2 ^ (N + b) * (((N : ℝ) + 1) * ((b : ℝ) + 1)) * (pochR (1 - f) N * pochR f b) := by ring
      _ ≤ 2 ^ (N + b) * (((N + b : ℕ) + 1 : ℝ) ^ 2) * (pochR (1 - f) N * pochR f b) := by
          have hp : 0 ≤ pochR (1 - f) N * pochR f b := mul_nonneg hpA hpB
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNb h2n.le) hp
      _ = _ := by push_cast; ring

/-- Hypergeometric coefficient bound for `₂F₁(½, ½; f - N; ·)`. -/
private lemma coef_norm_le {f : ℝ} (h0 : 0 < f) (h1 : f < 1) (N n : ℕ) :
    ‖ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2 : ℂ) ((f - N : ℝ) : ℂ) n‖ ≤
      ((n : ℝ) + 1) ^ 2 * 2 ^ n / (min f (1 - f)) ^ 2 := by
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  have hc : ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2 : ℂ) ((f - N : ℝ) : ℂ) n =
      (((n.factorial : ℝ)⁻¹ * pochR (1 / 2) n * pochR (1 / 2) n * (pochR (f - N) n)⁻¹ : ℝ) : ℂ) := by
    unfold ordinaryHypergeometricCoefficient
    rw [hhalf, ascPochhammer_ofReal, ascPochhammer_ofReal]
    push_cast
    rfl
  rw [hc, Complex.norm_real, Real.norm_eq_abs]
  set D := min f (1 - f) with hD
  have hD0 : 0 < D := lt_min h0 (by linarith)
  have hlow := pochR_abs_lower h0 h1 N n
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hQ : 0 < |pochR (f - N) n| := by
    by_contra hneg
    have : |pochR (f - N) n| = 0 := le_antisymm (not_lt.1 hneg) (abs_nonneg _)
    rw [this, mul_zero] at hlow
    have := mul_pos (pow_pos hD0 2) hfac
    linarith
  have hP0 : 0 ≤ pochR (1 / 2) n := pochR_nonneg (by norm_num) n
  have hP1 : pochR (1 / 2) n ≤ n.factorial := by
    rw [← pochR_one]; exact pochR_mono (by norm_num) (by norm_num) n
  have habs : |(n.factorial : ℝ)⁻¹ * pochR (1 / 2) n * pochR (1 / 2) n * (pochR (f - N) n)⁻¹| =
      (n.factorial : ℝ)⁻¹ * pochR (1 / 2) n * pochR (1 / 2) n * |pochR (f - N) n|⁻¹ := by
    rw [abs_mul, abs_mul, abs_mul, abs_inv, abs_inv, abs_of_nonneg hP0, abs_of_nonneg hfac.le]
  rw [habs]
  generalize |pochR (f - N) n| = Q at *
  generalize pochR (1 / 2) n = P at *
  generalize (n.factorial : ℝ) = F at *
  have key : F⁻¹ * P * P * Q⁻¹ ≤ F * Q⁻¹ := by
    calc F⁻¹ * P * P * Q⁻¹ ≤ F⁻¹ * F * F * Q⁻¹ := by gcongr
      _ = F * Q⁻¹ := by field_simp
  refine key.trans ?_
  rw [← div_eq_mul_inv, div_le_div_iff₀ hQ (pow_pos hD0 2)]
  nlinarith

/-- Midpoint log-convexity of the real Gamma function: `Γ((s+t)/2)² ≤ Γ(s) Γ(t)`. -/
private lemma Gamma_midpoint_sq {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Real.Gamma ((s + t) / 2) ^ 2 ≤ Real.Gamma s * Real.Gamma t := by
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hs ht (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have e : (1 / 2 : ℝ) * s + 1 / 2 * t = (s + t) / 2 := by ring
  rw [e, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  have h0 : 0 ≤ Real.Gamma ((s + t) / 2) := (Real.Gamma_pos_of_pos (by linarith)).le
  calc Real.Gamma ((s + t) / 2) ^ 2 ≤ (√(Real.Gamma s) * √(Real.Gamma t)) ^ 2 :=
        pow_le_pow_left₀ h0 h 2
    _ = Real.Gamma s * Real.Gamma t := by
        rw [mul_pow, Real.sq_sqrt (Real.Gamma_pos_of_pos hs).le,
          Real.sq_sqrt (Real.Gamma_pos_of_pos ht).le]

/-- `(Γ(μ) / Γ(μ + ½))² ≤ (μ + ½) / μ²`. -/
private lemma Gamma_ratio_sq_le {μ : ℝ} (hμ : 0 < μ) :
    (Real.Gamma μ / Real.Gamma (μ + 1 / 2)) ^ 2 ≤ (μ + 1 / 2) / μ ^ 2 := by
  have h := Gamma_midpoint_sq (s := μ + 1 / 2) (t := μ + 3 / 2) (by linarith) (by linarith)
  have e1 : Real.Gamma (μ + 1 / 2 + 1) = (μ + 1 / 2) * Real.Gamma (μ + 1 / 2) :=
    Real.Gamma_add_one (by linarith)
  have e2 : Real.Gamma (μ + 1) = μ * Real.Gamma μ := Real.Gamma_add_one hμ.ne'
  rw [show (μ + 1 / 2 + (μ + 3 / 2)) / 2 = μ + 1 by ring,
    show μ + 3 / 2 = (μ + 1 / 2) + 1 by ring, e1, e2] at h
  have hg : 0 < Real.Gamma (μ + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  rw [div_pow, div_le_div_iff₀ (pow_pos hg 2) (pow_pos hμ 2)]
  nlinarith

/-- `(Γ(μ + ½) / Γ(μ + 1))² ≤ 1 / μ`. -/
private lemma Gamma_ratio_sq_le' {μ : ℝ} (hμ : 0 < μ) :
    (Real.Gamma (μ + 1 / 2) / Real.Gamma (μ + 1)) ^ 2 ≤ 1 / μ := by
  have h := Gamma_midpoint_sq (s := μ) (t := μ + 1) hμ (by linarith)
  rw [show (μ + (μ + 1)) / 2 = μ + 1 / 2 by ring] at h
  have hg : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ
  have hg1 : 0 < Real.Gamma (μ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have e : Real.Gamma (μ + 1) = μ * Real.Gamma μ := Real.Gamma_add_one hμ.ne'
  rw [div_pow, div_le_div_iff₀ (pow_pos hg1 2) hμ]
  rw [e] at h ⊢
  nlinarith

/-- A uniform bound on `Γ(μ) / Γ(μ + ½)` for `μ ≥ ν > 0`. -/
private lemma Gamma_ratio_le {ν μ : ℝ} (hν : 0 < ν) (hμ : ν ≤ μ) :
    Real.Gamma μ / Real.Gamma (μ + 1 / 2) ≤ max 1 (1 / ν + 1 / (2 * ν ^ 2)) := by
  have hμ0 : 0 < μ := lt_of_lt_of_le hν hμ
  have h := Gamma_ratio_sq_le hμ0
  have hr : 0 ≤ Real.Gamma μ / Real.Gamma (μ + 1 / 2) :=
    div_nonneg (Real.Gamma_pos_of_pos hμ0).le (Real.Gamma_pos_of_pos (by linarith)).le
  have hK : (μ + 1 / 2) / μ ^ 2 ≤ 1 / ν + 1 / (2 * ν ^ 2) := by
    have e : (μ + 1 / 2) / μ ^ 2 = 1 / μ + 1 / (2 * μ ^ 2) := by field_simp
    rw [e]
    gcongr
  set r := Real.Gamma μ / Real.Gamma (μ + 1 / 2)
  rcases le_or_gt r 1 with h1 | h1
  · exact le_max_of_le_left h1
  · refine le_max_of_le_right ?_
    nlinarith

/-- `regPart` prefactor, as a norm. -/
private lemma norm_regPart_prefactor {μ : ℝ} (hμ : 0 < μ) :
    ‖(Real.sqrt π : ℂ) * Complex.Gamma (μ : ℂ) / (2 * Complex.Gamma ((μ : ℂ) + 1 / 2))‖ =
      Real.sqrt π * (Real.Gamma μ / Real.Gamma (μ + 1 / 2)) / 2 := by
  have e : (Real.sqrt π : ℂ) * Complex.Gamma (μ : ℂ) / (2 * Complex.Gamma ((μ : ℂ) + 1 / 2)) =
      ((Real.sqrt π * (Real.Gamma μ / Real.Gamma (μ + 1 / 2)) / 2 : ℝ) : ℂ) := by
    have h1 : (μ : ℂ) + 1 / 2 = ((μ + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    push_cast
    ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg
    (Real.Gamma_pos_of_pos hμ).le (Real.Gamma_pos_of_pos (by linarith)).le)) (by norm_num)

private lemma summable_sq_succ_half :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n) := by
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 (r := (1 / 2 : ℝ)) (by norm_num)
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 2 : ℝ)) (by norm_num)
  have h0 := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  refine ((h2.add (h1.mul_left 2)).add h0).congr fun n => ?_
  simp only [pow_one]
  ring

/-- Real parameters `ν > 0`, non-integer: `ν = ⌈ν⌉ - f` with `0 < f < 1`. -/
private lemma exists_frac_ceil {ν : ℝ} (hν : 0 < ν) (hνZ : ∀ k : ℤ, ν ≠ k) :
    ∃ (f : ℝ) (N₀ : ℕ), 0 < f ∧ f < 1 ∧ ∀ j : ℕ, (1 : ℝ) - (ν + j) = f - ((N₀ + j : ℕ) : ℝ) := by
  have hc : 1 ≤ ⌈ν⌉₊ := Nat.one_le_iff_ne_zero.2 (by simpa using hν)
  refine ⟨⌈ν⌉₊ - ν, ⌈ν⌉₊ - 1, ?_, ?_, fun j => ?_⟩
  · have h1 : ν ≤ ⌈ν⌉₊ := Nat.le_ceil ν
    have h2 : ν ≠ ⌈ν⌉₊ := by simpa using hνZ (⌈ν⌉₊ : ℤ)
    exact sub_pos.2 (lt_of_le_of_ne h1 h2)
  · have := Nat.ceil_lt_add_one hν.le
    linarith
  · push_cast [Nat.cast_sub hc]
    ring

/-- Bound for `₂F₁(½, ½; f - N; y)` on `‖y‖ ≤ ¼`. -/
private lemma norm_hyp_half_le {f : ℝ} (h0 : 0 < f) (h1 : f < 1) (N : ℕ) {y : ℂ}
    (hy : ‖y‖ ≤ 1 / 4) :
    ‖ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) ((f - N : ℝ) : ℂ) y‖ ≤
      (∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n) / (min f (1 - f)) ^ 2 := by
  have hD0 : 0 < min f (1 - f) := lt_min h0 (by linarith)
  have hy1 : ‖y‖ < 1 := by linarith
  have hS := (TauCeti.hasSum_ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) ((f - N : ℝ) : ℂ) hy1)
  have hg := summable_sq_succ_half.hasSum.div_const ((min f (1 - f)) ^ 2)
  refine hS.norm_le_of_bounded hg fun n => ?_
  rw [norm_smul]
  have hc := coef_norm_le h0 h1 N n
  have hyn : ‖y ^ n‖ ≤ (1 / 4 : ℝ) ^ n := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hy n
  calc ‖ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2 : ℂ) ((f - N : ℝ) : ℂ) n‖ * ‖y ^ n‖
      ≤ (((n : ℝ) + 1) ^ 2 * 2 ^ n / (min f (1 - f)) ^ 2) * (1 / 4 : ℝ) ^ n :=
        mul_le_mul hc hyn (norm_nonneg _) (by positivity)
    _ = ((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n / (min f (1 - f)) ^ 2 := by
        have : (2 : ℝ) ^ n * (1 / 4) ^ n = (1 / 2) ^ n := by
          rw [← mul_pow]; norm_num
        field_simp
        exact this

/-- **D3c.** Uniform bound on `regPart (ν + j)` on a small disk, for the Weierstrass M-test
(`|(1 - μ)ₙ| ≥ d² n! / 2ⁿ` with `d = dist(ν, ℤ)`). -/
theorem exists_norm_regPart_le {ν : ℝ} (hν : 0 < ν) (hνZ : ∀ k : ℤ, ν ≠ k) :
    ∃ C : ℝ, ∀ j : ℕ, ∀ y : ℂ, ‖y‖ ≤ 1 / 4 → ‖regPart (ν + j) y‖ ≤ C := by
  obtain ⟨f, N₀, hf0, hf1, hx⟩ := exists_frac_ceil hν hνZ
  set S := ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n with hS
  set C0 := Real.sqrt π * max 1 (1 / ν + 1 / (2 * ν ^ 2)) / 2 with hC0
  have hD0 : 0 < min f (1 - f) := lt_min hf0 (by linarith)
  refine ⟨C0 * (S / (min f (1 - f)) ^ 2), fun j y hy => ?_⟩
  have hμ : 0 < ν + (j : ℝ) := by positivity
  unfold regPart
  rw [norm_mul, norm_regPart_prefactor hμ]
  have hpref : Real.sqrt π * (Real.Gamma (ν + j) / Real.Gamma (ν + j + 1 / 2)) / 2 ≤ C0 := by
    rw [hC0]
    have := Gamma_ratio_le hν (show ν ≤ ν + j by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    have hs := Real.sqrt_nonneg π
    gcongr
  have hF := norm_hyp_half_le hf0 hf1 (N₀ + j) hy
  have e : (1 : ℂ) - ((ν + j : ℝ) : ℂ) = ((f - ((N₀ + j : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [← hx j]; push_cast; ring
  rw [e]
  have hnn : 0 ≤ Real.sqrt π * (Real.Gamma (ν + j) / Real.Gamma (ν + j + 1 / 2)) / 2 := by
    refine div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg
      (Real.Gamma_pos_of_pos hμ).le (Real.Gamma_pos_of_pos (by linarith)).le)) (by norm_num)
  exact mul_le_mul hpref hF (norm_nonneg _) (by
    have : 0 ≤ Real.sqrt π * max 1 (1 / ν + 1 / (2 * ν ^ 2)) / 2 := by
      have := le_max_left 1 (1 / ν + 1 / (2 * ν ^ 2))
      positivity
    exact this)

private lemma pochR_le_two_pow {x : ℝ} (hx : 0 ≤ x) (M : ℕ) (hM : x ≤ M) (hM1 : 1 ≤ M) (n : ℕ) :
    pochR x n ≤ n.factorial * 2 ^ (M + n) := by
  have h1 : pochR x n ≤ pochR (M : ℝ) n := pochR_mono hx hM n
  have h2 : pochR (M : ℝ) n = ((M.ascFactorial n : ℕ) : ℝ) := by
    rw [Nat.ascFactorial_eq_prod_range]; push_cast; rfl
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  rw [Nat.ascFactorial_eq_factorial_mul_choose] at h2
  have hc : (M' + n).choose n ≤ 2 ^ (M' + 1 + n) :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have : pochR ((M' + 1 : ℕ) : ℝ) n ≤ n.factorial * 2 ^ (M' + 1 + n) := by
    rw [h2]
    have : n.factorial * (M' + n).choose n ≤ n.factorial * 2 ^ (M' + 1 + n) :=
      Nat.mul_le_mul_left _ hc
    exact_mod_cast this
  exact h1.trans this

/-- Coefficient bound for `₂F₁(s, s; 1 + μ; ·)` with `s = μ + ½ ≤ M`. -/
private lemma coef_sing_norm_le {μ : ℝ} (hμ : 0 < μ) (M : ℕ) (hM : μ + 1 / 2 ≤ M) (n : ℕ) :
    ‖ordinaryHypergeometricCoefficient ((μ : ℂ) + 1 / 2) ((μ : ℂ) + 1 / 2) (1 + (μ : ℂ)) n‖ ≤
      2 ^ (M + n) := by
  have hM1 : 1 ≤ M := by
    have : (0 : ℝ) < M := by linarith
    exact_mod_cast this
  have h1 : (μ : ℂ) + 1 / 2 = ((μ + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
  have h2 : 1 + (μ : ℂ) = ((1 + μ : ℝ) : ℂ) := by push_cast; ring
  have hc : ordinaryHypergeometricCoefficient ((μ : ℂ) + 1 / 2) ((μ : ℂ) + 1 / 2) (1 + (μ : ℂ)) n =
      (((n.factorial : ℝ)⁻¹ * pochR (μ + 1 / 2) n * pochR (μ + 1 / 2) n *
        (pochR (1 + μ) n)⁻¹ : ℝ) : ℂ) := by
    unfold ordinaryHypergeometricCoefficient
    rw [h1, h2]
    simp only [ascPochhammer_ofReal]
    push_cast
    rfl
  rw [hc, Complex.norm_real, Real.norm_eq_abs]
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hP0 : 0 ≤ pochR (μ + 1 / 2) n := pochR_nonneg (by linarith) n
  have hR : 0 < pochR (1 + μ) n := by
    unfold pochR
    exact Finset.prod_pos fun i _ => by positivity
  have hPR : pochR (μ + 1 / 2) n ≤ pochR (1 + μ) n :=
    Finset.prod_le_prod₀ (fun i _ => by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith)
      fun i _ => by linarith
  have hPle := pochR_le_two_pow (by linarith) M hM hM1 n
  have hnn : 0 ≤ (n.factorial : ℝ)⁻¹ * pochR (μ + 1 / 2) n * pochR (μ + 1 / 2) n *
      (pochR (1 + μ) n)⁻¹ := by positivity
  rw [abs_of_nonneg hnn]
  have step : pochR (μ + 1 / 2) n * (pochR (1 + μ) n)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]; exact (div_le_one hR).2 hPR
  calc (n.factorial : ℝ)⁻¹ * pochR (μ + 1 / 2) n * pochR (μ + 1 / 2) n * (pochR (1 + μ) n)⁻¹
      = (n.factorial : ℝ)⁻¹ * pochR (μ + 1 / 2) n * (pochR (μ + 1 / 2) n * (pochR (1 + μ) n)⁻¹) := by
        ring
    _ ≤ (n.factorial : ℝ)⁻¹ * pochR (μ + 1 / 2) n * 1 :=
        mul_le_mul_of_nonneg_left step (by positivity)
    _ ≤ (n.factorial : ℝ)⁻¹ * (n.factorial * 2 ^ (M + n)) := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left hPle (by positivity)
    _ = 2 ^ (M + n) := by field_simp

/-- Bound for `₂F₁(μ+½, μ+½; 1+μ; y)` on `‖y‖ ≤ ¼`. -/
private lemma norm_hyp_sing_le {μ : ℝ} (hμ : 0 < μ) (M : ℕ) (hM : μ + 1 / 2 ≤ M) {y : ℂ}
    (hy : ‖y‖ ≤ 1 / 4) :
    ‖ordinaryHypergeometric ((μ : ℂ) + 1 / 2) ((μ : ℂ) + 1 / 2) (1 + (μ : ℂ)) y‖ ≤
      2 ^ M * 2 := by
  have hy1 : ‖y‖ < 1 := by linarith
  have hS := TauCeti.hasSum_ordinaryHypergeometric ((μ : ℂ) + 1 / 2) ((μ : ℂ) + 1 / 2)
    (1 + (μ : ℂ)) hy1
  have hg : HasSum (fun n : ℕ => (2 : ℝ) ^ M * (1 / 2 : ℝ) ^ n) (2 ^ M * 2) :=
    hasSum_geometric_two.mul_left _
  refine hS.norm_le_of_bounded hg fun n => ?_
  rw [norm_smul]
  have hc := coef_sing_norm_le hμ M hM n
  have hyn : ‖y ^ n‖ ≤ (1 / 4 : ℝ) ^ n := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hy n
  calc ‖ordinaryHypergeometricCoefficient ((μ : ℂ) + 1 / 2) ((μ : ℂ) + 1 / 2) (1 + (μ : ℂ)) n‖ *
        ‖y ^ n‖ ≤ 2 ^ (M + n) * (1 / 4 : ℝ) ^ n := mul_le_mul hc hyn (norm_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ M * (1 / 2 : ℝ) ^ n := by
        rw [pow_add, mul_assoc, ← mul_pow]; norm_num

/-- `Γ(-μ)` through the reflection formula. -/
private lemma Gamma_neg_eq {μ : ℝ} (hμ : 0 < μ) (hs : Real.sin (π * μ) ≠ 0) :
    Complex.Gamma (-(μ : ℂ)) = ((-π / (Real.sin (π * μ) * Real.Gamma (μ + 1)) : ℝ) : ℂ) := by
  have hrefl := Complex.Gamma_mul_Gamma_one_sub (-(μ : ℂ))
  have hsinC : Complex.sin (π * (-(μ : ℂ))) = -(Real.sin (π * μ) : ℂ) := by
    have h : Complex.sin ((π : ℂ) * (μ : ℂ)) = ((Real.sin (π * μ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sin]; push_cast; ring_nf
    rw [mul_neg, Complex.sin_neg, h]
  rw [hsinC, show (1 : ℂ) - -(μ : ℂ) = ((μ + 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal] at hrefl
  have hG1 : ((Real.Gamma (μ + 1) : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; exact (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsC : ((Real.sin (π * μ) : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; exact hs
  simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul]
  generalize ((Real.sin (π * μ) : ℝ) : ℂ) = s at *
  generalize ((Real.Gamma (μ + 1) : ℝ) : ℂ) = G at *
  rw [eq_div_iff (mul_ne_zero hsC hG1)]
  have e : Complex.Gamma (-(μ : ℂ)) * (s * G) = s * (Complex.Gamma (-(μ : ℂ)) * G) := by ring
  rw [e, hrefl]
  field_simp

/-- `Γ(μ + ½) / Γ(μ + 1)` is bounded for `μ ≥ ν > 0`. -/
private lemma Gamma_ratio_le' {ν μ : ℝ} (hν : 0 < ν) (hμ : ν ≤ μ) :
    Real.Gamma (μ + 1 / 2) / Real.Gamma (μ + 1) ≤ max 1 (1 / ν) := by
  have hμ0 : 0 < μ := lt_of_lt_of_le hν hμ
  have h := Gamma_ratio_sq_le' hμ0
  have hr : 0 ≤ Real.Gamma (μ + 1 / 2) / Real.Gamma (μ + 1) :=
    div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.Gamma_pos_of_pos (by linarith)).le
  have hK : 1 / μ ≤ 1 / ν := one_div_le_one_div_of_le hν hμ
  set r := Real.Gamma (μ + 1 / 2) / Real.Gamma (μ + 1)
  rcases le_or_gt r 1 with h1 | h1
  · exact le_max_of_le_left h1
  · refine le_max_of_le_right ?_
    nlinarith

/-- Norm of the `singPart` prefactor. -/
private lemma norm_singPart_prefactor {μ : ℝ} (hμ : 0 < μ) (hs : Real.sin (π * μ) ≠ 0) :
    ‖Complex.Gamma ((μ : ℂ) + 1 / 2) * Complex.Gamma (-(μ : ℂ)) / (2 * (Real.sqrt π : ℂ))‖ =
      Real.sqrt π / 2 * (Real.Gamma (μ + 1 / 2) / Real.Gamma (μ + 1)) / |Real.sin (π * μ)| := by
  have hG1 : 0 < Real.Gamma (μ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (μ + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hsq : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have hpi : Real.sqrt π * Real.sqrt π = π := Real.mul_self_sqrt Real.pi_pos.le
  have e : Complex.Gamma ((μ : ℂ) + 1 / 2) * Complex.Gamma (-(μ : ℂ)) / (2 * (Real.sqrt π : ℂ)) =
      ((Real.Gamma (μ + 1 / 2) * (-π / (Real.sin (π * μ) * Real.Gamma (μ + 1))) /
        (2 * Real.sqrt π) : ℝ) : ℂ) := by
    have h1 : (μ : ℂ) + 1 / 2 = ((μ + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.Gamma_ofReal, Gamma_neg_eq hμ hs]
    push_cast
    ring
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  have : Real.Gamma (μ + 1 / 2) * (-π / (Real.sin (π * μ) * Real.Gamma (μ + 1))) /
        (2 * Real.sqrt π) =
      -(Real.sqrt π / 2 * (Real.Gamma (μ + 1 / 2) / Real.Gamma (μ + 1)) / Real.sin (π * μ)) := by
    generalize Real.sin (π * μ) = s at *
    generalize Real.Gamma (μ + 1 / 2) = g2 at *
    generalize Real.Gamma (μ + 1) = g1 at *
    generalize Real.sqrt π = S at *
    have hpi' : π = S * S := hpi.symm
    rw [hpi']
    field_simp
  rw [this, abs_neg, abs_div, abs_of_nonneg (by positivity)]

/-- **D3d.** `singPart (ν + j)` grows at most geometrically in `j` on a small disk (it behaves
like `(1 - y)^{-(ν + j)}`); the factor `(x y)^j` in `K_sing` makes the series converge. -/
theorem exists_norm_singPart_le {ν : ℝ} (hν : 0 < ν) (hνZ : ∀ k : ℤ, ν ≠ k) :
    ∃ C : ℝ, ∀ j : ℕ, ∀ y : ℂ, ‖y‖ ≤ 1 / 4 → ‖singPart (ν + j) y‖ ≤ C * 2 ^ j := by
  have hsν : Real.sin (π * ν) ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
    apply hνZ n
    have : (n : ℝ) * π = ν * π := by rw [hn]; ring
    exact (mul_right_cancel₀ Real.pi_ne_zero this).symm
  have hsa : 0 < |Real.sin (π * ν)| := abs_pos.2 hsν
  set M₀ := ⌈ν + 1 / 2⌉₊ with hM₀
  set C₁ := Real.sqrt π / 2 * max 1 (1 / ν) / |Real.sin (π * ν)| with hC₁
  refine ⟨C₁ * (2 ^ M₀ * 2), fun j y hy => ?_⟩
  have hμ : 0 < ν + (j : ℝ) := by positivity
  have hsin : Real.sin (π * (ν + j)) = (-1) ^ j * Real.sin (π * ν) := by
    rw [show π * (ν + j) = π * ν + j * π by ring, Real.sin_add_nat_mul_pi]
  have hs : Real.sin (π * (ν + j)) ≠ 0 := by
    rw [hsin]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hsν
  have habs : |Real.sin (π * (ν + j))| = |Real.sin (π * ν)| := by
    rw [hsin, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  unfold singPart
  rw [norm_mul, norm_singPart_prefactor hμ hs, habs]
  have hM : (ν + j : ℝ) + 1 / 2 ≤ ((M₀ + j : ℕ) : ℝ) := by
    push_cast
    have := Nat.le_ceil (ν + 1 / 2)
    linarith
  have hF := norm_hyp_sing_le hμ (M₀ + j) hM hy
  have hpref : Real.sqrt π / 2 * (Real.Gamma (ν + j + 1 / 2) / Real.Gamma (ν + j + 1)) /
      |Real.sin (π * ν)| ≤ C₁ := by
    rw [hC₁]
    have := Gamma_ratio_le' hν (show ν ≤ ν + j by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    have hs := Real.sqrt_nonneg π
    gcongr
  have hnn : 0 ≤ Real.sqrt π / 2 * (Real.Gamma (ν + j + 1 / 2) / Real.Gamma (ν + j + 1)) /
      |Real.sin (π * ν)| := by
    have h1 : 0 ≤ Real.Gamma (ν + j + 1 / 2) / Real.Gamma (ν + j + 1) :=
      div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
        (Real.Gamma_pos_of_pos (by linarith)).le
    positivity
  have hC1 : 0 ≤ C₁ := by
    rw [hC₁]
    have := le_max_left 1 (1 / ν)
    positivity
  calc _ ≤ C₁ * (2 ^ (M₀ + j) * 2) := mul_le_mul hpref hF (norm_nonneg _) hC1
    _ = C₁ * (2 ^ M₀ * 2) * 2 ^ j := by rw [pow_add]; ring

/-! ### Step D4: matching with the hypergeometric parts of `Connection.lean` -/

private lemma sin_pi_ne_zero_of_ne_int {ν : ℝ} (hνZ : ∀ k : ℤ, ν ≠ k) : Real.sin (π * ν) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
  apply hνZ n
  have : (n : ℝ) * π = ν * π := by rw [hn]; ring
  exact (mul_right_cancel₀ Real.pi_ne_zero this).symm

/-- Pointwise form of D4 for `K_sing`. -/
private lemma K_sing_eq_tsum_singPart_aux {α q x : ℝ} (hα : -1 < α) (hνZ : ∀ k : ℤ, nuOf α ≠ k)
    {y : ℝ} (hy0 : 0 < y) (hy4 : y < 1 / 4) (hx : |x| < 1) :
    ((-K_bartky α q (1 - y) (-x * y / (1 - y)) /
        ((1 - y) ^ nuOf α * Real.sin (π * nuOf α)) : ℝ) : ℂ) =
      singPart (nuOf α) y +
        q * ∑' j : ℕ, ((x * y : ℝ) : ℂ) ^ j * singPart (nuOf α + j) y := by
  have hν : 0 < nuOf α := by unfold nuOf; linarith
  have h1y : 0 < 1 - y := by linarith
  have hw : |-x * y / (1 - y)| < 1 := by
    rw [abs_div, abs_of_pos h1y, abs_mul, abs_neg, abs_of_pos hy0, div_lt_one h1y]
    have := abs_nonneg x
    nlinarith
  have hK := K_bartky_eq_J_tsum (α := α) (by linarith) q (u := 1 - y) (w := -x * y / (1 - y))
    h1y.le hw
  have hsν := sin_pi_ne_zero_of_ne_int hνZ
  -- termwise identification
  have hreal : ∀ j : ℕ, (x * y) ^ j * (-J_bartky (nuOf α + j) (1 - y) /
      ((1 - y) ^ (nuOf α + (j : ℝ)) * Real.sin (π * (nuOf α + j)))) =
      -((-x * y / (1 - y)) ^ j * J_bartky (nuOf α + j) (1 - y)) /
        ((1 - y) ^ nuOf α * Real.sin (π * nuOf α)) := by
    intro j
    have hsin : Real.sin (π * (nuOf α + j)) = (-1) ^ j * Real.sin (π * nuOf α) := by
      rw [show π * (nuOf α + j) = π * nuOf α + j * π by ring, Real.sin_add_nat_mul_pi]
    have hpow : (1 - y) ^ (nuOf α + (j : ℝ)) = (1 - y) ^ nuOf α * (1 - y) ^ j := by
      rw [Real.rpow_add h1y, Real.rpow_natCast]
    have hc : (1 - y : ℝ) ^ nuOf α ≠ 0 := (Real.rpow_pos_of_pos h1y _).ne'
    have hm : (-x * y) ^ j = (-1) ^ j * (x * y) ^ j := by
      rw [neg_mul, neg_pow]
    rw [hsin, hpow, div_pow, hm]
    have h1 : ((1 - y : ℝ)) ^ j ≠ 0 := pow_ne_zero _ h1y.ne'
    have h2 : ((-1 : ℝ)) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
    have h3 : ((-1 : ℝ)) ^ j * ((-1 : ℝ)) ^ j = 1 := by rw [← mul_pow]; norm_num
    generalize J_bartky (nuOf α + j) (1 - y) = J at *
    generalize ((1 - y : ℝ)) ^ j = a at *
    generalize ((-1 : ℝ)) ^ j = b at *
    generalize (x * y) ^ j = t at *
    generalize (1 - y : ℝ) ^ nuOf α = c at *
    generalize Real.sin (π * nuOf α) = s at *
    field_simp
    linear_combination (t * J) * h3
  have hsum : (-(K_bartky α q (1 - y) (-x * y / (1 - y)))) /
      ((1 - y) ^ nuOf α * Real.sin (π * nuOf α)) =
      (-J_bartky (nuOf α) (1 - y) / ((1 - y) ^ nuOf α * Real.sin (π * nuOf α))) +
        q * ∑' j : ℕ, (x * y) ^ j * (-J_bartky (nuOf α + j) (1 - y) /
          ((1 - y) ^ (nuOf α + (j : ℝ)) * Real.sin (π * (nuOf α + j)))) := by
    simp only [hreal]
    have h2 : ∑' j : ℕ, -((-x * y / (1 - y)) ^ j * J_bartky (nuOf α + j) (1 - y)) /
        ((1 - y) ^ nuOf α * Real.sin (π * nuOf α)) =
        -(∑' j : ℕ, (-x * y / (1 - y)) ^ j * J_bartky (nuOf α + j) (1 - y)) /
          ((1 - y) ^ nuOf α * Real.sin (π * nuOf α)) := by
      rw [tsum_div_const, tsum_neg]
    rw [hK, h2]
    ring
  have hJ0 := singPart_eq_J_bartky hν hνZ hy0 (by linarith : y < 1)
  have hcast : ∀ j : ℕ, ((x * y : ℝ) : ℂ) ^ j * singPart (nuOf α + j) y =
      (((x * y) ^ j * (-J_bartky (nuOf α + j) (1 - y) /
        ((1 - y) ^ (nuOf α + (j : ℝ)) * Real.sin (π * (nuOf α + j)))) : ℝ) : ℂ) := by
    intro j
    have hμ : 0 < nuOf α + (j : ℝ) := by positivity
    have hμZ : ∀ k : ℤ, nuOf α + (j : ℝ) ≠ k := by
      intro k h
      apply hνZ (k - j)
      push_cast
      linarith
    rw [singPart_eq_J_bartky hμ hμZ hy0 (by linarith)]
    push_cast
    rfl
  rw [hJ0]
  simp only [hcast]
  rw [← Complex.ofReal_tsum]
  rw [show -K_bartky α q (1 - y) (-x * y / (1 - y)) /
      ((1 - y) ^ nuOf α * Real.sin (π * nuOf α)) =
      (-J_bartky (nuOf α) (1 - y) / ((1 - y) ^ nuOf α * Real.sin (π * nuOf α))) +
        q * ∑' j : ℕ, (x * y) ^ j * (-J_bartky (nuOf α + j) (1 - y) /
          ((1 - y) ^ (nuOf α + (j : ℝ)) * Real.sin (π * (nuOf α + j)))) from hsum]
  push_cast
  rfl


/-- Eventual smallness of `y` and `|x(y)| < 1` near `0⁺`. -/
private lemma eventually_chord_small {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y ∧ y < 1 / 4 ∧ |xChord p y| < 1 := by
  have hxc : ContinuousAt (xChord p) 0 := (analyticAt_xChord hp0 hp).continuousAt
  have hx0 : |xChord p 0| < 1 := by
    rw [abs_lt]
    have h1 := xChord_zero_lt_one hp0 hp
    have h2 : 0 < xChord p 0 := by
      rw [xChord_zero]; nlinarith
    constructor <;> linarith
  have hopen : {t : ℝ | |t| < 1} ∈ 𝓝 (xChord p 0) :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds hx0
  have h1 : ∀ᶠ y in 𝓝[>] (0 : ℝ), |xChord p y| < 1 :=
    (hxc.eventually_mem hopen).filter_mono nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4), h1] with y hy hx
  exact ⟨hy.1, hy.2, hx⟩

/-- Summability of the two series of `D4`, from the bounds D3c, D3d. -/
private lemma summable_regPart_singPart {ν : ℝ} (hν : 0 < ν) (hνZ : ∀ k : ℤ, ν ≠ k) {x y : ℝ}
    (hy0 : 0 < y) (hy4 : y < 1 / 4) (hx : |x| < 1) :
    Summable (fun j : ℕ => (x : ℂ) ^ j * regPart (ν + j) y) ∧
    Summable (fun j : ℕ => ((x * y : ℝ) : ℂ) ^ j * singPart (ν + j) y) := by
  obtain ⟨C₁, hC₁⟩ := exists_norm_regPart_le hν hνZ
  obtain ⟨C₂, hC₂⟩ := exists_norm_singPart_le hν hνZ
  have hyn : ‖(y : ℂ)‖ ≤ 1 / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0]; exact hy4.le
  constructor
  · refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg x) hx).mul_left
      |C₁|) fun j => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc |x| ^ j * ‖regPart (ν + j) y‖ ≤ |x| ^ j * |C₁| :=
          mul_le_mul_of_nonneg_left ((hC₁ j y hyn).trans (le_abs_self _)) (by positivity)
      _ = |C₁| * |x| ^ j := mul_comm _ _
  · have hr : |x| * y * 2 < 1 := by
      have := abs_nonneg x
      nlinarith
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity) hr).mul_left
      |C₂|) fun j => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hy0]
    have h := hC₂ j y hyn
    calc (|x| * y) ^ j * ‖singPart (ν + j) y‖ ≤ (|x| * y) ^ j * (C₂ * 2 ^ j) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ (|x| * y) ^ j * (|C₂| * 2 ^ j) := by
          gcongr; exact le_abs_self _
      _ = |C₂| * (|x| * y * 2) ^ j := by rw [mul_pow]; ring


private lemma K_reg_eq_tsum_regPart_aux {α p : ℝ} (hα : -1 < α) (hνZ : ∀ k : ℤ, nuOf α ≠ k)
    {y : ℝ} (hy0 : 0 < y) (hy4 : y < 1 / 4) (hx : |xChord p y| < 1)
    (hsing : (K_sing α p y : ℂ) = singPart (nuOf α) y +
        qChord p y * ∑' j : ℕ, ((xChord p y * y : ℝ) : ℂ) ^ j * singPart (nuOf α + j) y) :
    (K_reg α p y : ℂ) = regPart (nuOf α) y +
        qChord p y * ∑' j : ℕ, ((xChord p y : ℝ) : ℂ) ^ j * regPart (nuOf α + j) y := by
  have hν : 0 < nuOf α := by unfold nuOf; linarith
  have hS := summable_regPart_singPart hν hνZ hy0 hy4 hx
  have hK := K_bartky_eq_J_tsum (α := α) (by linarith) (qChord p y) (u := y) (w := xChord p y)
    hy0.le hx
  have hJ : ∀ μ : ℝ, 0 < μ → (∀ k : ℤ, μ ≠ k) →
      (J_bartky μ y : ℂ) = regPart μ y + ((y : ℂ) ^ (μ : ℂ)) * singPart μ y :=
    fun μ hμ hμZ => J_bartky_connection hμ hμZ hy0 (by linarith)
  set Y : ℂ := (y : ℂ) ^ (nuOf α : ℂ) with hY
  have hy0' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy0.ne'
  have hJj : ∀ j : ℕ, (J_bartky (nuOf α + j) y : ℂ) =
      regPart (nuOf α + j) y + Y * (y : ℂ) ^ j * singPart (nuOf α + j) y := by
    intro j
    have hμ : 0 < nuOf α + (j : ℝ) := by positivity
    have hμZ : ∀ k : ℤ, nuOf α + (j : ℝ) ≠ k := by
      intro k h
      apply hνZ (k - j)
      push_cast
      linarith
    rw [hJ _ hμ hμZ, hY]
    have : ((nuOf α + (j : ℝ) : ℝ) : ℂ) = (nuOf α : ℂ) + (j : ℂ) := by push_cast; ring
    rw [this, Complex.cpow_add _ _ hy0', Complex.cpow_natCast]
  have hKc : (K_bartky α (qChord p y) y (xChord p y) : ℂ) = regPart (nuOf α) y + Y * singPart (nuOf α) y
      + qChord p y * ∑' j : ℕ, ((xChord p y : ℝ) : ℂ) ^ j *
        (regPart (nuOf α + j) y + Y * (y : ℂ) ^ j * singPart (nuOf α + j) y) := by
    rw [hK]
    push_cast
    simp only [hJj]
    rw [hJ _ hν hνZ]
  have key : ∑' j : ℕ, ((xChord p y : ℝ) : ℂ) ^ j *
        (regPart (nuOf α + j) y + Y * (y : ℂ) ^ j * singPart (nuOf α + j) y) =
      ∑' j : ℕ, ((xChord p y : ℝ) : ℂ) ^ j * regPart (nuOf α + j) y +
        Y * ∑' j : ℕ, ((xChord p y * y : ℝ) : ℂ) ^ j * singPart (nuOf α + j) y := by
    have : ∀ j : ℕ, ((xChord p y : ℝ) : ℂ) ^ j *
        (regPart (nuOf α + j) y + Y * (y : ℂ) ^ j * singPart (nuOf α + j) y) =
        ((xChord p y : ℝ) : ℂ) ^ j * regPart (nuOf α + j) y +
          Y * (((xChord p y * y : ℝ) : ℂ) ^ j * singPart (nuOf α + j) y) := fun j => by
      push_cast; ring
    simp_rw [this]
    rw [Summable.tsum_add hS.1 (hS.2.mul_left Y), tsum_mul_left]
  have hYc : (((y : ℝ) ^ nuOf α : ℝ) : ℂ) = Y := Complex.ofReal_cpow hy0.le _
  unfold K_reg K_chord
  push_cast
  rw [hYc, hKc, hsing, key]
  ring

/-- **`K_sing` is the singular hypergeometric sum** (paper: "integral counterpart of the singular
series"). -/
theorem K_sing_eq_tsum_singPart {α p : ℝ} (hα : -1 < α) (hp0 : 0 < p) (hp : p < 1 / 2)
    (hνZ : ∀ k : ℤ, nuOf α ≠ k) :
    ∀ᶠ y in 𝓝[>] (0 : ℝ), (K_sing α p y : ℂ) =
      singPart (nuOf α) y +
        qChord p y * ∑' j : ℕ, ((xChord p y * y : ℝ) : ℂ) ^ j * singPart (nuOf α + j) y := by
  filter_upwards [eventually_chord_small hp0 hp] with y ⟨hy0, hy4, hx⟩
  exact K_sing_eq_tsum_singPart_aux hα hνZ hy0 hy4 hx

/-- **`K_reg` is the regular hypergeometric sum.** -/
theorem K_reg_eq_tsum_regPart {α p : ℝ} (hα : -1 < α) (hp0 : 0 < p) (hp : p < 1 / 2)
    (hνZ : ∀ k : ℤ, nuOf α ≠ k) :
    ∀ᶠ y in 𝓝[>] (0 : ℝ), (K_reg α p y : ℂ) =
      regPart (nuOf α) y +
        qChord p y * ∑' j : ℕ, ((xChord p y : ℝ) : ℂ) ^ j * regPart (nuOf α + j) y := by
  filter_upwards [eventually_chord_small hp0 hp] with y ⟨hy0, hy4, hx⟩
  exact K_reg_eq_tsum_regPart_aux hα hνZ hy0 hy4 hx (K_sing_eq_tsum_singPart_aux hα hνZ hy0 hy4 hx)

/-! ### Complexified chord -/

/-- Complexified `zChord`. -/
private def zC (p : ℝ) (y : ℂ) : ℂ :=
  -(p : ℂ) * (1 - 2 * y) + ((p : ℂ) ^ 2 * (1 - 2 * y) ^ 2 + 1 - (p : ℂ) ^ 2) ^ (1 / 2 : ℂ)

private def xC (p : ℝ) (y : ℂ) : ℂ := 1 - (zC p y - p) ^ 2

private def qC (p : ℝ) (y : ℂ) : ℂ := (p : ℂ) ^ 2 - zC p y ^ 2

private lemma analyticAt_zC (p : ℝ) : AnalyticAt ℂ (zC p) 0 := by
  have hD : AnalyticAt ℂ (fun y : ℂ => (p : ℂ) ^ 2 * (1 - 2 * y) ^ 2 + 1 - (p : ℂ) ^ 2) 0 := by
    fun_prop
  have hc : AnalyticAt ℂ (fun y : ℂ =>
      ((p : ℂ) ^ 2 * (1 - 2 * y) ^ 2 + 1 - (p : ℂ) ^ 2) ^ (1 / 2 : ℂ)) 0 :=
    hD.cpow analyticAt_const (by simp)
  have hl : AnalyticAt ℂ (fun y : ℂ => -(p : ℂ) * (1 - 2 * y)) 0 := by fun_prop
  exact hl.add hc

private lemma analyticAt_xC (p : ℝ) : AnalyticAt ℂ (xC p) 0 := by
  have h := analyticAt_zC p
  exact analyticAt_const.sub ((h.sub analyticAt_const).pow 2)

private lemma analyticAt_qC (p : ℝ) : AnalyticAt ℂ (qC p) 0 := by
  have h := analyticAt_zC p
  exact analyticAt_const.sub (h.pow 2)

private lemma zC_ofReal {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (y : ℝ) :
    zC p (y : ℂ) = ((zChord p y : ℝ) : ℂ) := by
  have hD : 0 ≤ p ^ 2 * (1 - 2 * y) ^ 2 + 1 - p ^ 2 := by
    nlinarith [sq_nonneg (p * (1 - 2 * y)), mul_pos hp0 hp0]
  unfold zC zChord
  rw [Real.sqrt_eq_rpow]
  have h := Complex.ofReal_cpow hD (1 / 2 : ℝ)
  push_cast at h ⊢
  rw [h]

private lemma xC_ofReal {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (y : ℝ) :
    xC p (y : ℂ) = ((xChord p y : ℝ) : ℂ) := by
  unfold xC xChord xVar
  rw [zC_ofReal hp0 hp]
  push_cast
  ring

private lemma qC_ofReal {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (y : ℝ) :
    qC p (y : ℂ) = ((qChord p y : ℝ) : ℂ) := by
  unfold qC qChord
  rw [zC_ofReal hp0 hp]
  push_cast
  ring


/-! ### The analytic function `y ↦ J_μ(1 - y)` -/

/-- `J_μ(1 - y)` as an analytic function of `y` (Euler integral, D2b). -/
private def Jc (μ : ℝ) (y : ℂ) : ℂ :=
  (1 / 2 : ℂ) * Real.sqrt π * Complex.Gamma ((μ : ℂ) + 1 / 2) / Complex.Gamma ((μ : ℂ) + 1) *
    ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) ((μ : ℂ) + 1) y

private lemma J_bartky_eq_Jc {μ : ℝ} (hμ : 0 < μ) {y : ℝ} (hy0 : y < 1) (hy1 : -1 < y) :
    (J_bartky μ (1 - y) : ℂ) = Jc μ (y : ℂ) := by
  rw [J_bartky_eq_hypergeometric hμ (u := 1 - y) (by linarith) (by linarith)]
  unfold Jc
  rw [show (1 : ℂ) - ((1 - y : ℝ) : ℂ) = (y : ℂ) by push_cast; ring]

private lemma analyticOnNhd_Jc (μ : ℝ) : AnalyticOnNhd ℂ (Jc μ) (Metric.ball 0 1) := by
  unfold Jc
  exact analyticOnNhd_const.mul (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ _ _ _)

private lemma coef_half_le_one {μ : ℝ} (hμ : 0 ≤ μ) (n : ℕ) :
    ‖ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2 : ℂ) ((μ : ℂ) + 1) n‖ ≤ 1 := by
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  have h2 : (μ : ℂ) + 1 = ((μ + 1 : ℝ) : ℂ) := by push_cast; ring
  have hc : ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2 : ℂ) ((μ : ℂ) + 1) n =
      (((n.factorial : ℝ)⁻¹ * pochR (1 / 2) n * pochR (1 / 2) n * (pochR (μ + 1) n)⁻¹ : ℝ) : ℂ) := by
    unfold ordinaryHypergeometricCoefficient
    rw [hhalf, h2]
    simp only [ascPochhammer_ofReal]
    push_cast
    rfl
  rw [hc, Complex.norm_real, Real.norm_eq_abs]
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hP0 : 0 ≤ pochR (1 / 2) n := pochR_nonneg (by norm_num) n
  have hP1 : pochR (1 / 2) n ≤ n.factorial := by
    rw [← pochR_one]; exact pochR_mono (by norm_num) (by norm_num) n
  have hQ1 : (n.factorial : ℝ) ≤ pochR (μ + 1) n := by
    rw [← pochR_one]; exact pochR_mono (by norm_num) (by linarith) n
  have hQ : 0 < pochR (μ + 1) n := lt_of_lt_of_le hfac hQ1
  have hnn : 0 ≤ (n.factorial : ℝ)⁻¹ * pochR (1 / 2) n * pochR (1 / 2) n * (pochR (μ + 1) n)⁻¹ := by
    positivity
  rw [abs_of_nonneg hnn]
  generalize pochR (μ + 1) n = Q at *
  generalize pochR (1 / 2) n = P at *
  generalize (n.factorial : ℝ) = F at *
  calc F⁻¹ * P * P * Q⁻¹ ≤ F⁻¹ * F * F * Q⁻¹ := by gcongr
    _ = F * Q⁻¹ := by field_simp
    _ ≤ 1 := by rw [← div_eq_mul_inv]; exact (div_le_one hQ).2 hQ1

private lemma norm_hyp_half_half_le {μ : ℝ} (hμ : 0 ≤ μ) {y : ℂ} (hy : ‖y‖ ≤ 1 / 4) :
    ‖ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) ((μ : ℂ) + 1) y‖ ≤ 4 / 3 := by
  have hy1 : ‖y‖ < 1 := by linarith
  have hS := TauCeti.hasSum_ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) ((μ : ℂ) + 1) hy1
  have hg : HasSum (fun n : ℕ => (1 / 4 : ℝ) ^ n) (4 / 3) := by
    have := hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    convert this using 1; norm_num
  refine hS.norm_le_of_bounded hg fun n => ?_
  rw [norm_smul]
  have hc := coef_half_le_one hμ n
  have hyn : ‖y ^ n‖ ≤ (1 / 4 : ℝ) ^ n := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hy n
  calc _ ≤ 1 * (1 / 4 : ℝ) ^ n := mul_le_mul hc hyn (norm_nonneg _) (by norm_num)
    _ = _ := one_mul _

/-- Uniform bound on `J_μ(1 - y)` for `μ ≥ ν` and `‖y‖ ≤ 1/4`. -/
private lemma norm_Jc_le {ν μ : ℝ} (hν : 0 < ν) (hμ : ν ≤ μ) {y : ℂ} (hy : ‖y‖ ≤ 1 / 4) :
    ‖Jc μ y‖ ≤ Real.sqrt π / 2 * max 1 (1 / ν) * (4 / 3) := by
  have hμ0 : 0 < μ := lt_of_lt_of_le hν hμ
  unfold Jc
  rw [norm_mul]
  have e : (1 / 2 : ℂ) * Real.sqrt π * Complex.Gamma ((μ : ℂ) + 1 / 2) /
      Complex.Gamma ((μ : ℂ) + 1) =
      ((Real.sqrt π / 2 * (Real.Gamma (μ + 1 / 2) / Real.Gamma (μ + 1)) : ℝ) : ℂ) := by
    have h1 : (μ : ℂ) + 1 / 2 = ((μ + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    have h2 : (μ : ℂ) + 1 = ((μ + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    push_cast
    ring
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  have hr0 : 0 ≤ Real.Gamma (μ + 1 / 2) / Real.Gamma (μ + 1) :=
    div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.Gamma_pos_of_pos (by linarith)).le
  have hnn : 0 ≤ Real.sqrt π / 2 * (Real.Gamma (μ + 1 / 2) / Real.Gamma (μ + 1)) := by positivity
  rw [abs_of_nonneg hnn]
  have hr := Gamma_ratio_le' hν hμ
  have hF := norm_hyp_half_half_le hμ0.le hy
  have hsq := Real.sqrt_nonneg π
  calc _ ≤ (Real.sqrt π / 2 * max 1 (1 / ν)) * (4 / 3) := by
        refine mul_le_mul ?_ hF (norm_nonneg _) (by positivity)
        gcongr
    _ = _ := rfl


/-! ### Analyticity of the Bartky integral along the chord for `u = 1 - y` -/

/-- Complexified `w(y) = -x(y) y / (1 - y)`. -/
private def wC (p : ℝ) (y : ℂ) : ℂ := -(xC p y) * y / (1 - y)

private lemma analyticAt_wC (p : ℝ) : AnalyticAt ℂ (wC p) 0 := by
  have h := ((analyticAt_xC p).neg).mul (analyticAt_id (𝕜 := ℂ) (E := ℂ))
  exact h.div (analyticAt_const.sub analyticAt_id) (by simp)

private lemma wC_zero (p : ℝ) : wC p 0 = 0 := by simp [wC]

/-- The series part `S(y) = ∑_j w(y)^j J_{ν+j}(1 - y)`, analytic near `0`. -/
private lemma analyticAt_series {ν : ℝ} (hν : 0 < ν) (p : ℝ) :
    AnalyticAt ℂ (fun y : ℂ => ∑' j : ℕ, (wC p y) ^ j * Jc (ν + j) y) 0 := by
  have hw := analyticAt_wC p
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ (wC p) z ∧ ‖wC p z‖ < 1 / 2 := by
    refine hw.eventually_analyticAt.and ?_
    exact (hw.continuousAt.norm).eventually_lt continuousAt_const (by simp [wC_zero])
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set r' := min r (1 / 4) with hr'
  have hr'0 : 0 < r' := lt_min hr (by norm_num)
  set B := Real.sqrt π / 2 * max 1 (1 / ν) * (4 / 3) with hB
  have hdiff : DifferentiableOn ℂ (fun y : ℂ => ∑' j : ℕ, (wC p y) ^ j * Jc (ν + j) y)
      (Metric.ball 0 r') := by
    refine Complex.differentiableOn_tsum_of_summable_norm (u := fun j : ℕ => |B| * (1 / 2 : ℝ) ^ j)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) ?_
      Metric.isOpen_ball ?_
    · intro j
      refine DifferentiableOn.mul ?_ ?_
      · intro z hz
        have := (hball z (Metric.ball_subset_ball (min_le_left _ _) hz)).1
        exact (this.differentiableAt.pow j).differentiableWithinAt
      · refine ((analyticOnNhd_Jc (ν + j)).differentiableOn).mono ?_
        intro z hz
        have : ‖z‖ < 1 / 4 := by
          have := mem_ball_zero_iff.1 hz
          exact lt_of_lt_of_le this (min_le_right _ _)
        rw [mem_ball_zero_iff]; linarith
    · intro j z hz
      have hz4 : ‖z‖ < 1 / 4 := lt_of_lt_of_le (mem_ball_zero_iff.1 hz) (min_le_right _ _)
      have hwz := (hball z (Metric.ball_subset_ball (min_le_left _ _) hz)).2
      have hJ := norm_Jc_le hν (show ν ≤ ν + j by
        linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) hz4.le
      rw [norm_mul, norm_pow]
      calc ‖wC p z‖ ^ j * ‖Jc (ν + j) z‖ ≤ (1 / 2 : ℝ) ^ j * B :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hwz.le j) hJ (norm_nonneg _) (by positivity)
        _ ≤ |B| * (1 / 2 : ℝ) ^ j := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)
  exact hdiff.analyticAt (Metric.ball_mem_nhds _ hr'0)


/-- The Bartky integral along the chord at `u = 1 - y` (the integral in Eq. 541). -/
private def Hc (α p y : ℝ) : ℝ :=
  K_bartky α (qChord p y) (1 - y) (-(xChord p y) * y / (1 - y))

private lemma eventually_chord_small' {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    ∀ᶠ y in 𝓝 (0 : ℝ), |y| < 1 / 4 ∧ |xChord p y| < 1 := by
  have hxc : ContinuousAt (xChord p) 0 := (analyticAt_xChord hp0 hp).continuousAt
  have hx0 : |xChord p 0| < 1 := by
    rw [abs_lt]
    have h1 := xChord_zero_lt_one hp0 hp
    have h2 : 0 < xChord p 0 := by
      rw [xChord_zero]; nlinarith
    constructor <;> linarith
  have hopen : {t : ℝ | |t| < 1} ∈ 𝓝 (xChord p 0) :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds hx0
  have h1 : ∀ᶠ y in 𝓝 (0 : ℝ), |xChord p y| < 1 := hxc.eventually_mem hopen
  have h2 : ∀ᶠ y in 𝓝 (0 : ℝ), |y| < 1 / 4 :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by simp)
  exact h2.and h1

private lemma Hc_eq_Phi {α p : ℝ} (hα : -1 < α) (hp0 : 0 < p) (hp : p < 1 / 2) :
    ∀ᶠ y in 𝓝 (0 : ℝ), (Hc α p y : ℂ) = Jc (nuOf α) (y : ℂ) +
      qC p (y : ℂ) * ∑' j : ℕ, (wC p (y : ℂ)) ^ j * Jc (nuOf α + j) (y : ℂ) := by
  have hν : 0 < nuOf α := by unfold nuOf; linarith
  filter_upwards [eventually_chord_small' hp0 hp] with y ⟨hy, hx⟩
  have hy' := abs_lt.1 hy
  have h1y : 0 < 1 - y := by linarith
  have hw : |-(xChord p y) * y / (1 - y)| < 1 := by
    rw [abs_div, abs_of_pos h1y, abs_mul, abs_neg, div_lt_one h1y]
    have := abs_nonneg (xChord p y)
    have := abs_nonneg y
    nlinarith
  have hK := K_bartky_eq_J_tsum (α := α) (by linarith) (qChord p y) (u := 1 - y)
    (w := -(xChord p y) * y / (1 - y)) h1y.le hw
  have hwC : wC p (y : ℂ) = -((xChord p y : ℝ) : ℂ) * (y : ℂ) / (1 - (y : ℂ)) := by
    unfold wC
    rw [xC_ofReal hp0 hp]
  unfold Hc
  rw [hK]
  push_cast
  rw [J_bartky_eq_Jc hν (by linarith) (by linarith), qC_ofReal hp0 hp, hwC]
  congr 2
  refine tsum_congr fun j => ?_
  have hμ : 0 < nuOf α + (j : ℝ) := by positivity
  rw [J_bartky_eq_Jc hμ (by linarith) (by linarith)]

/-- The Bartky integral along the chord at `u = 1 - y` is real analytic at `y = 0`. -/
private lemma analyticAt_Hc {α p : ℝ} (hα : -1 < α) (hp0 : 0 < p) (hp : p < 1 / 2) :
    AnalyticAt ℝ (Hc α p) 0 := by
  have hν : 0 < nuOf α := by unfold nuOf; linarith
  have hΦ : AnalyticAt ℂ (fun z : ℂ => Jc (nuOf α) z +
      qC p z * ∑' j : ℕ, (wC p z) ^ j * Jc (nuOf α + j) z) ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]
    exact (analyticOnNhd_Jc (nuOf α) 0 (by simp)).add
      ((analyticAt_qC p).mul (analyticAt_series hν p))
  refine (hΦ.re_ofReal).congr ?_
  filter_upwards [Hc_eq_Phi hα hp0 hp] with y hy
  have := congrArg Complex.re hy
  simpa using this.symm


private lemma analyticAt_one_sub_rpow (s : ℝ) : AnalyticAt ℝ (fun y : ℝ => (1 - y) ^ s) 0 := by
  have hc : AnalyticAt ℂ (fun z : ℂ => (1 - z) ^ (s : ℂ)) ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]
    exact (analyticAt_const.sub analyticAt_id).cpow analyticAt_const (by simp)
  refine hc.re_ofReal.congr ?_
  filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with y hy
  have hy' : (y : ℝ) < 1 := hy
  have h1y : (0 : ℝ) ≤ 1 - y := by linarith
  have := Complex.ofReal_cpow h1y s
  push_cast at this
  rw [← this, Complex.ofReal_re]

/-! ### Step D5: analyticity at second contact (non-integer `ν`) -/

/-- **`K_sing` is analytic at second contact.** -/
theorem analyticAt_K_sing {α p : ℝ} (hα : -1 < α) (hp0 : 0 < p) (hp : p < 1 / 2)
    (hνZ : ∀ k : ℤ, nuOf α ≠ k) : AnalyticAt ℝ (K_sing α p) 0 := by
  have hsν := sin_pi_ne_zero_of_ne_int hνZ
  have hH := analyticAt_Hc hα hp0 hp
  have hden : AnalyticAt ℝ (fun y : ℝ => (1 - y) ^ nuOf α * Real.sin (π * nuOf α)) 0 :=
    (analyticAt_one_sub_rpow _).mul analyticAt_const
  have e : K_sing α p = (fun y => -(Hc α p y)) / (fun y : ℝ =>
      (1 - y) ^ nuOf α * Real.sin (π * nuOf α)) := by
    funext y
    simp only [K_sing, Hc, Pi.div_apply]
  rw [e]
  exact hH.neg.div hden (by simpa using hsν)

/-- **Eq. (537)** on the limb side (`y > 0`); immediate from the definition. -/
theorem K_chord_eq_reg_add_sing (α p : ℝ) {y : ℝ} :
    K_chord α p y = K_reg α p y + y ^ nuOf α * K_sing α p y := by
  unfold K_reg
  ring

/-- **Interior formula** (`y < 0`): `Re K(y - i0) = K_reg(y) + cos(πν) |y|^ν K_sing(y)`. -/
theorem K_chord_eq_of_neg (α p : ℝ) {y : ℝ} (hy : y < 0) :
    K_chord α p y = K_reg α p y + Real.cos (π * nuOf α) * |y| ^ nuOf α * K_sing α p y := by
  have h1 : y ^ nuOf α = Real.cos (π * nuOf α) * |y| ^ nuOf α := by
    rw [Real.rpow_def_of_neg hy, Real.rpow_def_of_pos (abs_pos.2 hy.ne), Real.log_abs,
      mul_comm (nuOf α) π]
    ring
  unfold K_reg
  rw [h1]
  ring

/-! ### Step D6: complex boundary value for `y < 0` -/

/-- Complexified limb integral `∫_0^∞ bartkyIntegrandC α q u w β dβ` (real `β`, complex `u`). -/
def K_bartkyC (α q : ℝ) (u w : ℂ) : ℂ :=
  ∫ β in Set.Ioi (0 : ℝ), bartkyIntegrandC α q u w β

/-! ### D9 helpers -/

/-- The real prefactor of the Bartky integrand on the real axis. -/
private def rFac (α q w β : ℝ) : ℝ :=
  Real.cosh β ^ (-(α + 3)) * (1 + q * Real.cosh β ^ 2 / (Real.cosh β ^ 2 - w))

private lemma bartkyIntegrandC_real_axis (α q : ℝ) (u : ℂ) {w : ℝ} (hw : w < 1) (β : ℝ) :
    bartkyIntegrandC α q u w β =
      (rFac α q w β : ℂ) * (1 + u * (Real.sinh β : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) := by
  have hc : 0 < Real.cosh β := Real.cosh_pos β
  unfold bartkyIntegrandC rFac
  rw [← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  have ex1 : -((α : ℂ) + 3) = ((-(α + 3) : ℝ) : ℂ) := by push_cast; ring
  rw [ex1, ← Complex.ofReal_cpow hc.le]
  push_cast
  ring

/-- Zero of `1 + u sinh²`: `sinh β* = 1/√(-u)`. -/
private def betaStar (u : ℝ) : ℝ := Real.arsinh (1 / Real.sqrt (-u))

private lemma sinh_betaStar {u : ℝ} (hu : u < 0) : Real.sinh (betaStar u) = 1 / Real.sqrt (-u) := by
  unfold betaStar; exact Real.sinh_arsinh _

private lemma betaStar_pos {u : ℝ} (hu : u < 0) : 0 < betaStar u := by
  unfold betaStar
  exact Real.arsinh_pos_iff.2 (by have := Real.sqrt_pos.2 (neg_pos.2 hu); positivity)

/-- `1 + u sinh² β = (-u) sinh(β* + β) sinh(β* - β)`. -/
private lemma one_add_mul_sinh_sq_eq {u : ℝ} (hu : u < 0) (β : ℝ) :
    1 + u * Real.sinh β ^ 2 =
      (-u) * (Real.sinh (betaStar u + β) * Real.sinh (betaStar u - β)) := by
  have hs : Real.sinh (betaStar u) ^ 2 = 1 / (-u) := by
    rw [sinh_betaStar hu, div_pow, Real.sq_sqrt (neg_pos.2 hu).le]; simp
  have h : Real.sinh (betaStar u + β) * Real.sinh (betaStar u - β) =
      Real.sinh (betaStar u) ^ 2 - Real.sinh β ^ 2 := by
    rw [Real.sinh_add, Real.sinh_sub]
    have := Real.cosh_sq (betaStar u)
    have := Real.cosh_sq β
    nlinarith
  rw [h, hs]
  have : u ≠ 0 := hu.ne
  field_simp
  ring

private lemma abs_le_abs_sinh (x : ℝ) : |x| ≤ |Real.sinh x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.2 h)]
    exact Real.self_le_sinh_iff.2 h
  · rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.2 h), ← Real.sinh_neg]
    exact Real.self_le_sinh_iff.2 (by linarith)

/-- `|β - c|^{-1/2}` is integrable on bounded intervals. -/
private lemma integrableOn_abs_sub_rpow (c T : ℝ) (hc : 0 < c) (hT : c < T) :
    IntegrableOn (fun β : ℝ => |β - c| ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 T) := by
  have hr : (-1 : ℝ) < -(1 / 2) := by norm_num
  have h1 : IntervalIntegrable (fun x : ℝ => (c - x) ^ (-(1 / 2 : ℝ))) volume 0 c := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c) hr).comp_sub_left c
    simpa using this.symm
  have h2 : IntervalIntegrable (fun x : ℝ => (x - c) ^ (-(1 / 2 : ℝ))) volume c T := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T - c) hr).comp_sub_right c
    simpa using this
  have e1 : IntegrableOn (fun β : ℝ => |β - c| ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 c) := by
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc.le).1 h1).congr_fun ?_
      measurableSet_Ioc
    intro β hβ
    simp only
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hβ.2])]
  have e2 : IntegrableOn (fun β : ℝ => |β - c| ^ (-(1 / 2 : ℝ))) (Set.Ioc c T) := by
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1 h2).congr_fun ?_
      measurableSet_Ioc
    intro β hβ
    simp only
    rw [abs_of_nonneg (by linarith [hβ.1])]
  have := e1.union e2
  rwa [Set.Ioc_union_Ioc_eq_Ioc hc.le hT.le] at this

private lemma cosh_rpow_neg_le_one {s : ℝ} (hs : 0 ≤ s) (β : ℝ) : Real.cosh β ^ (-s) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (Real.one_le_cosh β) (by linarith)

private lemma abs_G_eq {u : ℝ} (hu : u < 0) {β : ℝ} (hβ : 0 ≤ β) :
    |1 + u * Real.sinh β ^ 2| =
      (-u) * (Real.sinh (betaStar u + β) * |Real.sinh (betaStar u - β)|) := by
  have hb := betaStar_pos hu
  rw [one_add_mul_sinh_sq_eq hu, abs_mul, abs_mul, abs_of_pos (neg_pos.2 hu),
    abs_of_nonneg (Real.sinh_nonneg_iff.2 (by linarith))]

/-- Lower bound `|G β| ≥ L |β - β*|` for `β ≥ 0`, `G = 1 + u sinh²`. -/
private lemma abs_G_ge {u : ℝ} (hu : u < 0) {β : ℝ} (hβ : 0 ≤ β) :
    (-u) * Real.sinh (betaStar u) * |β - betaStar u| ≤ |1 + u * Real.sinh β ^ 2| := by
  rw [abs_G_eq hu hβ]
  have hb := betaStar_pos hu
  have h1 : Real.sinh (betaStar u) ≤ Real.sinh (betaStar u + β) :=
    Real.sinh_le_sinh.2 (by linarith)
  have h2 : |β - betaStar u| ≤ |Real.sinh (betaStar u - β)| := by
    rw [abs_sub_comm]; exact abs_le_abs_sinh _
  have h3 : 0 ≤ Real.sinh (betaStar u) := Real.sinh_nonneg_iff.2 hb.le
  have h4 : 0 < -u := neg_pos.2 hu
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h4.le
  exact mul_le_mul h1 h2 (abs_nonneg _) (h3.trans h1)

private lemma abs_G_ge_far {u : ℝ} (hu : u < 0) {β : ℝ} (hβ : betaStar u + 1 ≤ β) :
    (-u) * Real.sinh (betaStar u) * Real.sinh 1 ≤ |1 + u * Real.sinh β ^ 2| := by
  have hb := betaStar_pos hu
  rw [abs_G_eq hu (by linarith)]
  have h1 : Real.sinh (betaStar u) ≤ Real.sinh (betaStar u + β) :=
    Real.sinh_le_sinh.2 (by linarith)
  have h2 : Real.sinh 1 ≤ |Real.sinh (betaStar u - β)| := by
    rw [← abs_neg, ← Real.sinh_neg, abs_of_nonneg (Real.sinh_nonneg_iff.2 (by linarith))]
    exact Real.sinh_le_sinh.2 (by linarith)
  have h3 : 0 ≤ Real.sinh (betaStar u) := Real.sinh_nonneg_iff.2 hb.le
  have h4 : 0 < -u := neg_pos.2 hu
  have h5 : 0 ≤ Real.sinh 1 := Real.sinh_nonneg_iff.2 (by norm_num)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h4.le
  exact mul_le_mul h1 h2 h5 (h3.trans h1)

/-- The integrable singularity of the truncated Bartky integrand. -/
private lemma integrableOn_cosh_mul_abs_G_rpow {s u : ℝ} (hs : 0 < s) (hu : u < 0) :
    IntegrableOn (fun β : ℝ => Real.cosh β ^ (-s) * |1 + u * Real.sinh β ^ 2| ^ (-(1 / 2 : ℝ)))
      (Set.Ioi 0) := by
  have hb := betaStar_pos hu
  set bs := betaStar u with hbs
  set L := (-u) * Real.sinh bs with hL
  have hLpos : 0 < L := by
    have : 0 < Real.sinh bs := Real.sinh_pos_iff.2 hb
    exact mul_pos (neg_pos.2 hu) this
  have hmeas : Measurable fun β : ℝ => Real.cosh β ^ (-s) * |1 + u * Real.sinh β ^ 2| ^ (-(1 / 2 : ℝ)) := by
    refine (Real.continuous_cosh.rpow_const fun _ => Or.inl (Real.cosh_pos _).ne').measurable.mul ?_
    exact (((continuous_const.add (continuous_const.mul (Real.continuous_sinh.pow 2))).abs).measurable).pow_const _
  have hsub : Set.Ioi (0 : ℝ) ⊆ Set.Ioc 0 (bs + 1) ∪ Set.Ioi (bs + 1) := by
    intro β hβ
    rcases le_or_gt β (bs + 1) with h | h
    · exact Or.inl ⟨hβ, h⟩
    · exact Or.inr h
  refine IntegrableOn.mono_set (IntegrableOn.union ?_ ?_) hsub
  · -- near the zero
    have hint := (integrableOn_abs_sub_rpow bs (bs + 1) hb (by linarith)).const_mul (L ^ (-(1 / 2 : ℝ)))
    refine Integrable.mono' hint hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun β hβ => ?_)
    have hβ0 : 0 ≤ β := hβ.1.le
    rw [Real.norm_of_nonneg (by positivity)]
    have hcs : Real.cosh β ^ (-s) ≤ 1 := cosh_rpow_neg_le_one hs.le β
    have hcs0 : 0 ≤ Real.cosh β ^ (-s) := (Real.rpow_pos_of_pos (Real.cosh_pos β) _).le
    by_cases hβb : β = bs
    · have hG0 : |1 + u * Real.sinh β ^ 2| = 0 := by
        rw [abs_G_eq hu hβ0, hβb, hbs, sub_self, Real.sinh_zero]; simp
      rw [hG0, Real.zero_rpow (by norm_num), mul_zero]
      positivity
    · have hpos : 0 < |β - bs| := abs_pos.2 (sub_ne_zero.2 hβb)
      have hge := abs_G_ge hu hβ0
      rw [← hbs, ← hL] at hge
      have hlow : 0 < L * |β - bs| := mul_pos hLpos hpos
      have h1 : |1 + u * Real.sinh β ^ 2| ^ (-(1 / 2 : ℝ)) ≤ (L * |β - bs|) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hlow hge (by norm_num)
      rw [Real.mul_rpow hLpos.le hpos.le] at h1
      calc Real.cosh β ^ (-s) * |1 + u * Real.sinh β ^ 2| ^ (-(1 / 2 : ℝ))
          ≤ 1 * (L ^ (-(1 / 2 : ℝ)) * |β - bs| ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul hcs h1 (Real.rpow_nonneg (abs_nonneg _) _) zero_le_one
        _ = _ := one_mul _
  · -- far region
    have hLs : 0 < L * Real.sinh 1 := mul_pos hLpos (Real.sinh_pos_iff.2 one_pos)
    refine Integrable.mono' ((integrableOn_cosh_rpow_neg hs).mono_set ?_ |>.const_mul
      ((L * Real.sinh 1) ^ (-(1 / 2 : ℝ)))) hmeas.aestronglyMeasurable ?_
    · intro β hβ
      exact lt_trans (by linarith : (0 : ℝ) < bs + 1) hβ
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun β hβ => ?_)
      have hβ' : bs + 1 ≤ β := le_of_lt hβ
      have hcs0 : 0 ≤ Real.cosh β ^ (-s) := (Real.rpow_pos_of_pos (Real.cosh_pos β) _).le
      rw [Real.norm_of_nonneg (by positivity)]
      have hge := abs_G_ge_far hu hβ'
      rw [← hbs, ← hL] at hge
      have h1 : |1 + u * Real.sinh β ^ 2| ^ (-(1 / 2 : ℝ)) ≤ (L * Real.sinh 1) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hLs hge (by norm_num)
      calc Real.cosh β ^ (-s) * |1 + u * Real.sinh β ^ 2| ^ (-(1 / 2 : ℝ))
          ≤ Real.cosh β ^ (-s) * (L * Real.sinh 1) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 hcs0
        _ = _ := mul_comm _ _

/-- Boundary values of `z^{-1/2}` for `z = G - i δ s`, `s > 0`, `δ → 0⁺`. -/
private lemma tendsto_re_cpow_neg_half {G s : ℝ} (hs : 0 < s) (hG : G ≠ 0) :
    Tendsto (fun δ : ℝ => (((G : ℂ) - (δ : ℂ) * (s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))).re)
      (𝓝[>] 0) (𝓝 (if 0 < G then G ^ (-(1 / 2 : ℝ)) else 0)) := by
  have hz : Tendsto (fun δ : ℝ => (G : ℂ) - (δ : ℂ) * (s : ℂ) * Complex.I) (𝓝[>] 0)
      (𝓝 (G : ℂ)) := by
    have hc : Continuous fun δ : ℝ => (G : ℂ) - (δ : ℂ) * (s : ℂ) * Complex.I := by fun_prop
    have := hc.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have him : ∀ᶠ δ : ℝ in 𝓝[>] 0, ((G : ℂ) - (δ : ℂ) * (s : ℂ) * Complex.I).im < 0 := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have : (0 : ℝ) < δ := hδ
    simp
    positivity
  by_cases hGp : 0 < G
  · simp only [hGp, ↓reduceIte]
    have hcont := (continuousAt_cpow_const (b := -(1 / 2 : ℂ))
      (Complex.ofReal_mem_slitPlane.2 hGp)).tendsto.comp hz
    have hre := (Complex.continuous_re.tendsto _).comp hcont
    have e : ((G : ℂ) ^ (-(1 / 2 : ℂ))).re = G ^ (-(1 / 2 : ℝ)) := by
      have := Complex.ofReal_cpow hGp.le (-(1 / 2 : ℝ))
      push_cast at this
      rw [← this, Complex.ofReal_re]
    rw [e] at hre
    exact hre
  · simp only [hGp, ↓reduceIte]
    have hGn : G < 0 := lt_of_le_of_ne (not_lt.1 hGp) hG
    have hz' : Tendsto (fun δ : ℝ => (G : ℂ) - (δ : ℂ) * (s : ℂ) * Complex.I) (𝓝[>] 0)
        (𝓝[{z : ℂ | z.im < 0}] (G : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hz, him⟩
    have hlog := (Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := (G : ℂ))
      (by simpa using hGn) (by simp)).comp hz'
    set c : ℂ := -(1 / 2 : ℂ) with hc
    set L0 : ℂ := ((Real.log ‖(G : ℂ)‖ : ℝ) : ℂ) - (π : ℂ) * Complex.I with hL0
    have hexp := (Complex.continuous_exp.tendsto (L0 * c)).comp (hlog.mul_const c)
    have hre := (Complex.continuous_re.tendsto _).comp hexp
    have hlim : (Complex.exp (L0 * c)).re = 0 := by
      rw [Complex.exp_re]
      have : (L0 * c).im = π / 2 := by
        simp [hL0, hc]
        ring
      rw [this, Real.cos_pi_div_two, mul_zero]
    rw [hlim] at hre
    refine hre.congr' ?_
    filter_upwards [him] with δ hδ
    have hne : ((G : ℂ) - (δ : ℂ) * (s : ℂ) * Complex.I) ≠ 0 := by
      intro h; rw [h] at hδ; simp at hδ
    simp only [Function.comp]
    rw [Complex.cpow_def_of_ne_zero hne]

private lemma rFac_continuous (α q : ℝ) {w : ℝ} (hw : w < 1) : Continuous (rFac α q w) := by
  unfold rFac
  refine (Real.continuous_cosh.rpow_const fun _ => Or.inl (Real.cosh_pos _).ne').mul ?_
  refine continuous_const.add (Continuous.div (continuous_const.mul (Real.continuous_cosh.pow 2))
    ((Real.continuous_cosh.pow 2).sub continuous_const) fun β => ?_)
  have := Real.one_le_cosh β
  exact (by nlinarith : (0 : ℝ) < Real.cosh β ^ 2 - w).ne'

private lemma abs_bracket_le (q : ℝ) {w : ℝ} (hw : w < 1) (β : ℝ) :
    |1 + q * Real.cosh β ^ 2 / (Real.cosh β ^ 2 - w)| ≤ 1 + |q| * (1 + 1 / (1 - w)) := by
  have h1 : 1 ≤ Real.cosh β ^ 2 := by nlinarith [Real.one_le_cosh β]
  have hw1 : 0 < 1 - w := by linarith
  have hden : 0 < Real.cosh β ^ 2 - w := by nlinarith [Real.one_le_cosh β]
  have hr : Real.cosh β ^ 2 / (Real.cosh β ^ 2 - w) ≤ 1 + 1 / (1 - w) := by
    rw [div_le_iff₀ hden]
    rcases le_or_gt w 0 with hw0 | hw0
    · have : 0 < 1 / (1 - w) := by positivity
      nlinarith
    · have h2 : 1 / (1 - w) * (1 - w) = 1 := by field_simp
      have hp : 0 < 1 / (1 - w) := by positivity
      nlinarith [mul_pos hp hw0, mul_nonneg hp.le (sub_nonneg.2 h1)]
  have hr0 : 0 ≤ Real.cosh β ^ 2 / (Real.cosh β ^ 2 - w) := by positivity
  calc |1 + q * Real.cosh β ^ 2 / (Real.cosh β ^ 2 - w)|
      ≤ |1| + |q * Real.cosh β ^ 2 / (Real.cosh β ^ 2 - w)| := abs_add_le _ _
    _ = 1 + |q| * (Real.cosh β ^ 2 / (Real.cosh β ^ 2 - w)) := by
        rw [abs_one, mul_div_assoc, abs_mul, abs_of_nonneg hr0]
    _ ≤ 1 + |q| * (1 + 1 / (1 - w)) := by
        gcongr

private lemma G_ne_zero {u : ℝ} (hu : u < 0) {β : ℝ} (hβ : 0 < β) (hne : β ≠ betaStar u) :
    1 + u * Real.sinh β ^ 2 ≠ 0 := by
  intro h
  have h2 := abs_G_eq hu hβ.le
  rw [h, abs_zero] at h2
  have hb := betaStar_pos hu
  have h3 : 0 < Real.sinh (betaStar u + β) := Real.sinh_pos_iff.2 (by linarith)
  have h4 : 0 < -u := neg_pos.2 hu
  have h5 : Real.sinh (betaStar u - β) ≠ 0 := by
    intro h6
    rw [Real.sinh_eq_zero] at h6
    exact hne (by linarith)
  have : 0 < (-u) * (Real.sinh (betaStar u + β) * |Real.sinh (betaStar u - β)|) :=
    mul_pos h4 (mul_pos h3 (abs_pos.2 h5))
  linarith

private lemma z_form (u : ℝ) (δ : ℝ) (β : ℝ) :
    (1 : ℂ) + ((u : ℂ) - (δ : ℂ) * Complex.I) * (Real.sinh β : ℂ) ^ 2 =
      ((1 + u * Real.sinh β ^ 2 : ℝ) : ℂ) - (δ : ℂ) * ((Real.sinh β ^ 2 : ℝ) : ℂ) * Complex.I := by
  push_cast; ring

/-- **D9.** For `u < 0` and `w < 1`, the real part of the boundary value from below is the
truncated integral `K_bartky α q u w` (beyond the branch point `sinh² β = -1/u` the integrand is
purely imaginary). -/
theorem tendsto_re_K_bartkyC_sub_I {α : ℝ} (hα : -3 < α) (q : ℝ) {u w : ℝ} (hu : u < 0)
    (hw : w < 1) :
    Tendsto (fun δ : ℝ => (K_bartkyC α q (u - δ * Complex.I) w).re) (𝓝[>] 0)
      (𝓝 (K_bartky α q u w)) := by
  have hs : 0 < α + 3 := by linarith
  set bs := betaStar u with hbs
  set M := 1 + |q| * (1 + 1 / (1 - w)) with hM
  have hM0 : 0 ≤ M := by positivity
  set bound : ℝ → ℝ := fun β => M * (Real.cosh β ^ (-(α + 3)) * |1 + u * Real.sinh β ^ 2| ^ (-(1 / 2 : ℝ)))
    with hbound
  have hbint : Integrable bound (volume.restrict (Set.Ioi 0)) :=
    (integrableOn_cosh_mul_abs_G_rpow hs hu).const_mul M
  have hne : ∀ᵐ β ∂(volume.restrict (Set.Ioi (0 : ℝ))), β ≠ bs := by
    refine ae_restrict_of_ae ?_
    filter_upwards [(Set.countable_singleton bs).ae_notMem volume] with β hβ
    simpa using hβ
  have hpos : ∀ᵐ β ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 < β :=
    ae_restrict_mem measurableSet_Ioi
  -- the complex integrand
  set f : ℝ → ℝ → ℂ := fun δ β => bartkyIntegrandC α q ((u : ℂ) - (δ : ℂ) * Complex.I) w β with hf
  have hfmeas : ∀ δ : ℝ, Measurable (f δ) := by
    intro δ
    have : f δ = fun β => (rFac α q w β : ℂ) * (1 + ((u : ℂ) - (δ : ℂ) * Complex.I) *
        (Real.sinh β : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) := by
      funext β; exact bartkyIntegrandC_real_axis α q _ hw β
    rw [this]
    refine (Complex.measurable_ofReal.comp (rFac_continuous α q hw).measurable).mul ?_
    refine Measurable.pow_const ?_ _
    refine measurable_const.add (Measurable.mul measurable_const ?_)
    exact (Complex.measurable_ofReal.comp Real.continuous_sinh.measurable).pow_const 2
  have hfnorm : ∀ δ : ℝ, 0 < δ → ∀ β : ℝ, 0 < β → β ≠ bs → ‖f δ β‖ ≤ bound β := by
    intro δ hδ β hβ hβb
    have hG := G_ne_zero hu hβ hβb
    have hGpos : 0 < |1 + u * Real.sinh β ^ 2| := abs_pos.2 hG
    simp only [hf]
    rw [bartkyIntegrandC_real_axis α q _ hw β, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    set z : ℂ := 1 + ((u : ℂ) - (δ : ℂ) * Complex.I) * (Real.sinh β : ℂ) ^ 2 with hz
    have hre : z.re = 1 + u * Real.sinh β ^ 2 := by
      rw [hz, z_form u δ β]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_im]
      ring
    have hzne : z ≠ 0 := by
      intro h
      apply hG
      rw [← hre, h]; simp
    have hnorm : ‖z ^ (-(1 / 2 : ℂ))‖ = ‖z‖ ^ (-(1 / 2 : ℝ)) := by
      rw [Complex.norm_cpow_of_ne_zero hzne]
      simp
    rw [hnorm]
    have hzG : |1 + u * Real.sinh β ^ 2| ≤ ‖z‖ := by
      rw [← hre]; exact Complex.abs_re_le_norm z
    have h1 : ‖z‖ ^ (-(1 / 2 : ℝ)) ≤ |1 + u * Real.sinh β ^ 2| ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hGpos hzG (by norm_num)
    have h2 : |rFac α q w β| ≤ M * Real.cosh β ^ (-(α + 3)) := by
      unfold rFac
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Real.cosh_pos β).le _)]
      calc Real.cosh β ^ (-(α + 3)) * |1 + q * Real.cosh β ^ 2 / (Real.cosh β ^ 2 - w)|
          ≤ Real.cosh β ^ (-(α + 3)) * M :=
            mul_le_mul_of_nonneg_left (abs_bracket_le q hw β)
              (Real.rpow_nonneg (Real.cosh_pos β).le _)
        _ = _ := mul_comm _ _
    calc |rFac α q w β| * ‖z‖ ^ (-(1 / 2 : ℝ))
        ≤ (M * Real.cosh β ^ (-(α + 3))) * |1 + u * Real.sinh β ^ 2| ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul h2 h1 (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
      _ = bound β := by simp only [hbound]; ring
  have hfint : ∀ δ : ℝ, 0 < δ → Integrable (f δ) (volume.restrict (Set.Ioi 0)) := by
    intro δ hδ
    refine Integrable.mono' hbint (hfmeas δ).aestronglyMeasurable ?_
    filter_upwards [hne, hpos] with β hβb hβ
    exact hfnorm δ hδ β hβ hβb
  have hlim : ∀ᵐ β ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Tendsto (fun δ : ℝ => (f δ β).re) (𝓝[>] 0) (𝓝 (bartkyIntegrand α q u w β)) := by
    filter_upwards [hne, hpos] with β hβb hβ
    have hG := G_ne_zero hu hβ hβb
    have hs2 : 0 < Real.sinh β ^ 2 := by
      have : Real.sinh β ≠ 0 := (Real.sinh_pos_iff.2 hβ).ne'
      positivity
    have h := tendsto_re_cpow_neg_half hs2 hG
    have h2 := h.const_mul (rFac α q w β)
    have hfeq : ∀ δ : ℝ, (f δ β).re = rFac α q w β * ((((1 + u * Real.sinh β ^ 2 : ℝ) : ℂ) -
        (δ : ℂ) * ((Real.sinh β ^ 2 : ℝ) : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))).re := by
      intro δ
      simp only [hf]
      rw [bartkyIntegrandC_real_axis α q _ hw β, z_form u δ β, Complex.re_ofReal_mul]
    have hlimeq : rFac α q w β *
        (if 0 < 1 + u * Real.sinh β ^ 2 then (1 + u * Real.sinh β ^ 2) ^ (-(1 / 2 : ℝ)) else 0) =
        bartkyIntegrand α q u w β := by
      unfold bartkyIntegrand rFac
      split_ifs with hp
      · rw [Real.sqrt_eq_rpow, Real.rpow_neg hp.le]
        field_simp
      · have : Real.sqrt (1 + u * Real.sinh β ^ 2) = 0 :=
          Real.sqrt_eq_zero_of_nonpos (not_lt.1 hp)
        rw [this]; simp
    simp_rw [hfeq]
    rw [← hlimeq]
    exact h2
  have hmain : Tendsto (fun δ : ℝ => ∫ β in Set.Ioi (0 : ℝ), (f δ β).re) (𝓝[>] 0)
      (𝓝 (∫ β in Set.Ioi (0 : ℝ), bartkyIntegrand α q u w β)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbint hlim
    · exact Filter.Eventually.of_forall fun δ => (Complex.measurable_re.comp (hfmeas δ)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      filter_upwards [hne, hpos] with β hβb hβ
      exact (Complex.abs_re_le_norm _).trans (hfnorm δ hδ β hβ hβb)
  rw [K_bartky_eq_integral_bartkyIntegrand]
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have : (0 : ℝ) < δ := hδ
  unfold K_bartkyC
  have h := integral_re (hfint δ this)
  simp only [RCLike.re_to_complex] at h
  exact h

/-! ### Step D8: interior boundary values and analyticity of `K_reg`

For `-1 < y < 0` the truncated integral `J_μ(y)` is `Re J_μ(y - i0)` (D9), and
`z ↦ J_μ(z)` is holomorphic on the slit plane, so by the identity theorem it equals the
analytic continuation `regPart μ z + z^μ singPart μ z` of D3a on the slit unit disk. Taking
boundary values gives `J_μ(y) = Re regPart μ y + y^μ Re singPart μ y` on `(-1, 1)` (Mathlib's
`y^μ = |y|^μ cos πμ` for `y < 0`; at `y = 0` by continuity from the right). Summing over `j`
gives `K_reg = Re G` on a full neighbourhood of `0`, with `G` analytic. -/

/-- Integrability of the base integrand for every real `u` (for `u < 0` the truncated
integrand has an integrable `|β - β*|^{-1/2}` singularity). -/
private lemma integrableOn_J_integrand {s u : ℝ} (hs : 0 < s) :
    IntegrableOn (fun β : ℝ => Real.cosh β ^ (-s) / Real.sqrt (1 + u * Real.sinh β ^ 2))
      (Set.Ioi 0) := by
  rcases le_or_gt 0 u with hu | hu
  · exact integrableOn_J_integrand_of_nonneg hs hu
  have hnn : ∀ β : ℝ, 0 ≤ Real.cosh β ^ (-s) / Real.sqrt (1 + u * Real.sinh β ^ 2) :=
    fun β => div_nonneg (Real.rpow_nonneg (Real.cosh_pos β).le _) (Real.sqrt_nonneg _)
  refine Integrable.mono' (integrableOn_cosh_mul_abs_G_rpow hs hu)
    (measurable_J_integrand s u).aestronglyMeasurable (ae_of_all _ fun β => ?_)
  rw [Real.norm_of_nonneg (hnn β)]
  have hc := Real.rpow_nonneg (Real.cosh_pos β).le (-s)
  rcases lt_or_ge 0 (1 + u * Real.sinh β ^ 2) with hG | hG
  · rw [abs_of_pos hG, Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hG.le]
  · rw [Real.sqrt_eq_zero_of_nonpos hG, div_zero]
    exact mul_nonneg hc (Real.rpow_nonneg (abs_nonneg _) _)

/-- **D2a** with a `HasSum`, for every real `u` (for `u < 0` the truncated integral). -/
private lemma K_bartky_hasSum_J {α : ℝ} (hα : -3 < α) (q : ℝ) (u : ℝ) {w : ℝ} (hw : |w| < 1) :
    ∃ S : ℝ, HasSum (fun j : ℕ => w ^ j * J_bartky (nuOf α + j) u) S ∧
      K_bartky α q u w = J_bartky (nuOf α) u + q * S :=
  K_bartky_hasSum_J_of_int (α := α) q u hw (integrableOn_J_integrand (by linarith))

/-- `J_μ` is continuous from the right at `u = 0` (dominated convergence). -/
private lemma tendsto_J_bartky_zero {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun u : ℝ => J_bartky μ u) (𝓝[>] 0) (𝓝 (J_bartky μ 0)) := by
  have hs : 0 < 2 * μ - 3 + 3 := by linarith
  have e : ∀ u : ℝ, J_bartky μ u = ∫ β in Set.Ioi (0 : ℝ),
      Real.cosh β ^ (-(2 * μ - 3 + 3)) / Real.sqrt (1 + u * Real.sinh β ^ 2) := by
    intro u
    unfold J_bartky K_bartky
    refine setIntegral_congr_fun measurableSet_Ioi (fun β _ => ?_)
    simp
  simp_rw [e]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun β => Real.cosh β ^ (-(2 * μ - 3 + 3))) ?_ ?_ (integrableOn_cosh_rpow_neg hs) ?_
  · exact Eventually.of_forall fun u => (measurable_J_integrand _ u).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with u hu
    refine ae_of_all _ fun β => ?_
    have hu' : (0 : ℝ) < u := hu
    have hnn : 0 ≤ Real.cosh β ^ (-(2 * μ - 3 + 3)) / Real.sqrt (1 + u * Real.sinh β ^ 2) :=
      div_nonneg (Real.rpow_nonneg (Real.cosh_pos β).le _) (Real.sqrt_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    have h0 : 0 ≤ u * Real.sinh β ^ 2 := mul_nonneg hu'.le (sq_nonneg _)
    have h1 : 1 ≤ Real.sqrt (1 + u * Real.sinh β ^ 2) := by
      have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + u * Real.sinh β ^ 2 by linarith)
      rwa [Real.sqrt_one] at h
    exact div_le_self (Real.rpow_nonneg (Real.cosh_pos β).le _) h1
  · refine ae_of_all _ fun β => ?_
    have hc : ContinuousAt (fun u : ℝ =>
        Real.cosh β ^ (-(2 * μ - 3 + 3)) / Real.sqrt (1 + u * Real.sinh β ^ 2)) 0 :=
      continuousAt_const.div ((continuous_const.add
        (continuous_id.mul continuous_const)).sqrt.continuousAt) (by simp)
    exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- `J_μ` with complex `u` (`K_bartkyC` at `q = 0`, `w = 0`). -/
private def JbC (μ : ℝ) (z : ℂ) : ℂ := K_bartkyC (2 * μ - 3) 0 z ((0 : ℝ) : ℂ)

private lemma JC_eq (μ : ℝ) (z : ℂ) : JbC μ z = ∫ β in Set.Ioi (0 : ℝ),
    ((Real.cosh β ^ (-(2 * μ)) : ℝ) : ℂ) * (1 + z * (Real.sinh β : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) := by
  unfold JbC K_bartkyC
  refine integral_congr_ae (ae_of_all _ fun β => ?_)
  simp only
  rw [bartkyIntegrandC_real_axis _ _ _ (by norm_num : (0 : ℝ) < 1)]
  congr 2
  unfold rFac
  simp only [zero_mul, zero_div, add_zero, mul_one]
  congr 1
  ring

private lemma abs_im_le_norm_mul (z : ℂ) (s : ℝ) : |z.im| ≤ ‖z‖ * ‖1 + z * s‖ := by
  have h : ((starRingEnd ℂ) z * (1 + z * s)).im = -z.im := by
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  calc |z.im| = |((starRingEnd ℂ) z * (1 + z * s)).im| := by rw [h, abs_neg]
    _ ≤ ‖(starRingEnd ℂ) z * (1 + z * s)‖ := Complex.abs_im_le_norm _
    _ = ‖z‖ * ‖1 + z * s‖ := by rw [norm_mul, Complex.norm_conj]

/-- Uniform lower bound for `‖1 + z s‖`, `s ≥ 0`, near a point of the slit plane. -/
private lemma exists_ball_slitPlane {z₀ : ℂ} (hz₀ : z₀ ∈ Complex.slitPlane) :
    ∃ ε > 0, ∃ κ > 0, ∀ z ∈ Metric.ball z₀ ε, ∀ s : ℝ, 0 ≤ s →
      κ ≤ ‖1 + z * s‖ ∧ 1 + z * s ∈ Complex.slitPlane := by
  rcases Complex.mem_slitPlane_iff.1 hz₀ with h | h
  · refine ⟨z₀.re / 2, by linarith, 1, one_pos, fun z hz s hs => ?_⟩
    have h1 : |z.re - z₀.re| < z₀.re / 2 := by
      have := Complex.abs_re_le_norm (z - z₀)
      rw [Metric.mem_ball, dist_eq_norm] at hz
      simp only [Complex.sub_re] at this
      linarith
    have hre : 0 < z.re := by linarith [(abs_lt.1 h1).1]
    have hw : (1 + z * s).re = 1 + z.re * s := by simp
    have h2 : 1 ≤ (1 + z * s).re := by rw [hw]; nlinarith
    exact ⟨h2.trans (Complex.re_le_norm _), Complex.mem_slitPlane_iff.2 (Or.inl (by linarith))⟩
  · set a := |z₀.im| with ha
    have ha0 : 0 < a := abs_pos.2 h
    refine ⟨a / 2, by linarith, (a / 2) / (‖z₀‖ + a / 2), by positivity, fun z hz s hs => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 : |z.im - z₀.im| < a / 2 := by
      have := Complex.abs_im_le_norm (z - z₀)
      simp only [Complex.sub_im] at this
      linarith
    have him : a / 2 < |z.im| := by
      have := abs_sub_abs_le_abs_sub z₀.im z.im
      rw [abs_sub_comm] at this
      linarith
    have hzn : ‖z‖ < ‖z₀‖ + a / 2 := by
      have := norm_sub_norm_le z z₀
      linarith
    have hb := abs_im_le_norm_mul z s
    refine ⟨?_, ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      have h0 : 0 ≤ ‖1 + z * s‖ := norm_nonneg _
      nlinarith
    · rcases hs.eq_or_lt with hs0 | hs0
      · rw [← hs0]; simp
      · refine Complex.mem_slitPlane_iff.2 (Or.inr ?_)
        have : (1 + z * s).im = z.im * s := by simp
        rw [this]
        have : z.im ≠ 0 := by
          intro h0; rw [h0, abs_zero] at him; linarith
        exact mul_ne_zero this hs0.ne'

private lemma norm_cpow_real_exp {w : ℂ} (hw : w ≠ 0) (r : ℝ) : ‖w ^ (r : ℂ)‖ = ‖w‖ ^ r := by
  rw [Complex.norm_cpow_of_ne_zero hw]
  simp

private lemma cosh_rpow_mul_sq (μ β : ℝ) :
    Real.cosh β ^ (-(2 * μ)) * Real.cosh β ^ 2 = Real.cosh β ^ (-(2 * μ - 2)) := by
  have hc := Real.cosh_pos β
  rw [← Real.rpow_natCast, ← Real.rpow_add hc]
  congr 1
  push_cast
  ring

/-- `J_μ(z)` is holomorphic on the slit plane for `μ > 1`. -/
private lemma differentiableAt_JC {μ : ℝ} (hμ : 1 < μ) {z₀ : ℂ} (hz₀ : z₀ ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (JbC μ) z₀ := by
  obtain ⟨ε, hε, κ, hκ, hball⟩ := exists_ball_slitPlane hz₀
  set c : ℝ → ℝ := fun β => Real.cosh β ^ (-(2 * μ)) with hc
  have hcnn : ∀ β, 0 ≤ c β := fun β => Real.rpow_nonneg (Real.cosh_pos β).le _
  have hcm : Measurable c :=
    (Real.continuous_cosh.rpow_const fun _ => Or.inl (Real.cosh_pos _).ne').measurable
  have hsm : Measurable fun β : ℝ => (Real.sinh β : ℂ) ^ 2 :=
    (Complex.measurable_ofReal.comp Real.continuous_sinh.measurable).pow_const 2
  set F : ℂ → ℝ → ℂ := fun z β =>
    (c β : ℂ) * (1 + z * (Real.sinh β : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) with hF
  set F' : ℂ → ℝ → ℂ := fun z β =>
    (c β : ℂ) * (-(1 / 2 : ℂ) * (1 + z * (Real.sinh β : ℂ) ^ 2) ^ (-(1 / 2 : ℂ) - 1) *
      (0 + 1 * (Real.sinh β : ℂ) ^ 2)) with hF'
  have hFm : ∀ z, Measurable (F z) := fun z =>
    (Complex.measurable_ofReal.comp hcm).mul
      ((measurable_const.add (measurable_const.mul hsm)).pow_const _)
  have hF'm : ∀ z, Measurable (F' z) := fun z =>
    (Complex.measurable_ofReal.comp hcm).mul ((measurable_const.mul
      ((measurable_const.add (measurable_const.mul hsm)).pow_const _)).mul
        (measurable_const.add (measurable_const.mul hsm)))
  have hsq : ∀ β : ℝ, (Real.sinh β : ℂ) ^ 2 = ((Real.sinh β ^ 2 : ℝ) : ℂ) := fun β => by
    push_cast; rfl
  have hne : ∀ z ∈ Metric.ball z₀ ε, ∀ β : ℝ, 1 + z * (Real.sinh β : ℂ) ^ 2 ≠ 0 := by
    intro z hz β h0
    have := (hball z hz _ (sq_nonneg (Real.sinh β))).1
    rw [← hsq, h0, norm_zero] at this
    linarith
  have hlow : ∀ z ∈ Metric.ball z₀ ε, ∀ β : ℝ, κ ≤ ‖1 + z * (Real.sinh β : ℂ) ^ 2‖ := by
    intro z hz β
    have := (hball z hz _ (sq_nonneg (Real.sinh β))).1
    rwa [← hsq] at this
  have hint0 : IntegrableOn (fun β : ℝ => c β) (Set.Ioi 0) :=
    integrableOn_cosh_rpow_neg (by linarith)
  have hint2 : IntegrableOn (fun β : ℝ => Real.cosh β ^ (-(2 * μ - 2))) (Set.Ioi 0) :=
    integrableOn_cosh_rpow_neg (by linarith)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi (0 : ℝ))) (F := F) (x₀ := z₀)
    (bound := fun β => 1 / 2 * κ ^ (-(3 / 2 : ℝ)) * Real.cosh β ^ (-(2 * μ - 2)))
    (Metric.ball_mem_nhds z₀ hε) (Eventually.of_forall fun z => (hFm z).aestronglyMeasurable)
    ?_ (F' := F') (hF'm z₀).aestronglyMeasurable ?_ (hint2.const_mul _) ?_
  · have e : JbC μ = fun z => ∫ β in Set.Ioi (0 : ℝ), F z β := by
      funext z; rw [JC_eq]
    rw [e]
    exact key.2.differentiableAt
  · refine Integrable.mono' (hint0.const_mul (κ ^ (-(1 / 2 : ℝ))))
      (hFm z₀).aestronglyMeasurable (ae_of_all _ fun β => ?_)
    have hz := Metric.mem_ball_self (x := z₀) hε
    simp only [hF]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcnn β),
      show (-(1 / 2 : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_real_exp (hne z₀ hz β), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hκ (hlow z₀ hz β) (by norm_num)) (hcnn β)
  · refine ae_of_all _ fun β z hz => ?_
    simp only [hF']
    rw [show (-(1 / 2 : ℂ) - 1) = ((-(3 / 2)) : ℝ) by push_cast; ring]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcnn β),
      norm_cpow_real_exp (hne z hz β), zero_add, one_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, norm_neg]
    have h1 : ‖1 + z * (Real.sinh β : ℂ) ^ 2‖ ^ (-(3 / 2) : ℝ) ≤ κ ^ (-(3 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hκ (hlow z hz β) (by norm_num)
    have h2 : Real.sinh β ^ 2 ≤ Real.cosh β ^ 2 := by
      rw [Real.cosh_sq]; linarith
    have h3 := cosh_rpow_mul_sq μ β
    have hk : 0 ≤ κ ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg hκ.le _
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    rw [hhalf]
    have hcn := hcnn β
    calc c β * (1 / 2 * ‖1 + z * (Real.sinh β : ℂ) ^ 2‖ ^ (-(3 / 2) : ℝ) * Real.sinh β ^ 2)
        ≤ c β * (1 / 2 * κ ^ (-(3 / 2) : ℝ) * Real.cosh β ^ 2) := by
          gcongr
      _ = 1 / 2 * κ ^ (-(3 / 2) : ℝ) * (Real.cosh β ^ (-(2 * μ)) * Real.cosh β ^ 2) := by
          simp only [hc]; ring
      _ = _ := by rw [h3]
  · refine ae_of_all _ fun β z hz => ?_
    have hd : HasDerivAt (fun z : ℂ => 1 + z * (Real.sinh β : ℂ) ^ 2)
        (0 + 1 * (Real.sinh β : ℂ) ^ 2) z :=
      (hasDerivAt_const z (1 : ℂ)).add ((hasDerivAt_id z).mul_const _)
    have hs := (hball z hz _ (sq_nonneg (Real.sinh β))).2
    rw [← hsq] at hs
    exact (hd.cpow_const hs).const_mul (c β : ℂ)

private lemma isPreconnected_ball_slitPlane :
    IsPreconnected (Metric.ball (0 : ℂ) 1 ∩ Complex.slitPlane) := by
  have hm : ((1 / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have h1 : StarConvex ℝ ((1 / 2 : ℝ) : ℂ) (Metric.ball (0 : ℂ) 1) :=
    (convex_ball 0 1).starConvex hm
  have h2 := Complex.starConvex_ofReal_slitPlane (x := 1 / 2) (by norm_num)
  have h3 : ((1 / 2 : ℝ) : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.2 (by norm_num)
  exact ((h1.inter h2).isPathConnected ⟨hm, h3⟩).isConnected.isPreconnected

private lemma JC_ofReal {μ : ℝ} {y : ℝ} (hy : 0 ≤ y) : JbC μ (y : ℂ) = (J_bartky μ y : ℂ) := by
  rw [JC_eq]
  have e : ∀ β : ℝ, ((Real.cosh β ^ (-(2 * μ)) : ℝ) : ℂ) *
      (1 + (y : ℂ) * (Real.sinh β : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) =
      ((Real.cosh β ^ (-(2 * μ - 3 + 3)) / Real.sqrt (1 + y * Real.sinh β ^ 2) *
        (1 + 0 * Real.cosh β ^ 2 / (Real.cosh β ^ 2 - 0)) : ℝ) : ℂ) := by
    intro β
    have hG : 0 ≤ 1 + y * Real.sinh β ^ 2 := by positivity
    have h : (((1 + y * Real.sinh β ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
        (1 + (y : ℂ) * (Real.sinh β : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) := by
      rw [Complex.ofReal_cpow hG]
      congr 1
      · simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow]
      · simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
          Complex.ofReal_ofNat]
    rw [← h, ← Complex.ofReal_mul]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hG, show -(2 * μ - 3 + 3) = -(2 * μ) by ring]
    simp [div_eq_mul_inv]
  simp_rw [e]
  rw [integral_complex_ofReal]
  rfl

/-- **Boundary values.** If `F` is analytic on the slit unit disk and equals `J_μ` on `(0, 1)`,
then for `-1 < y₀ < 0` the truncated integral `J_μ(y₀)` is `Re F(y₀ - i0)`. -/
private lemma J_bartky_eq_re_lim {μ : ℝ} (hμ : 1 < μ) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1 ∩ Complex.slitPlane))
    (hFJ : ∀ y : ℝ, 0 < y → y < 1 → (J_bartky μ y : ℂ) = F y) {y₀ : ℝ} (hy1 : -1 < y₀)
    (hy0 : y₀ < 0) {L : ℂ}
    (hL : Tendsto (fun δ : ℝ => F ((y₀ : ℂ) - (δ : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 L)) :
    J_bartky μ y₀ = L.re := by
  set U := Metric.ball (0 : ℂ) 1 ∩ Complex.slitPlane with hU
  have hJC : AnalyticOnNhd ℂ (JbC μ) U := by
    have hd : DifferentiableOn ℂ (JbC μ) Complex.slitPlane := fun z hz =>
      (differentiableAt_JC hμ hz).differentiableWithinAt
    exact (hd.analyticOnNhd Complex.isOpen_slitPlane).mono inter_subset_right
  have hz₀ : ((1 / 2 : ℝ) : ℂ) ∈ U := by
    refine ⟨?_, Complex.ofReal_mem_slitPlane.2 (by norm_num)⟩
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hfreq : ∃ᶠ z in 𝓝[≠] ((1 / 2 : ℝ) : ℂ), JbC μ z = F z := by
    have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (1 / 2 : ℝ)) (𝓝[≠] ((1 / 2 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto _).mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact fun h => ht (Complex.ofReal_injective h)
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num))] with t ht
    rw [JC_ofReal ht.1.le, hFJ t ht.1 ht.2]
  have heq := hJC.eqOn_of_preconnected_of_frequently_eq hF isPreconnected_ball_slitPlane hz₀ hfreq
  have hD9 := tendsto_re_K_bartkyC_sub_I (α := 2 * μ - 3) (by linarith) 0 (u := y₀) (w := 0) hy0
    (by norm_num)
  have hR : Tendsto (fun δ : ℝ => (F ((y₀ : ℂ) - (δ : ℂ) * Complex.I)).re) (𝓝[>] 0)
      (𝓝 L.re) := (Complex.continuous_re.tendsto L).comp hL
  refine tendsto_nhds_unique hD9 (hR.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 + y₀ by linarith)] with δ hδ
  have hmem : (y₀ : ℂ) - (δ : ℂ) * Complex.I ∈ U := by
    refine ⟨?_, Complex.mem_slitPlane_iff.2 (Or.inr (by simpa using hδ.1.ne'))⟩
    rw [mem_ball_zero_iff]
    calc ‖(y₀ : ℂ) - (δ : ℂ) * Complex.I‖ ≤ ‖(y₀ : ℂ)‖ + ‖(δ : ℂ) * Complex.I‖ := norm_sub_le _ _
      _ = -y₀ + δ := by
          rw [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_neg hy0, abs_of_pos hδ.1, mul_one]
      _ < 1 := by linarith [hδ.2]
  have := heq hmem
  simp only [JbC] at this
  rw [← this]

private lemma analyticOnNhd_regPart (μ : ℝ) : AnalyticOnNhd ℂ (regPart μ) (Metric.ball 0 1) := by
  unfold regPart
  exact analyticOnNhd_const.mul (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ _ _ _)

private lemma analyticOnNhd_singPart (μ : ℝ) : AnalyticOnNhd ℂ (singPart μ) (Metric.ball 0 1) := by
  unfold singPart
  exact analyticOnNhd_const.mul (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ _ _ _)

private lemma continuousAt_re_comp {f : ℂ → ℂ} {y : ℝ} (hf : ContinuousAt f (y : ℂ)) :
    ContinuousAt (fun t : ℝ => (f t).re) y :=
  Complex.continuous_re.continuousAt.comp
    (hf.comp Complex.continuous_ofReal.continuousAt)

private lemma tendsto_sub_I (y : ℝ) :
    Tendsto (fun δ : ℝ => (y : ℂ) - (δ : ℂ) * Complex.I) (𝓝[>] 0)
      (𝓝[{z : ℂ | z.im < 0}] (y : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hc : Continuous fun δ : ℝ => (y : ℂ) - (δ : ℂ) * Complex.I := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    show ((y : ℂ) - (δ : ℂ) * Complex.I).im < 0
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_zero, zero_sub, mul_one, add_zero]
    have : (0 : ℝ) < δ := hδ
    linarith

private lemma tendsto_log_sub_I {y : ℝ} (hy : y < 0) :
    Tendsto (fun δ : ℝ => Complex.log ((y : ℂ) - (δ : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝 ((Real.log |y| : ℂ) - π * Complex.I)) := by
  have h := (Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := (y : ℂ))
    (by simpa using hy) (by simp)).comp (tendsto_sub_I y)
  rwa [Complex.norm_real, Real.norm_eq_abs] at h

private lemma eventually_sub_I_ne_zero (y : ℝ) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), (y : ℂ) - (δ : ℂ) * Complex.I ≠ 0 := by
  filter_upwards [self_mem_nhdsWithin] with δ hδ h
  have := congrArg Complex.im h
  exact (ne_of_gt (show (0 : ℝ) < δ from hδ)) (by simpa using this)

/-- **D3a on `(-1, 1)`**, real form: `J_μ(y) = Re regPart + y^μ Re singPart` (Mathlib `y^μ`). -/
private lemma J_bartky_eq_parts {μ : ℝ} (hμ : 1 < μ) (hμZ : ∀ k : ℤ, μ ≠ k) {y : ℝ} (hy1 : -1 < y)
    (hy : y < 1) :
    J_bartky μ y = (regPart μ y).re + y ^ μ * (singPart μ y).re := by
  have hμ0 : 0 < μ := by linarith
  have hpos : ∀ t : ℝ, 0 < t → t < 1 →
      J_bartky μ t = (regPart μ t).re + t ^ μ * (singPart μ t).re := by
    intro t ht0 ht1
    have h2 := congrArg Complex.re (J_bartky_connection hμ0 hμZ ht0 ht1)
    rwa [Complex.ofReal_re, Complex.add_re, ← Complex.ofReal_cpow ht0.le,
      Complex.re_ofReal_mul] at h2
  rcases lt_trichotomy y 0 with hneg | hzero | hpos'
  · -- interior: boundary values from below
    set F : ℂ → ℂ := fun z => regPart μ z + z ^ (μ : ℂ) * singPart μ z with hF
    have hFa : AnalyticOnNhd ℂ F (Metric.ball 0 1 ∩ Complex.slitPlane) := by
      intro z hz
      exact (analyticOnNhd_regPart μ z hz.1).add
        ((analyticAt_id.cpow analyticAt_const hz.2).mul (analyticOnNhd_singPart μ z hz.1))
    have hyb : (y : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 ⟨hy1, hy⟩
    have hcp : Tendsto (fun δ : ℝ => ((y : ℂ) - (δ : ℂ) * Complex.I) ^ (μ : ℂ)) (𝓝[>] 0)
        (𝓝 (Complex.exp (((Real.log |y| : ℂ) - π * Complex.I) * μ))) := by
      have h := (Complex.continuous_exp.tendsto _).comp
        ((tendsto_log_sub_I hneg).mul_const (μ : ℂ))
      refine h.congr' ?_
      filter_upwards [eventually_sub_I_ne_zero y] with δ hδ
      rw [Complex.cpow_def_of_ne_zero hδ]
      rfl
    have hz := (tendsto_sub_I y).mono_right nhdsWithin_le_nhds
    have hL := ((analyticOnNhd_regPart μ _ hyb).continuousAt.tendsto.comp hz).add
      (hcp.mul ((analyticOnNhd_singPart μ _ hyb).continuousAt.tendsto.comp hz))
    have hJ := J_bartky_eq_re_lim hμ hFa (fun t ht0 ht1 => by
      rw [J_bartky_connection hμ0 hμZ ht0 ht1]) hy1 hneg hL
    have him : (singPart μ y).im = 0 := by
      rw [singPart_eq_J_bartky' hμ0 hμZ hy1 hy, Complex.ofReal_im]
    have hXre : (((Real.log |y| : ℂ) - π * Complex.I) * (μ : ℂ)).re = Real.log |y| * μ := by
      simp
    have hXim : (((Real.log |y| : ℂ) - π * Complex.I) * (μ : ℂ)).im = -(π * μ) := by
      simp
    have hyp : y ^ μ = Real.exp (Real.log |y| * μ) * Real.cos (π * μ) := by
      rw [Real.rpow_def_of_neg hneg, Real.log_abs, mul_comm μ π]
    rw [hJ, Complex.add_re, Complex.mul_re, him, mul_zero, sub_zero, Complex.exp_re, hXre, hXim,
      Real.cos_neg, hyp]
  · -- second contact: right limit
    subst hzero
    set h : ℝ → ℝ := fun t => (regPart μ t).re + t ^ μ * (singPart μ t).re with hh
    have hc : ContinuousAt h 0 := by
      have h0 : ((0 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
      exact (continuousAt_re_comp (analyticOnNhd_regPart μ _ h0).continuousAt).add
        ((Real.continuousAt_rpow_const 0 μ (Or.inr hμ0.le)).mul
          (continuousAt_re_comp (analyticOnNhd_singPart μ _ h0).continuousAt))
    refine tendsto_nhds_unique (tendsto_J_bartky_zero hμ0)
      ((hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact (hpos t ht.1 ht.2).symm
  · exact hpos y hpos' hy

private lemma analyticAt_xC_series {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) {f : ℕ → ℂ → ℂ}
    (hf : ∀ j, AnalyticOnNhd ℂ (f j) (Metric.ball 0 1)) {C : ℝ}
    (hC : ∀ j z, ‖z‖ ≤ 1 / 4 → ‖f j z‖ ≤ C) :
    AnalyticAt ℂ (fun z => ∑' j : ℕ, (xC p z) ^ j * f j z) 0 := by
  have hx := analyticAt_xC p
  have hx0 : ‖xC p 0‖ < 1 := by
    have := xC_ofReal hp0 hp 0
    rw [Complex.ofReal_zero] at this
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    have h1 := xChord_zero_lt_one hp0 hp
    have h2 : 0 < xChord p 0 := by rw [xChord_zero]; nlinarith
    constructor <;> linarith
  set ρ := (‖xC p 0‖ + 1) / 2 with hρ
  have hρ1 : ρ < 1 := by linarith
  have hρ0 : 0 ≤ ρ := by positivity
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ (xC p) z ∧ ‖xC p z‖ < ρ :=
    hx.eventually_analyticAt.and
      ((hx.continuousAt.norm).eventually_lt continuousAt_const (by linarith))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set r' := min r (1 / 4) with hr'
  have hr'0 : 0 < r' := lt_min hr (by norm_num)
  have hdiff : DifferentiableOn ℂ (fun z => ∑' j : ℕ, (xC p z) ^ j * f j z)
      (Metric.ball 0 r') := by
    refine Complex.differentiableOn_tsum_of_summable_norm (u := fun j : ℕ => |C| * ρ ^ j)
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_left _) ?_ Metric.isOpen_ball ?_
    · intro j
      refine DifferentiableOn.mul ?_ ?_
      · intro z hz
        exact ((hball z (Metric.ball_subset_ball (min_le_left _ _) hz)).1.differentiableAt.pow
          j).differentiableWithinAt
      · refine ((hf j).differentiableOn).mono ?_
        intro z hz
        have : ‖z‖ < 1 / 4 := lt_of_lt_of_le (mem_ball_zero_iff.1 hz) (min_le_right _ _)
        rw [mem_ball_zero_iff]; linarith
    · intro j z hz
      have hz4 : ‖z‖ < 1 / 4 := lt_of_lt_of_le (mem_ball_zero_iff.1 hz) (min_le_right _ _)
      have hwz := (hball z (Metric.ball_subset_ball (min_le_left _ _) hz)).2
      rw [norm_mul, norm_pow]
      calc ‖xC p z‖ ^ j * ‖f j z‖ ≤ ρ ^ j * |C| :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hwz.le j)
              ((hC j z hz4.le).trans (le_abs_self _)) (norm_nonneg _) (by positivity)
        _ = |C| * ρ ^ j := mul_comm _ _
  exact hdiff.analyticAt (Metric.ball_mem_nhds _ hr'0)

private lemma re_tsum_series {f : ℕ → ℂ → ℂ} {C : ℝ} (hC : ∀ j z, ‖z‖ ≤ 1 / 4 → ‖f j z‖ ≤ C)
    {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1 / 4) :
    (∑' j : ℕ, (x : ℂ) ^ j * f j y).re = ∑' j : ℕ, x ^ j * (f j y).re := by
  have hyn : ‖(y : ℂ)‖ ≤ 1 / 4 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hy.le
  have hs : Summable (fun j : ℕ => (x : ℂ) ^ j * f j y) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (abs_nonneg x) hx).mul_left |C|) fun j => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc |x| ^ j * ‖f j y‖ ≤ |x| ^ j * |C| :=
          mul_le_mul_of_nonneg_left ((hC j y hyn).trans (le_abs_self _)) (by positivity)
      _ = |C| * |x| ^ j := mul_comm _ _
  rw [Complex.re_tsum hs]
  refine tsum_congr fun j => ?_
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]

/-- Bookkeeping of the regular part: from `J_j = R_j + Y y^j T_j` termwise. -/
private lemma sub_eq_reg_tsum {J R T : ℕ → ℝ} {J0 R0 T0 Y q x y Kc Ks S1 S2 : ℝ}
    (hJ0 : J0 = R0 + Y * T0) (hJ : ∀ j, J j = R j + Y * (y ^ j * T j))
    (hS1 : HasSum (fun j => x ^ j * J j) S1) (hKc : Kc = J0 + q * S1)
    (hS2 : HasSum (fun j => (x * y) ^ j * T j) S2) (hKs : Ks = T0 + q * S2) :
    Kc - Y * Ks = R0 + q * ∑' j, x ^ j * R j := by
  have h : HasSum (fun j => x ^ j * R j) (S1 - Y * S2) := by
    refine (hS1.sub (hS2.mul_left Y)).congr_fun fun j => ?_
    rw [hJ j, mul_pow]; ring
  rw [h.tsum_eq, hKc, hKs, hJ0]; ring

private lemma abs_w_lt_one {x y : ℝ} (hy : |y| < 1 / 4) (hx : |x| < 1) :
    |-x * y / (1 - y)| < 1 := by
  have hy' := abs_lt.1 hy
  have h1y : 0 < 1 - y := by linarith
  rw [abs_div, abs_of_pos h1y, abs_mul, abs_neg, div_lt_one h1y]
  have := abs_nonneg x
  have := abs_nonneg y
  nlinarith

/-- The `K_sing` integral as the singular series (real form, `|y| < 1/4`). -/
private lemma K_sing_hasSum {α q x y : ℝ} (hα : -1 < α) (hνZ : ∀ k : ℤ, nuOf α ≠ k)
    (hy : |y| < 1 / 4) (hx : |x| < 1) :
    ∃ S2 : ℝ, HasSum (fun j : ℕ => (x * y) ^ j * (singPart (nuOf α + j) y).re) S2 ∧
      -K_bartky α q (1 - y) (-x * y / (1 - y)) / ((1 - y) ^ nuOf α * Real.sin (π * nuOf α)) =
        (singPart (nuOf α) y).re + q * S2 := by
  have hν : 0 < nuOf α := by unfold nuOf; linarith
  have hy' := abs_lt.1 hy
  have h1y : 0 < 1 - y := by linarith
  obtain ⟨S, hS, hK⟩ := K_bartky_hasSum_J (α := α) (by linarith) q (1 - y) (abs_w_lt_one hy hx)
  have hsν := sin_pi_ne_zero_of_ne_int hνZ
  have hSg : ∀ μ : ℝ, 0 < μ → (∀ k : ℤ, μ ≠ k) →
      (singPart μ y).re = -J_bartky μ (1 - y) / ((1 - y) ^ μ * Real.sin (π * μ)) := by
    intro μ hμ hμZ
    rw [singPart_eq_J_bartky' hμ hμZ (by linarith) (by linarith), Complex.ofReal_re]
  have hreal : ∀ j : ℕ, (x * y) ^ j * (-J_bartky (nuOf α + j) (1 - y) /
      ((1 - y) ^ (nuOf α + (j : ℝ)) * Real.sin (π * (nuOf α + j)))) =
      -((-x * y / (1 - y)) ^ j * J_bartky (nuOf α + j) (1 - y)) /
        ((1 - y) ^ nuOf α * Real.sin (π * nuOf α)) := by
    intro j
    have hsin : Real.sin (π * (nuOf α + j)) = (-1) ^ j * Real.sin (π * nuOf α) := by
      rw [show π * (nuOf α + j) = π * nuOf α + j * π by ring, Real.sin_add_nat_mul_pi]
    have hpow : (1 - y) ^ (nuOf α + (j : ℝ)) = (1 - y) ^ nuOf α * (1 - y) ^ j := by
      rw [Real.rpow_add h1y, Real.rpow_natCast]
    have hc : (1 - y : ℝ) ^ nuOf α ≠ 0 := (Real.rpow_pos_of_pos h1y _).ne'
    have hm : (-x * y) ^ j = (-1) ^ j * (x * y) ^ j := by
      rw [neg_mul, neg_pow]
    rw [hsin, hpow, div_pow, hm]
    have h1 : ((1 - y : ℝ)) ^ j ≠ 0 := pow_ne_zero _ h1y.ne'
    have h2 : ((-1 : ℝ)) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
    have h3 : ((-1 : ℝ)) ^ j * ((-1 : ℝ)) ^ j = 1 := by rw [← mul_pow]; norm_num
    generalize J_bartky (nuOf α + j) (1 - y) = J at *
    generalize ((1 - y : ℝ)) ^ j = a at *
    generalize ((-1 : ℝ)) ^ j = b at *
    generalize (x * y) ^ j = t at *
    generalize (1 - y : ℝ) ^ nuOf α = c at *
    generalize Real.sin (π * nuOf α) = s at *
    field_simp
    linear_combination (t * J) * h3
  refine ⟨-(S / ((1 - y) ^ nuOf α * Real.sin (π * nuOf α))), ?_, ?_⟩
  · refine (hS.div_const _).neg.congr_fun fun j => ?_
    have hμ : 0 < nuOf α + (j : ℝ) := by positivity
    have hμZ : ∀ k : ℤ, nuOf α + (j : ℝ) ≠ k := by
      intro k h
      apply hνZ (k - j)
      push_cast
      linarith
    rw [hSg _ hμ hμZ, hreal j, neg_div]
  · rw [hK, hSg _ hν hνZ]
    ring

/-- The analytic regular part `G(y) = regPart ν y + q Σ x^j regPart (ν + j) y`. -/
private def Gc (α p : ℝ) (z : ℂ) : ℂ :=
  regPart (nuOf α) z + qC p z * ∑' j : ℕ, (xC p z) ^ j * regPart (nuOf α + j) z

private lemma K_reg_eq_re_Gc {α p : ℝ} (hα : -1 < α) (hp0 : 0 < p) (hp : p < 1 / 2)
    (hνZ : ∀ k : ℤ, nuOf α ≠ k) {y : ℝ} (hy : |y| < 1 / 4) (hx : |xChord p y| < 1) :
    K_reg α p y = (Gc α p y).re := by
  have hν1 : 1 < nuOf α := by unfold nuOf; linarith
  have hν : 0 < nuOf α := by linarith
  have hy' := abs_lt.1 hy
  obtain ⟨C₁, hC₁⟩ := exists_norm_regPart_le hν hνZ
  obtain ⟨S1, hS1, hK1⟩ := K_bartky_hasSum_J (α := α) (by linarith) (qChord p y) y hx
  obtain ⟨S2, hS2, hK2⟩ := K_sing_hasSum (q := qChord p y) hα hνZ hy hx
  have hJ : ∀ j : ℕ, J_bartky (nuOf α + j) y = (regPart (nuOf α + j) y).re +
      y ^ nuOf α * (y ^ j * (singPart (nuOf α + j) y).re) := by
    intro j
    have hμZ : ∀ k : ℤ, nuOf α + (j : ℝ) ≠ k := by
      intro k h
      apply hνZ (k - j)
      push_cast
      linarith
    rw [J_bartky_eq_parts (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) hμZ (by linarith)
      (by linarith)]
    have hsplit : y ^ (nuOf α + (j : ℝ)) = y ^ nuOf α * y ^ j := by
      rcases eq_or_ne y 0 with h0 | h0
      · subst h0
        rw [Real.zero_rpow (by positivity), Real.zero_rpow hν.ne', zero_mul]
      · exact Real.rpow_add_natCast h0 _ _
    rw [hsplit]; ring
  have hmain := sub_eq_reg_tsum (J0 := J_bartky (nuOf α) y)
    (hJ0 := J_bartky_eq_parts hν1 hνZ (by linarith) (by linarith)) (hJ := hJ) hS1
    (Kc := K_chord α p y) (by unfold K_chord; exact hK1) hS2 (Ks := K_sing α p y)
    (by unfold K_sing; rw [← hK2])
  unfold K_reg
  rw [hmain]
  unfold Gc
  rw [qC_ofReal hp0 hp, xC_ofReal hp0 hp, Complex.add_re, Complex.re_ofReal_mul,
    re_tsum_series (f := fun j => regPart (nuOf α + j)) hC₁ hx hy]

private lemma analyticAt_Gc {α p : ℝ} (hα : -1 < α) (hp0 : 0 < p) (hp : p < 1 / 2)
    (hνZ : ∀ k : ℤ, nuOf α ≠ k) : AnalyticAt ℂ (Gc α p) 0 := by
  have hν : 0 < nuOf α := by unfold nuOf; linarith
  obtain ⟨C₁, hC₁⟩ := exists_norm_regPart_le hν hνZ
  exact (analyticOnNhd_regPart _ 0 (by simp)).add ((analyticAt_qC p).mul
    (analyticAt_xC_series hp0 hp (f := fun j => regPart (nuOf α + j))
      (fun j => analyticOnNhd_regPart _) hC₁))

/-- **`K_reg` is analytic at second contact, on both sides** (paper Eq. 537 and the interior
formula). -/
theorem analyticAt_K_reg {α p : ℝ} (hα : -1 < α) (hp0 : 0 < p) (hp : p < 1 / 2)
    (hνZ : ∀ k : ℤ, nuOf α ≠ k) : AnalyticAt ℝ (K_reg α p) 0 := by
  have hG : AnalyticAt ℂ (Gc α p) ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]; exact analyticAt_Gc hα hp0 hp hνZ
  refine hG.re_ofReal.congr ?_
  filter_upwards [eventually_chord_small' hp0 hp] with y ⟨hy, hx⟩
  exact (K_reg_eq_re_Gc hα hp0 hp hνZ hy hx).symm

/-! ### Step D7: odd integer `α` (integer `ν = m`), logarithmic decomposition -/

/-- Logarithmic singular part of `J_μ` for integer `μ = m`:
`-(-1)^m Γ(m + ½) / (2 √π m!) · ₂F₁(m + ½, m + ½; m + 1; y)`. -/
def singLogPart (m : ℕ) (y : ℂ) : ℂ :=
  -((-1) ^ m * Complex.Gamma ((m : ℂ) + 1 / 2) / (2 * Real.sqrt π * (m.factorial : ℂ))) *
    ordinaryHypergeometric ((m : ℂ) + 1 / 2) ((m : ℂ) + 1 / 2) ((m : ℂ) + 1) y

/-! ### D7a: logarithmic connection formula for `J_m` -/

private lemma pochR_nat_add_one_mul_factorial (m k : ℕ) :
    pochR ((m : ℝ) + 1) k * m.factorial = (k + m).factorial := by
  have h := Nat.factorial_mul_ascFactorial m k
  have h2 : pochR ((m : ℝ) + 1) k = (((m + 1).ascFactorial k : ℕ) : ℝ) := by
    rw [Nat.ascFactorial_eq_prod_range]; push_cast; rfl
  rw [h2]
  have : (((m + 1).ascFactorial k : ℕ) : ℝ) * m.factorial = (((m + k).factorial : ℕ) : ℝ) := by
    rw [mul_comm]; exact_mod_cast h
  rw [this, add_comm]

private lemma connLogCoeff_half (m k : ℕ) :
    connLogCoeff (1 / 2 : ℂ) (1 / 2 : ℂ) m k =
      ordinaryHypergeometricCoefficient ((m : ℂ) + 1 / 2) ((m : ℂ) + 1 / 2) ((m : ℂ) + 1) k /
        (m.factorial : ℂ) := by
  unfold connLogCoeff ordinaryHypergeometricCoefficient
  have hR : (m : ℂ) + 1 = (((m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hR, ascPochhammer_ofReal, add_comm (1 / 2 : ℂ) (m : ℂ)]
  have h := pochR_nat_add_one_mul_factorial m k
  have hC : (pochR ((m : ℝ) + 1) k : ℂ) * (m.factorial : ℂ) = ((k + m).factorial : ℂ) := by
    exact_mod_cast h
  have hRpos : (pochR ((m : ℝ) + 1) k : ℂ) ≠ 0 := by
    have : 0 < pochR ((m : ℝ) + 1) k := pochR_pos (by positivity) k
    exact_mod_cast this.ne'
  have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [← hC]
  field_simp

private lemma norm_connLogCoeff_le (m k : ℕ) :
    ‖connLogCoeff (1 / 2 : ℂ) (1 / 2 : ℂ) m k‖ ≤ ((k : ℝ) + m) ^ m := by
  have hhalf : (1 / 2 : ℂ) + (m : ℂ) = (((1 / 2 : ℝ) + m : ℝ) : ℂ) := by push_cast; ring
  have hc : connLogCoeff (1 / 2 : ℂ) (1 / 2 : ℂ) m k =
      (((pochR (1 / 2 + m) k) ^ 2 / ((k.factorial : ℝ) * ((k + m).factorial : ℝ)) : ℝ) : ℂ) := by
    unfold connLogCoeff
    rw [hhalf, ascPochhammer_ofReal]
    push_cast
    ring
  rw [hc, Complex.norm_real, Real.norm_eq_abs]
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hkm : (0 : ℝ) < (k + m).factorial := by exact_mod_cast Nat.factorial_pos _
  have hm : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hR := pochR_nat_add_one_mul_factorial m k
  have hP0 : 0 ≤ pochR (1 / 2 + m) k := pochR_nonneg (by positivity) k
  have hPR : pochR (1 / 2 + m) k ≤ pochR ((m : ℝ) + 1) k :=
    pochR_mono (by positivity) (by
      have : (m : ℝ) ≥ 0 := Nat.cast_nonneg m
      linarith) k
  rw [abs_of_nonneg (by positivity)]
  have hch := Nat.add_choose_mul_factorial_mul_factorial m k
  have hch' : (((m + k).choose k : ℕ) : ℝ) * m.factorial * k.factorial = (k + m).factorial := by
    rw [add_comm k m]; exact_mod_cast hch
  have hCle : (((m + k).choose k : ℕ) : ℝ) ≤ ((k : ℝ) + m) ^ m := by
    rw [← Nat.choose_symm_add]
    have := Nat.choose_le_pow (m + k) m
    rw [add_comm (k : ℝ) (m : ℝ)]
    exact_mod_cast this
  generalize pochR ((m : ℝ) + 1) k = R at *
  generalize pochR (1 / 2 + m) k = P at *
  have hRpos : 0 < R := by
    by_contra h
    have : R * m.factorial ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hm.le
    linarith
  calc P ^ 2 / (k.factorial * (k + m).factorial) ≤ R ^ 2 / (k.factorial * (k + m).factorial) := by
        gcongr
    _ = ((m + k).choose k : ℝ) / m.factorial := by
        rw [div_eq_div_iff (by positivity) hm.ne']
        rw [← hR] at hch' ⊢
        nlinarith [hch']
    _ ≤ ((m + k).choose k : ℝ) := div_le_self (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero m))
    _ ≤ _ := hCle


private lemma norm_digamma_add_nat_le {s : ℂ} (hs : s = 1 ∨ s = 1 / 2) (n : ℕ) :
    ‖Complex.digamma (s + n)‖ ≤ ‖Complex.digamma s‖ + 2 * n := by
  have hre : (1 / 2 : ℝ) ≤ s.re := by
    rcases hs with rfl | rfl <;> norm_num
  have hs' : ∀ m : ℕ, s ≠ -(m : ℂ) := by
    intro m h
    have h2 := congrArg Complex.re h
    simp at h2
    have := Nat.cast_nonneg (α := ℝ) m
    linarith
  rw [Complex.digamma_apply_add_nat hs' n]
  refine (norm_add_le _ _).trans ?_
  gcongr
  calc ‖∑ k ∈ Finset.range n, (s + k)⁻¹‖ ≤ ∑ k ∈ Finset.range n, ‖(s + k)⁻¹‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range n, (2 : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_inv]
        have h1 : (1 / 2 : ℝ) ≤ ‖s + (k : ℂ)‖ := by
          have h2 : (s + (k : ℂ)).re ≤ ‖s + (k : ℂ)‖ := Complex.re_le_norm _
          have h3 : (s + (k : ℂ)).re = s.re + k := by simp
          have := Nat.cast_nonneg (α := ℝ) k
          linarith
        have h4 : 0 < ‖s + (k : ℂ)‖ := by linarith
        rw [inv_le_comm₀ h4 (by norm_num)]
        linarith
    _ = 2 * n := by simp [mul_comm]

private lemma norm_connLogDigamma_le (m k : ℕ) :
    ‖connLogDigamma (1 / 2 : ℂ) (1 / 2 : ℂ) m k‖ ≤
      (2 * ‖Complex.digamma 1‖ + 2 * ‖Complex.digamma (1 / 2)‖) + 8 * ((k : ℝ) + m) := by
  unfold connLogDigamma
  have e1 : (k : ℂ) + 1 = 1 + (k : ℕ) := by push_cast; ring
  have e2 : (k : ℂ) + m + 1 = 1 + ((k + m : ℕ) : ℂ) := by push_cast; ring
  have e3 : (1 / 2 : ℂ) + k + m = 1 / 2 + ((k + m : ℕ) : ℂ) := by push_cast; ring
  rw [e1, e2, e3]
  have h1 := norm_digamma_add_nat_le (s := 1) (Or.inl rfl) k
  have h2 := norm_digamma_add_nat_le (s := 1) (Or.inl rfl) (k + m)
  have h3 := norm_digamma_add_nat_le (s := 1 / 2) (Or.inr rfl) (k + m)
  have hkm : (((k + m : ℕ)) : ℝ) = k + m := by push_cast; ring
  rw [hkm] at h2 h3
  calc ‖Complex.digamma (1 + (k : ℂ)) + Complex.digamma (1 + ((k + m : ℕ) : ℂ)) -
        Complex.digamma (1 / 2 + ((k + m : ℕ) : ℂ)) - Complex.digamma (1 / 2 + ((k + m : ℕ) : ℂ))‖
      ≤ ‖Complex.digamma (1 + (k : ℂ))‖ + ‖Complex.digamma (1 + ((k + m : ℕ) : ℂ))‖ +
        ‖Complex.digamma (1 / 2 + ((k + m : ℕ) : ℂ))‖ +
        ‖Complex.digamma (1 / 2 + ((k + m : ℕ) : ℂ))‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ _ := by
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have := norm_nonneg (Complex.digamma 1)
        linarith


/-- The digamma series of DLMF 15.8.10 for `a = b = ½`. -/
private def T2 (m : ℕ) (y : ℂ) : ℂ :=
  ∑' k : ℕ, connLogCoeff (1 / 2 : ℂ) (1 / 2 : ℂ) m k *
    connLogDigamma (1 / 2 : ℂ) (1 / 2 : ℂ) m k * y ^ k

private lemma summable_poly_geom (m : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Summable fun k : ℕ => ((k : ℝ) + m + 1) ^ (m + 1) * ρ ^ k := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (m + 1) (r := ρ)
    (by rw [Real.norm_eq_abs, abs_of_pos hρ0]; exact hρ1)
  have h2 := ((summable_nat_add_iff (m + 1)).2 h).mul_right (ρ ^ (m + 1))⁻¹
  refine h2.congr fun k => ?_
  have hρ : ρ ^ (m + 1) ≠ 0 := pow_ne_zero _ hρ0.ne'
  rw [pow_add]
  push_cast
  field_simp
  ring

private lemma norm_T2_term_le (m : ℕ) {y : ℂ} {ρ : ℝ} (hρ : ‖y‖ ≤ ρ) (k : ℕ) :
    ‖connLogCoeff (1 / 2 : ℂ) (1 / 2 : ℂ) m k * connLogDigamma (1 / 2 : ℂ) (1 / 2 : ℂ) m k * y ^ k‖ ≤
      ((2 * ‖Complex.digamma 1‖ + 2 * ‖Complex.digamma (1 / 2)‖) + 8) *
        (((k : ℝ) + m + 1) ^ (m + 1) * ρ ^ k) := by
  set c0 := 2 * ‖Complex.digamma 1‖ + 2 * ‖Complex.digamma (1 / 2)‖ with hc0
  have hc0' : 0 ≤ c0 := by positivity
  rw [norm_mul, norm_mul, norm_pow]
  have h1 := norm_connLogCoeff_le m k
  have h2 := norm_connLogDigamma_le m k
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3 : ‖y‖ ^ k ≤ ρ ^ k := pow_le_pow_left₀ (norm_nonneg _) hρ k
  have h4 : ((k : ℝ) + m) ^ m ≤ ((k : ℝ) + m + 1) ^ m :=
    pow_le_pow_left₀ (by positivity) (by linarith) m
  have h5 : c0 + 8 * ((k : ℝ) + m) ≤ (c0 + 8) * ((k : ℝ) + m + 1) := by nlinarith
  have h6 : ((k : ℝ) + m + 1) ^ m * ((k : ℝ) + m + 1) = ((k : ℝ) + m + 1) ^ (m + 1) := by ring
  calc ‖connLogCoeff (1 / 2 : ℂ) (1 / 2 : ℂ) m k‖ *
        ‖connLogDigamma (1 / 2 : ℂ) (1 / 2 : ℂ) m k‖ * ‖y‖ ^ k
      ≤ (((k : ℝ) + m + 1) ^ m) * ((c0 + 8) * ((k : ℝ) + m + 1)) * ρ ^ k := by
        refine mul_le_mul (mul_le_mul (h1.trans h4) (h2.trans h5) (norm_nonneg _) (by positivity))
          h3 (by positivity) (by positivity)
    _ = (c0 + 8) * (((k : ℝ) + m + 1) ^ (m + 1) * ρ ^ k) := by
        rw [← h6]; ring

private lemma summable_T2_terms (m : ℕ) {y : ℂ} (hy : ‖y‖ < 1) :
    Summable fun k : ℕ => connLogCoeff (1 / 2 : ℂ) (1 / 2 : ℂ) m k *
      connLogDigamma (1 / 2 : ℂ) (1 / 2 : ℂ) m k * y ^ k := by
  set ρ := (‖y‖ + 1) / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by linarith
  have hyρ : ‖y‖ ≤ ρ := by linarith
  exact Summable.of_norm_bounded
    ((summable_poly_geom m hρ0 hρ1).mul_left _) fun k => norm_T2_term_le m hyρ k

private lemma analyticOnNhd_T2 (m : ℕ) : AnalyticOnNhd ℂ (T2 m) (Metric.ball 0 1) := by
  intro z hz
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  set ρ := (‖z‖ + 1) / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by linarith
  have hzρ : ‖z‖ < ρ := by linarith
  have hdiff : DifferentiableOn ℂ (T2 m) (Metric.ball 0 ρ) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun k : ℕ => ((2 * ‖Complex.digamma 1‖ + 2 * ‖Complex.digamma (1 / 2)‖) + 8) *
        (((k : ℝ) + m + 1) ^ (m + 1) * ρ ^ k))
      ((summable_poly_geom m hρ0 hρ1).mul_left _) ?_ Metric.isOpen_ball ?_
    · intro k
      exact (differentiableOn_const _).mul (differentiableOn_id.pow k)
    · intro k w hw
      exact norm_T2_term_le m (mem_ball_zero_iff.1 hw).le k
  exact hdiff.analyticAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hzρ))


private lemma hasSum_T1 (m : ℕ) {y : ℂ} (hy : ‖y‖ < 1) :
    HasSum (fun k : ℕ => connLogCoeff (1 / 2 : ℂ) (1 / 2 : ℂ) m k * y ^ k)
      (ordinaryHypergeometric ((m : ℂ) + 1 / 2) ((m : ℂ) + 1 / 2) ((m : ℂ) + 1) y /
        (m.factorial : ℂ)) := by
  have h := (TauCeti.hasSum_ordinaryHypergeometric ((m : ℂ) + 1 / 2) ((m : ℂ) + 1 / 2)
    ((m : ℂ) + 1) hy).div_const (m.factorial : ℂ)
  refine h.congr_fun fun k => ?_
  rw [connLogCoeff_half, smul_eq_mul]
  ring

private lemma connLogSeries_eq (m : ℕ) {y : ℂ} (hy : ‖y‖ < 1) :
    connLogSeries (1 / 2 : ℂ) (1 / 2 : ℂ) m y =
      Complex.log y * (ordinaryHypergeometric ((m : ℂ) + 1 / 2) ((m : ℂ) + 1 / 2) ((m : ℂ) + 1) y /
        (m.factorial : ℂ)) - T2 m y := by
  have h1 := (hasSum_T1 m hy)
  have h2 := summable_T2_terms m hy
  unfold connLogSeries T2
  have : ∀ k : ℕ, connLogCoeff (1 / 2 : ℂ) (1 / 2 : ℂ) m k * y ^ k *
      (Complex.log y - connLogDigamma (1 / 2 : ℂ) (1 / 2 : ℂ) m k) =
      connLogCoeff (1 / 2 : ℂ) (1 / 2 : ℂ) m k * y ^ k * Complex.log y -
        connLogCoeff (1 / 2 : ℂ) (1 / 2 : ℂ) m k * connLogDigamma (1 / 2 : ℂ) (1 / 2 : ℂ) m k *
          y ^ k := fun k => by ring
  simp_rw [this]
  rw [Summable.tsum_sub (h1.summable.mul_right _) h2, tsum_mul_right, h1.tsum_eq, mul_comm]

private lemma analytic_connLogFinite (m : ℕ) :
    AnalyticOnNhd ℂ (connLogFinite (1 / 2 : ℂ) (1 / 2 : ℂ) m) (Metric.ball 0 1) := by
  have hd : Differentiable ℂ (connLogFinite (1 / 2 : ℂ) (1 / 2 : ℂ) m) := by
    unfold connLogFinite
    refine Differentiable.fun_sum fun k _ => ?_
    fun_prop
  intro z _
  exact hd.analyticAt z

/-- The analytic part of DLMF 15.8.10 for `J_m` (explicit). -/
private def Alog (m : ℕ) (y : ℂ) : ℂ :=
  (1 / 2 : ℂ) * Real.sqrt π * Complex.Gamma ((m : ℂ) + 1 / 2) / Complex.Gamma ((m : ℂ) + 1) *
    Complex.Gamma ((1 / 2 : ℂ) + 1 / 2 + m) *
    ((Complex.Gamma ((1 / 2 : ℂ) + m) * Complex.Gamma ((1 / 2 : ℂ) + m))⁻¹ *
      connLogFinite (1 / 2 : ℂ) (1 / 2 : ℂ) m y +
      (-y) ^ m / (Complex.Gamma (1 / 2 : ℂ) * Complex.Gamma (1 / 2 : ℂ)) * T2 m y)

private lemma analyticOnNhd_Alog (m : ℕ) : AnalyticOnNhd ℂ (Alog m) (Metric.ball 0 1) := by
  intro z hz
  have h1 : AnalyticAt ℂ (connLogFinite (1 / 2 : ℂ) (1 / 2 : ℂ) m) z :=
    analytic_connLogFinite m z hz
  have h2 : AnalyticAt ℂ (T2 m) z := analyticOnNhd_T2 m z hz
  have h3 : AnalyticAt ℂ (fun y : ℂ => (-y) ^ m / (Complex.Gamma (1 / 2 : ℂ) *
      Complex.Gamma (1 / 2 : ℂ))) z := by
    refine ((analyticAt_id.neg).pow m).div_const
  exact analyticAt_const.mul ((analyticAt_const.mul h1).add (h3.mul h2))

private lemma J_bartky_eq_Alog {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    (J_bartky m y : ℂ) = Alog m y + (y : ℂ) ^ m * Complex.log y * singLogPart m y := by
  unfold Alog
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hyn : ‖(y : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0]; exact hy1
  have hy1n : ‖1 - (y : ℂ)‖ < 1 := by
    rw [show (1 : ℂ) - (y : ℂ) = ((1 - y : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hJ := J_bartky_eq_hypergeometric hm0 (u := y) hy0 (by linarith)
  have hconn := ordinaryHypergeometric_one_sub_eq_connection_nat (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) m hyn hy1n
  have e1 : (1 / 2 : ℂ) + 1 / 2 + m = (m : ℂ) + 1 := by ring
  rw [e1] at hconn
  rw [connLogSeries_eq m hyn] at hconn
  have hm1 : (((m : ℝ)) : ℂ) = (m : ℂ) := Complex.ofReal_natCast m
  rw [hm1] at hJ
  rw [hJ, hconn]
  have hΓm : Complex.Gamma ((m : ℂ) + 1) = (m.factorial : ℂ) := Complex.Gamma_nat_eq_factorial m
  have hGhalf : Complex.Gamma (1 / 2 : ℂ) = Real.sqrt π := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
      Real.Gamma_one_half_eq]
  have hGm : Complex.Gamma ((m : ℂ) + 1 / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hsq : (Real.sqrt π : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; exact (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hfac : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have e2 : (1 / 2 : ℂ) + m = (m : ℂ) + 1 / 2 := by ring
  unfold singLogPart
  rw [e1, hΓm, hGhalf, e2]
  have hnp : (-(y : ℂ)) ^ m = (-1) ^ m * (y : ℂ) ^ m := by rw [neg_pow]
  rw [hnp]
  have h3 : ((-1 : ℂ)) ^ m * ((-1 : ℂ)) ^ m = 1 := by rw [← mul_pow]; norm_num
  have h2 : ((-1 : ℂ)) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  generalize ((-1 : ℂ)) ^ m = b at *
  generalize Complex.Gamma ((m : ℂ) + 1 / 2) = g at *
  generalize (Real.sqrt π : ℂ) = S at *
  generalize (m.factorial : ℂ) = F at *
  generalize ordinaryHypergeometric ((m : ℂ) + 1 / 2) ((m : ℂ) + 1 / 2) ((m : ℂ) + 1) (y : ℂ) = P
  generalize Complex.log (y : ℂ) = L
  generalize T2 m (y : ℂ) = T
  generalize connLogFinite (1 / 2 : ℂ) (1 / 2 : ℂ) m (y : ℂ) = Fin
  generalize (y : ℂ) ^ m = Y
  field_simp
  ring

/-- **D7a.** DLMF 15.8.10 for `J_m`: `J_m(y) = A(y) + y^m log y · singLogPart m y` with `A`
analytic on the unit disk. -/
theorem J_bartky_connection_nat {m : ℕ} (hm : 1 ≤ m) :
    ∃ A : ℂ → ℂ, AnalyticOnNhd ℂ A (Metric.ball 0 1) ∧
      ∀ y : ℝ, 0 < y → y < 1 →
        (J_bartky m y : ℂ) = A y + (y : ℂ) ^ m * Complex.log y * singLogPart m y :=
  ⟨Alog m, analyticOnNhd_Alog m, fun _ hy0 hy1 => J_bartky_eq_Alog hm hy0 hy1⟩

/-- **D7b** on `(-1, 1)`. -/
private lemma singLogPart_eq_J_bartky' {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy0 : -1 < y) (hy1 : y < 1) :
    singLogPart m y = ((-J_bartky m (1 - y) / ((1 - y) ^ m * ((-1) ^ m * π)) : ℝ) : ℂ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hEu := ordinaryHypergeometric_eq_one_sub_cpow_mul (a := 1 / 2) (b := 1 / 2)
    (c := (m : ℂ) + 1) (z := (y : ℂ)) (by norm_num) (by simp; linarith) (by norm_num)
    (by simp; linarith)
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 ⟨hy0, hy1⟩)
  have hJ := J_bartky_eq_hypergeometric hm0 (u := 1 - y) (by linarith) (by linarith)
  have e1 : (1 : ℂ) - ((1 - y : ℝ) : ℂ) = (y : ℂ) := by push_cast; ring
  rw [e1] at hJ
  have e2 : (m : ℂ) + 1 - 1 / 2 - 1 / 2 = (m : ℂ) := by ring
  have e3 : (m : ℂ) + 1 - 1 / 2 = (m : ℂ) + 1 / 2 := by ring
  rw [e2, e3, Complex.cpow_natCast] at hEu
  have h1y : (0 : ℝ) < 1 - y := by linarith
  have hGm : Complex.Gamma ((m : ℂ) + 1 / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hsq : (Real.sqrt π : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; exact (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hsq2 : (Real.sqrt π : ℂ) * Real.sqrt π = π := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hfac : ((m.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hΓm : Complex.Gamma ((m : ℂ) + 1) = (m.factorial : ℂ) := Complex.Gamma_nat_eq_factorial m
  have hm1 : (((m : ℝ)) : ℂ) = (m : ℂ) := Complex.ofReal_natCast m
  rw [hm1, hΓm] at hJ
  have hpow : (1 - (y : ℂ)) ^ m ≠ 0 := pow_ne_zero _ (by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith)
  have hF : ordinaryHypergeometric ((m : ℂ) + 1 / 2) ((m : ℂ) + 1 / 2) ((m : ℂ) + 1) (y : ℂ) =
      ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) ((m : ℂ) + 1) (y : ℂ) / (1 - (y : ℂ)) ^ m := by
    rw [hEu]; field_simp
  unfold singLogPart
  rw [hF]
  simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_sub, Complex.ofReal_one]
  rw [hJ]
  have h3 : ((-1 : ℂ)) ^ m * ((-1 : ℂ)) ^ m = 1 := by rw [← mul_pow]; norm_num
  have h2 : ((-1 : ℂ)) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [← hsq2]
  generalize ((-1 : ℂ)) ^ m = b at *
  generalize Complex.Gamma ((m : ℂ) + 1 / 2) = g at *
  generalize ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) ((m : ℂ) + 1) (y : ℂ) = P at *
  generalize ((1 : ℂ) - (y : ℂ)) ^ m = a at *
  generalize (m.factorial : ℂ) = F at *
  generalize (Real.sqrt π : ℂ) = S at *
  field_simp
  linear_combination (-P) * h3

/-- **D7b.** `singLogPart m y = -J_m(1 - y) / ((1 - y)^m (-1)^m π)`. -/
theorem singLogPart_eq_J_bartky {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    singLogPart m y = ((-J_bartky m (1 - y) / ((1 - y) ^ m * ((-1) ^ m * π)) : ℝ) : ℂ) :=
  singLogPart_eq_J_bartky' hm (by linarith) hy1

theorem analyticAt_K_singLog {α p : ℝ} {m : ℕ} (hm : nuOf α = m) (hα : -1 < α) (hp0 : 0 < p)
    (hp : p < 1 / 2) : AnalyticAt ℝ (K_singLog α p m) 0 := by
  have hH := analyticAt_Hc hα hp0 hp
  have hden : AnalyticAt ℝ (fun y : ℝ => (1 - y) ^ m * ((-1) ^ m * π)) 0 := by
    fun_prop
  have e : K_singLog α p m = (fun y => -(Hc α p y)) / (fun y : ℝ =>
      (1 - y) ^ m * ((-1) ^ m * π)) := by
    funext y
    simp only [K_singLog, Hc, Pi.div_apply]
  rw [e]
  refine hH.neg.div hden ?_
  simp [Real.pi_ne_zero]

/-! ### D8 for odd integer `α`: the logarithmic regular part -/

private lemma analyticOnNhd_singLogPart (m : ℕ) :
    AnalyticOnNhd ℂ (singLogPart m) (Metric.ball 0 1) := by
  unfold singLogPart
  exact analyticOnNhd_const.mul (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ _ _ _)

/-- **D7a on `(-1, 1)`**, real form. -/
private lemma J_bartky_eq_parts_log {m : ℕ} (hm : 2 ≤ m) {y : ℝ} (hy1 : -1 < y) (hy : y < 1) :
    J_bartky m y = (Alog m y).re + y ^ m * Real.log y * (singLogPart m y).re := by
  have hm1 : 1 ≤ m := by omega
  have hμ : (1 : ℝ) < m := by exact_mod_cast hm
  have hμ0 : (0 : ℝ) < m := by linarith
  have hpos : ∀ t : ℝ, 0 < t → t < 1 →
      J_bartky m t = (Alog m t).re + t ^ m * Real.log t * (singLogPart m t).re := by
    intro t ht0 ht1
    have h2 := congrArg Complex.re (J_bartky_eq_Alog hm1 ht0 ht1)
    rwa [Complex.ofReal_re, Complex.add_re, ← Complex.ofReal_log ht0.le, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul] at h2
  rcases lt_trichotomy y 0 with hneg | hzero | hpos'
  · set F : ℂ → ℂ := fun z => Alog m z + z ^ m * Complex.log z * singLogPart m z with hF
    have hFa : AnalyticOnNhd ℂ F (Metric.ball 0 1 ∩ Complex.slitPlane) := by
      intro z hz
      exact (analyticOnNhd_Alog m z hz.1).add
        (((analyticAt_id.pow m).mul (analyticAt_clog hz.2)).mul
          (analyticOnNhd_singLogPart m z hz.1))
    have hyb : (y : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 ⟨hy1, hy⟩
    have hz := (tendsto_sub_I y).mono_right nhdsWithin_le_nhds
    have hpw : Tendsto (fun δ : ℝ => ((y : ℂ) - (δ : ℂ) * Complex.I) ^ m) (𝓝[>] 0)
        (𝓝 ((y : ℂ) ^ m)) := ((continuous_pow m).tendsto _).comp hz
    have hL := ((analyticOnNhd_Alog m _ hyb).continuousAt.tendsto.comp hz).add
      ((hpw.mul (tendsto_log_sub_I hneg)).mul
        ((analyticOnNhd_singLogPart m _ hyb).continuousAt.tendsto.comp hz))
    have hJ := J_bartky_eq_re_lim hμ hFa (fun t ht0 ht1 => by
      rw [J_bartky_eq_Alog hm1 ht0 ht1]) hy1 hneg hL
    have him : (singLogPart m y).im = 0 := by
      rw [singLogPart_eq_J_bartky' hm1 hy1 hy, Complex.ofReal_im]
    rw [hJ, Complex.add_re, ← Complex.ofReal_pow, Real.log_abs]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, him,
      Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im]
    ring
  · subst hzero
    set h : ℝ → ℝ := fun t => (Alog m t).re + t ^ m * Real.log t * (singLogPart m t).re with hh
    have h0 : ((0 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
    have hA : Tendsto (fun t : ℝ => (Alog m t).re) (𝓝[>] 0) (𝓝 (Alog m (0 : ℝ)).re) :=
      (continuousAt_re_comp (analyticOnNhd_Alog m _ h0).continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds
    have hS : Tendsto (fun t : ℝ => (singLogPart m t).re) (𝓝[>] 0)
        (𝓝 (singLogPart m (0 : ℝ)).re) :=
      (continuousAt_re_comp (analyticOnNhd_singLogPart m _ h0).continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds
    have hlog : Tendsto (fun t : ℝ => t ^ m * Real.log t) (𝓝[>] 0) (𝓝 0) := by
      have := tendsto_log_mul_rpow_nhdsGT_zero (r := (m : ℝ)) hμ0
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Real.rpow_natCast, mul_comm]
    have hT := hA.add (hlog.mul hS)
    rw [zero_mul, add_zero] at hT
    refine tendsto_nhds_unique (tendsto_J_bartky_zero hμ0) (hT.congr' ?_) |>.trans ?_
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      exact (hpos t ht.1 ht.2).symm
    · simp
  · exact hpos y hpos' hy

private lemma Gamma_add_half_le_factorial {m : ℕ} (hm : 1 ≤ m) :
    Real.Gamma (m + 1 / 2) ≤ m.factorial := by
  have h := Gamma_ratio_le' (ν := 1) (μ := m) one_pos (by exact_mod_cast hm)
  have hpos : 0 < Real.Gamma (m + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [show max 1 (1 / (1 : ℝ)) = 1 by norm_num, div_le_one hpos,
    Real.Gamma_nat_eq_factorial] at h
  exact h

private lemma Alog_eq (m : ℕ) (y : ℂ) :
    Alog m y = ((Real.sqrt π / 2 / Real.Gamma (m + 1 / 2) : ℝ) : ℂ) *
        connLogFinite (1 / 2 : ℂ) (1 / 2 : ℂ) m y +
      ((Real.sqrt π * Real.Gamma (m + 1 / 2) / (2 * π) : ℝ) : ℂ) * ((-y) ^ m * T2 m y) := by
  unfold Alog
  set g := Real.Gamma (m + 1 / 2) with hg
  have hG : Complex.Gamma ((m : ℂ) + 1 / 2) = (g : ℂ) := by
    rw [hg, ← Complex.Gamma_ofReal]; push_cast; rfl
  have e1 : (1 / 2 : ℂ) + 1 / 2 + m = (m : ℂ) + 1 := by ring
  have e2 : (1 / 2 : ℂ) + m = (m : ℂ) + 1 / 2 := by ring
  have hGhalf : Complex.Gamma (1 / 2 : ℂ) = Real.sqrt π := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
      Real.Gamma_one_half_eq]
  have hG1 : Complex.Gamma ((m : ℂ) + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by
      rw [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity)
  have hGr : (g : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; exact (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hsq2 : (Real.sqrt π : ℂ) * Real.sqrt π = π := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hsq : (Real.sqrt π : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; exact (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [e1, e2, hG, hGhalf]
  push_cast
  rw [← hsq2]
  generalize (g : ℂ) = G at *
  generalize (Real.sqrt π : ℂ) = s at *
  field_simp

private lemma norm_connLogFinite_le {m : ℕ} (hm : 1 ≤ m) {y : ℂ} (hy : ‖y‖ ≤ 1 / 4) :
    ‖connLogFinite (1 / 2 : ℂ) (1 / 2 : ℂ) m y‖ ≤ 2 * (m - 1).factorial := by
  unfold connLogFinite
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.range m, ‖(ascPochhammer ℂ k).eval (1 / 2 : ℂ) *
        (ascPochhammer ℂ k).eval (1 / 2 : ℂ) * (((m - k - 1).factorial : ℕ) : ℂ) /
          ((k.factorial : ℕ) : ℂ) * (-y) ^ k‖
      ≤ ∑ k ∈ Finset.range m, ((m - 1).factorial : ℝ) * (1 / 2 : ℝ) ^ k := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkm : k < m := Finset.mem_range.1 hk
        rw [hhalf, ascPochhammer_ofReal]
        rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_natCast,
          Complex.norm_natCast, norm_pow, norm_neg, Real.norm_of_nonneg
          (pochR_nonneg (by norm_num) k)]
        have hP0 : 0 ≤ pochR (1 / 2) k := pochR_nonneg (by norm_num) k
        have hP : pochR (1 / 2) k ≤ k.factorial := by
          rw [← pochR_one]; exact pochR_mono (by norm_num) (by norm_num) k
        have hk0 : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
        have hdvd : k.factorial * (m - k - 1).factorial ≤ (m - 1).factorial := by
          have h := Nat.factorial_mul_factorial_dvd_factorial (n := m - 1) (k := k) (by omega)
          rw [show m - 1 - k = m - k - 1 by omega] at h
          exact Nat.le_of_dvd (Nat.factorial_pos _) h
        have hdvd' : (k.factorial : ℝ) * (m - k - 1).factorial ≤ (m - 1).factorial := by
          exact_mod_cast hdvd
        have hyk : ‖y‖ ^ k ≤ (1 / 2 : ℝ) ^ k :=
          pow_le_pow_left₀ (norm_nonneg _) (by linarith) k
        have hA : pochR (1 / 2) k * pochR (1 / 2) k * ((m - k - 1).factorial : ℝ) /
            k.factorial ≤ (m - 1).factorial := by
          rw [div_le_iff₀ hk0]
          calc pochR (1 / 2) k * pochR (1 / 2) k * ((m - k - 1).factorial : ℝ)
              ≤ k.factorial * k.factorial * ((m - k - 1).factorial : ℝ) := by gcongr
            _ = (k.factorial * (m - k - 1).factorial : ℝ) * k.factorial := by ring
            _ ≤ (m - 1).factorial * k.factorial := by gcongr
        exact mul_le_mul hA hyk (by positivity) (by positivity)
    _ = ((m - 1).factorial : ℝ) * ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k := by
        rw [Finset.mul_sum]
    _ ≤ ((m - 1).factorial : ℝ) * 2 := by
        gcongr
        exact sum_geometric_two_le m
    _ = _ := by ring

private lemma norm_connLogCoeff_le_choose (m k : ℕ) :
    ‖connLogCoeff (1 / 2 : ℂ) (1 / 2 : ℂ) m k‖ ≤ ((m + k).choose k : ℝ) / m.factorial := by
  have hhalf : (1 / 2 : ℂ) + (m : ℂ) = (((1 / 2 : ℝ) + m : ℝ) : ℂ) := by push_cast; ring
  have hc : connLogCoeff (1 / 2 : ℂ) (1 / 2 : ℂ) m k =
      (((pochR (1 / 2 + m) k) ^ 2 / ((k.factorial : ℝ) * ((k + m).factorial : ℝ)) : ℝ) : ℂ) := by
    unfold connLogCoeff
    rw [hhalf, ascPochhammer_ofReal]
    push_cast
    ring
  rw [hc, Complex.norm_real, Real.norm_eq_abs]
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hkm : (0 : ℝ) < (k + m).factorial := by exact_mod_cast Nat.factorial_pos _
  have hm : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hR := pochR_nat_add_one_mul_factorial m k
  have hP0 : 0 ≤ pochR (1 / 2 + m) k := pochR_nonneg (by positivity) k
  have hPR : pochR (1 / 2 + m) k ≤ pochR ((m : ℝ) + 1) k :=
    pochR_mono (by positivity) (by
      have : (m : ℝ) ≥ 0 := Nat.cast_nonneg m
      linarith) k
  rw [abs_of_nonneg (by positivity)]
  have hch := Nat.add_choose_mul_factorial_mul_factorial m k
  have hch' : (((m + k).choose k : ℕ) : ℝ) * m.factorial * k.factorial = (k + m).factorial := by
    rw [add_comm k m]; exact_mod_cast hch
  generalize pochR ((m : ℝ) + 1) k = R at *
  generalize pochR (1 / 2 + m) k = P at *
  have hRpos : 0 < R := by
    by_contra h
    have : R * m.factorial ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hm.le
    linarith
  calc P ^ 2 / (k.factorial * (k + m).factorial) ≤ R ^ 2 / (k.factorial * (k + m).factorial) := by
        gcongr
    _ = ((m + k).choose k : ℝ) / m.factorial := by
        rw [div_eq_div_iff (by positivity) hm.ne']
        rw [← hR] at hch' ⊢
        nlinarith [hch']

/-- Uniform bound on the analytic part `Alog M` on a small disk, for the M-test. -/
private lemma exists_norm_Alog_le : ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M → ∀ y : ℂ, ‖y‖ ≤ 1 / 4 →
    ‖Alog M y‖ ≤ C := by
  set c0 := 2 * ‖Complex.digamma 1‖ + 2 * ‖Complex.digamma (1 / 2)‖ with hc0
  have hc0' : 0 ≤ c0 := by positivity
  have hsum : Summable fun k : ℕ => ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 2 : ℝ))
      (by rw [Real.norm_eq_abs]; norm_num)
    have h2 := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    exact (h1.add h2).congr fun k => by simp; ring
  set S0 := ∑' k : ℕ, ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k with hS0
  refine ⟨Real.sqrt π / 2 * 2 * (3 / 2) + (c0 + 8) * S0, fun M hM y hy => ?_⟩
  rw [Alog_eq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- the finite part
    have hΓ : 0 < Real.Gamma (M + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hratio := Gamma_ratio_le (ν := 1) (μ := M) one_pos (by exact_mod_cast hM)
    rw [show max 1 (1 / (1 : ℝ) + 1 / (2 * 1 ^ 2)) = 3 / 2 by norm_num] at hratio
    have hfac : Real.Gamma M = (M - 1).factorial := by
      have := Real.Gamma_nat_eq_factorial (M - 1)
      rw [show ((M - 1 : ℕ) : ℝ) + 1 = M by
        rw [Nat.cast_sub hM]; push_cast; ring] at this
      exact this
    rw [hfac] at hratio
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hF := norm_connLogFinite_le hM hy
    have hs := Real.sqrt_nonneg π
    calc Real.sqrt π / 2 / Real.Gamma (M + 1 / 2) * ‖connLogFinite (1 / 2 : ℂ) (1 / 2 : ℂ) M y‖
        ≤ Real.sqrt π / 2 / Real.Gamma (M + 1 / 2) * (2 * (M - 1).factorial) := by gcongr
      _ = Real.sqrt π / 2 * 2 * ((M - 1).factorial / Real.Gamma (M + 1 / 2)) := by ring
      _ ≤ Real.sqrt π / 2 * 2 * (3 / 2) := by gcongr
  · -- the logarithmic series part
    set A2 := Real.sqrt π * Real.Gamma (M + 1 / 2) / (2 * π) with hA2
    have hΓ : 0 < Real.Gamma (M + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hA20 : 0 ≤ A2 := by positivity
    have hMf : (0 : ℝ) < M.factorial := by exact_mod_cast Nat.factorial_pos M
    have hΓM := Gamma_add_half_le_factorial hM
    have hsp : Real.sqrt π / (2 * π) ≤ 1 := by
      have h1 : Real.sqrt π ≤ π := by
        rw [Real.sqrt_le_left Real.pi_pos.le]
        nlinarith [Real.two_le_pi, Real.pi_pos]
      rw [div_le_one (by positivity)]
      linarith [Real.pi_pos]
    have hM2 : ((M : ℝ) + 1) * (1 / 2 : ℝ) ^ M ≤ 1 := by
      have h := Nat.lt_two_pow_self (n := M)
      have h' : ((M : ℝ) + 1) ≤ 2 ^ M := by exact_mod_cast h
      calc ((M : ℝ) + 1) * (1 / 2 : ℝ) ^ M ≤ 2 ^ M * (1 / 2 : ℝ) ^ M := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num
    have h4 : ∀ n : ℕ, (2 : ℝ) ^ n * (1 / 4 : ℝ) ^ n = (1 / 2 : ℝ) ^ n := fun n => by
      rw [← mul_pow]; norm_num
    have hterm : ∀ k : ℕ, ‖(A2 : ℂ) * ((-y) ^ M * (connLogCoeff (1 / 2 : ℂ) (1 / 2 : ℂ) M k *
        connLogDigamma (1 / 2 : ℂ) (1 / 2 : ℂ) M k * y ^ k))‖ ≤
        (c0 + 8) * (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) := by
      intro k
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hA20, norm_mul, norm_pow, norm_neg,
        norm_mul, norm_mul, norm_pow]
      have hc := norm_connLogCoeff_le_choose M k
      have hch : (((M + k).choose k : ℕ) : ℝ) ≤ 2 ^ (M + k) := by
        exact_mod_cast Nat.choose_le_two_pow (M + k) k
      have hA2c : A2 * ‖connLogCoeff (1 / 2 : ℂ) (1 / 2 : ℂ) M k‖ ≤ 2 ^ (M + k) := by
        calc A2 * ‖connLogCoeff (1 / 2 : ℂ) (1 / 2 : ℂ) M k‖
            ≤ A2 * (((M + k).choose k : ℝ) / M.factorial) := by gcongr
          _ = (Real.sqrt π / (2 * π)) * (Real.Gamma (M + 1 / 2) / M.factorial) *
              ((M + k).choose k : ℝ) := by rw [hA2]; ring
          _ ≤ 1 * 1 * 2 ^ (M + k) := by
              have h1 : Real.Gamma (M + 1 / 2) / M.factorial ≤ 1 := (div_le_one hMf).2 hΓM
              have h2 : 0 ≤ Real.Gamma (M + 1 / 2) / M.factorial := by positivity
              have h3 : 0 ≤ Real.sqrt π / (2 * π) := by positivity
              gcongr
          _ = 2 ^ (M + k) := by ring
      have hd := norm_connLogDigamma_le M k
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      have hdig : ‖connLogDigamma (1 / 2 : ℂ) (1 / 2 : ℂ) M k‖ ≤
          (c0 + 8) * (((k : ℝ) + 1) * ((M : ℝ) + 1)) := by
        refine hd.trans ?_
        nlinarith [mul_nonneg hk0 hM0, mul_nonneg hc0' hk0, mul_nonneg hc0' hM0,
          mul_nonneg (mul_nonneg hc0' hk0) hM0]
      have hy0 := norm_nonneg y
      have ht : ‖y‖ ^ M * ‖y‖ ^ k ≤ (1 / 4 : ℝ) ^ M * (1 / 4 : ℝ) ^ k := by
        gcongr
      have hpow : (2 : ℝ) ^ (M + k) * ((1 / 4 : ℝ) ^ M * (1 / 4 : ℝ) ^ k) =
          (1 / 2 : ℝ) ^ M * (1 / 2 : ℝ) ^ k := by
        rw [pow_add, ← h4 M, ← h4 k]; ring
      have hdn := norm_nonneg (connLogDigamma (1 / 2 : ℂ) (1 / 2 : ℂ) M k)
      have hcn := norm_nonneg (connLogCoeff (1 / 2 : ℂ) (1 / 2 : ℂ) M k)
      calc A2 * (‖y‖ ^ M * (‖connLogCoeff (1 / 2 : ℂ) (1 / 2 : ℂ) M k‖ *
            ‖connLogDigamma (1 / 2 : ℂ) (1 / 2 : ℂ) M k‖ * ‖y‖ ^ k))
          = (A2 * ‖connLogCoeff (1 / 2 : ℂ) (1 / 2 : ℂ) M k‖) *
              ‖connLogDigamma (1 / 2 : ℂ) (1 / 2 : ℂ) M k‖ * (‖y‖ ^ M * ‖y‖ ^ k) := by ring
        _ ≤ 2 ^ (M + k) * ((c0 + 8) * (((k : ℝ) + 1) * ((M : ℝ) + 1))) *
              ((1 / 4 : ℝ) ^ M * (1 / 4 : ℝ) ^ k) := by gcongr
        _ = (c0 + 8) * (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) * (((M : ℝ) + 1) * (1 / 2 : ℝ) ^ M) := by
              rw [mul_comm (2 ^ (M + k) : ℝ), mul_assoc, hpow]; ring
        _ ≤ (c0 + 8) * (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) * 1 := by gcongr
        _ = _ := mul_one _
    have heq : (A2 : ℂ) * ((-y) ^ M * T2 M y) = ∑' k : ℕ, (A2 : ℂ) * ((-y) ^ M *
        (connLogCoeff (1 / 2 : ℂ) (1 / 2 : ℂ) M k * connLogDigamma (1 / 2 : ℂ) (1 / 2 : ℂ) M k *
          y ^ k)) := by
      unfold T2
      rw [tsum_mul_left, tsum_mul_left]
    rw [heq]
    exact tsum_of_norm_bounded (hsum.hasSum.mul_left (c0 + 8)) hterm

private lemma nuOf_add_nat {α : ℝ} {m : ℕ} (hm : nuOf α = m) (j : ℕ) :
    nuOf α + (j : ℝ) = ((m + j : ℕ) : ℝ) := by
  rw [hm]; push_cast; ring

/-- The `K_singLog` integral as the singular series (real form, `|y| < 1/4`). -/
private lemma K_singLog_hasSum {α q x y : ℝ} {m : ℕ} (hm : nuOf α = m) (hα : -1 < α)
    (hy : |y| < 1 / 4) (hx : |x| < 1) :
    ∃ S2 : ℝ, HasSum (fun j : ℕ => (x * y) ^ j * (singLogPart (m + j) y).re) S2 ∧
      -K_bartky α q (1 - y) (-x * y / (1 - y)) / ((1 - y) ^ m * ((-1) ^ m * π)) =
        (singLogPart m y).re + q * S2 := by
  have hν : 0 < nuOf α := by unfold nuOf; linarith
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < m := hm ▸ hν
    exact_mod_cast this
  have hy' := abs_lt.1 hy
  have h1y : 0 < 1 - y := by linarith
  obtain ⟨S, hS, hK⟩ := K_bartky_hasSum_J (α := α) (by linarith) q (1 - y) (abs_w_lt_one hy hx)
  have hSg : ∀ M : ℕ, 1 ≤ M →
      (singLogPart M y).re = -J_bartky M (1 - y) / ((1 - y) ^ M * ((-1) ^ M * π)) := by
    intro M hM
    rw [singLogPart_eq_J_bartky' hM (by linarith) (by linarith), Complex.ofReal_re]
  have hD : (1 - y) ^ m * ((-1) ^ m * π) ≠ 0 := by
    have : ((-1 : ℝ)) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    exact mul_ne_zero (pow_ne_zero _ h1y.ne') (mul_ne_zero this Real.pi_ne_zero)
  have hreal : ∀ j : ℕ, (x * y) ^ j * (-J_bartky ((m + j : ℕ) : ℝ) (1 - y) /
      ((1 - y) ^ (m + j) * ((-1) ^ (m + j) * π))) =
      -((-x * y / (1 - y)) ^ j * J_bartky ((m + j : ℕ) : ℝ) (1 - y)) /
        ((1 - y) ^ m * ((-1) ^ m * π)) := by
    intro j
    have hm' : (-x * y) ^ j = (-1) ^ j * (x * y) ^ j := by
      rw [neg_mul, neg_pow]
    rw [pow_add, pow_add, div_pow, hm']
    have h1 : ((1 - y : ℝ)) ^ j ≠ 0 := pow_ne_zero _ h1y.ne'
    have h1' : ((1 - y : ℝ)) ^ m ≠ 0 := pow_ne_zero _ h1y.ne'
    have h2 : ((-1 : ℝ)) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2' : ((-1 : ℝ)) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    have h3 : ((-1 : ℝ)) ^ j * ((-1 : ℝ)) ^ j = 1 := by rw [← mul_pow]; norm_num
    have hπ := Real.pi_ne_zero
    generalize J_bartky ((m + j : ℕ) : ℝ) (1 - y) = J at *
    generalize ((1 - y : ℝ)) ^ j = a at *
    generalize ((-1 : ℝ)) ^ j = b at *
    generalize (x * y) ^ j = t at *
    generalize ((1 - y : ℝ)) ^ m = c at *
    generalize ((-1 : ℝ)) ^ m = s at *
    field_simp
    linear_combination (t * J) * h3
  refine ⟨-(S / ((1 - y) ^ m * ((-1) ^ m * π))), ?_, ?_⟩
  · refine (hS.div_const _).neg.congr_fun fun j => ?_
    rw [hSg _ (by omega), hreal j, neg_div, nuOf_add_nat hm j]
  · have h0 := hSg m hm1
    rw [hK, h0, hm]
    ring

/-- The analytic regular part in the logarithmic case. -/
private def Gl (p : ℝ) (m : ℕ) (z : ℂ) : ℂ :=
  Alog m z + qC p z * ∑' j : ℕ, (xC p z) ^ j * Alog (m + j) z

private lemma K_regLog_eq_re_Gl {α p : ℝ} {m : ℕ} (hm : nuOf α = m) (hα : -1 < α) (hp0 : 0 < p)
    (hp : p < 1 / 2) {y : ℝ} (hy : |y| < 1 / 4) (hx : |xChord p y| < 1) :
    K_regLog α p m y = (Gl p m y).re := by
  have hν1 : 1 < nuOf α := by unfold nuOf; linarith
  have hm2 : 2 ≤ m := by
    have : (1 : ℝ) < m := hm ▸ hν1
    have : 1 < m := by exact_mod_cast this
    omega
  have hy' := abs_lt.1 hy
  obtain ⟨C, hC⟩ := exists_norm_Alog_le
  have hC' : ∀ j z, ‖z‖ ≤ 1 / 4 → ‖Alog (m + j) z‖ ≤ C := fun j z hz => hC (m + j) (by omega) z hz
  obtain ⟨S1, hS1, hK1⟩ := K_bartky_hasSum_J (α := α) (by linarith) (qChord p y) y hx
  obtain ⟨S2, hS2, hK2⟩ := K_singLog_hasSum (q := qChord p y) hm hα hy hx
  have hJ : ∀ j : ℕ, J_bartky (nuOf α + j) y = (Alog (m + j) y).re +
      y ^ m * Real.log y * (y ^ j * (singLogPart (m + j) y).re) := by
    intro j
    rw [nuOf_add_nat hm j, J_bartky_eq_parts_log (by omega) (by linarith) (by linarith), pow_add]
    ring
  have hJ0 : J_bartky (nuOf α) y = (Alog m y).re +
      y ^ m * Real.log y * (singLogPart m y).re := by
    rw [hm, J_bartky_eq_parts_log hm2 (by linarith) (by linarith)]
  have hmain := sub_eq_reg_tsum (hJ0 := hJ0) (hJ := hJ) hS1
    (Kc := K_chord α p y) (by unfold K_chord; exact hK1) hS2 (Ks := K_singLog α p m y)
    (by unfold K_singLog; rw [← hK2])
  unfold K_regLog
  rw [show K_chord α p y - y ^ m * Real.log y * K_singLog α p m y =
    K_chord α p y - (y ^ m * Real.log y) * K_singLog α p m y by ring, hmain]
  unfold Gl
  rw [qC_ofReal hp0 hp, xC_ofReal hp0 hp, Complex.add_re, Complex.re_ofReal_mul,
    re_tsum_series (f := fun j => Alog (m + j)) hC' hx hy]

private lemma analyticAt_Gl {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) {m : ℕ} (hm : 1 ≤ m) :
    AnalyticAt ℂ (Gl p m) 0 := by
  obtain ⟨C, hC⟩ := exists_norm_Alog_le
  have hC' : ∀ j z, ‖z‖ ≤ 1 / 4 → ‖Alog (m + j) z‖ ≤ C := fun j z hz => hC (m + j) (by omega) z hz
  exact (analyticOnNhd_Alog m 0 (by simp)).add ((analyticAt_qC p).mul
    (analyticAt_xC_series hp0 hp (f := fun j => Alog (m + j))
      (fun j => analyticOnNhd_Alog _) hC'))

/-- **Odd-integer `α`**: `K = K_reg + y^m log|y| K_sing` with `K_reg` analytic at `y = 0`, on both
sides of second contact. -/
theorem analyticAt_K_regLog {α p : ℝ} {m : ℕ} (hm : nuOf α = m) (hα : -1 < α) (hp0 : 0 < p)
    (hp : p < 1 / 2) : AnalyticAt ℝ (K_regLog α p m) 0 := by
  have hm1 : 1 ≤ m := by
    have hν : 0 < nuOf α := by unfold nuOf; linarith
    have : (0 : ℝ) < m := hm ▸ hν
    exact_mod_cast this
  have hG : AnalyticAt ℂ (Gl p m) ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]; exact analyticAt_Gl hp0 hp hm1
  refine hG.re_ofReal.congr ?_
  filter_upwards [eventually_chord_small' hp0 hp] with y ⟨hy, hx⟩
  exact (K_regLog_eq_re_Gl hm hα hp0 hp hy hx).symm

theorem K_chord_eq_regLog_add_singLog (α p : ℝ) (m : ℕ) (y : ℝ) :
    K_chord α p y = K_regLog α p m y + y ^ m * Real.log y * K_singLog α p m y := by
  unfold K_regLog
  ring

end Pizzetti.Limb
