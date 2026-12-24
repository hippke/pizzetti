import Pizzetti.Ext.BandIdentity
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Item 10 (part 2): the shifted-contour trapezoid rule with residues in the interior band

Paper: `/astro/papers/pizzetti_transit/paper.tex`, Sect. 6.2, line 537: "we shift the contour
into the upper half-plane via `tan ϑ = sinh(β + iγ)`, with `γ ∈ {0.5, 0.65, 0.8}` ... the poles at
`cosh² β = x`, whose residue contributions are again subtracted in closed form. The integrand
then remains analytic within a strip of half-width `min(γ, π/2 - γ)` about the contour".
Code: `src/pizzetti/_trap.py:183-196` (comment), `rules_in` (`_trap.py:223-254`),
`band_gamma` (`_trap.py:263-276`), `blocked_band` (`_trap.py:283-318`); Julia `trap.jl`.

Notation: `F = Pizzetti.Limb.bartkyIntegrandC α q y x` (principal powers), `q = p² - z²`,
`y = 1 - k < 0`, `x ∈ (0, 1)`, `θ₀ = arccos √x` (`bartkyPoleHeight`), poles of `F` at `± i θ₀`
with residues `∓ i Q`, `Q = bartkyResidueConst α q y x`.

* `codeBandTerm_eq`: the code's node term (`b^{-(g+2)} cosh s · (r + c₀ q)`) is `F(s)`.
* `bartkyIntegrandC_neg_conj`: `F(-t + iγ) = conj F(t + iγ)`, so the code's
  `Re ∫_0^∞` is half the (real) full-line integral.
* `integral_shifted_eq`: contour shift across the branch cut and the pole:
  `∫_ℝ F(t + iγ) dt = 2 K - 2π Q [θ₀ < γ]` (checked numerically, both cases).
* `trapezoid_shifted_error`: exponential convergence of the shifted rule with the pole term.
* `abs_codeBandP_sub_P_alpha_le`: the code's `blocked_band` value converges to `P_α`.
  The code also subtracts a second term `½ A e₂/(1 - e₂)`, `e₂ = e^{-2π(θ₀+γ)/h}`, for the pole
  `-i θ₀` which lies beyond the branch line `Im = -γ` of the shifted integrand and does not
  contribute; it is a spurious but harmless `O(e^{-2π(θ₀+γ)/h})` term (≤ 4·10⁻¹⁶ relative in
  the tests), kept in the bound.
-/

noncomputable section

open MeasureTheory Real Set Filter Topology Complex

namespace Pizzetti.Ext

open Pizzetti.Exact Pizzetti.Limb

/-- `Re cosh (a + ib) = cosh a cos b` (copy of the private Bartky lemma). -/
private lemma bandRule_cosh_re (a b : ℝ) :
    (Complex.cosh (a + b * Complex.I)).re = Real.cosh a * Real.cos b := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- `Re cosh s > 0` on the strip `|Im s| < π/2`. -/
private lemma bandRule_re_cosh_pos {s : ℂ} (hs : s ∈ strip (π / 2)) :
    0 < (Complex.cosh s).re := by
  have hb : |s.im| < π / 2 := hs
  have hcos : 0 < Real.cos s.im := Real.cos_pos_of_mem_Ioo (abs_lt.mp hb)
  have h := bandRule_cosh_re s.re s.im
  rw [Complex.re_add_im] at h
  rw [h]
  exact mul_pos (Real.cosh_pos _) hcos

/-- `θ₀ = π/6` at `z = 7/10`, `p = 1/5` (`x = 3/4`): the parameter set used to show the
hypotheses below are satisfiable (`γ = 4/5`, `s = 1/2`: `|θ₀ - γ| < s < min(γ, π/2 - γ)`).

Proof plan: `unfold bartkyPoleHeight xVar`; `norm_num` to `Real.arccos (√(3/4))`;
`√(3/4) = √3/2` (`Real.sqrt_div'`, `Real.sqrt_eq_iff`), `← Real.cos_pi_div_six`,
`Real.arccos_cos` (`0 ≤ π/6 ≤ π`). -/
theorem bartkyPoleHeight_example : bartkyPoleHeight (xVar (7 / 10) (1 / 5)) = π / 6 := by
  have hx : xVar (7 / 10) (1 / 5) = (Real.sqrt 3 / 2) ^ 2 := by
    unfold xVar
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hs : Real.sqrt (xVar (7 / 10) (1 / 5)) = Real.sqrt 3 / 2 := by
    rw [hx, Real.sqrt_sq (by positivity)]
  unfold bartkyPoleHeight
  rw [hs, ← Real.cos_pi_div_six, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

/-- The code's node term is the complex Bartky integrand on the strip `|Im s| < π/2`:
`(cosh² s)^{-(α/2+2)} cosh s = cosh s^{-(α+3)}` (principal branches, `Re cosh s > 0`) and
`r + c₀ r b/(b - x) = r (1 + c₀ b/(b - x))`.

Proof plan: `Re (cosh s) > 0` on the strip (`Complex.cosh` real part
`cosh (Re s) cos (Im s)`, see `Pizzetti.Limb.cosh_mem_slitPlane`, Bartky.lean:424), so
`Complex.arg (cosh s) ∈ (-π/2, π/2)` and `log (cosh s ^ 2) = 2 log (cosh s)`
(`Complex.log_pow`-type: `Complex.cpow_nat_mul`, `Complex.cpow_def`, `Complex.log_exp`
with the imaginary-part bound); then `Complex.cpow_add` with `cosh s ≠ 0`, `cpow_one`;
`unfold codeBandTerm bartkyIntegrandC`, `ring`. -/
theorem codeBandTerm_eq (α c0 lam x : ℝ) {s : ℂ} (hs : s ∈ strip (π / 2)) :
    codeBandTerm α c0 lam x s = bartkyIntegrandC α c0 lam x s := by
  have hre : 0 < (Complex.cosh s).re := bandRule_re_cosh_pos hs
  have hc0 : Complex.cosh s ≠ 0 := fun h => by simp [h] at hre
  have harg : |Complex.arg (Complex.cosh s)| < π / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have harg' := abs_lt.mp harg
  have him : (Complex.log (Complex.cosh s) * 2).im = 2 * Complex.arg (Complex.cosh s) := by
    simp [Complex.mul_im, Complex.log_im, mul_comm]
  have h2 : Complex.cosh s ^ 2 = Complex.cosh s ^ (2 : ℂ) := by
    rw [← Complex.cpow_natCast]; norm_num
  have hm : Complex.cosh s ^ ((2 : ℂ) * (-((α : ℂ) / 2 + 2))) =
      (Complex.cosh s ^ (2 : ℂ)) ^ (-((α : ℂ) / 2 + 2)) := by
    apply Complex.cpow_mul
    · rw [him]; linarith [Real.pi_pos]
    · rw [him]; linarith [Real.pi_pos]
  have hA : (Complex.cosh s ^ 2) ^ (-((α : ℂ) / 2 + 2)) * Complex.cosh s
      = Complex.cosh s ^ (-((α : ℂ) + 3)) := by
    rw [h2, ← hm, show Complex.cosh s ^ (-((α : ℂ) + 3)) =
      Complex.cosh s ^ ((2 : ℂ) * (-((α : ℂ) / 2 + 2)) + 1) by congr 1; ring,
      Complex.cpow_add _ _ hc0, Complex.cpow_one]
  simp only [codeBandTerm, bartkyIntegrandC]
  rw [← hA]
  ring

/-- Reflection symmetry on the shifted line, `y < 0`, `0 < γ < π/2`:
`F(-t + iγ) = conj F(t + iγ)`.

Proof plan: `F` is even (`Complex.cosh_neg`, `Complex.sinh_neg`, `neg_sq`), so
`F(-t + iγ) = F(t - iγ) = F(conj (t + iγ))`; `F(conj β) = conj F(β)` because all three factors
are principal powers of numbers off `(-∞, 0]`: `cosh β` has positive real part,
`1 + y sinh² (t + iγ)` has imaginary part `y sinh(2t) sin(2γ)/2 ≠ 0` for `t ≠ 0` and equals
`1 - y sin² γ > 0` for `t = 0` (`Complex.cpow_conj` needs `arg ≠ π`); `map_div₀`, `map_add`,
`map_mul`, `Complex.conj_ofReal`, `Complex.cosh_conj`, `Complex.sinh_conj`. -/
theorem bartkyIntegrandC_neg_conj (α q : ℝ) {y x γ : ℝ} (hy : y < 0) (hγ0 : 0 < γ)
    (hγ1 : γ < π / 2) (t : ℝ) :
    bartkyIntegrandC α q y x (-(t : ℂ) + γ * I) =
      (starRingEnd ℂ) (bartkyIntegrandC α q y x ((t : ℂ) + γ * I)) := by
  have hcg : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hγ1⟩
  have hsg : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 (by linarith [Real.pi_pos])
  have hch : 0 < Real.cosh t := Real.cosh_pos t
  -- `cosh β` and `sinh β` for `β = t + iγ`
  have hA : Complex.cosh ((t : ℂ) + γ * I) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    have h := bandRule_cosh_re t γ
    rw [show (t : ℂ) + γ * I = (t : ℝ) + (γ : ℝ) * I from rfl, h]
    exact mul_pos (Real.cosh_pos _) hcg
  have hS : Complex.sinh ((t : ℂ) + γ * I) =
      ((Real.sinh t * Real.cos γ : ℝ) : ℂ) + ((Real.cosh t * Real.sin γ : ℝ) : ℂ) * I := by
    rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have hB : 1 + (y : ℂ) * Complex.sinh ((t : ℂ) + γ * I) ^ 2 ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases hst : Real.sinh t = 0
    · left
      rw [hS]
      simp only [hst, zero_mul, Complex.add_re, Complex.mul_re, pow_two, Complex.ofReal_re,
        Complex.one_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
      have hq := mul_nonneg (neg_nonneg.mpr hy.le) (mul_self_nonneg (Real.cosh t * Real.sin γ))
      nlinarith [hq]
    · right
      rw [hS]
      intro hIm
      simp only [pow_two, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.one_im] at hIm
      have h1 : Real.sinh t * Real.cos γ ≠ 0 := mul_ne_zero hst hcg.ne'
      have h2 : Real.cosh t * Real.sin γ ≠ 0 := mul_ne_zero hch.ne' hsg.ne'
      have h3 : y * (Real.sinh t * Real.cos γ) * (Real.cosh t * Real.sin γ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hy.ne h1) h2
      apply h3
      linarith
  -- conjugation of principal powers on the slit plane
  have hconj : ∀ (z : ℂ) (c : ℂ), z ∈ Complex.slitPlane →
      (starRingEnd ℂ) (z ^ c) = (starRingEnd ℂ) z ^ (starRingEnd ℂ) c := by
    intro z c hz
    have := Complex.conj_cpow z ((starRingEnd ℂ) c) (Complex.slitPlane_arg_ne_pi hz)
    rw [Complex.conj_conj] at this
    exact this.symm
  have hneg : -(t : ℂ) + γ * I = -((starRingEnd ℂ) ((t : ℂ) + γ * I)) := by
    simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hneg]
  unfold bartkyIntegrandC
  simp only [Complex.cosh_neg, Complex.sinh_neg, neg_sq, Complex.cosh_conj, Complex.sinh_conj]
  simp only [map_mul, map_add, map_div₀, map_pow, map_one, Complex.conj_ofReal]
  rw [hconj _ _ hA, hconj _ _ hB]
  simp only [map_neg, map_add, map_ofNat, Complex.conj_ofReal, map_one, map_div₀, map_mul,
    map_pow, map_sub]

/-- **Simple pole at `+ i θ₀`** with residue `-i Q`. -/
private theorem br_simplePole (α q : ℝ) {u x : ℝ} (hu0 : u < 0)
    (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (bartkyPoleHeight x * Complex.I) ∧
      g (bartkyPoleHeight x * Complex.I) = -Complex.I * bartkyResidueConst α q u x ∧
      ∀ᶠ β in 𝓝[≠] ((bartkyPoleHeight x : ℂ) * Complex.I),
        bartkyIntegrandC α q u x β = g β / (β - bartkyPoleHeight x * Complex.I) := by
  have hsx0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx1 : Real.sqrt x < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt hx0.le hx1
  have hcosθ : Real.cos (bartkyPoleHeight x) = Real.sqrt x :=
    Real.cos_arccos (by linarith) hsx1.le
  have hθpos : 0 < bartkyPoleHeight x := Real.arccos_pos.mpr hsx1
  have hθlt : bartkyPoleHeight x < π / 2 := Real.arccos_lt_pi_div_two.mpr hsx0
  have hR : 0 < 1 - u * (1 - x) := by nlinarith [mul_neg_of_neg_of_pos hu0 (sub_pos.2 hx1)]
  obtain ⟨p, hp⟩ : ∃ p : ℂ, p = (bartkyPoleHeight x : ℂ) * Complex.I := ⟨_, rfl⟩
  rw [← hp]
  have hpim : p.im = bartkyPoleHeight x := by rw [hp]; simp
  have hpstrip : p ∈ strip (π / 2) := by
    show |p.im| < π / 2
    rw [hpim, abs_of_pos hθpos]
    exact hθlt
  have hcp : Complex.cosh p = (Real.sqrt x : ℂ) := by
    rw [hp, Complex.cosh_mul_I, ← Complex.ofReal_cos, hcosθ]
  have hcp2 : Complex.cosh p ^ 2 = (x : ℂ) := by
    rw [hcp, ← Complex.ofReal_pow, Real.sq_sqrt hx0.le]
  have hsp : Complex.sinh p = (Real.sqrt (1 - x) : ℂ) * Complex.I := by
    rw [hp, Complex.sinh_mul_I, ← Complex.ofReal_sin]
    unfold bartkyPoleHeight
    rw [Real.sin_arccos, Real.sq_sqrt hx0.le]
  have e1 : (1 + (u : ℂ) * ((Real.sqrt (1 - x) : ℂ) * Complex.I) ^ 2) =
      ((1 - u * (1 - x) : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (sub_pos.mpr hx1).le]
    push_cast
    ring
  obtain ⟨E, hE⟩ : ∃ E : ℂ → ℂ, E = dslope (fun β => Complex.cosh β ^ 2 - (x : ℂ)) p :=
    ⟨_, rfl⟩
  have hDE : ∀ β : ℂ, Complex.cosh β ^ 2 - (x : ℂ) = (β - p) * E β := by
    intro β
    rw [hE]
    by_cases hβ : β = p
    · rw [hβ, sub_self, zero_mul, hcp2, sub_self]
    · rw [dslope_of_ne _ hβ, slope_def_field]
      rw [hcp2, sub_self]
      field_simp [sub_ne_zero.mpr hβ]
      ring
  have hEan : AnalyticAt ℂ E p := by
    rw [hE]
    exact AnalyticAt.dslope (by fun_prop) p
  have hEp : E p = 2 * (Real.sqrt x : ℂ) * ((Real.sqrt (1 - x) : ℂ) * Complex.I) := by
    rw [hE, dslope_same]
    have h2 : HasDerivAt (fun y => Complex.cosh y * Complex.cosh y - (x : ℂ))
        (Complex.sinh p * Complex.cosh p + Complex.cosh p * Complex.sinh p) p :=
      ((Complex.hasDerivAt_cosh p).mul (Complex.hasDerivAt_cosh p)).sub_const (x : ℂ)
    have hfun : (fun β => Complex.cosh β ^ 2 - (x : ℂ)) =
        fun y => Complex.cosh y * Complex.cosh y - (x : ℂ) := by
      funext β
      ring
    rw [hfun, h2.deriv, hcp, hsp]
    ring
  have hEne : E p ≠ 0 := by
    rw [hEp]
    refine mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hsx0.ne'))
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hx1)).ne')
        Complex.I_ne_zero)
  obtain ⟨A, hA⟩ : ∃ A : ℂ → ℂ, A = fun β => Complex.cosh β ^ (-((α : ℂ) + 3)) *
      (1 + (u : ℂ) * Complex.sinh β ^ 2) ^ (-(1 / 2 : ℂ)) := ⟨_, rfl⟩
  have hfA : ∀ β, bartkyIntegrandC α q u x β =
      A β * (1 + (q : ℂ) * Complex.cosh β ^ 2 / (Complex.cosh β ^ 2 - (x : ℂ))) := by
    intro β
    rw [hA]
    unfold bartkyIntegrandC
    ring
  have hAan : AnalyticAt ℂ A p := by
    rw [hA]
    exact (AnalyticAt.cpow Complex.analyticAt_cosh analyticAt_const
        (cosh_mem_slitPlane hpstrip)).mul
      (AnalyticAt.cpow (by fun_prop) analyticAt_const
        (by rw [hsp, e1]; exact Complex.ofReal_mem_slitPlane.2 hR))
  have hAp : A p = ((Real.sqrt x) ^ (-(α + 3)) * (1 - u * (1 - x)) ^ (-(1 / 2 : ℝ)) : ℝ) := by
    rw [hA]
    dsimp only
    rw [hcp, hsp]
    have ex1 : -((α : ℂ) + 3) = ((-(α + 3) : ℝ) : ℂ) := by push_cast; ring
    have ex2 : (-(1 / 2 : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [e1, ex1, ex2, ← Complex.ofReal_cpow hsx0.le, ← Complex.ofReal_cpow hR.le,
      Complex.ofReal_mul]
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = fun β => (β - p) * A β +
      A β * ((q : ℂ) * Complex.cosh β ^ 2) / E β := ⟨_, rfl⟩
  have hgan : AnalyticAt ℂ g p := by
    rw [hg]
    exact ((by fun_prop : AnalyticAt ℂ (fun β : ℂ => β - p) p).mul hAan).add
      ((hAan.mul (by fun_prop)).div hEan hEne)
  have hgv : g (p) = -Complex.I * bartkyResidueConst α q u x := by
    have hR' : (1 - u * (1 - x)) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 - u * (1 - x)))⁻¹ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hR.le]
    have hkey : (Real.sqrt x) ^ (-(α + 3)) * x = x ^ (-((α + 2) / 2)) * Real.sqrt x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
      have h1 : x ^ ((1 / 2 : ℝ) * (-(α + 3))) * x = x ^ ((1 / 2 : ℝ) * (-(α + 3)) + 1) := by
        rw [Real.rpow_add hx0, Real.rpow_one]
      rw [h1, show (1 / 2 : ℝ) * (-(α + 3)) + 1 = -((α + 2) / 2) + 1 / 2 by ring,
        Real.rpow_add hx0]
    have hreal : (Real.sqrt x) ^ (-(α + 3)) * (1 - u * (1 - x)) ^ (-(1 / 2 : ℝ)) * (q * x) =
        2 * Real.sqrt x * Real.sqrt (1 - x) * bartkyResidueConst α q u x := by
      rw [bartkyResidueConst, hR', Real.sqrt_mul (sub_pos.mpr hx1).le]
      have hsR : Real.sqrt (1 - u * (1 - x)) ≠ 0 := (Real.sqrt_pos.mpr hR).ne'
      have hs1 : Real.sqrt (1 - x) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hx1)).ne'
      have hsx : Real.sqrt x ≠ 0 := hsx0.ne'
      field_simp
      linear_combination q * hkey
    have hden : (2 * (Real.sqrt x : ℂ) * ((Real.sqrt (1 - x) : ℂ) * Complex.I)) ≠ 0 := by
      rw [← hEp]
      exact hEne
    rw [hg]
    dsimp only
    rw [sub_self, zero_mul, zero_add, hAp, hEp, hcp2, div_eq_iff hden]
    have hc : (((Real.sqrt x) ^ (-(α + 3)) * (1 - u * (1 - x)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((q : ℂ) * (x : ℂ)) =
        ((2 * Real.sqrt x * Real.sqrt (1 - x) * bartkyResidueConst α q u x : ℝ) : ℂ) := by
      rw [← hreal]
      push_cast
      ring
    rw [hc]
    push_cast
    linear_combination (2 * (Real.sqrt x : ℂ) * (Real.sqrt (1 - x) : ℂ) *
      (bartkyResidueConst α q u x : ℂ)) * Complex.I_sq
  refine ⟨g, hgan, hgv, ?_⟩
  refine eventually_nhdsWithin_of_forall (fun β hβ => ?_)
  have hβ' : β ≠ p := hβ
  rw [hfA β, hg]
  dsimp only
  rw [hDE β]
  by_cases hEβ : E β = 0
  · rw [hEβ]
    simp [sub_ne_zero.mpr hβ']
  · field_simp [sub_ne_zero.mpr hβ', hEβ]

/-- `1 + y sinh² β` lies in the slit plane for `y < 0`, `0 < Im β < π/2`. -/
private lemma br_one_add_mem_slitPlane {y : ℝ} (hy : y < 0) {β : ℂ} (h0 : 0 < β.im)
    (h1 : β.im < π / 2) : 1 + (y : ℂ) * Complex.sinh β ^ 2 ∈ Complex.slitPlane := by
  suffices H : ∀ t γ : ℝ, 0 < γ → γ < π / 2 →
      1 + (y : ℂ) * Complex.sinh ((t : ℂ) + γ * I) ^ 2 ∈ Complex.slitPlane by
    have := H β.re β.im h0 h1
    rwa [Complex.re_add_im] at this
  intro t γ hγ0 hγ1
  have hcg : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hγ1⟩
  have hsg : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 (by linarith [Real.pi_pos])
  have hch : 0 < Real.cosh t := Real.cosh_pos t
  have hS : Complex.sinh ((t : ℂ) + γ * I) =
      ((Real.sinh t * Real.cos γ : ℝ) : ℂ) + ((Real.cosh t * Real.sin γ : ℝ) : ℂ) * I := by
    rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [Complex.mem_slitPlane_iff]
  by_cases hst : Real.sinh t = 0
  · left
    rw [hS]
    simp only [hst, zero_mul, Complex.add_re, Complex.mul_re, pow_two, Complex.ofReal_re,
      Complex.one_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
    have hq := mul_nonneg (neg_nonneg.mpr hy.le) (mul_self_nonneg (Real.cosh t * Real.sin γ))
    nlinarith [hq]
  · right
    rw [hS]
    intro hIm
    simp only [pow_two, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.one_im] at hIm
    have h1 : Real.sinh t * Real.cos γ ≠ 0 := mul_ne_zero hst hcg.ne'
    have h2 : Real.cosh t * Real.sin γ ≠ 0 := mul_ne_zero hch.ne' hsg.ne'
    have h3 : y * (Real.sinh t * Real.cos γ) * (Real.cosh t * Real.sin γ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hy.ne h1) h2
    apply h3
    linarith

/-- Holomorphy of the integrand on the open upper half strip away from the pole. -/
private lemma br_differentiableOn (α q : ℝ) {y x : ℝ} (hy : y < 0) (hx0 : 0 < x) (hx1 : x < 1) :
    DifferentiableOn ℂ (bartkyIntegrandC α q y x)
      ({β : ℂ | 0 < β.im ∧ β.im < π / 2} \ {(bartkyPoleHeight x : ℂ) * Complex.I}) := by
  intro β hβ
  have hβ1 : 0 < β.im ∧ β.im < π / 2 := hβ.1
  have hβp : β ≠ (bartkyPoleHeight x : ℂ) * Complex.I := hβ.2
  have hβs : β ∈ strip (π / 2) := by
    show |β.im| < π / 2
    rw [abs_of_pos hβ1.1]
    exact hβ1.2
  have hne : Complex.cosh β ^ 2 - (x : ℂ) ≠ 0 := by
    intro h
    have h' : Complex.cosh β ^ 2 = x := sub_eq_zero.mp h
    rcases (cosh_sq_eq_iff hx0 hx1 hβs).mp h' with h1 | h1
    · exact hβp h1
    · have him := congrArg Complex.im h1
      have hθ := Real.arccos_nonneg (Real.sqrt x)
      simp only [Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] at him
      unfold bartkyPoleHeight at him
      linarith [hβ1.1]
  apply DifferentiableAt.differentiableWithinAt
  have hcosh : DifferentiableAt ℂ Complex.cosh β := Complex.differentiable_cosh β
  have hsinh : DifferentiableAt ℂ Complex.sinh β := Complex.differentiable_sinh β
  have h1 : DifferentiableAt ℂ (fun β => Complex.cosh β ^ (-((α : ℂ) + 3))) β :=
    DifferentiableAt.cpow hcosh (differentiableAt_const _) (cosh_mem_slitPlane hβs)
  have h2 : DifferentiableAt ℂ (fun β => (1 + (y : ℂ) * Complex.sinh β ^ 2) ^ (-(1 / 2 : ℂ))) β :=
    DifferentiableAt.cpow ((differentiableAt_const _).add
      ((differentiableAt_const _).mul (hsinh.pow 2)))
      (differentiableAt_const _) (br_one_add_mem_slitPlane hy hβ1.1 hβ1.2)
  have h3 : DifferentiableAt ℂ
      (fun β => 1 + (q : ℂ) * Complex.cosh β ^ 2 / (Complex.cosh β ^ 2 - (x : ℂ))) β :=
    (differentiableAt_const _).add (((differentiableAt_const _).mul (hcosh.pow 2)).div
      ((hcosh.pow 2).sub (differentiableAt_const _)) hne)
  unfold bartkyIntegrandC
  exact (h1.mul h2).mul h3

/-- Lower bound for `‖cosh β‖` on `|Im β| ≤ m < π/2`. -/
private lemma br_norm_cosh_ge {β : ℂ} {m : ℝ} (hm : |β.im| ≤ m) (hm2 : m < π / 2) :
    Real.cos m * Real.cosh β.re ≤ ‖Complex.cosh β‖ := by
  have hcos : Real.cos m ≤ Real.cos β.im := by
    rw [← Real.cos_abs β.im]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hm
  have hre : (Complex.cosh β).re = Real.cosh β.re * Real.cos β.im := by
    have h := bandRule_cosh_re β.re β.im
    rwa [Complex.re_add_im] at h
  calc Real.cos m * Real.cosh β.re ≤ Real.cosh β.re * Real.cos β.im := by
        nlinarith [Real.cosh_pos β.re]
    _ = (Complex.cosh β).re := hre.symm
    _ ≤ ‖Complex.cosh β‖ := Complex.re_le_norm _

/-- Exponential decay of the integrand on `|Im β| ≤ m < π/2`, in the form
`‖F β‖ ≤ K cosh(Re β)^{-(α+3)}` for `|Re β| ≥ R`. -/
private lemma br_norm_F_le (α q : ℝ) {y x : ℝ} (hα : -3 < α) (hy : y < 0) (hx0 : 0 < x)
    {m : ℝ} (hm0 : 0 ≤ m) (hm : m < π / 2) :
    ∃ K R : ℝ, 0 ≤ K ∧ ∀ β : ℂ, |β.im| ≤ m → R ≤ |β.re| →
      ‖bartkyIntegrandC α q y x β‖ ≤ K * Real.cosh β.re ^ (-(α + 3)) := by
  have hcm : 0 < Real.cos m := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hm⟩
  set B : ℝ := max (2 * x) ((2 - y) / (-y)) with hB
  have hev : ∀ᶠ T : ℝ in atTop, B ≤ (Real.cos m * Real.cosh T) ^ 2 := by
    have h1 : Tendsto (fun T : ℝ => Real.cos m * Real.cosh T) atTop atTop :=
      tendsto_atTop_mono (fun T => mul_le_mul_of_nonneg_left (by
        simp only [id]
        rw [Real.cosh_eq]
        nlinarith [Real.add_one_le_exp T, Real.exp_pos (-T)]) hcm.le)
        (Tendsto.const_mul_atTop hcm ((tendsto_atTop_add_const_right _ 1
          tendsto_id).atTop_div_const (by norm_num : (0 : ℝ) < 2)))
    filter_upwards [h1.eventually_ge_atTop (max 1 B)] with T hT
    have h1' : 1 ≤ Real.cos m * Real.cosh T := le_trans (le_max_left _ _) hT
    have hB' : B ≤ Real.cos m * Real.cosh T := le_trans (le_max_right _ _) hT
    nlinarith
  obtain ⟨R, hR⟩ := eventually_atTop.mp hev
  refine ⟨Real.cos m ^ (-(α + 3)) * (1 + 2 * |q|), R, by positivity, fun β hβm hβR => ?_⟩
  have hg := br_norm_cosh_ge hβm hm
  have hg0 : 0 < Real.cos m * Real.cosh β.re := mul_pos hcm (Real.cosh_pos _)
  have hBg : B ≤ (Real.cos m * Real.cosh β.re) ^ 2 := by
    have := hR |β.re| hβR
    rwa [Real.cosh_abs] at this
  have hc2 : B ≤ ‖Complex.cosh β‖ ^ 2 :=
    hBg.trans (pow_le_pow_left₀ hg0.le hg 2)
  have hcpos : 0 < ‖Complex.cosh β‖ := lt_of_lt_of_le hg0 hg
  have hB1 : 2 * x ≤ ‖Complex.cosh β‖ ^ 2 := (le_max_left _ _).trans hc2
  have hB2 : (2 - y) / (-y) ≤ ‖Complex.cosh β‖ ^ 2 := (le_max_right _ _).trans hc2
  have hy' : 0 < -y := neg_pos.mpr hy
  -- factor 1
  have f1 : ‖Complex.cosh β ^ (-((α : ℂ) + 3))‖ ≤
      Real.cos m ^ (-(α + 3)) * Real.cosh β.re ^ (-(α + 3)) := by
    have e : -((α : ℂ) + 3) = ((-(α + 3) : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_cpow_real, ← Real.mul_rpow hcm.le (Real.cosh_pos _).le]
    exact Real.rpow_le_rpow_of_nonpos hg0 hg (by linarith)
  -- factor 2
  have hζ : 1 ≤ ‖1 + (y : ℂ) * Complex.sinh β ^ 2‖ := by
    have e : (y : ℂ) * Complex.cosh β ^ 2 =
        (1 + (y : ℂ) * Complex.sinh β ^ 2) - ((1 - y : ℝ) : ℂ) := by
      have := Complex.cosh_sq β
      push_cast
      rw [this]
      ring
    have h1 : ‖(y : ℂ) * Complex.cosh β ^ 2‖ ≤ ‖1 + (y : ℂ) * Complex.sinh β ^ 2‖ + (1 - y) := by
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonpos hy.le] at h1
    have h2 : 2 - y ≤ -y * ‖Complex.cosh β‖ ^ 2 := by
      have := (div_le_iff₀ hy').mp hB2
      linarith
    linarith
  have f2 : ‖(1 + (y : ℂ) * Complex.sinh β ^ 2) ^ (-(1 / 2 : ℂ))‖ ≤ 1 := by
    have e : (-(1 / 2 : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_cpow_real]
    exact Real.rpow_le_one_of_one_le_of_nonpos hζ (by norm_num)
  -- factor 3
  have f3 : ‖1 + (q : ℂ) * Complex.cosh β ^ 2 / (Complex.cosh β ^ 2 - (x : ℂ))‖ ≤
      1 + 2 * |q| := by
    have hd : ‖Complex.cosh β‖ ^ 2 / 2 ≤ ‖Complex.cosh β ^ 2 - (x : ℂ)‖ := by
      have h := norm_sub_norm_le (Complex.cosh β ^ 2) (x : ℂ)
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0.le] at h
      linarith
    have hdpos : 0 < ‖Complex.cosh β ^ 2 - (x : ℂ)‖ := lt_of_lt_of_le (by positivity) hd
    have h1 : ‖(q : ℂ) * Complex.cosh β ^ 2 / (Complex.cosh β ^ 2 - (x : ℂ))‖ ≤ 2 * |q| := by
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        div_le_iff₀ hdpos]
      nlinarith [abs_nonneg q]
    calc _ ≤ ‖(1 : ℂ)‖ + ‖(q : ℂ) * Complex.cosh β ^ 2 / (Complex.cosh β ^ 2 - (x : ℂ))‖ :=
          norm_add_le _ _
      _ ≤ 1 + 2 * |q| := by rw [norm_one]; linarith
  unfold bartkyIntegrandC
  rw [norm_mul, norm_mul]
  have n1 := norm_nonneg (Complex.cosh β ^ (-((α : ℂ) + 3)))
  have n2 := norm_nonneg ((1 + (y : ℂ) * Complex.sinh β ^ 2) ^ (-(1 / 2 : ℂ)))
  have n3 := norm_nonneg (1 + (q : ℂ) * Complex.cosh β ^ 2 / (Complex.cosh β ^ 2 - (x : ℂ)))
  calc _ ≤ (Real.cos m ^ (-(α + 3)) * Real.cosh β.re ^ (-(α + 3))) * 1 * (1 + 2 * |q|) := by
        gcongr
    _ = _ := by ring

private lemma br_cosh_rpow_le {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    Real.cosh t ^ (-s) ≤ 2 ^ s * Real.exp (-s * |t|) := by
  have h : Real.exp |t| / 2 ≤ Real.cosh t := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    nlinarith [Real.exp_pos (-|t|)]
  have hpos : 0 < Real.exp |t| / 2 := by positivity
  calc Real.cosh t ^ (-s) ≤ (Real.exp |t| / 2) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos hpos h (by linarith)
    _ = 2 ^ s * Real.exp (-s * |t|) := by
        rw [Real.div_rpow (Real.exp_pos _).le (by norm_num), ← Real.exp_mul,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
        ring_nf

private lemma br_exp_le_poly {s : ℝ} (hs : 0 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → Real.exp (-s * t) ≤ c * (1 + t) ^ (-(2 : ℝ)) := by
  set κ : ℝ := min 1 (min (s / 2) (s ^ 2 / 2)) with hκdef
  have hκ : 0 < κ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκ2 : κ ≤ s / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hκ3 : κ ≤ s ^ 2 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨κ⁻¹, inv_pos.2 hκ, fun t ht => ?_⟩
  have h1 := Real.quadratic_le_exp_of_nonneg (mul_nonneg hs.le ht)
  have h2 : κ * (1 + t) ^ 2 ≤ Real.exp (s * t) := by
    have a1 : 2 * κ * t ≤ s * t := mul_le_mul_of_nonneg_right (by linarith) ht
    have a2 : κ * t ^ 2 ≤ (s * t) ^ 2 / 2 := by
      have := mul_le_mul_of_nonneg_right hκ3 (sq_nonneg t)
      nlinarith
    nlinarith
  have h3 : 0 < κ * (1 + t) ^ 2 := by positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_two, show -s * t = -(s * t) by ring,
    Real.exp_neg]
  rw [show κ⁻¹ * ((1 + t) ^ 2)⁻¹ = (κ * (1 + t) ^ 2)⁻¹ by rw [mul_inv]]
  exact inv_anti₀ h3 h2

/-- Polynomial decay of the integrand on `|Im β| ≤ m < π/2`. -/
private lemma br_hdec (α q : ℝ) {y x : ℝ} (hα : -3 < α) (hy : y < 0) (hx0 : 0 < x)
    {m : ℝ} (hm0 : 0 ≤ m) (hm : m < π / 2) :
    ∃ C R : ℝ, ∀ β : ℂ, |β.im| ≤ m → R ≤ |β.re| →
      ‖bartkyIntegrandC α q y x β‖ ≤ C * (1 + |β.re|) ^ (-(2 : ℝ)) := by
  obtain ⟨K, R, hK, hKR⟩ := br_norm_F_le α q hα hy hx0 hm0 hm
  obtain ⟨c, hc, hcb⟩ := br_exp_le_poly (by linarith : 0 < α + 3)
  refine ⟨K * (2 ^ (α + 3) * c), R, fun β hβm hβR => ?_⟩
  refine (hKR β hβm hβR).trans ?_
  have h1 := br_cosh_rpow_le (by linarith : 0 ≤ α + 3) β.re
  have h2 := hcb |β.re| (abs_nonneg _)
  calc K * Real.cosh β.re ^ (-(α + 3)) ≤ K * (2 ^ (α + 3) * Real.exp (-(α + 3) * |β.re|)) :=
        mul_le_mul_of_nonneg_left h1 hK
    _ ≤ K * (2 ^ (α + 3) * (c * (1 + |β.re|) ^ (-(2 : ℝ)))) := by
        gcongr
    _ = _ := by ring

/-- General form of `trapezoid_shifted_error`. -/
private theorem br_trapezoid (α q : ℝ) {y x γ s : ℝ} (hα : -3 < α) (hy : y < 0) (hx0 : 0 < x)
    (hx1 : x < 1) (hγ0 : 0 < γ) (hγ1 : γ < π / 2) (hγθ : γ ≠ bartkyPoleHeight x)
    (hs1 : |bartkyPoleHeight x - γ| < s) (hs2 : s < γ) (hs3 : s < π / 2 - γ) :
    ∃ C : ℝ, ∀ h : ℝ, 0 < h →
      ‖trapezoidSum (fun w => bartkyIntegrandC α q y x (w + γ * I)) h -
          (∫ t : ℝ, bartkyIntegrandC α q y x ((t : ℂ) + γ * I)) -
          poleCorrection h (((bartkyPoleHeight x - γ : ℝ) : ℂ) * I)
            (-I * bartkyResidueConst α q y x)‖ ≤
        C / (Real.exp (2 * π * s / h) - 1) := by
  set θ := bartkyPoleHeight x with hθ
  set a : ℝ := min γ (π / 2 - γ) with ha
  have ha0 : 0 < a := lt_min hγ0 (by linarith)
  have hsa : s < a := lt_min hs2 hs3
  have hs0 : 0 < s := lt_of_le_of_lt (abs_nonneg _) hs1
  set f : ℂ → ℂ := fun w => bartkyIntegrandC α q y x (w + γ * I) with hf
  set p0 : ℂ := ((θ - γ : ℝ) : ℂ) * I with hp0
  set M : ℝ := max (∫ t : ℝ, ‖f (t + (s : ℂ) * I)‖)
    (∫ t : ℝ, ‖f (t + ((-s : ℝ) : ℂ) * I)‖) with hM
  refine ⟨2 * M, fun h hh => ?_⟩
  have hp0im : p0.im = θ - γ := by simp [hp0]
  have hθγ : θ - γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hγθ)
  have hP : ∀ p ∈ ({p0} : Finset ℂ), p.im ≠ 0 ∧ |p.im| < a := by
    intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    rw [hp0im]
    exact ⟨hθγ, lt_trans hs1 hsa⟩
  have hpoleim : ∀ w : ℂ, |w.im| < a → 0 < (w + γ * I).im ∧ (w + γ * I).im < π / 2 := by
    intro w hw
    have h1 := abs_lt.mp hw
    have h2 : a ≤ γ := min_le_left _ _
    have h3 : a ≤ π / 2 - γ := min_le_right _ _
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    constructor <;> linarith [h1.1, h1.2]
  have hf_diff : DifferentiableOn ℂ f (strip a \ (({p0} : Finset ℂ) : Set ℂ)) := by
    have hcomp := (br_differentiableOn α q hy hx0 hx1).comp
      ((differentiableOn_id.add_const ((γ : ℂ) * I)) :
        DifferentiableOn ℂ (fun w : ℂ => w + γ * I) (strip a \ (({p0} : Finset ℂ) : Set ℂ)))
      (fun w hw => by
        refine ⟨hpoleim w hw.1, ?_⟩
        intro hwe
        apply hw.2
        rw [Finset.coe_singleton, Set.mem_singleton_iff]
        have : w + γ * I = (θ : ℂ) * I := hwe
        rw [hp0]
        push_cast
        linear_combination this)
    exact hcomp
  have hpole : ∀ p ∈ ({p0} : Finset ℂ), ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      g p = (fun _ => -I * (bartkyResidueConst α q y x : ℂ)) p ∧
      ∀ᶠ z in 𝓝[≠] p, f z = g z / (z - p) := by
    intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    obtain ⟨g, hga, hgv, hgev⟩ := br_simplePole α q hy hx0 hx1
    have hshift : p0 + γ * I = (θ : ℂ) * I := by rw [hp0]; push_cast; ring
    refine ⟨fun w => g (w + γ * I), ?_, ?_, ?_⟩
    · have h1 : AnalyticAt ℂ (fun w : ℂ => w + γ * I) p0 := by fun_prop
      exact hga.comp_of_eq h1 hshift
    · show g (p0 + γ * I) = _
      rw [hshift]
      exact hgv
    · have hT : Tendsto (fun w : ℂ => w + γ * I) (𝓝[≠] p0) (𝓝[≠] ((θ : ℂ) * I)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun w : ℂ => w + γ * I) (𝓝 p0) (𝓝 (p0 + γ * I)) :=
            (continuous_id.add continuous_const).tendsto p0
          rw [hshift] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with w hw hwe
          apply hw
          rw [Set.mem_singleton_iff]
          have : w + γ * I = (θ : ℂ) * I := hwe
          rw [hp0]
          push_cast
          linear_combination this
      filter_upwards [hT.eventually hgev] with w hw
      have e : w + γ * I - (θ : ℂ) * I = w - p0 := by rw [hp0]; push_cast; ring
      simp only [hf]
      rw [hw, e]
  have hdec : ∀ a' < a, ∃ C b R : ℝ, 1 < b ∧ ∀ z : ℂ, |z.im| ≤ a' → R ≤ |z.re| →
      ‖f z‖ ≤ C * (1 + |z.re|) ^ (-b) := by
    intro a' ha'
    have hm : γ + a' < π / 2 := by
      have : a ≤ π / 2 - γ := min_le_right _ _
      linarith
    by_cases ha'0 : 0 ≤ a'
    · obtain ⟨C, R, hCR⟩ := br_hdec α q hα hy hx0 (by linarith : 0 ≤ γ + a') hm
      refine ⟨C, 2, R, by norm_num, fun z hz hzR => ?_⟩
      have := hCR (z + γ * I) ?_ (by simpa using hzR)
      · simpa [hf] using this
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
          Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
        calc |z.im + γ| ≤ |z.im| + |γ| := abs_add_le _ _
          _ ≤ γ + a' := by rw [abs_of_pos hγ0]; linarith
    · exact ⟨0, 2, 0, by norm_num, fun z hz _ =>
        absurd (lt_of_le_of_lt (abs_nonneg z.im) (lt_of_le_of_lt hz (not_le.mp ha'0)))
          (lt_irrefl _)⟩
  have hsP : ∀ p ∈ ({p0} : Finset ℂ), |p.im| < s := by
    intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    rw [hp0im]
    exact hs1
  have key := norm_trapezoidSum_sub_integral_sub_poleCorrection_le_of_height (f := f) (a := a)
    (M := M) (h := h) (s := s) ha0 hh (P := {p0})
    (r := fun _ => -I * (bartkyResidueConst α q y x : ℂ)) hP hf_diff hpole hdec hs0 hsa hsP
    (le_max_left _ _) (le_max_right _ _)
  simpa [hf, hp0] using key

/-- `cosh^{-s}` is integrable on the half line for `s > 0` (`cosh β ≥ e^β / 2`). -/
private lemma br_integrableOn_cosh_rpow_neg {s : ℝ} (hs : 0 < s) :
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

/-- Zero of `1 + u sinh²`: `sinh β* = 1/√(-u)`. -/
private def br_betaStar (u : ℝ) : ℝ := Real.arsinh (1 / Real.sqrt (-u))

private lemma br_sinh_betaStar {u : ℝ} (_hu : u < 0) :
    Real.sinh (br_betaStar u) = 1 / Real.sqrt (-u) := by
  unfold br_betaStar; exact Real.sinh_arsinh _

private lemma br_betaStar_pos {u : ℝ} (hu : u < 0) : 0 < br_betaStar u := by
  unfold br_betaStar
  exact Real.arsinh_pos_iff.2 (by have := Real.sqrt_pos.2 (neg_pos.2 hu); positivity)

/-- `1 + u sinh² β = (-u) sinh(β* + β) sinh(β* - β)`. -/
private lemma br_one_add_mul_sinh_sq_eq {u : ℝ} (hu : u < 0) (β : ℝ) :
    1 + u * Real.sinh β ^ 2 =
      (-u) * (Real.sinh (br_betaStar u + β) * Real.sinh (br_betaStar u - β)) := by
  have hs : Real.sinh (br_betaStar u) ^ 2 = 1 / (-u) := by
    rw [br_sinh_betaStar hu, div_pow, Real.sq_sqrt (neg_pos.2 hu).le]; simp
  have h : Real.sinh (br_betaStar u + β) * Real.sinh (br_betaStar u - β) =
      Real.sinh (br_betaStar u) ^ 2 - Real.sinh β ^ 2 := by
    rw [Real.sinh_add, Real.sinh_sub]
    have := Real.cosh_sq (br_betaStar u)
    have := Real.cosh_sq β
    nlinarith
  rw [h, hs]
  have : u ≠ 0 := hu.ne
  field_simp
  ring

private lemma br_abs_le_abs_sinh (x : ℝ) : |x| ≤ |Real.sinh x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.2 h)]
    exact Real.self_le_sinh_iff.2 h
  · rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.2 h), ← Real.sinh_neg]
    exact Real.self_le_sinh_iff.2 (by linarith)

/-- `|β - c|^{-1/2}` is integrable on bounded intervals. -/
private lemma br_integrableOn_abs_sub_rpow (c T : ℝ) (hc : 0 < c) (hT : c < T) :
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

private lemma br_cosh_rpow_neg_le_one {s : ℝ} (hs : 0 ≤ s) (β : ℝ) : Real.cosh β ^ (-s) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (Real.one_le_cosh β) (by linarith)

private lemma br_abs_G_eq {u : ℝ} (hu : u < 0) {β : ℝ} (hβ : 0 ≤ β) :
    |1 + u * Real.sinh β ^ 2| =
      (-u) * (Real.sinh (br_betaStar u + β) * |Real.sinh (br_betaStar u - β)|) := by
  have hb := br_betaStar_pos hu
  rw [br_one_add_mul_sinh_sq_eq hu, abs_mul, abs_mul, abs_of_pos (neg_pos.2 hu),
    abs_of_nonneg (Real.sinh_nonneg_iff.2 (by linarith))]

/-- Lower bound `|G β| ≥ L |β - β*|` for `β ≥ 0`, `G = 1 + u sinh²`. -/
private lemma br_abs_G_ge {u : ℝ} (hu : u < 0) {β : ℝ} (hβ : 0 ≤ β) :
    (-u) * Real.sinh (br_betaStar u) * |β - br_betaStar u| ≤ |1 + u * Real.sinh β ^ 2| := by
  rw [br_abs_G_eq hu hβ]
  have hb := br_betaStar_pos hu
  have h1 : Real.sinh (br_betaStar u) ≤ Real.sinh (br_betaStar u + β) :=
    Real.sinh_le_sinh.2 (by linarith)
  have h2 : |β - br_betaStar u| ≤ |Real.sinh (br_betaStar u - β)| := by
    rw [abs_sub_comm]; exact br_abs_le_abs_sinh _
  have h3 : 0 ≤ Real.sinh (br_betaStar u) := Real.sinh_nonneg_iff.2 hb.le
  have h4 : 0 < -u := neg_pos.2 hu
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h4.le
  exact mul_le_mul h1 h2 (abs_nonneg _) (h3.trans h1)

private lemma br_abs_G_ge_far {u : ℝ} (hu : u < 0) {β : ℝ} (hβ : br_betaStar u + 1 ≤ β) :
    (-u) * Real.sinh (br_betaStar u) * Real.sinh 1 ≤ |1 + u * Real.sinh β ^ 2| := by
  have hb := br_betaStar_pos hu
  rw [br_abs_G_eq hu (by linarith)]
  have h1 : Real.sinh (br_betaStar u) ≤ Real.sinh (br_betaStar u + β) :=
    Real.sinh_le_sinh.2 (by linarith)
  have h2 : Real.sinh 1 ≤ |Real.sinh (br_betaStar u - β)| := by
    rw [← abs_neg, ← Real.sinh_neg, abs_of_nonneg (Real.sinh_nonneg_iff.2 (by linarith))]
    exact Real.sinh_le_sinh.2 (by linarith)
  have h3 : 0 ≤ Real.sinh (br_betaStar u) := Real.sinh_nonneg_iff.2 hb.le
  have h4 : 0 < -u := neg_pos.2 hu
  have h5 : 0 ≤ Real.sinh 1 := Real.sinh_nonneg_iff.2 (by norm_num)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h4.le
  exact mul_le_mul h1 h2 h5 (h3.trans h1)

/-- The integrable singularity of the truncated Bartky integrand. -/
private lemma br_integrableOn_cosh_mul_abs_G_rpow {s u : ℝ} (hs : 0 < s) (hu : u < 0) :
    IntegrableOn (fun β : ℝ => Real.cosh β ^ (-s) * |1 + u * Real.sinh β ^ 2| ^ (-(1 / 2 : ℝ)))
      (Set.Ioi 0) := by
  have hb := br_betaStar_pos hu
  set bs := br_betaStar u with hbs
  set L := (-u) * Real.sinh bs with hL
  have hLpos : 0 < L := by
    have : 0 < Real.sinh bs := Real.sinh_pos_iff.2 hb
    exact mul_pos (neg_pos.2 hu) this
  have hmeas : Measurable fun β : ℝ =>
      Real.cosh β ^ (-s) * |1 + u * Real.sinh β ^ 2| ^ (-(1 / 2 : ℝ)) := by
    refine (Real.continuous_cosh.rpow_const fun _ => Or.inl (Real.cosh_pos _).ne').measurable.mul ?_
    exact (((continuous_const.add (continuous_const.mul
      (Real.continuous_sinh.pow 2))).abs).measurable).pow_const _
  have hsub : Set.Ioi (0 : ℝ) ⊆ Set.Ioc 0 (bs + 1) ∪ Set.Ioi (bs + 1) := by
    intro β hβ
    rcases le_or_gt β (bs + 1) with h | h
    · exact Or.inl ⟨hβ, h⟩
    · exact Or.inr h
  refine IntegrableOn.mono_set (IntegrableOn.union ?_ ?_) hsub
  · -- near the zero
    have hint := (br_integrableOn_abs_sub_rpow bs (bs + 1) hb
      (by linarith)).const_mul (L ^ (-(1 / 2 : ℝ)))
    refine Integrable.mono' hint hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun β hβ => ?_)
    have hβ0 : 0 ≤ β := hβ.1.le
    rw [Real.norm_of_nonneg (by positivity)]
    have hcs : Real.cosh β ^ (-s) ≤ 1 := br_cosh_rpow_neg_le_one hs.le β
    have hcs0 : 0 ≤ Real.cosh β ^ (-s) := (Real.rpow_pos_of_pos (Real.cosh_pos β) _).le
    by_cases hβb : β = bs
    · have hG0 : |1 + u * Real.sinh β ^ 2| = 0 := by
        rw [br_abs_G_eq hu hβ0, hβb, hbs, sub_self, Real.sinh_zero]; simp
      rw [hG0, Real.zero_rpow (by norm_num), mul_zero]
      positivity
    · have hpos : 0 < |β - bs| := abs_pos.2 (sub_ne_zero.2 hβb)
      have hge := br_abs_G_ge hu hβ0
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
    refine Integrable.mono' ((br_integrableOn_cosh_rpow_neg hs).mono_set ?_ |>.const_mul
      ((L * Real.sinh 1) ^ (-(1 / 2 : ℝ)))) hmeas.aestronglyMeasurable ?_
    · intro β hβ
      exact lt_trans (by linarith : (0 : ℝ) < bs + 1) hβ
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun β hβ => ?_)
      have hβ' : bs + 1 ≤ β := le_of_lt hβ
      have hcs0 : 0 ≤ Real.cosh β ^ (-s) := (Real.rpow_pos_of_pos (Real.cosh_pos β) _).le
      rw [Real.norm_of_nonneg (by positivity)]
      have hge := br_abs_G_ge_far hu hβ'
      rw [← hbs, ← hL] at hge
      have h1 : |1 + u * Real.sinh β ^ 2| ^ (-(1 / 2 : ℝ)) ≤ (L * Real.sinh 1) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hLs hge (by norm_num)
      calc Real.cosh β ^ (-s) * |1 + u * Real.sinh β ^ 2| ^ (-(1 / 2 : ℝ))
          ≤ Real.cosh β ^ (-s) * (L * Real.sinh 1) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 hcs0
        _ = _ := mul_comm _ _


/-- Weak polynomial decay on the real line, continuous, gives integrability. -/
private lemma br_integrable_of_weak_decay {g : ℝ → ℂ} (hg : Continuous g) {C b R : ℝ} (hb : 1 < b)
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



/-- **Shift identity.** Shift a function `G` holomorphic in the closed horizontal band
`t₁ ≤ Im z ≤ t₂` off the finite set `P` of poles (all strictly inside the band) from the line
`Im = t₁` to the line `Im = t₂`; the difference is `2πi` times the sum of residues. -/
private lemma br_shift_identity {G : ℂ → ℂ} {t₁ t₂ : ℝ} {P : Finset ℂ} (ht : t₁ ≤ t₂)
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
    refine br_integrable_of_weak_decay (C := C) (b := b) (R := R₀) hcont hb fun x hx => ?_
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


private lemma br_meromorphic_residue (α q : ℝ) {y x : ℝ} (hy : y < 0) (hx0 : 0 < x)
    (hx1 : x < 1) :
    MeromorphicAt (bartkyIntegrandC α q y x) ((bartkyPoleHeight x : ℂ) * I) ∧
      TauCeti.Contour.residue (bartkyIntegrandC α q y x) ((bartkyPoleHeight x : ℂ) * I) =
        -I * (bartkyResidueConst α q y x : ℂ) := by
  obtain ⟨g, hga, hgv, hgev⟩ := br_simplePole α q hy hx0 hx1
  have hfH : ∀ᶠ z in 𝓝[≠] ((bartkyPoleHeight x : ℂ) * I),
      bartkyIntegrandC α q y x z =
        (z - (bartkyPoleHeight x : ℂ) * I) ^ (-1 : ℤ) • g z := by
    filter_upwards [hgev, self_mem_nhdsWithin] with z hz hzp
    have hzp' : z - (bartkyPoleHeight x : ℂ) * I ≠ 0 := sub_ne_zero.mpr hzp
    simp only [hz, zpow_neg_one, smul_eq_mul]
    field_simp
  refine ⟨MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mpr ⟨-1, g, hga, hfH⟩, ?_⟩
  rw [TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (n := -1) le_rfl hga hfH]
  simpa using hgv

/-- Contour shift between two horizontal lines in the open upper half strip. -/
private lemma br_shift (α q : ℝ) {y x σ₁ σ₂ : ℝ} (hα : -3 < α) (hy : y < 0) (hx0 : 0 < x)
    (hx1 : x < 1) (h0 : 0 < σ₁) (h12 : σ₁ ≤ σ₂) (h2 : σ₂ < π / 2)
    (hθ1 : bartkyPoleHeight x ≠ σ₁) (hθ2 : bartkyPoleHeight x ≠ σ₂) :
    (∫ t : ℝ, bartkyIntegrandC α q y x ((t : ℂ) + σ₁ * I)) -
        (∫ t : ℝ, bartkyIntegrandC α q y x ((t : ℂ) + σ₂ * I)) =
      (if σ₁ < bartkyPoleHeight x ∧ bartkyPoleHeight x < σ₂ then
        ((2 * π * bartkyResidueConst α q y x : ℝ) : ℂ) else 0) := by
  set θ := bartkyPoleHeight x with hθ
  have hdiff := br_differentiableOn α q hy hx0 hx1
  have hdec : ∃ C b R : ℝ, 1 < b ∧ ∀ z : ℂ, |z.im| ≤ max |σ₁| |σ₂| → R ≤ |z.re| →
      ‖bartkyIntegrandC α q y x z‖ ≤ C * (1 + |z.re|) ^ (-b) := by
    have hm : max |σ₁| |σ₂| < π / 2 := by
      rw [abs_of_pos h0, abs_of_pos (by linarith)]
      exact max_lt (by linarith) h2
    obtain ⟨C, R, hCR⟩ := br_hdec α q hα hy hx0 (le_trans (abs_nonneg _) (le_max_left _ _)) hm
    exact ⟨C, 2, R, by norm_num, hCR⟩
  by_cases hmid : σ₁ < θ ∧ θ < σ₂
  · simp only [hmid, and_self, ↓reduceIte]
    have hP : ∀ p ∈ ({(θ : ℂ) * I} : Finset ℂ), σ₁ < p.im ∧ p.im < σ₂ := by
      intro p hp
      rw [Finset.mem_singleton] at hp
      subst hp
      simpa using hmid
    have hsub1 : {z : ℂ | σ₁ ≤ z.im ∧ z.im ≤ σ₂} \ (({(θ : ℂ) * I} : Finset ℂ) : Set ℂ) ⊆
        {β : ℂ | 0 < β.im ∧ β.im < π / 2} \ {(θ : ℂ) * I} := by
      intro z hz
      refine ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ?_⟩
      intro hzz
      apply hz.2
      simpa using hzz
    have hsub2 : {z : ℂ | σ₁ < z.im ∧ z.im < σ₂} \ (({(θ : ℂ) * I} : Finset ℂ) : Set ℂ) ⊆
        {β : ℂ | 0 < β.im ∧ β.im < π / 2} \ {(θ : ℂ) * I} := by
      intro z hz
      refine ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ?_⟩
      intro hzz
      apply hz.2
      simpa using hzz
    obtain ⟨hmer, hres⟩ := br_meromorphic_residue α q hy hx0 hx1
    have h := br_shift_identity (G := bartkyIntegrandC α q y x) (P := {(θ : ℂ) * I}) h12 hP
      (hdiff.mono hsub1).continuousOn (hdiff.mono hsub2)
      (fun p hp => by rw [Finset.mem_singleton] at hp; subst hp; exact hmer) hdec
    rw [h, Finset.sum_singleton, hres]
    push_cast
    linear_combination (2 * (π : ℂ) * (bartkyResidueConst α q y x : ℂ)) * Complex.I_sq * (-1)
  · simp only [hmid, ↓reduceIte]
    have hθout : θ < σ₁ ∨ σ₂ < θ := by
      by_contra hcon
      push Not at hcon
      apply hmid
      exact ⟨lt_of_le_of_ne hcon.1 (Ne.symm hθ1), lt_of_le_of_ne hcon.2 hθ2⟩
    have hP : ∀ p ∈ (∅ : Finset ℂ), σ₁ < p.im ∧ p.im < σ₂ := by simp
    have hsub1 : {z : ℂ | σ₁ ≤ z.im ∧ z.im ≤ σ₂} \ (((∅ : Finset ℂ)) : Set ℂ) ⊆
        {β : ℂ | 0 < β.im ∧ β.im < π / 2} \ {(θ : ℂ) * I} := by
      intro z hz
      refine ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ?_⟩
      intro hzz
      have : z.im = θ := by
        rw [Set.mem_singleton_iff.mp hzz]; simp
      rcases hθout with h | h <;> linarith [hz.1.1, hz.1.2]
    have hsub2 : {z : ℂ | σ₁ < z.im ∧ z.im < σ₂} \ (((∅ : Finset ℂ)) : Set ℂ) ⊆
        {β : ℂ | 0 < β.im ∧ β.im < π / 2} \ {(θ : ℂ) * I} := by
      intro z hz
      refine ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ?_⟩
      intro hzz
      have : z.im = θ := by
        rw [Set.mem_singleton_iff.mp hzz]; simp
      rcases hθout with h | h <;> linarith [hz.1.1, hz.1.2]
    have h := br_shift_identity (G := bartkyIntegrandC α q y x) (P := ∅) h12 hP
      (hdiff.mono hsub1).continuousOn (hdiff.mono hsub2)
      (fun p hp => absurd hp (Finset.notMem_empty p)) hdec
    rw [h]
    simp

private lemma br_continuous_line (α q : ℝ) {y x δ : ℝ} (hy : y < 0) (hx0 : 0 < x) (hx1 : x < 1)
    (h0 : 0 < δ) (h1 : δ < π / 2) (hθ : bartkyPoleHeight x ≠ δ) :
    Continuous fun t : ℝ => bartkyIntegrandC α q y x ((t : ℂ) + δ * I) := by
  refine (br_differentiableOn α q hy hx0 hx1).continuousOn.comp_continuous (by fun_prop)
    (fun t => ⟨⟨by simpa using h0, by simpa using h1⟩, ?_⟩)
  intro hzz
  have := congrArg Complex.im hzz
  simp at this
  exact hθ this.symm

private lemma br_integrable_line (α q : ℝ) {y x δ : ℝ} (hα : -3 < α) (hy : y < 0) (hx0 : 0 < x)
    (hx1 : x < 1) (h0 : 0 < δ) (h1 : δ < π / 2) (hθ : bartkyPoleHeight x ≠ δ) :
    Integrable fun t : ℝ => bartkyIntegrandC α q y x ((t : ℂ) + δ * I) := by
  obtain ⟨C, R, hCR⟩ := br_hdec α q hα hy hx0 h0.le h1
  refine br_integrable_of_weak_decay (br_continuous_line α q hy hx0 hx1 h0 h1 hθ)
    (C := C) (b := 2) (R := R) (by norm_num) fun t ht => ?_
  have := hCR ((t : ℂ) + δ * I) (by simp [abs_of_pos h0]) (by simpa using ht)
  simpa using this

/-- The line integral is real and equals twice the integral of the real part over `t > 0`. -/
private lemma br_line_integral (α q : ℝ) {y x δ : ℝ} (hα : -3 < α) (hy : y < 0) (hx0 : 0 < x)
    (hx1 : x < 1) (h0 : 0 < δ) (h1 : δ < π / 2) (hθ : bartkyPoleHeight x ≠ δ) :
    ∫ t : ℝ, bartkyIntegrandC α q y x ((t : ℂ) + δ * I) =
      ((2 * ∫ t in Set.Ioi (0 : ℝ), (bartkyIntegrandC α q y x ((t : ℂ) + δ * I)).re : ℝ) : ℂ) := by
  set g : ℝ → ℂ := fun t => bartkyIntegrandC α q y x ((t : ℂ) + δ * I) with hg
  have hconj : ∀ t : ℝ, g (-t) = (starRingEnd ℂ) (g t) := by
    intro t
    have := bartkyIntegrandC_neg_conj α q (x := x) hy h0 h1 t
    simp only [hg]
    push_cast
    exact this
  have hint : Integrable g := br_integrable_line α q hα hy hx0 hx1 h0 h1 hθ
  have hJ : (starRingEnd ℂ) (∫ t, g t) = ∫ t, g t := by
    rw [← integral_conj]
    simp_rw [← hconj]
    exact integral_neg_eq_self g volume
  have hJre : (((∫ t, g t).re : ℝ) : ℂ) = ∫ t, g t := Complex.conj_eq_iff_re.mp hJ
  have hre : (∫ t, g t).re = ∫ t, (g t).re := by
    have := integral_re hint
    simpa using this.symm
  have hev : ∫ t, (g |t|).re = ∫ t, (g t).re := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, hconj, Complex.conj_re]
  have h2 := integral_comp_abs (f := fun t => (g t).re)
  rw [← hJre, hre, ← hev, h2]

/-- `sinh (t + δ i)` in rectangular form. -/
private lemma br_sinh_eq (t δ : ℝ) :
    Complex.sinh ((t : ℂ) + δ * I) =
      ((Real.sinh t * Real.cos δ : ℝ) : ℂ) + ((Real.cosh t * Real.sin δ : ℝ) : ℂ) * I := by
  rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

/-- Lower bound for the modulus of `1 + y sinh² β` on the strip `0 ≤ Im β ≤ δ₀`, `Re β ≥ 0`:
it is at least `cos δ₀ |1 + y sinh² (Re β)|` (the zero does not move into the strip). -/
private lemma br_zeta_lower {y : ℝ} (hy : y < 0) {t δ δ₀ : ℝ} (ht : 0 ≤ t) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ δ₀) (hδ₀ : δ₀ < π / 2) :
    Real.cos δ₀ * |1 + y * Real.sinh t ^ 2| ≤
      ‖1 + (y : ℂ) * Complex.sinh ((t : ℂ) + δ * I) ^ 2‖ := by
  set l : ℝ := Real.sqrt (-y) with hl
  have hl0 : 0 < l := Real.sqrt_pos.mpr (neg_pos.mpr hy)
  have hl2 : l ^ 2 = -y := Real.sq_sqrt (neg_pos.mpr hy).le
  set s : ℂ := Complex.sinh ((t : ℂ) + δ * I) with hs
  have hsh : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr ht
  have hcδ : Real.cos δ₀ ≤ Real.cos δ :=
    Real.cos_le_cos_of_nonneg_of_le_pi hδ0 (by linarith [Real.pi_pos]) hδ
  have hcδ1 : Real.cos δ ≤ 1 := Real.cos_le_one δ
  have hcδ0 : 0 < Real.cos δ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hδ0, hδ], hδ₀⟩
  have hfac : 1 + (y : ℂ) * s ^ 2 = (1 - (l : ℂ) * s) * (1 + (l : ℂ) * s) := by
    have : (l : ℂ) ^ 2 = -(y : ℂ) := by exact_mod_cast hl2
    linear_combination (s ^ 2) * this
  have hre : s.re = Real.sinh t * Real.cos δ := by
    rw [hs, br_sinh_eq t δ, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im]
    ring
  have him : s.im = Real.cosh t * Real.sin δ := by
    rw [hs, br_sinh_eq t δ, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, Complex.I_re]
    ring
  have hsn : Real.sinh t ≤ ‖s‖ := by
    have h1 : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h2 : Real.sinh t ^ 2 ≤ ‖s‖ ^ 2 := by
      rw [h1, hre, him]
      have := Real.sin_sq_add_cos_sq δ
      have := Real.cosh_sq t
      nlinarith [sq_nonneg (Real.sin δ), sq_nonneg (Real.sinh t * Real.sin δ),
        sq_nonneg (Real.sinh t * Real.cos δ)]
    by_contra hcon
    push Not at hcon
    nlinarith [norm_nonneg s]
  -- the factor `1 + l s`
  have hA : Real.cos δ * (1 + l * Real.sinh t) ≤ ‖1 + (l : ℂ) * s‖ := by
    have h1 : (1 + (l : ℂ) * s).re ≤ ‖1 + (l : ℂ) * s‖ := Complex.re_le_norm _
    have h2 : (1 + (l : ℂ) * s).re = 1 + l * (Real.sinh t * Real.cos δ) := by
      simp [hre]
    rw [h2] at h1
    nlinarith [mul_nonneg hl0.le hsh, hcδ1,
      mul_nonneg hl0.le (mul_nonneg hsh (sub_nonneg.mpr hcδ1))]
  -- the factor `1 - l s`
  have hB : |1 - l * Real.sinh t| ≤ ‖1 - (l : ℂ) * s‖ := by
    rcases le_or_gt 0 (1 - l * Real.sinh t) with ha | ha
    · rw [abs_of_nonneg ha]
      have h1 : (1 - (l : ℂ) * s).re ≤ ‖1 - (l : ℂ) * s‖ := Complex.re_le_norm _
      have h2 : (1 - (l : ℂ) * s).re = 1 - l * (Real.sinh t * Real.cos δ) := by
        simp [hre]
      rw [h2] at h1
      nlinarith [mul_nonneg hl0.le (mul_nonneg hsh (sub_nonneg.mpr hcδ1))]
    · rw [abs_of_neg ha]
      have h1 := norm_sub_norm_le ((l : ℂ) * s) 1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl0.le, norm_one] at h1
      rw [norm_sub_rev] at h1
      nlinarith [mul_le_mul_of_nonneg_left hsn hl0.le]
  have hGeq : 1 + y * Real.sinh t ^ 2 = (1 - l * Real.sinh t) * (1 + l * Real.sinh t) := by
    have : y = -l ^ 2 := by linarith
    rw [this]; ring
  have hpos : 0 < 1 + l * Real.sinh t := by nlinarith [mul_nonneg hl0.le hsh]
  rw [hfac, norm_mul, hGeq, abs_mul, abs_of_pos hpos]
  calc Real.cos δ₀ * (|1 - l * Real.sinh t| * (1 + l * Real.sinh t))
      ≤ |1 - l * Real.sinh t| * (Real.cos δ * (1 + l * Real.sinh t)) := by
        have := mul_le_mul_of_nonneg_right hcδ hpos.le
        nlinarith [abs_nonneg (1 - l * Real.sinh t)]
    _ ≤ ‖1 - (l : ℂ) * s‖ * ‖1 + (l : ℂ) * s‖ :=
        mul_le_mul hB hA (mul_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
          (by linarith [Real.pi_pos, hδ0]) (by linarith [hδ, hδ₀])) (by linarith)) (norm_nonneg _)

private lemma br_cosh_eq (t δ : ℝ) :
    Complex.cosh ((t : ℂ) + δ * I) =
      ((Real.cosh t * Real.cos δ : ℝ) : ℂ) + ((Real.sinh t * Real.sin δ : ℝ) : ℂ) * I := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

/-- Uniform bound for the rational factor near the real axis (for `δ₀ < θ₀`, `δ₀ ≤ π/4`). -/
private lemma br_W_le (q : ℝ) {x δ δ₀ : ℝ} (t : ℝ) (hx0 : 0 < x) (hδ0 : 0 ≤ δ) (hδ : δ ≤ δ₀)
    (hδ₀ : δ₀ ≤ π / 4) (hm : x < Real.cos δ₀ ^ 2) :
    ‖1 + (q : ℂ) * Complex.cosh ((t : ℂ) + δ * I) ^ 2 /
        (Complex.cosh ((t : ℂ) + δ * I) ^ 2 - (x : ℂ))‖ ≤
      1 + |q| + |q| * x / (Real.cos δ₀ ^ 2 - x) := by
  set c : ℂ := Complex.cosh ((t : ℂ) + δ * I) with hc
  set m : ℝ := Real.cos δ₀ ^ 2 - x with hmdef
  have hm0 : 0 < m := by rw [hmdef]; linarith
  have hre : c.re = Real.cosh t * Real.cos δ := by
    rw [hc, br_cosh_eq t δ, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im]
    ring
  have him : c.im = Real.sinh t * Real.sin δ := by
    rw [hc, br_cosh_eq t δ, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, Complex.I_re]
    ring
  have hcosδ : Real.cos δ₀ ≤ Real.cos δ :=
    Real.cos_le_cos_of_nonneg_of_le_pi hδ0 (by linarith [Real.pi_pos]) hδ
  have hcosδ₀ : 0 ≤ Real.cos δ₀ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [Real.pi_pos, hδ0, hδ]) (by linarith [Real.pi_pos])
  have hc2δ : 0 ≤ Real.cos (2 * δ) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [Real.pi_pos, hδ0]) (by linarith [Real.pi_pos])
  have hre2 : (c ^ 2 - (x : ℂ)).re = Real.cosh t ^ 2 * Real.cos δ ^ 2 -
      Real.sinh t ^ 2 * Real.sin δ ^ 2 - x := by
    rw [Complex.sub_re, pow_two, Complex.mul_re, hre, him, Complex.ofReal_re]
    ring
  have hlow : m ≤ (c ^ 2 - (x : ℂ)).re := by
    rw [hre2]
    have h1 := Real.cosh_sq t
    have h2 := Real.cos_two_mul δ
    have h3 := Real.sin_sq_add_cos_sq δ
    have h4 : Real.cos δ₀ ^ 2 ≤ Real.cos δ ^ 2 := pow_le_pow_left₀ hcosδ₀ hcosδ 2
    have h5 : 0 ≤ Real.sinh t ^ 2 * Real.cos (2 * δ) := mul_nonneg (sq_nonneg _) hc2δ
    rw [hmdef]
    nlinarith
  have hne : c ^ 2 - (x : ℂ) ≠ 0 := by
    intro h
    rw [h] at hlow
    simp at hlow
    linarith
  have hnorm : m ≤ ‖c ^ 2 - (x : ℂ)‖ := hlow.trans (Complex.re_le_norm _)
  have hid : 1 + (q : ℂ) * c ^ 2 / (c ^ 2 - (x : ℂ)) =
      (1 + (q : ℂ)) + (q : ℂ) * (x : ℂ) / (c ^ 2 - (x : ℂ)) := by
    field_simp
    ring
  rw [hid]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(1 : ℂ) + (q : ℂ)‖ ≤ 1 + |q| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖(q : ℂ) * (x : ℂ) / (c ^ 2 - (x : ℂ))‖ ≤ |q| * x / m := by
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg hx0.le]
    exact div_le_div_of_nonneg_left (by positivity) hm0 hnorm
  linarith

/-- Pointwise domination of the integrand on `t ≥ 0`, `0 ≤ Im ≤ δ₀`. -/
private lemma br_F_dom (α q : ℝ) {y x δ δ₀ t : ℝ} (hα : -3 < α) (hy : y < 0) (hx0 : 0 < x)
    (ht : 0 ≤ t) (hδ0 : 0 ≤ δ) (hδ : δ ≤ δ₀) (hδ₀ : δ₀ ≤ π / 4) (hm : x < Real.cos δ₀ ^ 2)
    (hG : 1 + y * Real.sinh t ^ 2 ≠ 0) :
    ‖bartkyIntegrandC α q y x ((t : ℂ) + δ * I)‖ ≤
      (Real.cos δ₀ ^ (-(α + 3)) * Real.cos δ₀ ^ (-(1 / 2 : ℝ)) *
          (1 + |q| + |q| * x / (Real.cos δ₀ ^ 2 - x))) *
        (Real.cosh t ^ (-(α + 3)) * |1 + y * Real.sinh t ^ 2| ^ (-(1 / 2 : ℝ))) := by
  have hδ₀2 : δ₀ < π / 2 := by linarith [Real.pi_pos]
  have hcδ₀ : 0 < Real.cos δ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hδ0, hδ], hδ₀2⟩
  have hβim : |(((t : ℂ) + δ * I)).im| ≤ δ₀ := by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
      Complex.I_re, mul_zero, add_zero, zero_add, Complex.ofReal_re]
    rw [abs_of_nonneg hδ0]; exact hδ
  have hg := br_norm_cosh_ge hβim hδ₀2
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.I_im, mul_one, Complex.ofReal_im, sub_zero, add_zero] at hg
  have hg0 : 0 < Real.cos δ₀ * Real.cosh t := mul_pos hcδ₀ (Real.cosh_pos _)
  have f1 : ‖Complex.cosh ((t : ℂ) + δ * I) ^ (-((α : ℂ) + 3))‖ ≤
      Real.cos δ₀ ^ (-(α + 3)) * Real.cosh t ^ (-(α + 3)) := by
    have e : -((α : ℂ) + 3) = ((-(α + 3) : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_cpow_real, ← Real.mul_rpow hcδ₀.le (Real.cosh_pos _).le]
    exact Real.rpow_le_rpow_of_nonpos hg0 hg (by linarith)
  have hlow := br_zeta_lower hy ht hδ0 hδ hδ₀2
  have hGabs : 0 < |1 + y * Real.sinh t ^ 2| := abs_pos.mpr hG
  have hlowpos : 0 < Real.cos δ₀ * |1 + y * Real.sinh t ^ 2| := mul_pos hcδ₀ hGabs
  have f2 : ‖(1 + (y : ℂ) * Complex.sinh ((t : ℂ) + δ * I) ^ 2) ^ (-(1 / 2 : ℂ))‖ ≤
      Real.cos δ₀ ^ (-(1 / 2 : ℝ)) * |1 + y * Real.sinh t ^ 2| ^ (-(1 / 2 : ℝ)) := by
    have e : (-(1 / 2 : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_cpow_real, ← Real.mul_rpow hcδ₀.le hGabs.le]
    exact Real.rpow_le_rpow_of_nonpos hlowpos hlow (by norm_num)
  have f3 := br_W_le q t hx0 hδ0 hδ hδ₀ hm
  unfold bartkyIntegrandC
  rw [norm_mul, norm_mul]
  have n1 := norm_nonneg (Complex.cosh ((t : ℂ) + δ * I) ^ (-((α : ℂ) + 3)))
  have n2 := norm_nonneg ((1 + (y : ℂ) * Complex.sinh ((t : ℂ) + δ * I) ^ 2) ^ (-(1 / 2 : ℂ)))
  have n3 := norm_nonneg (1 + (q : ℂ) * Complex.cosh ((t : ℂ) + δ * I) ^ 2 /
    (Complex.cosh ((t : ℂ) + δ * I) ^ 2 - (x : ℂ)))
  calc _ ≤ (Real.cos δ₀ ^ (-(α + 3)) * Real.cosh t ^ (-(α + 3))) *
        (Real.cos δ₀ ^ (-(1 / 2 : ℝ)) * |1 + y * Real.sinh t ^ 2| ^ (-(1 / 2 : ℝ))) *
        (1 + |q| + |q| * x / (Real.cos δ₀ ^ 2 - x)) := by gcongr
    _ = _ := by ring

/-- Pointwise boundary values of `Re F(t + iδ)` as `δ → 0+`, `t > 0`, off the branch point. -/
private lemma br_tendsto_re (α q : ℝ) {y x t : ℝ} (hy : y < 0) (hx0 : 0 < x) (hx1 : x < 1)
    (ht : 0 < t) (hG : 1 + y * Real.sinh t ^ 2 ≠ 0) :
    Tendsto (fun δ : ℝ => (bartkyIntegrandC α q y x ((t : ℂ) + δ * I)).re) (𝓝[>] 0)
      (𝓝 (bartkyIntegrand α q y x t)) := by
  have hc : 0 < Real.cosh t := Real.cosh_pos t
  have hc1 : 1 ≤ Real.cosh t := Real.one_le_cosh t
  set R : ℂ → ℂ := fun β => Complex.cosh β ^ (-((α : ℂ) + 3)) *
    (1 + (q : ℂ) * Complex.cosh β ^ 2 / (Complex.cosh β ^ 2 - (x : ℂ))) with hRdef
  set Z : ℂ → ℂ := fun β => 1 + (y : ℂ) * Complex.sinh β ^ 2 with hZdef
  have hF : ∀ β, bartkyIntegrandC α q y x β = R β * Z β ^ (-(1 / 2 : ℂ)) := by
    intro β
    simp only [bartkyIntegrandC, hRdef, hZdef]
    ring
  have hcosh_t : Complex.cosh (t : ℂ) = ((Real.cosh t : ℝ) : ℂ) := (Complex.ofReal_cosh t).symm
  have hsinh_t : Complex.sinh (t : ℂ) = ((Real.sinh t : ℝ) : ℂ) := (Complex.ofReal_sinh t).symm
  have hne : Complex.cosh (t : ℂ) ^ 2 - (x : ℂ) ≠ 0 := by
    rw [hcosh_t]
    have : ((Real.cosh t : ℝ) : ℂ) ^ 2 - (x : ℂ) = ((Real.cosh t ^ 2 - x : ℝ) : ℂ) := by
      push_cast; ring
    rw [this]
    exact Complex.ofReal_ne_zero.mpr (by nlinarith)
  have hRcont : ContinuousAt R (t : ℂ) := by
    have hcosh : DifferentiableAt ℂ Complex.cosh (t : ℂ) := Complex.differentiable_cosh _
    have hslit : Complex.cosh (t : ℂ) ∈ Complex.slitPlane := by
      rw [hcosh_t]
      exact Complex.ofReal_mem_slitPlane.2 hc
    have h1 : DifferentiableAt ℂ (fun β : ℂ => Complex.cosh β ^ (-((α : ℂ) + 3))) (t : ℂ) :=
      DifferentiableAt.cpow hcosh (differentiableAt_const _) hslit
    have h2 : DifferentiableAt ℂ
        (fun β : ℂ => 1 + (q : ℂ) * Complex.cosh β ^ 2 / (Complex.cosh β ^ 2 - (x : ℂ))) (t : ℂ) :=
      (differentiableAt_const _).add (((differentiableAt_const _).mul (hcosh.pow 2)).div
        ((hcosh.pow 2).sub (differentiableAt_const _)) hne)
    exact (h1.mul h2).continuousAt
  have hR0 : R (t : ℂ) = ((Real.cosh t ^ (-(α + 3)) *
      (1 + q * Real.cosh t ^ 2 / (Real.cosh t ^ 2 - x)) : ℝ) : ℂ) := by
    simp only [hRdef]
    rw [hcosh_t]
    have ex1 : -((α : ℂ) + 3) = ((-(α + 3) : ℝ) : ℂ) := by push_cast; ring
    rw [ex1, ← Complex.ofReal_cpow hc.le]
    push_cast
    ring
  have hZ0 : Z (t : ℂ) = ((1 + y * Real.sinh t ^ 2 : ℝ) : ℂ) := by
    simp only [hZdef]
    rw [hsinh_t]
    push_cast
    ring
  have harg : Tendsto (fun δ : ℝ => (t : ℂ) + δ * I) (𝓝[>] 0) (𝓝 (t : ℂ)) := by
    have hcont : Continuous fun δ : ℝ => (t : ℂ) + δ * I := by fun_prop
    have := hcont.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hRlim : Tendsto (fun δ : ℝ => R ((t : ℂ) + δ * I)) (𝓝[>] 0) (𝓝 (R (t : ℂ))) :=
    hRcont.tendsto.comp harg
  have hZlim : Tendsto (fun δ : ℝ => Z ((t : ℂ) + δ * I)) (𝓝[>] 0) (𝓝 (Z (t : ℂ))) := by
    have hZc : Continuous Z := by
      simp only [hZdef]
      fun_prop
    exact hZc.continuousAt.tendsto.comp harg
  set a : ℝ := 1 + y * Real.sinh t ^ 2 with ha
  set r0 : ℝ := Real.cosh t ^ (-(α + 3)) * (1 + q * Real.cosh t ^ 2 / (Real.cosh t ^ 2 - x))
    with hr0
  rcases lt_or_gt_of_ne hG with hneg | hpos
  · -- beyond the branch point: the boundary value is purely imaginary
    have hIm : ∀ᶠ δ : ℝ in 𝓝[>] 0, (Z ((t : ℂ) + δ * I)).im < 0 := by
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (by linarith [Real.pi_pos] :
        (0 : ℝ) < π / 2)] with δ hδ hδ2
      have hδ0 : (0 : ℝ) < δ := hδ
      have hs := br_sinh_eq t δ
      have hsin : 0 < Real.sin δ :=
        Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [hδ2.2, Real.pi_pos])
      have hcos : 0 < Real.cos δ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hδ2.2, Real.pi_pos], hδ2.2⟩
      have hsh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
      simp only [hZdef]
      rw [hs]
      simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_re, pow_two, Complex.one_im]
      nlinarith [mul_pos (mul_pos hsh hcos) (mul_pos hc hsin), mul_pos (neg_pos.mpr hy)
        (mul_pos (mul_pos hsh hcos) (mul_pos hc hsin))]
    have hz' : Tendsto (fun δ : ℝ => Z ((t : ℂ) + δ * I)) (𝓝[>] 0)
        (𝓝[{z : ℂ | z.im < 0}] (a : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hIm⟩
      rw [hZ0] at hZlim
      exact hZlim
    have hlog := (Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := (a : ℂ))
      (by simpa using hneg) (by simp)).comp hz'
    set c : ℂ := -(1 / 2 : ℂ) with hcdef
    set L0 : ℂ := ((Real.log ‖(a : ℂ)‖ : ℝ) : ℂ) - (π : ℂ) * I with hL0
    have hexp := (Complex.continuous_exp.tendsto (L0 * c)).comp (hlog.mul_const c)
    have hprod := hRlim.mul hexp
    have hre := (Complex.continuous_re.tendsto _).comp hprod
    have hlim : (R (t : ℂ) * Complex.exp (L0 * c)).re = 0 := by
      rw [hR0, Complex.re_ofReal_mul, Complex.exp_re]
      have : (L0 * c).im = π / 2 := by
        simp [hL0, hcdef]
        ring
      rw [this, Real.cos_pi_div_two, mul_zero, mul_zero]
    have hbk : bartkyIntegrand α q y x t = 0 := by
      unfold bartkyIntegrand
      rw [Real.sqrt_eq_zero_of_nonpos hneg.le]
      simp
    rw [hbk]
    rw [hlim] at hre
    refine hre.congr' ?_
    filter_upwards [hIm] with δ hδ
    have hnz : Z ((t : ℂ) + δ * I) ≠ 0 := by
      intro h; rw [h] at hδ; simp at hδ
    simp only [Function.comp]
    rw [hF, Complex.cpow_def_of_ne_zero hnz]
  · -- before the branch point: continuity
    have hapos : (0 : ℝ) < a := hpos
    have hcpow := (continuousAt_cpow_const (b := -(1 / 2 : ℂ))
      (Complex.ofReal_mem_slitPlane.2 hapos)).tendsto.comp (hZ0 ▸ hZlim)
    have hprod := hRlim.mul hcpow
    have hre := (Complex.continuous_re.tendsto _).comp hprod
    have e : (R (t : ℂ) * ((a : ℂ) ^ (-(1 / 2 : ℂ)))).re = bartkyIntegrand α q y x t := by
      have e1 : (a : ℂ) ^ (-(1 / 2 : ℂ)) = ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
        have := Complex.ofReal_cpow hapos.le (-(1 / 2 : ℝ))
        push_cast at this
        rw [← this]
      rw [hR0, e1, ← Complex.ofReal_mul, Complex.ofReal_re]
      unfold bartkyIntegrand
      rw [Real.rpow_neg hapos.le, ← Real.sqrt_eq_rpow]
      rw [← ha]
      simp only [hr0]
      ring
    rw [e] at hre
    refine hre.congr' ?_
    filter_upwards with δ
    simp only [Function.comp]
    rw [hF]

private lemma br_G_ne {y : ℝ} (hy : y < 0) {t : ℝ} (ht : 0 ≤ t) (hne : t ≠ br_betaStar y) :
    1 + y * Real.sinh t ^ 2 ≠ 0 := by
  intro h
  have h1 := br_abs_G_eq hy ht
  rw [h, abs_zero] at h1
  have hb := br_betaStar_pos hy
  have hpos : 0 < Real.sinh (br_betaStar y + t) := Real.sinh_pos_iff.mpr (by linarith)
  have hy' : 0 < -y := neg_pos.mpr hy
  have h2 : |Real.sinh (br_betaStar y - t)| = 0 := by
    have := h1.symm
    rcases mul_eq_zero.mp this with h3 | h3
    · exact absurd h3 hy'.ne'
    · rcases mul_eq_zero.mp h3 with h4 | h4
      · exact absurd h4 hpos.ne'
      · exact h4
  have h3 : Real.sinh (br_betaStar y - t) = 0 := abs_eq_zero.mp h2
  exact hne (by linarith [Real.sinh_eq_zero.mp h3])

/-- The half-line integrals of `Re F(t + iδ)` converge to `K_bartky` as `δ → 0+`. -/
private lemma br_tendsto_half (α q : ℝ) {y x : ℝ} (hα : -3 < α) (hy : y < 0) (hx0 : 0 < x)
    (hx1 : x < 1) :
    Tendsto (fun δ : ℝ => ∫ t in Set.Ioi (0 : ℝ),
        (bartkyIntegrandC α q y x ((t : ℂ) + δ * I)).re) (𝓝[>] 0)
      (𝓝 (K_bartky α q y x)) := by
  set θ := bartkyPoleHeight x with hθ
  have hsx0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx1 : Real.sqrt x < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt hx0.le hx1
  have hθpos : 0 < θ := Real.arccos_pos.mpr hsx1
  have hθlt : θ < π / 2 := Real.arccos_lt_pi_div_two.mpr hsx0
  have hcosθ : Real.cos θ = Real.sqrt x := Real.cos_arccos (by linarith) hsx1.le
  set δ₀ : ℝ := min θ (π / 4) / 2 with hδ₀
  have hδ₀pos : 0 < δ₀ := by
    rw [hδ₀]; have := lt_min hθpos (by linarith [Real.pi_pos] : (0 : ℝ) < π / 4); linarith
  have hδ₀θ : δ₀ < θ := by
    rw [hδ₀]; have := min_le_left θ (π / 4); linarith
  have hδ₀4 : δ₀ ≤ π / 4 := by
    rw [hδ₀]; have := min_le_right θ (π / 4); linarith [Real.pi_pos]
  have hm : x < Real.cos δ₀ ^ 2 := by
    have h1 : Real.cos θ < Real.cos δ₀ :=
      Real.cos_lt_cos_of_nonneg_of_le_pi_div_two hδ₀pos.le hθlt.le hδ₀θ
    rw [hcosθ] at h1
    have h2 := Real.sq_sqrt hx0.le
    nlinarith
  set Cd : ℝ := Real.cos δ₀ ^ (-(α + 3)) * Real.cos δ₀ ^ (-(1 / 2 : ℝ)) *
    (1 + |q| + |q| * x / (Real.cos δ₀ ^ 2 - x)) with hCd
  have hbs := br_betaStar_pos hy
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => Cd * (Real.cosh t ^ (-(α + 3)) * |1 + y * Real.sinh t ^ 2| ^ (-(1 / 2 : ℝ))))
    ?_ ?_ ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hδ₀pos] with δ hδ
    exact (Complex.continuous_re.comp (br_continuous_line α q hy hx0 hx1 hδ.1
      (by linarith [hδ.2, hδ₀4, Real.pi_pos]) (by linarith [hδ.2]))).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT hδ₀pos] with δ hδ
    have hne : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), t ≠ br_betaStar y := by
      refine ae_restrict_of_ae ?_
      filter_upwards [(Set.countable_singleton (br_betaStar y)).ae_notMem volume] with t ht
      simpa using ht
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hne] with t ht htne
    have ht0 : (0 : ℝ) < t := ht
    refine (Complex.abs_re_le_norm _).trans ?_
    exact br_F_dom α q hα hy hx0 ht0.le hδ.1.le hδ.2.le hδ₀4 hm (br_G_ne hy ht0.le htne)
  · exact (br_integrableOn_cosh_mul_abs_G_rpow (by linarith : 0 < α + 3) hy).const_mul Cd
  · have hne : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), t ≠ br_betaStar y := by
      refine ae_restrict_of_ae ?_
      filter_upwards [(Set.countable_singleton (br_betaStar y)).ae_notMem volume] with t ht
      simpa using ht
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hne] with t ht htne
    have ht0 : (0 : ℝ) < t := ht
    exact br_tendsto_re α q hy hx0 hx1 ht0 (br_G_ne hy ht0.le htne)

/-- General form of `integral_shifted_eq`. -/
private theorem br_integral_shifted (α q : ℝ) {y x γ : ℝ} (hα : -3 < α) (hy : y < 0)
    (hx0 : 0 < x) (hx1 : x < 1) (hγ0 : 0 < γ) (hγ1 : γ < π / 2)
    (hγθ : γ ≠ bartkyPoleHeight x) :
    ∫ t : ℝ, bartkyIntegrandC α q y x ((t : ℂ) + γ * I) =
      ((2 * K_bartky α q y x -
        (if bartkyPoleHeight x < γ then 2 * π * bartkyResidueConst α q y x else 0) : ℝ) : ℂ) := by
  set θ := bartkyPoleHeight x with hθ
  have hsx0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx1 : Real.sqrt x < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt hx0.le hx1
  have hθpos : 0 < θ := Real.arccos_pos.mpr hsx1
  have hθlt : θ < π / 2 := Real.arccos_lt_pi_div_two.mpr hsx0
  have hT : 0 < min γ θ := lt_min hγ0 hθpos
  set c : ℂ := (if θ < γ then ((2 * π * bartkyResidueConst α q y x : ℝ) : ℂ) else 0) with hc
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∫ t : ℝ, bartkyIntegrandC α q y x ((t : ℂ) + γ * I) =
        (((2 * ∫ t in Set.Ioi (0 : ℝ),
          (bartkyIntegrandC α q y x ((t : ℂ) + δ * I)).re : ℝ) : ℂ)) - c := by
    filter_upwards [Ioo_mem_nhdsGT hT] with δ hδ
    have hδγ : δ < γ := lt_of_lt_of_le hδ.2 (min_le_left _ _)
    have hδθ : δ < θ := lt_of_lt_of_le hδ.2 (min_le_right _ _)
    have hs := br_shift α q hα hy hx0 hx1 hδ.1 hδγ.le hγ1 (ne_of_gt hδθ) (Ne.symm hγθ)
    have hl := br_line_integral α q hα hy hx0 hx1 hδ.1 (by linarith) (ne_of_gt hδθ)
    have hif : (if δ < θ ∧ θ < γ then ((2 * π * bartkyResidueConst α q y x : ℝ) : ℂ) else 0) =
        c := by
      by_cases h : θ < γ
      · simp [hc, h, hδθ]
      · simp [hc, h]
    rw [hif, hl] at hs
    linear_combination -hs
  have hlim : Tendsto (fun δ : ℝ => (((2 * ∫ t in Set.Ioi (0 : ℝ),
      (bartkyIntegrandC α q y x ((t : ℂ) + δ * I)).re : ℝ) : ℂ)) - c) (𝓝[>] 0)
      (𝓝 (((2 * K_bartky α q y x : ℝ) : ℂ) - c)) :=
    ((Complex.continuous_ofReal.tendsto _).comp
      ((br_tendsto_half α q hα hy hx0 hx1).const_mul 2)).sub tendsto_const_nhds
  have hconst : Tendsto (fun _ : ℝ => ∫ t : ℝ, bartkyIntegrandC α q y x ((t : ℂ) + γ * I))
      (𝓝[>] 0) (𝓝 (∫ t : ℝ, bartkyIntegrandC α q y x ((t : ℂ) + γ * I))) := tendsto_const_nhds
  have hlim' := hlim.congr' (hev.mono fun δ h => h.symm)
  have := tendsto_nhds_unique hconst hlim'
  rw [this]
  by_cases h : θ < γ
  · simp only [hc, h, ite_true]
    push_cast
    ring
  · simp only [hc, h, ite_false]
    push_cast
    ring

/-- Folding the bi-infinite trapezoid sum onto the code's one-sided weighted sum. -/
private lemma br_sum_identity (f : ℤ → ℂ) (h : ℝ) (hsum : Summable f)
    (hconj : ∀ n : ℤ, f (-n) = (starRingEnd ℂ) (f n)) (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.range N, codeWeight h n * (f (n : ℤ)).re =
      h * (∑' n : ℤ, f n).re / 2 - h * ∑' n : ℕ, (f ((n + N : ℕ) : ℤ)).re := by
  set r : ℤ → ℝ := fun n => (f n).re with hr
  have hrs : Summable r := hsum.mapL Complex.reCLM
  have hre : (∑' n : ℤ, f n).re = ∑' n : ℤ, r n := by
    have := Complex.reCLM.map_tsum hsum
    simpa using this
  have hsymm : ∀ n : ℤ, r (-n) = r n := by
    intro n
    simp only [hr, hconj, Complex.conj_re]
  have hsN : Summable (fun n : ℕ => r (n : ℤ)) := hrs.comp_injective Nat.cast_injective
  have hsN1 : Summable (fun n : ℕ => r (-((n : ℤ) + 1))) := by
    have : (fun n : ℕ => r (-((n : ℤ) + 1))) = fun n : ℕ => r ((n + 1 : ℕ) : ℤ) := by
      funext n
      rw [show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, hsymm]
    rw [this]
    exact hrs.comp_injective (i := fun n : ℕ => ((n + 1 : ℕ) : ℤ)) (by
      intro a b hab; simpa using hab)
  have h1 : ∑' n : ℤ, r n = ∑' n : ℕ, r (n : ℤ) + ∑' n : ℕ, r (-((n : ℤ) + 1)) :=
    tsum_of_nat_of_neg_add_one hsN hsN1
  have h2 : ∑' n : ℕ, r (-((n : ℤ) + 1)) = ∑' n : ℕ, r (((n + 1 : ℕ) : ℤ)) := by
    refine tsum_congr fun n => ?_
    rw [show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, hsymm]
  have h3 := hsN.tsum_eq_zero_add
  have h4 := hsN.sum_add_tsum_nat_add N
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have h5 : ∑ n ∈ Finset.range (M + 1), codeWeight h n * (f (n : ℤ)).re =
      h * ∑ n ∈ Finset.range (M + 1), r (n : ℤ) - h / 2 * r 0 := by
    have : ∀ n ∈ Finset.range M, codeWeight h (n + 1) * (f ((n + 1 : ℕ) : ℤ)).re =
        h * r (((n + 1 : ℕ) : ℤ)) := by
      intro n _
      simp [codeWeight, hr]
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_congr rfl this,
      ← Finset.mul_sum]
    have h0 : codeWeight h 0 = h / 2 := by simp [codeWeight]
    rw [h0]
    simp only [hr, Nat.cast_zero]
    ring
  rw [h5, hre, h1, h2]
  have h6 : ∑' n : ℕ, r (n : ℤ) = ∑ n ∈ Finset.range (M + 1), r (n : ℤ) +
      ∑' n : ℕ, r (((n + (M + 1) : ℕ) : ℤ)) := h4.symm
  have h7 : ∑' n : ℕ, (f ((n + (M + 1) : ℕ) : ℤ)).re = ∑' n : ℕ, r (((n + (M + 1) : ℕ) : ℤ)) := rfl
  rw [h7]
  have h8 := h3
  simp only [Nat.cast_zero] at h8 ⊢
  simp only [Nat.cast_add, Nat.cast_one] at h8 ⊢
  rw [h6] at h8 ⊢
  push_cast at *
  linear_combination (h / 2) * h8

/-- Global exponential bound for the integrand on the line `Im = γ`. -/
private lemma br_line_bound (α q : ℝ) {y x γ : ℝ} (hα : -3 < α) (hy : y < 0) (hx0 : 0 < x)
    (hx1 : x < 1) (hγ0 : 0 < γ) (hγ1 : γ < π / 2) (hγθ : γ ≠ bartkyPoleHeight x) :
    ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ t : ℝ,
      ‖bartkyIntegrandC α q y x ((t : ℂ) + γ * I)‖ ≤ Kt * Real.exp (-(α + 3) * |t|) := by
  obtain ⟨K, R, hK, hKR⟩ := br_norm_F_le α q hα hy hx0 hγ0.le hγ1
  set R' : ℝ := max R 0 with hR'
  have hcont := br_continuous_line α q hy hx0 hx1 hγ0 hγ1 (Ne.symm hγθ)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R') (b := R')).exists_bound_of_continuousOn
    (hcont.norm.continuousOn)
  have hs : 0 ≤ α + 3 := by linarith
  refine ⟨max (K * 2 ^ (α + 3)) (|B| * Real.exp ((α + 3) * R')), by positivity, fun t => ?_⟩
  by_cases ht : R ≤ |t|
  · have h1 := hKR ((t : ℂ) + γ * I) (by simp [abs_of_pos hγ0]) (by simpa using ht)
    have h2 := br_cosh_rpow_le hs t
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.I_im, mul_one, Complex.ofReal_im, sub_zero, add_zero] at h1
    calc _ ≤ K * Real.cosh t ^ (-(α + 3)) := h1
      _ ≤ K * (2 ^ (α + 3) * Real.exp (-(α + 3) * |t|)) := mul_le_mul_of_nonneg_left h2 hK
      _ = (K * 2 ^ (α + 3)) * Real.exp (-(α + 3) * |t|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · push Not at ht
    have htR : |t| ≤ R' := le_trans ht.le (le_max_left _ _)
    have hmem : t ∈ Set.Icc (-R') R' := abs_le.mp htR
    have h1 : ‖bartkyIntegrandC α q y x ((t : ℂ) + γ * I)‖ ≤ |B| := by
      have := hB t hmem
      simpa using this.trans (le_abs_self B)
    have h2 : 1 ≤ Real.exp ((α + 3) * R') * Real.exp (-(α + 3) * |t|) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      nlinarith [abs_nonneg t]
    calc _ ≤ |B| := h1
      _ ≤ |B| * (Real.exp ((α + 3) * R') * Real.exp (-(α + 3) * |t|)) :=
          le_mul_of_one_le_right (abs_nonneg _) h2
      _ = (|B| * Real.exp ((α + 3) * R')) * Real.exp (-(α + 3) * |t|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- Summability and tail estimate for a sequence with a two-sided exponential bound. -/
private lemma br_tail (g : ℤ → ℂ) {Kt s h : ℝ} (hs : 0 < s) (hh : 0 < h)
    (hb : ∀ n : ℤ, ‖g n‖ ≤ Kt * Real.exp (-(s * h) * |(n : ℝ)|)) (N : ℕ) :
    Summable g ∧ |∑' n : ℕ, (g ((n + N : ℕ) : ℤ)).re| ≤
      Kt * (Real.exp (-s * N * h) / (1 - Real.exp (-s * h))) := by
  set r : ℝ := Real.exp (-(s * h)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    rw [hr, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by nlinarith)
  have hgeo : HasSum (fun n : ℕ => r ^ n) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr0.le hr1
  have e1 : ∀ n : ℕ, Real.exp (-(s * h) * |((n : ℤ) : ℝ)|) = r ^ n := by
    intro n
    simp only [Int.cast_natCast, Nat.abs_cast]
    rw [hr, ← Real.exp_natCast_mul]
    congr 1
    ring
  have e2 : ∀ n : ℕ, Real.exp (-(s * h) * |((-((n : ℤ) + 1) : ℤ) : ℝ)|) = r ^ (n + 1) := by
    intro n
    have : |((-((n : ℤ) + 1) : ℤ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := by
      push_cast
      rw [abs_neg, abs_of_nonneg (by positivity)]
    rw [this, hr, ← Real.exp_natCast_mul]
    congr 1
    ring
  have hbn : ∀ n : ℕ, ‖g (n : ℤ)‖ ≤ Kt * r ^ n := fun n => by
    have := hb n
    rwa [e1] at this
  have hbn2 : ∀ n : ℕ, ‖g (-((n : ℤ) + 1))‖ ≤ Kt * r * r ^ n := fun n => by
    have := hb (-((n : ℤ) + 1))
    rw [e2] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  have hs1 : Summable (fun n : ℕ => g (n : ℤ)) :=
    Summable.of_norm_bounded (hgeo.mul_left Kt).summable hbn
  have hs2 : Summable (fun n : ℕ => g (-((n : ℤ) + 1))) :=
    Summable.of_norm_bounded (hgeo.mul_left (Kt * r)).summable hbn2
  refine ⟨Summable.of_nat_of_neg_add_one hs1 hs2, ?_⟩
  -- the tail
  have hgeoN : HasSum (fun n : ℕ => Kt * (r ^ N * r ^ n))
      (Kt * (r ^ N * (1 - r)⁻¹)) := (hgeo.mul_left (r ^ N)).mul_left Kt
  have hnorm : ∀ n : ℕ, ‖(g ((n + N : ℕ) : ℤ)).re‖ ≤ Kt * (r ^ N * r ^ n) := by
    intro n
    have h1 : ‖(g ((n + N : ℕ) : ℤ)).re‖ ≤ ‖g ((n + N : ℕ) : ℤ)‖ := by
      rw [Real.norm_eq_abs]
      exact Complex.abs_re_le_norm _
    refine h1.trans ((hbn (n + N)).trans (le_of_eq ?_))
    rw [pow_add]
    ring
  have := tsum_of_norm_bounded hgeoN hnorm
  rw [Real.norm_eq_abs] at this
  have e3 : r ^ N = Real.exp (-s * N * h) := by
    rw [hr, ← Real.exp_natCast_mul]
    congr 1
    ring
  have e4 : r = Real.exp (-s * h) := by
    rw [hr]
    congr 1
    ring
  rw [← e3, ← e4, div_eq_mul_inv]
  exact this

/-- The pole correction combined with the contour-shift term. -/
private lemma br_pole_total {θ γ h K Q : ℝ} (hh : 0 < h) (hγθ : γ ≠ θ) :
    (((2 * K - (if θ < γ then 2 * π * Q else 0) : ℝ) : ℂ)) +
      poleCorrection h (((θ - γ : ℝ) : ℂ) * I) (-I * (Q : ℂ)) =
    ((2 * K + 2 * π * Q * (Real.exp (-2 * π * (θ - γ) / h) /
      (1 - Real.exp (-2 * π * (θ - γ) / h))) : ℝ) : ℂ) := by
  set E : ℝ := Real.exp (-2 * π * (θ - γ) / h) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E ≠ 1 := by
    rw [hE]
    intro h1
    have := Real.exp_eq_one_iff _ |>.mp h1
    have h2 : θ - γ = 0 := by
      have hpi := Real.pi_pos
      have : -2 * π * (θ - γ) = 0 := by
        have := (div_eq_zero_iff.mp this).resolve_right hh.ne'
        exact this
      rcases mul_eq_zero.mp this with h3 | h3
      · nlinarith
      · exact h3
    exact hγθ (by linarith)
  have hIm : (((θ - γ : ℝ) : ℂ) * I).im = θ - γ := by simp
  have hexp1 : Complex.exp (2 * π * I * (((θ - γ : ℝ) : ℂ) * I) / h) = (E : ℂ) := by
    rw [hE, Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination (2 * π * ((θ : ℂ) - γ) / h : ℂ) * Complex.I_sq
  have hexp2 : Complex.exp (-2 * π * I * (((θ - γ : ℝ) : ℂ) * I) / h) = ((E⁻¹ : ℝ) : ℂ) := by
    rw [hE, ← Real.exp_neg, Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination (-(2 * π * ((θ : ℂ) - γ) / h) : ℂ) * Complex.I_sq
  unfold poleCorrection
  by_cases hθγ : θ < γ
  · have hneg : ¬ (0 < (((θ - γ : ℝ) : ℂ) * I).im) := by rw [hIm]; linarith
    simp only [hneg, ↓reduceIte]
    rw [hexp2]
    simp only [hθγ, ite_true]
    have hE1' : 1 - E⁻¹ ≠ 0 := by
      intro h1
      apply hE1
      have := inv_eq_one.mp (by linarith : E⁻¹ = 1)
      exact this
    have hE1'' : 1 - E ≠ 0 := sub_ne_zero.mpr (Ne.symm hE1)
    have hreal : 2 * K - 2 * π * Q + -(2 * π * Q * E⁻¹ / (1 - E⁻¹)) =
        2 * K + 2 * π * Q * (E / (1 - E)) := by
      field_simp
      ring
    have hc : (-I * (Q : ℂ)) = -(I * Q) := by ring
    have : 2 * π * I * (-I * (Q : ℂ)) * ((E⁻¹ : ℝ) : ℂ) / (1 - ((E⁻¹ : ℝ) : ℂ)) =
        (((2 * π * Q * E⁻¹ / (1 - E⁻¹) : ℝ)) : ℂ) := by
      push_cast
      linear_combination ((2 * π * (Q : ℂ) * (E : ℂ)⁻¹ / (1 - (E : ℂ)⁻¹))) * Complex.I_sq * (-1)
    rw [this, ← Complex.ofReal_neg, ← Complex.ofReal_add, hreal]
  · have hpos : 0 < (((θ - γ : ℝ) : ℂ) * I).im := by
      rw [hIm]
      exact sub_pos.mpr (lt_of_le_of_ne (not_lt.mp hθγ) hγθ)
    simp only [hpos, ↓reduceIte]
    rw [hexp1]
    simp only [hθγ, ite_false]
    have : 2 * π * I * (-I * (Q : ℂ)) * (E : ℂ) / (1 - (E : ℂ)) =
        (((2 * π * Q * (E / (1 - E)) : ℝ)) : ℂ) := by
      push_cast
      have hnum : 2 * (π : ℂ) * I * (-I * (Q : ℂ)) * (E : ℂ) = 2 * π * Q * E := by
        linear_combination (-(2 * (π : ℂ) * Q * E)) * Complex.I_sq
      rw [hnum]
      ring
    rw [this, ← Complex.ofReal_add]
    congr 1
    ring

/-- The code's one-sided node sum against the exact value `K + πQ e₁/(1-e₁)`. -/
private lemma br_main (α q : ℝ) {y x γ s : ℝ} (hα : -3 < α) (hy : y < 0) (hx0 : 0 < x)
    (hx1 : x < 1) (hγ0 : 0 < γ) (hγ1 : γ < π / 2) (hγθ : γ ≠ bartkyPoleHeight x)
    (hs1 : |bartkyPoleHeight x - γ| < s) (hs2 : s < γ) (hs3 : s < π / 2 - γ) :
    ∃ CE Kt : ℝ, 0 ≤ CE ∧ 0 ≤ Kt ∧ ∀ h : ℝ, 0 < h → ∀ N : ℕ, 1 ≤ N →
      |codeBandSum α q y x γ h N - (K_bartky α q y x + π * bartkyResidueConst α q y x *
          (Real.exp (-2 * π * (bartkyPoleHeight x - γ) / h) /
            (1 - Real.exp (-2 * π * (bartkyPoleHeight x - γ) / h))))| ≤
        CE * (1 / (Real.exp (2 * π * s / h) - 1)) +
          Kt * (h * Real.exp (-(α + 3) * N * h) / (1 - Real.exp (-(α + 3) * h))) := by
  obtain ⟨C0, hC0⟩ := br_trapezoid α q hα hy hx0 hx1 hγ0 hγ1 hγθ hs1 hs2 hs3
  obtain ⟨Kt, hKt0, hKt⟩ := br_line_bound α q hα hy hx0 hx1 hγ0 hγ1 hγθ
  refine ⟨|C0| / 2, Kt, by positivity, hKt0, fun h hh N hN => ?_⟩
  set θ := bartkyPoleHeight x with hθ
  set Q := bartkyResidueConst α q y x with hQ
  set K := K_bartky α q y x with hK
  set fz : ℤ → ℂ := fun n => bartkyIntegrandC α q y x ((((n : ℝ) * h : ℝ) : ℂ) + γ * I) with hfz
  have hs0 : 0 < s := lt_of_le_of_lt (abs_nonneg _) hs1
  have hbd : ∀ n : ℤ, ‖fz n‖ ≤ Kt * Real.exp (-((α + 3) * h) * |(n : ℝ)|) := by
    intro n
    have := hKt ((n : ℝ) * h)
    rw [abs_mul, abs_of_pos hh] at this
    refine this.trans (le_of_eq ?_)
    congr 2
    ring
  obtain ⟨hsum, htail⟩ := br_tail fz (s := α + 3) (h := h) (by linarith) hh hbd N
  have hconj : ∀ n : ℤ, fz (-n) = (starRingEnd ℂ) (fz n) := by
    intro n
    have := bartkyIntegrandC_neg_conj α q (x := x) hy hγ0 hγ1 ((n : ℝ) * h)
    simp only [hfz]
    push_cast at this ⊢
    rw [neg_mul]
    exact this
  have hid := br_sum_identity fz h hsum hconj N hN
  -- the code sum
  have hcode : codeBandSum α q y x γ h N =
      ∑ n ∈ Finset.range N, codeWeight h n * (fz (n : ℤ)).re := by
    unfold codeBandSum
    refine Finset.sum_congr rfl fun n _ => ?_
    have hmem : (((n : ℝ) * h : ℝ) : ℂ) + γ * I ∈ strip (π / 2) := by
      show |((((n : ℝ) * h : ℝ) : ℂ) + γ * I).im| < π / 2
      simp [abs_of_pos hγ0, hγ1]
    rw [codeBandTerm_eq α q y x hmem]
    simp only [hfz]
    push_cast
    rfl
  -- the trapezoid sum
  have hT : trapezoidSum (fun w => bartkyIntegrandC α q y x (w + γ * I)) h =
      (h : ℂ) * ∑' n : ℤ, fz n := rfl
  have hI := br_integral_shifted α q hα hy hx0 hx1 hγ0 hγ1 hγθ
  have hpt := br_pole_total (θ := θ) (γ := γ) (h := h) (K := K) (Q := Q) hh hγθ
  have hE := hC0 h hh
  set E : ℂ := trapezoidSum (fun w => bartkyIntegrandC α q y x (w + γ * I)) h -
    (∫ t : ℝ, bartkyIntegrandC α q y x ((t : ℂ) + γ * I)) -
    poleCorrection h (((θ - γ : ℝ) : ℂ) * I) (-I * (Q : ℂ)) with hEdef
  have hTE : trapezoidSum (fun w => bartkyIntegrandC α q y x (w + γ * I)) h =
      (((2 * K + 2 * π * Q * (Real.exp (-2 * π * (θ - γ) / h) /
        (1 - Real.exp (-2 * π * (θ - γ) / h))) : ℝ)) : ℂ) + E := by
    rw [← hpt, ← hI]
    simp only [hEdef]
    ring
  have hreT : (h * (∑' n : ℤ, fz n).re) =
      2 * K + 2 * π * Q * (Real.exp (-2 * π * (θ - γ) / h) /
        (1 - Real.exp (-2 * π * (θ - γ) / h))) + E.re := by
    have := congrArg Complex.re hTE
    rw [hT, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re] at this
    exact this
  rw [hcode, hid]
  have hEre : |E.re| ≤ |C0| * (1 / (Real.exp (2 * π * s / h) - 1)) := by
    have h1 : |E.re| ≤ ‖E‖ := Complex.abs_re_le_norm _
    have h2 : ‖E‖ ≤ C0 / (Real.exp (2 * π * s / h) - 1) := hE
    have hpos : 0 < Real.exp (2 * π * s / h) - 1 := by
      have : 1 < Real.exp (2 * π * s / h) := Real.one_lt_exp_iff.mpr (by positivity)
      linarith
    calc |E.re| ≤ C0 / (Real.exp (2 * π * s / h) - 1) := h1.trans h2
      _ ≤ |C0| / (Real.exp (2 * π * s / h) - 1) :=
          div_le_div_of_nonneg_right (le_abs_self _) hpos.le
      _ = _ := by ring
  have htl : h * |∑' n : ℕ, (fz ((n + N : ℕ) : ℤ)).re| ≤
      Kt * (h * Real.exp (-(α + 3) * N * h) / (1 - Real.exp (-(α + 3) * h))) := by
    have := mul_le_mul_of_nonneg_left htail hh.le
    refine this.trans (le_of_eq ?_)
    ring
  have hrw : h * (∑' n : ℤ, fz n).re / 2 - h * ∑' n : ℕ, (fz ((n + N : ℕ) : ℤ)).re -
      (K + π * Q * (Real.exp (-2 * π * (θ - γ) / h) /
        (1 - Real.exp (-2 * π * (θ - γ) / h)))) =
      E.re / 2 - h * ∑' n : ℕ, (fz ((n + N : ℕ) : ℤ)).re := by
    rw [hreT]
    ring
  rw [hrw]
  calc |E.re / 2 - h * ∑' n : ℕ, (fz ((n + N : ℕ) : ℤ)).re|
      ≤ |E.re / 2| + |h * ∑' n : ℕ, (fz ((n + N : ℕ) : ℤ)).re| := abs_sub _ _
    _ = |E.re| / 2 + h * |∑' n : ℕ, (fz ((n + N : ℕ) : ℤ)).re| := by
        rw [abs_div, abs_mul, abs_of_pos hh]
        norm_num
    _ ≤ _ := by
        have : |E.re| / 2 ≤ |C0| / 2 * (1 / (Real.exp (2 * π * s / h) - 1)) := by
          linarith
        linarith

/-- **Contour shift** (`_trap.py:183-196`): in the band, for `0 < γ < π/2`, `γ ≠ θ₀`,
`∫_ℝ F(t + iγ) dt = 2 K_bartky α q y x - 2π Q [θ₀ < γ]`.

Proof plan: (1) `F` is holomorphic on `{0 < Im β < π/2} \ {i θ₀}` (adapt
`Pizzetti.Limb.differentiableOn_bartkyIntegrandC`, Bartky.lean:518, to `y < 0`: in the open
upper half-strip `1 + y sinh² β ∉ (-∞, 0]` by the imaginary-part computation of
`bartkyIntegrandC_neg_conj`) with a simple pole at `i θ₀` of residue `-i Q` (adapt
`bartkyIntegrandC_simplePole_pos`, Bartky.lean:549; `1 - y (1 - x) > 0` still holds).
(2) Rectangle `[-R, R] × [δ, γ]`: `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`
(or the residue version used in `Pizzetti.Limb.fourierOnReal_eq_integral_shift_sub_residues`,
Trapezoid.lean:1384) — vertical sides vanish as `R → ∞` by the exponential decay
(`Pizzetti.Limb.norm_bartkyIntegrandC_le`-type bound, valid for `y < 0` once `|Re β| ≥ R₀`).
(3) `δ → 0+`: `F(t + iδ) → F(t + i0)` for `t ≠ ± β*`, dominated by `C cosh^{-(α+3)} t ·
|1 + y sinh² t|^{-1/2}` (integrable: `Pizzetti.Limb` D9 helper `integrableOn_cosh_mul_abs_G_rpow`,
Decomposition.lean); `MeasureTheory.tendsto_integral_filter_of_dominated_convergence`.
(4) `∫_ℝ F(t + i0) dt = 2 K_bartky` because `F(-t + i0) = conj F(t + i0)` (limit of step 3's
symmetry), the real part on `(0, β*)` is the truncated integrand, and beyond `β*` the boundary
value is purely imaginary (as in the proof of `tendsto_re_K_bartkyC_sub_I`). -/
theorem integral_shifted_eq {α z p γ : ℝ} (hα : -3 < α) (hp : 0 < p) (hpz : p < z)
    (h1 : z + p < 1) (hγ0 : 0 < γ) (hγ1 : γ < π / 2)
    (hγθ : γ ≠ bartkyPoleHeight (xVar z p)) :
    ∫ t : ℝ, bartkyIntegrandC α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) ((t : ℂ) + γ * I) =
      ((2 * K_bartky α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) -
        (if bartkyPoleHeight (xVar z p) < γ then
          2 * π * bartkyResidueConst α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) else 0) : ℝ) : ℂ) := by
  obtain ⟨hy, hx0, hx1⟩ := band_yVar_neg_xVar_mem hp hpz h1
  exact br_integral_shifted α (p ^ 2 - z ^ 2) hα hy hx0 hx1 hγ0 hγ1 hγθ

/-- **Trapezoid rule on the shifted line** with the residue term of the pole `i θ₀`
(at `(θ₀ - γ) i` in the shifted variable), for every height `s` with
`|θ₀ - γ| < s < min(γ, π/2 - γ)`: the error is `O(e^{-2π s/h})`, uniformly in `h > 0`.

Proof plan: apply `Pizzetti.Limb.norm_trapezoidSum_sub_integral_sub_poleCorrection_le_of_height`
(Trapezoid.lean:1400) to `f w = F(w + iγ)`, `a = min γ (π/2 - γ)`, `P = {(θ₀ - γ) i}`,
`r = fun _ => -i Q`: `f` is holomorphic on `strip a \ P` (step (1) of `integral_shifted_eq`,
plus the lower half `-γ < Im (w) < 0`, where `Im (w + iγ) ∈ (0, γ)`), simple pole as in
`integral_shifted_eq`, decay `hdec` from the exponential bound, `M` = the two line integrals
`∫ ‖f(t ± i s)‖ dt` (finite by the same bound; the existential constant is
`C = 2 max(M₊, M₋)`). The pole `-i θ₀` of `F` sits at `-(θ₀ + γ) i`, outside `strip a`. -/
theorem trapezoid_shifted_error {α z p γ s : ℝ} (hα : -3 < α) (hp : 0 < p) (hpz : p < z)
    (h1 : z + p < 1) (hγ0 : 0 < γ) (hγ1 : γ < π / 2)
    (hγθ : γ ≠ bartkyPoleHeight (xVar z p))
    (hs1 : |bartkyPoleHeight (xVar z p) - γ| < s) (hs2 : s < γ) (hs3 : s < π / 2 - γ) :
    ∃ C : ℝ, ∀ h : ℝ, 0 < h →
      ‖trapezoidSum (fun w => bartkyIntegrandC α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p)
            (w + γ * I)) h -
          (∫ t : ℝ, bartkyIntegrandC α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) ((t : ℂ) + γ * I)) -
          poleCorrection h (((bartkyPoleHeight (xVar z p) - γ : ℝ) : ℂ) * I)
            (-I * bartkyResidueConst α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p))‖ ≤
        C / (Real.exp (2 * π * s / h) - 1) := by
  obtain ⟨hy, hx0, hx1⟩ := band_yVar_neg_xVar_mem hp hpz h1
  exact br_trapezoid α (p ^ 2 - z ^ 2) hα hy hx0 hx1 hγ0 hγ1 hγθ hs1 hs2 hs3

/-- **The code's band rule** (`blocked_band`, `_trap.py:283-318`, one exponent, `N ≥ 1` nodes):
`|codeBandP - P_α| ≤ C (1/(e^{2πs/h} - 1) + h e^{-(α+3)Nh}/(1 - e^{-(α+3)h})
+ e₂/(1 - e₂))`, `e₂ = e^{-2π(θ₀+γ)/h}`, with `C` independent of `h` and `N`.

Proof plan: identify the code's variables (`x = xVar`, `kk = kVar`, `λ = yVar`,
`c₀ = p² - z²`, `om = 1 - x`: `ring`); `codeBandTerm_eq` turns the node terms into `F`;
`bartkyIntegrandC_neg_conj` gives `Re(h/2 F(iγ) + h Σ_{n≥1} F(nh + iγ)) = ½ trapezoidSum`
(reindex `ℤ = ℕ ⊔ -ℕ₊`, `tsum_of_nat_of_neg_add_one`); `trapezoid_shifted_error` and
`integral_shifted_eq`; the case split `θ₀ ≶ γ` in `Pizzetti.Limb.poleCorrection` gives in both
cases `2K + 2π Q e₁/(1 - e₁)` (for `θ₀ < γ` the `-2πQ` of `integral_shifted_eq` combines with
`-2πQ ε/(1-ε)`, `ε = 1/e₁`, into `2πQ e₁/(1 - e₁)`); `x^{α/2+1} · π Q = A/2`
(`unfold bartkyResidueConst`, `Real.rpow_add`, `Real.rpow_neg`); the tail
`h Σ_{n ≥ N} |F(nh + iγ)| ≤ C h e^{-(α+3)Nh}/(1 - e^{-(α+3)h})` from `|F| ≤ C e^{-(α+3)|t|}`
(geometric series, `tsum_geometric_of_lt_one`); finally `P_alpha_eq_K_bartky_band`. -/
theorem abs_codeBandP_sub_P_alpha_le {α z p γ s : ℝ} (hα : 0 < α) (hp : 0 < p) (hpz : p < z)
    (h1 : z + p < 1) (hγ0 : 0 < γ) (hγ1 : γ < π / 2)
    (hγθ : γ ≠ bartkyPoleHeight (xVar z p))
    (hs1 : |bartkyPoleHeight (xVar z p) - γ| < s) (hs2 : s < γ) (hs3 : s < π / 2 - γ) :
    ∃ C : ℝ, ∀ h : ℝ, 0 < h → ∀ N : ℕ, 1 ≤ N →
      |codeBandP α z p γ h N - P_alpha α z p| ≤
        C * (1 / (Real.exp (2 * π * s / h) - 1) +
          h * Real.exp (-(α + 3) * N * h) / (1 - Real.exp (-(α + 3) * h)) +
          Real.exp (-2 * π * (bartkyPoleHeight (xVar z p) + γ) / h) /
            (1 - Real.exp (-2 * π * (bartkyPoleHeight (xVar z p) + γ) / h))) := by
  obtain ⟨hy, hx0, hx1⟩ := band_yVar_neg_xVar_mem hp hpz h1
  have hz : 0 < z := hp.trans hpz
  have hα3 : -3 < α := by linarith
  obtain ⟨CE, Kt, hCE, hKt, hmain⟩ :=
    br_main α (p ^ 2 - z ^ 2) hα3 hy hx0 hx1 hγ0 hγ1 hγθ hs1 hs2 hs3
  have e1 : ((1 - z) + p) * ((1 + z) - p) = xVar z p := by unfold xVar; ring
  have e2 : ((1 - z) + p) * ((1 + z) - p) / (4 * z * p) = kVar z p := by rw [e1]; rfl
  have e3 : ((z - 1) + p) * (z + p + 1) / (4 * z * p) = yVar z p := by
    unfold yVar kVar xVar
    field_simp
    ring
  have e4 : (p - z) * (p + z) = p ^ 2 - z ^ 2 := by ring
  have hPα := P_alpha_eq_K_bartky_band hα hp hpz h1
  have hom : (z - p) * (z - p) = 1 - xVar z p := by unfold xVar; ring
  set Q := bartkyResidueConst α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) with hQ
  set θ := bartkyPoleHeight (xVar z p) with hθ
  set K := K_bartky α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) with hK
  set X : ℝ := xVar z p ^ (α / 2 + 1) with hX
  set Φ : ℝ := -(2 * Real.sqrt (kVar z p) * X / (α + 2)) with hΦ
  have hrp : xVar z p ^ (-(α + 2) / 2) * X = 1 := by
    rw [hX, ← Real.rpow_add hx0, show -(α + 2) / 2 + (α / 2 + 1) = 0 by ring, Real.rpow_zero]
  have hsq : 0 < Real.sqrt ((1 - xVar z p) * (1 - yVar z p * (1 - xVar z p))) := by
    apply Real.sqrt_pos.mpr
    have h1x : 0 < 1 - xVar z p := by linarith
    have : 0 < 1 - yVar z p * (1 - xVar z p) := by nlinarith
    exact mul_pos h1x this
  have hA : 0.5 * (π * (p ^ 2 - z ^ 2) /
      Real.sqrt ((z - p) * (z - p) * (1 - yVar z p * ((z - p) * (z - p))))) = π * Q * X := by
    rw [hom]
    have : Q * X = (p ^ 2 - z ^ 2) /
        (2 * Real.sqrt ((1 - xVar z p) * (1 - yVar z p * (1 - xVar z p)))) := by
      rw [hQ]
      unfold bartkyResidueConst
      rw [div_mul_eq_mul_div, mul_assoc, hrp, mul_one]
    calc _ = π * ((p ^ 2 - z ^ 2) / (2 * Real.sqrt ((1 - xVar z p) *
            (1 - yVar z p * (1 - xVar z p))))) := by
          rw [show (0.5 : ℝ) = 1 / 2 by norm_num]
          ring
      _ = _ := by rw [mul_assoc, this]
  refine ⟨|Φ| * (CE + Kt + |π * Q|), fun h hh N hN => ?_⟩
  have hcode : codeBandP α z p γ h N = Real.sqrt (kVar z p) *
      (-2 / (α + 2) * X * codeBandSum α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) γ h N -
        -2 / (α + 2) * (π * Q * X *
          (Real.exp (-2 * π * (θ - γ) / h) / (1 - Real.exp (-2 * π * (θ - γ) / h)) +
            Real.exp (-2 * π * (θ + γ) / h) / (1 - Real.exp (-2 * π * (θ + γ) / h))))) := by
    simp only [codeBandP]
    rw [e2, e3, e4, e1]
    unfold codeBandCorr
    simp only []
    rw [hA]
    rfl
  have hmh := hmain h hh N hN
  set S := codeBandSum α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) γ h N with hS
  set R1 := Real.exp (-2 * π * (θ - γ) / h) / (1 - Real.exp (-2 * π * (θ - γ) / h)) with hR1
  set R2 := Real.exp (-2 * π * (θ + γ) / h) / (1 - Real.exp (-2 * π * (θ + γ) / h)) with hR2
  have hkey : codeBandP α z p γ h N - P_alpha α z p =
      Φ * ((S - (K + π * Q * R1)) - π * Q * R2) := by
    rw [hcode, hPα, hΦ]
    field_simp
    ring
  have hR2nn : 0 ≤ R2 := by
    apply div_nonneg (Real.exp_pos _).le
    have : Real.exp (-2 * π * (θ + γ) / h) < 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_lt_exp.mpr
      have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
      have : 0 < θ + γ := by linarith
      have : 0 < 2 * π * (θ + γ) / h := by positivity
      linarith [show -2 * π * (θ + γ) / h = -(2 * π * (θ + γ) / h) by ring]
    linarith
  have hT1 : 0 ≤ 1 / (Real.exp (2 * π * s / h) - 1) := by
    have hs0 : 0 < s := lt_of_le_of_lt (abs_nonneg _) hs1
    have : 1 < Real.exp (2 * π * s / h) := Real.one_lt_exp_iff.mpr (by positivity)
    apply div_nonneg zero_le_one
    linarith
  have hT2 : 0 ≤ h * Real.exp (-(α + 3) * N * h) / (1 - Real.exp (-(α + 3) * h)) := by
    apply div_nonneg (mul_nonneg hh.le (Real.exp_pos _).le)
    have : Real.exp (-(α + 3) * h) < 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_lt_exp.mpr
      nlinarith
    linarith
  rw [hkey, abs_mul]
  have hb1 : |(S - (K + π * Q * R1)) - π * Q * R2| ≤
      |S - (K + π * Q * R1)| + |π * Q| * R2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (π * Q) R2, abs_of_nonneg hR2nn]
  have hmh' : |S - (K + π * Q * R1)| ≤
      CE * (1 / (Real.exp (2 * π * s / h) - 1)) +
        Kt * (h * Real.exp (-(α + 3) * N * h) / (1 - Real.exp (-(α + 3) * h))) := hmh
  have hfin : |(S - (K + π * Q * R1)) - π * Q * R2| ≤
      (CE + Kt + |π * Q|) * (1 / (Real.exp (2 * π * s / h) - 1) +
        h * Real.exp (-(α + 3) * N * h) / (1 - Real.exp (-(α + 3) * h)) + R2) := by
    nlinarith [mul_nonneg hCE hT2, mul_nonneg hKt hT1, mul_nonneg hCE hR2nn, mul_nonneg hKt hR2nn,
      mul_nonneg (abs_nonneg (π * Q)) hT1, mul_nonneg (abs_nonneg (π * Q)) hT2]
  calc |Φ| * |(S - (K + π * Q * R1)) - π * Q * R2| ≤ |Φ| * ((CE + Kt + |π * Q|) *
        (1 / (Real.exp (2 * π * s / h) - 1) +
        h * Real.exp (-(α + 3) * N * h) / (1 - Real.exp (-(α + 3) * h)) + R2)) :=
        mul_le_mul_of_nonneg_left hfin (abs_nonneg _)
    _ = _ := by ring

/-- The hypotheses of `abs_codeBandP_sub_P_alpha_le` are satisfiable (code values `γ = 0.8`,
`z = 0.7`, `p = 0.2`, `s = 1/2`).

Proof plan: `bartkyPoleHeight_example`, `Real.pi_gt_three`, `Real.pi_lt_d2` (`π < 3.15`;
import `Mathlib.Analysis.Real.Pi.Bounds`),
`abs_lt`, `norm_num`. -/
theorem band_hyp_example :
    (1 / 5 : ℝ) < 7 / 10 ∧ (7 / 10 : ℝ) + 1 / 5 < 1 ∧ (0 : ℝ) < 4 / 5 ∧ (4 / 5 : ℝ) < π / 2 ∧
      |bartkyPoleHeight (xVar (7 / 10) (1 / 5)) - 4 / 5| < 1 / 2 ∧ (1 / 2 : ℝ) < 4 / 5 ∧
      (1 / 2 : ℝ) < π / 2 - 4 / 5 := by
  have h0 := bartkyPoleHeight_example
  have hp3 := Real.pi_gt_three
  have hp4 := Real.pi_le_four
  refine ⟨by norm_num, by norm_num, by norm_num, by linarith, ?_, by norm_num, by linarith⟩
  rw [h0, abs_lt]
  constructor <;> linarith

end Pizzetti.Ext
