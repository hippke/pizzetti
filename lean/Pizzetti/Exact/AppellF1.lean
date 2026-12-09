import Pizzetti.Exact.LineIntegral

/-!
# Appell's `F₁` and the hypergeometric closed forms of `P_α` (paper Sect. 3.1)

* `appellF1` — Appell's double series
  `F₁(a; b₁, b₂; c; x, y) = ∑_{m,n} (a)_{m+n} (b₁)_m (b₂)_n / ((c)_{m+n} m! n!) xᵐ yⁿ`.
* `appellF1Euler` — the Euler integral (DLMF 16.15.1), meaningful for `0 < re a < re c`
  and `x, y ∉ [1, ∞)`.
* `appellF1_eq_appellF1Euler` — they agree on the open unit polydisc.
* `appellF1R` — the real Euler integral used in the closed forms (its second argument
  `-x/(z-p)²` or `-4zp/(z-p)²` lies outside the polydisc for most of the transit).

Closed forms: limb Eq. (231), interior Eq. (238), single-index series Eqs. (247), (253).
Every proof starts from `P_alpha_eq_s_integral_limb` / `_interior` and the affine substitutions
`s = s₋ + x τ` (limb) or `s = s₋ + 4 z p t` (interior); see `plans/track3.md`, Part B.
-/

noncomputable section

open MeasureTheory Real Set
open scoped Nat

namespace Pizzetti.Exact

/-! ### Definitions -/

/-- Coefficient `(a)_{m+n} (b₁)_m (b₂)_n / ((c)_{m+n} m! n!)` of Appell's `F₁`. -/
def appellF1Coeff (a b₁ b₂ c : ℂ) (m n : ℕ) : ℂ :=
  (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
      (ascPochhammer ℂ n).eval b₂ /
    ((ascPochhammer ℂ (m + n)).eval c * (m ! : ℂ) * (n ! : ℂ))

/-- Appell's `F₁` as its double power series (junk value outside the region of summability). -/
def appellF1 (a b₁ b₂ c x y : ℂ) : ℂ :=
  ∑' mn : ℕ × ℕ, appellF1Coeff a b₁ b₂ c mn.1 mn.2 * x ^ mn.1 * y ^ mn.2

/-- Euler's integral for Appell's `F₁` (DLMF 16.15.1). -/
def appellF1Euler (a b₁ b₂ c x y : ℂ) : ℂ :=
  Complex.Gamma c / (Complex.Gamma a * Complex.Gamma (c - a)) *
    ∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (c - a - 1) *
      (1 - x * t) ^ (-b₁) * (1 - y * t) ^ (-b₂)

/-- Real Euler integral for Appell's `F₁`, normalised by `Β(a, c - a)`. -/
def appellF1R (a b₁ b₂ c x y : ℝ) : ℝ :=
  (ProbabilityTheory.beta a (c - a))⁻¹ *
    ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (c - a - 1) *
      (1 - x * t) ^ (-b₁) * (1 - y * t) ^ (-b₂)

/-! ### Series = Euler integral on the unit polydisc -/

/-- Termwise Beta integral: `Γ(c)/(Γ(a)Γ(c-a)) ∫ t^{a-1}(1-t)^{c-a-1} tᴺ dt = (a)_N/(c)_N`. -/
private theorem appellF1_beta_term (a c : ℂ) (ha : 0 < a.re) (hac : a.re < c.re) (N : ℕ) :
    Complex.Gamma c / (Complex.Gamma a * Complex.Gamma (c - a)) *
      ∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (c - a - 1) * (t : ℂ) ^ N
    = (ascPochhammer ℂ N).eval a / (ascPochhammer ℂ N).eval c := by
  have hc : 0 < c.re := by linarith
  have hca : 0 < (c - a).re := by simp only [Complex.sub_re]; linarith
  have hNa : 0 < (a + (N : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]; linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  have hNc : 0 < (c + (N : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]; linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  have hint : ∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (c - a - 1) * (t : ℂ) ^ N
      = Complex.betaIntegral (a + N) (c - a) := by
    unfold Complex.betaIntegral
    apply intervalIntegral.integral_congr_ae
    refine ae_of_all _ fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht.1)
    have key : (t : ℂ) ^ (a + N - 1) = (t : ℂ) ^ (a - 1) * (t : ℂ) ^ N := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ ht0]
      congr 1
      ring
    rw [key]
    ring
  have hΓ : Complex.Gamma (a + N) * Complex.Gamma (c - a) =
      Complex.Gamma (c + N) * Complex.betaIntegral (a + N) (c - a) := by
    have h := Complex.Gamma_mul_Gamma_eq_betaIntegral hNa hca
    rw [show a + (N : ℂ) + (c - a) = c + N by ring] at h
    exact h
  have hB : Complex.betaIntegral (a + N) (c - a) =
      Complex.Gamma (a + N) * Complex.Gamma (c - a) / Complex.Gamma (c + N) := by
    rw [eq_div_iff (Complex.Gamma_ne_zero_of_re_pos hNc), mul_comm]
    exact hΓ.symm
  have hnegA : ∀ k : ℕ, a ≠ -k := fun k h => by
    have h2 := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at h2
    linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hnegC : ∀ k : ℕ, c ≠ -k := fun k h => by
    have h2 := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at h2
    linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hA := Complex.Gamma_add_nat_div_Gamma_eq (n := N) a hnegA
  have hC := Complex.Gamma_add_nat_div_Gamma_eq (n := N) c hnegC
  rw [hint, hB, ← hA, ← hC]
  have h1 := Complex.Gamma_ne_zero_of_re_pos ha
  have h2 := Complex.Gamma_ne_zero_of_re_pos hc
  have h3 := Complex.Gamma_ne_zero_of_re_pos hca
  have h4 := Complex.Gamma_ne_zero_of_re_pos hNc
  field_simp

/-- Norm-summability of the binomial coefficients times a geometric sequence. -/
private theorem appellF1_summable_norm_multichoose {r : ℂ} {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) :
    Summable fun n : ℕ => ‖Ring.multichoose r n‖ * q ^ n :=
  (TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one (r := r) (z := (q : ℂ))
    (by rwa [Complex.norm_of_nonneg hq0])).summable.norm.congr fun n => by
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg hq0]

/-- The double series, integrated termwise against the Beta weight, sums to Euler's integral. -/
private theorem appellF1_hasSum_series {a b₁ b₂ c x y : ℂ} (ha : 0 < a.re) (hac : a.re < c.re)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    HasSum (fun mn : ℕ × ℕ => appellF1Coeff a b₁ b₂ c mn.1 mn.2 * x ^ mn.1 * y ^ mn.2)
      (appellF1Euler a b₁ b₂ c x y) := by
  have hc : 0 < c.re := by linarith
  have hca : 0 < (c - a).re := by simp only [Complex.sub_re]; linarith
  have hxn : 0 ≤ ‖x‖ := norm_nonneg _
  have hyn : 0 ≤ ‖y‖ := norm_nonneg _
  have hA : Summable fun m : ℕ => ‖Ring.multichoose b₁ m‖ * ‖x‖ ^ m :=
    appellF1_summable_norm_multichoose hxn hx
  have hB : Summable fun n : ℕ => ‖Ring.multichoose b₂ n‖ * ‖y‖ ^ n :=
    appellF1_summable_norm_multichoose hyn hy
  have hw : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (c - a - 1))
      volume 0 1 := Complex.betaIntegral_convergent ha hca
  -- norm of `x t` on `(0, 1]`
  have hnt : ∀ t ∈ Ioc (0 : ℝ) 1, ‖(x : ℂ) * (t : ℂ)‖ ≤ ‖x‖ := fun t ht => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact mul_le_of_le_one_right hxn ht.2
  have hny : ∀ t ∈ Ioc (0 : ℝ) 1, ‖(y : ℂ) * (t : ℂ)‖ ≤ ‖y‖ := fun t ht => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact mul_le_of_le_one_right hyn ht.2
  have hPn : ∀ (m : ℕ) (t : ℝ), t ∈ Ioc (0 : ℝ) 1 →
      ‖Ring.multichoose b₁ m * ((x : ℂ) * (t : ℂ)) ^ m‖ ≤ ‖Ring.multichoose b₁ m‖ * ‖x‖ ^ m := by
    intro m t ht
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hnt t ht) m)
      (norm_nonneg _)
  have hQn : ∀ (n : ℕ) (t : ℝ), t ∈ Ioc (0 : ℝ) 1 →
      ‖Ring.multichoose b₂ n * ((y : ℂ) * (t : ℂ)) ^ n‖ ≤ ‖Ring.multichoose b₂ n‖ * ‖y‖ ^ n := by
    intro n t ht
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hny t ht) n)
      (norm_nonneg _)
  -- the family and its limit
  set w : ℝ → ℂ := fun t => (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (c - a - 1) with hw_def
  have hAn : ∀ m : ℕ, 0 ≤ ‖Ring.multichoose b₁ m‖ * ‖x‖ ^ m :=
    fun m => mul_nonneg (norm_nonneg _) (pow_nonneg hxn _)
  have hBn : ∀ n : ℕ, 0 ≤ ‖Ring.multichoose b₂ n‖ * ‖y‖ ^ n :=
    fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hyn _)
  have hAB := Summable.mul_of_nonneg hA hB (fun m => hAn m) (fun n => hBn n)
  -- measurability of the summands
  have hmeas : ∀ mn : ℕ × ℕ, AEStronglyMeasurable
      (fun t : ℝ => w t * (Ring.multichoose b₁ mn.1 * ((x : ℂ) * t) ^ mn.1 *
        (Ring.multichoose b₂ mn.2 * ((y : ℂ) * t) ^ mn.2)))
      (volume.restrict (Set.uIoc (0 : ℝ) 1)) := fun mn => by
    apply Measurable.aestronglyMeasurable
    rw [hw_def]
    fun_prop
  -- domination
  have hbnd : ∀ mn : ℕ × ℕ, ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (0 : ℝ) 1 →
      ‖w t * (Ring.multichoose b₁ mn.1 * ((x : ℂ) * t) ^ mn.1 *
        (Ring.multichoose b₂ mn.2 * ((y : ℂ) * t) ^ mn.2))‖ ≤
      ‖w t‖ * (‖Ring.multichoose b₁ mn.1‖ * ‖x‖ ^ mn.1 *
        (‖Ring.multichoose b₂ mn.2‖ * ‖y‖ ^ mn.2)) := by
    intro mn
    refine ae_of_all _ fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have hP : ‖Ring.multichoose b₁ mn.1 * ((x : ℂ) * t) ^ mn.1‖ ≤
        ‖Ring.multichoose b₁ mn.1‖ * ‖x‖ ^ mn.1 := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hnt t ht) _)
        (norm_nonneg _)
    have hQ : ‖Ring.multichoose b₂ mn.2 * ((y : ℂ) * t) ^ mn.2‖ ≤
        ‖Ring.multichoose b₂ mn.2‖ * ‖y‖ ^ mn.2 := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hny t ht) _)
        (norm_nonneg _)
    calc ‖w t * (Ring.multichoose b₁ mn.1 * ((x : ℂ) * t) ^ mn.1 *
          (Ring.multichoose b₂ mn.2 * ((y : ℂ) * t) ^ mn.2))‖
        = ‖w t‖ * (‖Ring.multichoose b₁ mn.1 * ((x : ℂ) * t) ^ mn.1‖ *
            ‖Ring.multichoose b₂ mn.2 * ((y : ℂ) * t) ^ mn.2‖) := by
          simp only [norm_mul]
      _ ≤ ‖w t‖ * (‖Ring.multichoose b₁ mn.1‖ * ‖x‖ ^ mn.1 *
            (‖Ring.multichoose b₂ mn.2‖ * ‖y‖ ^ mn.2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hP hQ (norm_nonneg _) (hAn _)) (norm_nonneg _)
  have hbsum : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (0 : ℝ) 1 →
      Summable fun mn' : ℕ × ℕ => ‖w t‖ * (‖Ring.multichoose b₁ mn'.1‖ * ‖x‖ ^ mn'.1 *
        (‖Ring.multichoose b₂ mn'.2‖ * ‖y‖ ^ mn'.2)) := by
    refine ae_of_all _ fun t _ => ?_
    exact hAB.mul_left _
  have hbint : IntervalIntegrable (fun t : ℝ => ∑' mn : ℕ × ℕ, ‖w t‖ *
      (‖Ring.multichoose b₁ mn.1‖ * ‖x‖ ^ mn.1 * (‖Ring.multichoose b₂ mn.2‖ * ‖y‖ ^ mn.2)))
      volume 0 1 := by
    have hfun : (fun t : ℝ => ∑' mn : ℕ × ℕ, ‖w t‖ *
        (‖Ring.multichoose b₁ mn.1‖ * ‖x‖ ^ mn.1 * (‖Ring.multichoose b₂ mn.2‖ * ‖y‖ ^ mn.2)))
        = fun t : ℝ => ‖w t‖ * ∑' mn : ℕ × ℕ, (‖Ring.multichoose b₁ mn.1‖ * ‖x‖ ^ mn.1 *
            (‖Ring.multichoose b₂ mn.2‖ * ‖y‖ ^ mn.2)) := by
      funext t
      rw [tsum_mul_left]
    rw [hfun]
    exact hw.norm.mul_const _
  -- pointwise limit
  have hlim0 : ∀ t ∈ Set.uIoc (0 : ℝ) 1, HasSum (fun mn : ℕ × ℕ => w t * (Ring.multichoose b₁ mn.1 *
      ((x : ℂ) * t) ^ mn.1 * (Ring.multichoose b₂ mn.2 * ((y : ℂ) * t) ^ mn.2)))
      (w t * (1 - (x : ℂ) * t) ^ (-b₁) * (1 - (y : ℂ) * t) ^ (-b₂)) := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have hxt1 : ‖(x : ℂ) * t‖ < 1 := lt_of_le_of_lt (hnt t ht) hx
    have hyt1 : ‖(y : ℂ) * t‖ < 1 := lt_of_le_of_lt (hny t ht) hy
    have HS1 := TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one
      (r := b₁) hxt1
    have HS2 := TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one
      (r := b₂) hyt1
    have hP1 : Summable fun m : ℕ => ‖Ring.multichoose b₁ m * ((x : ℂ) * t) ^ m‖ :=
      Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => hPn m t ht) hA
    have hQ1 : Summable fun n : ℕ => ‖Ring.multichoose b₂ n * ((y : ℂ) * t) ^ n‖ :=
      Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => hQn n t ht) hB
    have hsum := summable_mul_of_summable_norm hP1 hQ1
    have HS := (HS1.mul HS2 hsum).mul_left (w t)
    have e1 : (1 - (x : ℂ) * t) ^ (-b₁) = 1 / (1 - (x : ℂ) * t) ^ b₁ := by
      rw [Complex.cpow_neg, one_div]
    have e2 : (1 - (y : ℂ) * t) ^ (-b₂) = 1 / (1 - (y : ℂ) * t) ^ b₂ := by
      rw [Complex.cpow_neg, one_div]
    rw [e1, e2]
    convert HS using 1
    ring
  have hlim : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (0 : ℝ) 1 → HasSum (fun mn : ℕ × ℕ => w t * (Ring.multichoose b₁ mn.1 *
      ((x : ℂ) * t) ^ mn.1 * (Ring.multichoose b₂ mn.2 * ((y : ℂ) * t) ^ mn.2)))
      (w t * (1 - (x : ℂ) * t) ^ (-b₁) * (1 - (y : ℂ) * t) ^ (-b₂)) :=
    ae_of_all _ hlim0
  have hDCT := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := 1)
    (F := fun (mn : ℕ × ℕ) (t : ℝ) => w t * (Ring.multichoose b₁ mn.1 * ((x : ℂ) * t) ^ mn.1 *
      (Ring.multichoose b₂ mn.2 * ((y : ℂ) * t) ^ mn.2)))
    (f := fun t : ℝ => w t * (1 - (x : ℂ) * t) ^ (-b₁) * (1 - (y : ℂ) * t) ^ (-b₂))
    (fun mn t => ‖w t‖ * (‖Ring.multichoose b₁ mn.1‖ * ‖x‖ ^ mn.1 *
      (‖Ring.multichoose b₂ mn.2‖ * ‖y‖ ^ mn.2)))
    hmeas hbnd hbsum hbint hlim
  -- identify the limit and the coefficients
  have hterm : ∀ mn : ℕ × ℕ, appellF1Coeff a b₁ b₂ c mn.1 mn.2 * x ^ mn.1 * y ^ mn.2 =
      (Complex.Gamma c / (Complex.Gamma a * Complex.Gamma (c - a))) * ∫ t in (0 : ℝ)..1,
        w t * (Ring.multichoose b₁ mn.1 * ((x : ℂ) * t) ^ mn.1 *
          (Ring.multichoose b₂ mn.2 * ((y : ℂ) * t) ^ mn.2)) := by
    intro mn
    have hF : ∫ t in (0 : ℝ)..1, w t * (Ring.multichoose b₁ mn.1 * ((x : ℂ) * t) ^ mn.1 *
        (Ring.multichoose b₂ mn.2 * ((y : ℂ) * t) ^ mn.2)) =
        (Ring.multichoose b₁ mn.1 * x ^ mn.1) * (Ring.multichoose b₂ mn.2 * y ^ mn.2) *
          ∫ t in (0 : ℝ)..1, w t * (t : ℂ) ^ (mn.1 + mn.2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      ring
    have hI2 : (Complex.Gamma c / (Complex.Gamma a * Complex.Gamma (c - a))) *
        ∫ t in (0 : ℝ)..1, w t * (t : ℂ) ^ (mn.1 + mn.2) =
        (ascPochhammer ℂ (mn.1 + mn.2)).eval a / (ascPochhammer ℂ (mn.1 + mn.2)).eval c :=
      appellF1_beta_term a c ha hac (mn.1 + mn.2)
    have hL : appellF1Coeff a b₁ b₂ c mn.1 mn.2 * x ^ mn.1 * y ^ mn.2 =
        (Ring.multichoose b₁ mn.1 * x ^ mn.1) * (Ring.multichoose b₂ mn.2 * y ^ mn.2) *
          ((ascPochhammer ℂ (mn.1 + mn.2)).eval a / (ascPochhammer ℂ (mn.1 + mn.2)).eval c) := by
      unfold appellF1Coeff
      simp only [TauCeti.Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer]
      ring
    rw [hF, hL, ← hI2]
    ring
  have hS := hDCT.mul_left (Complex.Gamma c / (Complex.Gamma a * Complex.Gamma (c - a)))
  have hfin : HasSum (fun mn : ℕ × ℕ => appellF1Coeff a b₁ b₂ c mn.1 mn.2 * x ^ mn.1 * y ^ mn.2)
      ((Complex.Gamma c / (Complex.Gamma a * Complex.Gamma (c - a))) * ∫ t in (0 : ℝ)..1, w t * (1 - (x : ℂ) * t) ^ (-b₁) * (1 - (y : ℂ) * t) ^ (-b₂)) := by
    convert hS using 1
    funext mn
    exact hterm mn
  unfold appellF1Euler
  exact hfin

/-- Absolute summability of the double series on the polydisc when `0 < re a < re c`. -/
theorem summable_appellF1 {a b₁ b₂ c x y : ℂ} (ha : 0 < a.re) (hac : a.re < c.re)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    Summable fun mn : ℕ × ℕ => appellF1Coeff a b₁ b₂ c mn.1 mn.2 * x ^ mn.1 * y ^ mn.2 := by
  exact (appellF1_hasSum_series ha hac hx hy).summable

/-- **Euler's integral for `F₁`** agrees with the double series on the unit polydisc. -/
theorem appellF1_eq_appellF1Euler {a b₁ b₂ c x y : ℂ} (ha : 0 < a.re) (hac : a.re < c.re)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    appellF1 a b₁ b₂ c x y = appellF1Euler a b₁ b₂ c x y := by
  unfold appellF1
  exact (appellF1_hasSum_series ha hac hx hy).tsum_eq

/-- The real Euler integral is the restriction of the complex one (real arguments `< 1`). -/
theorem ofReal_appellF1R {a b₁ b₂ c x y : ℝ} (ha : 0 < a) (hac : a < c) (hx : x < 1)
    (hy : y < 1) :
    ((appellF1R a b₁ b₂ c x y : ℝ) : ℂ) = appellF1Euler a b₁ b₂ c x y := by
  unfold appellF1R appellF1Euler
  rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
  have hI : ∫ t in (0 : ℝ)..1,
      ((t ^ (a - 1) * (1 - t) ^ (c - a - 1) * (1 - x * t) ^ (-b₁) * (1 - y * t) ^ (-b₂) : ℝ) : ℂ)
      = ∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((c : ℂ) - a - 1) *
          (1 - (x : ℂ) * t) ^ (-(b₁ : ℂ)) * (1 - (y : ℂ) * t) ^ (-(b₂ : ℂ)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    obtain ⟨ht0, ht1⟩ := ht
    have h1t : 0 ≤ 1 - t := by linarith
    have hxt : 0 ≤ 1 - x * t := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.le) ht0]
    have hyt : 0 ≤ 1 - y * t := by nlinarith [mul_nonneg (sub_nonneg.mpr hy.le) ht0]
    simp only
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_cpow ht0, Complex.ofReal_cpow h1t, Complex.ofReal_cpow hxt,
      Complex.ofReal_cpow hyt]
    push_cast
    ring_nf
  rw [hI]
  have hβ : (((ProbabilityTheory.beta a (c - a))⁻¹ : ℝ) : ℂ) =
      Complex.Gamma c / (Complex.Gamma a * Complex.Gamma (c - a)) := by
    rw [ProbabilityTheory.beta, add_sub_cancel]
    push_cast
    rw [← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal]
    push_cast
    rw [inv_div]
  rw [hβ]

/-- On the real polydisc the real Euler integral is Appell's double series. -/
theorem ofReal_appellF1R_eq_appellF1 {a b₁ b₂ c x y : ℝ} (ha : 0 < a) (hac : a < c)
    (hx : |x| < 1) (hy : |y| < 1) :
    ((appellF1R a b₁ b₂ c x y : ℝ) : ℂ) = appellF1 a b₁ b₂ c x y := by
  have ha' : 0 < (a : ℂ).re := by simpa using ha
  have hac' : (a : ℂ).re < (c : ℂ).re := by simpa using hac
  have hx' : ‖(x : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx
  have hy' : ‖(y : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hy
  rw [ofReal_appellF1R ha hac (lt_of_le_of_lt (le_abs_self x) hx)
    (lt_of_le_of_lt (le_abs_self y) hy), appellF1_eq_appellF1Euler ha' hac' hx' hy']

/-- `F₁` with `y = 0` is the Gauss function `₂F₁(a, b₁; c; x)` (real Euler form). -/
theorem appellF1R_zero_right {a b₁ b₂ c x : ℝ} (ha : 0 < a) (hac : a < c) (hx : |x| < 1) :
    appellF1R a b₁ b₂ c x 0 = ₂F₁ b₁ a c x := by
  rw [ordinaryHypergeometric_eq_eulerHyp b₁ ha hac hx]
  unfold appellF1R eulerHyp
  simp only [zero_mul, sub_zero, Real.one_rpow, mul_one]

/-! ### Limb substitution `s = s₋ + x τ` -/

/-- Pointwise kernel identity on the limb: for `τ ∈ (0, 1)`, with `s = s₋ + x τ`,
`x · sKernel(s) = x^{α/2+1} √k τ^{-1/2} (1-τ)^{α/2+1} (1-kτ)^{-1/2} (1 + (p²-z²)/s)`. -/
theorem sKernel_limb_subst {α z p : ℝ} (hp : 0 < p) (hpz : p < z) (h1 : 1 - p < z)
    (h2 : z < 1 + p) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    xVar z p * sKernel α z p (sMinus z p + xVar z p * τ) =
      xVar z p ^ (α / 2 + 1) * √(kVar z p) *
        (τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2 + 1) * (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ))) *
        (1 + (p ^ 2 - z ^ 2) / (sMinus z p + xVar z p * τ)) := by
  obtain ⟨hτ0, hτ1⟩ := hτ
  have hzp : 0 < z - p := by linarith
  have hx : xVar z p = 1 - (z - p) ^ 2 := rfl
  have hx0 : 0 < xVar z p := by rw [hx]; nlinarith
  have hz : 0 < z := by linarith
  have hpos4 : 0 < 4 * z * p := mul_pos (mul_pos (by norm_num) hz) hp
  have hk : kVar z p * (4 * z * p) = 1 - (z - p) ^ 2 := by
    unfold kVar xVar
    exact div_mul_cancel₀ _ hpos4.ne'
  have hk0 : 0 < kVar z p := by
    unfold kVar; exact div_pos hx0 hpos4
  have hk1 : kVar z p < 1 := by
    have : 1 - (z - p) ^ 2 < 4 * z * p := by nlinarith
    nlinarith
  have hkτ : 0 < 1 - kVar z p * τ := by nlinarith
  have hsqk : 0 < √(kVar z p) := Real.sqrt_pos.mpr hk0
  have hsqt : 0 < √τ := Real.sqrt_pos.mpr hτ0
  have hsqkτ : 0 < √(1 - kVar z p * τ) := Real.sqrt_pos.mpr hkτ
  have h1s : 1 - (sMinus z p + xVar z p * τ) = xVar z p * (1 - τ) := by
    unfold sMinus xVar; ring
  have hs_minus : sMinus z p + xVar z p * τ - sMinus z p = xVar z p * τ := by
    unfold sMinus; ring
  have hs_plus : sPlus z p - (sMinus z p + xVar z p * τ) = 4 * z * p * (1 - kVar z p * τ) := by
    unfold sPlus sMinus xVar at *
    linear_combination τ * hk
  have hA : (sMinus z p + xVar z p * τ - sMinus z p) * (sPlus z p - (sMinus z p + xVar z p * τ))
      = xVar z p * τ * (4 * z * p * (1 - kVar z p * τ)) := by
    rw [hs_minus, hs_plus]
  have hxk : xVar z p = kVar z p * (4 * z * p) := by rw [hk]; exact hx
  have hkinv : xVar z p ^ 2 * (kVar z p)⁻¹ = xVar z p * (4 * z * p) := by
    have hk0' : kVar z p ≠ 0 := hk0.ne'
    rw [hxk]; field_simp
  have hsq : xVar z p * τ * (4 * z * p * (1 - kVar z p * τ)) =
      (xVar z p * (√(kVar z p))⁻¹ * √τ * √(1 - kVar z p * τ)) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hk0.le, Real.sq_sqrt hτ0.le,
      Real.sq_sqrt hkτ.le]
    linear_combination (-(τ * (1 - kVar z p * τ))) * hkinv
  have hsqrt : √(xVar z p * τ * (4 * z * p * (1 - kVar z p * τ)))
      = xVar z p * (√(kVar z p))⁻¹ * √τ * √(1 - kVar z p * τ) := by
    rw [hsq, Real.sqrt_sq]
    exact mul_nonneg (mul_nonneg (mul_nonneg hx0.le (inv_nonneg.mpr hsqk.le)) hsqt.le) hsqkτ.le
  have hτp : τ ^ (-(1 / 2 : ℝ)) = (√τ)⁻¹ := by
    rw [Real.rpow_neg hτ0.le, Real.sqrt_eq_rpow]
  have hκp : (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ)) = (√(1 - kVar z p * τ))⁻¹ := by
    rw [Real.rpow_neg hkτ.le, Real.sqrt_eq_rpow]
  rw [sKernel, hA, hsqrt, h1s, Real.mul_rpow hx0.le (by linarith), hτp, hκp]
  field_simp

/-- `1/s = (z-p)⁻² (1 - y τ)⁻¹` with `y = -x/(z-p)²` (limb Appell argument). -/
theorem inv_limb_s {z p : ℝ} (hpz : p < z) (τ : ℝ) :
    (sMinus z p + xVar z p * τ)⁻¹ =
      ((z - p) ^ 2)⁻¹ * (1 - (-xVar z p / (z - p) ^ 2) * τ) ^ (-(1 : ℝ)) := by
  have hzp : z - p ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpz)
  have hd : (z - p) ^ 2 ≠ 0 := pow_ne_zero 2 hzp
  have h : 1 - (-xVar z p / (z - p) ^ 2) * τ = (sMinus z p + xVar z p * τ) / (z - p) ^ 2 := by
    unfold sMinus; field_simp; ring
  rw [h, Real.rpow_neg_one, inv_div, ← mul_div_assoc, inv_mul_cancel₀ hd, one_div]

/-- Interval integrals over `[0, 1]` depend only on the values in `(0, 1)`. -/
private theorem integral_congr_Ioo {f g : ℝ → ℝ} (h : ∀ t ∈ Ioo (0 : ℝ) 1, f t = g t) :
    ∫ t in (0 : ℝ)..1, f t = ∫ t in (0 : ℝ)..1, g t := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht => h t ht

/-- The limb integrand `τ^{-1/2} (1-τ)^{α/2+1} (1-kτ)^{-1/2}` is interval integrable. -/
private theorem intervalIntegrable_limbW {α k : ℝ} (hα : 0 < α) (hk : k < 1) :
    IntervalIntegrable (fun τ : ℝ => τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2 + 1) *
      (1 - k * τ) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
  have h := intervalIntegrable_eulerHyp_integrand (1 / 2 : ℝ) (b := 1 / 2) (c := (α + 5) / 2)
    (x := k) (by norm_num) (by linarith) hk
  convert h using 1
  funext τ
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, show (α + 5) / 2 - 1 / 2 - 1 = α / 2 + 1 by ring]

/-- The limb integral `∫ τ^{-1/2}(1-τ)^{α/2+1}(1-kτ)^{-1/2}` is `B(1/2, α/2+2) ₂F₁(1/2,1/2;(α+5)/2;k)`. -/
private theorem integral_limbW_eq {α k : ℝ} (hα : 0 < α) (hk : |k| < 1) :
    ∫ τ in (0 : ℝ)..1, τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2 + 1) * (1 - k * τ) ^ (-(1 / 2 : ℝ)) =
      ProbabilityTheory.beta (1 / 2) (α / 2 + 2) *
        ₂F₁ (1 / 2 : ℝ) (1 / 2) ((α + 5) / 2) k := by
  have hbc : (1 / 2 : ℝ) < (α + 5) / 2 := by linarith
  rw [ordinaryHypergeometric_eq_eulerHyp (1 / 2 : ℝ) (by norm_num) hbc hk]
  unfold eulerHyp
  rw [show (α + 5) / 2 - 1 / 2 - 1 = α / 2 + 1 by ring,
    show (α + 5) / 2 - 1 / 2 = α / 2 + 2 by ring]
  have hB : ProbabilityTheory.beta (1 / 2) (α / 2 + 2) ≠ 0 :=
    (ProbabilityTheory.beta_pos (by norm_num) (by linarith)).ne'
  rw [← mul_assoc, mul_inv_cancel₀ hB, one_mul]
  congr 1
  funext τ
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]

/-- The limb integral with the extra factor `(1 - yτ)^{-1}` is `B(1/2, α/2+2) F₁(...)`. -/
private theorem integral_limbW_appell {α k y : ℝ} (hα : 0 < α) :
    ∫ τ in (0 : ℝ)..1, τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2 + 1) * (1 - k * τ) ^ (-(1 / 2 : ℝ)) *
        (1 - y * τ) ^ (-(1 : ℝ)) =
      ProbabilityTheory.beta (1 / 2) (α / 2 + 2) *
        appellF1R (1 / 2) (1 / 2) 1 ((α + 5) / 2) k y := by
  unfold appellF1R
  rw [show (α + 5) / 2 - 1 / 2 = α / 2 + 2 by ring]
  have hB : ProbabilityTheory.beta (1 / 2) (α / 2 + 2) ≠ 0 :=
    (ProbabilityTheory.beta_pos (by norm_num) (by linarith)).ne'
  rw [← mul_assoc, mul_inv_cancel₀ hB, one_mul]
  congr 1
  funext τ
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, show α / 2 + 2 - 1 = α / 2 + 1 by ring]

/-- **Eq. (231)**: limb closed form in `₂F₁` and Appell `F₁`. -/
theorem P_alpha_limb_appellF1 {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hpz : p < z)
    (h1 : 1 - p < z) (h2 : z < 1 + p) :
    P_alpha α z p =
      -(xVar z p ^ (α / 2 + 1) * √(kVar z p) / (α + 2)) *
        ProbabilityTheory.beta (1 / 2) (α / 2 + 2) *
        (₂F₁ (1 / 2 : ℝ) (1 / 2) ((α + 5) / 2) (kVar z p) -
          (z + p) / (z - p) *
            appellF1R (1 / 2) (1 / 2) 1 ((α + 5) / 2) (kVar z p) (-xVar z p / (z - p) ^ 2)) := by
  have hz : 0 < z := by linarith
  have hzp0 : 0 < z - p := by linarith
  have hx0 : 0 < xVar z p := by unfold xVar; nlinarith
  have hpos4 : 0 < 4 * z * p := mul_pos (mul_pos (by norm_num) hz) hp
  have hk0 : 0 < kVar z p := by unfold kVar; exact div_pos hx0 hpos4
  have hk1 : kVar z p < 1 := by
    unfold kVar; rw [div_lt_one hpos4]; unfold xVar; nlinarith
  have hkabs : |kVar z p| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hsq : 0 < (z - p) ^ 2 := pow_pos hzp0 2
  have hyneg : -xVar z p / (z - p) ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) hsq
  have hGc : ContinuousOn (fun τ : ℝ => (1 - (-xVar z p / (z - p) ^ 2) * τ) ^ (-(1 : ℝ)))
      (uIcc 0 1) := by
    apply ContinuousOn.rpow_const (by fun_prop)
    intro τ hτ
    rw [uIcc_of_le zero_le_one] at hτ
    have hpos : 0 < 1 - (-xVar z p / (z - p) ^ 2) * τ := by nlinarith [hτ.1, hτ.2, hyneg]
    exact Or.inl hpos.ne'
  have hW := intervalIntegrable_limbW hα hk1
  have hWG := hW.mul_continuousOn hGc
  -- Step 1: the s-form
  rw [P_alpha_eq_s_integral_limb hα hp hpz h1 h2]
  -- Step 2: substitution `s = s₋ + x τ`
  have hsub : ∫ s in sMinus z p..1, sKernel α z p s =
      xVar z p * ∫ τ in (0 : ℝ)..1, sKernel α z p (xVar z p * τ + sMinus z p) := by
    have h := intervalIntegral.smul_integral_comp_mul_add (f := sKernel α z p) (a := 0) (b := 1)
      (xVar z p) (sMinus z p)
    rw [smul_eq_mul, mul_zero, zero_add, mul_one,
      show xVar z p + sMinus z p = 1 by unfold xVar sMinus; ring] at h
    exact h.symm
  -- Step 3: pointwise kernel identity (Eq. limb substitution)
  have hpt : ∀ τ ∈ Ioo (0 : ℝ) 1, xVar z p * sKernel α z p (xVar z p * τ + sMinus z p) =
      xVar z p ^ (α / 2 + 1) * √(kVar z p) * (τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2 + 1) *
        (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ))) *
        (1 + (p ^ 2 - z ^ 2) / (sMinus z p + xVar z p * τ)) := by
    intro τ hτ
    rw [add_comm (xVar z p * τ) (sMinus z p)]
    exact sKernel_limb_subst hp hpz h1 h2 hτ
  rw [hsub, ← intervalIntegral.integral_const_mul, integral_congr_Ioo hpt]
  -- Step 4: split `1 + q/s` with `1/s = (z-p)⁻² (1 - yτ)⁻¹`
  have hsplit : (∫ τ in (0 : ℝ)..1, xVar z p ^ (α / 2 + 1) * √(kVar z p) *
      (τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2 + 1) * (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ))) *
      (1 + (p ^ 2 - z ^ 2) / (sMinus z p + xVar z p * τ))) =
      (xVar z p ^ (α / 2 + 1) * √(kVar z p)) *
        (∫ τ in (0 : ℝ)..1, τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2 + 1) *
          (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ))) +
      (xVar z p ^ (α / 2 + 1) * √(kVar z p) * (p ^ 2 - z ^ 2) * ((z - p) ^ 2)⁻¹) *
        (∫ τ in (0 : ℝ)..1, τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2 + 1) *
          (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ)) * (1 - (-xVar z p / (z - p) ^ 2) * τ) ^ (-(1 : ℝ))) := by
    have e : ∀ τ : ℝ, xVar z p ^ (α / 2 + 1) * √(kVar z p) *
        (τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2 + 1) * (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ))) *
        (1 + (p ^ 2 - z ^ 2) / (sMinus z p + xVar z p * τ)) =
        (xVar z p ^ (α / 2 + 1) * √(kVar z p)) *
          (τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2 + 1) * (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ))) +
        (xVar z p ^ (α / 2 + 1) * √(kVar z p) * (p ^ 2 - z ^ 2) * ((z - p) ^ 2)⁻¹) *
          ((τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2 + 1) * (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ))) *
            (1 - (-xVar z p / (z - p) ^ 2) * τ) ^ (-(1 : ℝ))) := by
      intro τ
      rw [div_eq_mul_inv (p ^ 2 - z ^ 2) (sMinus z p + xVar z p * τ), inv_limb_s hpz τ]
      ring
    rw [intervalIntegral.integral_congr (fun τ _ => e τ),
      intervalIntegral.integral_add (hW.const_mul _) (hWG.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  -- Step 5: the two Beta-weighted integrals
  rw [hsplit, integral_limbW_eq hα hkabs, integral_limbW_appell (k := kVar z p)
    (y := -xVar z p / (z - p) ^ 2) hα]
  have hq : (p ^ 2 - z ^ 2) * ((z - p) ^ 2)⁻¹ = -((z + p) / (z - p)) := by
    field_simp
    ring
  linear_combination (-(α + 2)⁻¹ * (xVar z p ^ (α / 2 + 1) * √(kVar z p)) *
    ProbabilityTheory.beta (1 / 2) (α / 2 + 2) *
    appellF1R (1 / 2) (1 / 2) 1 ((α + 5) / 2) (kVar z p) (-xVar z p / (z - p) ^ 2)) * hq

/-! ### Interior substitution `s = s₋ + 4 z p t` -/

/-- Pointwise kernel identity in the interior: for `t ∈ (0, 1)`, with `s = s₋ + 4 z p t`,
`4 z p · sKernel(s) = x^{α/2+1} t^{-1/2} (1-t)^{-1/2} (1-κt)^{α/2+1} (1 + (p²-z²)/s)`. -/
theorem sKernel_interior_subst {α z p : ℝ} (hp : 0 < p) (hpz : p < z) (hzp : z + p < 1)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    4 * z * p * sKernel α z p (sMinus z p + 4 * z * p * t) =
      xVar z p ^ (α / 2 + 1) *
        (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
          (1 - kappaVar z p * t) ^ (α / 2 + 1)) *
        (1 + (p ^ 2 - z ^ 2) / (sMinus z p + 4 * z * p * t)) := by
  obtain ⟨ht0, ht1⟩ := ht
  have hz : 0 < z := by linarith
  have hzp0 : 0 < z - p := by linarith
  have hpos4 : 0 < 4 * z * p := mul_pos (mul_pos (by norm_num) hz) hp
  have hx : xVar z p = 1 - (z - p) ^ 2 := rfl
  have hx0 : 0 < xVar z p := by rw [hx]; nlinarith
  have hκ0 : 0 < kappaVar z p := div_pos hpos4 hx0
  have hxκ : kappaVar z p * xVar z p = 4 * z * p := div_mul_cancel₀ _ hx0.ne'
  have hκ1 : kappaVar z p < 1 := by
    unfold kappaVar
    rw [div_lt_one hx0, hx]
    nlinarith
  have hκt : 0 < 1 - kappaVar z p * t := by nlinarith
  have ht1' : 0 < 1 - t := by linarith
  have hsqt : 0 < √t := Real.sqrt_pos.mpr ht0
  have hsqt1 : 0 < √(1 - t) := Real.sqrt_pos.mpr ht1'
  have h1s : 1 - (sMinus z p + 4 * z * p * t) = xVar z p * (1 - kappaVar z p * t) := by
    unfold sMinus
    linear_combination t * hxκ - hx
  have hs_minus : sMinus z p + 4 * z * p * t - sMinus z p = 4 * z * p * t := by
    unfold sMinus; ring
  have hs_plus : sPlus z p - (sMinus z p + 4 * z * p * t) = 4 * z * p * (1 - t) := by
    unfold sPlus sMinus; ring
  have hA : (sMinus z p + 4 * z * p * t - sMinus z p) *
      (sPlus z p - (sMinus z p + 4 * z * p * t)) = 4 * z * p * t * (4 * z * p * (1 - t)) := by
    rw [hs_minus, hs_plus]
  have hsq : 4 * z * p * t * (4 * z * p * (1 - t)) =
      (4 * z * p * √t * √(1 - t)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt ht0.le, Real.sq_sqrt ht1'.le]
    ring
  have hsqrt : √(4 * z * p * t * (4 * z * p * (1 - t))) = 4 * z * p * √t * √(1 - t) := by
    rw [hsq, Real.sqrt_sq]
    exact mul_nonneg (mul_nonneg hpos4.le hsqt.le) hsqt1.le
  have htp : t ^ (-(1 / 2 : ℝ)) = (√t)⁻¹ := by
    rw [Real.rpow_neg ht0.le, Real.sqrt_eq_rpow]
  have h1tp : (1 - t) ^ (-(1 / 2 : ℝ)) = (√(1 - t))⁻¹ := by
    rw [Real.rpow_neg ht1'.le, Real.sqrt_eq_rpow]
  rw [sKernel, hA, hsqrt, h1s, Real.mul_rpow hx0.le hκt.le, htp, h1tp]
  field_simp

/-- `B(1/2, 1/2) = π`. -/
private theorem beta_half_half : ProbabilityTheory.beta (1 / 2) (1 / 2) = π := by
  unfold ProbabilityTheory.beta
  rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one, Real.Gamma_one_half_eq, div_one,
    Real.mul_self_sqrt Real.pi_pos.le]

/-- `1/s = s₋⁻¹ (1 - y t)⁻¹` on the interior ray, with `y = -4zp/(z-p)²`. -/
private theorem inv_interior_s {z p : ℝ} (hpz : p < z) (t : ℝ) :
    (sMinus z p + 4 * z * p * t)⁻¹ =
      ((z - p) ^ 2)⁻¹ * (1 - (-(4 * z * p) / (z - p) ^ 2) * t) ^ (-(1 : ℝ)) := by
  have hzp : z - p ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpz)
  have hd : (z - p) ^ 2 ≠ 0 := pow_ne_zero 2 hzp
  have h : 1 - (-(4 * z * p) / (z - p) ^ 2) * t = (sMinus z p + 4 * z * p * t) / (z - p) ^ 2 := by
    unfold sMinus; field_simp; ring
  rw [h, Real.rpow_neg_one, inv_div, ← mul_div_assoc, inv_mul_cancel₀ hd, one_div]

/-- The interior integrand `t^{-1/2}(1-t)^{-1/2}(1-κt)^{α/2+1}` is interval integrable. -/
private theorem intervalIntegrable_interiorV {α κ : ℝ} (hα : 0 < α) (hκ : κ < 1) :
    IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
      (1 - κ * t) ^ (α / 2 + 1)) volume 0 1 := by
  have h := intervalIntegrable_eulerHyp_integrand (-α / 2 - 1) (b := 1 / 2) (c := 1)
    (x := κ) (by norm_num) (by norm_num) hκ
  convert h using 1
  funext t
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, show (1 : ℝ) - 1 / 2 - 1 = -(1 / 2) by norm_num,
    show -(-α / 2 - 1) = α / 2 + 1 by ring]

/-- `∫ t^{-1/2}(1-t)^{-1/2}(1-κt)^{α/2+1} = π ₂F₁(-α/2-1, 1/2; 1; κ)`. -/
private theorem integral_interiorV_eq {α κ : ℝ} (hκ : |κ| < 1) :
    ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
        (1 - κ * t) ^ (α / 2 + 1) =
      π * ₂F₁ (-α / 2 - 1 : ℝ) (1 / 2) 1 κ := by
  rw [ordinaryHypergeometric_eq_eulerHyp (-α / 2 - 1 : ℝ) (by norm_num) (by norm_num) hκ]
  unfold eulerHyp
  rw [show (1 : ℝ) - 1 / 2 - 1 = -(1 / 2) by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    beta_half_half, show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, show -(-α / 2 - 1) = α / 2 + 1 by ring]
  have hπ : π ≠ 0 := Real.pi_pos.ne'
  rw [← mul_assoc, mul_inv_cancel₀ hπ, one_mul]

/-- `∫ t^{-1/2}(1-t)^{-1/2}(1-κt)^{α/2+1}(1-yt)^{-1} = π F₁(1/2; -α/2-1, 1; 1; κ, y)`. -/
private theorem integral_interiorVG_eq {α κ y : ℝ} :
    ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
        (1 - κ * t) ^ (α / 2 + 1) * (1 - y * t) ^ (-(1 : ℝ)) =
      π * appellF1R (1 / 2) (-α / 2 - 1) 1 1 κ y := by
  unfold appellF1R
  rw [show (1 : ℝ) - 1 / 2 - 1 = -(1 / 2) by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    beta_half_half]
  have hπ : π ≠ 0 := Real.pi_pos.ne'
  rw [← mul_assoc, mul_inv_cancel₀ hπ, one_mul]
  congr 1
  funext t
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, show -(-α / 2 - 1) = α / 2 + 1 by ring]

/-- **Eq. (238)**: interior closed form in `₂F₁` and Appell `F₁` (`z + p < 1`, so `κ < 1`). -/
theorem P_alpha_interior_appellF1 {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hpz : p < z)
    (hzp : z + p < 1) :
    P_alpha α z p =
      -(π * xVar z p ^ (α / 2 + 1) / (α + 2)) *
        (₂F₁ (-α / 2 - 1 : ℝ) (1 / 2) 1 (kappaVar z p) -
          (z + p) / (z - p) *
            appellF1R (1 / 2) (-α / 2 - 1) 1 1 (kappaVar z p)
              (-(4 * z * p) / (z - p) ^ 2)) := by
  have hzp0 : 0 < z - p := by linarith
  have hz : 0 < z := by linarith
  have hx0 : 0 < xVar z p := by unfold xVar; nlinarith
  have hpos4 : 0 < 4 * z * p := mul_pos (mul_pos (by norm_num) hz) hp
  have hκ0 : 0 < kappaVar z p := by unfold kappaVar; exact div_pos hpos4 hx0
  have hκ1 : kappaVar z p < 1 := by
    unfold kappaVar; rw [div_lt_one hx0]; unfold xVar; nlinarith
  have hκabs : |kappaVar z p| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hsq : 0 < (z - p) ^ 2 := pow_pos hzp0 2
  have hyneg : -(4 * z * p) / (z - p) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by linarith) hsq
  have hGc : ContinuousOn (fun t : ℝ => (1 - (-(4 * z * p) / (z - p) ^ 2) * t) ^ (-(1 : ℝ)))
      (uIcc 0 1) := by
    apply ContinuousOn.rpow_const (by fun_prop)
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hpos : 0 < 1 - (-(4 * z * p) / (z - p) ^ 2) * t := by nlinarith [ht.1, ht.2, hyneg]
    exact Or.inl hpos.ne'
  have hV := intervalIntegrable_interiorV hα hκ1
  have hVG := hV.mul_continuousOn hGc
  -- Step 1: the s-form on the interior
  rw [P_alpha_eq_s_integral_interior hα hp hpz hzp.le]
  -- Step 2: substitution `s = s₋ + 4 z p t`
  have hsub : ∫ s in sMinus z p..sPlus z p, sKernel α z p s =
      4 * z * p * ∫ t in (0 : ℝ)..1, sKernel α z p (4 * z * p * t + sMinus z p) := by
    have h := intervalIntegral.smul_integral_comp_mul_add (f := sKernel α z p) (a := 0) (b := 1)
      (4 * z * p) (sMinus z p)
    rw [smul_eq_mul, mul_zero, zero_add, mul_one,
      show 4 * z * p + sMinus z p = sPlus z p by unfold sPlus sMinus; ring] at h
    exact h.symm
  -- Step 3: pointwise identity (Eq. interior substitution)
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1, 4 * z * p * sKernel α z p (4 * z * p * t + sMinus z p) =
      xVar z p ^ (α / 2 + 1) * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
        (1 - kappaVar z p * t) ^ (α / 2 + 1)) *
        (1 + (p ^ 2 - z ^ 2) / (sMinus z p + 4 * z * p * t)) := by
    intro t ht
    rw [add_comm (4 * z * p * t) (sMinus z p)]
    exact sKernel_interior_subst hp hpz hzp ht
  rw [hsub, ← intervalIntegral.integral_const_mul, integral_congr_Ioo hpt]
  -- Step 4: split `1 + q/s`
  have hsplit : (∫ t in (0 : ℝ)..1, xVar z p ^ (α / 2 + 1) *
      (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - kappaVar z p * t) ^ (α / 2 + 1)) *
      (1 + (p ^ 2 - z ^ 2) / (sMinus z p + 4 * z * p * t))) =
      (xVar z p ^ (α / 2 + 1)) * (∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
        (1 - kappaVar z p * t) ^ (α / 2 + 1)) +
      (xVar z p ^ (α / 2 + 1) * (p ^ 2 - z ^ 2) * ((z - p) ^ 2)⁻¹) *
        (∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
          (1 - kappaVar z p * t) ^ (α / 2 + 1) * (1 - (-(4 * z * p) / (z - p) ^ 2) * t) ^ (-(1 : ℝ))) := by
    have e : ∀ t : ℝ, xVar z p ^ (α / 2 + 1) *
        (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - kappaVar z p * t) ^ (α / 2 + 1)) *
        (1 + (p ^ 2 - z ^ 2) / (sMinus z p + 4 * z * p * t)) =
        (xVar z p ^ (α / 2 + 1)) * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
          (1 - kappaVar z p * t) ^ (α / 2 + 1)) +
        (xVar z p ^ (α / 2 + 1) * (p ^ 2 - z ^ 2) * ((z - p) ^ 2)⁻¹) *
          ((t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - kappaVar z p * t) ^ (α / 2 + 1)) *
            (1 - (-(4 * z * p) / (z - p) ^ 2) * t) ^ (-(1 : ℝ))) := by
      intro t
      rw [div_eq_mul_inv (p ^ 2 - z ^ 2) (sMinus z p + 4 * z * p * t), inv_interior_s hpz t]
      ring
    rw [intervalIntegral.integral_congr (fun t _ => e t),
      intervalIntegral.integral_add (hV.const_mul _) (hVG.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  -- Step 5: the two Beta-weighted integrals
  rw [hsplit, integral_interiorV_eq hκabs, integral_interiorVG_eq]
  have hq : (p ^ 2 - z ^ 2) * ((z - p) ^ 2)⁻¹ = -((z + p) / (z - p)) := by
    field_simp
    ring
  linear_combination (-(α + 2)⁻¹ * xVar z p ^ (α / 2 + 1) * π *
    appellF1R (1 / 2) (-α / 2 - 1) 1 1 (kappaVar z p) (-(4 * z * p) / (z - p) ^ 2)) * hq

/-! ### Single-index geometric series, Eqs. (247) and (253) -/

/-- Geometric expansion `1 + (p²-z²)/s = ∑_j ζ_j ξ^j` with `s = 1 - x ξ`, `ξ ∈ [0, 1]`. -/
theorem hasSum_zetaCoeff {z p : ℝ} (hp : 0 < p) (hpz : p < z) (hz1 : z - p < 1) {ξ : ℝ}
    (hξ : ξ ∈ Icc (0 : ℝ) 1) :
    HasSum (fun j : ℕ => zetaCoeff z p j * ξ ^ j) (1 + (p ^ 2 - z ^ 2) / (1 - xVar z p * ξ)) := by
  have hzp0 : 0 < z - p := by linarith
  have hsq0 : 0 < (z - p) ^ 2 := by positivity
  have hsq1 : (z - p) ^ 2 < 1 := by nlinarith
  have hx0 : 0 < xVar z p := by unfold xVar; linarith
  have hx1 : xVar z p < 1 := by unfold xVar; linarith
  have hu0 : 0 ≤ xVar z p * ξ := mul_nonneg hx0.le hξ.1
  have hu1 : xVar z p * ξ < 1 := by nlinarith [hξ.2]
  have hgeom := hasSum_geometric_of_lt_one hu0 hu1
  have h1 := (hgeom.mul_left (p ^ 2 - z ^ 2)).add (hasSum_ite_eq (0 : ℕ) (1 : ℝ))
  convert h1 using 1
  · funext j
    cases j with
    | zero => simp [zetaCoeff]; ring
    | succ j =>
      simp [zetaCoeff, mul_pow]
      ring
  · have : 1 - xVar z p * ξ ≠ 0 := by linarith
    field_simp
    ring

/-- The coefficients `ζ_j` are dominated by a geometric sequence (`0 < x < 1`). -/
private theorem summable_abs_zetaCoeff {z p : ℝ} (hx0 : 0 < xVar z p) (hx1 : xVar z p < 1) :
    Summable fun j : ℕ => |zetaCoeff z p j| := by
  have hgeo : Summable fun j : ℕ => (|1 + p ^ 2 - z ^ 2| + |p ^ 2 - z ^ 2|) * xVar z p ^ j :=
    (summable_geometric_of_lt_one hx0.le hx1).mul_left _
  refine Summable.of_nonneg_of_le (fun j => abs_nonneg _) (fun j => ?_) hgeo
  cases j with
  | zero => simp [zetaCoeff, abs_nonneg]
  | succ j =>
    simp only [zetaCoeff, abs_mul, abs_pow]
    have h1 : |xVar z p| ^ (j + 1) = xVar z p ^ (j + 1) := by
      rw [abs_of_pos hx0]
    rw [h1]
    have h2 : 0 ≤ xVar z p ^ (j + 1) := pow_nonneg hx0.le _
    nlinarith [abs_nonneg (1 + p ^ 2 - z ^ 2), abs_nonneg (p ^ 2 - z ^ 2), abs_nonneg (p ^ 2 - z ^ 2)]

/-- Shifted limb integral: `∫ τ^{-1/2}(1-τ)^{α/2+1+m}(1-kτ)^{-1/2} = B(1/2, α/2+2+m) ₂F₁(...)`. -/
private theorem integral_limbW_shift {α k m : ℝ} (hα : 0 < α) (hm : 0 ≤ m) (hk : |k| < 1) :
    ∫ τ in (0 : ℝ)..1, τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2 + 1 + m) * (1 - k * τ) ^ (-(1 / 2 : ℝ)) =
      ProbabilityTheory.beta (1 / 2) (α / 2 + 2 + m) *
        ₂F₁ (1 / 2 : ℝ) (1 / 2) ((α + 5) / 2 + m) k := by
  have hbc : (1 / 2 : ℝ) < (α + 5) / 2 + m := by linarith
  rw [ordinaryHypergeometric_eq_eulerHyp (1 / 2 : ℝ) (by norm_num) hbc hk]
  unfold eulerHyp
  rw [show (α + 5) / 2 + m - 1 / 2 - 1 = α / 2 + 1 + m by ring,
    show (α + 5) / 2 + m - 1 / 2 = α / 2 + 2 + m by ring]
  have hB : ProbabilityTheory.beta (1 / 2) (α / 2 + 2 + m) ≠ 0 :=
    (ProbabilityTheory.beta_pos (by norm_num) (by linarith)).ne'
  rw [← mul_assoc, mul_inv_cancel₀ hB, one_mul]
  congr 1
  funext τ
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]

/-- Shifted interior integral: `∫ t^{-1/2}(1-t)^{-1/2}(1-κt)^{α/2+1+m} = π ₂F₁(-α/2-1-m,1/2;1;κ)`. -/
private theorem integral_interiorV_shift {α κ m : ℝ} (hκ : |κ| < 1) :
    ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
        (1 - κ * t) ^ (α / 2 + 1 + m) =
      π * ₂F₁ (-α / 2 - 1 - m : ℝ) (1 / 2) 1 κ := by
  rw [ordinaryHypergeometric_eq_eulerHyp (-α / 2 - 1 - m : ℝ) (by norm_num) (by norm_num) hκ]
  unfold eulerHyp
  rw [show (1 : ℝ) - 1 / 2 - 1 = -(1 / 2) by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    beta_half_half, show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num,
    show -(-α / 2 - 1 - m) = α / 2 + 1 + m by ring]
  have hπ : π ≠ 0 := Real.pi_pos.ne'
  rw [← mul_assoc, mul_inv_cancel₀ hπ, one_mul]

/-- **Eq. (247)**: limb single-index series of Gauss functions in `k`. -/
theorem P_alpha_limb_series {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hpz : p < z)
    (h1 : 1 - p < z) (h2 : z < 1 + p) :
    HasSum (fun j : ℕ =>
        -(xVar z p ^ (α / 2 + 1) * √(kVar z p) / (α + 2)) * zetaCoeff z p j *
          ProbabilityTheory.beta (1 / 2) (α / 2 + 2 + j) *
          ₂F₁ (1 / 2 : ℝ) (1 / 2) ((α + 5) / 2 + j) (kVar z p))
      (P_alpha α z p) := by
  have hzp0 : 0 < z - p := by linarith
  have hx0 : 0 < xVar z p := by unfold xVar; nlinarith
  have hx1 : xVar z p < 1 := by unfold xVar; nlinarith
  have hk0 : 0 < kVar z p := by
    unfold kVar; exact div_pos hx0 (mul_pos (mul_pos (by norm_num) (by linarith)) hp)
  have hk1 : kVar z p < 1 := by
    unfold kVar
    rw [div_lt_one (mul_pos (mul_pos (by norm_num) (by linarith)) hp)]
    unfold xVar; nlinarith
  have hkabs : |kVar z p| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hW := intervalIntegrable_limbW hα hk1
  have hζ := summable_abs_zetaCoeff hx0 hx1
  -- Step 1: `P_α` as an integral of `K W(τ) (1 + q/s(τ))`
  have hsub : ∫ s in sMinus z p..1, sKernel α z p s =
      xVar z p * ∫ τ in (0 : ℝ)..1, sKernel α z p (xVar z p * τ + sMinus z p) := by
    have h := intervalIntegral.smul_integral_comp_mul_add (f := sKernel α z p) (a := 0) (b := 1)
      (xVar z p) (sMinus z p)
    rw [smul_eq_mul, mul_zero, zero_add, mul_one,
      show xVar z p + sMinus z p = 1 by unfold xVar sMinus; ring] at h
    exact h.symm
  have hpt : ∀ τ ∈ Ioo (0 : ℝ) 1, xVar z p * sKernel α z p (xVar z p * τ + sMinus z p) =
      xVar z p ^ (α / 2 + 1) * √(kVar z p) * (τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2 + 1) *
        (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ))) *
        (1 + (p ^ 2 - z ^ 2) / (sMinus z p + xVar z p * τ)) := by
    intro τ hτ
    rw [add_comm (xVar z p * τ) (sMinus z p)]
    exact sKernel_limb_subst hp hpz h1 h2 hτ
  have hP : P_alpha α z p = -(α + 2)⁻¹ * ∫ τ in (0 : ℝ)..1,
      xVar z p ^ (α / 2 + 1) * √(kVar z p) * (τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2 + 1) *
        (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ))) *
        (1 + (p ^ 2 - z ^ 2) / (sMinus z p + xVar z p * τ)) := by
    rw [P_alpha_eq_s_integral_limb hα hp hpz h1 h2, hsub, ← intervalIntegral.integral_const_mul,
      integral_congr_Ioo hpt]
  -- Step 2: dominated convergence over the series index `j`
  -- termwise integrals
  have hF_int : ∀ j : ℕ, ∫ τ in (0 : ℝ)..1, xVar z p ^ (α / 2 + 1) * √(kVar z p) * (τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2 + 1) * (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ))) *
      (zetaCoeff z p j * (1 - τ) ^ j) =
      xVar z p ^ (α / 2 + 1) * √(kVar z p) * zetaCoeff z p j *
        (ProbabilityTheory.beta (1 / 2) (α / 2 + 2 + (j : ℝ)) *
          ₂F₁ (1 / 2 : ℝ) (1 / 2) ((α + 5) / 2 + (j : ℝ)) (kVar z p)) := by
    intro j
    have e : ∀ τ ∈ Ioo (0 : ℝ) 1, xVar z p ^ (α / 2 + 1) * √(kVar z p) * (τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2 + 1) * (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ))) *
        (zetaCoeff z p j * (1 - τ) ^ j) =
        xVar z p ^ (α / 2 + 1) * √(kVar z p) * zetaCoeff z p j *
          (τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2 + 1 + (j : ℝ)) * (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ))) := by
      intro τ hτ
      rw [Real.rpow_add (by linarith [hτ.2] : (0 : ℝ) < 1 - τ) (α / 2 + 1) (j : ℝ),
        Real.rpow_natCast]
      ring
    rw [integral_congr_Ioo e, intervalIntegral.integral_const_mul,
      integral_limbW_shift hα (Nat.cast_nonneg j) hkabs]
  -- measurability
  have hmeas : ∀ j : ℕ, AEStronglyMeasurable (fun τ : ℝ => xVar z p ^ (α / 2 + 1) * √(kVar z p) * (τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2 + 1) * (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ))) *
      (zetaCoeff z p j * (1 - τ) ^ j)) (volume.restrict (uIoc (0 : ℝ) 1)) := by
    intro j
    refine Measurable.aestronglyMeasurable ?_
    fun_prop
  -- domination
  have hbnd : ∀ j : ℕ, ∀ᵐ τ ∂(volume : Measure ℝ), τ ∈ uIoc (0 : ℝ) 1 →
      ‖xVar z p ^ (α / 2 + 1) * √(kVar z p) * (τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2 + 1) * (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ))) * (zetaCoeff z p j * (1 - τ) ^ j)‖ ≤
        ‖xVar z p ^ (α / 2 + 1) * √(kVar z p) * (τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2 + 1) * (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ)))‖ * |zetaCoeff z p j| := by
    intro j
    refine ae_of_all _ fun τ hτ => ?_
    rw [uIoc_of_le zero_le_one] at hτ
    have h1τ : |1 - τ| ≤ 1 := by rw [abs_of_nonneg (by linarith [hτ.2])]; linarith [hτ.1]
    have hpow : |1 - τ| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg _) h1τ
    simp only [norm_mul, Real.norm_eq_abs, abs_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) hpow) (by positivity)
  have hbsum : ∀ᵐ τ ∂(volume : Measure ℝ), τ ∈ uIoc (0 : ℝ) 1 →
      Summable fun j : ℕ => ‖xVar z p ^ (α / 2 + 1) * √(kVar z p) * (τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2 + 1) * (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ)))‖ * |zetaCoeff z p j| := by
    exact ae_of_all _ fun τ _ => hζ.mul_left _
  have hbint : IntervalIntegrable (fun τ : ℝ => ∑' j : ℕ, ‖xVar z p ^ (α / 2 + 1) * √(kVar z p) * (τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2 + 1) * (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ)))‖ * |zetaCoeff z p j|)
      volume 0 1 := by
    have hfun : (fun τ : ℝ => ∑' j : ℕ, ‖xVar z p ^ (α / 2 + 1) * √(kVar z p) * (τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2 + 1) * (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ)))‖ * |zetaCoeff z p j|) =
        fun τ : ℝ => ‖xVar z p ^ (α / 2 + 1) * √(kVar z p) * (τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2 + 1) * (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ)))‖ * ∑' j : ℕ, |zetaCoeff z p j| := by
      funext τ
      rw [tsum_mul_left]
    rw [hfun]
    exact ((hW.const_mul (xVar z p ^ (α / 2 + 1) * √(kVar z p)))).norm.mul_const _
  -- pointwise limit
  have hlim : ∀ᵐ τ ∂(volume : Measure ℝ), τ ∈ uIoc (0 : ℝ) 1 →
      HasSum (fun j : ℕ => xVar z p ^ (α / 2 + 1) * √(kVar z p) * (τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2 + 1) * (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ))) * (zetaCoeff z p j * (1 - τ) ^ j))
        (xVar z p ^ (α / 2 + 1) * √(kVar z p) * (τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2 + 1) * (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ))) * (1 + (p ^ 2 - z ^ 2) / (sMinus z p + xVar z p * τ))) := by
    refine ae_of_all _ fun τ hτ => ?_
    rw [uIoc_of_le zero_le_one] at hτ
    have hξ : (1 - τ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have HS := (hasSum_zetaCoeff hp hpz (by linarith) hξ).mul_left (xVar z p ^ (α / 2 + 1) * √(kVar z p) * (τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2 + 1) * (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ))))
    have e : 1 - xVar z p * (1 - τ) = sMinus z p + xVar z p * τ := by
      unfold xVar sMinus; ring
    rw [e] at HS
    exact HS
  have hDCT := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := (0 : ℝ)) (b := 1) (ι := ℕ)
    (F := fun (j : ℕ) (τ : ℝ) => xVar z p ^ (α / 2 + 1) * √(kVar z p) * (τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2 + 1) * (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ))) * (zetaCoeff z p j * (1 - τ) ^ j))
    (f := fun τ : ℝ => xVar z p ^ (α / 2 + 1) * √(kVar z p) * (τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2 + 1) * (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ))) * (1 + (p ^ 2 - z ^ 2) / (sMinus z p + xVar z p * τ)))
    (fun (j : ℕ) (τ : ℝ) => ‖xVar z p ^ (α / 2 + 1) * √(kVar z p) * (τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (α / 2 + 1) * (1 - kVar z p * τ) ^ (-(1 / 2 : ℝ)))‖ * |zetaCoeff z p j|)
    hmeas hbnd hbsum hbint hlim
  -- assemble
  have hS := hDCT.mul_left (-(α + 2)⁻¹)
  rw [hP]
  convert hS using 1
  funext j
  rw [hF_int j]
  ring

/-- **Eq. (253)**: interior single-index series of Gauss functions in `κ` (`z + p < 1`). -/
theorem P_alpha_interior_series {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hpz : p < z)
    (hzp : z + p < 1) :
    HasSum (fun j : ℕ =>
        -(π * xVar z p ^ (α / 2 + 1) / (α + 2)) * zetaCoeff z p j *
          ₂F₁ (-α / 2 - 1 - j : ℝ) (1 / 2) 1 (kappaVar z p))
      (P_alpha α z p) := by
  have hzp0 : 0 < z - p := by linarith
  have hz : 0 < z := by linarith
  have hx0 : 0 < xVar z p := by unfold xVar; nlinarith
  have hx1 : xVar z p < 1 := by unfold xVar; nlinarith
  have hpos4 : 0 < 4 * z * p := mul_pos (mul_pos (by norm_num) hz) hp
  have hκ0 : 0 < kappaVar z p := by unfold kappaVar; exact div_pos hpos4 hx0
  have hκ1 : kappaVar z p < 1 := by
    unfold kappaVar; rw [div_lt_one hx0]; unfold xVar; nlinarith
  have hκabs : |kappaVar z p| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hxκ : kappaVar z p * xVar z p = 4 * z * p := by
    unfold kappaVar; exact div_mul_cancel₀ _ hx0.ne'
  have hx : xVar z p = 1 - (z - p) ^ 2 := rfl
  have hV := intervalIntegrable_interiorV hα hκ1
  have hζ := summable_abs_zetaCoeff hx0 hx1
  -- Step 1: `P_α` as an integral in the substitution `s = s₋ + 4 z p t`
  have hsub : ∫ s in sMinus z p..sPlus z p, sKernel α z p s =
      4 * z * p * ∫ t in (0 : ℝ)..1, sKernel α z p (4 * z * p * t + sMinus z p) := by
    have h := intervalIntegral.smul_integral_comp_mul_add (f := sKernel α z p) (a := 0) (b := 1)
      (4 * z * p) (sMinus z p)
    rw [smul_eq_mul, mul_zero, zero_add, mul_one,
      show 4 * z * p + sMinus z p = sPlus z p by unfold sPlus sMinus; ring] at h
    exact h.symm
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1, 4 * z * p * sKernel α z p (4 * z * p * t + sMinus z p) =
      xVar z p ^ (α / 2 + 1) * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
        (1 - kappaVar z p * t) ^ (α / 2 + 1)) *
        (1 + (p ^ 2 - z ^ 2) / (sMinus z p + 4 * z * p * t)) := by
    intro t ht
    rw [add_comm (4 * z * p * t) (sMinus z p)]
    exact sKernel_interior_subst hp hpz hzp ht
  have hP : P_alpha α z p = -(α + 2)⁻¹ * ∫ t in (0 : ℝ)..1,
      xVar z p ^ (α / 2 + 1) * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
        (1 - kappaVar z p * t) ^ (α / 2 + 1)) *
        (1 + (p ^ 2 - z ^ 2) / (sMinus z p + 4 * z * p * t)) := by
    rw [P_alpha_eq_s_integral_interior hα hp hpz hzp.le, hsub, ← intervalIntegral.integral_const_mul,
      integral_congr_Ioo hpt]
  -- termwise integrals
  have hF_int : ∀ j : ℕ, ∫ t in (0 : ℝ)..1, xVar z p ^ (α / 2 + 1) *
      (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - kappaVar z p * t) ^ (α / 2 + 1)) *
      (zetaCoeff z p j * (1 - kappaVar z p * t) ^ j) =
      xVar z p ^ (α / 2 + 1) * zetaCoeff z p j *
        (π * ₂F₁ (-α / 2 - 1 - (j : ℝ)) (1 / 2) 1 (kappaVar z p)) := by
    intro j
    have e : ∀ t ∈ Ioo (0 : ℝ) 1, xVar z p ^ (α / 2 + 1) *
        (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - kappaVar z p * t) ^ (α / 2 + 1)) *
        (zetaCoeff z p j * (1 - kappaVar z p * t) ^ j) =
        xVar z p ^ (α / 2 + 1) * zetaCoeff z p j *
          (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
            (1 - kappaVar z p * t) ^ (α / 2 + 1 + (j : ℝ))) := by
      intro t ht
      have hpos : (0 : ℝ) < 1 - kappaVar z p * t := by nlinarith [ht.1, ht.2]
      rw [Real.rpow_add hpos (α / 2 + 1) (j : ℝ), Real.rpow_natCast]
      ring
    rw [integral_congr_Ioo e, intervalIntegral.integral_const_mul,
      integral_interiorV_shift (m := (j : ℝ)) hκabs]
  -- measurability
  have hmeas : ∀ j : ℕ, AEStronglyMeasurable (fun t : ℝ => xVar z p ^ (α / 2 + 1) *
      (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - kappaVar z p * t) ^ (α / 2 + 1)) *
      (zetaCoeff z p j * (1 - kappaVar z p * t) ^ j)) (volume.restrict (uIoc (0 : ℝ) 1)) := by
    intro j
    refine Measurable.aestronglyMeasurable ?_
    fun_prop
  -- domination
  have hbnd : ∀ j : ℕ, ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc (0 : ℝ) 1 →
      ‖xVar z p ^ (α / 2 + 1) * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
        (1 - kappaVar z p * t) ^ (α / 2 + 1)) * (zetaCoeff z p j * (1 - kappaVar z p * t) ^ j)‖ ≤
      ‖xVar z p ^ (α / 2 + 1) * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
        (1 - kappaVar z p * t) ^ (α / 2 + 1))‖ * |zetaCoeff z p j| := by
    intro j
    refine ae_of_all _ fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have hκt : 0 ≤ kappaVar z p * t := mul_nonneg hκ0.le ht.1.le
    have hκt1 : kappaVar z p * t ≤ 1 := by nlinarith [ht.1, ht.2, hκ1, hκ0]
    have hpow : |1 - kappaVar z p * t| ^ j ≤ 1 :=
      pow_le_one₀ (abs_nonneg _) (by rw [abs_of_nonneg (by linarith)]; linarith)
    simp only [norm_mul, Real.norm_eq_abs, abs_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) hpow) (by positivity)
  have hbsum : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc (0 : ℝ) 1 →
      Summable fun j : ℕ => ‖xVar z p ^ (α / 2 + 1) * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
        (1 - kappaVar z p * t) ^ (α / 2 + 1))‖ * |zetaCoeff z p j| := by
    exact ae_of_all _ fun t _ => hζ.mul_left _
  have hbint : IntervalIntegrable (fun t : ℝ => ∑' j : ℕ,
      ‖xVar z p ^ (α / 2 + 1) * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
        (1 - kappaVar z p * t) ^ (α / 2 + 1))‖ * |zetaCoeff z p j|) volume 0 1 := by
    have hfun : (fun t : ℝ => ∑' j : ℕ,
        ‖xVar z p ^ (α / 2 + 1) * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
          (1 - kappaVar z p * t) ^ (α / 2 + 1))‖ * |zetaCoeff z p j|) =
        fun t : ℝ => ‖xVar z p ^ (α / 2 + 1) * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
          (1 - kappaVar z p * t) ^ (α / 2 + 1))‖ * ∑' j : ℕ, |zetaCoeff z p j| := by
      funext t
      rw [tsum_mul_left]
    rw [hfun]
    exact ((hV.const_mul (xVar z p ^ (α / 2 + 1))).norm).mul_const _
  -- pointwise limit
  have hlim : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc (0 : ℝ) 1 →
      HasSum (fun j : ℕ => xVar z p ^ (α / 2 + 1) * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
        (1 - kappaVar z p * t) ^ (α / 2 + 1)) * (zetaCoeff z p j * (1 - kappaVar z p * t) ^ j))
        (xVar z p ^ (α / 2 + 1) * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
          (1 - kappaVar z p * t) ^ (α / 2 + 1)) *
          (1 + (p ^ 2 - z ^ 2) / (sMinus z p + 4 * z * p * t))) := by
    refine ae_of_all _ fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have hξ : (1 - kappaVar z p * t) ∈ Icc (0 : ℝ) 1 := by
      constructor
      · nlinarith [ht.1, ht.2]
      · nlinarith [ht.1]
    have HS := (hasSum_zetaCoeff hp hpz (by linarith) hξ).mul_left
      (xVar z p ^ (α / 2 + 1) * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
        (1 - kappaVar z p * t) ^ (α / 2 + 1)))
    have e : 1 - xVar z p * (1 - kappaVar z p * t) = sMinus z p + 4 * z * p * t := by
      unfold sMinus
      linear_combination t * hxκ - hx
    rw [e] at HS
    exact HS
  have hDCT := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := (0 : ℝ)) (b := 1) (ι := ℕ)
    (F := fun (j : ℕ) (t : ℝ) => xVar z p ^ (α / 2 + 1) * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
        (1 - kappaVar z p * t) ^ (α / 2 + 1)) * (zetaCoeff z p j * (1 - kappaVar z p * t) ^ j))
    (f := fun t : ℝ => xVar z p ^ (α / 2 + 1) * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
        (1 - kappaVar z p * t) ^ (α / 2 + 1)) * (1 + (p ^ 2 - z ^ 2) / (sMinus z p + 4 * z * p * t)))
    (fun (j : ℕ) (t : ℝ) => ‖xVar z p ^ (α / 2 + 1) * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) *
        (1 - kappaVar z p * t) ^ (α / 2 + 1))‖ * |zetaCoeff z p j|)
    hmeas hbnd hbsum hbint hlim
  -- assemble
  have hS := hDCT.mul_left (-(α + 2)⁻¹)
  rw [hP]
  convert hS using 1
  funext j
  rw [hF_int j]
  ring

end Pizzetti.Exact
