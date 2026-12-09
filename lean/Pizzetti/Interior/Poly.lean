import Pizzetti.Interior.Series

/-!
# Track 1 / Poly: polynomial form of `S_M` and the quadratic law (Eqs. 175–183, 420–438)

* `S_M_eq_poly` : `S_M = w^{α/2} ∑_{j ≤ M} a_j(p) v^j` with `a_j`, `A_{jq}` from `Defs.lean`
  (Eqs. 424–428).
* `S_M_three_alpha_one` : explicit `S_3` for `α = 1` (Eq. 432).
* `D_alpha_zero`, `D_alpha_two` : `D_0 = 1`, `D_2 = 1 - z² - p²/2` (Sect. 2.2).
* `transitFlux_quad` : quadratic-law interior flux (Eq. 183).
* `quadFluxSeries_eq` : interior flux approximation `F ≃ Λ₀ + Λ₁ z² - √(1-z²) ∑ ã_j v^j`
  (Eq. 438).

Blueprint: `plans/track1.md`, section "Poly.lean".
-/

noncomputable section

open MeasureTheory Real Finset

namespace Pizzetti.Interior

/-! ### Polynomial form (Eqs. 424–428) -/

/-- `v z² = v - 1` (from `z² = 1 - 1/v`). -/
theorem vVar_mul_sq {z : ℝ} (hw : wVar z ≠ 0) : vVar z * z ^ 2 = vVar z - 1 := by
  have h := wVar_mul_vVar hw
  unfold wVar at h
  linear_combination -h

/-- Lemma 1 re-indexed by `q = m - l/2` (so `l = 2(m - q)`, `p^{2m-l} = p^{2q}`), with
`v^m z^{2(m-q)} = v^q (v - 1)^{m-q}`. -/
theorem diskMoment_eq_sum_q {z p : ℝ} (hp : 0 < p) (hw : wVar z ≠ 0) {m M : ℕ} (hmM : m ≤ M) :
    diskMoment z p m =
      ∑ q ∈ range (M + 1),
        if q ≤ m ∧ m ≤ 2 * q then
          Gcoeff m (2 * (m - q)) * p ^ (2 * q) * (vVar z ^ q * (vVar z - 1) ^ (m - q))
        else 0 := by
  have hv := vVar_mul_sq hw
  rw [diskMoment_eq z hp m, Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun l => m - l / 2) (fun q => 2 * (m - q)) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_range, Nat.even_iff] at hl
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq
    simp only [Finset.mem_filter, Finset.mem_range, Nat.even_iff]
    omega
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_range, Nat.even_iff] at hl
    omega
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq
    omega
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_range, Nat.even_iff] at hl
    obtain ⟨k, rfl⟩ : ∃ k, l = 2 * k := ⟨l / 2, by omega⟩
    have hk : k ≤ m := by omega
    have e1 : 2 * k / 2 = k := by omega
    have e3 : 2 * m - 2 * k = 2 * (m - k) := by omega
    have e4 : m - (m - k) = k := by omega
    have key : vVar z ^ m * z ^ (2 * k) = vVar z ^ (m - k) * (vVar z - 1) ^ k := by
      rw [← hv, mul_pow, ← pow_mul, show vVar z ^ m = vVar z ^ (m - k) * vVar z ^ k by
        rw [← pow_add]; congr 1; omega]
      ring
    rw [e1, e4, e3]
    linear_combination (Gcoeff m (2 * k) * p ^ (2 * (m - k))) * key

/-- Binomial expansion `v^q (v - 1)^{m-q} = ∑_{j} C(m-q, m-j) (-1)^{m-j} v^j`
(the terms with `j < q` vanish because `C(m-q, m-j) = 0`). -/
theorem sum_choose_mul_pow_eq (v : ℝ) {q m M : ℕ} (hqm : q ≤ m) (hmM : m ≤ M) :
    ∑ j ∈ range (M + 1),
        (if max j q ≤ m then (Nat.choose (m - q) (m - j) : ℝ) * (-1 : ℝ) ^ (m - j) * v ^ j
          else 0) =
      v ^ q * (v - 1) ^ (m - q) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = q + d := ⟨m - q, by omega⟩
  have hd : q + d - q = d := by omega
  rw [hd]
  have step1 : ∑ j ∈ range (M + 1),
        (if max j q ≤ q + d then (Nat.choose d (q + d - j) : ℝ) * (-1 : ℝ) ^ (q + d - j) * v ^ j
          else 0) =
      ∑ j ∈ Finset.Ico q (q + d + 1),
        (if max j q ≤ q + d then (Nat.choose d (q + d - j) : ℝ) * (-1 : ℝ) ^ (q + d - j) * v ^ j
          else 0) := by
    symm
    apply Finset.sum_subset
    · intro j hj
      rw [Finset.mem_Ico] at hj
      rw [Finset.mem_range]
      omega
    · intro j hj hj'
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Ico] at hj'
      split_ifs with h
      · have h1 : j ≤ q + d := le_trans (le_max_left j q) h
        have h0 : Nat.choose d (q + d - j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h0]
      · rfl
  rw [step1, Finset.sum_Ico_eq_sum_range, show q + d + 1 - q = d + 1 by omega]
  have step3 : ∀ k ∈ range (d + 1),
      (if max (q + k) q ≤ q + d then
          (Nat.choose d (q + d - (q + k)) : ℝ) * (-1 : ℝ) ^ (q + d - (q + k)) * v ^ (q + k)
        else 0) = v ^ q * (v ^ k * (-1 : ℝ) ^ (d - k) * (Nat.choose d k : ℝ)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hkd : k ≤ d := by omega
    have h1 : max (q + k) q ≤ q + d := by omega
    simp only [h1, ↓reduceIte]
    rw [show q + d - (q + k) = d - k by omega, ← Nat.choose_symm hkd, pow_add]
    ring
  rw [Finset.sum_congr rfl step3, ← Finset.mul_sum]
  congr 1
  rw [show v - 1 = v + -1 by ring, add_pow]

/-- `A_{jq}` as a sum over `range (M + 1)` with an indicator. -/
theorem Acoeff_eq_sum_range (α : ℝ) (M j q : ℕ) :
    Acoeff α M j q =
      ∑ m ∈ range (M + 1),
        if max j q ≤ m ∧ m ≤ 2 * q then
          betaCoeff α m * Gcoeff m (2 * (m - q)) * (Nat.choose (m - q) (m - j) : ℝ) *
            (-1 : ℝ) ^ (m - j)
        else 0 := by
  unfold Acoeff
  rw [← Finset.sum_filter]
  congr 1
  ext m
  simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
  omega

private theorem sum_three_comm (f : ℕ → ℕ → ℕ → ℝ) (s : Finset ℕ) :
    ∑ m ∈ s, ∑ q ∈ s, ∑ j ∈ s, f m q j = ∑ j ∈ s, ∑ q ∈ s, ∑ m ∈ s, f m q j := by
  calc ∑ m ∈ s, ∑ q ∈ s, ∑ j ∈ s, f m q j = ∑ q ∈ s, ∑ m ∈ s, ∑ j ∈ s, f m q j :=
        Finset.sum_comm
    _ = ∑ q ∈ s, ∑ j ∈ s, ∑ m ∈ s, f m q j :=
        Finset.sum_congr rfl (fun q _ => Finset.sum_comm)
    _ = ∑ j ∈ s, ∑ q ∈ s, ∑ m ∈ s, f m q j := Finset.sum_comm

private theorem S_M_reindex (α z p : ℝ) (M : ℕ) (f : ℕ → ℕ → ℕ → ℝ)
    (hL : ∀ m ∈ range (M + 1), betaCoeff α m * diskMoment z p m =
      ∑ q ∈ range (M + 1), ∑ j ∈ range (M + 1), f m q j)
    (hR : ∀ j ∈ range (M + 1), aCoeff α M j p * vVar z ^ j =
      ∑ q ∈ range (M + 1), ∑ m ∈ range (M + 1), f m q j) :
    ∑ m ∈ range (M + 1), betaCoeff α m * diskMoment z p m =
      ∑ j ∈ range (M + 1), aCoeff α M j p * vVar z ^ j := by
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR]
  exact sum_three_comm f _

/-- Eqs. (424)–(428): `S_M = w^{α/2} ∑_{j=0}^{M} a_j(p) v^j`. -/
theorem S_M_eq_poly (α : ℝ) {z p : ℝ} (hp : 0 < p) (hw : wVar z ≠ 0) (M : ℕ) :
    S_M α z p M = (wVar z) ^ (α / 2) * ∑ j ∈ range (M + 1), aCoeff α M j p * vVar z ^ j := by
  unfold S_M
  congr 1
  refine S_M_reindex α z p M
    (fun m q j => if max j q ≤ m ∧ m ≤ 2 * q then
      betaCoeff α m * Gcoeff m (2 * (m - q)) * (Nat.choose (m - q) (m - j) : ℝ) *
        (-1 : ℝ) ^ (m - j) * p ^ (2 * q) * vVar z ^ j else 0) ?_ ?_
  · intro m hm
    rw [Finset.mem_range] at hm
    have hmM : m ≤ M := by omega
    rw [diskMoment_eq_sum_q hp hw hmM, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    by_cases hc : q ≤ m ∧ m ≤ 2 * q
    · simp only [hc, and_self, ↓reduceIte]
      rw [← sum_choose_mul_pow_eq (vVar z) hc.1 hmM]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hj : max j q ≤ m
      · simp only [hj, and_self, ↓reduceIte]
        ring
      · simp only [hj, false_and, ↓reduceIte]
        ring
    · have hF : ∀ j, ¬(max j q ≤ m ∧ m ≤ 2 * q) := fun j h =>
        hc ⟨le_trans (le_max_right j q) h.1, h.2⟩
      simp only [hc, ↓reduceIte, mul_zero, hF, Finset.sum_const_zero]
  · intro j _
    unfold aCoeff
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Acoeff_eq_sum_range, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    split_ifs <;> ring

/-- Eq. (432): `S_3 = √w [1 - p²/8 (v + v²) + p⁴/12 v² - p⁴/8 v³ - p⁶/64 v³]` for `α = 1`. -/
theorem S_M_three_alpha_one {z p : ℝ} (hp : 0 < p) (hw : wVar z ≠ 0) :
    S_M 1 z p 3 =
      Real.sqrt (wVar z) *
        (1 - p ^ 2 / 8 * (vVar z + vVar z ^ 2) + p ^ 4 / 12 * vVar z ^ 2
          - p ^ 4 / 8 * vVar z ^ 3 - p ^ 6 / 64 * vVar z ^ 3) := by
  have hv := vVar_mul_sq hw
  have b0 : betaCoeff 1 0 = 1 := betaCoeff_zero 1
  have b1 : betaCoeff 1 1 = -(1 / 2) := betaCoeff_one 1
  have b2 : betaCoeff 1 2 = -1 / 8 := by
    unfold betaCoeff; norm_num [Finset.prod_range_succ, Nat.factorial]
  have b3 : betaCoeff 1 3 = -1 / 16 := by
    unfold betaCoeff; norm_num [Finset.prod_range_succ, Nat.factorial]
  unfold S_M
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, b0, b1, b2, b3,
    diskMoment_zero z hp, diskMoment_one z hp, diskMoment_two z hp, diskMoment_three z hp]
  rw [Real.sqrt_eq_rpow]
  linear_combination (wVar z ^ ((1 : ℝ) / 2)) *
    (-(vVar z * p ^ 2 / 8 + vVar z ^ 2 * p ^ 4 / 8)) * hv

/-! ### Even-integer closed forms (Sect. 2.2) -/

/-- `D_0 = 1`. -/
theorem D_alpha_zero (z : ℝ) {p : ℝ} (hp : 0 < p) : D_alpha 0 z p = 1 := by
  have hpi : Real.pi * p ^ 2 ≠ 0 := mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hp.ne')
  unfold D_alpha diskAvg
  simp only [zero_div, Real.rpow_zero, setIntegral_const, smul_eq_mul, mul_one]
  rw [volume_real_occulterDisk z hp.le]
  exact inv_mul_cancel₀ hpi

/-- `D_2 = 1 - z² - p²/2`. -/
theorem D_alpha_two {z p : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) (hp : 0 < p) :
    D_alpha 2 z p = 1 - z ^ 2 - p ^ 2 / 2 := by
  have hw : wVar z ≠ 0 := (wVar_pos hz hz1).ne'
  have hpi : Real.pi * p ^ 2 ≠ 0 := mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hp.ne')
  have hfun : ∀ u : ℂ, (1 - ‖u‖ ^ 2) ^ ((2 : ℝ) / 2) = wVar z * (1 - epsDisk z u) := by
    intro u
    rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, one_sub_norm_sq_eq hw u]
  have hI1 : IntegrableOn (fun _ : ℂ => (1 : ℝ)) (occulterDisk z p) :=
    integrableOn_occulterDisk_of_continuous z p continuous_const
  have hIε : IntegrableOn (fun u : ℂ => epsDisk z u) (occulterDisk z p) :=
    integrableOn_occulterDisk_of_continuous z p (by simpa using continuous_epsDisk_pow z 1)
  have hm1 : (Real.pi * p ^ 2)⁻¹ * ∫ u in occulterDisk z p, epsDisk z u =
      vVar z * p ^ 2 / 2 := by
    have h := diskMoment_one z hp
    unfold diskMoment diskAvg at h
    simp only [pow_one] at h
    exact h
  have hint : ∫ u in occulterDisk z p, epsDisk z u = vVar z * p ^ 2 / 2 * (Real.pi * p ^ 2) := by
    rw [← hm1]
    field_simp
  have hwv := wVar_mul_vVar hw
  unfold D_alpha diskAvg
  simp_rw [hfun]
  rw [integral_const_mul]
  simp only [integral_sub hI1 hIε, setIntegral_const, smul_eq_mul, mul_one]
  rw [volume_real_occulterDisk z hp.le, hint]
  calc (Real.pi * p ^ 2)⁻¹ * (wVar z * (Real.pi * p ^ 2 - vVar z * p ^ 2 / 2 * (Real.pi * p ^ 2)))
      = wVar z * (1 - vVar z * p ^ 2 / 2) := by
        field_simp
    _ = 1 - z ^ 2 - p ^ 2 / 2 := by
        unfold wVar at hwv ⊢
        linear_combination (-p ^ 2 / 2) * hwv

/-! ### Quadratic limb darkening (Table 1, Eqs. 183 and 438) -/

/-- Exponents `α_i = 0, 1, 2` of the quadratic law (Table 1). -/
def quadAlpha : Fin 3 → ℝ := ![0, 1, 2]

/-- Coefficients `c_i = 1 - u₁ - u₂, u₁ + 2u₂, -u₂` of the quadratic law (Table 1). -/
def quadCoeff (u₁ u₂ : ℝ) : Fin 3 → ℝ := ![1 - u₁ - u₂, u₁ + 2 * u₂, -u₂]

/-- Normalisation `Ω = (1 - u₁/3 - u₂/6)⁻¹` (Eq. 183). -/
def quadOmega (u₁ u₂ : ℝ) : ℝ := (1 - u₁ / 3 - u₂ / 6)⁻¹

/-- Interior quadratic-law flux with `D_1` replaced by the partial sum `S_M(z, p; 1)`
(Eq. 183 with `D_1 ↦ S_M`). -/
def quadFluxSeries (u₁ u₂ z p : ℝ) (M : ℕ) : ℝ :=
  1 - p ^ 2 * quadOmega u₁ u₂ *
    (1 - u₁ - 2 * u₂ + (u₁ + 2 * u₂) * S_M 1 z p M + u₂ * (z ^ 2 + p ^ 2 / 2))

/-- `Λ₀ = 1 - p² Ω [1 - u₁ - u₂ - u₂ (1 - p²/2)]` (Eq. 438). -/
def quadLambda0 (u₁ u₂ p : ℝ) : ℝ :=
  1 - p ^ 2 * quadOmega u₁ u₂ * (1 - u₁ - u₂ - u₂ * (1 - p ^ 2 / 2))

/-- `Λ₁ = -p² Ω u₂` (Eq. 438). -/
def quadLambda1 (u₁ u₂ p : ℝ) : ℝ := -p ^ 2 * quadOmega u₁ u₂ * u₂

/-- `ã_j = p² Ω (u₁ + 2u₂) a_j(p)` with `a_j` for `α = 1` (Eq. 438). -/
def quadATilde (u₁ u₂ p : ℝ) (M j : ℕ) : ℝ :=
  p ^ 2 * quadOmega u₁ u₂ * (u₁ + 2 * u₂) * aCoeff 1 M j p

/-- `F_⋆ = π (1 - u₁/3 - u₂/6)` for the quadratic law. -/
theorem unoccultedFlux_quad (u₁ u₂ : ℝ) :
    unoccultedFlux Finset.univ (quadCoeff u₁ u₂) quadAlpha = Real.pi * (1 - u₁ / 3 - u₂ / 6) := by
  unfold unoccultedFlux
  simp [Fin.sum_univ_three, quadCoeff, quadAlpha]
  ring

/-- Eq. (183): `F = 1 - p² Ω [1 - u₁ - 2u₂ + (u₁ + 2u₂) D_1 + u₂ (z² + p²/2)]`. -/
theorem transitFlux_quad (u₁ u₂ : ℝ) {z p : ℝ} (hz : 0 ≤ z) (hp : 0 < p) (h : z + p ≤ 1) :
    transitFlux Finset.univ (quadCoeff u₁ u₂) quadAlpha z p =
      1 - p ^ 2 * quadOmega u₁ u₂ *
        (1 - u₁ - 2 * u₂ + (u₁ + 2 * u₂) * D_alpha 1 z p + u₂ * (z ^ 2 + p ^ 2 / 2)) := by
  have hz1 : z < 1 := by linarith
  have hsum1 : ∑ i ∈ (Finset.univ : Finset (Fin 3)), quadCoeff u₁ u₂ i / (quadAlpha i + 2) =
      (1 - u₁ / 3 - u₂ / 6) / 2 := by
    simp [Fin.sum_univ_three, quadCoeff, quadAlpha]
    ring
  have hsum2 : ∑ i ∈ (Finset.univ : Finset (Fin 3)), quadCoeff u₁ u₂ i * D_alpha (quadAlpha i) z p =
      1 - u₁ - 2 * u₂ + (u₁ + 2 * u₂) * D_alpha 1 z p + u₂ * (z ^ 2 + p ^ 2 / 2) := by
    simp [Fin.sum_univ_three, quadCoeff, quadAlpha, D_alpha_zero z hp, D_alpha_two hz hz1 hp]
    ring
  rw [transitFlux_eq_interior _ _ _ hz hp h, hsum1, hsum2, div_div_eq_mul_div]
  unfold quadOmega
  ring

/-- Eq. (438): `F ≃ Λ₀ + Λ₁ z² - √(1 - z²) ∑_{j ≤ M} ã_j v^j`. -/
theorem quadFluxSeries_eq (u₁ u₂ : ℝ) {z p : ℝ} (hp : 0 < p) (hw : wVar z ≠ 0) (M : ℕ) :
    quadFluxSeries u₁ u₂ z p M =
      quadLambda0 u₁ u₂ p + quadLambda1 u₁ u₂ p * z ^ 2 -
        Real.sqrt (1 - z ^ 2) * ∑ j ∈ range (M + 1), quadATilde u₁ u₂ p M j * vVar z ^ j := by
  have hs : Real.sqrt (1 - z ^ 2) = wVar z ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]
    rfl
  have hA : ∑ j ∈ range (M + 1), quadATilde u₁ u₂ p M j * vVar z ^ j =
      p ^ 2 * quadOmega u₁ u₂ * (u₁ + 2 * u₂) *
        ∑ j ∈ range (M + 1), aCoeff 1 M j p * vVar z ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold quadATilde
    ring
  unfold quadFluxSeries quadLambda0 quadLambda1
  rw [hs, hA, S_M_eq_poly 1 hp hw M]
  ring

end Pizzetti.Interior
