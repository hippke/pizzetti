import Pizzetti.Interior.Poly

/-!
# Track 1 / Bound: truncation error and cut-off (Theorem 2, Corollary 1, Appendix B)

* `hasSum_remainder` : `D_α - S_M = w^{α/2} ∑_{m > M} β_m ⟨ε^m⟩`.
* **Theorem 2** (`abs_S_M_sub_D_alpha_le`, Eq. 449): `|S_M - D_α| ≤ B_M`, plus
  - `remainder_sign` : `D_α - S_M` has the sign `(-1)^⌈α/2⌉`;
  - `S_M_sub_D_alpha_mem` : `0 ≤ S_M - D_α ≤ B_M` for `0 < α < 2`;
  - `B_M_strictMonoOn_z` : `B_M` strictly increasing in `z ∈ [0, 1-p)`;
  - `B_M_monotoneOn_p` : `B_M` non-decreasing in `p` (remark after Corollary 1).
* Flux bounds Eq. (458) (`abs_quadFluxSeries_sub_le`) and Eq. (462) (`abs_seriesFlux_sub_le`).
* **Corollary 1** (`cor_cut_quad`, `cor_cut`).

Blueprint: `plans/track1.md`, section "Bound.lean".
-/

noncomputable section

open MeasureTheory Real Finset

namespace Pizzetti.Interior

/-! ### The remainder series -/

/-- `D_α - S_M = ∑_{k ≥ 0} w^{α/2} β_{k+M+1} ⟨ε^{k+M+1}⟩` (proof of Theorem 2). -/
theorem hasSum_remainder {α : ℝ} (hα : 0 ≤ α) {z p : ℝ} (hz : 0 ≤ z) (hp : 0 < p)
    (h : z + p < 1) (M : ℕ) :
    HasSum (fun k => (wVar z) ^ (α / 2) *
        (betaCoeff α (k + (M + 1)) * diskMoment z p (k + (M + 1))))
      (D_alpha α z p - S_M α z p M) := by
  have h1 := (hasSum_nat_add_iff' (M + 1)).2 (hasSum_D_alpha hα hz hp h)
  have h2 : S_M α z p M =
      ∑ i ∈ range (M + 1), (wVar z) ^ (α / 2) * (betaCoeff α i * diskMoment z p i) := by
    unfold S_M
    rw [Finset.mul_sum]
  rw [← h2] at h1
  exact h1

/-- Appendix B: `⟨ε^{k+M+1}⟩ ≤ ε_max^k ⟨ε^{M+1}⟩` when `M + 1` is even. -/
theorem diskMoment_add_le {z p : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) (hp : 0 < p) {M : ℕ}
    (hM : Even (M + 1)) (k : ℕ) :
    diskMoment z p (k + (M + 1)) ≤ epsMax z p ^ k * diskMoment z p (M + 1) := by
  have hpi : 0 ≤ (Real.pi * p ^ 2)⁻¹ := by positivity
  have key : ∫ u in occulterDisk z p, epsDisk z u ^ (k + (M + 1)) ≤
      epsMax z p ^ k * ∫ u in occulterDisk z p, epsDisk z u ^ (M + 1) := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on
    · exact integrableOn_occulterDisk_of_continuous z p (continuous_epsDisk_pow z _)
    · exact Integrable.const_mul
        (integrableOn_occulterDisk_of_continuous z p (continuous_epsDisk_pow z (M + 1)))
        (epsMax z p ^ k)
    · exact measurableSet_occulterDisk z p
    · intro u hu
      have hk : epsDisk z u ^ k ≤ epsMax z p ^ k :=
        calc epsDisk z u ^ k ≤ |epsDisk z u ^ k| := le_abs_self _
          _ = |epsDisk z u| ^ k := abs_pow _ _
          _ ≤ epsMax z p ^ k := pow_le_pow_left₀ (abs_nonneg _) (abs_epsDisk_le hz hz1 hu) k
      have hev : 0 ≤ epsDisk z u ^ (M + 1) := Even.pow_nonneg hM _
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right hk hev
  simp only [diskMoment, diskAvg]
  calc (Real.pi * p ^ 2)⁻¹ * ∫ u in occulterDisk z p, epsDisk z u ^ (k + (M + 1))
      ≤ (Real.pi * p ^ 2)⁻¹ * (epsMax z p ^ k * ∫ u in occulterDisk z p, epsDisk z u ^ (M + 1)) :=
        mul_le_mul_of_nonneg_left key hpi
    _ = epsMax z p ^ k *
          ((Real.pi * p ^ 2)⁻¹ * ∫ u in occulterDisk z p, epsDisk z u ^ (M + 1)) := by
        ring

theorem B_M_nonneg (α : ℝ) {z p : ℝ} (hz : 0 ≤ z) (hp : 0 < p) (h : z + p < 1) (M : ℕ) :
    0 ≤ B_M α z p M := by
  have hz1 : z < 1 := by linarith
  unfold B_M
  apply div_nonneg
  · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (wVar_pos hz hz1).le _) (abs_nonneg _))
      (diskMoment_nonneg hz hz1 hp _)
  · exact sub_nonneg.2 (epsMax_lt_one hz hp.le h).le

/-- `B_M = ∑_k w^{α/2} |β_{M+1}| ⟨ε^{M+1}⟩ ε_max^k` (geometric series). -/
theorem hasSum_B_M (α : ℝ) {z p : ℝ} (hz : 0 ≤ z) (hp : 0 < p) (h : z + p < 1) (M : ℕ) :
    HasSum (fun k : ℕ => (wVar z) ^ (α / 2) * |betaCoeff α (M + 1)| *
        diskMoment z p (M + 1) * epsMax z p ^ k)
      (B_M α z p M) := by
  have hz1 : z < 1 := by linarith
  have hg := (hasSum_geometric_of_lt_one (epsMax_nonneg hz hz1 hp.le)
    (epsMax_lt_one hz hp.le h)).mul_left
      ((wVar z) ^ (α / 2) * |betaCoeff α (M + 1)| * diskMoment z p (M + 1))
  convert hg using 1
  unfold B_M
  ring

/-! ### Theorem 2 -/

/-- Theorem 2, sign: `(-1)^⌈α/2⌉ (D_α - S_M) ≥ 0` for `M + 1 > α/2`. -/
theorem remainder_sign {α : ℝ} (hα : 0 < α) (hev : ∀ n : ℕ, α ≠ 2 * n) {z p : ℝ}
    (hz : 0 ≤ z) (hp : 0 < p) (h : z + p < 1) {M : ℕ} (hMα : α / 2 < (M : ℝ) + 1) :
    0 ≤ (-1 : ℝ) ^ ⌈α / 2⌉₊ * (D_alpha α z p - S_M α z p M) := by
  have hz1 : z < 1 := by linarith
  have hs := (hasSum_remainder hα.le hz hp h M).mul_left ((-1 : ℝ) ^ ⌈α / 2⌉₊)
  refine HasSum.nonneg ?_ hs
  intro k
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hm : α / 2 < ((k + (M + 1) : ℕ) : ℝ) := by push_cast; linarith
  have hpos := sign_mul_betaCoeff_pos hα hev hm
  have hd := diskMoment_nonneg hz hz1 hp (k + (M + 1))
  have hw : 0 ≤ (wVar z) ^ (α / 2) := Real.rpow_nonneg (wVar_pos hz hz1).le _
  have e : (-1 : ℝ) ^ ⌈α / 2⌉₊ * ((wVar z) ^ (α / 2) *
      (betaCoeff α (k + (M + 1)) * diskMoment z p (k + (M + 1)))) =
      (wVar z) ^ (α / 2) * (((-1 : ℝ) ^ ⌈α / 2⌉₊ * betaCoeff α (k + (M + 1))) *
        diskMoment z p (k + (M + 1))) := by ring
  show 0 ≤ (-1 : ℝ) ^ ⌈α / 2⌉₊ * ((wVar z) ^ (α / 2) *
      (betaCoeff α (k + (M + 1)) * diskMoment z p (k + (M + 1))))
  rw [e]
  exact mul_nonneg hw (mul_nonneg hpos.le hd)

/-- **Theorem 2** (`thm:bound`, Eq. 449): `|S_M - D_α| ≤ B_M` for `M` odd, `M + 1 > α/2`,
`α > 0` not an even integer, `z ≥ 0`, `p > 0`, `z + p < 1`. -/
theorem abs_S_M_sub_D_alpha_le {α : ℝ} (hα : 0 < α) (hev : ∀ n : ℕ, α ≠ 2 * n) {z p : ℝ}
    (hz : 0 ≤ z) (hp : 0 < p) (h : z + p < 1) {M : ℕ} (hM : Odd M)
    (hMα : α / 2 < (M : ℝ) + 1) :
    |S_M α z p M - D_alpha α z p| ≤ B_M α z p M := by
  have hz1 : z < 1 := by linarith
  have hσ : |(-1 : ℝ) ^ ⌈α / 2⌉₊| = 1 := by simp
  have hM1 : Even (M + 1) := hM.add_one
  -- step 1: the remainder, with the sign removed termwise
  have hR : HasSum (fun k : ℕ => (wVar z) ^ (α / 2) *
        (|betaCoeff α (k + (M + 1))| * diskMoment z p (k + (M + 1))))
      ((-1 : ℝ) ^ ⌈α / 2⌉₊ * (D_alpha α z p - S_M α z p M)) := by
    convert (hasSum_remainder hα.le hz hp h M).mul_left ((-1 : ℝ) ^ ⌈α / 2⌉₊) using 1
    funext k
    have hm : α / 2 < ((k + (M + 1) : ℕ) : ℝ) := by
      push_cast
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    rw [← sign_mul_betaCoeff_eq_abs hα hev hm]
    ring
  -- step 2: comparison with the geometric majorant
  have hle : (-1 : ℝ) ^ ⌈α / 2⌉₊ * (D_alpha α z p - S_M α z p M) ≤ B_M α z p M := by
    refine hasSum_le (fun k => ?_) hR (hasSum_B_M α hz hp h M)
    have hb : |betaCoeff α (k + (M + 1))| ≤ |betaCoeff α (M + 1)| :=
      abs_betaCoeff_le_of_le hα.le (by push_cast; linarith) (by omega)
    have hd := diskMoment_add_le hz hz1 hp hM1 k
    have h1 : |betaCoeff α (k + (M + 1))| * diskMoment z p (k + (M + 1)) ≤
        |betaCoeff α (M + 1)| * (epsMax z p ^ k * diskMoment z p (M + 1)) :=
      mul_le_mul hb hd (diskMoment_nonneg hz hz1 hp _) (abs_nonneg _)
    have hw : 0 ≤ (wVar z) ^ (α / 2) := Real.rpow_nonneg (wVar_pos hz hz1).le _
    calc (wVar z) ^ (α / 2) * (|betaCoeff α (k + (M + 1))| * diskMoment z p (k + (M + 1)))
        ≤ (wVar z) ^ (α / 2) *
            (|betaCoeff α (M + 1)| * (epsMax z p ^ k * diskMoment z p (M + 1))) :=
          mul_le_mul_of_nonneg_left h1 hw
      _ = (wVar z) ^ (α / 2) * |betaCoeff α (M + 1)| * diskMoment z p (M + 1) *
            epsMax z p ^ k := by ring
  -- step 3: the sign is known, so the absolute value is the signed quantity
  have hnn := remainder_sign hα hev hz hp h hMα
  calc |S_M α z p M - D_alpha α z p|
      = |(-1 : ℝ) ^ ⌈α / 2⌉₊ * (D_alpha α z p - S_M α z p M)| := by
        rw [abs_mul, hσ, one_mul, abs_sub_comm]
    _ = (-1 : ℝ) ^ ⌈α / 2⌉₊ * (D_alpha α z p - S_M α z p M) := abs_of_nonneg hnn
    _ ≤ B_M α z p M := hle

/-- Theorem 2, special case `0 < α < 2`: `0 ≤ S_M - D_α ≤ B_M`. -/
theorem S_M_sub_D_alpha_mem {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {z p : ℝ} (hz : 0 ≤ z)
    (hp : 0 < p) (h : z + p < 1) {M : ℕ} (hM : Odd M) :
    0 ≤ S_M α z p M - D_alpha α z p ∧ S_M α z p M - D_alpha α z p ≤ B_M α z p M := by
  have hev : ∀ n : ℕ, α ≠ 2 * n := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp only [Nat.cast_zero, mul_zero] at hn
      linarith
    · have h1 : (1 : ℕ) ≤ n := hpos
      have h2 : (1 : ℝ) ≤ n := by exact_mod_cast h1
      linarith
  have hceil : ⌈α / 2⌉₊ = 1 := by
    rw [Nat.ceil_eq_iff (by norm_num : (1 : ℕ) ≠ 0)]
    constructor <;> norm_num <;> linarith
  have hMα : α / 2 < (M : ℝ) + 1 := by
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    linarith
  have hnn := remainder_sign hα0 hev hz hp h hMα
  rw [hceil, pow_one] at hnn
  have hlow : 0 ≤ S_M α z p M - D_alpha α z p := by linarith
  refine ⟨hlow, ?_⟩
  exact (le_abs_self _).trans (abs_S_M_sub_D_alpha_le hα0 hev hz hp h hM hMα)

/-- Theorem 2 extended to every `α ≥ 0` (even integers give `S_M = D_α`); used for Eq. (462). -/
theorem abs_S_M_sub_D_alpha_le_of_nonneg {α : ℝ} (hα : 0 ≤ α) {z p : ℝ} (hz : 0 ≤ z)
    (hp : 0 < p) (h : z + p < 1) {M : ℕ} (hM : Odd M) (hMα : α / 2 < (M : ℝ) + 1) :
    |S_M α z p M - D_alpha α z p| ≤ B_M α z p M := by
  by_cases hev : ∀ n : ℕ, α ≠ 2 * n
  · have hpos : 0 < α := lt_of_le_of_ne hα (fun h0 => hev 0 (by simp [← h0]))
    exact abs_S_M_sub_D_alpha_le hpos hev hz hp h hM hMα
  · simp only [ne_eq, not_forall, not_not] at hev
    obtain ⟨n, hn⟩ := hev
    subst hn
    have hnM : n ≤ M := by
      have h1 : (n : ℝ) < M + 1 := by linarith
      have h2 : n < M + 1 := by exact_mod_cast h1
      omega
    rw [D_alpha_eq_S_M_of_even hnM hz hp h, sub_self, abs_zero]
    exact B_M_nonneg _ hz hp h M

/-! ### Monotonicity of `B_M` -/

/-- Appendix B: `B_M = |β_{M+1}| w^{α/2-M-1} ∑_l G_{M+1,l} z^l p^{2M+2-l} / (1 - ε_max)`. -/
theorem B_M_eq (α : ℝ) {z p : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) (hp : 0 < p) (M : ℕ) :
    B_M α z p M =
      |betaCoeff α (M + 1)| * (wVar z) ^ (α / 2 - ((M : ℝ) + 1)) *
        (∑ l ∈ (range (M + 2)).filter Even,
          Gcoeff (M + 1) l * z ^ l * p ^ (2 * (M + 1) - l)) / (1 - epsMax z p) := by
  have hw := wVar_pos hz hz1
  have h1 : wVar z ^ ((M : ℝ) + 1) = wVar z ^ (M + 1) := by
    rw [← Real.rpow_natCast]
    norm_cast
  unfold B_M
  rw [diskMoment_eq z hp (M + 1), show M + 1 + 1 = M + 2 from rfl, Real.rpow_sub hw, h1,
    vVar_eq_inv, inv_pow]
  ring

theorem epsMax_strictMonoOn_z {p : ℝ} (hp : 0 < p) :
    StrictMonoOn (fun z => epsMax z p) (Set.Ico 0 1) := by
  intro a ha b hb hab
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  simp only [epsMax, wVar]
  have hwa : 0 < 1 - a ^ 2 := by nlinarith
  have hwb : 0 < 1 - b ^ 2 := by nlinarith
  rw [div_lt_div_iff₀ hwa hwb]
  have h1 : 0 < 2 * p * (1 + a * b) := mul_pos (mul_pos two_pos hp) (by nlinarith)
  have h2 : 0 ≤ p ^ 2 * (a + b) := mul_nonneg (sq_nonneg p) (by linarith)
  have key : 0 < (b - a) * (2 * p * (1 + a * b) + p ^ 2 * (a + b)) :=
    mul_pos (sub_pos.2 hab) (by linarith)
  nlinarith [key]

theorem epsMax_monotoneOn_p {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    MonotoneOn (fun p => epsMax z p) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) ≤ a := ha
  have hb' : (0 : ℝ) ≤ b := hb
  have hw : 0 < wVar z := wVar_pos hz hz1
  show (2 * z * a + a ^ 2) / wVar z ≤ (2 * z * b + b ^ 2) / wVar z
  refine div_le_div_of_nonneg_right ?_ hw.le
  nlinarith [mul_nonneg hz (sub_nonneg.2 hab), mul_nonneg (sub_nonneg.2 hab) (add_nonneg ha' hb')]

/-- Helper: each term of the `B_M` sum is nonnegative. -/
private lemma termB_nonneg {M l : ℕ} {z p : ℝ} (hl : l ∈ (range (M + 2)).filter Even)
    (hz : 0 ≤ z) (hp : 0 ≤ p) :
    0 ≤ Gcoeff (M + 1) l * z ^ l * p ^ (2 * (M + 1) - l) := by
  obtain ⟨hl1, -⟩ := Finset.mem_filter.1 hl
  have hlM : l ≤ M + 1 := by have := Finset.mem_range.1 hl1; omega
  exact mul_nonneg (mul_nonneg (Gcoeff_pos hlM).le (pow_nonneg hz _)) (pow_nonneg hp _)

private lemma sumB_nonneg {M : ℕ} {z p : ℝ} (hz : 0 ≤ z) (hp : 0 ≤ p) :
    0 ≤ ∑ l ∈ (range (M + 2)).filter Even, Gcoeff (M + 1) l * z ^ l * p ^ (2 * (M + 1) - l) :=
  Finset.sum_nonneg (fun _ hl => termB_nonneg hl hz hp)

private lemma sumB_mono_z {M : ℕ} {z1 z2 p : ℝ} (hz1 : 0 ≤ z1) (hz12 : z1 ≤ z2) (hp : 0 ≤ p) :
    ∑ l ∈ (range (M + 2)).filter Even, Gcoeff (M + 1) l * z1 ^ l * p ^ (2 * (M + 1) - l) ≤
      ∑ l ∈ (range (M + 2)).filter Even, Gcoeff (M + 1) l * z2 ^ l * p ^ (2 * (M + 1) - l) := by
  apply Finset.sum_le_sum
  intro l hl
  obtain ⟨hl1, -⟩ := Finset.mem_filter.1 hl
  have hlM : l ≤ M + 1 := by have := Finset.mem_range.1 hl1; omega
  have hG : 0 ≤ Gcoeff (M + 1) l := (Gcoeff_pos hlM).le
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz1 hz12 l) hG) (pow_nonneg hp _)

private lemma sumB_mono_p {M : ℕ} {z p1 p2 : ℝ} (hz : 0 ≤ z) (hp1 : 0 ≤ p1) (hp12 : p1 ≤ p2) :
    ∑ l ∈ (range (M + 2)).filter Even, Gcoeff (M + 1) l * z ^ l * p1 ^ (2 * (M + 1) - l) ≤
      ∑ l ∈ (range (M + 2)).filter Even, Gcoeff (M + 1) l * z ^ l * p2 ^ (2 * (M + 1) - l) := by
  apply Finset.sum_le_sum
  intro l hl
  obtain ⟨hl1, -⟩ := Finset.mem_filter.1 hl
  have hlM : l ≤ M + 1 := by have := Finset.mem_range.1 hl1; omega
  have hG : 0 ≤ Gcoeff (M + 1) l * z ^ l :=
    mul_nonneg (Gcoeff_pos hlM).le (pow_nonneg hz _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp1 hp12 _) hG

private lemma sumB_pos {M : ℕ} {z p : ℝ} (hz : 0 ≤ z) (hp : 0 < p) :
    0 < ∑ l ∈ (range (M + 2)).filter Even, Gcoeff (M + 1) l * z ^ l * p ^ (2 * (M + 1) - l) := by
  have h0 : (0 : ℕ) ∈ (range (M + 2)).filter Even :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ⟨0, rfl⟩⟩
  have hpos0 : 0 < Gcoeff (M + 1) 0 * z ^ 0 * p ^ (2 * (M + 1) - 0) := by
    rw [pow_zero, mul_one]
    exact mul_pos (Gcoeff_pos (Nat.zero_le _)) (pow_pos hp _)
  exact lt_of_lt_of_le hpos0
    (Finset.single_le_sum (f := fun l => Gcoeff (M + 1) l * z ^ l * p ^ (2 * (M + 1) - l))
      (fun l hl => termB_nonneg hl hz hp.le) h0)

/-- Helper: quotient of a nonnegative numerator by a denominator that is no larger. -/
private lemma div_mono_aux {N1 N2 D1 D2 : ℝ} (hN1 : 0 ≤ N1) (hN12 : N1 ≤ N2) (hD2 : 0 < D2)
    (hD21 : D2 ≤ D1) : N1 / D1 ≤ N2 / D2 :=
  calc N1 / D1 ≤ N1 / D2 := div_le_div_of_nonneg_left hN1 hD2 hD21
    _ ≤ N2 / D2 := div_le_div_of_nonneg_right hN12 hD2.le

/-- Helper: strict version of `div_mono_aux`. -/
private lemma div_strict_aux {N1 N2 D1 D2 : ℝ} (hN1 : 0 ≤ N1) (hN12 : N1 < N2) (hD2 : 0 < D2)
    (hD21 : D2 ≤ D1) : N1 / D1 < N2 / D2 :=
  calc N1 / D1 ≤ N1 / D2 := div_le_div_of_nonneg_left hN1 hD2 hD21
    _ < N2 / D2 := div_lt_div_of_pos_right hN12 hD2

/-- Helper: `z ↦ (1 - z²)^e` is nondecreasing for `e < 0`. -/
private lemma wpow_mono {z1 z2 e : ℝ} (hz1 : 0 ≤ z1) (hz12 : z1 ≤ z2) (hz2 : z2 < 1)
    (he : e < 0) : (wVar z1) ^ e ≤ (wVar z2) ^ e :=
  Real.rpow_le_rpow_of_nonpos (wVar_pos (by linarith) hz2) (by unfold wVar; nlinarith) he.le

/-- Helper: `z ↦ (1 - z²)^e` is strictly increasing for `e < 0`. -/
private lemma wpow_strict {z1 z2 e : ℝ} (hz1 : 0 ≤ z1) (hz12 : z1 < z2) (hz2 : z2 < 1)
    (he : e < 0) : (wVar z1) ^ e < (wVar z2) ^ e :=
  Real.rpow_lt_rpow_of_neg (wVar_pos (by linarith) hz2) (by unfold wVar; nlinarith) he

/-- `B_M` is non-decreasing in `z ∈ [0, 1-p)` (any `α ≥ 0` with `M + 1 > α/2`). -/
theorem B_M_monotoneOn_z {α : ℝ} (hα : 0 ≤ α) {p : ℝ} (hp : 0 < p) {M : ℕ}
    (hMα : α / 2 < (M : ℝ) + 1) :
    MonotoneOn (fun z => B_M α z p M) (Set.Ico 0 (1 - p)) := by
  clear hα  -- not needed: monotonicity only uses `hMα` (exponent `< 0`)
  intro z1 hz1 z2 hz2 hz12
  obtain ⟨hz10, hz1'⟩ := hz1
  obtain ⟨hz20, hz2'⟩ := hz2
  have hz1lt : z1 < 1 := by linarith
  have hz2lt : z2 < 1 := by linarith
  have he : α / 2 - ((M : ℝ) + 1) < 0 := by linarith
  have hD : epsMax z1 p ≤ epsMax z2 p :=
    (epsMax_strictMonoOn_z hp).monotoneOn ⟨hz10, hz1lt⟩ ⟨hz20, hz2lt⟩ hz12
  show B_M α z1 p M ≤ B_M α z2 p M
  rw [B_M_eq α hz10 hz1lt hp M, B_M_eq α hz20 hz2lt hp M]
  apply div_mono_aux
  · exact mul_nonneg (mul_nonneg (abs_nonneg _)
      (Real.rpow_nonneg (wVar_pos hz10 hz1lt).le _)) (sumB_nonneg hz10 hp.le)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (wpow_mono hz10 hz12 hz2lt he) (abs_nonneg _))
      (sumB_mono_z hz10 hz12 hp.le) (sumB_nonneg hz10 hp.le)
      (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (wVar_pos hz20 hz2lt).le _))
  · linarith [epsMax_lt_one hz20 hp.le (show z2 + p < 1 by linarith)]
  · linarith

/-- Theorem 2, monotonicity: `B_M` is strictly increasing in `z ∈ [0, 1-p)`. -/
theorem B_M_strictMonoOn_z {α : ℝ} (hα : 0 < α) (hev : ∀ n : ℕ, α ≠ 2 * n) {p : ℝ}
    (hp : 0 < p) {M : ℕ} (hMα : α / 2 < (M : ℝ) + 1) :
    StrictMonoOn (fun z => B_M α z p M) (Set.Ico 0 (1 - p)) := by
  clear hα  -- not needed: `|β_{M+1}| > 0` comes from `hev`
  intro z1 hz1 z2 hz2 hz12
  obtain ⟨hz10, hz1'⟩ := hz1
  obtain ⟨hz20, hz2'⟩ := hz2
  have hz1lt : z1 < 1 := by linarith
  have hz2lt : z2 < 1 := by linarith
  have he : α / 2 - ((M : ℝ) + 1) < 0 := by linarith
  have hD : epsMax z1 p ≤ epsMax z2 p :=
    (epsMax_strictMonoOn_z hp).monotoneOn ⟨hz10, hz1lt⟩ ⟨hz20, hz2lt⟩ hz12.le
  have hβ : 0 < |betaCoeff α (M + 1)| := abs_pos.2 (betaCoeff_ne_zero hev (M + 1))
  have hA1 : 0 < (wVar z1) ^ (α / 2 - ((M : ℝ) + 1)) :=
    Real.rpow_pos_of_pos (wVar_pos hz10 hz1lt) _
  have hA12 : (wVar z1) ^ (α / 2 - ((M : ℝ) + 1)) < (wVar z2) ^ (α / 2 - ((M : ℝ) + 1)) :=
    wpow_strict hz10 hz12 hz2lt he
  have hSig := sumB_mono_z (M := M) hz10 hz12.le hp.le
  have hSig2 := sumB_pos (M := M) hz20 hp
  have hNlt : |betaCoeff α (M + 1)| * (wVar z1) ^ (α / 2 - ((M : ℝ) + 1)) *
      (∑ l ∈ (range (M + 2)).filter Even, Gcoeff (M + 1) l * z1 ^ l * p ^ (2 * (M + 1) - l)) <
      |betaCoeff α (M + 1)| * (wVar z2) ^ (α / 2 - ((M : ℝ) + 1)) *
      (∑ l ∈ (range (M + 2)).filter Even, Gcoeff (M + 1) l * z2 ^ l * p ^ (2 * (M + 1) - l)) := by
    have h1 := mul_le_mul_of_nonneg_left hSig (mul_nonneg hβ.le hA1.le)
    have h2 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hA12 hβ) hSig2
    linarith
  show B_M α z1 p M < B_M α z2 p M
  rw [B_M_eq α hz10 hz1lt hp M, B_M_eq α hz20 hz2lt hp M]
  apply div_strict_aux
  · exact mul_nonneg (mul_nonneg hβ.le hA1.le) (sumB_nonneg hz10 hp.le)
  · exact hNlt
  · linarith [epsMax_lt_one hz20 hp.le (show z2 + p < 1 by linarith)]
  · linarith

/-- Remark after Corollary 1: `B_M` increases with `p` at fixed `z`. -/
theorem B_M_monotoneOn_p (α : ℝ) {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) (M : ℕ) :
    MonotoneOn (fun p => B_M α z p M) (Set.Ioo 0 (1 - z)) := by
  intro p1 hp1 p2 hp2 hp12
  obtain ⟨hp10, hp1'⟩ := hp1
  obtain ⟨hp20, hp2'⟩ := hp2
  have hD : epsMax z p1 ≤ epsMax z p2 :=
    epsMax_monotoneOn_p hz hz1 (Set.mem_Ici.2 hp10.le) (Set.mem_Ici.2 hp20.le) hp12
  show B_M α z p1 M ≤ B_M α z p2 M
  rw [B_M_eq α hz hz1 hp10 M, B_M_eq α hz hz1 hp20 M]
  apply div_mono_aux
  · exact mul_nonneg (mul_nonneg (abs_nonneg _)
      (Real.rpow_nonneg (wVar_pos hz hz1).le _)) (sumB_nonneg hz hp10.le)
  · exact mul_le_mul (le_refl _) (sumB_mono_p hz hp10.le hp12) (sumB_nonneg hz hp10.le)
      (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (wVar_pos hz hz1).le _))
  · linarith [epsMax_lt_one hz hp20.le (show z + p2 < 1 by linarith)]
  · linarith

/-! ### Flux error bounds (Eqs. 458, 462) -/

/-- Eq. (458): `|ΔF| ≤ p² |Ω| |u₁ + 2u₂| B_M(z, p; 1)` (the paper writes `Ω`, which is
positive for physical limb darkening). -/
theorem abs_quadFluxSeries_sub_le (u₁ u₂ : ℝ) {z p : ℝ} (hz : 0 ≤ z) (hp : 0 < p)
    (h : z + p < 1) {M : ℕ} (hM : Odd M) :
    |quadFluxSeries u₁ u₂ z p M - transitFlux Finset.univ (quadCoeff u₁ u₂) quadAlpha z p| ≤
      p ^ 2 * |quadOmega u₁ u₂| * |u₁ + 2 * u₂| * B_M 1 z p M := by
  have hev1 : ∀ n : ℕ, (1 : ℝ) ≠ 2 * n := by
    intro n hn
    have h' : (2 * n : ℕ) = 1 := by exact_mod_cast hn.symm
    omega
  have hMα : (1 : ℝ) / 2 < (M : ℝ) + 1 := by
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    linarith
  have hS := abs_S_M_sub_D_alpha_le one_pos hev1 hz hp h hM hMα
  have hdiff : quadFluxSeries u₁ u₂ z p M - transitFlux Finset.univ (quadCoeff u₁ u₂) quadAlpha z p
      = -(p ^ 2 * quadOmega u₁ u₂ * (u₁ + 2 * u₂)) * (S_M 1 z p M - D_alpha 1 z p) := by
    rw [transitFlux_quad u₁ u₂ hz hp h.le]
    unfold quadFluxSeries
    ring
  rw [hdiff]
  calc |-(p ^ 2 * quadOmega u₁ u₂ * (u₁ + 2 * u₂)) * (S_M 1 z p M - D_alpha 1 z p)|
      = (p ^ 2 * |quadOmega u₁ u₂| * |u₁ + 2 * u₂|) * |S_M 1 z p M - D_alpha 1 z p| := by
        simp only [abs_mul, abs_neg, abs_pow, abs_of_pos hp]
    _ ≤ (p ^ 2 * |quadOmega u₁ u₂| * |u₁ + 2 * u₂|) * B_M 1 z p M :=
        mul_le_mul_of_nonneg_left hS (by positivity)

/-- Interior flux of the general law (Eq. 169) with every `D_{α_i}` replaced by `S_M`. -/
def seriesFlux {ι : Type*} (s : Finset ι) (c α : ι → ℝ) (z p : ℝ) (M : ℕ) : ℝ :=
  1 - p ^ 2 / 2 * (∑ i ∈ s, c i * S_M (α i) z p M) / (∑ i ∈ s, c i / (α i + 2))

/-- Right-hand side of Eq. (462). -/
def fluxBound {ι : Type*} (s : Finset ι) (c α : ι → ℝ) (z p : ℝ) (M : ℕ) : ℝ :=
  p ^ 2 / 2 * (∑ i ∈ s, |c i| * B_M (α i) z p M) / |∑ i ∈ s, c i / (α i + 2)|

/-- Eq. (462): `|ΔF| ≤ (p²/2) ∑ |c_i| B_M(α_i) / |∑ c_i/(α_i+2)|`. -/
theorem abs_seriesFlux_sub_le {ι : Type*} (s : Finset ι) (c α : ι → ℝ)
    (hα : ∀ i ∈ s, 0 ≤ α i) {z p : ℝ} (hz : 0 ≤ z) (hp : 0 < p) (h : z + p < 1) {M : ℕ}
    (hM : Odd M) (hMα : ∀ i ∈ s, α i / 2 < (M : ℝ) + 1) :
    |seriesFlux s c α z p M - transitFlux s c α z p| ≤ fluxBound s c α z p M := by
  rw [transitFlux_eq_interior s c α hz hp h.le]
  unfold seriesFlux fluxBound
  have hsum : ∑ i ∈ s, c i * (S_M (α i) z p M - D_alpha (α i) z p) =
      (∑ i ∈ s, c i * S_M (α i) z p M) - ∑ i ∈ s, c i * D_alpha (α i) z p := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hdiff : (1 - p ^ 2 / 2 * (∑ i ∈ s, c i * S_M (α i) z p M) / ∑ i ∈ s, c i / (α i + 2)) -
      (1 - p ^ 2 / 2 * (∑ i ∈ s, c i * D_alpha (α i) z p) / ∑ i ∈ s, c i / (α i + 2)) =
      -(p ^ 2 / 2 * ∑ i ∈ s, c i * (S_M (α i) z p M - D_alpha (α i) z p)) /
        ∑ i ∈ s, c i / (α i + 2) := by
    rw [hsum]
    ring
  have hmain : |∑ i ∈ s, c i * (S_M (α i) z p M - D_alpha (α i) z p)| ≤
      ∑ i ∈ s, |c i| * B_M (α i) z p M := by
    calc |∑ i ∈ s, c i * (S_M (α i) z p M - D_alpha (α i) z p)|
        ≤ ∑ i ∈ s, |c i * (S_M (α i) z p M - D_alpha (α i) z p)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ s, |c i| * |S_M (α i) z p M - D_alpha (α i) z p| := by
          simp only [abs_mul]
      _ ≤ ∑ i ∈ s, |c i| * B_M (α i) z p M :=
          Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
            (abs_S_M_sub_D_alpha_le_of_nonneg (hα i hi) hz hp h hM (hMα i hi)) (abs_nonneg _))
  rw [hdiff, abs_div, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ p ^ 2 / 2)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmain (by positivity)) (abs_nonneg _)

theorem fluxBound_monotoneOn_z {ι : Type*} (s : Finset ι) (c α : ι → ℝ)
    (hα : ∀ i ∈ s, 0 ≤ α i) {p : ℝ} (hp : 0 < p) {M : ℕ}
    (hMα : ∀ i ∈ s, α i / 2 < (M : ℝ) + 1) :
    MonotoneOn (fun z => fluxBound s c α z p M) (Set.Ico 0 (1 - p)) := by
  intro z1 hz1 z2 hz2 hz12
  show fluxBound s c α z1 p M ≤ fluxBound s c α z2 p M
  unfold fluxBound
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (abs_nonneg _)
  refine Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  exact B_M_monotoneOn_z (hα i hi) hp (hMα i hi) hz1 hz2 hz12

/-! ### Corollary 1 -/

/-- **Corollary 1** (`cor:cut`), quadratic law: if Eq. (458) at `z_c ∈ [0, 1-p)` is `≤ τ`,
the truncated series has flux error `≤ τ` on all of `[0, z_c]`. -/
theorem cor_cut_quad (u₁ u₂ τ : ℝ) {p zc : ℝ} (hp : 0 < p) {M : ℕ} (hM : Odd M)
    (hzc : zc ∈ Set.Ico 0 (1 - p))
    (hτ : p ^ 2 * |quadOmega u₁ u₂| * |u₁ + 2 * u₂| * B_M 1 zc p M ≤ τ) :
    ∀ z ∈ Set.Icc 0 zc,
      |quadFluxSeries u₁ u₂ z p M - transitFlux Finset.univ (quadCoeff u₁ u₂) quadAlpha z p| ≤
        τ := by
  intro z hz
  have hzc' : z < 1 - p := lt_of_le_of_lt hz.2 hzc.2
  have hzlt : z + p < 1 := by linarith
  have hMα : (1 : ℝ) / 2 < (M : ℝ) + 1 := by
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    linarith
  have hzmem : z ∈ Set.Ico 0 (1 - p) := ⟨hz.1, hzc'⟩
  have hBM : B_M 1 z p M ≤ B_M 1 zc p M :=
    B_M_monotoneOn_z (α := 1) zero_le_one hp hMα hzmem hzc hz.2
  have hK : 0 ≤ p ^ 2 * |quadOmega u₁ u₂| * |u₁ + 2 * u₂| := by positivity
  exact le_trans (abs_quadFluxSeries_sub_le u₁ u₂ hz.1 hp hzlt hM)
    (le_trans (mul_le_mul_of_nonneg_left hBM hK) hτ)

/-- **Corollary 1** (`cor:cut`), general power-law expansion (Eq. 462). -/
theorem cor_cut {ι : Type*} (s : Finset ι) (c α : ι → ℝ) (hα : ∀ i ∈ s, 0 ≤ α i)
    {p zc τ : ℝ} (hp : 0 < p) {M : ℕ} (hM : Odd M) (hMα : ∀ i ∈ s, α i / 2 < (M : ℝ) + 1)
    (hzc : zc ∈ Set.Ico 0 (1 - p)) (hτ : fluxBound s c α zc p M ≤ τ) :
    ∀ z ∈ Set.Icc 0 zc, |seriesFlux s c α z p M - transitFlux s c α z p| ≤ τ := by
  intro z hz
  have hzc' : z < 1 - p := lt_of_le_of_lt hz.2 hzc.2
  have hzlt : z + p < 1 := by linarith
  have hzmem : z ∈ Set.Ico 0 (1 - p) := ⟨hz.1, hzc'⟩
  exact le_trans (abs_seriesFlux_sub_le s c α hα hz.1 hp hzlt hM hMα)
    (le_trans (fluxBound_monotoneOn_z s c α hα hp hMα hzmem hzc hz.2) hτ)

end Pizzetti.Interior
