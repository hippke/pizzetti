import Mathlib
import Pizzetti.Fit.Defs
import Pizzetti.Interior.Polar

/-!
# Bernstein basis light curves and the `(f_0, c_1, c_2)` design (item 2, basis part)

Fit paper `/astro/papers/pizzetti_fit/paper.tex`, Sect. 3.3 (`sec:linear`), lines 271-302:
* Eq. (`fluxsum`) (lines 274-279): `F = π⁻¹ ∫_visible I dA = ∑ c_k Φ_k`,
  `Φ_k = π⁻¹ ∫_visible B_k(μ) dA`;
* lines 283-290: the blocked fluxes of `1, μ, μ²` (units of `π`) are `λ_e`, `λ_d` (with the step
  term), `λ_e - η_d`; here `λ_e = P_0/π`, `λ_d = P_1/π`, `η_d = (P_0 - P_2)/π` with the project's
  `P_alpha` (`Pizzetti/Defs.lean`, `∫_{occulted} (1 - r²)^{α/2} dA`, transit paper Eq. 157);
* Eq. (`basis`) (lines 293-297) and the unocculted integrals `(1/6, 1/3, 1/2)` (line 292);
* line 300: `f_0 = c·(1/6, 1/3, 1/2)`; the link to the project's `transitFlux` (Eq. 161 of the
  transit paper) is `∑ c_k Φ_k = f_0 · transitFlux` for the monomial coefficients
  `(c_0, 2(c_1 - c_0), c_0 - 2c_1 + c_2)` and exponents `α = 0, 1, 2`;
* lines 393-397: the design in `θ = (f_0, c_1, c_2)`; code `_marginal.py:380-389` (`theta_cols`):
  `B_0 = 1 - (12 λ_e - 12 λ_d - 6 η_d)`, `B_1 = 6 λ_e - 6 λ_d - 4 η_d`,
  `B_2 = 5 λ_e - 6 λ_d - 2 η_d`
  (`T = (lex, ldx, edx)` from `terms.py:296 occult_terms`, the blocked fluxes in units of `π`,
  `terms.py:313-317`), i.e. `B = [1 - 6D_0, 2D_0 - D_1, 3D_0 - D_2]` with deficits `D_k`;
  out of transit `B = (1, 0, 0)` (line 396).
-/

noncomputable section

open MeasureTheory Real Set

namespace Pizzetti.Fit

/-- `μ = √(1 - r²)` on the sky plane (paper line 204: `μ = cos γ`). -/
def muSky (u : ℂ) : ℝ :=
  √(1 - ‖u‖ ^ 2)

/-- The basis light curve `Φ_k(z, p) = π⁻¹ ∫_visible B_k(μ) dA`, Eq. (`fluxsum`) (line 278); the
visible part of the stellar disk is `stellarDisk \ occulterDisk z p`. -/
def basisFlux (k : Fin 3) (z p : ℝ) : ℝ :=
  π⁻¹ * ∫ u in stellarDisk \ occulterDisk z p, bernBasis k (muSky u)

/-- `λ_e = P_0 / π` (blocked flux of `I = 1` in units of `π R⋆²`, line 286). -/
def lamE (z p : ℝ) : ℝ := P_alpha 0 z p / π

/-- `λ_d = P_1 / π` (blocked flux of `I = μ`, including the step term `⅔ Θ(p - z)`, line 288). -/
def lamD (z p : ℝ) : ℝ := P_alpha 1 z p / π

/-- `η_d = (P_0 - P_2)/π` (the blocked flux of `μ²` is `λ_e - η_d`, line 286). -/
def etaD (z p : ℝ) : ℝ := (P_alpha 0 z p - P_alpha 2 z p) / π

/-- The code's design columns in `θ = (f_0, c_1, c_2)` (`_marginal.py:384-388`). -/
def thetaCols (z p : ℝ) : Fin 3 → ℝ :=
  ![1 - (12 * lamE z p - 12 * lamD z p - 6 * etaD z p),
    6 * lamE z p - 6 * lamD z p - 4 * etaD z p,
    5 * lamE z p - 6 * lamD z p - 2 * etaD z p]

/-- Monomial coefficients of `∑ c_k B_k(μ) = c_0 + 2(c_1 - c_0) μ + (c_0 - 2c_1 + c_2) μ²`
(line 291). -/
def monoCoeff (c0 c1 c2 : ℝ) : Fin 3 → ℝ :=
  ![c0, 2 * (c1 - c0), c0 - 2 * c1 + c2]

/-! ### Proof support (private helpers) -/

open Pizzetti.Interior

private lemma bern_norm {u : ℂ} (hu : u ∈ stellarDisk) : ‖u‖ ≤ 1 := by
  simpa [stellarDisk] using hu

private lemma stellar_meas : MeasurableSet stellarDisk := measurableSet_closedBall

private lemma occ_sub (z p : ℝ) : occultedRegion z p ⊆ stellarDisk := fun _ hu => hu.1

private lemma occ_meas (z p : ℝ) : MeasurableSet (occultedRegion z p) :=
  stellar_meas.inter (measurableSet_occulterDisk z p)

private lemma muSky_sq {u : ℂ} (hu : ‖u‖ ≤ 1) : muSky u ^ 2 = 1 - ‖u‖ ^ 2 := by
  unfold muSky
  exact Real.sq_sqrt (by nlinarith [norm_nonneg u])

private lemma bern_pw_zero {u : ℂ} (hu : ‖u‖ ≤ 1) :
    bernBasis 0 (muSky u) = 1 * (1 - ‖u‖ ^ 2) ^ ((0:ℝ) / 2)
      + (-2) * (1 - ‖u‖ ^ 2) ^ ((1:ℝ) / 2) + 1 * (1 - ‖u‖ ^ 2) ^ ((2:ℝ) / 2) := by
  have e1 : (1 - ‖u‖ ^ 2) ^ ((1:ℝ) / 2) = muSky u := by
    unfold muSky; rw [Real.sqrt_eq_rpow]
  have e0 : (1 - ‖u‖ ^ 2) ^ ((0:ℝ) / 2) = 1 := by norm_num
  have e2 : (1 - ‖u‖ ^ 2) ^ ((2:ℝ) / 2) = 1 - ‖u‖ ^ 2 := by norm_num
  rw [e0, e1, e2]
  have hm := muSky_sq hu
  simp [bernBasis]
  linear_combination hm

private lemma bern_pw_one {u : ℂ} (hu : ‖u‖ ≤ 1) :
    bernBasis 1 (muSky u) = 0 * (1 - ‖u‖ ^ 2) ^ ((0:ℝ) / 2)
      + 2 * (1 - ‖u‖ ^ 2) ^ ((1:ℝ) / 2) + (-2) * (1 - ‖u‖ ^ 2) ^ ((2:ℝ) / 2) := by
  have e1 : (1 - ‖u‖ ^ 2) ^ ((1:ℝ) / 2) = muSky u := by
    unfold muSky; rw [Real.sqrt_eq_rpow]
  have e0 : (1 - ‖u‖ ^ 2) ^ ((0:ℝ) / 2) = 1 := by norm_num
  have e2 : (1 - ‖u‖ ^ 2) ^ ((2:ℝ) / 2) = 1 - ‖u‖ ^ 2 := by norm_num
  rw [e0, e1, e2]
  have hm := muSky_sq hu
  simp [bernBasis]
  linear_combination (-2 : ℝ) * hm

private lemma bern_pw_two {u : ℂ} (hu : ‖u‖ ≤ 1) :
    bernBasis 2 (muSky u) = 0 * (1 - ‖u‖ ^ 2) ^ ((0:ℝ) / 2)
      + 0 * (1 - ‖u‖ ^ 2) ^ ((1:ℝ) / 2) + 1 * (1 - ‖u‖ ^ 2) ^ ((2:ℝ) / 2) := by
  have e1 : (1 - ‖u‖ ^ 2) ^ ((1:ℝ) / 2) = muSky u := by
    unfold muSky; rw [Real.sqrt_eq_rpow]
  have e0 : (1 - ‖u‖ ^ 2) ^ ((0:ℝ) / 2) = 1 := by norm_num
  have e2 : (1 - ‖u‖ ^ 2) ^ ((2:ℝ) / 2) = 1 - ‖u‖ ^ 2 := by norm_num
  rw [e0, e1, e2]
  have hm := muSky_sq hu
  simp [bernBasis]
  linear_combination hm

private lemma bern_cont (k : Fin 3) : Continuous (fun u : ℂ => bernBasis k (muSky u)) := by
  unfold muSky
  fin_cases k <;> simp [bernBasis] <;> fun_prop

private lemma integrableOn_disk {f : ℂ → ℝ} (hf : Continuous f) : IntegrableOn f stellarDisk := by
  rw [stellarDisk_eq_occulterDisk]
  exact integrableOn_occulterDisk_of_continuous 0 1 hf

private lemma intg_pow {S : Set ℂ} (hS : S ⊆ stellarDisk) {α : ℝ} (hα : 0 ≤ α) :
    IntegrableOn (fun u : ℂ => (1 - ‖u‖ ^ 2) ^ (α / 2)) S :=
  (integrableOn_disk (continuous_one_sub_norm_sq_rpow hα)).mono_set hS

private lemma int_lin3 {S : Set ℂ} (hS : S ⊆ stellarDisk) (hSm : MeasurableSet S) (a b c : ℝ)
    (f : ℂ → ℝ) (hf : ∀ u ∈ S, f u = a * (1 - ‖u‖ ^ 2) ^ ((0:ℝ) / 2)
      + b * (1 - ‖u‖ ^ 2) ^ ((1:ℝ) / 2) + c * (1 - ‖u‖ ^ 2) ^ ((2:ℝ) / 2)) :
    ∫ u in S, f u = a * (∫ u in S, (1 - ‖u‖ ^ 2) ^ ((0:ℝ) / 2))
      + b * (∫ u in S, (1 - ‖u‖ ^ 2) ^ ((1:ℝ) / 2))
      + c * (∫ u in S, (1 - ‖u‖ ^ 2) ^ ((2:ℝ) / 2)) := by
  have i0 : IntegrableOn (fun u : ℂ => (1 - ‖u‖ ^ 2) ^ ((0:ℝ) / 2)) S := intg_pow hS le_rfl
  have i1 : IntegrableOn (fun u : ℂ => (1 - ‖u‖ ^ 2) ^ ((1:ℝ) / 2)) S :=
    intg_pow hS zero_le_one
  have i2 : IntegrableOn (fun u : ℂ => (1 - ‖u‖ ^ 2) ^ ((2:ℝ) / 2)) S :=
    intg_pow hS zero_le_two
  rw [setIntegral_congr_fun hSm (fun u hu => hf u hu)]
  have j01 : IntegrableOn (fun u : ℂ => a * (1 - ‖u‖ ^ 2) ^ ((0:ℝ) / 2)
      + b * (1 - ‖u‖ ^ 2) ^ ((1:ℝ) / 2)) S :=
    (Integrable.const_mul i0 a).add (Integrable.const_mul i1 b)
  have j2 : IntegrableOn (fun u : ℂ => c * (1 - ‖u‖ ^ 2) ^ ((2:ℝ) / 2)) S :=
    Integrable.const_mul i2 c
  rw [integral_add j01 j2, integral_add (Integrable.const_mul i0 a) (Integrable.const_mul i1 b),
    integral_const_mul, integral_const_mul, integral_const_mul]

private lemma diff_split (F : ℂ → ℝ) (z p : ℝ) (hF : IntegrableOn F stellarDisk) :
    ∫ u in stellarDisk \ occulterDisk z p, F u
      = (∫ u in stellarDisk, F u) - ∫ u in occultedRegion z p, F u := by
  have h := MeasureTheory.integral_inter_add_sdiff (μ := volume)
    (measurableSet_occulterDisk z p) hF
  unfold occultedRegion
  linarith

private lemma disk_val {k : Fin 3} {v : ℝ}
    (h : π⁻¹ * ∫ u in stellarDisk, bernBasis k (muSky u) = v) :
    ∫ u in stellarDisk, bernBasis k (muSky u) = π * v := by
  rw [← h, ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]

/-- Line 292: the unocculted disk integrals `π⁻¹ ∫_disk B_k(μ) dA = (1/6, 1/3, 1/2)`.
Proof plan: on `stellarDisk` (`‖u‖ ≤ 1`) rewrite `B_k(μ)` as a combination of
`(1 - ‖u‖²)^{α/2}`, `α = 0, 1, 2` (`Real.sqrt_eq_rpow`, `Real.sq_sqrt`, `Real.rpow_one`,
`Real.rpow_zero`; `setIntegral_congr_fun` with `measurableSet_closedBall`), integrability on the
compact disk (`ContinuousOn.integrableOn_compact`, `isCompact_closedBall`), and
`Pizzetti.Interior.integral_stellarDisk_rpow` (`2π/(α+2)`). -/
theorem diskIntegral_bernBasis (k : Fin 3) :
    π⁻¹ * ∫ u in stellarDisk, bernBasis k (muSky u) = ![1 / 6, 1 / 3, 1 / 2] k := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hQ0 : ∫ u in stellarDisk, (1 - ‖u‖ ^ 2) ^ ((0:ℝ) / 2) = 2 * π / ((0:ℝ) + 2) :=
    Pizzetti.Interior.integral_stellarDisk_rpow le_rfl
  have hQ1 : ∫ u in stellarDisk, (1 - ‖u‖ ^ 2) ^ ((1:ℝ) / 2) = 2 * π / ((1:ℝ) + 2) :=
    Pizzetti.Interior.integral_stellarDisk_rpow zero_le_one
  have hQ2 : ∫ u in stellarDisk, (1 - ‖u‖ ^ 2) ^ ((2:ℝ) / 2) = 2 * π / ((2:ℝ) + 2) :=
    Pizzetti.Interior.integral_stellarDisk_rpow zero_le_two
  fin_cases k
  · show π⁻¹ * ∫ u in stellarDisk, bernBasis 0 (muSky u) = 1 / 6
    rw [int_lin3 subset_rfl stellar_meas 1 (-2) 1 (fun u => bernBasis 0 (muSky u))
      (fun u hu => bern_pw_zero (bern_norm hu)), hQ0, hQ1, hQ2]
    field_simp
    ring
  · show π⁻¹ * ∫ u in stellarDisk, bernBasis 1 (muSky u) = 1 / 3
    rw [int_lin3 subset_rfl stellar_meas 0 2 (-2) (fun u => bernBasis 1 (muSky u))
      (fun u hu => bern_pw_one (bern_norm hu)), hQ0, hQ1, hQ2]
    field_simp
    ring
  · show π⁻¹ * ∫ u in stellarDisk, bernBasis 2 (muSky u) = 1 / 2
    rw [int_lin3 subset_rfl stellar_meas 0 0 1 (fun u => bernBasis 2 (muSky u))
      (fun u hu => bern_pw_two (bern_norm hu)), hQ0, hQ1, hQ2]
    field_simp
    ring

/-- Eq. (`basis`) (lines 293-297), `k = 0`.
Proof plan: `stellarDisk \ occulterDisk z p = stellarDisk \ occultedRegion z p`;
`integral_diff` (`measurableSet_closedBall`, integrability on the disk) gives
`∫_disk - ∫_occulted`; `diskIntegral_bernBasis`; on `occultedRegion ⊆ stellarDisk` expand
`B_0(μ) = μ⁰ - 2μ¹ + μ²` as `(1 - ‖u‖²)^{α/2}` terms and use `integral_add/sub/const_mul`
(integrability of each power on the disk) to get `P_0 - 2 P_1 + P_2`; `lamE`, `lamD`, `etaD`;
`ring`. -/
theorem basisFlux_zero (z p : ℝ) :
    basisFlux 0 z p = 1 / 6 - (2 * lamE z p - 2 * lamD z p - etaD z p) := by
  have hd : ∫ u in stellarDisk, bernBasis 0 (muSky u) = π * (1 / 6) :=
    disk_val (v := 1 / 6) (diskIntegral_bernBasis 0)
  have ho : ∫ u in occultedRegion z p, bernBasis 0 (muSky u)
      = P_alpha 0 z p - 2 * P_alpha 1 z p + P_alpha 2 z p := by
    rw [int_lin3 (occ_sub z p) (occ_meas z p) 1 (-2) 1 (fun u => bernBasis 0 (muSky u))
      (fun u hu => bern_pw_zero (bern_norm (occ_sub z p hu)))]
    simp only [P_alpha]
    ring
  unfold basisFlux
  rw [diff_split (fun u => bernBasis 0 (muSky u)) z p (integrableOn_disk (bern_cont 0)), hd, ho]
  simp only [lamE, lamD, etaD]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Eq. (`basis`), `k = 1`: `B_1 = 2μ - 2μ²`. Proof plan: as `basisFlux_zero`. -/
theorem basisFlux_one (z p : ℝ) :
    basisFlux 1 z p = 1 / 3 - 2 * (lamD z p - lamE z p + etaD z p) := by
  have hd : ∫ u in stellarDisk, bernBasis 1 (muSky u) = π * (1 / 3) :=
    disk_val (v := 1 / 3) (diskIntegral_bernBasis 1)
  have ho : ∫ u in occultedRegion z p, bernBasis 1 (muSky u)
      = 2 * P_alpha 1 z p - 2 * P_alpha 2 z p := by
    rw [int_lin3 (occ_sub z p) (occ_meas z p) 0 2 (-2) (fun u => bernBasis 1 (muSky u))
      (fun u hu => bern_pw_one (bern_norm (occ_sub z p hu)))]
    simp only [P_alpha]
    ring
  unfold basisFlux
  rw [diff_split (fun u => bernBasis 1 (muSky u)) z p (integrableOn_disk (bern_cont 1)), hd, ho]
  simp only [lamE, lamD, etaD]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Eq. (`basis`), `k = 2`: `B_2 = μ²`. Proof plan: as `basisFlux_zero`. -/
theorem basisFlux_two (z p : ℝ) :
    basisFlux 2 z p = 1 / 2 - (lamE z p - etaD z p) := by
  have hd : ∫ u in stellarDisk, bernBasis 2 (muSky u) = π * (1 / 2) :=
    disk_val (v := 1 / 2) (diskIntegral_bernBasis 2)
  have ho : ∫ u in occultedRegion z p, bernBasis 2 (muSky u) = P_alpha 2 z p := by
    rw [int_lin3 (occ_sub z p) (occ_meas z p) 0 0 1 (fun u => bernBasis 2 (muSky u))
      (fun u hu => bern_pw_two (bern_norm (occ_sub z p hu)))]
    simp only [P_alpha]
    ring
  unfold basisFlux
  rw [diff_split (fun u => bernBasis 2 (muSky u)) z p (integrableOn_disk (bern_cont 2)), hd, ho]
  simp only [lamE, etaD]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- The unocculted flux of the monomial form is `π f_0` (line 300; transit paper Eq. 135).
Proof plan: `unoccultedFlux`, `Fin.sum_univ_three`, `monoCoeff`, `baseFlux`; `push_cast; ring`. -/
theorem unoccultedFlux_monoCoeff (c0 c1 c2 : ℝ) :
    unoccultedFlux Finset.univ (monoCoeff c0 c1 c2) (fun i : Fin 3 => (i : ℝ)) =
      π * baseFlux c0 c1 c2 := by
  unfold unoccultedFlux monoCoeff baseFlux
  simp [Fin.sum_univ_three]
  ring

/-- Eq. (`fluxsum`) and the link to the project's `transitFlux` (transit paper Eq. 161): the
Bernstein light curve `∑ c_k Φ_k` is `f_0` times the normalised transit flux of the profile
`I(μ) = ∑ monoCoeff_i μ^i`. (`f_0 ≠ 0` is needed since `transitFlux` divides by the unocculted
flux.)
Proof plan: `basisFlux_zero/one/two`, `transitFlux`, `unoccultedFlux_monoCoeff`,
`Fin.sum_univ_three`, `lamE`, `lamD`, `etaD`, `Nat.cast` of `Fin` values (`Fin.val_zero`, ...);
`field_simp`; `ring`. -/
theorem flux_eq_baseFlux_mul_transitFlux (c0 c1 c2 z p : ℝ) (hf : baseFlux c0 c1 c2 ≠ 0) :
    c0 * basisFlux 0 z p + c1 * basisFlux 1 z p + c2 * basisFlux 2 z p =
      baseFlux c0 c1 c2 *
        transitFlux Finset.univ (monoCoeff c0 c1 c2) (fun i : Fin 3 => (i : ℝ)) z p := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  unfold transitFlux
  rw [unoccultedFlux_monoCoeff, basisFlux_zero, basisFlux_one, basisFlux_two]
  have hB : baseFlux c0 c1 c2 * (π * baseFlux c0 c1 c2)⁻¹ = π⁻¹ := by
    rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hf, mul_one]
  have hBdef : baseFlux c0 c1 c2 = c0 / 6 + c1 / 3 + c2 / 2 := rfl
  simp [Fin.sum_univ_three, monoCoeff, lamE, lamD, etaD]
  linear_combination (-1 : ℝ) * hBdef
    + (c0 * P_alpha 0 z p + 2 * (c1 - c0) * P_alpha 1 z p
      + (c0 - 2 * c1 + c2) * P_alpha 2 z p) * hB

/-- The `θ`-design row is the `c`-design row times `M` (lines 393-397, code `theta_cols`): with
`c = M θ`, `∑_k Φ_k c_k = θ_0 B_0 + θ_1 B_1 + θ_2 B_2`.
Proof plan: `Matrix.vecMul`, `dotProduct`, `Fin.sum_univ_three`, `thetaM` entries,
`basisFlux_zero/one/two`, `thetaCols`; `funext i; fin_cases i <;> simp <;> ring`. -/
theorem basisRow_mul_thetaM (z p : ℝ) :
    Matrix.vecMul ![basisFlux 0 z p, basisFlux 1 z p, basisFlux 2 z p] thetaM = thetaCols z p := by
  rw [basisFlux_zero, basisFlux_one, basisFlux_two]
  funext i
  fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, thetaM, thetaCols,
    lamE, lamD, etaD] <;> ring

/-- The audit's form `B = [1 - 6D_0, 2D_0 - D_1, 3D_0 - D_2]` with deficits
`D_k = (1/6, 1/3, 1/2)_k - Φ_k`. Proof plan: `basisFlux_zero/one/two`, `thetaCols`;
`funext i; fin_cases i <;> simp <;> ring`. -/
theorem thetaCols_eq_deficits (z p : ℝ) :
    thetaCols z p =
      ![1 - 6 * (1 / 6 - basisFlux 0 z p),
        2 * (1 / 6 - basisFlux 0 z p) - (1 / 3 - basisFlux 1 z p),
        3 * (1 / 6 - basisFlux 0 z p) - (1 / 2 - basisFlux 2 z p)] := by
  rw [basisFlux_zero, basisFlux_one, basisFlux_two]
  funext i
  fin_cases i <;> simp [thetaCols, lamE, lamD, etaD] <;> ring

/-- Out of transit (`z > 1 + p`) the columns of `c_1, c_2` vanish and that of `f_0` is 1
(line 396). Proof plan: `occultedRegion z p = ∅` (triangle inequality: `‖u‖ ≤ 1`,
`‖u - z‖ ≤ p` imply `z ≤ 1 + p`), so `P_alpha α z p = 0` (`Measure.restrict_empty`,
`integral_zero_measure`); `thetaCols`, `lamE`, `lamD`, `etaD`; `simp`. -/
theorem thetaCols_out_of_transit {z p : ℝ} (h : 1 + p < z) : thetaCols z p = ![1, 0, 0] := by
  have hE : occultedRegion z p = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro u hu
    have hn1 : ‖u‖ ≤ 1 := bern_norm (occ_sub z p hu)
    have hn2 : ‖u - z‖ ≤ p := (mem_occulterDisk_iff z p u).mp hu.2
    have htri : ‖(z : ℂ)‖ ≤ ‖u‖ + ‖u - z‖ := by
      have h := norm_sub_le u (u - (z : ℂ))
      rwa [sub_sub_cancel] at h
    have hz : ‖(z : ℂ)‖ = |z| := by simp
    have := le_abs_self z
    linarith
  have hP : ∀ α : ℝ, P_alpha α z p = 0 := fun α => by simp [P_alpha, hE]
  funext i
  fin_cases i <;> simp [thetaCols, lamE, lamD, etaD, hP]

end Pizzetti.Fit
