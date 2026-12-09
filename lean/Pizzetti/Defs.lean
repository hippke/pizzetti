import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Canonical definitions for the Pizzetti transit-flux formalization

All 5 tracks import this file so that every theorem in the project uses identical definitions
matching `paper.tex` (Hippke, Agol, Heller) and `supplement.tex`.

The sky plane is modeled as `ℂ` with standard Lebesgue area measure `MeasureTheory.volume`
(so `‖u‖` is radial distance `r` from the stellar centre `O = 0`, and `TauCeti.Green` applies
natively).
-/

noncomputable section

open MeasureTheory Real Finset

namespace Pizzetti

/-! ### Sky-plane geometry and transit integrals (Sect. 2.1, Eqs. 133–170) -/

/-- The unit stellar disk `{u : ℂ | ‖u‖ ≤ 1}`. -/
def stellarDisk : Set ℂ := Metric.closedBall (0 : ℂ) 1

/-- The occulting circular disk of radius `p` centred at `(z, 0)` on the sky plane. -/
def occulterDisk (z p : ℝ) : Set ℂ := Metric.closedBall (z : ℂ) p

/-- The occulted portion of the stellar disk. -/
def occultedRegion (z p : ℝ) : Set ℂ := stellarDisk ∩ occulterDisk z p

/-- Area average `⟨f⟩ = (π p²)⁻¹ ∫_{ρ ≤ p} f dA` over the occulting disk (Eq. 165). -/
def diskAvg (z p : ℝ) (f : ℂ → ℝ) : ℝ :=
  (Real.pi * p ^ 2)⁻¹ * ∫ u in occulterDisk z p, f u

/-- Blocked power-law flux integral `P_α(z, p) = ∫_{occulted} (1 - r²)^{α/2} dA` (Eq. 157). -/
def P_alpha (α z p : ℝ) : ℝ :=
  ∫ u in occultedRegion z p, (1 - ‖u‖ ^ 2) ^ (α / 2)

/-- Disk-averaged intensity `D_α(z, p) = ⟨(1 - r²)^{α/2}⟩` over the full occulter (Eq. 165). -/
def D_alpha (α z p : ℝ) : ℝ :=
  diskAvg z p (fun u => (1 - ‖u‖ ^ 2) ^ (α / 2))

/-- Unocculted stellar flux `F_⋆ = 2π ∑ c_i / (α_i + 2)` for `I(μ) = ∑ c_i μ^{α_i}` (Eq. 135). -/
def unoccultedFlux {ι : Type*} (s : Finset ι) (c α : ι → ℝ) : ℝ :=
  2 * Real.pi * ∑ i ∈ s, c i / (α i + 2)

/-- Normalised transit flux `F = 1 - F_⋆⁻¹ ∑ c_i P_{α_i}(z, p)` (Eq. 161). -/
def transitFlux {ι : Type*} (s : Finset ι) (c α : ι → ℝ) (z p : ℝ) : ℝ :=
  1 - (unoccultedFlux s c α)⁻¹ * ∑ i ∈ s, c i * P_alpha (α i) z p

/-! ### Interior series variables and coefficients (Sect. 5.1–5.3, Eqs. 372–450) -/

/-- `w = 1 - z²` (Eq. 372). -/
def wVar (z : ℝ) : ℝ := 1 - z ^ 2

/-- `v = 1 / w = (1 - z²)⁻¹` (Eq. 388). -/
def vVar (z : ℝ) : ℝ := (1 - z ^ 2)⁻¹

/-- Relative deviation `ε(u) = (‖u‖² - z²) / (1 - z²)` on the sky plane (Eq. 372).
For `u = z + ρ e^{iφ}`, `‖u‖² - z² = 2 z ρ cos φ + ρ²`. -/
def epsDisk (z : ℝ) (u : ℂ) : ℝ := (‖u‖ ^ 2 - z ^ 2) / wVar z

/-- Polar form of `ε = (2 z ρ cos φ + ρ²) / (1 - z²)` (Eq. 372). -/
def epsPolar (z ρ φ : ℝ) : ℝ := (2 * z * ρ * Real.cos φ + ρ ^ 2) / wVar z

/-- Upper bound `ε_max = (2 z p + p²) / (1 - z²)` on `|ε|` across the occulter (Eq. 376). -/
def epsMax (z p : ℝ) : ℝ := (2 * z * p + p ^ 2) / wVar z

/-- Signed generalized binomial coefficient `β_m(α) = (-1)^m C(α/2, m)` (Eq. 380). -/
def betaCoeff (α : ℝ) (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * (∏ i ∈ Finset.range m, (α / 2 - (i : ℝ))) / (m.factorial : ℝ)

/-- Moment coefficient `G_{m, l} = C(m, l) C(l, l/2) * 2 / (2m - l + 2)` (Eq. 388). -/
def Gcoeff (m l : ℕ) : ℝ :=
  (Nat.choose m l : ℝ) * (Nat.choose l (l / 2) : ℝ) * (2 / (2 * (m : ℝ) - (l : ℝ) + 2))

/-- The `m`-th disk moment `⟨ε^m⟩` (Eq. 387). -/
def diskMoment (z p : ℝ) (m : ℕ) : ℝ :=
  diskAvg z p (fun u => (epsDisk z u) ^ m)

/-- Partial sum `S_M(z, p; α) = w^{α/2} ∑_{m=0}^M β_m(α) ⟨ε^m⟩` (Eq. 420). -/
def S_M (α z p : ℝ) (M : ℕ) : ℝ :=
  (wVar z) ^ (α / 2) * ∑ m ∈ Finset.range (M + 1), betaCoeff α m * diskMoment z p m

/-- Closed-form truncation error bound `B_M(z, p; α)` (Eq. 449). -/
def B_M (α z p : ℝ) (M : ℕ) : ℝ :=
  (wVar z) ^ (α / 2) * |betaCoeff α (M + 1)| * diskMoment z p (M + 1) / (1 - epsMax z p)

/-- Polynomial coefficients `A_{j, q}` for `S_M` (Eq. 428). -/
def Acoeff (α : ℝ) (M j q : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc (max j q) (min M (2 * q)),
    betaCoeff α m * Gcoeff m (2 * (m - q)) *
      (Nat.choose (m - q) (m - j) : ℝ) * (-1 : ℝ) ^ (m - j)

/-- Polynomial coefficient `a_j(p) = ∑_{q=0}^M A_{j, q} p^{2q}` (Eq. 424). -/
def aCoeff (α : ℝ) (M j : ℕ) (p : ℝ) : ℝ :=
  ∑ q ∈ Finset.range (M + 1), Acoeff α M j q * p ^ (2 * q)

/-! ### Limb and contact variables (Sect. 2.3, Eqs. 195–204) -/

/-- `s_- = (z - p)²` (Eq. 195). -/
def sMinus (z p : ℝ) : ℝ := (z - p) ^ 2

/-- `s_+ = (z + p)²` (Eq. 195). -/
def sPlus (z p : ℝ) : ℝ := (z + p) ^ 2

/-- Radial incursion `x = 1 - (z - p)²` (Eq. 203). -/
def xVar (z p : ℝ) : ℝ := 1 - (z - p) ^ 2

/-- Elliptic parameter `k = x / (4 z p)` (Eq. 203). -/
def kVar (z p : ℝ) : ℝ := xVar z p / (4 * z * p)

/-- Reciprocal elliptic parameter `κ = 1 / k = 4 z p / x` (Eq. 203). -/
def kappaVar (z p : ℝ) : ℝ := (4 * z * p) / xVar z p

/-- Exterior distance from second contact `y = 1 - k` (Eq. 203). -/
def yVar (z p : ℝ) : ℝ := 1 - kVar z p

/-- Interior distance from second contact `y' = 1 - κ` (Eq. 203). -/
def yPrimeVar (z p : ℝ) : ℝ := 1 - kappaVar z p

/-- Coefficients `ζ_j` of the single-index hypergeometric expansions (Eq. 247, 253). -/
def zetaCoeff (z p : ℝ) : ℕ → ℝ
  | 0 => 1 + p ^ 2 - z ^ 2
  | j + 1 => (p ^ 2 - z ^ 2) * (xVar z p) ^ (j + 1)

/-- Complete Bartky limb integral `K(u; w)` (Eq. 528), with `q = p² - z²` passed explicitly so
that `K(k; -xy/k)` in Eq. (541) keeps `p² - z²` fixed at its physical value. -/
def K_bartky (α q u w : ℝ) : ℝ :=
  ∫ β in Set.Ioi (0 : ℝ),
    (Real.cosh β) ^ (-(α + 3)) / Real.sqrt (1 + u * (Real.sinh β) ^ 2) *
      (1 + q * (Real.cosh β) ^ 2 / ((Real.cosh β) ^ 2 - w))

end Pizzetti
