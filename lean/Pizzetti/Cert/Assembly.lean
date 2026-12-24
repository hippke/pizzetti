import Pizzetti.Cert.E2EInt
import Pizzetti.Cert.GSplit

/-!
# Assembly of the interior second-contact chain (audit item 4 + 5)

`endToEnd_secondInt` and `endToEnd_middleKappa` (`Cert/E2EInt.lean`) hold for every family of
connection splits of `π G_j`. This file records that such families exist for every `γ > 0` and
every radius `0 < r < 1`, with exactly the coefficient sequences the code tabulates
(`_proven.py far_M`, fam = 1: `GsplitA`/`GsplitB` for non-integer `γ + 3/2`, `GnatA/B/C`
for integer `γ + 3/2`), so the end-to-end bounds apply to the code's pieces C and MI.
-/

set_option autoImplicit false

open Complex Pizzetti Pizzetti.Contact

namespace Pizzetti.Cert

/-- Non-integer `γ + 3/2`: the split family of `π G_j` with the code's coefficients. -/
theorem piGfun_splits_nonint {γ r : ℝ} (hγ : 0 < γ) (hr0 : 0 < r) (hr1 : r < 1)
    (hγint : ∀ k : ℤ, γ + 3 / 2 ≠ k) :
    ∃ S : ∀ j : ℕ,
        ConnectionSplit (fun κ => (Real.pi : ℂ) * Gfun γ j κ) (γ + 3 / 2 + (j : ℝ)) r,
      ∀ j, (S j).a = GsplitA γ j ∧ (S j).bl = (fun _ => 0) ∧ (S j).bc = GsplitB γ j :=
  ⟨fun j => connectionSplit_piGfun_nonint hγ j hr0 hr1 hγint,
    fun j => connectionSplit_piGfun_nonint_coeffs hγ j hr0 hr1 hγint⟩

/-- Integer `γ + 3/2 = m`: the split family of `π G_j` with the code's logarithmic
coefficients. -/
theorem piGfun_splits_nat {γ r : ℝ} (hγ : 0 < γ) (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ)
    (hm : γ + 3 / 2 = (m : ℝ)) :
    ∃ S : ∀ j : ℕ,
        ConnectionSplit (fun κ => (Real.pi : ℂ) * Gfun γ j κ) (γ + 3 / 2 + (j : ℝ)) r,
      ∀ j, (S j).a = GnatA (m + j) ∧ (S j).bl = GnatB (m + j) ∧ (S j).bc = GnatC (m + j) :=
  ⟨fun j => connectionSplit_piGfun_nat hγ m hm j hr0 hr1,
    fun j => connectionSplit_piGfun_nat_coeffs hγ m hm j hr0 hr1⟩

/-- For every `γ > 0` and `0 < r < 1` the hypothesis family `S` of `endToEnd_secondInt` and
`endToEnd_middleKappa` exists (so these theorems are not vacuous). -/
theorem piGfun_splits_nonempty {γ r : ℝ} (hγ : 0 < γ) (hr0 : 0 < r) (hr1 : r < 1) :
    Nonempty (∀ j : ℕ,
      ConnectionSplit (fun κ => (Real.pi : ℂ) * Gfun γ j κ) (γ + 3 / 2 + (j : ℝ)) r) := by
  by_cases h : ∀ k : ℤ, γ + 3 / 2 ≠ k
  · obtain ⟨S, -⟩ := piGfun_splits_nonint hγ hr0 hr1 h
    exact ⟨S⟩
  · push Not at h
    obtain ⟨k, hk⟩ := h
    have hk0 : 0 ≤ k := by
      have : (0 : ℝ) < k := by rw [← hk]; linarith
      exact_mod_cast this.le
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    obtain ⟨S, -⟩ := piGfun_splits_nat hγ hr0 hr1 m (by rw [hk]; push_cast; rfl)
    exact ⟨S⟩

end Pizzetti.Cert
