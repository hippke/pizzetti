import Pizzetti.Cert.Defs
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# Group C, package RegConn: DLMF 15.8.4 for every first parameter (audit item 4, part a)

The connection formula `Pizzetti.Limb.ordinaryHypergeometric_one_sub_eq_connection`
(`Limb/Connection.lean:1056`, DLMF 15.8.4, paper Eq. 514) needs `0 < Re a` and `0 < Re b`
because it is proved by shifting a Mellin–Barnes contour. The interior Gauss functions
`G_j = ₂F₁(-γ-1-j, 1/2; 1; κ)` (supplement Eq. `eq:HG`, l. 239; step (iii) "follow
analogously", l. 161; the second-contact proof l. 296 and 331-341; paper l. 276) have a
negative first parameter. Route (AUDIT.md item 4: "analytic continuation in a"): with `b`
and the excess `ν = c - a - b` fixed, divide by `Γ(c)` (Mathlib's
`Complex.regularizedGaussHGFun`, jointly analytic in all parameters by TauCeti's
`analyticAt_uncurry_regularizedGaussHGFun`); both sides are entire in `a`
(`Complex.differentiable_one_div_Gamma`), they agree for `0 < Re a`, hence everywhere.

Numerical check (mpmath, 40 digits, `/tmp/claude-1000/pizlean/archC/chk4.py`): the regularized
identity holds to `1e-20` at `a ∈ {-2.3+0.4i, -3.7, 0.2, 1.1-2i}`, `ν ∈ {1.8, 2.3, 0.6+0.3i}`.
-/

set_option autoImplicit false

noncomputable section

open Complex Pizzetti.Limb

namespace Pizzetti.Cert

/-- Helper: the regular coefficient of `connReg` with `c = a + b + ν`. -/
private theorem regConn_connReg (a b ν y : ℂ) :
    connReg a b (a + b + ν) y =
      Gamma (a + b + ν) * Gamma ν / (Gamma (b + ν) * Gamma (a + ν)) *
        ordinaryHypergeometric a b (1 - ν) y := by
  unfold connReg connRegCoeff
  rw [show a + b + ν - a - b = ν by ring, show a + b + ν - a = b + ν by ring,
    show a + b + ν - b = a + ν by ring]

/-- Helper: the singular coefficient of `connSing` with `c = a + b + ν`. -/
private theorem regConn_connSing (a b ν y : ℂ) :
    connSing a b (a + b + ν) y =
      Gamma (a + b + ν) * Gamma (-ν) / (Gamma a * Gamma b) *
        ordinaryHypergeometric (b + ν) (a + ν) (1 + ν) y := by
  unfold connSing connSingCoeff
  rw [show a + b + ν - a - b = ν by ring, show a + b + ν - a = b + ν by ring,
    show a + b + ν - b = a + ν by ring]

/-- Helper: the connection formula in regularized form, multiplied by `Gamma (a + b + ν)`.
Only `Gamma (1 - ν) ≠ 0` and `Gamma (1 + ν) ≠ 0` are used (`ν ∉ ℤ`); the other Gamma values
enter only through inverses, which `ring` handles without nonvanishing. -/
private theorem regConn_key (a b ν y : ℂ) (hνint : ∀ k : ℤ, ν ≠ k) :
    Gamma (a + b + ν) * (Gamma ν * Gamma (1 - ν) * ((Gamma (b + ν))⁻¹ * (Gamma (a + ν))⁻¹) *
          regularizedGaussHGFun a b (1 - ν) y +
        y ^ ν * (Gamma (-ν) * Gamma (1 + ν) * ((Gamma a)⁻¹ * (Gamma b)⁻¹)) *
          regularizedGaussHGFun (b + ν) (a + ν) (1 + ν) y) =
      connReg a b (a + b + ν) y + y ^ ν * connSing a b (a + b + ν) y := by
  have hν1 : ∀ k : ℕ, 1 - ν ≠ -(k : ℂ) := by
    intro k h
    apply hνint ((k : ℤ) + 1)
    push_cast
    linear_combination -h
  have hν2 : ∀ k : ℕ, 1 + ν ≠ -(k : ℂ) := by
    intro k h
    apply hνint (-(k : ℤ) - 1)
    push_cast
    linear_combination h
  have hG1 : Gamma (1 - ν) ≠ 0 := Complex.Gamma_ne_zero hν1
  have hG2 : Gamma (1 + ν) ≠ 0 := Complex.Gamma_ne_zero hν2
  rw [regConn_connReg, regConn_connSing, ← ordinaryHypergeometric_div_Gamma_eq hν1,
    ← ordinaryHypergeometric_div_Gamma_eq hν2]
  have e1 : Gamma (1 - ν) * (Gamma (1 - ν))⁻¹ = 1 := mul_inv_cancel₀ hG1
  have e2 : Gamma (1 + ν) * (Gamma (1 + ν))⁻¹ = 1 := mul_inv_cancel₀ hG2
  linear_combination
    (Gamma (a + b + ν) * Gamma ν * (Gamma (b + ν))⁻¹ * (Gamma (a + ν))⁻¹ *
      ordinaryHypergeometric a b (1 - ν) y) * e1 +
    (Gamma (a + b + ν) * y ^ ν * Gamma (-ν) * (Gamma a)⁻¹ * (Gamma b)⁻¹ *
      ordinaryHypergeometric (b + ν) (a + ν) (1 + ν) y) * e2

/-- Regularized DLMF 15.8.4 for `0 < Re a` (from the existing connection formula).

Proof plan: put `c = a + b + ν`; `Re c > 0`, so `∀ k : ℕ, c ≠ -k`; also `1 - ν` and `1 + ν` are
not non-positive integers (`hνint`, `Re ν > 0`). Use `ordinaryHypergeometric_div_Gamma_eq`
(Mathlib `Complex`, `RegularizedHypergeometric.lean:491`) three times to rewrite
`₂F₁/Γ` as `regularizedGaussHGFun`. Apply `ordinaryHypergeometric_one_sub_eq_connection ha hb`
(with `c - a - b = ν` by `ring`), unfold `connReg connSing connRegCoeff connSingCoeff`,
`c - a = b + ν`, `c - b = a + ν`, divide by `Gamma c ≠ 0` (`Gamma_ne_zero_of_re_pos`), and
`field_simp; ring`. -/
theorem regGauss_one_sub_connection_of_re_pos {a b ν : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hν : 0 < ν.re) (hνint : ∀ k : ℤ, ν ≠ k) {y : ℂ} (hy : ‖y‖ < 1) (hy1 : ‖1 - y‖ < 1) :
    regularizedGaussHGFun a b (a + b + ν) (1 - y) =
      Gamma ν * Gamma (1 - ν) * ((Gamma (b + ν))⁻¹ * (Gamma (a + ν))⁻¹) *
          regularizedGaussHGFun a b (1 - ν) y +
        y ^ ν * (Gamma (-ν) * Gamma (1 + ν) * ((Gamma a)⁻¹ * (Gamma b)⁻¹)) *
          regularizedGaussHGFun (b + ν) (a + ν) (1 + ν) y := by
  have hcpos : 0 < (a + b + ν).re := by
    rw [Complex.add_re, Complex.add_re]
    linarith
  have hcA : ∀ k : ℕ, a + b + ν ≠ -(k : ℂ) := by
    intro k h
    have h' := congrArg Complex.re h
    simp at h'
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hΓc : Gamma (a + b + ν) ≠ 0 := Gamma_ne_zero_of_re_pos hcpos
  have hνpos' : 0 < (a + b + ν - a - b).re := by
    rw [show a + b + ν - a - b = ν by ring]
    exact hν
  have hνint' : ∀ k : ℤ, a + b + ν - a - b ≠ k := by
    rw [show a + b + ν - a - b = ν by ring]
    exact hνint
  have h := ordinaryHypergeometric_one_sub_eq_connection ha hb hνpos' hνint' hy hy1
  have hL := ordinaryHypergeometric_div_Gamma_eq (a := a) (b := b) (c := a + b + ν)
    (z := 1 - y) hcA
  have K := regConn_key a b ν y hνint
  rw [← hL, h, show a + b + ν - a - b = ν by ring, ← K]
  exact mul_div_cancel_left₀ _ hΓc

/-- Both sides of the regularized identity are entire functions of `a`.

Proof plan: `Differentiable.regularizedGaussHGFun` / `DifferentiableAt.regularizedGaussHGFun`
(TauCeti `RegularizedHypergeometric/Basic.lean:1049-1081`) with the constant last argument
(`‖1 - y‖ < 1`, resp. `‖y‖ < 1`) and parameters affine in `a` (`fun_prop`);
`Complex.differentiable_one_div_Gamma` composed with `a ↦ a + ν` and `a ↦ a`;
products and sums by `Differentiable.mul`, `.add`, `.const_mul`. -/
theorem differentiable_regGauss_connection_sides {b ν : ℂ} {y : ℂ} (hy : ‖y‖ < 1)
    (hy1 : ‖1 - y‖ < 1) :
    Differentiable ℂ (fun a : ℂ => regularizedGaussHGFun a b (a + b + ν) (1 - y)) ∧
      Differentiable ℂ (fun a : ℂ =>
        Gamma ν * Gamma (1 - ν) * ((Gamma (b + ν))⁻¹ * (Gamma (a + ν))⁻¹) *
            regularizedGaussHGFun a b (1 - ν) y +
          y ^ ν * (Gamma (-ν) * Gamma (1 + ν) * ((Gamma a)⁻¹ * (Gamma b)⁻¹)) *
            regularizedGaussHGFun (b + ν) (a + ν) (1 + ν) y) := by
  have hR1 : Differentiable ℂ (fun a : ℂ => regularizedGaussHGFun a b (1 - ν) y) :=
    Differentiable.regularizedGaussHGFun (fa := fun a => a) (fb := fun _ => b)
      (fc := fun _ => 1 - ν) (fz := fun _ => y) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (fun _ => hy)
  have hR2 : Differentiable ℂ (fun a : ℂ => regularizedGaussHGFun (b + ν) (a + ν) (1 + ν) y) :=
    Differentiable.regularizedGaussHGFun (fa := fun _ => b + ν) (fb := fun a => a + ν)
      (fc := fun _ => 1 + ν) (fz := fun _ => y) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (fun _ => hy)
  have hL : Differentiable ℂ (fun a : ℂ => regularizedGaussHGFun a b (a + b + ν) (1 - y)) :=
    Differentiable.regularizedGaussHGFun (fa := fun a => a) (fb := fun _ => b)
      (fc := fun a => a + b + ν) (fz := fun _ => 1 - y) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (fun _ => hy1)
  have hGa : Differentiable ℂ (fun a : ℂ => (Gamma a)⁻¹) := Complex.differentiable_one_div_Gamma
  have hGan : Differentiable ℂ (fun a : ℂ => (Gamma (a + ν))⁻¹) :=
    Complex.differentiable_one_div_Gamma.comp (f := fun a : ℂ => a + ν) (by fun_prop)
  have hA : Differentiable ℂ (fun a : ℂ => Gamma ν * Gamma (1 - ν) *
      ((Gamma (b + ν))⁻¹ * (Gamma (a + ν))⁻¹) * regularizedGaussHGFun a b (1 - ν) y) :=
    ((hGan.const_mul (Gamma (b + ν))⁻¹).const_mul (Gamma ν * Gamma (1 - ν))).mul hR1
  have hB : Differentiable ℂ (fun a : ℂ => y ^ ν *
      (Gamma (-ν) * Gamma (1 + ν) * ((Gamma a)⁻¹ * (Gamma b)⁻¹)) *
        regularizedGaussHGFun (b + ν) (a + ν) (1 + ν) y) :=
    (((hGa.mul_const (Gamma b)⁻¹).const_mul (Gamma (-ν) * Gamma (1 + ν))).const_mul
      (y ^ ν)).mul hR2
  exact ⟨hL, hA.add hB⟩

/-- **Regularized DLMF 15.8.4, every `a ∈ ℂ`** (`b`, `ν` fixed, `0 < Re b`, `0 < Re ν`,
`ν ∉ ℤ`, `y` in the lens).

Proof plan: identity theorem for entire functions:
`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` on `Set.univ` (`isPreconnected_univ`),
analyticity from `differentiable_regGauss_connection_sides` (`Differentiable.analyticAt`,
`DifferentiableOn.analyticOnNhd`), eventual equality at `a₀ = 1` on the open half-plane
`{a | 0 < a.re}` (`isOpen_lt continuous_const Complex.continuous_re`,
`Filter.eventually_of_mem`) from `regGauss_one_sub_connection_of_re_pos`. -/
theorem regGauss_one_sub_connection {a b ν : ℂ} (hb : 0 < b.re) (hν : 0 < ν.re)
    (hνint : ∀ k : ℤ, ν ≠ k) {y : ℂ} (hy : ‖y‖ < 1) (hy1 : ‖1 - y‖ < 1) :
    regularizedGaussHGFun a b (a + b + ν) (1 - y) =
      Gamma ν * Gamma (1 - ν) * ((Gamma (b + ν))⁻¹ * (Gamma (a + ν))⁻¹) *
          regularizedGaussHGFun a b (1 - ν) y +
        y ^ ν * (Gamma (-ν) * Gamma (1 + ν) * ((Gamma a)⁻¹ * (Gamma b)⁻¹)) *
          regularizedGaussHGFun (b + ν) (a + ν) (1 + ν) y := by
  obtain ⟨h1, h2⟩ := differentiable_regGauss_connection_sides (b := b) (ν := ν) hy hy1
  have hopen : IsOpen {a : ℂ | 0 < a.re} := isOpen_lt continuous_const Complex.continuous_re
  have h1mem : (1 : ℂ) ∈ {a : ℂ | 0 < a.re} := by simp
  have hfg : Filter.EventuallyEq (nhds (1 : ℂ))
      (fun a : ℂ => regularizedGaussHGFun a b (a + b + ν) (1 - y))
      (fun a : ℂ => Gamma ν * Gamma (1 - ν) * ((Gamma (b + ν))⁻¹ * (Gamma (a + ν))⁻¹) *
          regularizedGaussHGFun a b (1 - ν) y +
        y ^ ν * (Gamma (-ν) * Gamma (1 + ν) * ((Gamma a)⁻¹ * (Gamma b)⁻¹)) *
          regularizedGaussHGFun (b + ν) (a + ν) (1 + ν) y) := by
    filter_upwards [hopen.mem_nhds h1mem] with a ha
    exact regGauss_one_sub_connection_of_re_pos ha hb hν hνint hy hy1
  have hEq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z _ => h1.analyticAt z) (fun z _ => h2.analyticAt z) isPreconnected_univ
    (Set.mem_univ (1 : ℂ)) hfg
  exact hEq (Set.mem_univ a)

/-- **DLMF 15.8.4 without `0 < Re a`**, in exactly the form of
`Pizzetti.Limb.ordinaryHypergeometric_one_sub_eq_connection` (Mathlib/Lean junk values make the
Gamma quotients vanish at poles of `Γ(a)`, `Γ(c-b)`, as the code's `_gratio`). The only new
hypothesis is that `c` is not a non-positive integer (for `G_j`, `c = 1`).

Proof plan: put `ν = c - a - b`, so `c = a + b + ν` (`ring`). Multiply
`regGauss_one_sub_connection` by `Gamma c` and rewrite with
`ordinaryHypergeometric_div_Gamma_eq` for `(a, b, c)` (`hc`), `(a, b, 1 - ν)` and
`(c - a, c - b, 1 + ν)` (`1 ± ν` not in `-ℕ` from `hν`, `hνpos`); use
`Gamma ν * Gamma (1 - ν) * (Gamma (1 - ν))⁻¹ = Gamma ν` etc. (`Gamma_ne_zero` for the
non-integer arguments `1 - ν`, `1 + ν`), `b + ν = c - a`, `a + ν = c - b`,
`regularizedGaussHGFun_symm` is not needed (the order `(c-a, c-b)` matches). Unfold
`connReg connSing connRegCoeff connSingCoeff`, `div_eq_mul_inv`, `mul_inv`, `ring`. -/
theorem ordinaryHypergeometric_one_sub_eq_connection_general {a b c : ℂ} (hb : 0 < b.re)
    (hνpos : 0 < (c - a - b).re) (hν : ∀ k : ℤ, c - a - b ≠ k) (hc : ∀ k : ℕ, c ≠ -k) {y : ℂ}
    (hy : ‖y‖ < 1) (hy1 : ‖1 - y‖ < 1) :
    ordinaryHypergeometric a b c (1 - y) =
      connReg a b c y + y ^ (c - a - b) * connSing a b c y := by
  have key := regGauss_one_sub_connection (a := a) (b := b) (ν := c - a - b) hb hνpos hν hy hy1
  have e : a + b + (c - a - b) = c := by ring
  have K := regConn_key a b (c - a - b) y hν
  rw [e] at key K
  have hL := ordinaryHypergeometric_div_Gamma_eq (a := a) (b := b) (c := c) (z := 1 - y) hc
  rw [← hL, div_eq_iff (Complex.Gamma_ne_zero hc)] at key
  rw [key]
  linear_combination K

end Pizzetti.Cert
