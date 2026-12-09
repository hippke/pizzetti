import Pizzetti.Exact.LineIntegral
import Pizzetti.Limb.Bartky

/-!
# Cross-track bridge: the exact limb integral meets Bartky's form

Thin file connecting Track 3 (`Pizzetti.Exact`: the line-integral form of `P_α`) with the limb
track (`Pizzetti.Limb`: the one-dimensional limb integral `P1dLimb` and Bartky's half-line form).

* `P_alpha_eq_P1dLimb`: on the limb, `P_α` equals `Pizzetti.Limb.P1dLimb`.
* `P_alpha_eq_K_bartky`: unconditional paper Eq. (525) for `P_α` on the limb.
-/

noncomputable section

open Real

namespace Pizzetti

/-- On the limb (`1 - p < z < 1 + p`, `p < z`), the Exact-track line-integral form of `P_α`
coincides with the Limb-track one-dimensional integral `P1dLimb`. -/
theorem P_alpha_eq_P1dLimb {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hpz : p < z)
    (h1 : 1 - p < z) (h2 : z < 1 + p) :
    P_alpha α z p = Pizzetti.Limb.P1dLimb α z p := by
  rw [Pizzetti.Exact.P_alpha_eq_s_integral_limb hα hp hpz h1 h2]
  unfold Pizzetti.Limb.P1dLimb
  rw [one_div]
  rfl

/-- **Paper Eq. (525)**, unconditional: on the limb, `P_α` equals Bartky's half-line form
`-(2 √k x^{α/2+1} / (α + 2)) K(y; x)`. -/
theorem P_alpha_eq_K_bartky {α z p : ℝ} (hα : 0 < α) (hp : 0 < p) (hpz : p < z)
    (h1 : 1 - p < z) (h2 : z < 1 + p) :
    P_alpha α z p = -(2 * Real.sqrt (kVar z p) * (xVar z p) ^ (α / 2 + 1) / (α + 2)) *
      K_bartky α (p ^ 2 - z ^ 2) (yVar z p) (xVar z p) := by
  have hz : 0 < z := hp.trans hpz
  have hx : 0 < xVar z p := by
    unfold xVar
    have hzp : 0 < z - p := sub_pos.mpr hpz
    have hzp1 : 0 < 1 - (z - p) := by linarith
    nlinarith [mul_pos hzp hzp1]
  rw [P_alpha_eq_P1dLimb hα hp hpz h1 h2]
  exact Pizzetti.Limb.P1dLimb_eq_K_bartky (by linarith) hp hz h1 h2 hx

end Pizzetti

end
