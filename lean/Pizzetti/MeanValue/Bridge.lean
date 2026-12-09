import Pizzetti.Interior.Moments
import Pizzetti.Interior.Series
import Pizzetti.MeanValue.Regroup
import Pizzetti.MeanValue.Remainder
import Pizzetti.MeanValue.AbelBound

/-!
# Cross-track bridge: interior moments and series feed the mean-value track

Thin file connecting Track 1 (`Pizzetti.Interior`: `lem:moments`, `thm:series`) with Track 2
(`Pizzetti.MeanValue`: the regrouped series and the supplement's Props. 1 and 2).

* `momentFormula_of_interior` discharges the hypothesis `MomentFormula z p` from
  `Pizzetti.Interior.diskMoment_eq`.
* `seriesFormula_of_interior` discharges `SeriesFormula α z p` from
  `Pizzetti.Interior.hasSum_D_alpha`.
* The `_uncond` corollaries below carry no `MomentFormula` / `SeriesFormula` hypotheses.
-/

noncomputable section

open Real Finset

namespace Pizzetti.MeanValue

/-- Track 1 `lem:moments` in the form required by Track 2: `MomentFormula z p` for `0 < p`. -/
theorem momentFormula_of_interior {z p : ℝ} (hp : 0 < p) : MomentFormula z p :=
  fun m => Pizzetti.Interior.diskMoment_eq z hp m

/-- Track 1 `thm:series` in the form required by Track 2: `SeriesFormula α z p` for
`0 ≤ α`, `0 ≤ z`, `0 < p`, `z + p < 1`. -/
theorem seriesFormula_of_interior {α z p : ℝ} (hα : 0 ≤ α) (hz : 0 ≤ z) (hp : 0 < p)
    (h : z + p < 1) : SeriesFormula α z p :=
  Pizzetti.Interior.hasSum_D_alpha hα hz hp h

/-- The regrouped series `∑ₙ Tₙ` sums to `D_α`, with no Track 1 hypotheses left. -/
theorem D_alpha_hasSum_T_n {α z p : ℝ} (hα : 0 < α) (hz : 0 ≤ z) (hp : 0 < p)
    (hzp : z + p < 1) : HasSum (T_n α z p) (D_alpha α z p) :=
  hasSum_T_n_D_alpha hα hz hp hzp (momentFormula_of_interior hp)
    (seriesFormula_of_interior hα.le hz hp hzp)

/-- **Supplement Proposition 1**, two-sided bound on `S^P_N - D_α` for `0 < α < 2`, stated with
the iterated Laplacian. Track 2 (`SP_N_sub_D_alpha_bounds`) already has no Track 1 hypotheses;
this is the unconditional name used by downstream files. -/
theorem SP_N_sub_D_alpha_bounds_uncond {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {z p : ℝ} (hz : 0 ≤ z)
    (hp : 0 < p) (hzp : z + p < 1) (N : ℕ) :
    0 ≤ SP_N α z p N - D_alpha α z p ∧
      -((p ^ 2 / 4) ^ (N + 1) / (((N + 1).factorial : ℝ) * ((N + 2).factorial : ℝ)) *
          iterLaplacian2D (N + 1) (fun u => (1 - ‖u‖ ^ 2) ^ (α / 2)) ((max 0 (z - p) : ℝ) : ℂ))
        ≤ SP_N α z p N - D_alpha α z p ∧
      SP_N α z p N - D_alpha α z p ≤
        -((p ^ 2 / 4) ^ (N + 1) / (((N + 1).factorial : ℝ) * ((N + 2).factorial : ℝ)) *
          iterLaplacian2D (N + 1) (fun u => (1 - ‖u‖ ^ 2) ^ (α / 2)) ((z + p : ℝ) : ℂ)) :=
  SP_N_sub_D_alpha_bounds hα0 hα2 hz hp hzp N

/-- **Supplement Proposition 2** (Abel-type bound up to contact) for `α = 1`, with no Track 1
hypotheses: for `0 < p ≤ 1 - z`,
`0 ≤ S^P_N(z,p) - D(z,p) ≤ (p/(1-z))^{2N+2} [S^P_N(z,1-z) - D(z,1-z)]`. -/
theorem prop_abel_uncond {z p : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (hp : 0 < p) (hpz : p ≤ 1 - z)
    (N : ℕ) :
    0 ≤ SP_N 1 z p N - D_alpha 1 z p ∧
      SP_N 1 z p N - D_alpha 1 z p ≤
        (p / (1 - z)) ^ (2 * N + 2) * (SP_N 1 z (1 - z) N - D_alpha 1 z (1 - z)) :=
  prop_abel hz0 hz1 hp hpz
    (fun _ hq _ => momentFormula_of_interior hq)
    (fun _ hq hzq => seriesFormula_of_interior zero_le_one hz0 hq hzq) N

end Pizzetti.MeanValue

end
