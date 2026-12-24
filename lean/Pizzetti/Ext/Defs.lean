import Pizzetti.Defs
import Pizzetti.Limb.Bartky

/-!
# Group L (audit round 2026-12-24): shared definitions for the code bridges and extensions

Frozen definitions used by the package files `Pizzetti/Ext/*.lean`. Every code object is a
literal transcription of the cited code lines (Python `src/pizzetti/`, Julia `julia/src/`);
every paper object cites the paper (`/astro/papers/pizzetti_transit/paper.tex`) or
Mandel & Agol (2002, ApJ 580, L171; arXiv astro-ph/0210099, Sect. 2 and Sect. 4 / Table 1).

* Item 7 (interior series code): `codeComb`, `codeG`, `codeBeta`, `codeTable`, `codeHorner`,
  `codeBound` (`_series.py:28-116`, `series.jl:20-112`).
* Item 8 (elementary limb terms, Mandel–Agol): `kap0`, `kap1`, `maLambdaE`, `maEta1`,
  `maEta2`, `codeLex`, `codeEdx` (`_exact.py:88-115`), complete elliptic integrals `ellK`,
  `ellE`, `ellPi` (Gradshteyn–Ryzhik convention, modulus `k`), `maLambda2`, `maLambda6`.
* Item 10 (interior band rule, `_trap.py:257-318`): `codeWeight`, `codeBandTerm`,
  `codeBandSum`, `codeBandCorr`, `codeBandP`.
* Item 14 (limb rule, `_trap.py:118-172`): `codeCrossSum`, `codeCrossCorr`, `codeCrossP`,
  explicit constants `bartkyLineConst`, `bartkyTailConst`.

Floating-point guards that cannot fire in the stated parameter ranges are not transcribed
(they are listed in `SKELETON_REPORT_L.md`): `max(z, 1e-300)`, `max(z k, 1e-300)` in
`limb_terms`, the clamps inside `acos_acc` (Mathlib's `Real.arccos` clamps the same way),
and `max(kc2, 0)` in `blocked_cross` (transcribed, it is harmless).
-/

noncomputable section

open Real Finset

namespace Pizzetti.Ext

/-! ### Item 7: interior series code (`_series.py`, `series.jl`) -/

/-- `_comb(n, k)` (`_series.py:28-33`), `_binom` (`series.jl:20-26`):
`r = 1; for i in range(k): r = r * (n - i) / (i + 1)`. -/
def codeComb (n : ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ range k, (n - (i : ℝ)) / ((i : ℝ) + 1)

/-- `_G(m, l) = _comb(m, l) * _comb(l, l // 2) * 2.0 / (2 * m - l + 2)` (`_series.py:36-38`),
`_Gml` (`series.jl:28`). -/
def codeG (m l : ℕ) : ℝ :=
  codeComb m l * codeComb l (l / 2) * 2 / (2 * (m : ℝ) - (l : ℝ) + 2)

/-- `beta(g, m)` (`_series.py:41-47`), `series_beta` (`series.jl:31-37`):
`b = 1; for i in range(1, m + 1): b = b * (i - 1 - g) / i`. Here `g = α/2`. -/
def codeBeta (g : ℝ) (m : ℕ) : ℝ :=
  ∏ i ∈ Icc 1 m, ((i : ℝ) - 1 - g) / (i : ℝ)

/-- `table(g, MM)[j, q]` (`_series.py:50-65`), `series_table` (`series.jl:46-62`): the triple
loop `for m in 0..MM, for l in 0, 2, .., m, for i in 0..l/2:
A[m - i, q] += beta(g, m) * _G(m, l) * _comb(l/2, i) * (-1)^i` with `q = m - l/2`, written as a
sum of the contributions that land in the cell `(j, q)`. The guard `if bm == 0: continue`
skips only zero contributions and is omitted. -/
def codeTable (g : ℝ) (MM j q : ℕ) : ℝ :=
  ∑ m ∈ range (MM + 1), ∑ l ∈ (range (m + 1)).filter Even, ∑ i ∈ range (l / 2 + 1),
    if m - i = j ∧ m - l / 2 = q then
      codeBeta g m * codeG m l * codeComb ((l / 2 : ℕ) : ℝ) i * (-1 : ℝ) ^ i
    else 0

/-- Horner loop `s = 0; for i in range(n - 1, -1, -1): s = s * r + c[i]`
(`_series.py:102-104`). -/
def codeHorner (c : ℕ → ℝ) (r : ℝ) (n : ℕ) : ℝ :=
  ((List.range n).reverse).foldl (fun s i => s * r + c i) 0

/-- `_bound_g(z, p, g, MM, Gt)` with `Gt[i] = _G(MM + 1, 2 i)` (`_series.py:86-112`, called by
`bound`, `_series.py:115-124`). `w ** g` is the real power `Real.rpow`; `1e300` is the overflow
sentinel for `e ≥ 1`. Julia `series_bound` (`series.jl:83-100`) evaluates the same sum directly
(the `else` branch below). -/
def codeBound (g z p : ℝ) (MM : ℕ) : ℝ :=
  let m1 := MM + 1
  let bm := |codeBeta g m1|
  if bm = 0 then 0 else
  let w := 1 - z * z
  let e := (2 * z * p + p * p) / w
  if ¬ e < 1 then (10 : ℝ) ^ (300 : ℕ) else
  let lam := 2 * z / (2 * z + p)
  let h := lam / 2
  let q := 1 - lam
  let s := if 1 / 1000 < q then
      codeHorner (fun i => codeG m1 (2 * i)) ((h / q) ^ 2) (m1 / 2 + 1) * q ^ m1
    else ∑ i ∈ range (m1 / 2 + 1), codeG m1 (2 * i) * h ^ (2 * i) * q ^ (m1 - 2 * i)
  w ^ g * bm * e ^ m1 * s / (1 - e)

/-! ### Item 8: elementary limb terms and Mandel–Agol (2002) -/

/-- `κ₀ = arccos((p² + z² - 1)/(2 p z))` (Mandel & Agol 2002, Eq. 1; `_exact.py:106`). -/
def kap0 (z p : ℝ) : ℝ := Real.arccos ((p ^ 2 + z ^ 2 - 1) / (2 * p * z))

/-- `κ₁ = arccos((1 - p² + z²)/(2 z))` (Mandel & Agol 2002, Eq. 1; `_exact.py:104`). -/
def kap1 (z p : ℝ) : ℝ := Real.arccos ((1 - p ^ 2 + z ^ 2) / (2 * z))

/-- Mandel & Agol (2002) Eq. (1): `λ^e(p, z)`, the blocked fraction of a uniform source
(blocked area / π), with their case order. -/
def maLambdaE (z p : ℝ) : ℝ :=
  if 1 + p < z then 0
  else if |1 - p| < z then
    (p ^ 2 * kap0 z p + kap1 z p - Real.sqrt ((4 * z ^ 2 - (1 + z ^ 2 - p ^ 2) ^ 2) / 4)) / π
  else if z ≤ 1 - p then p ^ 2
  else 1

/-- Mandel & Agol (2002), Sect. 4: `η₂ = (p²/2)(p² + 2 z²)`. -/
def maEta2 (z p : ℝ) : ℝ := p ^ 2 / 2 * (p ^ 2 + 2 * z ^ 2)

/-- Mandel & Agol (2002), Sect. 4: `η₁ = (2π)⁻¹ [κ₁ + 2 η₂ κ₀ - ¼ (1 + 5p² + z²) √((1-a)(b-1))]`,
`a = (z - p)²`, `b = (z + p)²`. -/
def maEta1 (z p : ℝ) : ℝ :=
  (2 * π)⁻¹ * (kap1 z p + 2 * maEta2 z p * kap0 z p -
    (1 + 5 * p ^ 2 + z ^ 2) / 4 * Real.sqrt ((1 - (z - p) ^ 2) * ((z + p) ^ 2 - 1)))

/-- The four factors of `limb_terms` (`_exact.py:96-101`), product `f₁ f₂ f₃ f₄`. -/
def codeKiteSq (z p : ℝ) : ℝ :=
  ((z - 1) + p) * ((1 - z) + p) * ((1 - p) + z) * (1 + z + p)

/-- `lex` of `limb_terms(z, k)` with `k = p` (`_exact.py:88-115`):
`(k² κ₀ + κ₁ - ½ √max(f₁f₂f₃f₄, 0)) / π`. -/
def codeLex (z p : ℝ) : ℝ :=
  (p ^ 2 * kap0 z p + kap1 z p - 0.5 * Real.sqrt (max (codeKiteSq z p) 0)) * (1 / π)

/-- `edx` of `limb_terms(z, k)` with `k = p` (`_exact.py:114`):
`(2π)⁻¹ (κ₁ + k²(k² + 2z²) κ₀ - (1 + 5k² + z²)/4 · kite)`. -/
def codeEdx (z p : ℝ) : ℝ :=
  0.5 * (1 / π) * (kap1 z p + p ^ 2 * (p ^ 2 + 2 * z ^ 2) * kap0 z p -
    (1 + 5 * p ^ 2 + z ^ 2) / 4 * Real.sqrt (max (codeKiteSq z p) 0))

/-- Complete elliptic integral of the first kind, modulus `k`:
`K(k) = ∫_0^{π/2} dθ / √(1 - k² sin² θ)`. -/
def ellK (k : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(π / 2), 1 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)

/-- Complete elliptic integral of the second kind: `E(k) = ∫_0^{π/2} √(1 - k² sin² θ) dθ`. -/
def ellE (k : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(π / 2), Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)

/-- Complete elliptic integral of the third kind in the sign convention of Gradshteyn & Ryzhik
(used by Mandel & Agol 2002): `Π(n, k) = ∫_0^{π/2} dθ / ((1 - n sin² θ) √(1 - k² sin² θ))`. -/
def ellPi (n k : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(π / 2), 1 / ((1 - n * Real.sin θ ^ 2) * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))

/-- Mandel & Agol (2002), Sect. 4: `λ₂ = 2/(9π√(1-a)) [(1 - 5z² + p² + q²) K(k⁻¹)
+ (1 - a)(z² + 7p² - 4) E(k⁻¹) - 3 (q/a) Π((a - b)/a, k⁻¹)]` with `a = (z-p)²`, `b = (z+p)²`,
`q = p² - z²`, `k = √((1 - a)/(4 z p))` (Cases III and IX of their Table 1). -/
def maLambda2 (z p : ℝ) : ℝ :=
  let a := (z - p) ^ 2
  let b := (z + p) ^ 2
  let q := p ^ 2 - z ^ 2
  let k := Real.sqrt ((1 - a) / (4 * z * p))
  2 / (9 * π * Real.sqrt (1 - a)) *
    ((1 - 5 * z ^ 2 + p ^ 2 + q ^ 2) * ellK k⁻¹ + (1 - a) * (z ^ 2 + 7 * p ^ 2 - 4) * ellE k⁻¹ -
      3 * (q / a) * ellPi ((a - b) / a) k⁻¹)

/-- Mandel & Agol (2002), Sect. 4: `λ₆ = -(2/3)(1 - p²)^{3/2}` (Case X, `z = 0`). -/
def maLambda6 (p : ℝ) : ℝ := -(2 / 3) * (1 - p ^ 2) ^ ((3 : ℝ) / 2)

/-! ### Item 10: shifted-contour rule for the interior band (`_trap.py:183-318`) -/

/-- Trapezoid weights `w = full(n, h); w[0] = 0.5 h` (`_trap.py:66-67, 211-212`). -/
def codeWeight (h : ℝ) (n : ℕ) : ℝ := if n = 0 then h / 2 else h

/-- One complex node term of `blocked_band` without the weight, at the node `s`
(`_trap.py:224-231` weights `b^{-(g+2)} cosh s`, `_trap.py:276-298` `r`, `q`):
`b^{-(α/2+2)} cosh s · (r + c₀ q)`, `b = cosh² s`, `r = (1 + λ sinh² s)^{-1/2}` (principal),
`q = r b / (b - x)`; `λ = 1 - k`, `c₀ = p² - z²`. -/
def codeBandTerm (α c0 lam x : ℝ) (s : ℂ) : ℂ :=
  let b := Complex.cosh s ^ 2
  let r := (1 + (lam : ℂ) * Complex.sinh s ^ 2) ^ (-(1 / 2 : ℂ))
  b ^ (-((α : ℂ) / 2 + 2)) * Complex.cosh s * (r + c0 * (r * b / (b - x)))

/-- `s = Σ_n Re(W_n (r_n + c₀ q_n))` over the nodes `s_n = n h + i γ`, `n < N`
(`_trap.py:301-305`). -/
def codeBandSum (α c0 lam x γ h : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ range N, codeWeight h n *
    (codeBandTerm α c0 lam x (((n : ℝ) * h : ℝ) + (γ : ℂ) * Complex.I)).re

/-- Residue terms of `blocked_band` (`_trap.py:307-313`):
`½ A (e₁/(1-e₁) + e₂/(1-e₂))`, `A = π c₀ / √(om (1 - λ om))`, `om = (z - p)²`,
`e₁ = exp(-2π(a - γ)/h)`, `e₂ = exp(-2π(a + γ)/h)`, `a = arccos √x`. -/
def codeBandCorr (c0 lam x om γ h : ℝ) : ℝ :=
  let a := Real.arccos (Real.sqrt x)
  let e1 := Real.exp (-2 * π * (a - γ) / h)
  let e2 := Real.exp (-2 * π * (a + γ) / h)
  let A := π * c0 / Real.sqrt (om * (1 - lam * om))
  0.5 * A * (e1 / (1 - e1) + e2 / (1 - e2))

/-- `blocked_band` for one exponent `α = 2g` with coefficient `cs = 1` and `N` nodes
(`_trap.py:257-318`): `√kk · (cpre · x^{g+1} · s - cpole · corr)`, `cpre = cpole = -2/(α+2)`,
`x = (1 - z + p)(1 + z - p)`, `kk = x/(4zp)`, `λ = (z - 1 + p)(z + p + 1)/(4zp)`,
`c₀ = (p - z)(p + z)`, `om = (z - p)²`. -/
def codeBandP (α z p γ h : ℝ) (N : ℕ) : ℝ :=
  let x := ((1 - z) + p) * ((1 + z) - p)
  let q4 := 4 * z * p
  let kk := x / q4
  let lam := ((z - 1) + p) * (z + p + 1) / q4
  let c0 := (p - z) * (p + z)
  let om := (z - p) * (z - p)
  let cpre := -2 / (α + 2)
  Real.sqrt kk * (cpre * x ^ (α / 2 + 1) * codeBandSum α c0 lam x γ h N -
    cpre * codeBandCorr c0 lam x om γ h)

/-! ### Item 14: the limb rule `blocked_cross` (`_trap.py:118-172`) and explicit constants -/

/-- `s1 + c₀ s2 = Σ_{n<N} w_n cosh(s_n)^{-(α+3)} (r_n + c₀ q_n)` on the real nodes `s_n = n h`,
`r_n = (1 + kc2 sinh² s_n)^{-1/2}`, `q_n = r_n b_n/(b_n - x)`, `b_n = cosh² s_n`
(`_trap.py:139-152`; weights `_trap.py:72-78`). -/
def codeCrossSum (α c0 kc2 x h : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ range N, codeWeight h n * Real.cosh ((n : ℝ) * h) ^ (-(α + 3)) *
    (1 / Real.sqrt (1 + kc2 * Real.sinh ((n : ℝ) * h) ^ 2) +
      c0 * (1 / Real.sqrt (1 + kc2 * Real.sinh ((n : ℝ) * h) ^ 2) *
        Real.cosh ((n : ℝ) * h) ^ 2 / (Real.cosh ((n : ℝ) * h) ^ 2 - x)))

/-- Pole term of `blocked_cross` (`_trap.py:166-171`):
`π c₀ / √(om (1 - kc2 om)) · e/(1 - e)`, `e = exp(-2π arccos(√x)/h)`. -/
def codeCrossCorr (c0 kc2 x om h : ℝ) : ℝ :=
  let e := Real.exp (-2 * π * Real.arccos (Real.sqrt x) / h)
  π * c0 / Real.sqrt (om * (1 - kc2 * om)) * e / (1 - e)

/-- `blocked_cross` for one exponent `α = 2g`, coefficient `cs = 1`, `N` nodes
(`_trap.py:118-172`): `√kk · (cpre x^{g+1} (s1 + c₀ s2) - cpole · corr)`. -/
def codeCrossP (α z p h : ℝ) (N : ℕ) : ℝ :=
  let x := ((1 - z) + p) * ((1 + z) - p)
  let q4 := 4 * z * p
  let kk := x / q4
  let kc2 := max (((z - 1) + p) * (z + p + 1) / q4) 0
  let c0 := (p - z) * (p + z)
  let om := (z - p) * (z - p)
  let cpre := -2 / (α + 2)
  Real.sqrt kk * (cpre * x ^ (α / 2 + 1) * codeCrossSum α c0 kc2 x h N -
    cpre * codeCrossCorr c0 kc2 x om h)

/-- Explicit bound on `∫_ℝ ‖F(t ± i a')‖ dt` for the complex Bartky integrand on the lines
`Im β = ± a'` beyond the poles (`cos² a' < x₁ ≤ x`, `u ∈ [0,1]`, `|q| ≤ Q₀`):
`2^{α+4}/(α+3) · (cos a')^{-(α+4)} · (1 + Q₀ (2 + cos² a' / (x₁ - cos² a')))`. -/
def bartkyLineConst (α a' x₁ Q₀ : ℝ) : ℝ :=
  2 ^ (α + 4) / (α + 3) * Real.cos a' ^ (-(α + 4)) *
    (1 + Q₀ * (2 + Real.cos a' ^ 2 / (x₁ - Real.cos a' ^ 2)))

/-- Explicit bound on the neglected tail `h Σ_{n ≥ N} |f(n h)|` of the half-line rule:
`h (1 + Q₀/(1 - x₂)) 2^{α+3} e^{-(α+3) N h} / (1 - e^{-(α+3) h})`. -/
def bartkyTailConst (α x₂ Q₀ h : ℝ) (N : ℕ) : ℝ :=
  h * (1 + Q₀ / (1 - x₂)) * 2 ^ (α + 3) * Real.exp (-(α + 3) * N * h) /
    (1 - Real.exp (-(α + 3) * h))

end Pizzetti.Ext
