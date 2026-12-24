import Pizzetti.Contact.Bridge

/-!
# Group C (Pizzetti audit 2026-12-24): shared definitions for the certified contact chain

Frozen, fully defined (no `sorry`). Every definition transcribes either the supplement
(`/astro/pizzetti/pizzetti/docs/proofs/supplement.tex`, Sect. S4, Theorem `thm:contact`,
Lemmas `lem:jrem`, `lem:geom`, `lem:sample`, `lem:maj`, `lem:cauchy`, lines 233-341) or the
proven-mode code `/astro/pizzetti/pizzetti/src/pizzetti/_proven.py` (Julia twin
`julia/src/proven.jl`) literally, over the reals. Floating-point rounding (the code's `SAFETY`
factor `1 + 1e-6`, `WPAD`, the `1e-9` integer test of `m`) is out of scope.

Audit items (see `/astro/pizzetti/lean_audit/AUDIT.md`):
* item 1: `codePhi` (`_proven.py:157` `_phi`, `proven.jl:118`), `psiComb`, `codePsiAbs`
  (`_proven.py:233` `_psi_abs`);
* item 4: the connection-formula coefficients of `𝓕_j = π G_j`,
  `G_j = ₂F₁(-γ-1-j, 1/2; 1; κ)` (`_lens.py:131` `_connection` with `fam = 1`, scaled by `π`,
  `_lens.py:176-181`): `GsplitA`, `GsplitB` (non-integer `ν = γ+3/2+j`) and `GnatA`,
  `GnatB`, `GnatC` (integer `ν = M`, DLMF 15.8.10);
* item 5: `gaussMajStop` (`_proven.py:117` `_gauss_maj`), `logMajStop` (`table_maj`, slot 3,
  `_proven.py:205-220`), the crude bounds of `_crude` (`_proven.py:270-326`), `elemMax`
  (`_proven.py:329-351` `elem_max`), `codeTail` (`_proven.py:452` `_tail`), `jboundLimb`,
  `jboundInt` (`_proven.py:368` `jbound`), and the real functions whose Taylor polynomials the
  code evaluates on each piece (`RfirstReal`, `PlimbTruncRt`, `secExtR`, `secExtPow`,
  `secIntR`, `secIntPow`, `PintSplitTruncR`).
* The code's `_lstar` (`_proven.py:464`) is `Pizzetti.Contact.Lstar` verbatim.
-/

set_option autoImplicit false

noncomputable section

open Finset Pizzetti Pizzetti.Contact

namespace Pizzetti.Cert

/-! ### Item 1: digamma combination and the code's bounds -/

/-- The code's `ψ_n` at real `x = n` (`_proven.py:60-61`, `_lens.py:150-151`):
`ψ = -ψ(x+1) - ψ(x+m+1) + ψ(a+x+m) + ψ(b+x+m)`, with `m` the code's `mi`. -/
def psiComb (x mi a b : ℝ) : ℝ :=
  -Real.digamma (x + 1) - Real.digamma (x + mi + 1) + Real.digamma (x + mi + a) +
    Real.digamma (x + mi + b)

/-- `_phi(n, mi, a, b)` (`_proven.py:157-162`, `proven.jl:118`):
`t1 = |mi+a-1|/(n+min(1,mi+a))`, `t2 = |b-1|/(n+mi+min(1,b))`,
`t3 = max(1/(n+1)+1/(n+mi+1), 1/(n+mi+a)+1/(n+mi+b))`, `Φ = t1+t2+t3`. -/
def codePhi (x mi a b : ℝ) : ℝ :=
  |mi + a - 1| / (x + min 1 (mi + a)) + |b - 1| / (x + mi + min 1 b) +
    max (1 / (x + 1) + 1 / (x + mi + 1)) (1 / (x + mi + a) + 1 / (x + mi + b))

/-- `_psi_abs(n, mi, a, b)` (`_proven.py:233-243`) in the branch `x3, x4 > 0`:
`max(|up|, |lo|)` with `up = -(ln x1 - 1/x1) - (ln x2 - 1/x2) + ln x3 + ln x4` and
`lo = -ln x1 - ln x2 + (ln x3 - 1/x3) + (ln x4 - 1/x4)`. -/
def codePsiAbs (x mi a b : ℝ) : ℝ :=
  max |-(Real.log (x + 1) - 1 / (x + 1)) - (Real.log (x + mi + 1) - 1 / (x + mi + 1)) +
        Real.log (x + mi + a) + Real.log (x + mi + b)|
      |-Real.log (x + 1) - Real.log (x + mi + 1) +
        (Real.log (x + mi + a) - 1 / (x + mi + a)) + (Real.log (x + mi + b) - 1 / (x + mi + b))|

/-! ### Item 5: the code's majorant sums (`_gauss_maj`, `table_maj`) -/

/-- Value returned by `_gauss_maj(t0, a, b, c, rho, n0, nfrom)` (`_proven.py:117-140`) when its
loop stops at index `nstop` (the first `n ≥ nmin` with `n+a, n+b, n+c > 0` and
`r̄(n) ρ < 0.999`): `∑_{nfrom ≤ n ≤ nstop} |t_n| ρ^n + |t_nstop| ρ^nstop q/(1-q)`,
`q = r̄(nstop) ρ`. Here `t` is the coefficient sequence (the code tracks `|t_n|`). -/
def gaussMajStop (t : ℕ → ℝ) (a b c ρ : ℝ) (nfrom nstop : ℕ) : ℝ :=
  ∑ n ∈ Icc nfrom nstop, |t n| * ρ ^ n +
    |t nstop| * ρ ^ nstop * (rbar a b c nstop * ρ) / (1 - rbar a b c nstop * ρ)

/-- Value returned by `table_maj(..., slot = 3)` in the logarithmic case (`_proven.py:198-221`)
when its loop stops at `nstop`: explicit terms `|Bl_n| ρ^n _psi_abs(n)` and the tail
`|Bl_nstop| ρ^nstop _phi(nstop+1) q/(1-q)`, `q = r̄(nstop; a+mi, b+mi, mi+1) ρ`.
`tl` is the coefficient sequence of `B_l` (the code's `tl`). -/
def logMajStop (tl : ℕ → ℝ) (mi a b ρ : ℝ) (nfrom nstop : ℕ) : ℝ :=
  ∑ n ∈ Icc nfrom nstop, |tl n| * ρ ^ n * codePsiAbs n mi a b +
    |tl nstop| * ρ ^ nstop * codePhi ((nstop : ℝ) + 1) mi a b *
      (rbar (a + mi) (b + mi) (mi + 1) nstop * ρ) / (1 - rbar (a + mi) (b + mi) (mi + 1) nstop * ρ)

/-! ### Item 5: crude bounds and circle maxima (`_crude`, `elem_max`) -/

/-- `_crude`, limb kinds (`_proven.py:273-293`): `dW = 4 p² kmax km1`. -/
def crudeLimbDW (p kmax km1 : ℝ) : ℝ := 4 * p * p * kmax * km1

/-- `_crude`, limb kinds: `zc = sqrt(1 + dW) + p (1 + 2 kmax)`. -/
def crudeLimbZ (p kmax km1 : ℝ) : ℝ :=
  Real.sqrt (1 + crudeLimbDW p kmax km1) + p * (1 + 2 * kmax)

/-- `_crude`, limb kinds: `xc = 4 p zc kmax`. -/
def crudeLimbX (p kmax km1 : ℝ) : ℝ := 4 * p * crudeLimbZ p kmax km1 * kmax

/-- `_crude`, limb kinds: `zlo = sqrt(1 - dW) - p (1 + 2 kmax)` (must be `> 0`). -/
def crudeLimbZlo (p kmax km1 : ℝ) : ℝ :=
  Real.sqrt (1 - crudeLimbDW p kmax km1) - p * (1 + 2 * kmax)

/-- `_crude`, interior kinds (`_proven.py:302`): `d = sqrt((cen-2p²)² + 4p²(1-p²))`. -/
def crudeIntD (p cen : ℝ) : ℝ :=
  Real.sqrt ((cen - 2 * p * p) ^ 2 + 4 * p * p * (1 - p * p))

/-- `_crude`, interior kinds (`_proven.py:309-312`): `remin`, the bracket of Eq. `eq:ReV` at
`u = clamp(-cc/(2r), -1, 1)`, `cc = cen - 2p²`. -/
def crudeIntRemin (p cen r : ℝ) : ℝ :=
  let cc := cen - 2 * p * p
  let u := min 1 (max (-1) (-cc / (2 * r)))
  cc * cc + 4 * p * p * (1 - p * p) - r * r + 2 * cc * r * u + 2 * r * r * u * u

/-- `_crude`, interior kinds (`_proven.py:315-317`):
`zc = (sqrt((d + r)²) + p (2 + kmax)) / kmin`, `kmax = cen + r`, `kmin = cen - r`. -/
def crudeIntZ (p cen r : ℝ) : ℝ :=
  (Real.sqrt ((crudeIntD p cen + r) ^ 2) + p * (2 + (cen + r))) / (cen - r)

/-- `_crude`, interior kinds: `xc = 4 p zc / kmin`. -/
def crudeIntX (p cen r : ℝ) : ℝ := 4 * p * crudeIntZ p cen r / (cen - r)

/-- `elem_max` (`_proven.py:349-351`): `zm + zc / d * h`, `h = π ρ / KS`, `d = ρ₂ - ρ`, where
`S` is the maximum over the samples and `C` the crude bound on `|u| ≤ ρ₂`. -/
def elemMax (S C ρ ρ₂ : ℝ) (K : ℕ) : ℝ := S + C / (ρ₂ - ρ) * (Real.pi * ρ / K)

/-- The `K` sample points `ρ e^{2πiℓ/K}` of `elem_max` (`_proven.py:342-344`). -/
def samplePt (ρ : ℝ) (K ℓ : ℕ) : ℂ :=
  (ρ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) / (K : ℂ))

/-! ### Item 5: tail bound and `j`-remainder (`_tail`, `jbound`) -/

/-- `_tail(coef, w, N, Mfar, rho)` (`_proven.py:452-461`):
`∑_{N < n ≤ NB} |f_n| w^n + M (w/ρ)^{NB+1} / (1 - w/ρ)` (Eq. `eq:cauchy`, `η' = 0`). -/
def codeTail (a : ℕ → ℝ) (w : ℝ) (N NB : ℕ) (M ρ : ℝ) : ℝ :=
  ∑ n ∈ Ioc N NB, |a n| * w ^ n + M * (w / ρ) ^ (NB + 1) / (1 - w / ρ)

/-- `jbound`, limb kinds 0, 1, 3 (`_proven.py:368-376, 383-385`): with `zl = z(shi)`,
`zh = z(slo)`, `xmax = 1 - (zl - p)²`, `Q = zh² - p²`:
`xmax^{γ+1} √min(shi,1) / (2(γ+1)) |Q| xmax^{J+1} B H_{J+1}(shi) / (1 - xmax)`
(`_hval` is `H_{J+1}`, by Gauss's sum at `shi = 1`). -/
def jboundLimb (γ p : ℝ) (J : ℕ) (slo shi : ℝ) : ℝ :=
  let zl := zLimbReal p shi
  let zh := zLimbReal p slo
  let xmax := 1 - (zl - p) ^ 2
  let Q := zh * zh - p * p
  xmax ^ (γ + 1) * Real.sqrt (min shi 1) / (2 * (γ + 1)) * |Q| * xmax ^ (J + 1) *
    Hreal γ (J + 1) (min shi 1) / (1 - xmax)

/-- `jbound`, interior kinds 2, 4 (`_proven.py:377-385`): `zl = z(slo)`,
`zh = z(shi)` (or `1 - p` if `shi ≥ 1`), `F = π`. -/
def jboundInt (γ p : ℝ) (J : ℕ) (slo shi : ℝ) : ℝ :=
  let zl := zIntReal p slo
  let zh := if shi < 1 then zIntReal p shi else 1 - p
  let xmax := 1 - (zl - p) ^ 2
  let Q := zh * zh - p * p
  xmax ^ (γ + 1) / (2 * (γ + 1)) * |Q| * xmax ^ (J + 1) * Real.pi / (1 - xmax)

/-! ### Item 5: real Taylor coefficients and the real functions of the pieces -/

/-- Real Taylor coefficient `f^{(n)}(0) / n!`. -/
def taylorR (f : ℝ → ℝ) (n : ℕ) : ℝ := iteratedDeriv n f 0 / (n.factorial : ℝ)

/-- `∑_{n ≤ N} a_n x^n` (the code's `_horner`). -/
def polyR (a : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ := ∑ n ∈ range (N + 1), a n * x ^ n

/-- Real evaluation `∑ a_n y^n` of a real power series. -/
def serEvalR (a : ℕ → ℝ) (y : ℝ) : ℝ := ∑' n, a n * y ^ n

/-- Real truncation `∑_{n ≤ n₀} a_n y^n`. -/
def serTruncR (a : ℕ → ℝ) (n₀ : ℕ) (y : ℝ) : ℝ := ∑ n ∈ range (n₀ + 1), a n * y ^ n

/-- `∑_{j ≤ J} c_j F_j` with `c_j = zetaCoeff z p j`. -/
def jSum (z p : ℝ) (J : ℕ) (F : ℕ → ℝ) : ℝ := ∑ j ∈ range (J + 1), zetaCoeff z p j * F j

/-- First-contact regular part `R(k) = -(4pz)^{γ+1}/(2(γ+1)) ∑_{j≤J} c_j H_j(k)`,
`z = z(k)` (supplement l. 325; code `_contact.pieces`, `RA`). -/
def RfirstReal (γ p : ℝ) (J : ℕ) (k : ℝ) : ℝ :=
  -((4 * p * zLimbReal p k) ^ (γ + 1)) / (2 * (γ + 1)) *
    jSum (zLimbReal p k) p J (fun j => Hreal γ j k)

/-- Real truncation `∑_{n ≤ n_t} H_{j,n} k^n` of `H_j` (code `coef_seq(..., nmax)`). -/
def HtruncR (γ : ℝ) (j nt : ℕ) (k : ℝ) : ℝ := ∑ n ∈ range (nt + 1), Hcoef γ j n * k ^ n

/-- Middle-`k` function `f̃(k)`: `P_{γ,J}` with `H_j` truncated after `n_t` terms
(`mid_coeffs`, kind 3, `_proven.py:480-503`; supplement l. 307). -/
def PlimbTruncRt (γ p : ℝ) (J nt : ℕ) (k : ℝ) : ℝ :=
  PiLimb γ (zLimbReal p k) p * jSum (zLimbReal p k) p J (fun j => HtruncR γ j nt k)

/-- Second contact outside, regular part `R(y) = Π ∑ c_j A_j(y)` at `k = 1 - y`
(supplement l. 331; code `_contact.pieces`, `Bp[0]`). -/
def secExtR (γ p : ℝ) (J : ℕ) (A : ℕ → ℕ → ℝ) (y : ℝ) : ℝ :=
  PiLimb γ (zLimbReal p (1 - y)) p * jSum (zLimbReal p (1 - y)) p J (fun j => serEvalR (A j) y)

/-- Second contact outside, `S_L` or `S_C`: `Π ∑ c_j y^j B_j(y)` at `k = 1 - y`. -/
def secExtPow (γ p : ℝ) (J : ℕ) (B : ℕ → ℕ → ℝ) (y : ℝ) : ℝ :=
  PiLimb γ (zLimbReal p (1 - y)) p *
    jSum (zLimbReal p (1 - y)) p J (fun j => y ^ j * serEvalR (B j) y)

/-- Second contact inside, regular part `R(y') = Π ∑ c_j A_j(y')` at `κ = 1 - y'`. -/
def secIntR (γ p : ℝ) (J : ℕ) (A : ℕ → ℕ → ℝ) (y : ℝ) : ℝ :=
  PiInt γ (zIntReal p (1 - y)) p * jSum (zIntReal p (1 - y)) p J (fun j => serEvalR (A j) y)

/-- Second contact inside, `S_L` or `S_C` at `κ = 1 - y'`. -/
def secIntPow (γ p : ℝ) (J : ℕ) (B : ℕ → ℕ → ℝ) (y : ℝ) : ℝ :=
  PiInt γ (zIntReal p (1 - y)) p *
    jSum (zIntReal p (1 - y)) p J (fun j => y ^ j * serEvalR (B j) y)

/-- Truncated connection form `Ã(y) + y^μ (B̃_l(y) ln y + B̃_c(y))` after `n_t` terms, real
`y > 0` (`_g_shift`, `_proven.py:507-530`). -/
def splitTruncR (a bl bc : ℕ → ℝ) (μ : ℝ) (nt : ℕ) (y : ℝ) : ℝ :=
  serTruncR a nt y + y ^ μ * (serTruncR bl nt y * Real.log y + serTruncR bc nt y)

/-- Middle-`κ` function `f̃(κ)`: `P_{γ,J}` with `π G_j(κ)` replaced by its truncated
connection form in `y = 1 - κ` (`mid_coeffs`, kind 4; supplement l. 309-315).
`A Bl Bc j` are the coefficient sequences of the splitting of `π G_j`. -/
def PintSplitTruncR (γ p : ℝ) (J nt : ℕ) (A Bl Bc : ℕ → ℕ → ℝ) (κ : ℝ) : ℝ :=
  PiInt γ (zIntReal p κ) p * jSum (zIntReal p κ) p J
    (fun j => splitTruncR (A j) (Bl j) (Bc j) (γ + 3 / 2 + (j : ℝ)) nt (1 - κ))

/-! ### Item 4: connection coefficients of `π G_j` (`_lens._connection`, `fam = 1`) -/

/-- Non-integer `ν = γ+3/2+j`: regular constant
`π Γ(c)Γ(ν)/(Γ(c-a)Γ(c-b)) = π Γ(ν) / (Γ(γ+2+j) Γ(1/2))` (`CA`, `_lens.py:140`, `c = 1`). -/
def GsplitK1 (γ : ℝ) (j : ℕ) : ℝ :=
  Real.pi * (Real.Gamma (γ + 3 / 2 + j) / (Real.Gamma (γ + 2 + j) * Real.Gamma (1 / 2)))

/-- Non-integer `ν`: singular constant `π Γ(c)Γ(-ν)/(Γ(a)Γ(b))`,
`a = -(γ+1+j)`, `b = 1/2` (`CB`, `_lens.py:141`; `0` when `Γ(a)` has a pole, as `_gratio`). -/
def GsplitK2 (γ : ℝ) (j : ℕ) : ℝ :=
  Real.pi * (Real.Gamma (-(γ + 3 / 2 + j)) / (Real.Gamma (-(γ + 1 + j)) * Real.Gamma (1 / 2)))

/-- Non-integer `ν`: coefficients `K₁ (a)_n (1/2)_n / ((1-ν)_n n!)` of `A_j`
(`_taylor(a, b, 1 - m, A)`). -/
def GsplitA (γ : ℝ) (j : ℕ) : ℕ → ℝ := fun n =>
  GsplitK1 γ j *
    ordinaryHypergeometricCoefficient (-(γ + 1 + j)) (1 / 2 : ℝ) (1 - (γ + 3 / 2 + j)) n

/-- Non-integer `ν`: coefficients `K₂ (γ+2+j)_n (1/2)_n / ((1+ν)_n n!)` of `B_{c,j}`
(`_taylor(c - a, c - b, 1 + m, Bc)`). -/
def GsplitB (γ : ℝ) (j : ℕ) : ℕ → ℝ := fun n =>
  GsplitK2 γ j *
    ordinaryHypergeometricCoefficient (γ + 2 + j) (1 / 2 : ℝ) (1 + (γ + 3 / 2 + j)) n

/-- Integer `ν = M` (`a = 1/2 - M`, `b = 1/2`, `c = 1`): the polynomial part of DLMF 15.8.10,
`π Γ(M)Γ(c)/(Γ(a+M)Γ(b+M)) × ∏ (i+a)(i+b)/((i+1)(i+1-M))` for `n < M`
(`_lens.py:146-151`), written in the closed form `π (a)_n (b)_n (M-n-1)! / n! (-1)^n /
(Γ(a+M) Γ(b+M))`. -/
def GnatA (M : ℕ) : ℕ → ℝ := fun n =>
  if n < M then
    Real.pi / (Real.Gamma (1 / 2) * Real.Gamma (1 / 2 + M)) *
      ((ascPochhammer ℝ n).eval (1 / 2 - (M : ℝ)) * (ascPochhammer ℝ n).eval (1 / 2) *
        (Nat.factorial (M - n - 1) : ℝ) / (Nat.factorial n : ℝ) * (-1) ^ n)
  else 0

/-- Integer `ν = M`: the logarithmic coefficients
`pre (a+M)_n (b+M)_n / (n! (M+1)_n)`, `pre = -(-1)^M π Γ(c)/(Γ(a)Γ(b) M!)`
(`_lens.py:152-160`), written as `-(-1)^M π / (Γ(1/2-M) Γ(1/2)) (1/2)_n (1/2+M)_n / (n! (n+M)!)`. -/
def GnatB (M : ℕ) : ℕ → ℝ := fun n =>
  -((-1) ^ M * Real.pi / (Real.Gamma (1 / 2 - (M : ℝ)) * Real.Gamma (1 / 2))) *
    ((ascPochhammer ℝ n).eval (1 / 2) * (ascPochhammer ℝ n).eval (1 / 2 + (M : ℝ)) /
      ((Nat.factorial n : ℝ) * (Nat.factorial (n + M) : ℝ)))

/-- Integer `ν = M`: `B_c` coefficients `B_{l,n} ψ_n` with the code's
`ψ_n = -ψ(n+1) - ψ(n+M+1) + ψ(a+n+M) + ψ(b+n+M)` (`_lens.py:156-159`). -/
def GnatC (M : ℕ) : ℕ → ℝ := fun n =>
  GnatB M n * psiComb n M (1 / 2 - (M : ℝ)) (1 / 2)

end Pizzetti.Cert
