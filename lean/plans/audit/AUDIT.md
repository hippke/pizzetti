# Audit of 2026-12-24: maths without Lean proofs (ranked list given to the user)

Usefulness = risk x load / cost. Numbers = the user's ranked list.

1. Code digamma bound Phi (`_proven.py:157` `_phi`, `proven.jl:118`):
   t1 = |mi+a-1|/(n+min(1,mi+a)); t2 = |b-1|/(n+mi+min(1,b));
   t3 = max(1/(n+1)+1/(n+mi+1), 1/(n+mi+a)+1/(n+mi+b)); Phi = t1+t2+t3.
   Lean has the weaker `PhiPsi` (Contact/Majorants.lean:517, `abs_psiCombo_le`) =
   (|A-1|+1)/min(A+n,1+n) + (|B-D|+1)/min(B+n,D+n). Prove the code's (tighter) bound, with the argument
   ranges the code uses (all digamma arguments >= 1/2?), via ln x - 1/x <= psi(x) <= ln x (check which digamma
   combination the code bounds, see `table_maj` callers). Also prove it is non-increasing in n (docstring claim).
2. Fit paper Eq. (marg) (Sect. 3.4, lines 318-406; code `_marginal.py:274-291, 589-682`): for F = A^T S^-1 A
   positive definite, int_C exp(-chi^2/2) dc = exp(-chi^2_min/2) (2 pi)^{3/2} |F|^{-1/2} P, P = Pr[Dc >= 0] under
   N(chat, F^-1); |det D| = 1; theta coordinates (f0,c1,c2): dc = 6 dtheta, -1/2 log|F| = -1/2 log|G| + log 6;
   basis design B = [1-6D0, 2D0-D1, 3D0-D2], f0 = kappa.c with kappa = (1/6,1/3,1/2) (lines 268-302).
3. Fit paper App. A (lines 1105-1120; also 321-327, 1036-1044, 862-865; code `marginal.py:1092-1096,
   1236-1243, 1617-1636`): Kipping (q1,q2) -> (u1,u2) Jacobian, triangle density 2 in the ratios,
   df0 d(ratios) = (f0/c2^3) d^3c, general w = f0/I(1)^K, evidence (2/Delta f0) int pi int w L, direct-integration
   constant 2(2 pi)^{3/2}; E[w] finite. Kish efficiency 1/(E_u[s^-3]E_u[s^3]) = 0.841 (s = r0/6 + r1/3 + 1/2 on the
   triangle 0<=r0<=r1<=1) is a numeric fact (optional).
4. Connection formula for the interior Gauss functions G_j = 2F1(-gamma-1-j, 1/2; 1; kappa) (first parameter
   negative): supplement step (iii) "follow analogously", second-contact proof (supplement lines ~161, 335-341);
   paper line 276. Lean: `Contact/Bridge.lean:386, :862` instantiate the split only for H_j; connection theorems
   (`Limb/Connection.lean:1056` DLMF 15.8.4, `:1588` DLMF 15.8.10) need Re a, Re b > 0. Used by the certified
   pieces C and MI (`thm_contact_secondInt`, `he` of `thm_contact_middleKappa`) and `_proven.py far_M` (427-441,
   fam=1 slots 1-3). Route: analytic continuation in a, or contiguity reduction.
5. Supplement Theorem 1 end to end: `thm_contact_*` (Contact/CertifiedPieces.lean:836-977) take as hypotheses the
   analytic function, its circle bound M (`hM`), Taylor coefficients (`hcoef`, `hsplit`), re-centring error (`he`).
   Compose the proved ingredients (branches A30-A33, sampling lemma, `norm_RfirstC_le`, `norm_split_le`,
   majorants) into "for p<1/2, gamma>0, disk satisfying Lemma 2: |P - Phat| <= E^(j)+E^(n)" with explicit E.
   Also the proven-mode code lemmas as Lean lemmas: `elem_max` (1024 samples on the circle + Cauchy derivative bound:
   arc gap pi rho/K, derivative <= M2/(rho2-rho)), `_crude` (analyticity conditions, Re sqrt W >= sqrt(1-dW)),
   `_gauss_maj`, `jbound`, `_tail`, `_lstar` (`_proven.py`).
6. Fit paper ray integral (App. D, Eq. ray, lines 1254-1276; `_marginal.py:393-577`): polar change of variables
   c' = f0 (1, v), Jacobian f0^2; triangle T with vertices (0,2),(1,1),(6/5,6/5); closed form
   int_0^inf x^2 exp(-(x-zeta)^2/2) dx = sqrt(2 pi)(1+zeta^2) Psi(zeta) + zeta exp(-zeta^2/2).
7. Code <-> Lean bridges: (a) code's B_M form `e^{M+1} sum G (lambda/2)^l (1-lambda)^{M+1-l}`, lambda=2z/(2z+p)
   (`_series.py:92`, `series.jl:141`) equals Lean's B_M; (b) the code's coefficient table (`_series.table`,
   `series.jl:44`, exact rationals) equals Lean's `Acoeff` (h = m-q, i = m-j); (c) Theorem 2 extended to
   exponents with alpha/2 >= M+1 (code accepts g >= 12 unguarded): bound holds while |beta_m| non-increasing for
   m >= M+1, i.e. g <= 2M+3 (state exactly what is true).
8. Elementary limb closed forms P0 (lens area) and P2, and p^2 D1 = lambda_d + 2/3 Theta(p-z) (transit Sect. 2.2,
   lines 177-188; supplement line 175; code `_exact.py:88 limb_terms`). Exact module needs alpha > 0.
9. Fit paper Jacobians: T14 reparametrisation (a/R)^2 = b^2 + ((1+p)^2 - b^2)/sin^2 x, x = pi T14/P, log-Jacobian
   log[Q pi cos x/(a sin^3 x P)] (lines 618-619; `_marginal.py:1081-1093`); strata beta = b/(1-p) (Jacobian 1-p),
   (ln lambda, v) with lambda = p^2(1+gamma) (Jacobian lambda ln(p_max/p0)), partition (lines 1209-1215;
   `marginal.py:361-421`).
10. Interior band: P_alpha = Phi Re K(lambda - i0) for p < z < 1-p (lambda = 1-k < 0) and the shifted-contour
    trapezoid rule with residues. `P_alpha_eq_K_bartky` (Limb/Bridge.lean:32) covers only 1-p<z<1+p;
    `K_chord_eq_of_neg` never linked to P_alpha. Code `_trap.py:257 blocked_band`, `trap.jl`. Should follow from
    `P_alpha_eq_s_integral_interior` with s = 1 - x cos^2 theta.
11. Fit paper Bernstein cone (Sect. 3.2, lines 227-257): I = sum c_k B_k on [0,1], (I >= 0 and I' >= 0) iff
    0 <= c0 <= c1 <= c2; endpoint criterion (lines 459-513; for the log law dI/dmu -> +-inf at mu=0, limit form);
    basis columns.
12. Green's line integral (transit Eq. ref) for z <= p (Lean `D_alpha_eq_rim_integral`, Exact/LineIntegral.lean:1345,
    needs p < z); code uses it as fallback for z <= p and as reference for p >= 0.3. Algebraic forms pick up
    +2 pi/(alpha+2) for z < p.
13. Importance sampling with a fixed proposal (fit Sect. 5; `_sampling.py`): unbiasedness of the raw-weight mean,
    deterministic mixture (balance heuristic) unbiasedness, stratum sums add, defensive component guarantees support.
14. Explicit trapezoid/Bartky constant C(H, alpha, p_max): Lean `bartky_trapezoid_error` (Limb/Bartky.lean:1208)
    only gives existence of C on compact x ranges [x1,x2], 0<x1, infinite sum. Code step sizes 0.2/0.17/0.14
    (`_trap.py:41-46`), TAIL, P_MAX=0.3.
15. Genz sequential-conditioning identity (fit App. D, Eq. genz, lines 1231-1252); nonlinear-law inner cone
    (ordered degree-N Bernstein coefficients => physical, nested in N via degree elevation; lines 518-532).
16. (not recommended) coefficient-generation algorithm; Kimura; GP; heuristics.

Also known: paper/code fine points in the audit reports (fit: Jacobian support a >= 1+p, F positive definite).
