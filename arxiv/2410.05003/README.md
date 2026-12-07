# `$m$-Step Rational Extensions of the Trigonometric Darboux–Pöschl–Teller Potential Based on Para-Jacobi Polynomials`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2410.05003v2` (J. Math. Phys. 66 (2025) 102101) by Yves Grandati and Christiane Quesne.

## Formalization Notes

The notes below record five mathematical statement discrepancies encountered while formalizing
`arXiv:2410.05003v2` (*"$m$-step rational extensions of the trigonometric Darboux–Pöschl–Teller
potential based on para-Jacobi polynomials"*, Yves Grandati and Christiane Quesne,
J. Math. Phys. 66 (2025) 102101). None of these discrepancies affect the
qualitative spectral structure or parameter regularity intervals established by the authors; in
each case, both a concrete counterexample to the printed expression on the paper's intended domain
and the sharp amended identity are proved in `ErrataSeedPrefactors.lean` and `ErrataTwoStep.lean`.

---

### 1. Ground-State Trigonometric Prefactor in Eq. (3.5)

- **Compiled location**: Section III.A, Eq. (3.5).
- **Printed statement**:
  $$\psi_0(x; \alpha, \beta) = 2^{\alpha + \beta + 1} (\sin x)^{\alpha + 1/2} (\cos x)^{\beta + 1/2} = (1 - z)^{(\alpha + 1/2)/2} (1 + z)^{(\beta + 1/2)/2}, \qquad z = \cos 2x.$$
- **Discrepancy and repair**: Since $1 - \cos 2x = 2 \sin^2 x$ and $1 + \cos 2x = 2 \cos^2 x$ on
  $(0, \pi/2)$, raising to $((\alpha + 1/2)/2, (\beta + 1/2)/2)$ yields the exponent
  $(\alpha + 1/2)/2 + (\beta + 1/2)/2 = (\alpha + \beta + 1)/2$ on $2$ rather than
  $\alpha + \beta + 1$:
  $$\psi_0(x; \alpha, \beta) = 2^{(\alpha + \beta + 1)/2} (\sin x)^{\alpha + 1/2} (\cos x)^{\beta + 1/2}.$$
  At $(\alpha, \beta, x) = (1, 1, \pi/4)$ (satisfying $\alpha, \beta > 1/2$ and $x \in (0, \pi/2)$),
  $z = \cos(\pi/2) = 0$ gives $(1 - z)^{3/4}(1 + z)^{3/4} = 1$, whereas the printed trigonometric
  prefactor $2^3 (\sin \frac{\pi}{4})^{3/2} (\cos \frac{\pi}{4})^{3/2}$ evaluates to
  $2\sqrt{2} \neq 1$.
- **Lean declarations**: `erratum1_ground_norm_counterexample` and `erratum1_ground_norm_repaired`
  in [`ErrataSeedPrefactors.lean`](Papers/arxiv_2410_05003/ErrataSeedPrefactors.lean) (and `tdptGround_eq_sin_cos` in
  [`Basic.lean`](Papers/arxiv_2410_05003/Basic.lean)).

---

### 2. Parameter Swap $(N, M) \mapsto (M, N)$ at the Right Endpoint $z = +1$ in Eqs. (3.23), (5.10), (5.12), (6.16), (6.20), and (6.21)

- **Compiled locations**:
  - Section III.B, Eq. (3.23);
  - Section V.A, Eqs. (5.10) and (5.12);
  - Section VI.A, Eqs. (6.16), (6.20), and (6.21).
- **Printed statements**: Eq. (3.23) writes $p_n^{(-N,-M)}(1; \lambda) = b_n^{(N,M)} g_n^{(N,M)}(\lambda)$,
  and the downstream right-endpoint Wronskian evaluations write $b_{n_j}^{(N,M)}$ in Eqs. (5.10),
  (5.12), and (6.21) and $(M - 1)_{\underline{k}}$ in Eqs. (6.16), (6.20), and (6.21).
- **Discrepancy and repair**: Evaluating the parity reflection Eq. (3.20)
  $p_n^{(-N,-M)}(-z; \lambda) = (-1)^n p_n^{(-M,-N)}(z; g_n^{(N,M)}(\lambda))$ at $z = -1$ and
  applying Eq. (3.16) $p_n^{(-M,-N)}(-1; \mu) = (-1)^n \mu\, b_n^{(M,N)}$ swaps $(N, M)$ to
  $(M, N)$ in the positive boundary constant $b_n$ (which leaves all sign and regularity intervals
  unchanged when $N \neq M$, and coincides numerically when $N = M$):
  $$p_n^{(-N,-M)}(1; \lambda) = b_n^{(M,N)} g_n^{(N,M)}(\lambda).$$
  Consequently, Eqs. (5.10) and (5.12) carry $b_{n_1}^{(M,N)} b_{n_2}^{(M,N)} / (8(N - 1))$, and
  Eqs. (6.16), (6.20), and (6.21) carry $b_{n_1}^{(M,N)} \cdots b_{n_m}^{(M,N)}$ together with
  falling-factorial denominators $\prod_{k=1}^{m-1} (2^k (N - 1)_{\underline{k}})$ rather than
  $(M - 1)_{\underline{k}}$. At $(N, M, n, \lambda) = (4, 3, 4, 0)$, $p_4^{(-4,-3)}(1; 0) = -48$,
  whereas $b_4^{(4,3)} g_4^{(4,3)}(0) = -16$; at $(N, M, n_1, n_2, \lambda_1, \lambda_2) = (4, 3, 5, 4, 0, 0)$,
  $W(p_5^{(-4,-3)}, p_4^{(-4,-3)})(1) = -768$, whereas printed Eq. (5.12) gives $-512/3$ and printed
  Eq. (6.21) gives $-256$.
- **Lean declarations**: `erratum2a_eval_one_counterexample`, `erratum2a_eval_one_repaired`,
  `erratum2b_twoStep_wronskian_one_counterexample`, `erratum2b_twoStep_wronskian_one_repaired`,
  `erratum2c_multiStep_wronskian_one_counterexample`, and `erratum2c_multiStep_wronskian_one_repaired`
  in [`ErrataSeedPrefactors.lean`](Papers/arxiv_2410_05003/ErrataSeedPrefactors.lean) (and `Polynomial.eval_one_paraJacobiPoly`,
  `twoStep_polyWronskian_eval_one`, `det_multiStepRMatrix_one`).

---

### 3. Open- vs. Closed-Interval Nodelessness in Section IV and Omitted $dz/dx = -2\sin 2x$ Gauge Prefactors in Eqs. (4.6), (6.37), (6.39), and (6.41)

- **Compiled locations**:
  - Section IV prose & Eq. (4.1);
  - Section IV, Eq. (4.6);
  - Section VI.B, Eqs. (6.37), (6.39), and (6.41).
- **Discrepancy and repair**:
  1. **Endpoint roots vs. open-interval nodelessness**: Section IV states that for
     $\max(N, M) \le n < N + M$, $\psi_{-n-1}(x; N, M; \lambda)$ has no node on the open interval
     $x \in (0, \pi/2)$ ($z \in (-1, 1)$) if and only if the strict parameter inequalities (4.1)
     hold. Because (4.1) expresses $p_n^{(-N,-M)}(-1; \lambda)\, p_n^{(-N,-M)}(1; \lambda) > 0$, it
     is equivalent to nonvanishing on the **closed** interval $z \in [-1, 1]$ (which is the physical
     condition preventing boundary-exponent shifts at $x \in \{0, \pi/2\}$). At the boundary values
     $\lambda = 0$ or $\lambda = (-1)^{n-N} \lambda_n^{(N,M)}$, $p_n^{(-N,-M)}(z; \lambda)$ vanishes
     at an endpoint $z = \pm 1$ while remaining strictly nonzero on $(-1, 1)$: for example, at
     $(N, M, n, \lambda) = (2, 2, 2, 0)$, $p_2^{(-2,-2)}(z; 0) = (z + 1)^2 > 0$ on $(-1, 1)$ while
     Eq. (4.1) fails. Open-interval nodelessness on $(0, \pi/2)$ is equivalent to
     $p_n^{(-N,-M)}(-1; \lambda)\, p_n^{(-N,-M)}(1; \lambda) \ge 0$, and coincides with Eq. (4.1)
     once endpoint zeros at $z = \pm 1$ are excluded (and analogously for $m \ge 2$).
  2. **Coordinate-derivative prefactors**: Under $z = \cos 2x$, $dz/dx = -2\sin 2x$ satisfies
     $\psi_{-1}(x; N, M)\sin 2x = \psi_{-1}(x; N - 1, M - 1)$, leaving a numerical factor of $-2$
     per step that was absorbed into $\propto$ in the derivation of Eq. (4.6) and omitted when writing `=` in Eq. (4.6)
     and Eqs. (6.37), (6.39), and (6.41). Keeping exact Darboux–Crum Wronskian definitions, Eq. (4.6)
     carries the prefactor $-2$, Eqs. (6.37) and (6.39) carry $(-2)^m$, and Eq. (6.41) carries
     $(-2)^{-(m-1)}$ (checked at $x = \pi/4$ for $(N, M, n, k, \lambda) = (2, 2, 2, 1, 1)$,
     $(3, 3, 4, 0, -1/2)$, $(3, 3, 4, 1, -1)$, and at $m = 2,\; N = M = 3,\; (n_1, n_2) = (4, 3),\;
     (\lambda_1, \lambda_2) = (-1, 1)$ where excited state $k = 0$ equals $-40 \neq -10$ and added
     state $\psi_{-5}^{(-5,-4)}$ equals $1/54 \neq -1/27$).
- **Lean declarations**: `erratum3a_oneStep_excited_counterexample`,
  `erratum3a_oneStep_excited_repaired`, `erratum3b_multiStep_prefactors`,
  `erratum3b_twoStep_wave_counterexample`, `erratum3c_open_vs_closed_nodelessness`, and
  `erratum3c_open_vs_closed_nodelessness_repaired` in
  [`ErrataSeedPrefactors.lean`](Papers/arxiv_2410_05003/ErrataSeedPrefactors.lean) (and `oneStep_paraJacobi_ne_zero_Icc_iff`,
  `oneStep_seed_ne_zero_Ioo_iff`, `oneStepExcitedWave_eq`, `twoStep_nodeless_Ioo_boundary_counterexample`,
  `multiStepExcitedWave_eq`, `multiStepAddedWave_eq`).

---

### 4. Cofactor Sign on $U_{n_1 n_2}^{(-N,-M)}$ in $Q_k^{(n_1,n_2)}$ (Eq. (5.28))

- **Compiled location**: Section V.B, Eq. (5.28).
- **Printed statement**:
  $$Q_k^{(n_1,n_2)}(z; N, M; \lambda_1, \lambda_2) = 4(k + 1)(k + 2) T_{n_1 n_2}^{(-N,-M)} P_{k+2}^{(N-2,M-2)}(z) - 2(k + 1) U_{n_1 n_2}^{(-N,-M)} (1 - z^2) P_{k+1}^{(N-1,M-1)}(z) + V_{n_1 n_2}^{(-N,-M)} (1 - z^2)^2 P_k^{(N,M)}(z).$$
- **Discrepancy and repair**: Expanding the $3 \times 3$ polynomial Wronskian determinant (matching
  Eq. (6.38) for general $m$ at $m = 2$) along its third column gives the $(2, 3)$ cofactor sign
  $(-1)^{1+2} = -1$ multiplied by the first Jacobi derivative factor $-2(k + 1)$ from Eq. (4.5) and
  the minor $p_{n_1} \ddot{p}_{n_2} - \ddot{p}_{n_1} p_{n_2} = U_{n_1 n_2}^{(-N,-M)}$ from Eq.
  (5.32), yielding $(-1) \cdot (-2(k + 1)) = +2(k + 1)$ rather than $-2(k + 1)$:
  $$Q_k^{(n_1,n_2)}(z; N, M; \lambda_1, \lambda_2) = 4(k + 1)(k + 2) T_{n_1 n_2}^{(-N,-M)} P_{k+2}^{(N-2,M-2)}(z) + 2(k + 1) U_{n_1 n_2}^{(-N,-M)} (1 - z^2) P_{k+1}^{(N-1,M-1)}(z) + V_{n_1 n_2}^{(-N,-M)} (1 - z^2)^2 P_k^{(N,M)}(z).$$
  At the regular confining parameters $(N, M, n_1, n_2, \lambda_1, \lambda_2, k) = (3, 3, 4, 3, -1, 1, 0)$,
  the printed polynomial differs from the exact Wronskian polynomial at $z = 1/5$
  ($28462592 / 390625 \neq 29310464 / 390625$) and fails weighted $L^2((-1, 1), \mu_{4,3})$
  orthogonality (Eq. (5.34)) against $Q_{-5}^{(4,3)}(z) = p_3^{(-3,-3)}(z; 1)$, having strictly
  positive inner-product integral $\ge 35 / 256 > 0$ whereas the repaired polynomial $Q_0^{(4,3)}$
  has exact inner-product integral $0$.
- **Lean declarations**: `printedTwoStepPolyQ`, `twoStepPolyQ_nat_sub_printedTwoStepPolyQ`,
  `erratum4_cofactor_sign_repaired`, and `erratum4_cofactor_sign_counterexample` in
  [`ErrataTwoStep.lean`](Papers/arxiv_2410_05003/ErrataTwoStep.lean) (and `twoStepPolyQ` in [`TwoStep.lean`](Papers/arxiv_2410_05003/TwoStep.lean)).

---

### 5. Constant Energy Offset $-17$ vs. $-49$ in the Explicit Potential $V^{(-5,-4)}$ (Eq. (5.41))

- **Compiled location**: Section V.C, Eq. (5.41).
- **Printed statement**:
  $$V^{(-5,-4)}(x; 3, 3; \lambda_1, \lambda_2) = \frac{3}{1 - z^2} - 17 + 32(1 - z^2)\left(\frac{A(z; \lambda_1, \lambda_2)}{\Omega(z; \lambda_1, \lambda_2)}\right)^2 - 16\frac{B(z; \lambda_1, \lambda_2)}{\Omega(z; \lambda_1, \lambda_2)}.$$
- **Discrepancy and repair**: Substituting Eq. (5.38), namely $V(x; 1, 1) = \frac{3}{1 - z^2} - 9$
  and $E_{-2}(3, 3) = -40$, into Eq. (5.37) yields the constant term $-9 + (-40) = -49$ rather than
  $-17$ (a uniform shift of $-32$ across $(0, \pi/2)$):
  $$V^{(-5,-4)}(x; 3, 3; \lambda_1, \lambda_2) = \frac{3}{1 - z^2} - 49 + 32(1 - z^2)\left(\frac{A(z; \lambda_1, \lambda_2)}{\Omega(z; \lambda_1, \lambda_2)}\right)^2 - 16\frac{B(z; \lambda_1, \lambda_2)}{\Omega(z; \lambda_1, \lambda_2)}.$$
  At $(\lambda_1, \lambda_2, x) = (-1, 1, \pi/4)$ inside the regularity strip $(-2, 0) \times (0, 3)$
  ($z = 0$, $\Omega(0; -1, 1) = -9$, $A(0; -1, 1) = 1$, $B(0; -1, 1) = 9$), the exact Crum potential
  evaluates to $-2398 / 81$, whereas the printed Eq. (5.41) expression evaluates to $194 / 81$.
- **Lean declarations**: `printedExamplePotential54`, `erratum5_potential_offset_repaired`, and
  `erratum5_potential_offset_counterexample` in [`ErrataTwoStep.lean`](Papers/arxiv_2410_05003/ErrataTwoStep.lean) (and
  `examplePotential54_eq_crum` in [`ExplicitExample.lean`](Papers/arxiv_2410_05003/ExplicitExample.lean)).

## Source & Attribution

- **Title**: *$m$-step rational extensions of the trigonometric Darboux-Pöschl-Teller potential based on para-Jacobi polynomials*
- **Author(s)**: Yves Grandati, Christiane Quesne
- **Copyright**: Copyright © 2025 Yves Grandati, Christiane Quesne (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.05003 (`arXiv:2410.05003`, version `arXiv:2410.05003v2`); J. Math. Phys. 66 (2025) 102101
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, regularity characterizations, rational potential extensions,
eigenfunction formulas, exceptional para-Jacobi polynomial families, weighted $L^2((-1, 1), \mu)$
orthogonality theorems, explicit Section V.C constructions, and formalization notes counterexamples and repairs
in Sections II–VI of `arXiv:2410.05003v2` (J. Math. Phys. 66 (2025) 102101)
are formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with **zero megatheorems** and **zero conditional or unproven hypotheses**.

Figures 1–3 in Section V.C are illustrative numerical
plots of the two-step extended potential $V^{(-5,-4)}(x; 3, 3; \lambda_1, \lambda_2)$ over
$z \in (-1, 1)$; the exact analytic expression for $V^{(-5,-4)}$, its regularity strip
$-2 < \lambda_1 < 0,\; 0 < \lambda_2 < 3$, its continuity on $(0, \pi/2)$, and a concrete spectral
witness at $(\lambda_1, \lambda_2) = (-1, 1)$ are proved in `ExplicitExample.lean`. Five minor
prefactor, boundary-index, cofactor-sign, and constant-offset discrepancies identified in the
compiled source Equations (3.5), (3.23)/(5.10)/(5.12)/(6.16)/(6.20)/(6.21), (4.1)/(4.6)/(6.39)/(6.41),
(5.28), and (5.41) are documented with machine-checked counterexamples and sharp repaired
statements in `## Formalization Notes`.

## Mathematical Summary

For positive integer parameters $\alpha = N$ and $\beta = M$ and spectral indices
$\max(N, M) \le n_m < \cdots < n_1 < N + M$, the trigonometric Darboux–Pöschl–Teller (TDPT)
Schrödinger equation on $(0, \pi/2)$ admits seed solutions
$\psi_{-n_j-1}(x; N, M; \lambda_j) = \psi_{-1}(x; N, M)\, p_{n_j}^{(-N,-M)}(\cos 2x; \lambda_j)$
built from Calogero–Yi–Szegő para-Jacobi polynomials depending on continuous real deformation
parameters $\lambda_1, \ldots, \lambda_m$. Applying an $m$-step Darboux–Crum chain produces
isospectral state-adding rational extensions $V^{(N_m)}(x; N, M; \lambda_1, \ldots, \lambda_m)$
adding $m$ bound states at energies $E_{-n_1-1}(N, M), \ldots, E_{-n_m-1}(N, M)$ below the ground
state $E_0(N, M) = 0$, together with exceptional para-Jacobi polynomial families
$Q_k^{(n_1,\ldots,n_m)}(z; N, M; \lambda_1, \ldots, \lambda_m)$ orthogonal in
$L^2((-1, 1), (1 - z)^{N-m}(1 + z)^{M-m} / (\det \mathbf{R}(z))^2\, dz)$.

## Module Map

### Shared Orthogonal-Polynomial Background

- [`PaperLib/Analysis/OrthogonalPolynomials/ParaJacobi.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/OrthogonalPolynomials/ParaJacobi.lean) (`namespace Polynomial`):
  general theory of Calogero–Yi–Szegő para-Jacobi polynomials $p_n^{(-N,-M)}(z; \lambda)$ (Section
  III.B, Eqs. (3.13)–(3.26)), including $\Theta_{n,1}^{(-N,-M)}$ and $\Theta_{n,2}^{(-N,-M)}$,
  monicity and exact degree $n$, hypergeometric differential equation `paraJacobiPoly_ode`,
  derivative and iterated-derivative shift rules (`derivative_paraJacobiPoly`,
  `iterate_derivative_paraJacobiPoly`), parity reflection `paraJacobiPoly_comp_neg_X`, endpoint
  evaluations at $z = \pm 1$ (`eval_neg_one_paraJacobiPoly`, `eval_one_paraJacobiPoly`), and
  parameter recurrences (`paraJacobiCritParam_sub`, `paraJacobiBoundaryConst_sub`,
  `paraJacobiBoundaryConst_swap`).

### Paper Formalization (`namespace Papers.arxiv_2410_05003`)

- [`Papers/arxiv-2410.05003.lean`](Papers/arxiv_2410_05003/): top-level umbrella module exporting
  all paper modules.
- [`Basic.lean`](Papers/arxiv_2410_05003/Basic.lean): Sections II–III baseline TDPT potential `tdptPotential`, ground state
  `tdptGround`, physical eigenstates `tdptWave`, para-Jacobi seeds `tdptParaJacobiWave`, shape
  invariance `darbouxPotential_tdptNegOne`, Wronskian gauge reduction
  `analyticWronskian_tdptNegOne_mul_comp_cos2`, and the $m$-step Crum potential identity
  `crumPotential_tdptNegOne_mul`.
- [`SpectralTools.lean`](Papers/arxiv_2410_05003/SpectralTools.lean): Sturm disconjugacy and simple-root nodelessness on
  $[-1, 1]$, the iterated Jacobi derivative identity `jacobiPoly_mul_pow_iteratedDeriv` (Eqs. (4.5)
  & (6.36)), polynomial Wronskians and Vandermonde degree/leading-coefficient formulas, and
  general weighted $L^2((-1, 1), \mu)$ orthogonality and strict norm positivity.
- [`OneStep.lean`](Papers/arxiv_2410_05003/OneStep.lean): Section IV (Eqs. (4.1)–(4.9)) one-step regularity equivalences,
  extended potential `oneStepPotential_eq`, eigenstates `oneStepGroundWave_eq` and
  `oneStepExcitedWave_eq`, exceptional polynomials `oneStepPolyQ`, and $L^2((-1, 1), \mu_n)$
  orthogonality `oneStep_l2_orthogonality`.
- [`TwoStep.lean`](Papers/arxiv_2410_05003/TwoStep.lean): Section V.A–B (Eqs. (5.1)–(5.34)) two-step boundary Wronskians at
  $z = \pm 1$, 8-branch parameter regularity equivalence `twoStep_polyWronskian_ne_zero_Icc_iff`,
  extended potential `twoStepPotential_eq`, added and excited eigenstates `twoStep_schrodingerOp`,
  exceptional polynomials `twoStepPolyQ`, and $L^2$ orthogonality `twoStep_l2_orthogonality`.
- [`ExplicitExample.lean`](Papers/arxiv_2410_05003/ExplicitExample.lean): Section V.C (Eqs. (5.35)–(5.43)) explicit
  $N = M = 3,\; (n_1, n_2) = (4, 3)$ rational potential $V^{(-5,-4)}$, auxiliary polynomials
  $\Omega, A, B$, regularity strip $-2 < \lambda_1 < 0,\; 0 < \lambda_2 < 3$, and joint spectral
  witness `example_full_spectral_witness` at $(\lambda_1, \lambda_2) = (-1, 1)$.
- [`MultiStep.lean`](Papers/arxiv_2410_05003/MultiStep.lean): Section VI.A–B (Eqs. (6.1)–(6.33)) parameter-free seed ODE
  basis `tdptParaJacobi_basis_solutions`, $m \times m$ matrix `multiStepRMatrix`, falling-factorial
  Vandermonde determinant $D(n_1, \ldots, n_m) > 0$ (`multiStepVandermondeDet_pos`), boundary
  determinants at $z = \pm 1$, inductive $m$-step regularity and two-way nodelessness equivalence
  `multiStep_nodeless_iff` / `multiStep_analyticWronskian_nodeless_iff`, step-by-step Darboux chain
  recursion `multiStepPotential_succ_eq_darbouxPotential`, and rational potential formula
  `multiStepPotential_eq_of_regCond`.
- [`MultiStepEigen.lean`](Papers/arxiv_2410_05003/MultiStepEigen.lean): Eq. (3.3) & Section VI.B (Eqs. (6.34)–(6.43))
  asymptotic Dirichlet boundary limits `tendsto_tdptWave_zero` / `tendsto_tdptWave_pi_div_two`,
  $m$-step excited and added eigenstates, exceptional para-Jacobi polynomials `multiStepPolyQ`,
  Schrödinger eigenvalue equations `multiStepEigenWave_schrodingerOp`, $L^2((-1, 1), \mu)$
  orthogonality `multiStep_l2_orthogonality`, confining coupling `multiStep_confining_coupling`,
  and general-$m$ spectral witness `multiStep_spectral_witness`.
- [`ErrataSeedPrefactors.lean`](Papers/arxiv_2410_05003/ErrataSeedPrefactors.lean) & [`ErrataTwoStep.lean`](Papers/arxiv_2410_05003/ErrataTwoStep.lean):
  formalized counterexamples and amended identities corresponding to `## Formalization Notes`.
