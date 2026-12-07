# Finite-Time Linear-Quadratic Optimal Control of Partial Differential-Algebraic Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ala' Alalabi and Kirsten Morris, *Finite-time Linear-Quadratic optimal
control of partial differential-algebraic equations* (`arXiv:2404.03766v1`).

## Formalization Notes

The notes below record three mathematical discrepancies identified in the compiled preprint
`ex_article.tex` (`arXiv:2404.03766v1`, Ala' Alalabi and Kirsten
Morris, *Finite-time Linear-Quadratic optimal control of partial differential-algebraic
equations*), together with constructive counterexamples on a radial degree-0 PDAE in
`Papers/arxiv_2404_03766/Errata.lean` (`Papers.arxiv_2404_03766.Errata`) and the repaired
statements formalized in `Papers/arxiv_2404_03766/`.

### 1. Initial-Value Consistency Condition for Admissible Optimal Controls (Theorem 3.1)

- **Compiled location**: `ex_article.tex`, Theorem 3.1 (lines 348–355) and its proof (line 432).
- **Statement in `arXiv:2404.03766v1`**: Theorem 3.1 states that for every initial condition
  $x_i \in \mathcal{X}$, there exists a unique optimal control $u^{\mathrm{opt}} \in \mathcal{U}_a$,
  where $\mathcal{U}_a = \{u \in C([0, t_f]; \mathcal{U}) : (x_i)_0 = -\tilde{B}_0 u(0)\}$
  (equation (2.15), `ex_article.tex:200–202`). At line 432, the proof asserts that
  $u^{\mathrm{opt}}$ automatically satisfies $(x_i)_0 = -\tilde{B}_0 u^{\mathrm{opt}}(0)$ for
  arbitrary $x_i \in \mathcal{X}$.
- **Note**: Because $u^{\mathrm{opt}}$ is determined by the unconstrained
  stationarity equation $z_u(t) = 0$ (equation (3.17), `ex_article.tex:357–359`,
  with $z_u$ defined in equation (3.2), `ex_article.tex:256–259`) on $C([0, t_f]; \mathcal{U})$,
  its initial value $u^{\mathrm{opt}}(0)$ is uniquely fixed by $x_i$ and the cost weights. When
  $(x_i)_0 \notin \operatorname{ran}(\tilde{B}_0)$, $\mathcal{U}_a$ is empty; even when
  $(x_i)_0 \in \operatorname{ran}(\tilde{B}_0)$, $u^{\mathrm{opt}}$ lies in $\mathcal{U}_a$ if and
  only if $x_i$ satisfies the consistency compatibility condition $(x_i)_0 = -\tilde{B}_0 u^{\mathrm{opt}}(0)$.
- **Counterexample (`Papers.arxiv_2404_03766.Errata.optControl_not_admissible_of_inconsistent_initial`)**:
  On $\mathcal{X} = \mathcal{Z} = \mathbb{R}^2$, $\mathcal{U} = \mathbb{R}$ with
  $E = \operatorname{diag}(1, 0)$, $A = \operatorname{diag}(-1, 1)$, $B u = (u, u)$,
  $G = Q = 0$, $R = I$, and $x_i = (0, 1)$, the unique stationary control on $C([0, 1]; \mathbb{R})$
  is $u^{\mathrm{opt}} \equiv 0$, which satisfies $-\tilde{B}_0 u^{\mathrm{opt}}(0) = (0, 0) \neq (0, 1) = (x_i)_0$.
- **Repair (`Papers/arxiv_2404_03766/OptimalControl.lean`)**: `optControl_isAdmissibleControl_iff`
  and `cost_optControl_le_of_isAdmissibleControl` establish optimality of `optControl` in $\mathcal{U}_a$
  under the exact initial-value consistency condition $(x_i)_0 = -\tilde{B}_0 u^{\mathrm{opt}}(t_0)$,
  while `cost_optControl_le` and `cost_optControl_lt_of_ne` show `optControl` is the unique global
  minimizer on $C([t_0, t_f]; \mathcal{U})$.

### 2. Terminal Cost Term in the Fixed-Point Operator Difference (Proof of Theorem 3.1)

- **Compiled location**: `ex_article.tex`, proof of Theorem 3.1,
  definition of $F$ and norm bound on $|(F u_1)(t) - (F u_2)(t)|$ (lines 387–402).
- **Statement in `arXiv:2404.03766v1`**: After defining the operator $F : C([0, t_f]; \mathcal{U}) \to C([0, t_f]; \mathcal{U})$
  with the terminal term $-\tilde{R}^{-1}\tilde{B}_1^\dagger T^\dagger(t_f - t) G_1 (V_1 u)(t_f)$
  (equation (3.21), lines 387–390), the difference $(F u_1)(t) - (F u_2)(t)$ on lines 397–402 omits
  the $-\tilde{R}^{-1}\tilde{B}_1^\dagger T^\dagger(t_f - t) G_1 ((V_1 u_1)(t_f) - (V_1 u_2)(t_f))$ term.
- **Note**: Whenever $G_1 \neq 0$, the terminal term in $F(u)$ depends
  linearly on $u$ via $(V_1 u)(t_f) = \int_0^{t_f} T(t_f - s)\tilde{B}_1 u(s)\,ds$ and does not
  cancel in $F(u_1) - F(u_2)$.
- **Counterexample (`Papers.arxiv_2404_03766.Errata.fixedPointOperator_diff_ne_zero_of_nonzero_G1`)**:
  On $\mathcal{X} = \mathcal{Z} = \mathbb{R}^2$, $\mathcal{U} = \mathbb{R}$ with
  $E = \operatorname{diag}(1, 0)$, $A = \operatorname{diag}(-1, 1)$, $B u = (u, 0)$,
  $G = \operatorname{diag}(1, 0)$, $Q = 0$, $R = I$, $u_1 \equiv 1$, and $u_2 \equiv 0$,
  $F(u_1)(0) - F(u_2)(0) = -e^{-1}(1 - e^{-1}) \neq 0$.
- **Repair (`Papers/arxiv_2404_03766/OptimalControl.lean`)**: `exists_costGrad_eq_zero` obtains
  the continuous stationary control directly from coercive Lax–Milgram inversion on
  $L^2((t_0, t_f]; \mathcal{U})$ and continuity bootstrapping (`continuousOn_optControl`,
  `costGrad_optControl_eq_zero`), retaining the full $G_1$ terminal term without needing
  fixed-point contraction.

### 3. Weight Operator $R^{-1}$ vs. $\tilde{R}^{-1}$ in the Coupled Differential Riccati Equation (Theorem 4.1)

- **Compiled location**: `ex_article.tex`, Theorem 4.1, equation (4.21a) (lines 611–614) and its proof
  (lines 664–698).
- **Statement in `arXiv:2404.03766v1`**: Equation (4.21a) writes the
  quadratic term of the projection-free differential Riccati equation on $\mathcal{D}(A) \times \mathcal{D}(A)$
  with $R^{-1}$ in place of $\tilde{R}^{-1} = (R + \tilde{B}_0^\dagger Q_0 \tilde{B}_0)^{-1}$,
  matching the feedback gain $u^{\mathrm{opt}}(t) = -R^{-1} B^\dagger (\tilde{\Pi}_0 + \tilde{\Pi}_1(t) E) x^{\mathrm{opt}}(t)$
  along optimal trajectories (`ex_article.tex:664–698`).
- **Note**: Along any optimal trajectory $x^{\mathrm{opt}}(t)$, the algebraic
  constraint $x_0^{\mathrm{opt}}(t) = -\tilde{B}_0 u^{\mathrm{opt}}(t)$ holds, so
  $R^{-1} B^\dagger (\tilde{\Pi}_0 + \tilde{\Pi}_1(t) E) x^{\mathrm{opt}}(t) = \tilde{R}^{-1} B^\dagger \tilde{\Pi}_1(t) E x^{\mathrm{opt}}(t)$
  (`optControl_eq_noProjection_feedback`). Off the consistency manifold $\{x : x_0 = -\tilde{B}_0 u\}$,
  however, $\tilde{\Pi}_1(t)$ solves the weak DRE with $\tilde{R}^{-1}$ (and no $\tilde{\Pi}_0$ term)
  for all $(x^a, x^b) \in \mathcal{D}(A) \times \mathcal{D}(A)$, whereas the $R^{-1}$ form with
  $\tilde{\Pi}_0$ fails whenever $Q_0 \neq 0$, $B_0 \neq 0$, and $B_1 \neq 0$.
- **Counterexample (`Papers.arxiv_2404_03766.Errata.Pi1Tilde_eq_4_23a_fails_off_consistency_manifold`)**:
  On $\mathcal{X} = \mathcal{Z} = \mathbb{R}^2$, $\mathcal{U} = \mathbb{R}$ with
  $E = \operatorname{diag}(1, 0)$, $A = \operatorname{diag}(-1, 1)$, $B u = (u, u)$,
  $G = \operatorname{diag}(1, 0)$, $Q = \operatorname{diag}(0, 1)$, and $R = I$ (so $\tilde{R} = 2I \neq R$),
  evaluating the $R^{-1}$ expression at $r = 1$ and $x^a = x^b = (1, 0) \in \mathcal{D}(A)$
  yields $-1/2 \neq 0$.
- **Repair (`Papers/arxiv_2404_03766/NoProjectionRiccati.lean`)**: Both forms are proved in their
  exact domains of validity:
  - `Pi1Tilde_hasDerivWithinAt_dre_reduced` proves the unconditional $\tilde{R}^{-1}$ weak DRE for
    all $(x^a, x^b) \in \mathcal{D}(A) \times \mathcal{D}(A)$;
  - `Pi1Tilde_hasDerivWithinAt_dre_along_optState` proves the $R^{-1}$ form along all optimal
    trajectories $x^{\mathrm{opt}}(r)$ for $r \in [t_0, t_f]$ (and
    `Pi1Tilde_hasDerivWithinAt_dre_of_Q_comp_PX0_eq_zero` proves it on all of $\mathcal{D}(A)$ when
    $Q P^{\mathcal{X}_0} = 0$).

## Source & Attribution

- **Title**: *Finite-time Linear-Quadratic Optimal Control of Partial Differential-Algebraic Equations*
- **Author(s)**: Ala' Alalabi, Kirsten Morris
- **Copyright**: Copyright © 2024 Ala' Alalabi, Kirsten Morris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.03766 (`arXiv:2404.03766v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all analytical definitions, propositions, lemmas, theorems, corollaries,
and worked example constructions in `ex_article.tex`
(`arXiv:2404.03766v1`), proved under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`):

- **Radial degree-0 PDAE framework (Section 2)**: Weierstrass spectral projections
  $P^{\mathcal{X}_1}, P^{\mathcal{X}_0}, P^{\mathcal{Z}_1}, P^{\mathcal{Z}_0}$, state/range
  decompositions $\mathcal{X} = \mathcal{X}_1 \oplus \mathcal{X}_0$ and
  $\mathcal{Z} = \mathcal{Z}_1 \oplus \mathcal{Z}_0$, bounded inverses $E_1^{-1}$ and $A_0^{-1}$,
  the strongly continuous semigroup $T(t)$ generated by $E_1^{-1} A_1$ on $\mathcal{X}_1$, mild
  trajectories $(x_1, x_0)$, admissible controls $\mathcal{U}_a$, quadratic cost $J$, and reduced
  cost $J_1$.
- **First variation, existence, uniqueness, and Bellman principle (Section 3 & Section 4.1)**:
  directional cost gradient $z_u$, quadratic variation expansion (Proposition 1), existence and
  uniqueness of the continuous optimal control via coercive Lax–Milgram inversion on
  $L^2((t_0, t_f]; \mathcal{U})$ and regularity bootstrapping (Theorem 3.1), Bellman principle of
  optimality (Lemma 1), and optimal feedback law (Proposition 2).
- **Reduced and projection-free differential Riccati equations (Section 4.2)**: reduced Riccati
  operator $\Pi_1(t)$ on $\mathcal{X}_1$, commuting-perturbation evolution operator $U_\Pi(t, s)$
  (Lemma 2, Corollary 1), self-adjointness, nonnegativity, terminal condition $\Pi_1(t_f) = G_1$,
  strong continuity, weak and strong differential Riccati equations, and weak-form uniqueness via
  Yosida resolvent smoothing and Curtain–Zwart completion of squares (Lemma 3); lifted operators
  $\Pi_0, \tilde{\Pi}_0, \tilde{\Pi}_1(t)$, projection-free feedback control, algebraic constraint
  $A^\dagger \tilde{\Pi}_0 = -Q P^{\mathcal{X}_0}$, coupled weak DRE, and minimum cost formula
  (Theorem 4.1); and full characterization of general solutions $Z(t)$ to the coupled weak DRE with
  range-of-$E$ uniqueness (Theorem 4.2).
- **Coupled parabolic–elliptic PDAE example (Section 5)**: infinite-dimensional instantiation on
  $\ell^2(\mathbb{N}; \mathbb{R}) \oplus_2 \ell^2(\mathbb{N}; \mathbb{R})$ with oblique
  projections, spectral semigroup on $\mathcal{X}_1$, unstable mode $\nu_0 = 1$, and verification of
  all standing assumptions (the numerical plots in Section 5 are non-theorem illustrations).
- **Formalization notes**: Three minor discrepancies in `arXiv:2404.03766v1`—regarding the initial-value
  consistency condition in Theorem 3.1, the terminal $G_1$ term in equation (3.21), and $R^{-1}$ vs.
  $\tilde{R}^{-1}$ off the consistency manifold in equation (4.21a)—are documented in
  `## Formalization Notes` with constructive counterexamples in
  [Errata.lean](Papers/arxiv_2404_03766/Errata.lean).

## Module Map

- [`Papers/arxiv_2404_03766.lean`](Papers/arxiv_2404_03766/): Umbrella module re-exporting all
  formalized modules below.
- [`Papers/arxiv_2404_03766/ProblemStatement.lean`](Papers/arxiv_2404_03766/ProblemStatement.lean): Section 2 radial
  degree-0 PDAE structure, Weierstrass projections, mild trajectories, admissible controls
  $\mathcal{U}_a$, quadratic weights $(G, Q, R)$, reduced weight $\tilde{R}$, and cost functionals
  $J$ and $J_1$.
- [`Papers/arxiv_2404_03766/Variation.lean`](Papers/arxiv_2404_03766/Variation.lean): Section 3 directional cost gradient
  $z_u$, quadratic cost variation expansion (Proposition 1), and strict optimality and uniqueness
  of stationary controls.
- [`Papers/arxiv_2404_03766/OptimalControl.lean`](Papers/arxiv_2404_03766/OptimalControl.lean): Theorem 3.1 (coercive
  Lax–Milgram existence, $C([t_0, t_f]; \mathcal{U})$ regularity, and uniqueness in $\mathcal{U}_a$),
  Lemma 1 (Bellman principle of optimality), and Proposition 2 (feedback representation of
  $u^{\mathrm{opt}}$).
- [`Papers/arxiv_2404_03766/ReducedRiccati.lean`](Papers/arxiv_2404_03766/ReducedRiccati.lean): Reduced Riccati operator
  $\Pi_1(t)$, commuting-perturbation Riccati evolution operator $U_\Pi$ (Lemma 2, Corollary 1),
  self-adjointness, nonnegativity, and terminal condition $\Pi_1(t_f) = G_1$ (Lemma 3).
- [`Papers/arxiv_2404_03766/RiccatiDRE.lean`](Papers/arxiv_2404_03766/RiccatiDRE.lean): Strong continuity and weak and
  strong differential Riccati equations for $\Pi_1(t)$ on $\mathcal{D}(E_1^{-1} A_1)$ (Lemma 3).
- [`Papers/arxiv_2404_03766/RiccatiUniqueness.lean`](Papers/arxiv_2404_03766/RiccatiUniqueness.lean): Uniqueness of weak
  DRE solutions (`IsWeakDRE`) via Yosida resolvent smoothing, Curtain–Zwart completion of squares,
  and weighted Banach contraction (Lemma 3).
- [`Papers/arxiv_2404_03766/NoProjectionRiccati.lean`](Papers/arxiv_2404_03766/NoProjectionRiccati.lean): Theorem 4.1
  lifted Riccati operators $\Pi_0, \tilde{\Pi}_0, \tilde{\Pi}_1(t)$, projection-free feedback
  control, algebraic equation $A^\dagger \tilde{\Pi}_0 = -Q P^{\mathcal{X}_0}$, coupled weak DRE,
  and minimum cost formula.
- [`Papers/arxiv_2404_03766/GeneralRiccatiSolutions.lean`](Papers/arxiv_2404_03766/GeneralRiccatiSolutions.lean):
  Theorem 4.2 full characterization of general solutions $Z(t)$ to the coupled weak DRE,
  off-diagonal coupling equation, and range-of-$E$ uniqueness.
- [`Papers/arxiv_2404_03766/ParabolicEllipticOperators.lean`](Papers/arxiv_2404_03766/ParabolicEllipticOperators.lean):
  Section 5 spectral operators on $\ell^2(\mathbb{N}; \mathbb{R}) \oplus_2 \ell^2(\mathbb{N}; \mathbb{R})$,
  Neumann Laplacian, resolvent, oblique projections, and $C_0$-semigroup construction.
- [`Papers/arxiv_2404_03766/ParabolicEllipticExample.lean`](Papers/arxiv_2404_03766/ParabolicEllipticExample.lean):
  Section 5 infinite-dimensional coupled parabolic–elliptic PDAE example on
  $\ell^2(\mathbb{N}; \mathbb{R}) \oplus_2 \ell^2(\mathbb{N}; \mathbb{R})$ with oblique
  projections and verification of equations (5.3)–(5.4).
- [`Papers/arxiv_2404_03766/Errata.lean`](Papers/arxiv_2404_03766/Errata.lean): Constructive counterexamples on genuine
  radial degree-0 PDAEs demonstrating the exact scope conditions for the three compiled-source
  discrepancies in `arXiv:2404.03766v1`.
