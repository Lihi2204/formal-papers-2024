# Decentralized Implicit Differentiation (`arXiv:2403.01260v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, theorems, complexity scaling laws, and
statement-discrepancy counterexamples of *Decentralized Implicit Differentiation*
(`arXiv:2403.01260v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The notes below record minor statement discrepancies encountered while formalizing Lucas Fuentes
Valenzuela, Robin Brown, and Marco Pavone, *Decentralized Implicit Differentiation*
(`arXiv:2403.01260v1`, 2024). Each item cites the compiled LaTeX location, describes the precise
formulation adopted in Lean, and references a compiling counterexample on canonical nonlinear
programming carriers in `Papers.arxiv_2403_01260.Counterexamples`.

### Item 1: Strict Convexity vs. Second-Order Sufficiency in Sensitivity and Projected Nonsingularity

- **Compiled source locations** (`arXiv:2403.01260v1`):
  - `body/2.ProblemStatement.tex`, line 75 (remark following Assumption 3), stating
    that strict convexity always implies Assumption 3.
  - `body/3b.Distributedv2.tex`, Lemma 1, and
    `Appendices/Proof.tex`, Section A-D (Proof of Lemma 1, line 89) and Lemma 3
    (line 158), which assume strict convexity without Assumption 3
    while invoking nonsingularity of the KKT matrices and positive definiteness of the Hessian
    $A = \nabla^2_{xx} L \succ 0$.
- **Mathematical note**: Smooth strictly convex functions on $\mathbb{R}^n$ can have a singular
  Hessian at the KKT point (for example, $(x_i - \theta_i)^4$ at $x_i = \theta_i$). At such points
  Assumption 3 (`HasSOSC` / `HasLocalSOSC`) fails, the local KKT Jacobian $\partial_{z_i} G_i$,
  the full coupling matrix $\partial C$, and the projected coupling matrix $\partial C_k^\omega$
  become singular, and the implicit sensitivity trajectory need not be differentiable.
- **Formalization and counterexample**:
  - `Assumptions.lean` and `Convergence.lean` prove both the general second-order sufficient
    condition versions (`HasSOSC` / `HasLocalSOSC`, in `primalInvKKTBlock_posSemidef` and
    `isUnit_projCouplingMatrix`) and the strong convexity specializations (`Matrix.PosDef` on the
    Lagrangian Hessian, in `primalInvKKTBlock_posSemidef_of_posDef` and
    `isUnit_projCouplingMatrix_of_posDef_hessian`).
  - `Papers.arxiv_2403_01260.exists_strictConvex_coupled_quartic_not_isUnit_projCouplingMatrix`
    exhibits a smooth strictly convex two-subproblem coupled quartic program satisfying
    `HasProblemC2Regularity`, `IsGlobalKKT`, `HasGlobalLICQ`, and `HasGlobalStrictComplementarity`
    for which `HasGlobalSOSC` and `HasLocalSOSC` fail and `localKktJac`, `couplingMatrix`, and
    `projCouplingMatrix` are all singular (see also
    `Optimization.ParametricNLP.exists_strictConvex_quartic_not_hasSOSC_not_isUnit_fin1` and
    `exists_strictConvex_quartic_no_differentiable_kkt_trajectory_fin1` in
    `PaperLib/Optimization/NonlinearProgramming/FiaccoSensitivity.lean`).

### Item 2: Horizon Superscript in the Complement Projection Matrix $T_{-k}^\omega$

- **Compiled source location** (`arXiv:2403.01260v1`):
  - `body/3b.Distributedv2.tex`, line 63, writing
    $T_{-k}^\omega := \{e_i\}_{:, i \in \mathcal{V}_c \setminus \mathcal{V}_k^0}$ with superscript
    $0$, while stating in the same sentence that it projects onto constraints beyond distance
    $2\omega + 1$ from subproblem $k$ (matching $\mathcal{V} \setminus \mathcal{V}_k^\omega$ in
    `body/3b.Distributedv2.tex`, line 280, and `Appendices/Proof.tex`, Section A-E).
- **Mathematical note**: For $\omega \ge 1$, $\mathcal{V}_c \setminus \mathcal{V}_k^0$ strictly
  contains $\mathcal{V}_c \setminus \mathcal{V}_k^\omega$ whenever a constraint lies at distance
  between $3$ and $2\omega + 1$. Using $\mathcal{V}_c \setminus \mathcal{V}_k^0$ breaks the
  orthogonal partition identity $T_k^\omega (T_k^\omega)^T + T_{-k}^\omega (T_{-k}^\omega)^T = I$,
  the block row splitting $(T_k^\omega)^T \partial C = \partial C_k^\omega (T_k^\omega)^T +
  \partial C_{-k}^\omega (T_{-k}^\omega)^T$, and the off-diagonal row-sum contraction bound in
  Eq. (13), although left multiplication by $(T_k)^T T_k^\omega
  (\partial C_k^\omega)^{-1}$ cancels the intermediate columns inside $S_k^\omega$ itself.
- **Formalization and counterexample**:
  - `BipartiteSystem.lean` defines `constraintComplProj k ω` on `constraintBallCompl k ω`
    ($\mathcal{V}_c \setminus \mathcal{V}_k^\omega$).
  - `Papers.arxiv_2403_01260.SeparableCoupledNLP.localIterMatrixS_eq_of_constraintComplProj_zero`
    proves the cancellation identity showing $S_k^\omega$ is unchanged when $\partial C_k^\omega$
    is invertible, while
    `Papers.arxiv_2403_01260.exists_literal_zero_compl_counterexample` proves on
    `dynamicStorageDispatchNLP 1` with $\omega = 1$ that the literal $\mathcal{V}_c \setminus
    \mathcal{V}_k^0$ projection breaks the partition and block-splitting identities and inflates the
    literal Eq. (13) factor above $6 > 1$ even though the synchronous iteration converges in one
    step (`convergenceRateFactor = 0`).

### Item 3: Singular-Value Notation in the Convergence Rate Factor Eq. (13)

- **Compiled source location** (`arXiv:2403.01260v1`):
  - `body/3b.Distributedv2.tex`, Theorem 2, Eq. (13), and line 279, where the text states that $\bar{\sigma}_k^2$ and
    $\underline{\sigma}_k^2$ denote the largest and smallest singular values of
    $\partial C_k^\omega$, while Eq. (13) writes
    $\alpha(\omega) = \max_k R_k (\bar{\sigma}_k / \underline{\sigma}_k^2)
    ((\bar{\sigma}_k^2 - \underline{\sigma}_k^2) / (\bar{\sigma}_k^2 + \underline{\sigma}_k^2))^e$
    with $e = \lceil \omega / (2 B_{\partial C_k^\omega}) - 1 \rceil_+$.
- **Mathematical note**: In the cited banded-inverse decay bound of Shin, Anitescu, and Zavala
  (2022, Theorem 3.6), $\bar{\sigma}_k$ and $\underline{\sigma}_k$ are the largest and smallest
  singular values of the matrix themselves (so $\bar{\sigma}_k^2$ and $\underline{\sigma}_k^2$ are
  eigenvalues of the Gram matrix $(\partial C_k^\omega)^T \partial C_k^\omega$, giving prefactor
  $\bar{\sigma}_k / \underline{\sigma}_k^2 = \kappa(\partial C_k^\omega) / \underline{\sigma}_k$
  scaling as $\Vert (\partial C_k^\omega)^{-1} \Vert_2$). Interpreting $\bar{\sigma}_k^2$ and
  $\underline{\sigma}_k^2$ as the singular values themselves replaces $\bar{\sigma}_k /
  \underline{\sigma}_k^2$ by $\sqrt{\sigma_{\max}} / \sigma_{\min}$, which scales homogeneously of
  degree $-1/2$ instead of $-1$ and violates the single-step error bound of Theorem 2.
- **Formalization and counterexample**:
  - `BipartiteSystem.lean` and `Convergence.lean` define `localConvergenceRateFactor` and
    `convergenceRateFactor` with $\bar{\sigma}_k = \Vert \partial C_k^\omega \Vert_2$ and
    $\underline{\sigma}_k = \sigma_{\min}(\partial C_k^\omega)$ (guarding zero bandwidth via
    `max Bk 1`).
  - `Papers.arxiv_2403_01260.exists_squared_singularValue_rate_counterexample` constructs a
    three-subproblem strongly convex quadratic chain program satisfying all assumptions of Theorem 2
    at $\omega = 0$ where the squared-singular-value prose reading gives rate factor
    $\frac{1}{2}\sqrt{1/8} < 1/4$ while the actual single-step synchronous coordination error from
    $y^{(0)} = 0$ is at least $1/4$.

### Item 4: Leading Sign in the Coupling Matrix Block Decomposition Eq. (16)

- **Compiled source location** (`arXiv:2403.01260v1`):
  - `Appendices/Proof.tex`, Section A-B (Proof of Lemma 2), Eq. (16),
    writing $\partial C = -\mathrm{diag}(I, \lambda) M_C \bar{G} M_C^T - \mathrm{diag}(0, F(x))$
    (and correspondingly `Appendices/Proof.tex`, Section A-D, line 92, writing
    $\partial C_k^\omega = -\mathrm{diag}(\lambda_k^\omega) M_k^\omega -
    \mathrm{diag}(\kappa_k^\omega)$).
- **Mathematical note**: In Section II-B, Eq. (3), the coupling
  system is defined with a negated sensitivity Jacobian on the left-hand side:
  $\partial C = [-\partial_x H \partial_\nu x^\star, -\partial_x H \partial_\lambda x^\star;
  -\mathrm{diag}(\lambda^\star)\partial_x F \partial_\nu x^\star,
  -\mathrm{diag}(\lambda^\star)\partial_x F \partial_\lambda x^\star - \mathrm{diag}(F(x^\star))]$.
  Because the subproblem sensitivity Eq. (1) gives
  $\partial_{(\nu,\lambda)} x_i^\star = -\bar{G}_{ii} M_{C,i}^T$, the two minus signs cancel in the
  quadratic term, yielding $+\mathrm{diag}(I, \lambda^\star) M_C \bar{G} M_C^T -
  \mathrm{diag}(0, F(x^\star))$ (where $F_r(x^\star, \theta_c) \le 0$ makes $-\mathrm{diag}(0,
  F(x^\star))$ nonnegative, so both terms add with the same sign in Lemma 1).
- **Formalization and counterexample**:
  - `BlockDecomp.lean` proves the exact identity `SeparableCoupledNLP.couplingMatrix_eq_decomp` with
    leading `+`, which is used directly in `BandedStructure.lean` and `Convergence.lean`.
  - `Papers.arxiv_2403_01260.exists_eq12_literal_sign_mismatch` verifies on
    `dynamicStorageDispatchNLP 0` under all regularity and optimality assumptions that
    `couplingMatrix` has entry $+2$ whereas the negated formula in Eq. (16) evaluates to $-2$.

### Item 5: Reordered Global KKT Block Form and Schur Complement Sign in Proof of Theorem 1

- **Compiled source location** (`arXiv:2403.01260v1`):
  - `Appendices/Proof.tex`, Section A-A (Proof of Theorem 1, line 35), writing the reordered
    centralized KKT Jacobian as $J_f = \begin{bmatrix} A & B^T \\ B & 0 \end{bmatrix}$ and
    identifying its Schur complement $J_f / A$ directly with $\partial C$.
- **Mathematical note**: Under the paper's KKT Jacobian definition in `Appendices/Proof.tex`, Eq.
  (15), when coupling inequality constraints are present, the lower-left
  coupling block carries the multiplier factor $\mathrm{diag}(I, \lambda^\star)$ (so it differs
  from the transpose of the upper-right block whenever an active coupling inequality has
  $\lambda_r^\star \ne 1$), the bottom-right block is $\mathrm{diag}(0, F(x^\star, \theta_c))$
  (which is nonzero whenever an inactive coupling inequality has $F_r(x^\star, \theta_c) < 0$), and
  the Schur complement $J_f / A$ equals $-\partial C$ rather than $+\partial C$. Because
  $\det(-\partial C) = (-1)^\Lambda \det(\partial C)$, invertibility of $J_f / A$ is still
  equivalent to invertibility of $\partial C$, so Theorem 1 holds unchanged.
- **Formalization and counterexample**:
  - `Framework.lean` proves the exact reordered block decomposition
    `SeparableCoupledNLP.reordered_global_kktJacobianMatrix_eq_fromBlocks` and determinant
    factorization `SeparableCoupledNLP.det_global_kktJacobianMatrix_eq` with factor
    `(-P.couplingMatrix ...).det`.
  - `Papers.arxiv_2403_01260.exists_reordered_global_kkt_schur_discrepancy` exhibits a strongly
    convex three-subproblem coupled nonlinear program satisfying all standing assumptions for which
    the reordered centralized KKT Jacobian has a nonzero bottom-right slack entry, asymmetric
    off-diagonal coupling blocks, and $\det(J_f) = (\prod_i \det K_i) \det(-\partial C) \ne
    (\prod_i \det K_i) \det(\partial C)$.

## Source & Attribution

- **Title**: *Decentralized Implicit Differentiation*
- **Author(s)**: Lucas Fuentes Valenzuela, Robin Brown, Marco Pavone
- **Copyright**: Copyright © 2024 Lucas Fuentes Valenzuela, Robin Brown, Marco Pavone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.01260 (`arXiv:2403.01260v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Covers Sections II, III, IV-A, V, and Appendix A of `arXiv:2403.01260v1`,
  including Problem 1, Assumptions 1–5, decentralized sensitivity Equations (1)–(5), Theorem 1,
  the Section II-C global-versus-local second-order sufficiency counterexample, the Section II-D /
  IV-A cubic complexity ratio and asymptotic scaling, the Section III bipartite coupling graph,
  truncated neighborhood projections, localized assembly, and synchronous coordination algorithm
  (Equations (7)–(11) and (13)), Lemmas 1–3, Theorem 2, and the Section V horizon-independent
  path-graph bandwidth bound (`graphBandwidth ≤ 1` and exact witness `= 1` across arbitrary horizon
  lengths).
- **Empirical / numerical boundary**: Empirical runtime timings, solver wall-clock benchmarks, and
  historical grid marginal emission factor dataset plots in Sections IV and V are numerical
  experiments rather than mathematical theorems; their underlying analytical complexity formulas and
  horizon-independent tridiagonal / path-graph bandwidth properties are formalized in
  `Framework.lean` and `BandedStructure.lean`.
- **Statement discrepancies**: Minor sign, superscript, singular-value convention, and strict-vs-SOSC
  statement discrepancies in `arXiv:2403.01260v1`, together with compiling counterexamples on
  nonlinear programming carriers, are documented in `## Formalization Notes`.

## Supporting Shared Library Modules

- `PaperLib.NumericalAnalysis.LinearAlgebra.GraphBandedInverse`: graph-induced matrix bandwidth
  `Matrix.HasGraphBandwidth` and `Matrix.graphBandwidth`, Neumann series expansion of invertible
  matrices via their Gram matrix, and Demko–Moss–Smith / Shin–Anitescu–Zavala exponential off-band
  decay of matrix inverses in the $\ell^2$ operator norm.
- `PaperLib.Optimization.NonlinearProgramming.ParametricKKT`: parametric $C^2$ nonlinear programs
  `Optimization.ParametricNLP` over `EuclideanSpace ℝ`, KKT optimality, LICQ, strict
  complementarity, critical cones, second-order sufficient conditions, and Fréchet derivatives of
  the KKT residual map.
- `PaperLib.Optimization.NonlinearProgramming.FiaccoSensitivity`: nonsingularity of the KKT
  Jacobian under LICQ + strict complementarity + SOSC, Fiacco's implicit $C^1$ KKT sensitivity
  theorem with active-set stability, and positive semidefiniteness of the primal inverse-KKT block.

## Paper Module Map (`namespace Papers.arxiv_2403_01260`)

| Module | Contents | Key Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | Problem 1, block projections/embeddings, coupled Lagrangian separability, global & subproblem `ParametricNLP`s | `SeparableCoupledNLP`, `coupledLagrangian`, `isMinOn_coupledLagrangian_iff_forall_subproblem`, `toGlobalNLP`, `subproblemNLP` |
| `Assumptions.lean` | Assumptions 1–5 and global/subproblem regularity, KKT, LICQ, strict complementarity, and SOSC transfers | `HasProblemC2Regularity`, `IsGlobalKKT`, `HasGlobalSOSC`, `HasLocalSOSC`, `HasGlobalLICQ`, `HasGlobalStrictComplementarity`, `HasLocalSOSC.toGlobalSOSC` |
| `Sensitivity.lean` | Subproblem KKT Jacobians, Eq. (1) primal sensitivities, coupling residual $C = 0$, Eq. (3) coupling matrix/RHS, Eq. (4) local summands | `localPrimalJac`, `couplingGradMatrix`, `couplingResidualMap`, `couplingMatrix`, `couplingRhs`, `localCouplingMatrix`, `localCouplingRhs` |
| `BlockDecomp.lean` | Separable sum identities (Eq. (4)) and primal-inverse-KKT block decomposition of $\partial C$ (Eq. (16)) | `couplingMatrix_eq_sum_localCouplingMatrix`, `couplingRhs_eq_sum_localCouplingRhs`, `couplingMatrix_eq_decomp` |
| `Framework.lean` | Subproblem & coupling nonsingularity, Schur-complement determinant factorization, Theorem 1, global-vs-local SOSC counterexample, Eq. (6) cubic complexity scaling | `isUnit_localKktJac`, `isUnit_couplingMatrix`, `det_global_kktJacobianMatrix_eq`, `decentralized_implicit_differentiation`, `exists_globalSOSC_not_localSOSC_singular_localKktJac`, `computeTimeRatio_lt_one`, `tendsto_computeTimeRatio_atTop` |
| `BipartiteSystem.lean` | $\ell^\infty$ matrix operator norm, bipartite coupling graph $\mathcal{G}_b$, $\omega$-neighborhoods, Fig. 1 witness, localized assembly, synchronous coordination Eqs. (7)–(11) & (13) | `couplingBipartiteGraph`, `constraintBall`, `projCouplingMatrix`, `projCouplingMatrix_eq_sum_subproblemBall`, `aggregationMatrix`, `syncCoordStep`, `convergenceRateFactor` |
| `BandedStructure.lean` | General graph-bandwidth bound (Lemma 2) and Section V multi-period path-graph bandwidth `1` across arbitrary horizons | `hasGraphBandwidth_couplingMatrix_two_mul`, `graphBandwidth_couplingMatrix_le_two_mul`, `hasGraphBandwidth_timeHorizon_couplingMatrix_one`, `dynamicStorageDispatchNLP_spec` |
| `Convergence.lean` | Bipartite Lemma 2, Lemma 3, Lemma 1, and Theorem 2 | `hasGraphBandwidth_bipartite_couplingMatrix_two_mul`, `primalInvKKTBlock_posSemidef`, `isUnit_projCouplingMatrix`, `syncCoordStep_convergence_rate`, `tendsto_syncCoordStep_atTop` |
| `Counterexamples.lean` | Intended-domain non-symmetric joint witness and compiling counterexamples for all five items in `## Formalization Notes` | `exists_nonSymm_coupled_nlp_joint_witness`, `exists_strictConvex_coupled_quartic_not_isUnit_projCouplingMatrix`, `exists_literal_zero_compl_counterexample`, `exists_squared_singularValue_rate_counterexample`, `exists_eq12_literal_sign_mismatch`, `exists_reordered_global_kkt_schur_discrepancy` |
