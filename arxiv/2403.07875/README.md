# Factorizations and Fast Diagonalization for the Heat Equation (`arXiv:2403.07875`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical constructions, factorizations, stability properties, and solver equivalences in *Factorizations and fast diagonalization for the heat equation* (`arXiv:2403.07875v2`). All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Sign discrepancy in Step 6 of Algorithm 2**
   - **Source location**: `main.tex`, Section 4.3, Algorithm 2, lines 646–656.
   - **Note**: Equation (23) (`main.tex`, lines 627–633) states the Sherman–Morrison–Woodbury inverse identity with a minus sign:
     $$\left(\mathbf{D}_\lambda + \mathbf{U}_t^*\mathbf{F}^{\top}\mathbf{G}\mathbf{U}_t\right)^{-1} = \mathbf{D}_\lambda^{-1} - \mathbf{D}_\lambda^{-1}\mathbf{U}_t^*\mathbf{F}^{\top}\mathbf{C}_\lambda\mathbf{G}\mathbf{U}_t\mathbf{D}_\lambda^{-1}.$$
     In Algorithm 2, Steps 1–5 compute $\mathbf{v}_1 := \mathbf{D}_\lambda^{-1}\mathbf{y}$, $\mathbf{v}_2 := \mathbf{G}\mathbf{U}_t\mathbf{v}_1$, $\mathbf{v}_3 := \mathbf{C}_\lambda\mathbf{v}_2$, $\mathbf{v}_4 := \mathbf{U}_t^*\mathbf{F}^{\top}\mathbf{v}_3$, and $\mathbf{v}_5 := \mathbf{D}_\lambda^{-1}\mathbf{v}_4$, all without negation, and Step 6 then writes `Return v_1 + v_5` (line 654) rather than `Return v_1 - v_5`.
   - **Counterexample**: For $N_t = 1$, $\mathscr{r} = 1$, $\mathbf{D}_\lambda = \mathbf{I}_1$, $\mathbf{U}_t = \mathbf{I}_1$, $\mathbf{F} = \mathbf{I}_1$, $\mathbf{G} = \mathbf{I}_1$, and $\mathbf{y} = [1]$, all hypotheses of Algorithm 2 hold, $\mathbf{D}_\lambda + \mathbf{U}_t^*\mathbf{F}^{\top}\mathbf{G}\mathbf{U}_t = [2]$, and the exact inverse applied to $\mathbf{y}$ is $[1/2]$, whereas Steps 1–6 literally yield $\mathbf{v}_1 + \mathbf{v}_5 = [1 + 1/2] = [3/2] \neq [1/2]$. Formalized in `Papers.arxiv_2403_07875.smwSolvePaperLiteral_counterexample` (`Papers/arxiv_2403_07875/LowRankAndPreconditioning.lean`).
   - **Formalization**: Replacing Step 6 by $\mathbf{v}_1 - \mathbf{v}_5$ (or negating $\mathbf{v}_5$ in Step 5) recovers $(\mathbf{D}_\lambda + \mathbf{U}_t^*\mathbf{F}^{\top}\mathbf{G}\mathbf{U}_t)^{-1}\mathbf{y}$ for all invertible $\mathbf{D}_\lambda$ and $\mathbf{C}_\lambda$. Formalized in `Papers.arxiv_2403_07875.smwSolveRepaired` and `Papers.arxiv_2403_07875.smwSolveRepaired_spec` (`Papers/arxiv_2403_07875/LowRankAndPreconditioning.lean`).

## Source & Attribution

- **Title**: *Factorizations and fast diagonalization for the heat equation*
- **Author(s)**: Andrea Bressan, Alen Kushova, Gabriele Loli, Monica Montardini, Giancarlo Sangalli, Mattia Tani
- **Copyright**: Copyright © 2025 Andrea Bressan, Alen Kushova, Gabriele Loli, Monica Montardini, Giancarlo Sangalli, Mattia Tani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.07875v2 (`arXiv:2403.07875v2`); arXiv math.NA (2024, revised 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The formalization covers every mathematical definition, matrix factorization, spectral conditioning identity, algorithmic solver specification, and solver equivalence in Sections 1–5 of `main.tex` under standard Lean axioms:

- **Space-time Kronecker structure & fast diagonalization (Sections 1–2)**: generalized eigendecomposition factorizations (`genEig_factorization`), generic Kronecker solver factorization (`generic_kronecker_factorization`, `genericFastDiagSolve_spec`), diagonalization-in-time (DT) factorization and invertibility criterion (`dt_kronecker_factorization`, `dt_diagonal_isUnit`), $M$-orthonormal eigenvector spectral condition number identity $\kappa_2(U) = \sqrt{\kappa_2(M)}$ (`mOrthonormal_cond₂`), and dependent $d$-dimensional Kronecker-sum fast diagonalization (`kronPi`, `fdKroneckerSum`, `fastDiagonalization_kroneckerSum`).
- **Diagonalization in time for implicit Euler discretizations (Section 3.1)**: lower-triangular bidiagonal structure, determinant, characteristic polynomial, one-dimensionality of eigenspaces, complex diagonalizability if and only if time steps $\tau_n$ are pairwise distinct (`implicitEuler_diagonalizable_iff`), diagonalizability of geometric time partitions (`geometricTimeSteps_diagonalizable`), and non-diagonalizability for uniform time steps with $N_t \ge 2$ (`uniformTimeSteps_not_diagonalizable`).
- **Perfect shuffle commutation & banded LU factorization (Section 4 preamble & Section 4.1)**: orthogonality and Kronecker commutation of the perfect shuffle matrix (`kronecker_comm_perfectShuffle`), block-diagonal reduction of the commuted space-time operator (`commuted_T_eq_blockDiagonal`, `inv_T_via_commuted_blockDiagonal`), and bandwidth preservation and triangular solve exactness for banded LU factorizations (`lu_preserves_bandwidth`, `lu_triangular_solve_spec`).
- **Galerkin time-matrix block structure & arrowhead factorization (Section 3.2 & Section 4.2)**: integration-by-parts boundary identity for Galerkin temporal stiffness matrices (`galerkinTimeStiffEntry_add_symm`), skew-symmetry of the interior block and positivity of the final diagonal entry $\alpha = b_{N_t}(T)^2 / 2 > 0$, Schur complement positivity (`schurComplement_pos_of_posDef`), existence of an $M_0$-orthonormal complex eigenbasis for real skew-symmetric $A_0$ (`exists_skewSymm_genEig_orthonormal`), arrowhead transformation $U_t$ and reduction $U_t^H A_t U_t = \Delta_t$ (`arrowTransform_orthonormal`, `arrowTransform_reduces_to_arrowhead`, `arrowTransform_cond₂`), and LU factorization and parallelizable two-stage solve of $\Delta_t + \lambda I$ (`arrowhead_add_smul_eq_LU`, `arrowSchur_ne_zero`, `arrowhead_solve_spec`).
- **Low-rank modification & preconditioning equivalence (Section 4.3 & Section 5.2)**: general Sherman–Morrison–Woodbury matrix inverse (`woodbury_isUnit_and_inv`), low-rank temporal block inversion (`lowRankTimeBlock_inv`), repaired Sherman–Morrison–Woodbury solve (`smwSolveRepaired_spec`) alongside a formal counterexample to the Step 6 sign typo in Algorithm 2 (`smwSolvePaperLiteral_counterexample`; see `## Formalization Notes`), explicit rank-1 and rank-2 modifications of the Galerkin time matrix (`rankOneTimeMod`, `rankTwoTimeMod`), left-preconditioning equivalence (`leftPreconditioned_iff`), mathematical equivalence of DT, LU, AR, and LR solvers (`methods_mathematically_equivalent`), and a concrete joint instantiation on a non-degenerate Galerkin space-time system (`joint_inhabitation_example`).

Empirical runtime benchmarks and GMRES iteration counts reported in Tables 1–10 and Figures 1–5 of the preprint are experimental measurements rather than mathematical theorems and are outside the theorem scope.

## Module Map

- `Papers/arxiv_2403_07875.lean`: Root module re-exporting all five formalization files.
- `Papers/arxiv_2403_07875/KroneckerDiagonalization.lean`: Space-time Kronecker operators, generalized eigendecomposition factorizations, DT method, spectral condition number bounds, and $d$-dimensional fast diagonalization.
- `Papers/arxiv_2403_07875/ImplicitEulerInstability.lean`: Implicit Euler finite-difference time-stepping matrix, eigenspace uniqueness, diagonalizability criterion, geometric vs. uniform time partitions.
- `Papers/arxiv_2403_07875/ShuffleAndBandedLU.lean`: Perfect shuffle commutation, block-diagonal temporal decoupling, and banded LU bandwidth preservation and solve specification.
- `Papers/arxiv_2403_07875/ArrowheadFactorization.lean`: Galerkin temporal integration-by-parts block structure, Schur complement positivity, skew-symmetric $M_0$-orthonormal eigenbasis existence, arrowhead transformation and reduction, and arrowhead LU factorization and solve.
- `Papers/arxiv_2403_07875/LowRankAndPreconditioning.lean`: Sherman–Morrison–Woodbury identity, low-rank temporal modification, repaired Algorithm 2 and counterexample, rank-1 and rank-2 temporal decompositions, preconditioning equivalence, and solver equivalence.
- `## Formalization Notes`: Formalization note on the Step 6 sign discrepancy in Algorithm 2.
