# Learning a Generalized Multiscale Prolongation Operator (`arXiv:2410.06832`)

## Formalization Notes

The following minor formal discrepancies were identified in the source preprint (`arXiv:2410.06832v2`) during Lean 4 formalization:

### 1. Non-commuting smoother factor order in Definition 2

- **Source location**: Section 3.2, Definition 2, compared against Section 2.2, Algorithm 1.
- **Note**: In Algorithm 1, pre-smoothing updates $w_1 = R r$, coarse-grid correction updates $w_2 = w_1 + P B^c P^\intercal (r - A w_1)$, and post-smoothing updates $B^{-1} r = w_2 + R (r - A w_2)$. Eliminating $w_1$ and $w_2$ yields
  $$I - B^{-1} A = (I - R A)(I - P A_c^{-1} P^\intercal A)(I - R A).$$
  Definition 2 instead writes $(I - R A)(I - P A_c^{-1} P^\intercal A)(I - A R)$ with $(I - A R)$ on the right. Even when both $A$ and $R$ are symmetric positive definite, $R A \neq A R$ whenever $A$ and $R$ do not commute, so the two matrices are unequal in general.
- **Lean counterexample & sharp statement**:
  - Counterexample: `Papers.arxiv_2410_06832.exists_twoGridErrorOp_ne_one_sub_precond` in [`Papers/arxiv_2410_06832/LossStability.lean`](Papers/arxiv_2410_06832/LossStability.lean) constructs $2 \times 2$ SPD matrices $A = \mathrm{diag}(1, 2)$ and $R = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ with $P = (1, 1)^\intercal$ where `twoGridErrorOp A P R ≠ 1 - twoGridPrecondMatrix A P R * A`.
  - Amended identities: `Papers.arxiv_2410_06832.one_sub_twoGridPrecondMatrix_mul` proves $I - B^{-1} A = (I - R A)(I - P A_c^{-1} P^\intercal A)(I - R A)$ unconditionally, and `Papers.arxiv_2410_06832.twoGridErrorOp_eq_one_sub_precond_mul_of_comm` recovers Definition 2 when $R A = A R$.

### 2. One-sided vs. symmetric two-grid operator norm exponent in Lemma 3.2

- **Source location**: Section 3.2, Lemma 3.2, citing Xu & Zikatanov (2017).
- **Note**: For a symmetric smoother $R$ satisfying $(I - R A)^2 = I - \bar{R} A = I - M_R^{-1} A$, the symmetric two-grid error operator $E_{\mathrm{sym}} = I - B^{-1} A = (I - R A) \Pi_A^\perp (I - R A) = E_{\mathrm{half}}^* E_{\mathrm{half}}$ is $A$-self-adjoint and positive semidefinite, where $E_{\mathrm{half}} = \Pi_A^\perp (I - R A)$. Consequently,
  $$\|E_{\mathrm{half}}\|_A^2 = \|E_{\mathrm{sym}}\|_A = 1 - \frac{1}{K(P)}, \quad \text{whereas} \quad \|E_{\mathrm{sym}}\|_A^2 = \left(1 - \frac{1}{K(P)}\right)^2.$$
  Stating $\|E\|_A^2 = 1 - 1 / K(P)$ for the symmetric two-grid operator $E = I - B^{-1} A$ omits the square on the right-hand side (or corresponds to the one-sided Xu–Zikatanov propagator $E_{\mathrm{half}}$ rather than $E_{\mathrm{sym}}$).
- **Sharp formalized statement**: `Papers.arxiv_2410_06832.twoGridOneSided_energyNormSq_eq` in [`Papers/arxiv_2410_06832/TwoGridConvergence.lean`](Papers/arxiv_2410_06832/TwoGridConvergence.lean) proves $\|E_{\mathrm{half}}\|_A^2 = 1 - 1 / K(P)$ unconditionally under standard Lean axioms.

### 3. Non-orthogonal cross term in Theorem 3.3

- **Source location**: Section 3.2, Theorem 3.3 and Step 2 of its proof.
- **Note**: Step 2 of the proof expands
  $$\|v - v_{c_1}\|_{R^{-1}}^2 = \|(v - v_{c_2}) + (v_{c_2} - v_{c_1})\|_{R^{-1}}^2 \le \|v - v_{c_2}\|_{R^{-1}}^2 + \|v_{c_2} - v_{c_1}\|_{R^{-1}}^2$$
  without a factor of $2$ or cross term $2 \langle v - v_{c_2}, v_{c_2} - v_{c_1} \rangle_{R^{-1}}$. Because $v_{c_2}$ is the $R^{-1}$-orthogonal projection of $v$ onto $X^{(2)}$ rather than $X^{(1)}$, the residual $v - v_{c_2}$ is orthogonal to $X^{(2)}$ but not in general orthogonal to $v_{c_2} - v_{c_1} \in X^{(2)} + X^{(1)}$. Dropping the cross term yields a bound quadratic in $\delta = \max_j \mathrm{dist}_{\tilde{\kappa}_j}(P_j^{(1)}, P_j^{(2)})$ as $\delta \to 0$, whereas the true worst-case perturbation of $K(P)$ is $O(\delta)$ (or $\varepsilon C_a + (1 + \varepsilon^{-1}) \frac{C_a C_u}{C_l} \delta^2$ for every $\varepsilon > 0$ via Young's inequality).
- **Lean counterexample & sharp statements**:
  - Counterexample: `Papers.arxiv_2410_06832.exists_nonorthogonal_norm_sq_exceeds_sum` in [`Papers/arxiv_2410_06832/LossStability.lean`](Papers/arxiv_2410_06832/LossStability.lean) exhibits SPD $M_R = \mathrm{diag}(1, 2)$ and vectors $a, b$ with $\|a\|_{M_R}^2 + \|b\|_{M_R}^2 < \|a + b\|_{M_R}^2$.
  - Amended bounds: `Papers.arxiv_2410_06832.abs_xuZikatanovConst_sub_le` proves the exact linear Lipschitz bound $|K(P^{(1)}) - K(P^{(2)})| \le 2 C_a \sqrt{C_u / C_l} \, \delta$, `Papers.arxiv_2410_06832.abs_twoGridEnergyNormSq_sub_le` deduces $|\|E^{(1)}\|_A^2 - \|E^{(2)}\|_A^2| \le 2 C_a \sqrt{C_u / C_l} \, \delta$, and `Papers.arxiv_2410_06832.abs_xuZikatanovConst_sub_le_sq_young` proves the Young-relaxed quadratic bound $\varepsilon C_a + (1 + \varepsilon^{-1}) \frac{C_a C_u}{C_l} \delta^2$ for every $\varepsilon > 0$.

## Source & Attribution

- **Title**: *Learning a generalized multiscale prolongation operator*
- **Author(s)**: Yucheng Liu, Shubin Fu, Yingjie Zhou, Changqing Ye, Eric T. Chung
- **Copyright**: Copyright © 2024 Yucheng Liu, Shubin Fu, Yingjie Zhou, Changqing Ye, Eric T. Chung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.06832 (`arXiv:2410.06832v2`); arXiv math.NA (2024, revised 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical definitions, propositions, lemmas, and theorems in Sections 2, 3, and 4.2 of `arXiv:2410.06832v2` (TPFA discretization, local spectral problem, principal-angle subspace distance metric, two-grid preconditioner and Xu–Zikatanov convergence rate, subspace-loss stability bound, dihedral/rectangular symmetry invariance, and empirical Karhunen–Loève reconstruction) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Numerical deep-learning training benchmarks and solver iteration tables in Section 4 are empirical experiments outside the mathematical theorem scope.

## Module Overview

- [`Papers/arxiv_2410_06832.lean`](Papers/arxiv_2410_06832/): Root module re-exporting the four formalization submodules.
- [`Papers/arxiv_2410_06832/Discretization.lean`](Papers/arxiv_2410_06832/Discretization.lean):
  - Harmonic edge permeability `harmonicPermeability` and TPFA stiffness/mass bilinear forms `tpfaBilinear`, `massBilinear` and matrices `tpfaMatrix`, `massMatrix` (Section 2.1, Eqs. (2)–(3); Section 2.3, Eq. (4)).
  - Local spectral problem (LSP) eigenpair predicate `IsLspEigenpair`, nonnegativity of eigenvalues `IsLspEigenpair.eigenvalue_nonneg`, and constant zero-mode `isLspEigenpair_zero_const` (Section 2.3, Eq. (5)).
  - Rectangular-grid row/column symmetry invariance (`isLspEigenpair_rowSymm`, `isLspEigenpair_colSymm`) and full square-grid $D_4$ dihedral invariance (`isLspEigenpair_diagSymm`, `isLspEigenpair_antiDiagSymm`, `isLspEigenpair_of_isSquareGridSymmetry`; Section 3.3.1, Theorem 3.4 and Remark).
  - Empirical sample mean `sampleMean`, positive semidefinite sample covariance `sampleCov`, and $l$-truncated Karhunen–Loève field `klTruncatedField` / `klPermeability` (Section 3.3.2, Eqs. (10)–(11)).
- [`Papers/arxiv_2410_06832/SubspaceDistance.lean`](Papers/arxiv_2410_06832/SubspaceDistance.lean):
  - $\tilde{\kappa}$-weighted inner product `weightedInner`, orthonormality `HasWeightedOrthonormalCols`, and canonical $\tilde{\kappa}$-orthonormal basis matrix `orthonormalBasisMatrix`.
  - Principal-angle subspace distance `subspaceDistOfBasis` / `subspaceDist` (Section 3.2, Definition 1) and all five properties of Theorem 3.1: basis independence (`subspaceDistOfBasis_congr`), nonnegativity (`subspaceDist_radicand_nonneg`, `subspaceDistOfBasis_nonneg`), positive definiteness (`subspaceDistOfBasis_eq_zero_iff`), symmetry (`subspaceDistOfBasis_symm`), and triangle inequality (`subspaceDistOfBasis_triangle`) via the orthogonal projector Frobenius representation (`weightedProjector_frobenius_norm_sub_sq`).
  - Block-diagonal prolongation assembly `blockDiagMatrix` and `hasWeightedOrthonormalCols_blockDiagMatrix`.
- [`Papers/arxiv_2410_06832/TwoGridConvergence.lean`](Papers/arxiv_2410_06832/TwoGridConvergence.lean):
  - Three-step two-grid preconditioner `twoGridPrecondStep` and matrix $B^{-1}$ `twoGridPrecondMatrix` (Section 2.2, Algorithm 1).
  - Exact preconditioner error identity `one_sub_twoGridPrecondMatrix_mul` and Definition 2 error operator `twoGridErrorOp` (Section 3.2, Definition 2).
  - Best coarse-space approximation error `coarseApproxErrSq`, Xu–Zikatanov constant `xuZikatanovConst`, squared $A$-operator norm `twoGridEnergyNormSq`, and complete proof of Lemma 3.2 `twoGridOneSided_energyNormSq_eq` (Section 3.2, Lemma 3.2).
- [`Papers/arxiv_2410_06832/LossStability.lean`](Papers/arxiv_2410_06832/LossStability.lean):
  - Block-diagonal subspace approximation bound `block_subspace_approx_le_max_subspaceDist_sq` and Theorem 3.3 stability bounds `abs_xuZikatanovConst_sub_le`, `abs_twoGridEnergyNormSq_sub_le`, and `abs_xuZikatanovConst_sub_le_sq_young` (Section 3.2, Theorem 3.3).
  - Quadrupole source zero-mean compatibility (`quadrupoleSource`, `sum_quadrupoleSource_eq_zero`, Section 4.2), non-constant $2 \times 2$ LSP witness (`exists_nonconst_lsp_mode_fin_two`), and formal counterexamples (`exists_twoGridErrorOp_ne_one_sub_precond`, `exists_nonorthogonal_norm_sq_exceeds_sum`).
- [Formalization Notes](#formalization-notes): Formal statement-level discrepancies identified during verification against `arXiv:2410.06832v2`.
