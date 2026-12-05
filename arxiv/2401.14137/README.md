# Boundary Feedback Control of Hyperbolic Systems (`arXiv:2401.14137`)

## Formalization Notes

The notes below record four mathematical discrepancies identified in the compiled LaTeX source `main.tex` (`arXiv:2401.14137`, DOI: `10.1016/j.ejcon.2025.101182`) during formalization, together with compiling Lean 4 counterexamples and sharp amended statements in `Papers.arxiv_2401_14137`.

### 1. Sign of the Relaxation Dissipation Condition in Sections 3 and 4

- **Source location**: `main.tex`, Section 3 (line 242, Property (ii)) and Section 4 (line 384).
- **Note**: With the relaxation system written as $\partial_t \mathbf{U} + \sum_{k=1}^d \overline{\mathbf{A}}^{(k)} \partial_{x_k} \mathbf{U} = \overline{\mathbf{B}}\mathbf{U}$ (equation `eq:hyp_cons_sys2`) and the transformed coupling matrix defined by $\mathbf{B} = -(\mathbf{A}^{(0)})^{1/2}\overline{\mathbf{B}}(\mathbf{A}^{(0)})^{-1/2}$ so that $\partial_t \mathbf{w} + \sum_{k=1}^d \mathbf{A}^{(k)} \partial_{x_k} \mathbf{w} + \mathbf{B}\mathbf{w} = \mathbf{0}$, the quadratic source term satisfies $-2\mathbf{w}^T\mathbf{B}\mathbf{w} = +\mathbf{q}^T(\mathbf{e} + \mathbf{e}^T)\mathbf{q}$ rather than $-\mathbf{q}^T(\mathbf{e} + \mathbf{e}^T)\mathbf{q}$. Consequently, the printed Property (ii) condition $\mathbf{X}_2\overline{\mathbf{e}} + \overline{\mathbf{e}}^T\mathbf{X}_2 > 0$ corresponds to positive (destabilizing) eigenvalues of $\overline{\mathbf{e}}$ rather than dissipative relaxation.
- **Counterexample and formalization**:
  - Counterexample: [`erratum_ssc_sign_counterexample`](Papers/arxiv_2401_14137/SSCComparison.lean#L897-L946) constructs a $1 \times 1$ block instance satisfying all standing assumptions and $\mathbf{X}_2\overline{\mathbf{e}} + \overline{\mathbf{e}}^T\mathbf{X}_2 > 0$ for which $-2\mathbf{w}^T\mathbf{B}\mathbf{w} > 0$ and the modified LMI (`ineq:control_LMI2`) fails for every $C > 0$.
  - Repair: [`sscTransformedB_e_symm_posDef`](Papers/arxiv_2401_14137/SSCComparison.lean#L418-L446) and [`thm_main_lmi`](Papers/arxiv_2401_14137/SSCComparison.lean#L483-L501) state the dissipative condition $-(\mathbf{X}_2\overline{\mathbf{e}} + \overline{\mathbf{e}}^T\mathbf{X}_2) > 0$ (equivalently $\mathbf{e} + \mathbf{e}^T < 0$).

### 2. Off-Diagonal Block Dimensions and Similarity Factors in Sections 3 and 4

- **Source location**: `main.tex`, Section 3 (line 230) and Section 4 (lines 309–310).
- **Note**: In the block decomposition of $\overline{\mathbf{A}}^{(k)}$ with $\mathbf{X}_1 \in \mathbb{R}^{(n-r)\times(n-r)}$ and $\mathbf{X}_2 \in \mathbb{R}^{r\times r}$, the off-diagonal blocks have dimensions $\overline{\mathbf{b}}_k \in \mathbb{R}^{(n-r)\times r}$ and $\overline{\mathbf{c}}_k \in \mathbb{R}^{r\times(n-r)}$ (interchanged in line 230), and under conjugation $(\mathbf{A}^{(0)})^{1/2}\overline{\mathbf{A}}^{(k)}(\mathbf{A}^{(0)})^{-1/2}$ they transform to $\mathbf{b}_k = \mathbf{X}_1^{1/2}\overline{\mathbf{b}}_k\mathbf{X}_2^{-1/2}$ and $\mathbf{c}_k = \mathbf{X}_2^{1/2}\overline{\mathbf{c}}_k\mathbf{X}_1^{-1/2}$ rather than using $\mathbf{X}_1^{-1/2}$ and $\mathbf{X}_2^{-1/2}$ on both sides (lines 309–310).
- **Counterexample and formalization**:
  - Counterexample: [`erratum_ssc_offdiag_similarity_counterexample`](Papers/arxiv_2401_14137/SSCComparison.lean#L955-L983) exhibits $1 \times 1$ blocks $\mathbf{X}_1 = (1)$, $\mathbf{X}_2 = (4)$, $\overline{\mathbf{b}}_1 = (4)$, $\overline{\mathbf{c}}_1 = (1)$ where the upper-right transformed block equals $(2) \neq (4)$.
  - Repair: [`sscTransformedA`](Papers/arxiv_2401_14137/SSCComparison.lean#L214-L223) uses the exact block-conjugation product $(\mathbf{A}^{(0)})^{1/2}\overline{\mathbf{A}}^{(k)}(\mathbf{A}^{(0)})^{-1/2}$.

### 3. Symmetric Part of $\mathbf{B}$ and Decay-Rate Bound in Section 5.1

- **Source location**: `main.tex`, Section 5.1 (lines 508, 525, 533, 556, decay-rate constraint `constr_decay_rate`).
- **Note**: For the linearized 2D Saint–Venant system, $\mathbf{B}^{\mathrm{sym}} = \mathrm{diag}(0, k, k)$ is positive semidefinite rather than strictly positive definite, and in $\mathbf{A}(m) = m\mathbf{A}^{(1)} + C\mathbf{I}_3 - 2\chi\mathbf{B}^{\mathrm{sym}}$ the $(2,2)$ and $(3,3)$ diagonal entries are $C - 2\chi k + m w^*$ rather than $C - 4\chi k + m w^*$. Evaluating at $m = -1$ and $\chi = 2L$ therefore yields the decay-rate constraint $C \le w^* + 2Lk - \sqrt{4L^2k^2 + gH^*}$ rather than the printed $C \le w^* + 4Lk - \sqrt{16L^2k^2 + gH^*}$ (`constr_decay_rate`).
- **Counterexample and formalization**:
  - Counterexamples: [`svBSymmPart_not_posDef`](Papers/arxiv_2401_14137/SaintVenant.lean#L138-L141) shows $\neg(\mathbf{B}^{\mathrm{sym}} > 0)$, and [`erratum_sv_decay_rate_counterexample`](Papers/arxiv_2401_14137/SaintVenant.lean#L445-L465) shows that at $(w^*, g, H^*, k, L, C) = (1, 1, 4, 1, 1, 1/2)$ the printed bound (`constr_decay_rate`) holds while $\mathbf{A}(-1)$ is not negative semidefinite.
  - Repair: [`sv_decay_rate_chain`](Papers/arxiv_2401_14137/SaintVenant.lean#L468-L475), [`svLMIMatrix_chi_two_L_negSemidef`](Papers/arxiv_2401_14137/SaintVenant.lean#L480-L493), and [`sv_decay_rate_pos_of_large_L`](Papers/arxiv_2401_14137/SaintVenant.lean#L497-L504) establish the exact threshold $C \le w^* + 2Lk - \sqrt{4L^2k^2 + gH^*}$ (which is strictly positive whenever $4L k w^* > g H^* - (w^*)^2$).

### 4. Source Quadratic-Form Bound in Section 5.2

- **Source location**: `main.tex`, Section 5.2 (line 756).
- **Note**: For $\mathbf{B} = \mathrm{diag}(-1, \begin{pmatrix} 2 & -1 \\ -1 & 1 \end{pmatrix})$ and $\mathcal{E} = \mathrm{diag}(e_1, e_2, e_3)$ with $e_i > 0$, the inequality $-\mathbf{w}^T(\mathbf{B}^T\mathcal{E} + \mathcal{E}\mathbf{B})\mathbf{w} \le 2\mathbf{w}^T\mathcal{E}\mathbf{w}$ holds for all $\mathbf{w} \in \mathbb{R}^3$ if and only if $e_2/e_3 + e_3/e_2 \le 22$, and fails when $e_2/e_3 + e_3/e_2 > 22$ (for instance on the paper's exponential weight $\mathcal{E}(\mu(1, 0))$ at $C_L = 4$).
- **Counterexample and formalization**:
  - Counterexamples: [`diagB_quadForm_le_two_iff`](Papers/arxiv_2401_14137/DiagonalSystem.lean#L480-L523) characterizes the exact regime $e_2/e_3 + e_3/e_2 \le 22$, [`erratum_diagB_quadForm_counterexample`](Papers/arxiv_2401_14137/DiagonalSystem.lean#L530-L539) refutes the factor-$2$ bound at $(e_1, e_2, e_3) = (1, 1, 25)$, and [`erratum_diagB_quadForm_weight_counterexample`](Papers/arxiv_2401_14137/DiagonalSystem.lean#L544-L570) refutes it directly on the paper's weight matrix at $(x, y) = (1, 0)$, $C_L = 4$.
  - Repair: [`diagB_quadForm_sharp_bound`](Papers/arxiv_2401_14137/DiagonalSystem.lean#L576-L610) proves the sharp bound $-\mathbf{w}^T(\mathbf{B}^T\mathcal{E} + \mathcal{E}\mathbf{B})\mathbf{w} \le \max(2, e_2/e_3 + e_3/e_2)\,\mathbf{w}^T\mathcal{E}\mathbf{w}$ for all $e_1, e_2, e_3 > 0$.

## Source & Attribution

- **Title**: *On the relation between approaches for boundary feedback control of hyperbolic systems*
- **Author(s)**: Michael Herty, Ferdinand Thein
- **Copyright**: Copyright © 2024 Michael Herty, Ferdinand Thein (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.14137 (`arXiv:2401.14137`); DOI: https://doi.org/10.1016/j.ejcon.2025.101182; European Journal of Control (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical definitions, matrix-inequality lemmas, Lyapunov energy identities, structural stability comparisons, boundary flux decompositions, feedback control laws, and finite-volume discretization definitions in `main.tex` (`arXiv:2401.14137`). All proofs are verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders and zero custom axioms.

Four minor algebraic/sign discrepancies in the compiled preprint source are documented in [`## Formalization Notes`](#formalization-notes), accompanied by compiling counterexamples on genuine carriers and sharp amended theorems. Section 6 of the paper presents numerical finite-volume simulation plots (`musclfv_100_*.eps`); the analytical cell-average definitions, discrete Lyapunov functionals, and initial/boundary setup in Section 6 are formalized, while empirical simulation trajectories and plots are outside the theorem scope.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2401.14137.lean` | Umbrella | Public exports for all six modules in `Papers.arxiv_2401_14137` |
| [`MatrixSqrt.lean`](Papers/arxiv_2401_14137/MatrixSqrt.lean) | Section 4 (lines 280–411) | `charpoly_covSqrt_conj`, `isSymm_covSqrt_conj_of_mul_isSymm`, `posDef_fromBlocks_diag`, `posDef_exists_lower_bound`, `schur_negDef_of_large_damping` |
| [`GenericLMI.lean`](Papers/arxiv_2401_14137/GenericLMI.lean) | Section 2 (lines 118–215) | `IsFeasibleLyapunovPotential`, `IsHomogeneousLMIFeasible`, `IsModifiedLMIFeasible`, `feasiblePotential_implies_homogeneousLMI`, `pointwise_energy_balance`, `lyapunovL1_exp_decay_box` |
| [`SSCComparison.lean`](Papers/arxiv_2401_14137/SSCComparison.lean) | Sections 3–4 (lines 216–476) | `IsSSCHyperbolic`, `ssc_pde_transform`, `thm_main_lmi`, `thm_main_exp_decay_box`, `lyapunovL1_ge_lyapunovL2`, `lyapunovL1_hasDerivAt_le_neg_lyapunovL2`, `posSemidef_coupling_quadForm_nonpos` |
| [`SaintVenant.lean`](Papers/arxiv_2401_14137/SaintVenant.lean) | Section 5.1 & Appendix A (lines 480–580, 935–1000) | `svA1`, `svA2`, `svB`, `sv_isSSCHyperbolic`, `svLMIMatrix_negSemidef_iff`, `sv_modifiedLMI_feasible`, `svEigenvectorMatrix_diagonalizes`, `svPencil_quadForm_char` |
| [`SaintVenantBoundary.lean`](Papers/arxiv_2401_14137/SaintVenantBoundary.lean) | Section 5.1 & Appendix B (lines 581–685, 1005–1215) | `svWeightHT`, `svWeightYY`, `svBoundary_split`, `svBoundarySum_eq_boxBoundarySum`, `svBoundarySum_nonneg`, `svControl_left_char_iff_prim`, `svControl_spillway_char_iff_prim`, `svYangYong_gain_identities`, `sv_exp_decay_rect_box` |
| [`DiagonalSystem.lean`](Papers/arxiv_2401_14137/DiagonalSystem.lean) | Sections 5.2 & 6 (lines 686–925) | `diagA1`, `diagA2`, `diagB`, `diag_not_isHomogeneousLMIFeasible`, `diag_not_isModifiedLMIFeasible`, `diag_not_ssc`, `diagB_quadForm_sharp_bound`, `diagBoundaryFlux_eq_zero_of_feedback`, `cellAverage2D`, `discreteLyapunovSV`, `discreteLyapunovDiag` |
