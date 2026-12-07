# Efficient Tensor-Based Approach to Solving Linear Systems Involving Kronecker Sum of Matrices

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled LaTeX source `Efficient_tensor-based_approach_to_solving_linear_systems_involving_Kronecker_sum_of_matrices.tex` of `arXiv:2410.04026v2`.

### 1. Reversed Matrix Dimensions in Section 3.2 (Line 163)

- **Source location**: `arXiv:2410.04026v2`, Section 3.2 (*Sylvester tensor equation*), line 163–168.
- **Note**: Line 163 declares $\mathbf{A} \in \mathbb{C}^{n_1 \times n_1}$, $\mathbf{B} \in \mathbb{C}^{n_2 \times n_2}$, and $\mathbf{C} \in \mathbb{C}^{n_3 \times n_3}$ for tensors $\mathcal{X}, \mathcal{Y} \in \mathbb{C}^{n_1 \times n_2 \times n_3}$, and then writes
  \[
    (\mathbf{A} \oplus \mathbf{B} \oplus \mathbf{C})\mathbf{x} = \mathbf{y}
    \iff \mathcal{X} \times_3 \mathbf{A} + \mathcal{X} \times_2 \mathbf{B} + \mathcal{X} \times_1 \mathbf{C} = \mathcal{Y}.
  \]
  Because mode-3 contraction $\mathcal{X} \times_3 \mathbf{A}$ multiplies along the third axis of length $n_3$ and mode-1 contraction $\mathcal{X} \times_1 \mathbf{C}$ multiplies along the first axis of length $n_1$ (and by Lemma 3.1, $\mathrm{vec}(\mathcal{X} \times_1 \mathbf{C} \times_2 \mathbf{B} \times_3 \mathbf{A}) = (\mathbf{A} \otimes \mathbf{B} \otimes \mathbf{C})\mathrm{vec}(\mathcal{X})$), $\mathbf{A}, \mathbf{B}, \mathbf{C}$ must have dimensions $n_3 \times n_3$, $n_2 \times n_2$, and $n_1 \times n_1$, respectively (matching Section 4, where $\mathbf{A}^{(3)} \oplus \mathbf{A}^{(2)} \oplus \mathbf{A}^{(1)}$ has $\mathbf{A}^{(i)} \in \mathbb{C}^{n_i \times n_i}$). When $n_1 \ne n_3$, $\mathcal{X} \times_3 \mathbf{A}$ is ill-dimensioned under $\mathbf{A} \in \mathbb{C}^{n_1 \times n_1}$, and even if one swaps $\mathbf{A}$ and $\mathbf{C}$ on the right-hand side to make the mode contractions well-defined, the flattened operators $(\mathbf{A} \oplus \mathbf{B} \oplus \mathbf{C})$ and $\mathcal{X} \mapsto \mathcal{X} \times_3 \mathbf{C} + \mathcal{X} \times_2 \mathbf{B} + \mathcal{X} \times_1 \mathbf{A}$ do not agree.
- **Counterexample**: `Papers.arxiv_2410_04026.sylvesterTensor_reversed_dim_counterexample` (`Papers/arxiv_2410_04026/TensorCalculus.lean`) at $(n_1, n_2, n_3) = (1, 2, 3)$ over $\mathbb{C}$.
- **Formalized statement**: `Papers.arxiv_2410_04026.kroneckerSum3_mulVec_vec3_iff_sylvesterTensor` (`Papers/arxiv_2410_04026/TensorCalculus.lean`), with `A : Matrix (Fin n₃) (Fin n₃) R`, `B : Matrix (Fin n₂) (Fin n₂) R`, and `C : Matrix (Fin n₁) (Fin n₁) R`.

### 2. Complex Conjugation in the Mode-2 Factor of Corollary 4.3 (Lines 252 & 258)

- **Source location**: `arXiv:2410.04026v2`, Section 4.1, Corollary 4.3, equation (4.15) (line 252) and proof (line 258).
- **Note**: Corollary 4.3 specializes Theorem 4.2 from 3rd-order tensors to matrices $\mathbf{X}, \mathbf{Y} \in \mathbb{C}^{n_1 \times n_2}$ using $\mathbf{Y} \times_1 \mathbf{B} = \mathbf{B}\mathbf{Y}$ and $\mathbf{Y} \times_2 \mathbf{C} = \mathbf{Y}\mathbf{C}^T$. Applying those identities to $\mathcal{Y} \times_1 \mathbf{U}^{(1)*} \times_2 \mathbf{U}^{(2)*}$ and $\hat{\mathcal{X}} \times_1 \mathbf{U}^{(1)} \times_2 \mathbf{U}^{(2)}$ yields
  \[
    \mathbf{Y} \times_1 \mathbf{U}^{(1)*} \times_2 \mathbf{U}^{(2)*}
    = \mathbf{U}^{(1)*} \mathbf{Y} (\mathbf{U}^{(2)*})^T
    = \mathbf{U}^{(1)*} \mathbf{Y} \overline{\mathbf{U}^{(2)}},
  \]
  and an outer right factor $(\mathbf{U}^{(2)})^T = (\overline{\mathbf{U}^{(2)}})^*$, rather than the unconjugated $\mathbf{U}^{(1)} (\mathbf{C} \odot (\mathbf{U}^{(1)*} \mathbf{Y} \mathbf{U}^{(2)})) \mathbf{U}^{(2)*}$ printed on line 252. When $\mathbf{U}^{(2)}$ has real entries (such as the real DST-I eigenvector matrix in Section 5.1), $\overline{\mathbf{U}^{(2)}} = \mathbf{U}^{(2)}$ and both formulas coincide; when $\mathbf{U}^{(2)} \in \mathrm{U}(n_2, \mathbb{C})$ has non-real entries, the unconjugated expression does not solve $(\mathbf{A}^{(2)} \oplus \mathbf{A}^{(1)})\mathrm{vec}(\mathbf{X}) = \mathrm{vec}(\mathbf{Y})$.
- **Counterexample**: `Papers.arxiv_2410_04026.corollary1_complex_literal_counterexample` (`Papers/arxiv_2410_04026/NormalKroneckerSolver.lean`), using complex normal $2 \times 2$ matrices $\mathbf{A}^{(1)}, \mathbf{A}^{(2)}$ with unitary eigenvectors $\mathbf{U}^{(1)} = \mathbf{I}_2$, $\mathbf{U}^{(2)} = \frac{1}{5}\begin{pmatrix} 3 & 4i \\ 4i & 3 \end{pmatrix}$, and positive eigenvalues $\lambda^{(1)} = (1, 2)$, $\lambda^{(2)} = (1, 3)$.
- **Formalized statement**: `Papers.arxiv_2410_04026.normalKroneckerSum2_solve_iff` and `Papers.arxiv_2410_04026.normalKroneckerSum2_solve_of_isStarNormal` (`Papers/arxiv_2410_04026/NormalKroneckerSolver.lean`), together with the real-orthogonal specialization `Papers.arxiv_2410_04026.normalKroneckerSum2_solve_real_iff`.

### 3. Mode-2 Upper-Triangular Factor Typo and Complex Conjugation in Corollary 4.7 (Lines 394–402)

- **Source location**: `arXiv:2410.04026v2`, Section 4.2, Corollary 4.7, lines 394–402.
- **Note**: Line 401 prints the two-factor recursive step as
  \[
    \mathcal{K}_{j+1} = \mathbf{C} \odot \bigl(\tilde{\mathbf{T}}^{(1)} \mathcal{K}_j + \mathcal{K}_j \tilde{\mathbf{T}}^{(1)T}\bigr),
  \]
  repeating $\tilde{\mathbf{T}}^{(1)T}$ in the second summand instead of $\tilde{\mathbf{T}}^{(2)T}$ (note that Section 5.3, Step 5 on line 625 writes the intended $\tilde{\mathbf{T}}^{(2)T}$). When $n_1 \ne n_2$, $\mathcal{K}_j \tilde{\mathbf{T}}^{(1)T}$ does not have conformable dimensions; even for square systems $n_1 = n_2$ over $\mathbb{R}$, using $\tilde{\mathbf{T}}^{(1)T}$ fails whenever $\tilde{\mathbf{T}}^{(1)} \ne \tilde{\mathbf{T}}^{(2)}$. In addition, over $\mathbb{C}$ the same mode-2 conjugation $\overline{\mathbf{U}^{(2)}}$ (`U₂.map star`) from Corollary 4.3 applies to lines 394 and 400.
- **Counterexample**: `Papers.arxiv_2410_04026.corollary2_literal_counterexample` (`Papers/arxiv_2410_04026/GeneralKroneckerSolver.lean`), on a real $2 \times 2$ upper-triangular system with $\mathbf{U}^{(1)} = \mathbf{U}^{(2)} = \mathbf{I}_2$, $\mathbf{T}^{(1)} = \mathbf{I}_2$, and $\mathbf{T}^{(2)} = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$.
- **Formalized statement**: `Papers.arxiv_2410_04026.generalKroneckerSum2_solve_iff`, `Papers.arxiv_2410_04026.generalKroneckerSum2_solve_real_iff`, and `Papers.arxiv_2410_04026.generalKroneckerSum2_solve_of_schur` (`Papers/arxiv_2410_04026/GeneralKroneckerSolver.lean`).

### 4. Kronecker-Sum Slot Order in Section 5.3 (Line 598)

- **Source location**: `arXiv:2410.04026v2`, Section 5.3, equation (5.46) (line 598) and Steps 1–7 (lines 621–627).
- **Note**: Equation (5.46) prints $(\mathbf{A}_1 \oplus \mathbf{A}_2)\mathbf{u} = \mathbf{b}$ with $\mathbf{A}_1$ and $\mathbf{A}_2$ in the opposite Kronecker-sum slot order from Section 4 ($\mathbf{A}^{(2)} \oplus \mathbf{A}^{(1)}$), whereas Steps 1–7 (lines 621–627) apply $\mathbf{A}^{(1)}$ on mode 1 and $\mathbf{A}^{(2)}$ on mode 2 (solving $(\mathbf{A}_2 \oplus \mathbf{A}_1)\mathrm{vec}(\mathbf{X}) = \mathrm{vec}(\mathbf{Y})$ in the convention of Corollary 4.7). Both operators coincide in the symmetric parameter regime $c_1 = c_2 = 1$ stated on line 590. In addition, Step 5 (line 625) prints $\tilde{\mathbf{T}}^{(2)T}$ as intended (unlike line 401 of Corollary 4.7), and over $\mathbb{C}$ Steps 4 and 6 use $\overline{\mathbf{U}^{(2)}}$ (`U₂.map star`) as in `generalMatrixSolver2`.
- **Formalized statement**: `Papers.arxiv_2410_04026.convDiff2DOp`, `Papers.arxiv_2410_04026.convDiff2DSolver_solve_iff`, `Papers.arxiv_2410_04026.convDiff2D_solve_of_schur`, and `Papers.arxiv_2410_04026.convDiff2DOp_eq_of_c_eq` (`Papers/arxiv_2410_04026/ConvectionDiffusionApplication.lean`).

## Source & Attribution

- **Title**: *Efficient tensor-based approach to solving linear systems involving Kronecker sum of matrices*
- **Author(s)**: Ahmad Y. Al-Dweik, Abdallah Sayyed-Ahmad
- **Copyright**: Copyright © 2025 Ahmad Y. Al-Dweik, Abdallah Sayyed-Ahmad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.04026 (`arXiv:2410.04026v2`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes `arXiv:2410.04026v2` in Lean 4 inside `namespace Papers.arxiv_2410_04026` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` or open-conjecture hypotheses:

- **Sections 2 & 3 (Tensor operations, vectorization, and Sylvester equations)**: Column-stacking vectorization, Kronecker products and sums, Hadamard products, multiway outer products, $n$-mode contractions, vectorization compatibility identities, and the equivalences between Kronecker-sum linear systems and matrix/tensor Sylvester equations.
- **Section 4.1 (Normal matrices)**: Diagonal Kronecker-sum inversion (Lemma 4.1), closed-form three-factor tensor solver (Theorem 4.2), and two-factor matrix solver (Corollary 4.3), both for given unitary eigendecompositions over arbitrary fields with involution and unconditionally over $\mathbb{C}$ via the spectral theorem for normal matrices (`IsStarNormal`).
- **Section 4.2 (General matrices)**: Upper-triangular splitting $T^{(i)} = \Lambda^{(i)} + \tilde{T}^{(i)}$, strict upper-triangularity under column-major reindexing and nilpotency bound $d \le n_1 n_2 n_3$ for $N = (\Lambda^{(3)} \oplus \Lambda^{(2)} \oplus \Lambda^{(1)})^{-1}(\tilde{T}^{(3)} \oplus \tilde{T}^{(2)} \oplus \tilde{T}^{(1)})$ (Lemma 4.4), recursive nilpotent tensor solver (Theorem 4.5), exact truncation at the nilpotency class and $d$-factor multi-mode generalization (Remark 4.6), and the two-factor Schur matrix recursion (Corollary 4.7).
- **Sections 5.1 & 5.2 (2D and 3D discrete Dirichlet Poisson equations)**: Explicit six-step solvers built on the discrete sine transform (`Matrix.dstOneMatrix`) and Dirichlet Laplacian eigenvalues (`Matrix.poissonTridiagEig`), outer-product representations (Remark 5.1), exact arithmetic operation counts from Tables 1 and 2 ($8N^3 - N^2$ and $12N^4 - 2N^3$), and verification of the manufactured 2D Poisson benchmark $u(x, y) = \sin(10\pi x)\sin(10\pi y)$ on $[-1, 1]^2$.
- **Section 5.3 (2D steady-state convection–diffusion equation)**: Fromm's non-symmetric convection stencil $B_N$, exact sum-of-squares identity $B_N + B_N^T = D_2^T D_2$ via the $(N+2)\times N$ second-difference matrix $D_2$, strict coercivity of $A_i = (\nu/h^2) T_N + (c_i/(4h)) B_N$ for $\nu > 0, c_i \ge 0, h > 0$, strict positivity $\mathrm{Re}(\lambda) > 0$ of every complex Schur eigenvalue (hence $\lambda_i^{(1)} + \lambda_j^{(2)} \ne 0$ unconditionally), exactness and uniqueness of the seven-step Schur solver, and verification of the manufactured solution $u(x, y) = 16(x - x^2)(y - y^2)$ on $[0, 1]^2$. Empirical timing and relative-error plots (Figures 1–3) are numerical illustrations and are not separate theorems.

Minor index, transpose, and complex-conjugation discrepancies in the compiled preprint (`arXiv:2410.04026v2`)—together with compiling counterexamples and amended statements—are documented in `## Formalization Notes`. In Section 5.3 (line 598), equation (5.46) writes $(A_1 \oplus A_2) u = b$ while Steps 1–7 apply $A_1$ on mode 1 and $A_2$ on mode 2 (solving $(A_2 \oplus A_1)\mathrm{vec}(X) = \mathrm{vec}(Y)$ in the convention of Corollary 4.7); both operators coincide in the symmetric parameter regime $c_1 = c_2 = 1$ stated on line 590 (`convDiff2DOp_eq_of_c_eq`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2410.04026v2`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Definitions 2.1–2.6, Remarks 2.7–2.9) | `Papers/arxiv_2410_04026/TensorCalculus.lean` | `Tensor3`, `vec3`, `colMajorVec3`, `hadamard3`, `outerProd3`, `tensorOuterProd`, `mode1Prod`, `mode2Prod`, `mode3Prod`, `vec_mul_mul_eq_transpose_kronecker_mulVec`, `vec_hadamard_eq_mul`, `vec_vecMulVec_eq_kronecker` |
| Section 3 (Lemma 3.1, §3.1–§3.2) | `Papers/arxiv_2410_04026/TensorCalculus.lean` | `vec3_mode3Prod_mode2Prod_mode1Prod`, `colMajorVec3_mode3Prod_mode2Prod_mode1Prod`, `kroneckerSum_mulVec_vec_iff_sylvester`, `kroneckerSum3_mulVec_vec3_iff_sylvesterTensor` |
| Section 4.1 (Lemma 4.1, Theorem 4.2, Corollary 4.3) | `Papers/arxiv_2410_04026/TensorCalculus.lean`, `Papers/arxiv_2410_04026/NormalKroneckerSolver.lean` | `inv_kroneckerSum3_diagonal`, `normalTensorSolver3`, `normalKroneckerSum3_solve_iff`, `normalKroneckerSum3_solve_of_isStarNormal`, `normalMatrixSolver2`, `normalKroneckerSum2_solve_iff`, `normalKroneckerSum2_solve_real_iff`, `normalKroneckerSum2_solve_of_isStarNormal` |
| Section 4.2 (Lemma 4.4, Theorem 4.5, Remark 4.6, Corollary 4.7) | `Papers/arxiv_2410_04026/UpperTriangularKronecker.lean`, `Papers/arxiv_2410_04026/GeneralKroneckerSolver.lean`, `Papers/arxiv_2410_04026/NModeKroneckerSolver.lean` | `inv_kroneckerSum3_upperTriangular`, `generalTensorK`, `generalTensorSolver3`, `generalKroneckerSum3_solve_iff`, `generalKroneckerSum3_solve_of_schur`, `sylvesterTensor_existsUnique_iff`, `sylvester_existsUnique_iff`, `generalTensorK_eq_zero_of_le`, `generalTensorSolver3_truncate_of_nilpotencyClass_le`, `nModeKroneckerSum_solve_iff`, `nModeKroneckerSum_solve_of_schur`, `generalMatrixK2`, `generalMatrixSolver2`, `generalKroneckerSum2_solve_iff`, `generalKroneckerSum2_solve_of_schur` |
| Sections 5.1 & 5.2 (2D & 3D Discrete Poisson, Remark 5.1, Tables 1 & 2) | `Papers/arxiv_2410_04026/PoissonApplications.lean` | `poisson2DOp`, `poisson2DSolver`, `poisson2DSolver_solve_iff`, `poisson2DSolver_unique`, `poissonEig_eq_outer`, `dstOneMatrix_eq_outer`, `poisson2DOpCount_eq`, `poisson3DOp`, `poisson3DSolver`, `poisson3DSolver_solve_iff`, `poisson3DSolver_unique`, `poisson3DOpCount_eq`, `manufacturedPoisson2DSol_laplacian` |
| Section 5.3 (2D Steady-State Convection–Diffusion) | `Papers/arxiv_2410_04026/ConvectionDiffusionApplication.lean` | `frommConvection`, `frommConvection_add_transpose_eq`, `frommConvectionOp_quadratic_pos`, `re_diag_schur_frommConvectionOp_pos`, `frommConvectionOp_schur_diag_sum_ne_zero`, `convDiff2D_solve_of_schur`, `convDiff2DSolver_solve_iff`, `convDiff2D_real_iff_convDiff2DStepX`, `manufacturedConvDiffSol_pde` |
