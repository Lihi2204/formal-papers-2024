# Tensor-Based Empirical Interpolation Method and Model Reduction (`arXiv:2410.21770`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer to `template.tex` (`arXiv:2410.21770`). For each typographical or indexing discrepancy, the formalization provides both a formal counterexample on concrete matrices satisfying all standing assumptions and a sharp amended theorem.

### 1. Section 2, Definition 1 (Eq. (6)): Matrix Display Dimensions and Packing Order

- **Source statement**: Definition 1 defines the masking operator $M : \mathbb{R}^{n_1 \times n_2} \to \mathbb{R}^{m_1 \times m_2}$, while Eq. (6) displays $M(X)$ with $m_2$ rows of length $m_1$:
  $$M(X) = \begin{bmatrix} x_{i_1 j_1} & \dots & x_{i_{m_1} j_{m_1}} \\ \vdots & \ddots & \vdots \\ x_{i_{(m_2-1)m_1+1} j_{(m_2-1)m_1+1}} & \dots & x_{i_{m_1 m_2} j_{m_1 m_2}} \end{bmatrix},$$
  which has dimensions $m_2 \times m_1$ and row-major packing rather than column-major $m_1 \times m_2$ packing required by $\operatorname{vec}(MX) = P^T \operatorname{vec}(X)$ in Eq. (7).
- **Counterexample**: When $(m_1, m_2) = (2, 3)$, the displayed matrix has shape $3 \times 2 \neq 2 \times 3$. When $m_1 = m_2 = n_1 = n_2 = 2$, on $X = E_{01}$ and distinct grid points $\mathrm{finProdFinEquiv}^{-1}$, the row-major $2 \times 2$ display differs from `maskOp pts X` and violates Eq. (7) (`Papers.arxiv_2410_21770.definition1_display_counterexample` in [`TensorOperators.lean`](Papers/arxiv_2410_21770/TensorOperators.lean)).
- **Formalized statement**: Column-major packing into `Matrix (Fin m₁) (Fin m₂) ℝ` (`Papers.arxiv_2410_21770.maskOp`, matching `Matrix.matrixMask` and `Papers.arxiv_2410_21770.vec_maskOp_eq_transpose_mulVec`).

### 2. Section 2.2, Lemma 1: Factor Order and Transpose in Bilinear Contraction

- **Source statement**: For $T X = \sum_{i=1}^{m_1} \sum_{j=1}^{m_2} \langle X, v_1^{(i)} \otimes v_2^{(j)} \rangle u_1^{(i)} \otimes u_2^{(j)}$, Lemma 1 writes
  $$T X = U_1 V_2 X V_1^T U_2^T.$$
- **Counterexample**: When $m_1 \neq m_2$, $V_2 X$ is not conformable ($V_2 \in \mathbb{R}^{m_2 \times r_2}$, $X \in \mathbb{R}^{m_1 \times m_2}$). When $m_1 = m_2 = n_1 = n_2 = 2$, taking orthonormal $U_1 = U_2 = V_1 = I_2$, $V_2 = \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$, and $X = \begin{bmatrix} 1 & 2 \\ 3 & 4 \end{bmatrix}$ gives $(T X)_{0,0} = 2 \neq 3 = (U_1 V_2 X V_1^T U_2^T)_{0,0}$ (`Papers.arxiv_2410_21770.lemma1_unrepaired_counterexample` in [`TensorOperators.lean`](Papers/arxiv_2410_21770/TensorOperators.lean)).
- **Formalized statement**: $T X = U_1 V_1^T X V_2 U_2^T$ (`Papers.arxiv_2410_21770.bilinearModeOp_eq_mul`).

### 3. Section 3.1, Theorem 1: Column Indexing of Collapsed Selectors $P_3^T$ and $P_4^T$

- **Source statement**: Theorem 1 writes $P_1^T \otimes_{kr} P_2^T = P_3^T \otimes_k P_4^T$ with 1-based column slices $P_3^T(:, i) = P_1^T(:, i \cdot m_2 + 1)$ and $P_4^T(:, j) = P_1^T(:, j)$ for $1 \le i \le m_1$, $1 \le j \le m_2$.
- **Counterexample**: At $i = m_1$, $i \cdot m_2 + 1 > m_1 m_2$ exceeds the column dimension of $P_1^T$; for $i < m_1$ it selects the start of block $i+1$ rather than block $i$; and $P_4^T$ references row selector $P_1^T$ rather than column selector $P_2^T$ (`Papers.arxiv_2410_21770.theorem1_unrepaired_counterexample` in [`TeimSelection.lean`](Papers/arxiv_2410_21770/TeimSelection.lean)).
- **Formalized statement**: $P_3^T(:, i) = P_1^T(:, (i - 1) m_2 + 1)$ and $P_4^T(:, j) = P_2^T(:, j)$ in 1-based indexing (`Papers.arxiv_2410_21770.teim_khatriRao_eq_kronecker`).

### 4. Section 3.1, Theorem 3, Part 1: Ambient vs. Reduced Commutation Matrix

- **Source statement**: Part 1 of Theorem 3 writes
  $$\operatorname{vec}(M(\mathcal{U} X)) = (P^T (P_6 U_2) \otimes_k (P_5 U_1)) \operatorname{vec}(X)$$
  with $P = P_{n_1 n_2}$.
- **Counterexample**: Whenever $(n_1, n_2) \neq (m_1, m_2)$, $P_{n_1 n_2}^T$ has size $(n_1 n_2) \times (n_1 n_2)$ and is not conformable with $(P_6 U_2) \otimes_k (P_5 U_1) \in \mathbb{R}^{(m_1 m_2) \times (m_1 m_2)}$. Even when $(n_1, n_2) = (m_1, m_2) = (2, 3)$ with $U_1 = I_2$ and $U_2 = I_3$, $P_{2,3}^T = P_{3,2} \neq P_{3,2}^T = P_{m_2 m_1}^T$ (`Papers.arxiv_2410_21770.theorem3_part1_unrepaired_counterexample` in [`TwoDimDeim.lean`](Papers/arxiv_2410_21770/TwoDimDeim.lean)).
- **Formalized statement**: $\operatorname{vec}(M(\mathcal{U} X)) = (P_{m_2 m_1}^T ((P_6 U_2) \otimes_k (P_5 U_1))) \operatorname{vec}(X)$, matching Eq. (28) of the paper's proof (`Papers.arxiv_2410_21770.vec_maskOp_tensorPodSynthesisOp_twoDimDeim`).

### 5. Section 3.3 (Computational Complexity): Evaluation-Direction Inequality

- **Source statement**: Section 3.3 states that when $m_1 < m_2$, left-to-right evaluation of Eq. (29) ($\mathcal{O}(n_1 n_2 m_2 + n_1 m_1 m_2)$) requires fewer operations than right-to-left evaluation ($\mathcal{O}(n_1 n_2 m_1 + n_2 m_1 m_2)$).
- **Counterexample**: When $n_1 = n_2 = n > 0$, $(n^2 m_2 + n m_1 m_2) - (n^2 m_1 + n m_1 m_2) = n^2 (m_2 - m_1)$, so left-to-right is strictly cheaper iff $m_2 < m_1$ (for example, at $n_1 = n_2 = 10$, $m_1 = 2 < 4 = m_2$, right-to-left requires $280$ multiplications while left-to-right requires $480$: `Papers.arxiv_2410_21770.complexity_direction_counterexample` in [`TwoDimDeim.lean`](Papers/arxiv_2410_21770/TwoDimDeim.lean)).
- **Formalized statement**: Exact equivalence `teimOnlineMulCountLR n n m₁ m₂ < teimOnlineMulCountRL n n m₁ m₂ ↔ m₂ < m₁` for $n > 0$ (`Papers.arxiv_2410_21770.teimOnlineMulCountLR_lt_RL_iff`, and analogously `Papers.arxiv_2410_21770.teimMatrixOdeOnlineCostLR_lt_RL_iff` in Section 4.2).

### 6. Appendix B, Eq. (37): Right-Factor Projection $V V^T$

- **Source statement**: Eq. (37) writes the tensor orthogonal projection onto $\{u_i \otimes v_j\}_{i=1,j=1}^{m_1,m_2}$ as
  $$\hat{A}(t) = U U^T A(t) V^T V.$$
- **Counterexample**: For orthonormal basis matrices $U \in \mathbb{R}^{n_1 \times m_1}$ and $V \in \mathbb{R}^{n_2 \times m_2}$, $V^T V = I_{m_2} \in \mathbb{R}^{m_2 \times m_2}$ is not conformable on the right of $A(t) \in \mathbb{R}^{n_1 \times n_2}$ whenever $m_2 \neq n_2$, and on $n_1 = n_2 = 2$ with $2 \times 1$ orthonormal columns $U = [1, 0]^T$ and $V = [0, 1]^T$, padding $V$ with a zero column gives $U U^T A (V_{\mathrm{pad}}^T V_{\mathrm{pad}}) = 0 \neq A = U U^T A V V^T$ for $A = E_{01}$ (`Papers.arxiv_2410_21770.appendixB_unrepaired_counterexample` in [`TensorProjectionError.lean`](Papers/arxiv_2410_21770/TensorProjectionError.lean)).
- **Formalized statement**: $\hat{A}(t) = U U^T A(t) V V^T$ (`Papers.arxiv_2410_21770.tensorOrthProjApprox_eq_mul_proj`).

## Source & Attribution

- **Title**: *Tensor-based empirical interpolation method and its application in model reduction*
- **Author(s)**: Brij Nandan Tripathi, Hanumant Singh Shekhawat, Seip Weiland
- **Copyright**: Copyright © 2024 Brij Nandan Tripathi, Hanumant Singh Shekhawat, Seip Weiland (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.21770 (`arXiv:2410.21770v2`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization establishes the mathematical definitions, operator factorizations, greedy index-selection equivalences, a priori error bounds, complexity analyses, benchmark function properties, and 2D Allen–Cahn model operators of `arXiv:2410.21770` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero unproven conjectures.

- **Formalized under standard Lean axioms**:
  - Vectorization, column-wise unstacking, diagonal extraction (`vecd`), matrix masking (`M`), Khatri–Rao operator representation (`M 𝒰`), and explicit operator inverse `(M 𝒰)⁻¹` (Sections 1.1 & 2, Definition 1, Lemma 1, Corollary 1, Lemma 2, Lemma 3).
  - Vectorized Khatri–Rao TEIM approximation, Appendix A 1D DEIM selector invertibility, Algorithm 1 (`TEIM`) greedy point selection, rank-one outer-product argmax separation (Lemma 4), and rectangular-grid collapse (Theorem 1).
  - Algorithm 2 (`2D-DEIM`) selector equivalence (Theorem 2), Kronecker commutation permutation matrix (Definition 2), Kronecker factorization of forward and inverse masked synthesis operators (Theorem 3), fast two-sided matrix TEIM approximation with a priori Frobenius error bound (Section 3.2), online multiplication complexity counts (Section 3.3, Table 1), and four-/two-block orthogonal remainder decompositions (Section 3.4).
  - Relative average Frobenius norm error, parameterized 2D benchmark kernels and snapshot nonvanishing (Section 4.1, Examples 1–2), and tensor/vector orthogonal projection with Frobenius best-approximation optimality (Appendix B).
  - Semi-linear matrix differential equation, Galerkin projection, TEIM-reduced matrix ODE, hyper-reduction equivalence, continuous-time a priori Frobenius Gronwall trajectory error bound (Section 4.2), Kronecker-sum vector ODE equivalence (Section 4.3), online/offline Runge–Kutta complexity counts and dominance criteria (Tables 4 & 5), and the `30 × 30` 2D Allen–Cahn finite-difference instantiation (Section 4.2.1).
- **Outside formal scope**:
  - Numerical experiments and empirical Runge–Kutta error tables/plots (the numerical experiment error tables and HOSVD/SVD basis figures), as well as floating-point numerical integration runs.
- **Discrepancies documented in `## Formalization Notes`**:
  - Six small formula/indexing typos identified during formalization (in Definition 1 / Eq. (6) display, Lemma 1, Theorem 1, Theorem 3 Part 1, Section 3.3 evaluation-direction inequality, and Appendix B Eq. (37)) are paired with formal counterexamples and sharp amended statements.

## Module Organization

### Paper Formalization Modules (`namespace Papers.arxiv_2410_21770`)

| Paper Section / Topic | Module | Key Declarations |
|:--- |:--- |:--- |
| Root export | [`Papers/arxiv_2410_21770.lean`](Papers/arxiv_2410_21770/) | Exports all six paper modules |
| §§1.1–2, Def. 1, Lemmas 1–3, Cor. 1 | [`TensorOperators.lean`](Papers/arxiv_2410_21770/TensorOperators.lean) | `vecd`, `vecUnstack`, `podBasisSynthesisOp`, `maskOp`, `obliqueMaskProjector`, `orderThreeModalTensor`, `bilinearModeOp_eq_mul`, `tensorPodSynthesisOp_eq_mul`, `vec_maskOp_tensorPodSynthesisOp`, `invMaskSynthesisOp`, `vec_invMaskSynthesisOp` |
| §3, Alg. 1 (`TEIM`), App. A, Lemma 4, Thm. 1 | [`TeimSelection.lean`](Papers/arxiv_2410_21770/TeimSelection.lean) | `teimVecApprox`, `maskOp_teimVecApprox`, `deimRowSelector`, `isUnit_deimRowSelector_mul`, `teimAlgorithmPoints`, `isUnit_maskedSynthesisMatrix_teim`, `outerProduct_firstArgmax`, `teim_khatriRao_eq_kronecker` |
| §3.1 Alg. 2 (`2D-DEIM`), Def. 2, Thms. 2–3, §§3.2–3.4 | [`TwoDimDeim.lean`](Papers/arxiv_2410_21770/TwoDimDeim.lean) | `twoDimDeimRowSelector`, `teim_eq_twoDimDeim`, `commutationPermMatrix`, `vec_maskOp_tensorPodSynthesisOp_twoDimDeim`, `vec_invMaskSynthesisOp_twoDimDeim`, `teimMatrixApprox`, `teimMatrixApprox_frobenius_error_bound`, `teimOnlineMulCountLR_lt_RL_iff`, `teimFourBlockDecomp`, `deimTwoBlockDecomp` |
| §4.1 Error Metric, Examples 1–2, App. B | [`TensorProjectionError.lean`](Papers/arxiv_2410_21770/TensorProjectionError.lean) | `relAvgFrobeniusError`, `relAvgFrobeniusError_teim_le`, `example1SnapshotMatrix_frobNorm_pos`, `example2SnapshotMatrix_frobNorm_pos`, `tensorOrthProjApprox_eq_mul_proj`, `tensorOrthProjApprox_best_approx` |
| §§4.2–4.3 Semi-Linear Matrix & Vector ODEs | [`MatrixDifferentialReduction.lean`](Papers/arxiv_2410_21770/MatrixDifferentialReduction.lean) | `fomMatrixRhs`, `galerkinMatrixRhs_eq_proj`, `teimReducedMatrixRhs_eq_galerkin_teim`, `teim_matrix_ode_frobenius_error_bound`, `kroneckerSystemMatrix_mulVec_vec`, `teimReducedVecRhs_eq_vec_teimReducedMatrixRhs` |
| §§4.2–4.3 Tables 4–5 & §4.2.1 2D Allen–Cahn | [`ComplexityAndAllenCahn.lean`](Papers/arxiv_2410_21770/ComplexityAndAllenCahn.lean) | `teimMatrixOdeOnlineCostLR_lt_vecOdeOnlineCost`, `tensorPodOfflineCost_lt_svdPodOfflineCost_iff`, `teimMatrixOfflineTotalCost_lt_podDeimOfflineTotalCost`, `allenCahnNonlinearity`, `allenCahnInit`, `allenCahn_teim_nonvacuous` |

### Reusable Mathematical Library Modules (`PaperLib`)

| Library Area & Topic | Module | Key Declarations |
|:--- |:--- |:--- |
| Column-wise Khatri–Rao product | [`PaperLib/LinearAlgebra/Matrix/KhatriRao.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/KhatriRao.lean) | `Matrix.khatriRao`, `Matrix.mul_khatriRao`, `Matrix.transpose_khatriRao_mulVec_vec`, `Matrix.kroneckerComm_mul_khatriRao` |
| Matrix masking & bilinear tensor operators | [`PaperLib/NumericalAnalysis/ModelReduction/TensorDeim.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/ModelReduction/TensorDeim.lean) | `Matrix.matrixMask`, `Matrix.tensorSynthesisOp`, `Matrix.tensorBilinearOp_eq_mul`, `Matrix.tensorOrthProj`, `Matrix.weightedFrobeniusNorm_sub_tensorOrthProj_le` |
| Deterministic tie-breaking 1D DEIM | [`PaperLib/NumericalAnalysis/ModelReduction/DeterministicDeim.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/ModelReduction/DeterministicDeim.lean) | `Matrix.deimFirstArgmax`, `Matrix.deimFirstArgmaxMat_vecMulVec`, `Matrix.deimFirstIndices`, `Matrix.deimFirstIndices_injective`, `Matrix.isUnit_transpose_deimSelectionMatrix_mul_deimFirstIndices` |
| Rectangular-grid theorem for greedy TEIM | [`PaperLib/NumericalAnalysis/ModelReduction/TensorDeimGrid.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/ModelReduction/TensorDeimGrid.lean) | `Matrix.teimIndicesPrefix`, `Matrix.teimIndices`, `Matrix.teimIndices_eq_prod`, `Matrix.teimIndices_fst_eq`, `Matrix.teimIndices_snd_eq` |
| Kronecker factorization & two-sided TEIM error | [`PaperLib/NumericalAnalysis/ModelReduction/TensorDeimFactor.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/ModelReduction/TensorDeimFactor.lean) | `Matrix.teimCommMatrix`, `Matrix.teimMaskMatrix_eq`, `Matrix.isUnit_teimMaskMatrix`, `Matrix.teimInterp`, `Matrix.weightedFrobeniusNorm_sub_teimInterp_le`, `Matrix.teimInterp_block_decomp` |
