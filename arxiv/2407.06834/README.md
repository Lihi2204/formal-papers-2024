# Efficient Nonlocal Linear Image Denoising: Bilevel Optimization with Nonequispaced Fast Fourier Transform and Matrix-Free Preconditioning

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of **`arXiv:2407.06834v2`** under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record five minor typographical and standing-hypothesis discrepancies encountered while formalizing `arXiv:2407.06834v2` (*"Efficient nonlocal linear image denoising: Bilevel optimization with Nonequispaced Fast Fourier Transform and matrix-free preconditioning"* by Andrés Miniguano-Trujillo, John W. Pearson, and Benjamin D. Goddard), together with their formal Lean 4 witnesses and amended statements in `namespace Papers.arxiv_2407_06834`.

---

### 1. First-Row Normalization of $Q^{-1}$ and Transformed Coordinates in Section 4.1

- **Source location**: `ex_article.tex`, lines 504–512 (Section 4.1, `arXiv:2407.06834v2`).
- **Statement in source**:
  1. In lines 507–511, to verify that the upper-right vector $\mathbf{b}_1 = (\langle A\mathbf{q}_i, \mathbf{r}_1^\dagger \rangle)_{i \in \llbracket 2,n \rrbracket}$ vanishes when $A$ is Hermitian, the text writes that $\langle \mathbf{v}, \mathbf{r}_1^\dagger \rangle = 1$ and orthogonality of $\mathbf{v}^\perp$ imply $\mathbf{r}_1 = \|\mathbf{v}\|^{-1} \mathbf{v}^\dagger$.
  2. In line 504, when solving $\mathsf{A}_Q \mathbf{x} = Q^{-1}\mathbf{f} = \mathbf{g}$ with $\mathbf{u} = Q\mathbf{x}$, the text writes $\mathbf{u}_{2:n} = B_2^{-1}\mathbf{g}_{2:n}$ and $u_1 = \lambda^{-1}[g_1 - \mathbf{b}_1 \mathbf{u}_{2:n}]$.
- **Note**:
  1. For $\mathbf{v}$ with $\|\mathbf{v}\|_2 \neq 1$, $(\|\mathbf{v}\|^{-1}\mathbf{v}^\dagger)\mathbf{v} = \|\mathbf{v}\|_2 \neq 1$; the unique first row of $Q^{-1}$ satisfying $\mathbf{r}_1 \mathbf{v} = 1$ and $\mathbf{r}_1 \mathbf{q}_i = 0$ ($i \ge 2$) carries the squared Euclidean norm $\mathbf{r}_1 = \|\mathbf{v}\|_2^{-2}\mathbf{v}^\dagger$. Because replacing $\|\mathbf{v}\|^{-1}$ by $\|\mathbf{v}\|^{-2}$ is a nonzero scalar factor, $\langle A\mathbf{q}_i, \mathbf{r}_1^\dagger \rangle = \|\mathbf{v}\|_2^{-2}\lambda \langle \mathbf{q}_i, \mathbf{v}\rangle = 0$ and the block-diagonalization $\mathbf{b}_1 = \mathbf{0}$ hold unchanged.
  2. In the decoupled triangular system $\mathsf{A}_Q \mathbf{x} = \mathbf{g}$, the block formulas $x_1 = \lambda^{-1}(g_1 - \mathbf{b}_1 \mathbf{x}_{2:n})$ and $\mathbf{x}_{2:n} = B_2^{-1}\mathbf{g}_{2:n}$ determine the transformed coordinates $\mathbf{x} = (x_1, \mathbf{x}_{2:n}^\top)^\top$, from which the original solution is recovered via $\mathbf{u} = Q\mathbf{x}$.
- **Formal Lean witnesses and amended theorems** (`Papers/arxiv_2407_06834/ChangeOfBasis.lean`):
  - Counterexample witness to $\|\mathbf{v}\|^{-1}\mathbf{v}^\dagger$: `inv_row_zero_ne_inv_norm_smul_witness` (on $Q = \begin{bsmallmatrix} 1 & 1 \\ 1 & -1 \end{bsmallmatrix}$ with $\mathbf{v} = (1, 1)^\top$, $(Q^{-1})_{1,:} = (1/2, 1/2) = \|\mathbf{v}\|_2^{-2}\mathbf{v}^\dagger \neq (1/\sqrt{2}, 1/\sqrt{2}) = \|\mathbf{v}\|_2^{-1}\mathbf{v}^\dagger$).
  - Counterexample witness to $\mathbf{u}_{2:n} = B_2^{-1}\mathbf{g}_{2:n}$: `decoupled_original_tail_ne_witness` (on $A = \begin{bsmallmatrix} 2 & -1 \\ -1 & 2 \end{bsmallmatrix}$, $Q = \begin{bsmallmatrix} 1 & 1 \\ 1 & -1 \end{bsmallmatrix}$, and $\mathbf{v} = \mathbf{u} = \mathbf{f} = (1, 1)^\top$, where $\mathbf{u}_{2:2} = (1) \neq (0) = B_2^{-1}\mathbf{g}_{2:2}$).
  - Amended statements: `inv_row_zero_eq_inv_norm_sq_smul_star`, `similarityTransform_zero_succ_of_isHermitian`, and `mulVec_mul_eq_iff_decoupled`.

---

### 2. Tail Index Range in the Adjoint Cumulative Sum $\mathrm{SCS}_{\downarrow}$ in Section 4.1

- **Source location**: `ex_article.tex`, lines 1094–1114 (Section 4.1, `arXiv:2407.06834v2`).
- **Statement in source**: Line 1099 defines the adjoint shifted cumulative sum as
  $$\mathrm{SCS}_{\downarrow}(\mathbf{x}) \coloneqq \left[\sum_{j=1}^n x_j \;\middle|\; \left(\sum_{j=1}^{i-1} x_j\right)_{i \in \llbracket 2, n-1 \rrbracket}\right]^\top,$$
  and lines 1105–1113 take the Hadamard product of an $n$-vector with $\mathrm{SCS}_{\downarrow}(\overline{\mathbf{v}} \circ \mathbf{x})$ to compute $U^\dagger \mathbf{x}$.
- **Note**: Indexing the tail over $i \in \llbracket 2, n-1 \rrbracket$ yields only $1 + (n - 2) = n - 1$ components rather than an $n$-vector. Since $\mathrm{SCS}_{\uparrow}(\mathbf{x}) = [\mathbf{1}_n \mid \mathrm{Triu}_0(\mathbf{1}_{n,n-1})] \mathbf{x}$ maps $\mathbb{F}^n \to \mathbb{F}^n$, its adjoint $[\mathbf{1}_n \mid \mathrm{Triu}_0(\mathbf{1}_{n,n-1})]^\top \mathbf{x}$ maps $\mathbb{F}^n \to \mathbb{F}^n$ with tail index range $i \in \llbracket 2, n \rrbracket$, whose $n$-th entry is $\sum_{j=1}^{n-1} x_j$.
- **Formal Lean witness and amended theorems** (`Papers/arxiv_2407_06834/UnitaryBasis.lean`):
  - Non-vanishing $n$-th component witness: `scsDown_last_nonzero_witness` (for $n = 3$ and $\mathbf{x} = (1, 2, 4)^\top$, $(\mathrm{SCS}_{\downarrow}(\mathbf{x}))_3 = x_1 + x_2 = 3 \neq 0$).
  - Amended statements: `scsDown`, `scsDown_last`, `conjTranspose_upperOnesBlock_mulVec`, and `conjTranspose_unitaryBasisMatrix_mulVec`.

---

### 3. Connectedness vs. Indefiniteness of the Affinity Matrix $\Gamma$ in Section 4.2

- **Source location**: `ex_article.tex`, lines 1136–1140 and the footnote at line 1140 (Section 4.2, `arXiv:2407.06834v2`).
- **Statement in source**: Line 1136 assumes that $\Gamma \in \mathbb{R}^{n \times n}$ is an indefinite symmetric matrix with entries in $[0, 1]$, zero diagonal, and at least one strictly positive off-diagonal entry per row. The first bullet on line 1140 writes that these assumptions imply that $L = \mathrm{diag}(\eta) - \Gamma$ is the graph Laplacian of a connected graph, while the footnote at line 1140 notes that in the disconnected case the theory applies to each connected component separately.
- **Note**: Symmetry, entries in $[0, 1]$, zero diagonal, at least one positive off-diagonal entry per row, and indefiniteness of $\Gamma$ do not by themselves imply connectedness of the underlying graph or simplicity of the zero eigenvalue $0 \in \Sigma(L)$: on $n = 4$ vertices, the adjacency matrix of two disjoint edges $K_2 \sqcup K_2$ satisfies every condition above (with quadratic forms $\mathbf{u}^\top \Gamma \mathbf{u} = 2 > 0$ at $\mathbf{u} = (1, 1, 0, 0)^\top$ and $\mathbf{v}^\top \Gamma \mathbf{v} = -2 < 0$ at $\mathbf{v} = (1, -1, 0, 0)^\top$), yet its support graph has two connected components and $\dim \ker(L) = 2$.
- **Formal Lean witness and repaired carrier** (`Papers/arxiv_2407_06834/GraphLaplacianSpectrum.lean`):
  - Disconnected indefinite witness: `disconnected_indefinite_kernel_witness`.
  - Repaired carrier and simplicity theorem: `GraphLaplacianKernel` includes `(supportSimpleGraph mat symm).Connected` explicitly (matching the connected-component regime noted at `ex_article.tex:1140`), from which `laplacianMatrix_mulVec_eq_zero_iff` and `nonlocalSystemMatrix_mulVec_eq_smul_iff` establish simplicity of the smallest eigenvalue.

---

### 4. Strict Diagonal Dominance of the Leveraged Operator in Section 4.2

- **Source location**: `ex_article.tex`, line 1313 (Section 4.2, Eq. (4.45), `arXiv:2407.06834v2`).
- **Statement in source**: Following Eq. (4.45), line 1313 remarks that $D = \frac{1}{n}(\lambda \ell_1(\lambda) - \lambda)\mathbf{1}_{n,n} + A$ (with $\ell_1(\lambda) = \lambda^{-1}(\delta\rho(B) + (1-\delta)a(B) + \lambda)$, $\delta \in [0, 1]$) is a positive definite matrix that need not be an $M$-matrix, *"yet it is still strictly diagonally dominant."*
- **Note**: Because $\lambda\ell_1(\lambda) - \lambda = \delta\rho(B) + (1-\delta)a(B) > 0$ adds a uniform positive constant $c = \frac{1}{n}(\delta\rho(B) + (1-\delta)a(B))$ to all $n$ entries of every row—once on the diagonal and $n - 1$ times off the diagonal (reversing signs of previously negative entries $-A_{ij} \to c - \mu\Gamma_{ij}$)—$D$ need not remain strictly diagonally dominant when $n$ is large or vertex degrees are unbalanced. Concretely, on the star graph $K_{1,4}$ ($n = 5$) with $\lambda = 1/2$, $\mu = 1$, and $\delta = 1$, $\rho(L) = 5$ so $c \ge 1$, giving $D_{2,2} = c + 3/2$ at a leaf vertex while its off-diagonal row sum is $|c - 1| + 3c = 4c - 1 \ge 3 > c + 3/2$. Positive definiteness and spectral inclusion in $[a(A), \rho(A)]$ hold unconditionally, and are unaffected because the proof of Lemma 4.4 applies Hadamard's Loewner bound (Theorem 4.2) rather than diagonal dominance.
- **Formal Lean theorem and counterexample witness** (`Papers/arxiv_2407_06834/LeveragedSpectrum.lean`):
  - Unconditional positive definiteness and spectral interval inclusion: `leverageBack_posDef` and `spectrum_leverageBack_subset_Icc`.
  - Counterexample witness on $K_{1,4}$: `leverageBack_not_diagDom_witness`.

---

### 5. Geometric Multiplicity of $\lambda$ for the Limit Operator $A_{2,\sigma \to 0}$ in Section 4.3.3

- **Source location**: `ex_article.tex`, lines 1821–1822 (Section 4.3.3, `arXiv:2407.06834v2`).
- **Statement in source**: Discussing the small-$\sigma$ limit $A_{2,\sigma\to 0} = \lambda I_n + \mu (\mathrm{diag}(\mathbf{E}\mathbf{1}_n) - \mathbf{E})$ when the symmetric nonnegative zero-diagonal limit matrix $\mathbf{E}$ has $d_1$ isolated nodes (zero entries of $\mathbf{E}\mathbf{1}_n$) and $d_2$ connected components with at least two nodes, lines 1821–1822 write: *"Let us suppose that there are $d_1$ isolated nodes and $d_2$ connected components with at least two nodes. Then $\lambda$ will have geometric multiplicity $d_1 + d_2 + 1$ for $A_{2,\sigma\to 0}$."*
- **Note**: For $\mu > 0$, $\ker(A_{2,\sigma\to 0} - \lambda I_n) = \ker(\mathrm{diag}(\mathbf{E}\mathbf{1}_n) - \mathbf{E})$ consists precisely of vectors that are constant on each connected component of the support graph of $\mathbf{E}$. Each of the $d_1$ isolated vertices forms a singleton connected component contributing one basis vector $\mathbf{e}_i$, and each of the $d_2$ connected components of size $\ge 2$ contributes one component indicator vector, exhausting all $d_1 + d_2$ connected components of the graph (the global constant vector $\mathbf{1}_n$ is the sum of these $d_1 + d_2$ component indicator vectors rather than an additional linearly independent eigenvector). Accordingly, the geometric multiplicity of $\lambda$ for $A_{2,\sigma\to 0}$ is $d_1 + d_2$ rather than $d_1 + d_2 + 1$. Concretely, on $n = 3$ vertices with feature profile $(0, 0, 1)^\top$ ($\mathsf{L} = 1$), $\mathbf{E}$ has one edge $\{1, 2\}$ ($d_2 = 1$) and one isolated vertex $\{3\}$ ($d_1 = 1$), so $A_{2,\sigma\to 0} - \lambda I_3 = \mu \begin{bsmallmatrix} 1 & -1 & 0 \\ -1 & 1 & 0 \\ 0 & 0 & 0 \end{bsmallmatrix}$ has rank $1$ and $\dim \ker(A_{2,\sigma\to 0} - \lambda I_3) = 2 = d_1 + d_2 \neq 3 = d_1 + d_2 + 1$.
- **Formal Lean witness and amended theorem** (`Papers/arxiv_2407_06834/AsymptoticRegimes.lean`):
  - Counterexample witness on $n = 3$: `anovaLimitZeroTwo_multiplicity_ne_add_one_witness` ($d_1 = 1$, $d_2 = 1$, $\dim_{\mathbb{R}} \ker(A_{2,\sigma\to 0} - \lambda I_3) = 2 \neq d_1 + d_2 + 1$).
  - Repaired multiplicity formula and isolated-node preconditioned eigenvalue: `finrank_ker_anovaLimitZeroTwo_sub_lam`, `isolated_iff_etaVec_eq_zero`, and `jacobiPrecond_anovaLimitZeroTwo_isolated`.

## Source & Attribution

- **Title**: *Efficient nonlocal linear image denoising: Bilevel optimization with Nonequispaced Fast Fourier Transform and matrix-free preconditioning*
- **Author(s)**: Andrés Miniguano-Trujillo, John W. Pearson, Benjamin D. Goddard
- **Copyright**: Copyright © 2025 Andrés Miniguano-Trujillo, John W. Pearson, Benjamin D. Goddard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.06834 (`arXiv:2407.06834v2`, 2025-05-13); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This directory formalizes under standard Lean axioms all mathematical definitions, lemmas, propositions, theorems, and algebraic/spectral constructions in Sections 1–4 and Section 5.5 of `arXiv:2407.06834v2`, with zero external megatheorem axioms and zero unproved conjecture hypotheses:

1. **Nonlocal variational calculus and bilevel parameter learning (Sections 1, 2.1–2.5, 5.5)**:
   - Baseline, extended, and composite ANOVA similarity kernels unifying Yaroslavsky–Lee, SUSAN, NLM, and feature-space nonlocal weights.
   - Continuous nonlocal derivative, gradient, divergence, Green's identity, and bounded self-adjoint $L^\infty(\nu \times \nu)$ nonlocal Laplacian on $L^2(\nu)$.
   - Fréchet differentiability and convexity of the nonlocal Dirichlet energy (Proposition 2.1).
   - Coercivity, unique solvability, $L^\infty$ maximum principle / interval preservation, and parameter differentiability of the lower-level nonlocal denoising problem (Theorem 2.2).
   - Norm continuity of the reduced objective on compact parameter sets, adjoint equations, joint Fréchet gradient $\nabla_{\lambda,\theta} J$, scalar kernel-derivative integral calculus, and first-order projected-gradient optimality conditions (`projInterval`, `convexProjection`) for scalar ($\lambda$) and convex biparametric ($(\lambda, \theta)$) bilevel problems on $L^2(\nu)$ (Theorem 2.3 and §2.4), as well as the discrete multi-sample bilevel parameter-learning problem (§5.5).
2. **NFFT-assisted Discrete Gauss Transform (Section 3)**:
   - Truncated trigonometric Fourier evaluation and adjointness, Fourier-multiplier NFFT composition for translation kernels (`nfftEval_mul_nfftAdjointEval`), and fast matrix-vector multiplication via Discrete Gauss Transforms for the discrete extended Gaussian ANOVA kernel.
3. **Change-of-basis deflation and fast $O(n)$ unitary transforms (Section 4.1)**:
   - General similarity deflation along a known eigenpair $(\lambda, \mathbf{v})$, automatic vanishing of the upper-right coupling row $\mathbf{b}_1 = \mathbf{0}$ for Hermitian matrices, characteristic-polynomial and real-spectrum splitting, decoupled triangular/block-diagonal linear solves, and deflated spectral condition numbers.
   - Explicit sparse Hermitian basis $Q(\mathbf{v})$ (Lemma 4.1), Schur determinant, closed-form rank-one-minus-diagonal inverse $Q(\mathbf{v})^{-1}$, and $O(n)$ actions.
   - Prefix Euclidean norms, column Gram determinants, Weinstein–Aronszajn and rank-one adjugate perturbation formulas, and closed-form Gram–Schmidt orthogonalization yielding the unitary basis $U(\mathbf{v})$ and its $O(n)$ cumulative-sum actions $\mathrm{SCS}_{\uparrow}$ and $\mathrm{SCS}_{\downarrow}$.
4. **Spectral analysis and matrix-free preconditioning of nonlocal graph Laplacians (Sections 2.6, 4.2, 4.3)**:
   - Discrete nonlocal graph Laplacian $L = \mathrm{diag}(\eta) - \Gamma$, scaled Laplacian $B = \mu L$, and regularized system $A = \lambda I + \mu L$ on connected weighted graphs.
   - Reams–Schur Hadamard Loewner bounds (Theorem 4.2) and spectral-radius bounds $\max \eta \le \rho(L) \le 2 \max \eta$ with strict inequality on non-bipartite support graphs (Lemma 4.3).
   - Specialization of $Q(\mathbf{1}_n)$ and $U(\mathbf{1}_n)$, block deflation onto $E = L_{2:n,2:n} + \Gamma_{2:n,1}\mathbf{1}_{n-1}^\top$, and exact spectrum and interval compression of the leverage back-transformation operator $\mathcal{P}_{\ell(\lambda)}$.
   - Fiedler algebraic-connectivity upper bound $a(L) \le \frac{n}{n-1}\min \eta$ with complete-graph sharpness (Lemma 4.4) and deflated-block real splitting and lower bound $\min \Sigma(E) = a(L) \ge \min_{i \ge 2} \Gamma_{i,1}$ with resulting bounds on $a(A)$ (Lemma 4.5).
   - Diagonal Jacobi ($\mathsf{P}_a$), $\ell_2$-row-norm ($\mathsf{P}_b$), and ANOVA-adapted ($\mathsf{P}_{b'}$) preconditioners: Rayleigh-quotient, symmetric-congruence, and left-preconditioned $\mathsf{P}^{-1} A$ spectrum bounds (Lemmas 4.6 and 4.8, Remark 2), Loewner equivalence $\mathsf{P}_a \preccurlyeq \mathsf{P}_b \preccurlyeq \sqrt{2}\,\mathsf{P}_a$ (Lemma 4.7), and Pascal-simplex ordering $\mathsf{P}_a \preccurlyeq \mathsf{P}_{b'} \preccurlyeq \mathsf{P}_b \preccurlyeq \sqrt{2}\,\mathsf{P}_a$ (Remark 3).
   - Dense projected preconditioners $\pi_2(D_X^{-1}\widetilde{A}_X)$ for $X \in \{Q, U\}$, real characteristic-polynomial splitting, strictly positive least eigenvalue $a(P^{-1} T)$, and spectral interval control via $T = A - \frac{\lambda}{n}\mathbf{1}_{n,n}$ and Weyl's inequality (Lemma 4.9, Remark 4); uniform $[0, 1]$-kernel spectral bounds, asymptotic $\sigma \to \infty$ and $\sigma \to 0^+$ matrix convergence and $A_{2,\sigma \to 0}$ eigenspace analysis (§4.3.3); and joint non-vacuity verification on complete-graph kernels.

Empirical timing benchmarks, image denoising experiments, and iterative Krylov solver convergence plots in Sections 5.1–5.4 and 6 are empirical/computational and outside formalization scope.

## Module Guide

All paper-specific declarations reside inside `namespace Papers.arxiv_2407_06834`:

| Module | Paper Sections | Highlights |
|:--- |:--- |:--- |
| `NonlocalBilevel.lean` | §1, §2.1–2.5 | `anovaKernel`, `extendedAnovaKernel`, `compositeSimilarityKernel`, `compositeSimilarityKernel_nlm`, `IsBoundedNonlocalKernel`, `nonlocalLaplacianCLM`, `nonlocalEnergy_hasFDerivAt`, `nonlocalEnergy_convexOn`, `existsUnique_lowerLevelSol`, `lowerLevelSol_mem_Icc_ae`, `lowerLevelSol_hasDerivAt` |
| `BilevelOptimal.lean` | §2.4, §3, §5.5 | `adjointSol`, `bilevelReducedObj_hasDerivAt`, `exists_bilevel_optimal_solution`, `exists_biparametric_optimal_solution`, `nfftEval`, `nfftEval_adjoint_inner`, `nfftEval_mul_nfftAdjointEval`, `discreteGaussTransform`, `discreteExtendedAnova_mulVec_eq`, `exists_discrete_bilevel_optimal_solution`, `unitIcc_continuous_bilevel_witness` |
| `BiparametricOptimal.lean` | §2.4 | `nonlocalDiffCLM`, `lowerLevelSol_hasFDerivAt_prod`, `bilevelKernelObj_hasFDerivAt`, `kernelLaplacianGrad`, `exists_biparametric_optimal_solution_convex`, `nonlocalLaplacian_inner_hasDerivAt`, `biparametric_scalar_kernel_hasDerivAt`, `unitIcc_biparametric_bilevel_witness` |
| `ChangeOfBasis.lean` | §4.1 | `similarityTransform`, `inv_row_zero_eq_inv_norm_sq_smul_star`, `similarityTransform_eq_blockDiagScalar_of_isHermitian`, `spectrum_deflated_eq_diff_of_rootMultiplicity_eq_one`, `splits_and_spectrum_of_isHermitian_charpoly_factor`, `hermitianBasisMatrix`, `det_hermitianBasisMatrix`, `inv_hermitianBasisMatrix`, `exists_swap_hermitianBasisMatrix_deflation` |
| `GramPerturbation.lean` | §4.1 | `prefixNormSq`, `prefixNorm`, `gramMatrixPrefix`, `gramSubmatrix`, `det_gramSubmatrix`, `det_gramMatrixPrefix_ratio`, `det_add_vecMulVec_adjugate`, `gsPerturbBase`, `det_gsPerturbBase_add_rankOne` |
| `UnitaryBasis.lean` | §4.1 | `orthogonalBasisVec_eq_gramSchmidt`, `orthogonalBasisVec_eq_gramSchmidt_nonzero_subset`, `unitaryBasisMatrix`, `unitaryBasisMatrix_mem_unitaryGroup`, `scsUp`, `scsDown`, `unitaryBasisMatrix_mulVec`, `conjTranspose_unitaryBasisMatrix_mulVec` |
| `GraphLaplacianSpectrum.lean` | §2.6, §4.2 | `GraphLaplacianKernel`, `laplacianMatrix`, `nonlocalSystemMatrix`, `hadamard_loewner_bounds`, `spectralRadius_laplacian_bounds`, `spectralRadius_laplacian_lt_of_not_isBipartite`, `onesBasisMatrixQ`, `onesUnitaryMatrixU`, `leverage_conj_eq` |
| `AlgebraicConnectivity.lean` | §4.2 | `algebraicConnectivity`, `algebraicConnectivity_le`, `algebraicConnectivity_completeGraph_eq`, `min_eigenvalue_deflatedBlock_ge`, `isLeast_eigenvalue_deflatedLaplacianBlock`, `algebraicConnectivity_nonlocalSystem_ge` |
| `LeveragedSpectrum.lean` | §4.2 | `isHermitian_scaledLaplacian`, `isHermitian_leverageOp_mul_U_conj`, `spectrum_leverageOp_mul_conj`, `spectrum_leverageBack_subset_Icc`, `leverageBack_posDef`, `leverageBack_not_diagDom_witness` |
| `DiagonalPreconditioning.lean` | §4.3.1 | `jacobiPrecond`, `rayleigh_jacobiPrecond_bounds`, `jacobiPrecond_inv_mul_spectrum_bounds`, `ell2DiagPrecond`, `jacobi_le_ell2DiagPrecond`, `ell2DiagPrecond_le_sqrt_two_jacobi`, `ell2DiagPrecond_inv_mul_spectrum_bounds`, `pascal_simplex_sq_expansion`, `anovaDiagPrecond_inv_mul_spectrum_bounds` |
| `DensePreconditioning.lean` | §4.3.2 | `projSubblock₂`, `deflatedSystemMat`, `projSubblock₂_conj_dense_eq`, `densePrecond_spectral_control`, `densePrecond_spectral_control_Q`, `densePrecond_spectral_control_U`, `densePrecond_spectrum_splits_and_isLeast`, `densePrecond_spectrum_splits_and_isLeast_Q`, `densePrecond_spectrum_splits_and_isLeast_U`, `densePrecond_charpoly_U_eq_Q` |
| `AsymptoticRegimes.lean` | §4.3.3 | `spectralRadius_nonlocalSystemMatrix_le`, `condNumber_nonlocalSystemMatrix_le`, `nonlocalSystem_discreteAnova_tendsto_atTop`, `nonlocalSystem_discreteAnova_tendsto_zero`, `anovaLimitZeroOne_spectrum`, `spectrum_jacobiPrecond_anovaLimitInfty`, `jacobiPrecond_anovaLimitZeroTwo_isolated`, `finrank_ker_anovaLimitZeroTwo_sub_lam`, `anovaLimitZeroTwo_multiplicity_ne_add_one_witness`, `preconditioning_completeGraph_witness` |

See `## Formalization Notes` for five minor statement/proof notes recorded during formalization of `arXiv:2407.06834v2`.
