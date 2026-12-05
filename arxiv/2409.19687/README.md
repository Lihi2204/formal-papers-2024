# Formalization of *A many-loci system with evolution characterized by uncountable linear operators* (`arXiv:2409.19687v1`)

Lean 4 formalization of B. A. Omirov and U. A. Rozikov, *A many-loci system with evolution characterized by uncountable linear operators* (`arXiv:2409.19687v1`), developed under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2409_19687`.

## Formalization Notes

All notes below refer to the compiled LaTeX source `main.tex` (`arXiv:2409.19687v1`).

### 1. Cubic Matrix Index Bound in Section 1.3 (line 385)

- **Source statement**: In Section 1.3 (line 385), the cubic matrix representing the many-loci quadratic stochastic operator is written $\mathbb{P} = (P_{ij,k})_{i,j,k=1}^{2m-1}$ with $k$-th level $\mathbb{P}_k = (P_{ij,k})_{i,j=1}^{2m-1}$.
- **Formalization note**: The upper index limit $2m - 1$ is an incidental typographical slip for $2m$, matching the state space $S^{2m-1} \subset \mathbb{R}^{2m}$ and the four $4 \times 4$ matrices $\mathbb{P}_1, \mathbb{P}_2, \mathbb{P}_3, \mathbb{P}_4$ written out immediately below (lines 388–415) for $m = 2$.
- **Lean formalization**: `Papers.arxiv_2409_19687.manyLociCubic` (`Papers/arxiv_2409_19687/ManyLociOperator.lean`) defines the cubic array on `Fin (2 * m) → Fin (2 * m) → Fin (2 * m) → ℝ` and verifies `isCubicStochastic_manyLociCubic` and `cubicSlice_manyLociCubic_fin_two`.

### 2. Subdominant Eigenvalue Endpoint Bound in the Three-Loci Example (Section 2, lines 506, 518–519)

- **Source statement**: For $a, b \in (0, 1]$ and $\gamma \in [0, 1]$, the text states that the subdominant eigenvalues $\lambda_2 = 1 - b$ and $\lambda_3 = 1 - a + (a - b)\gamma$ of the $3 \times 3$ fiber matrix satisfy $0 < \lambda_2 < 1$ and $0 < \lambda_3 < 1$.
- **Note**: At the right endpoint $b = 1 \in (0, 1]$ (and likewise at $a = 1, \gamma = 0$), $\lambda_2 = 1 - 1 = 0$ (respectively $\lambda_3 = 0$), so strict positivity $0 < \lambda_2, \lambda_3$ fails on the half-open interval $(0, 1]$ while holding on the open interval $(0, 1)$. Note that entrywise positivity of $B_c$ and trajectory convergence to the unique stationary distribution still hold for all $a, b \in (0, 1]$ whenever $c_1, c_2, c_3 > 0$.
- **Counterexample and amended theorems (`Papers/arxiv_2409_19687/FiberStochastic.lean`)**:
  - Counterexample at $b = 1 \in (0, 1]$: `Papers.arxiv_2409_19687.exists_exampleThree_eigenvalue_zero_on_Ioc` constructs `a = 1 / 2 ∈ (0, 1]`, `b = 1 ∈ (0, 1]`, and the interior simplex point `c = ![1 / 3, 1 / 3, 1 / 3]` satisfying all standing hypotheses of Example `\label{m3}`, and proves `1 - b = 0` and `(0 : ℂ) ∈ spectrum ℂ ((fiberMatrix (exampleThreeMatrix a b) c).map (↑))`.
  - Sharp half-open bound: `Papers.arxiv_2409_19687.exampleThree_eigenvalues_mem_Ico` proves $\lambda_2, \lambda_3 \in [0, 1)$ for all $a, b \in (0, 1]$ and $\gamma \in [0, 1]$.
  - Strict open-interval bound: `Papers.arxiv_2409_19687.exampleThree_eigenvalues_mem_Ioo` proves $\lambda_2, \lambda_3 \in (0, 1)$ for all $a, b \in (0, 1)$ and $\gamma \in [0, 1]$.

### 3. Primitivity Hypothesis in Perron–Frobenius Spectral Strictness and Power Convergence (Section 2, Theorem `\label{PF}`, lines 537–547, and equation `\label{PP}`, lines 567–574)

- **Source statement**: Theorem `\label{PF}` states for a general $n \times n$ irreducible non-negative matrix $\mathbf{P}$ that:
  - (part 2) any eigenvalue $\lambda \neq \lambda_{\max}$ satisfies $|\lambda| < \lambda_{\max}$, and
  - (part 3) all eigenvectors for other eigenvalues have at least one positive and one negative coordinate;
  and equation `\label{PP}` states $\lim_{k \to \infty} A^k / \lambda_{\max}^k = v w^{\mathsf{T}}$ in the same setting.
- **Note**:
  1. For periodic irreducible non-negative matrices (index of imprimitivity $h > 1$), peripheral eigenvalues $\lambda = \lambda_{\max} e^{2\pi i r / h} \neq \lambda_{\max}$ satisfy $|\lambda| = \lambda_{\max}$ rather than $|\lambda| < \lambda_{\max}$, and the rescaled matrix powers $A^k / \lambda_{\max}^k$ oscillate without converging. Strict inequality $|\lambda| < \lambda_{\max}$ and convergence of $A^k / \lambda_{\max}^k$ to $v w^{\mathsf{T}}$ hold precisely under primitivity (`P.IsPrimitive`).
  2. Non-real complex eigenvalues on the peripheral circle need not have real eigenvectors at all; the sign-change property in part 3 applies to real eigenvectors of real eigenvalues $\mu \neq \lambda_{\max}$.
  3. In the paper's application to $B_c$ (Lemma `\label{BO}` and Theorem `\label{D}`), every entry of $B_c$ is strictly positive (`fiberMatrix_pos_of_offDiag_pos`), so $B_c$ is automatically primitive (`isPrimitive_fiberMatrix_of_offDiag_pos`) and the downstream convergence results hold without alteration.
- **Counterexamples and amended theorems (`Papers/arxiv_2409_19687/PerronFrobenius.lean`)**:
  - Periodic irreducible counterexample: `Papers.arxiv_2409_19687.exists_irreducible_stochastic_eigenvalue_norm_eq_perronRoot` exhibits the irreducible doubly stochastic permutation matrix `P = !![0, 1; 1, 0]` on `Fin 2` with `P.perronRoot = 1`, eigenvalue `(-1 : ℂ) ≠ 1` satisfying `‖(-1 : ℂ)‖ = P.perronRoot`, and non-convergent rescaled powers `((P.perronRoot)⁻¹ • P) ^ k`.
  - Non-real complex eigenvalue counterexample: `Papers.arxiv_2409_19687.exists_irreducible_stochastic_nonreal_eigenvalue_no_real_eigenvector` exhibits the irreducible row-stochastic `3`-cycle matrix `C₃` on `Fin 3` with `C₃.perronRoot = 1`, a non-real cube root of unity `ω` in its complex spectrum, and no real eigenvalues other than `1`.
  - Sharp irreducible and primitive theorems: `Papers.arxiv_2409_19687.perronFrobenius_irreducible` establishes the sharp irreducible conclusions (`‖μ‖ ≤ P.perronRoot` and sign-changing real eigenvectors for real `μ ≠ P.perronRoot`), while `Papers.arxiv_2409_19687.perronFrobenius_primitive` and `Papers.arxiv_2409_19687.tendsto_pow_div_perronRoot_eq_vecMulVec` establish strict peripheral modulus `‖μ‖ < P.perronRoot` and Perron projection convergence under `P.IsPrimitive`.

## Source & Attribution

- **Title**: *A many-loci system with evolution characterized by uncountable linear operators*
- **Author(s)**: B. A. Omirov, U. A. Rozikov
- **Copyright**: Copyright © 2024 B. A. Omirov, U. A. Rozikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.19687 (`arXiv:2409.19687v1`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

Every formalizable compiled definition, lemma, proposition, example, theorem, and corollary from Sections 1–3 of `arXiv:2409.19687v1` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Canonical carriers**: Probability simplices are modeled via `Convexity.StdSimplex ℝ`, quadratic stochastic operators via `Dynamics.IsCubicStochastic` and `Dynamics.quadraticMap` (`PaperLib.Dynamics.QuadraticStochastic.Basic`), and stochastic/irreducible/primitive matrix theory via Mathlib's `Matrix.rowStochastic`, `Matrix.colStochastic`, `Matrix.IsIrreducible`, `Matrix.IsPrimitive`, and `Matrix.perronRoot`.
- **Main results**:
  1. Simplex invariance (`mapsTo_manyLociOp_stdSimplex`, `mapsTo_iterate_manyLociOp_stdSimplex`) and symmetric cubic stochastic representation (`manyLociCubic`, `isCubicStochastic_manyLociCubic`, `quadraticMap_manyLociCubic_of_mem_stdSimplex`) of the many-loci evolution operator `manyLociOp A`, including the two-loci Ewens specialization (`twoLociOp`) and explicit `m = 2` slice matrices (`cubicSlice_manyLociCubic_fin_two`).
  2. Partition of the `(2m - 1)`-simplex into uncountably many pairwise disjoint invariant fibers `fiberSimplex c` (`iUnion_fiberSimplex_eq_stdSimplex`, `not_countable_stdSimplex_of_two_le`), exact fiber linearization (`fiberLinearMap A c`, `eqOn_manyLociOp_fiberLinearMap`), and matrix power conjugacy via `fiberMatrix A c` (`iterate_manyLociOp_interleaveVec`, `fiberMatrix_mulVec_self`).
  3. Left-stochasticity of `fiberMatrix A c` for symmetric `A` (`fiberMatrix_mem_colStochastic`), uncountable Markov-chain decomposition (`manyLociOp_markov_decomposition`), spectral and trajectory analysis of the three-loci model (`exampleThreeMatrix`, `charpoly_fiberMatrix_exampleThreeMatrix`, `tendsto_pow_fiberMatrix_exampleThreeMatrix`), and equivariant zero-locus dimension reduction (`zeroLocus`, `reducedMatrix`, `restrictFiberVec`, `bijOn_restrictFiberVec_fiberSimplex`).
  4. Strict entrywise positivity and primitivity of `fiberMatrix A c` when off-diagonal entries of `A` are positive (`fiberMatrix_pos_of_offDiag_pos`, `isPrimitive_fiberMatrix_of_offDiag_pos`), rank-one Perron projection limits (`tendsto_pow_fiberMatrix_eq_vecMulVec`, `tendsto_pow_fiberMatrix_mulVec`), uncountability of the fiber fixed-point locus (`fiberFixedPoints`, `not_countable_fiberFixedPoints`, `det_fixedPointMatrix_eq_zero`), trajectory convergence to `interleaveVec c (β • c)` on both strictly positive and arbitrary fibers (`tendsto_iterate_manyLociOp_of_forall_pos`, `tendsto_iterate_manyLociOp`, `exists_tendsto_iterate_manyLociOp_of_mem_stdSimplex`), and asymptotic linkage equilibrium (`tendsto_recombination_flux_eq_zero`).

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2409_19687.lean` | Umbrella export | Re-exports all six paper modules |
| `Papers/arxiv_2409_19687/ManyLociOperator.lean` | Section 1 | `twoLociOp`, `manyLociOp`, `mapsTo_manyLociOp_stdSimplex`, `manyLociCubic`, `isCubicStochastic_manyLociCubic`, `quadraticMap_manyLociCubic_of_mem_stdSimplex`, `cubicSlice_manyLociCubic_fin_two` |
| `Papers/arxiv_2409_19687/FiberLinearization.lean` | Section 2 | `locusSum`, `fiberSimplex`, `oddBox`, `interleaveVec`, `interleaveFiberEquiv`, `fiberLinearMap`, `fiberMatrix`, `fiberMatrix_mulVec_self`, `iterate_manyLociOp_interleaveVec` |
| `Papers/arxiv_2409_19687/PerronFrobenius.lean` | Section 2 | `perronFrobenius_irreducible`, `perronFrobenius_primitive`, `existsUnique_pos_left_eigenvector_dotProduct_eq_one`, `tendsto_pow_div_perronRoot_eq_vecMulVec`, `tendsto_pow_mulVec_of_isPrimitive_perronRoot_one` |
| `Papers/arxiv_2409_19687/FiberStochastic.lean` | Section 2 | `HasPosOffDiagRowSum`, `fiberMatrix_mem_colStochastic`, `manyLociOp_markov_decomposition`, `exampleThreeMatrix`, `charpoly_fiberMatrix_exampleThreeMatrix`, `tendsto_pow_fiberMatrix_exampleThreeMatrix` |
| `Papers/arxiv_2409_19687/ZeroLocusReduction.lean` | Section 2 (`Z(c)`, Remark 2) | `zeroLocus`, `reducedMatrix`, `restrictFiberVec`, `restrictFiberVec_iterate_manyLociOp`, `bijOn_restrictFiberVec_fiberSimplex` |
| `Papers/arxiv_2409_19687/LimitPoints.lean` | Section 2, Section 3 | `fiberMatrix_pos_of_offDiag_pos`, `tendsto_pow_fiberMatrix_eq_vecMulVec`, `fiberFixedPoints`, `not_countable_fiberFixedPoints`, `fixedPointMatrix`, `tendsto_iterate_manyLociOp_of_forall_pos`, `tendsto_iterate_manyLociOp`, `tendsto_recombination_flux_eq_zero` |
