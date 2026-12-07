# Non-Negative Einstein Tensor Factorization for Unmixing Hyperspectral Images

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, algorithms, and evaluation metrics of Anas El
Hachimi, Khalide Jbilou, and Ahmed Ratnani, *"Non-negative Einstein tensor factorization for
unmixing hyperspectral images"* (`arXiv:2406.11471v1`), proved under standard Lean axioms inside
`namespace Papers.arxiv_2406_11471`.

## Formalization Notes

The notes below record compiled mathematical statement discrepancies between `NTF_unmixing_Einstein.tex` (`arXiv:2406.11471v1`) and the amended theorems proved under standard Lean axioms in `Papers.arxiv_2406_11471`. Each item is accompanied by a compiling counterexample on genuine tensor or matrix carriers.

### 1. Left Einstein Multiplication by a Matrix (`Section 2, line 174`)

- **Compiled statement**: For $\mathcal{A} \in \mathbb{R}^{J \times I_1 \times \cdots \times I_N}$ and $B \in \mathbb{R}^{I \times J}$, the text writes $B *_1 \mathcal{A} = \mathcal{A} \times_1 B^T$.
- **Note**: By Definition 2.1 (`NTF_unmixing_Einstein.tex`, line 146), $(\mathcal{A} \times_1 U)_{j i_1 \dots i_N} = \sum_{j_1=1}^J \mathcal{A}_{j_1 i_1 \dots i_N} U_{j j_1}$, which already contracts the second index of the $I \times J$ matrix $U$. Applying the transpose $B^T \in \mathbb{R}^{J \times I}$ mismatches dimensions when $I \neq J$ and disagrees with $B *_1 \mathcal{A}$ whenever $B$ is non-symmetric.
- **Counterexample**: `exists_einsteinProd_matToTensor_ne_firstModeProd_transpose` (`ErrataCounterexamples.lean`) exhibits $B = \bigl(\begin{smallmatrix} 0 & 1 \\ 0 & 0 \end{smallmatrix}\bigr)$ and $\mathcal{A} = \mathrm{matToTensor}\bigl(\begin{smallmatrix} 1 & 0 \\ 0 & 0 \end{smallmatrix}\bigr)$ with $B *_1 \mathcal{A} \neq \mathcal{A} \times_1 B^T$.
- **Formalized statement**: `matToTensor_einsteinProd_eq_firstModeProd` (`Preliminaries.lean`) proves $B *_1 \mathcal{A} = \mathcal{A} \times_1 B$.

### 2. Modewise Diagonality and Term Count in Rectangular Tensor SVD (`Section 2, Theorem 2.5 & lines 236–243`)

- **Compiled statement**: Theorem 2.5 (`NTF_unmixing_Einstein.tex`, lines 225–231) states that every $\mathcal{A} \in \mathbb{R}^{I_1 \times \cdots \times I_N \times J_1 \times \cdots \times J_M}$ decomposes as $\mathcal{A} = \mathcal{U} *_N \mathcal{S} *_M \mathcal{V}^T$ with $\mathcal{S}$ diagonal ($\mathcal{S}_{i_1 \dots i_N j_1 \dots j_M} = 0$ whenever $i_k \neq j_k$ for some $k \le \min(N, M)$), and line 236 writes an outer-product sum over $\prod_{b=1}^M \min(I_b, J_b)$ terms.
- **Note**: When $(I_1, \dots, I_N)$ and $(J_1, \dots, J_M)$ have different mode profiles (for instance $N = 2, M = 1$ with dimensions $2 \times 2 \times 3$), a modewise-diagonal core $\mathcal{S}$ has at most $\min(I_1, J_1) = 2$ nonzero entries and hence Einstein rank at most $2$, whereas $\mathcal{A}$ can have Einstein rank $\min(2 \cdot 2, 3) = 3$.
- **Counterexample**: `exists_not_exists_tensor_svd_isModeDiagonalTensor` (`Decompositions.lean`) constructs a non-negative tensor $\mathcal{A} \in \mathbb{R}^{2 \times 2 \times 3}$ of Einstein rank $3$ admitting neither a modewise-diagonal Einstein SVD nor a $\min(2, 3) = 2$-term outer-product expansion.
- **Amended theorems**: `exists_tensor_svd_pseudoDiagonal` and `exists_tensor_svd_outerProd_sum` (`Decompositions.lean`) prove the general rectangular Einstein SVD with lexicographical pseudo-diagonality (`IsPseudoDiagonalTensor`) and $\min(\prod_{a=1}^N I_a, \prod_{b=1}^M J_b)$ singular values; `exists_tensor_svd_modeDiagonal` recovers modewise diagonality when $I = J$.

### 3. Full-Row-Rank Condition for Right Einstein Inverses (`Section 2, Definition 2.6, line 253`)

- **Compiled statement**: The second bullet of Definition 2.6 (`NTF_unmixing_Einstein.tex`, line 253) states that $\mathcal{A} \in \mathbb{R}^{I_1 \times \cdots \times I_N \times J_1 \times \cdots \times J_M}$ with $I_1 \cdots I_N \le J_1 \cdots J_M$ admits a right inverse $\mathcal{A} *_M \mathcal{A}_{\mathrm{right}}^{-1} = \mathcal{I}_N$ when $\mathrm{rank}(\mathcal{A}) = I_1 \cdots I_M$.
- **Note**: The identity tensor $\mathcal{I}_N$ has Einstein rank $I_1 \cdots I_N$; requiring $\mathrm{rank}(\mathcal{A}) = I_1 \cdots I_M$ (with subscript $I_M$ instead of $I_N$) allows $\mathrm{rank}(\mathcal{A}) < I_1 \cdots I_N$ whenever $M < N$ and $I_{M+1} \cdots I_N > 1$, making $\mathcal{A} *_M \mathcal{B} = \mathcal{I}_N$ impossible.
- **Counterexample**: `exists_einsteinRank_eq_prefix_not_hasRightTensorInverse` (`Decompositions.lean`) constructs a non-negative tensor $\mathcal{A} \in \mathbb{R}^{2 \times 2 \times 4}$ ($N = 2, M = 1$) with $I_1 I_2 = 4 \le 4 = J_1$ and $\mathrm{rank}(\mathcal{A}) = 2 = I_1$ having no right Einstein inverse.
- **Formalized statement**: `hasRightTensorInverse_iff_einsteinRank_eq` (`Decompositions.lean`) proves that $\mathcal{A}$ admits a right Einstein inverse if and only if $\mathrm{rank}(\mathcal{A}) = \prod_{a=1}^N I_a$.

### 4. Mode-`(N + 1)` Monomial Gauge Action (`Section 3, Definition 3.7, Lemma 3.9, and Theorem 3.10`)

- **Compiled statement**: Definition 3.7 (line 422), Lemma 3.9 (lines 467, 480, 484, 488), and Theorem 3.10 (line 495) relate equivalent factorizations $\mathcal{A} = \mathcal{X} *_1 \mathcal{Y} = \mathcal{X}' *_1 \mathcal{Y}'$ via $\mathcal{X}' = \mathcal{X} \times_{N+1} (D P^T)$ (or $\mathcal{X} \times_{N+1} Q$) and $\mathcal{Y}' = \mathcal{Y} \times_1 (P D^{-1})$ (or $\mathcal{Y} \times_1 Q^{-1}$).
- **Note**: By Definition 2.1, $\mathcal{X} \times_{N+1} M = \mathcal{X} *_1 M^T$ whereas $\mathcal{Y} \times_1 N = N *_1 \mathcal{Y}$. Inserting $Q *_1 Q^{-1} = \mathcal{I}_r$ between $\mathcal{X}$ and $\mathcal{Y}$ therefore gives $\mathcal{X}' = \mathcal{X} *_1 Q = \mathcal{X} \times_{N+1} Q^T$ (`lastModeProd X Qᵀ`) and $\mathcal{Y}' = Q^{-1} *_1 \mathcal{Y} = \mathcal{Y} \times_1 Q^{-1}$ (`firstModeProd Y Q⁻¹`). Omitting the outer transpose in $\mathcal{X} \times_{N+1} Q$ fails whenever $Q$ is non-symmetric.
- **Counterexample**: `exists_isExactENTF_posMonomial_not_untransposed_lastModeProd` (`Uniqueness.lean`) demonstrates on $\mathcal{I}_2 = \mathcal{I}_2 *_1 \mathcal{I}_2$ that a valid monomial reparameterization with $D = \mathrm{diag}(2, 1)$ and swap permutation $P$ cannot be written as $\mathcal{X}' = \mathcal{I}_2 \times_2 (D P^T)$ and $\mathcal{Y}' = \mathcal{I}_2 \times_1 (P D^{-1})$.
- **Amended theorems**: `isUniqueENTF_iff_exists_posMonomial`, `existsUnique_invertible_of_isExactENTF_einsteinRank`, and `isUniqueENTF_iff_forall_isPosMonomialMatrix` (`Uniqueness.lean`) establish the exact gauge formulas `lastModeProd X (Matrix.diagonal d * (σ.permMatrix ℝ)ᵀ)ᵀ` and `lastModeProd X Qᵀ`.

### 5. Minimal-Rank Hypothesis `r = rank(A)` vs `r = rank(X)` (`Section 3, Lemma 3.9 & Theorem 3.10`)

- **Compiled statement**: Lemma 3.9 (lines 465–466) and Theorem 3.10 (line 493) state the invertible change-of-basis and uniqueness characterizations for an exact size-$r$ ENTF $\mathcal{A} = \mathcal{X} *_1 \mathcal{Y}$ under the assumption $r = \mathrm{rank}(\mathcal{X})$.
- **Note**: Line 474 of the proof uses $r = \mathrm{rank}(\mathcal{A})$ so that $\mathrm{Im}(\mathcal{X}) = \mathrm{Im}(\mathcal{A}) = \mathrm{Im}(\mathcal{X}')$ holds for every competing exact size-$r$ ENTF $\mathcal{A} = \mathcal{X}' *_1 \mathcal{Y}'$. Assuming only $r = \mathrm{rank}(\mathcal{X})$ allows $\mathrm{rank}(\mathcal{A}) < r$ and a second factor $\mathcal{X}'$ with $\mathrm{rank}(\mathcal{X}') < r$, which cannot be related to $\mathcal{X}$ by any invertible $r \times r$ matrix $Q$.
- **Counterexample**: `exists_isExactENTF_einsteinRank_left_eq_not_exists_isUnit_lastModeProd` (`Uniqueness.lean`) constructs a strictly positive rank-$1$ matrix-tensor $\mathcal{A} \in \mathbb{R}^{2 \times 2}$ with two strictly positive exact $2$-ENTFs $(\mathcal{X}, \mathcal{Y})$ and $(\mathcal{X}', \mathcal{Y}')$ where $\mathrm{rank}(\mathcal{X}) = 2 = r$ and $\mathrm{rank}(\mathcal{X}') = 1$, admitting no invertible $Q$ with $\mathcal{X}' = \mathcal{X} \times_2 Q^T$ or $\mathcal{X}' = \mathcal{X} \times_2 Q$.
- **Amended theorems**: `existsUnique_invertible_of_isExactENTF_einsteinRank` and `isUniqueENTF_iff_forall_isPosMonomialMatrix` (`Uniqueness.lean`) assume `r = einsteinRank A`.

### 6. Multiplicative Updates, Squared Penalty Norms, and Contraction/Transpose Typos (`Section 4, lines 535–600`)

- **Compiled statement**: Theorem 4.1 (`NTF_unmixing_Einstein.tex`, lines 559–566) states that the solutions of the quadratic subproblems (4.1) and (4.2) are obtained by the multiplicative updates (4.5) and (4.6). In addition, lines 535, 543, 549–550, 571, and 575 write $\frac{\lambda_{\mathcal{Y}}}{2}\left\Vert \mathcal{Y} - \mathcal{P}\right\Vert_F$ and $\frac{\lambda_{\mathcal{X}}}{2}\left\Vert \mathcal{X} - \mathcal{Q}\right\Vert_F$ without the Frobenius norm square; lines 563 and 598 write $\mathcal{Y}_k^T$ in place of $\mathcal{Y}_k$ in $\mathcal{X}_{k+1}^T *_1 \mathcal{X}_{k+1} *_1 \mathcal{Y}_k$; and line 595 writes $*_1$ in place of $*_2$ in $\mathcal{X}_k *_1 \mathcal{Y}_k *_2 \mathcal{Y}_k^T$.
- **Note**: Equations (4.5) and (4.6) are single rescaled gradient-descent steps $\mathcal{X}_{k+1} = \mathcal{X}_k - \theta_{\mathcal{X}_k} .* \nabla F(\mathcal{X}_k)$ (`multUpdateX`, `multUpdateY`). A single step from a non-stationary positive iterate $\mathcal{X}_k > 0$ does not in general vanish the gradient or minimize $F(\mathcal{X})$; rather, strictly positive fixed points of the update maps coincide with global minimizers. The squared Frobenius penalties (`subproblemF`, `subproblemG`, `splitUnmixingObjective`), un-transposed `Y_k` (`gradSubproblemG`, `multUpdateY`), and `*_2` contraction with `Y_k^T` (`gradSubproblemF`, `multUpdateX`) are required for the gradients and dimension matching on lines 551–552 and 587–591.
- **Counterexample**: `exists_not_isMinOn_subproblemF_multUpdateX` (`ErrataCounterexamples.lean`) exhibits strictly positive $(A, X_0, Y, Q)$ and $\lambda_X = 1$ for which `multUpdateX A Y Q 1 X₀` fails to minimize `subproblemF A Y Q 1`.
- **Amended theorems**: `sub_stepSizeX_mul_gradSubproblemF`, `sub_stepSizeY_mul_gradSubproblemG`, `multUpdateX_eq_self_iff_isMinOn`, and `multUpdateY_eq_self_iff_isMinOn` (`UnmixingOptimization.lean`) prove the rescaled gradient-descent identities and the exact equivalence between strictly positive fixed points and global minimizers.

### 7. Positive-Part Clipping in the $\ell_1$ Proximal Update (`Section 4, Equation (4.7), line 609`)

- **Compiled statement**: Equation (4.7) (`NTF_unmixing_Einstein.tex`, line 609) writes the proximal update for subproblem (4.3) as $\mathcal{P}_{k+1} = \bigl[\lvert \mathcal{Y}_{k+1} \rvert - \frac{\lambda_s}{\lambda_{\mathcal{Y}}}\bigr] .* \mathrm{sgn}(\mathcal{Y}_{k+1})$.
- **Note**: Without positive-part clipping $[\cdot]_+ = \max(\cdot, 0)$, entries satisfying $0 < \lvert (\mathcal{Y}_{k+1})_{ijk} \rvert < \lambda_s / \lambda_{\mathcal{Y}}$ flip sign instead of shrinking to $0$, violating non-negativity and strictly increasing the proximal objective.
- **Counterexample**: `exists_unclipped_prox_not_isMinOn_subproblemP` (`ErrataCounterexamples.lean`) evaluates the unclipped formula on $Y \equiv 1$ with $\lambda_Y = 1, \lambda_s = 2$, obtaining $-1 < 0$ and strictly larger `subproblemP` objective than `softThresholdTensor 2 Y = 0`.
- **Amended theorems**: `softThresholdTensor_prox_excess` and `existsUnique_isMinOn_subproblemP` (`UnmixingOptimization.lean`) prove that `softThresholdTensor (lamS / lamY) Y` with $\max(\lvert Y \rvert - \lambda_s / \lambda_{\mathcal{Y}}, 0)$ is the unique global minimizer of `subproblemP`.

### 8. Right-Hand Side Vector in Tensor TET (`Section 5, lines 714–718`)

- **Compiled statement**: In Section 5 (`NTF_unmixing_Einstein.tex`, lines 710–718), the TET linear system $A \gamma = b$ is written with matrix $A_{ij} = \langle \mathcal{Y}, \Delta^2 \mathcal{X}_{n+i+j-2} \rangle$ and right-hand side vector $b_i = \langle \mathcal{Y}, \Delta^2 \mathcal{X}_{n+i-1} \rangle$ ($i = 1, \dots, k$).
- **Note**: Using second differences $\Delta^2 \mathcal{X}_{n+i-1}$ makes $b$ identical to the first column of $A$, so $A e_1 = b$ holds identically and $\gamma = e_1$ is returned regardless of the sequence $\mathcal{X}_n$. The Petrov–Galerkin TET equation $\langle \mathcal{Y}, \Delta \mathcal{X}_n - \sum_{j=1}^k \gamma_j \Delta^2 \mathcal{X}_{n+j-1} \rangle = 0$ requires first differences $b_i = \langle \mathcal{Y}, \Delta \mathcal{X}_{n+i-1} \rangle$.
- **Counterexample**: `tetHankelMatrix_mulVec_single_zero` (`Extrapolation.lean`) proves that $A \cdot e_0$ equals `fun i ↦ tensorInner Y (fwdDiff2 X (n + i))` for every tensor sequence `X`.
- **Amended theorems**: `tetRhsVec` and `tensorTET_eq_limit` (`Extrapolation.lean`) use first differences `tensorInner Y (fwdDiff X (n + i))` and prove exact finite-step limit recovery for sequences satisfying a degree-$k$ minimal polynomial recurrence.

### 9. Slice $\ell_1$-Normalizer Carrier and Positivity (`Section 3, lines 363 & 369`)

- **Compiled statement**: Lines 363 and 369 define $\theta(\mathcal{A}) = \mathcal{A} *_M \mathcal{D}_{\mathcal{A}}$ and $\theta(\mathcal{X}) = \mathcal{X} *_1 \mathcal{D}_{\mathcal{X}}$, writing $\mathcal{D}_{\mathcal{A}}$ with indices $i_1 \dots i_N j_1 \dots j_M$ ($K = \min(N, M)$) and $\mathcal{D}_{\mathcal{X}}$ with indices $i_1 \dots i_N j$.
- **Note**: Contracting along the $M$ right modes of $\mathcal{A}$ requires $\mathcal{D}_{\mathcal{A}} \in \mathbb{R}^{J_1 \times \cdots \times J_M \times J_1 \times \cdots \times J_M}$ and $\mathcal{D}_{\mathcal{X}} \in \mathbb{R}^{r \times r}$, together with non-vanishing right slices so the $\ell_1$-norm denominators are strictly positive.
- **Formalized declarations**: `sliceNormDiag`, `isInvertibleTensor_sliceNormDiag`, and `thetaTensor` (`NonnegFactorization.lean`).

### 10. Non-Degeneracy Hypotheses in Lemma 3.4 (`Section 3, line 383`)

- **Compiled statement**: Lemma 3.4 states unconditionally for $\mathcal{A} \in \mathbb{R}_+^{I_1 \times \cdots \times I_N \times J_1 \times \cdots \times J_M}$ that $\mathrm{conv}(\theta(\mathcal{A}))$ and $\mathrm{Im}(\mathcal{A}) \cap \Delta_{I_1, \dots, I_N}$ have affine dimension $\mathrm{rank}(\mathcal{A}) - 1$.
- **Note**: When $\mathcal{A} = 0$, $\mathrm{Im}(0) \cap \Delta = \emptyset$ and $\mathrm{rank}(0) = 0$; likewise, zero right slices collapse to the origin under $\theta$ instead of lying on $\Delta$. The formalization therefore assumes `1 ≤ einsteinRank A` for `finrank_vectorSpan_tensorIm_inter_unitSimplex` and additionally `∀ j, rightSlice A j ≠ 0` for `finrank_vectorSpan_tensorConv_thetaTensor` (`NonnegFactorization.lean`).

### 11. Petrov–Galerkin Indexing and Algorithm 3 Operators (`Section 5, lines 684, 703, 726, 732–738`)

- **Compiled statement**: Line 684 writes $\sum_{j=0}^k \langle \mathcal{Y}_j, \Delta \mathcal{X}_{n+j} \rangle \alpha_j = 0$ for $j = 0, \dots, k$; line 703 writes $\mathcal{A} \times_{N+1} x$; lines 726 and 738 write $\mathcal{Q}^T *_{N+1} \mathcal{B}$; and Algorithm 3 writes $\mathcal{A} = [\Delta^2 \mathcal{X}_n, \dots, \Delta^2 \mathcal{X}_{n+k-2}]$ (line 736) and $\mathcal{A} = \mathcal{Q} *_{N+1} R$ (line 737).
- **Note**: The Petrov–Galerkin system (`IsPetrovGalerkinProj`) tests $\sum_{j=0}^k \alpha_j \Delta \mathcal{X}_{n+j}$ against the $k$ test tensors $\mathcal{Y}_i$ ($i \in \mathrm{Fin}\,k$); line 703 is the vector mode product $\mathcal{A} \bar{\times}_{N+1} x$ (`lastModeVecProd`); lines 726 and 738 contract the $N$ spatial modes via $\mathcal{Q}^T *_N \mathcal{B}$ (`einsteinContractRight_einsteinTranspose_apply`); line 736 runs up to $\Delta^2 \mathcal{X}_{n+k-1}$ (`stackFwdDiffs2`); and line 737 is $\mathcal{Q} \times_{N+1} R^T$ (`IsEinsteinQR`, `Extrapolation.lean`).

## Source & Attribution

- **Title**: *Non-negative Einstein tensor factorization for unmixing hyperspectral images*
- **Author(s)**: Anas El Hachimi, Khalide Jbilou, Ahmed Ratnani
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2406.11471 (`arXiv:2406.11471v1`); arXiv math.NA (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Formalization License**: Apache-2.0 (see `formalization.yaml`).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, propositions, lemmas, theorems, algorithms, and evaluation metrics in Sections 2–6 of `NTF_unmixing_Einstein.tex` (`arXiv:2406.11471v1`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Section 6 benchmark tables and figures (synthetic Exponential, Legendre, DC1–DC3, and AVIRIS Jasper Ridge / Samson experiments run in MATLAB) are empirical numerical evaluations rather than mathematical theorems; the Section 6 evaluation formulas (`MSE`, `MSE_Y`, `SAM_i`, `SAM`, and band-sparsity parameter $\lambda_s$) are formalized in `UnmixingOptimization.lean`.
- Where compiled equations or hypotheses in `arXiv:2406.11471v1` require sharpening to hold under the paper's standing assumptions, `## Formalization Notes` and `ErrataCounterexamples.lean` document the exact discrepancy, provide a compiling counterexample on genuine tensor/matrix carriers, and link to the sharp amended theorem.

## Module Map

| Module | Coverage in `NTF_unmixing_Einstein.tex` (`arXiv:2406.11471v1`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2406.11471/Preliminaries.lean` | Section 2 (lines 138–221): Definitions 2.1–2.2, Propositions 2.3–2.4 | `Tensor`, `unfoldMat`, `modeProd`, `modeVecProd`, `einsteinProd`, `einsteinTranspose`, `IsModeDiagonalTensor`, `IsPseudoDiagonalTensor`, `einsteinId`, `IsOrthonormalTensor`, `IsInvertibleTensor`, `einsteinTrace`, `tensorInner`, `frobNorm`, `einsteinRank` |
| `Papers/arxiv-2406.11471/Decompositions.lean` | Section 2 (lines 224–283): Theorem 2.5, Definition 2.6, Algorithm 1 (E-QR) | `tensorSingularValues`, `exists_tensor_svd_pseudoDiagonal`, `exists_tensor_svd_modeDiagonal`, `exists_tensor_svd_outerProd_sum`, `HasLeftTensorInverse`, `HasRightTensorInverse`, `einsteinQRQ`, `einsteinQRR`, `isEinsteinQR_einsteinQR` |
| `Papers/arxiv-2406.11471/NonnegFactorization.lean` | Section 3 (lines 290–461): Definitions 3.1–3.3, Lemmas 3.4 & 3.6, Theorems 3.5 & 3.8 | `IsExactENTF`, `einsteinNonnegRank`, `tensorCone`, `tensorIm`, `tensorConv`, `unitSimplex`, `tensorAff`, `thetaTensor`, `finrank_vectorSpan_tensorIm_inter_unitSimplex`, `einsteinNonnegRank_eq_of_einsteinRank_eq_two`, `einsteinNonnegRank_eq_einsteinRank_of_nonnegRank_le_two_or_min_eq` |
| `Papers/arxiv-2406.11471/Uniqueness.lean` | Section 3 (lines 419–502): Definition 3.7, Lemma 3.9, Theorem 3.10 | `IsPosMonomialMatrix`, `isPosMonomialMatrix_iff_isUnit_and_nonneg_inv`, `IsUniqueENTF`, `existsUnique_invertible_of_isExactENTF_einsteinRank`, `isUniqueENTF_iff_forall_isPosMonomialMatrix`, `isUniqueENTF_of_anchor_indices` |
| `Papers/arxiv-2406.11471/UnmixingOptimization.lean` | Section 4 (lines 503–671) & Section 6 (lines 798–823): Theorem 4.1, Algorithm 2 (ENTF), ASC augmentation, quality metrics | `l1UnmixingObjective`, `splitUnmixingObjective`, `subproblemF`, `subproblemG`, `subproblemP`, `multUpdateX`, `multUpdateY`, `multUpdateX_eq_self_iff_isMinOn`, `softThresholdTensor`, `lowRankUpdateQ`, `entfStep`, `entfIter`, `augmentHyperspectral`, `augmentEndmember`, `bandSparsityParam`, `tensorMSE`, `abundanceMSE`, `endmemberSAM`, `meanSAM` |
| `Papers/arxiv-2406.11471/Extrapolation.lean` | Section 5 (lines 672–792): linear extrapolation, Petrov–Galerkin (MPE/RRE/MMPE), Algorithms 3–6 (Tensor RRE, TET, ENTF-RRE, ENTF-TET) | `linearExtrapolate`, `forall_tendsto_linearExtrapolate_iff_sum_eq_one`, `IsPetrovGalerkinProj`, `tensorRRE`, `tensorRRE_eq_limit`, `tensorTET`, `tensorTET_eq_limit`, `entfRREIter`, `entfTETIter` |
| `Papers/arxiv-2406.11471/ErrataCounterexamples.lean` | Section 2–5 statement discrepancies | `exists_einsteinProd_matToTensor_ne_firstModeProd_transpose`, `exists_not_isMinOn_subproblemF_multUpdateX`, `exists_unclipped_prox_not_isMinOn_subproblemP`, `compiled_errata_counterexamples_summary` |
| `Papers/arxiv-2406.11471.lean` | Top-level export module | Re-exports all modules above |
