# Constructing Structured Tensor Priors for Bayesian Inverse Problems (`arXiv:2406.17597v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, theorems, algorithms, and analytical
examples of Kim Batselier, *Constructing structured tensor priors for Bayesian inverse problems*,
`arXiv:2406.17597v1` (2024-06-25).

## Formalization Notes

The notes below record minor mathematical statement discrepancies encountered while formalizing the
compiled LaTeX source of Kim Batselier, *Constructing structured tensor priors for Bayesian inverse
problems*, `arXiv:2406.17597v1` (`ex_article.tex`). Each item pairs
the literal source phrasing with a compiling Lean 4 counterexample or separation witness and the
amended formulation proved under standard Lean axioms in `namespace Papers.arxiv_2406_17597`.

---

### 1. Symmetric Tensor Permutation Matrix (`arXiv:2406.17597v1`, Definition 2.8, `ex_article.tex:331-333`)

- **Compiled statement**: Definition 2.8 writes: *"Let $\boldsymbol{S}$ be the permutation matrix
  such that all entries of $\tilde{\boldsymbol{w}} := \boldsymbol{S}\,\mathrm{vec}(\mathcal{W})$
  satisfy $\tilde{w}_{j_1,\ldots,j_D} = w_{\pi(j_1,\ldots,j_D)}$, where $\pi(j_1,\ldots,j_D)$ is
  any permutation of the indices. A $\boldsymbol{S}$-invariant tensor $\mathcal{W}$ is per
  definition a symmetric tensor."*
- **Note**: For a fixed mode permutation $\pi \in S_D$, invariance under the induced entry
  permutation enforces constancy only along cyclic $\langle \pi \rangle$-orbits of mode tuples.
  Once $D = 3, J \ge 3$ (where $S_3$ has faithful orbits of size $6$, while every $\pi \in S_3$ has
  order at most $3$) or $D = 4, J \ge 2$ (where $(0,0,1,1)$ has $S_4$-orbit of size $\binom{4}{2}
  = 6$, while every $\pi \in S_4$ has order at most $4$), no single mode permutation $\pi \in S_D$
  characterizes full tensor symmetry (`Hypermatrix.IsSymmetric`). Later in Example 7.3
  (`ex_article.tex:868-875`), the paper clarifies the intended construction: $\boldsymbol{S}$ is
  the entry permutation matrix whose disjoint cycles traverse the full $S_D$-orbits of multi-indices
  (having order $K = D!$ when $D \le J$, e.g. $K = 2$ for $D = 2$ and $K = 6$ for $D = 3$).
- **Lean witnesses & amended statements** ([`PermutationTensors.lean`](Papers/arxiv_2406_17597/PermutationTensors.lean)):
  - Disproofs for a single mode permutation: `not_exists_single_modePerm_symmetric_three` ($D = 3,
    J \ge 3$) and `not_exists_single_modePerm_symmetric_four_two` ($D = 4, J = 2$); boundary check
    `isCyclicSymmetricTensor_three_two_iff` ($D = 3, J = 2$, where a $3$-cycle suffices).
  - Repaired orbit-cycle formulation: `symmetricOrbitMatrix`,
    `isPermInvariantTensor_symmetricOrbitMatrix_iff`, and `permOrder_symmetricOrbitMatrix`.

---

### 2. Cycle Count vs. Matrix Rank of the Hankel Permutation Matrix (`arXiv:2406.17597v1`, Definition 2.10 remark, `ex_article.tex:345`)

- **Compiled statement**: Immediately following Definition 2.10 (`ex_article.tex:342-345`), the
  text states: *"This implies that $\boldsymbol{H}$ consists of $JD - D + 1$ permutation cycles and
  $\mathrm{rank}(\boldsymbol{H}) = JD - D + 1$."*
- **Note**: Because $\boldsymbol{H} \in \mathbb{R}^{J^D \times J^D}$ is a permutation
  matrix, $\boldsymbol{H}$ is invertible and has full matrix rank $J^D$ rather than $JD - D + 1$
  (for example, for $D = 2, J = 2$, $J^D = 4 \neq 3 = JD - D + 1$). The quantity
  $D(J - 1) + 1 = JD - D + 1$ is both the number of disjoint permutation cycles of $\boldsymbol{H}$
  and (by Theorem 5.1) the rank of the associated Hankel prior covariance matrix $\boldsymbol{P}_0$.
- **Lean witnesses & amended statements** ([`PermutationTensors.lean`](Papers/arxiv_2406_17597/PermutationTensors.lean)):
  - Cycle count (`1 ≤ D`, `1 ≤ J`): `orbitCount_hankelOrbitPerm`
    (`TauCeti.orbitCount (hankelOrbitPerm D J) = D * (J - 1) + 1`).
  - Full matrix rank of the permutation matrix: `rank_hankelOrbitMatrix`
    (`(hankelOrbitMatrix D J).rank = J ^ D`).

---

### 3. Non-Wrapping Toeplitz Diagonals vs. Modular Wraparound (`arXiv:2406.17597v1`, Definition 2.11, `ex_article.tex:346-349`)

- **Compiled statement**: Definition 2.11 (`ex_article.tex:346-348`) states: *"Let
  $\boldsymbol{T} \in \mathbb{R}^{J^D \times J^D}$ be the permutation matrix that cyclically
  permutes all indices $j_d \mapsto j_d + 1$, where $J_d + 1 \mapsto 1 \; (d = 1,\ldots,D)$. A
  $\boldsymbol{T}$-invariant tensor $\mathcal{W}$ is called a Toeplitz tensor."* Line 349 then
  adds: *"A special case of a Toeplitz tensor is a circulant tensor"* (Definition 2.12).
- **Note**: Applying the literal coordinatewise wraparound rule $J_d + 1 \mapsto 1$ in every
  mode produces the modular shift permutation of Definition 2.12 (`circulantShiftMatrix`), making
  Definitions 2.11 and 2.12 identical and excluding non-circulant Toeplitz matrices such as
  $\begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$. Standard Toeplitz structure requires constancy
  along each non-wrapping diagonal $k_d - j_d = z$ ($z \in \mathbb{Z}$), which is a $\boldsymbol{P}$-invariant
  structure under the permutation cycling each constant-difference diagonal independently.
- **Lean witnesses & amended statements** ([`PermutationTensors.lean`](Papers/arxiv_2406_17597/PermutationTensors.lean)):
  - Equivalence of literal coordinatewise wraparound with the circulant shift:
    `wraparoundShiftMatrix_eq_circulantShiftMatrix`, and $2 \times 2$ separation witness
    `upperUnitTwoTensor_isToeplitz_not_isCirculant`.
  - Repaired non-wrapping diagonal formulation: `IsToeplitzTensor`, `toeplitzDiagMatrix`,
    `isPermInvariantTensor_toeplitzDiagMatrix_iff`, `isToeplitzTensor_two_iff_exists_toeplitz`
    (matching `Matrix.toeplitz`), and `IsCirculantTensor.isToeplitzTensor`.

---

### 4. Nullspace Inclusion vs. Full Nullspace Span (`arXiv:2406.17597v1`, Theorem 3.1, `ex_article.tex:359-378`)

- **Compiled statement**: Theorem 3.1 states that the Gaussian prior
  $\mathcal{N}(\boldsymbol{w}_0, \boldsymbol{P}_0)$ of $(\boldsymbol{A}, \boldsymbol{b})$-constrained
  tensors has $\boldsymbol{A}\boldsymbol{w}_0 = \boldsymbol{b}$ and *"the columns of
  $\sqrt{\boldsymbol{P}_0}$ span the right nullspace of $\boldsymbol{A}$"*. In the proof
  (`ex_article.tex:371-377`), requiring $\boldsymbol{A}(\boldsymbol{w}_0 +
  \sqrt{\boldsymbol{P}_0}\,\boldsymbol{x}) = \boldsymbol{b}$ for all $\boldsymbol{x}$ yields
  $\boldsymbol{A}\boldsymbol{w}_0 = \boldsymbol{b}$ and $\boldsymbol{A}\sqrt{\boldsymbol{P}_0} =
  \boldsymbol{0}$, from which the proof concludes that the columns of $\sqrt{\boldsymbol{P}_0}$
  span $\ker \boldsymbol{A}$.
- **Note**: The algebraic condition $\boldsymbol{A}\sqrt{\boldsymbol{P}_0} = \boldsymbol{0}$
  is equivalent to column-space *inclusion* $\mathrm{range}(\sqrt{\boldsymbol{P}_0}) \subseteq
  \ker \boldsymbol{A}$ (which characterizes almost-sure satisfaction of $\boldsymbol{A}\boldsymbol{w}
  = \boldsymbol{b}$), whereas full *span* equality $\mathrm{range}(\sqrt{\boldsymbol{P}_0}) =
  \ker \boldsymbol{A}$ is strictly stronger whenever $\dim(\ker \boldsymbol{A}) \ge 2$ and
  characterizes exact equality between the topological support of
  $\mathcal{N}(\boldsymbol{w}_0, \boldsymbol{P}_0)$ and the full affine space
  $\{\boldsymbol{w} \mid \boldsymbol{A}\boldsymbol{w} = \boldsymbol{b}\}$.
- **Lean witnesses & amended statements** ([`NullspacePrior.lean`](Papers/arxiv_2406_17597/NullspacePrior.lean)):
  - Non-degenerate $\mathbb{R}^3$ separation witness ($\dim \ker \boldsymbol{A} = 2$, rank-$1$
    nonzero $\boldsymbol{P}_0$): `nullspace_almostSure_vs_support_counterexample`.
  - Both exact equivalences: `ae_mem_constrainedEuclideanSet_iff_of_isCovSqrtFactor`
    ($\mathrm{range}(\boldsymbol{B}) \subseteq \ker \boldsymbol{A}$) and
    `support_multivariateGaussian_eq_constrainedEuclideanSet_iff`
    ($\mathrm{range}(\boldsymbol{B}) = \ker \boldsymbol{A}$).

---

### 5. Nonzero Witness Requirement for Skew-Invariant Even Order (`arXiv:2406.17597v1`, Lemma 4.2, `ex_article.tex:504-511`)

- **Compiled statement**: Lemma 4.2 states *"A skew-$\boldsymbol{P}$-invariant structure has an
  even order $K$"*, arguing from $\boldsymbol{P}^K \boldsymbol{w} = \boldsymbol{I}\boldsymbol{w} =
  (-1)^K \boldsymbol{w}$ that $(-1)^K = 1$.
- **Note**: Cancelling $\boldsymbol{w}$ in $\boldsymbol{w} = (-1)^K \boldsymbol{w}$ requires
  the existence of a *nonzero* skew-$\boldsymbol{P}$-invariant vector $\boldsymbol{w} \neq
  \boldsymbol{0}$. For any permutation matrix $\boldsymbol{P}$ of odd order $K$ (for example, a
  $3$-cycle on $2 \times 2$ tensor entries, $K = 3$), $\boldsymbol{w} = \boldsymbol{0}$ satisfies
  $(-\boldsymbol{I} - \boldsymbol{P})\boldsymbol{w} = \boldsymbol{0}$, and no nonzero
  skew-$\boldsymbol{P}$-invariant tensor exists.
- **Lean witnesses & amended statements** ([`PermutationCovariance.lean`](Papers/arxiv_2406_17597/PermutationCovariance.lean)):
  - $2 \times 2$ tensor counterexample ($K = 3$): `threeCycleFinFourMatrix`,
    `isSkewPermInvariant_threeCycleFinFourMatrix_zero`, and
    `not_even_permOrder_threeCycleFinFourMatrix`.
  - Necessary and sufficient characterization:
    `even_permOrder_of_exists_isSkewPermInvariant_ne_zero` and
    `even_permOrder_permMatrix_iff_exists_isSkewPermInvariant_ne_zero`.

---

### 6. Square-Root Least-Squares Change of Variables (`arXiv:2406.17597v1`, Subsection 6.2, `ex_article.tex:731-752`)

- **Compiled statement**: Subsection 6.2 substitutes $\boldsymbol{x}:= \boldsymbol{P}_0^{-1}
  (\boldsymbol{w}_+ - \boldsymbol{w}_0)$ and $\boldsymbol{z}:= \boldsymbol{y} -
  \boldsymbol{\Phi}\boldsymbol{w}_0$ into the stacked square-root least-squares system
  $\begin{pmatrix} \sqrt{\boldsymbol{\Sigma}^{-1}}\boldsymbol{\Phi} \\
  \sqrt{\boldsymbol{P}_0^{-1}} \end{pmatrix} \boldsymbol{w}_+ \approx
  \begin{pmatrix} \sqrt{\boldsymbol{\Sigma}^{-1}}\boldsymbol{y} \\
  \sqrt{\boldsymbol{P}_0^{-1}}\boldsymbol{w}_0 \end{pmatrix}$ and writes the transformed system as
  $\begin{pmatrix} \sqrt{\boldsymbol{\Sigma}^{-1}}\boldsymbol{\Phi}\boldsymbol{P}_0 \\
  \boldsymbol{I} \end{pmatrix} \boldsymbol{x} \approx
  \begin{pmatrix} \sqrt{\boldsymbol{\Sigma}^{-1}}\boldsymbol{z} \\ \boldsymbol{0} \end{pmatrix}$
  with recovery $\boldsymbol{w}_+ = \boldsymbol{P}_0\boldsymbol{x} + \boldsymbol{w}_0$.
- **Note**: Substituting $\boldsymbol{w}_+ - \boldsymbol{w}_0 = \boldsymbol{P}_0
  \boldsymbol{x}$ into the bottom block $\sqrt{\boldsymbol{P}_0^{-1}}(\boldsymbol{w}_+ -
  \boldsymbol{w}_0)$ produces $\sqrt{\boldsymbol{P}_0}\,\boldsymbol{x}$ rather than
  $\boldsymbol{I}\boldsymbol{x}$. Under unweighted Euclidean normal equations, the displayed matrix
  yields $(\boldsymbol{P}_0^T \boldsymbol{\Phi}^T \boldsymbol{\Sigma}^{-1} \boldsymbol{\Phi}
  \boldsymbol{P}_0 + \boldsymbol{I})\boldsymbol{x} = \boldsymbol{P}_0^T \boldsymbol{\Phi}^T
  \boldsymbol{\Sigma}^{-1}\boldsymbol{z}$, which recovers $\boldsymbol{w}_+$ when $\boldsymbol{P}_0$
  is idempotent ($\boldsymbol{P}_0^2 = \boldsymbol{P}_0$), but differs from $\boldsymbol{w}_+$ for
  general positive-definite $\boldsymbol{P}_0$ (e.g. $\boldsymbol{P}_0 = 2\boldsymbol{I}_2$). Exact
  recovery for arbitrary positive-definite $\boldsymbol{P}_0$ holds either via the
  $\boldsymbol{P}_0$-weighted normal equation $(\boldsymbol{P}_0^T \boldsymbol{\Phi}^T
  \boldsymbol{\Sigma}^{-1} \boldsymbol{\Phi} \boldsymbol{P}_0 + \boldsymbol{P}_0)\boldsymbol{x} =
  \boldsymbol{P}_0^T \boldsymbol{\Phi}^T \boldsymbol{\Sigma}^{-1}\boldsymbol{z}$ or via the
  square-root change of variables $\boldsymbol{w}_+ = \sqrt{\boldsymbol{P}_0}\,\boldsymbol{x} +
  \boldsymbol{w}_0$.
- **Lean witnesses & amended statements** ([`BayesianPosterior.lean`](Papers/arxiv_2406_17597/BayesianPosterior.lean)):
  - Non-degenerate `Fin 2` counterexample ($\boldsymbol{P}_0 = 2\boldsymbol{I}_2$,
    $\boldsymbol{\Phi} = \boldsymbol{\Sigma} = \boldsymbol{I}_2$):
    `covChange_literal_counterexample`.
  - Exact characterizations: `normalEq_sqrtLeastSquares_iff_eq_posteriorMean`,
    `covChange_weightedNormalEq_iff_eq_posteriorMean`, and
    `covChange_psdSqrt_normalEq_iff_eq_posteriorMean`.

## Source & Attribution

- **Title**: *Constructing structured tensor priors for Bayesian inverse problems*
- **Author(s)**: Kim Batselier (Delft Center for Systems and Control, Delft University of
  Technology)
- **Copyright**: Copyright © 2024 Kim Batselier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.17597 (`arXiv:2406.17597v1`, submitted 2024-06-25);
  arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2406.17597v1` (`ex_article.tex`
  with shared preamble `ex_shared.tex`; the uncompiled template stub `ex_supplement.tex` is not
  part of the compiled article).
- **Coverage**:
  - **Sections 1–6 & Subsection 7.1**: All compiled definitions, lemmas, theorems, recursive and
    sampling algorithms, and analytical examples are formalized inside
    `namespace Papers.arxiv_2406_17597`.
  - **Subsections 7.2 & 7.3 (`ex_article.tex:901-1002`)**: Numerical simulation experiments
    (completion of a $10 \times 10$ Hankel matrix from random noisy entries and one-vs-all random
    Fourier feature classification on MNIST, accompanied by singular-value plots and empirical
    error/accuracy tables from Pluto/Julia notebooks) introduce no new mathematical theorems beyond
    the Gaussian forward/posterior model and structured tensor priors formalized in Sections 1–6
    and Subsection 7.1.
- **Formalization notes**: Minor statement discrepancies encountered during formalization are
  documented alongside compiling witnesses in `## Formalization Notes`.

## Module Architecture & Source Correspondence

All declarations live in `namespace Papers.arxiv_2406_17597` and are re-exported by
[`Papers/arxiv_2406_17597.lean`](Papers/arxiv_2406_17597/):

| Module | Paper Sections | Key Formalized Content |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2406_17597/Defs.lean) | §1.1, Def. 2.6, §4 | Real $D$-way tensors `TensorArray` / `UniformTensor`, column-major index merger `multiIndexEquiv` (`Matrix.colMajorEquiv`) and vectorization `tensorVec` (`Matrix.colMajorVecEquiv`), $(\boldsymbol{A}, \boldsymbol{b})$-constraints `IsConstrainedTensor` & `constrainedEuclideanSet`, rectangular square-root factors `IsCovSqrtFactor` & `psdSqrt` (`CFC.sqrt`), $(\text{skew-})\boldsymbol{P}$-invariance, `permOrder`, `permCovMatrix`, and `skewPermCovMatrix`. |
| [`StructuredTensors.lean`](Papers/arxiv_2406_17597/StructuredTensors.lean) | §§2.1–2.2, Exs. 2.3, 2.5, 7.1, 7.2 | Fixed-entry selection `fixedEntryMatrix`; lower/upper-triangular tensors and stacked Kronecker constraint matrices `lowerTriangularConstraintMatrix` / `upperTriangularConstraintMatrix` (including the $18 \times 27$ structure and $17$-zero count for $3 \times 3 \times 3$ tensors); reverse-ordered Kronecker product `iteratedModeKronecker`, $n$-mode sum contractions `modeSumFactor`, $2 \times 3$ row-sum example, and explicit block-nullspace sampling `lastModeSumNullMatrix`. |
| [`PermutationTensors.lean`](Papers/arxiv_2406_17597/PermutationTensors.lean) | §2.3, Exs. 7.3, 7.4 | Eigenvector constraints and orbit-cycle permutations `partitionCyclePerm` (`Finpartition.formPerm`); cyclic symmetric (`cyclicShiftMatrix`, Matlab stride-row identity, equivalence with `Hypermatrix.IsSymmetric` for $D = 2$ and strictness for $D = 3, J \ge 3$), symmetric (`symmetricOrbitMatrix`, order $D!$ when $D \le J$), centrosymmetric (`reversalMatrix`), Hankel (`hankelOrbitMatrix`, cycle count $D(J - 1) + 1$), Toeplitz (`toeplitzDiagMatrix`, equivalence with `Matrix.toeplitz`), and circulant (`circulantShiftMatrix`, equivalence with `Matrix.circulant`) tensors. |
| [`NullspacePrior.lean`](Papers/arxiv_2406_17597/NullspacePrior.lean) | §3, Thm. 3.1, §3.1, Alg. 3.1 | Column-space identity $\mathrm{range}(\boldsymbol{B}) = \mathrm{range}(\boldsymbol{P}_0)$, almost-sure constraint characterization ($\mathrm{range}(\boldsymbol{B}) \subseteq \ker \boldsymbol{A}$), exact Gaussian support characterization $\mathrm{supp}(\mathcal{N}(\boldsymbol{w}_0, \boldsymbol{P}_0)) = \{\boldsymbol{w} \mid \boldsymbol{A}\boldsymbol{w} = \boldsymbol{b}\} \iff \boldsymbol{A}\boldsymbol{w}_0 = \boldsymbol{b} \land \mathrm{range}(\boldsymbol{B}) = \ker \boldsymbol{A}$, and Golub–Van Loan recursive nullspace algorithm `recursiveNullspaceBasis` preserving linear independence and column orthonormality (`Matrix.IsOrthonormalCols`). |
| [`PermutationCovariance.lean`](Papers/arxiv_2406_17597/PermutationCovariance.lean) | §4, Def. 4.1, Lemmas 4.2–4.11, Thm. 4.5, Alg. 4.1 | Permutation matrix orthogonality, skew-invariance even-order characterization, power periodicity and transpose identities, explicit covariance $\boldsymbol{P}_0 = \frac{1}{K}\sum_{k=1}^K \boldsymbol{P}^k$ (positive diagonal, symmetry, idempotency, $\{0,1\}$ eigenvalues, positive semidefiniteness, `psdSqrt`, Moore–Penrose `Matrix.pinv`, `Matrix.covariancePseudoInverse`, and Gaussian support), and matrix-free sampler `fastSamplePerm` pushing `stdGaussian` to `multivariateGaussian`. |
| [`SkewCovariance.lean`](Papers/arxiv_2406_17597/SkewCovariance.lean) | §4, Thm. 4.12 | Cycle-orbit length `orbitLen`, least-common-multiple order formula, exact cycle-parity diagonal formula (`1 / |C|` on even cycles, `0` on odd cycles), symmetry, idempotency, positive semidefiniteness, square root, pseudoinverse, and Gaussian support characterization for `skewPermCovMatrix` on even-order permutations (specialized to $J \times J$ skew-symmetric matrices for $J \ge 2$). |
| [`CycleSqrtCovariance.lean`](Papers/arxiv_2406_17597/CycleSqrtCovariance.lean) | §5, Thm. 5.1, Ex. 5.2 | Cycle quotient `PermCycleOrbit`, sparse $|\iota| \times R$ cycle-orthonormal square-root factor `cycleSqrtMatrix` (`Vᵀ * V = 1`, `V * Vᵀ = permCovMatrix`, $|\iota|$ nonzeros), even-cycle alternating-sign basis `skewCycleSqrtMatrix` spanning the skew-invariant eigenspace and factoring `skewPermCovMatrix`, and exact parameters ($400 \times 400$, $K = 232{,}792{,}560$, $R = 39$, $400$ nonzeros) for the $20 \times 20$ Hankel matrix example. |
| [`BayesianPosterior.lean`](Papers/arxiv_2406_17597/BayesianPosterior.lean) | §1, §§6.1–6.2 | Forward Frobenius measurement design `forwardDesignMatrix` (`Matrix.frobeniusInner`), precision-form posterior mean `posteriorMean` and covariance `posteriorCov`, Woodbury equivalence with the conditional Gaussian Markov kernel `EuclideanSpace.gaussianCondKernel`, hyperparameterized covariance `paramPriorCov`, and square-root least-squares change of variables (`sqrtLeastSquaresMatrix`, `covChangeMatrix`). |
| [`StructuredKernels.lean`](Papers/arxiv_2406_17597/StructuredKernels.lean) | §6.3, Ex. 6.1 | Dual structured kernel matrix `structuredKernelMatrix` and bilinear evaluation `structuredKernelEval`, dual recovery of `posteriorMean`, Kronecker polynomial features `polyFeatureVec` (`Matrix.iteratedKroneckerVec`), identity-prior polynomial kernel $(c + \boldsymbol{x}_i^T \boldsymbol{x}_j)^d$, and closed-form Kronecker evaluation of the centrosymmetric polynomial kernel $k_2$. |

## Shared Upstream Carriers

The formalization builds directly on canonical shared types and theorems across `Mathlib`,
`TauCeti`, and `PaperLib`:

- **Multi-way tensors & Kronecker operators**: `Matrix.colMajorEquiv`, `Matrix.colMajorVecEquiv`,
  `Matrix.iteratedKroneckerVec`, `Matrix.frobeniusInner`, `Matrix.multilinearContract`,
  `Matrix.IsOrthonormalCols`, `Matrix.modeKronOp`, `Hypermatrix.IsSymmetric`, `Matrix.toeplitz`,
  and `Matrix.circulant`.
- **Permutations, cycles & generalized inverses**: `Equiv.Perm.permMatrix`,
  `Matrix.IsPermutationMatrix`, `Equiv.Perm.SameCycle`, `Finpartition.formPerm`,
  `TauCeti.orbitCount`, `Matrix.IsMoorePenroseInverse`, `Matrix.pinv`,
  `Matrix.covariancePseudoInverse`, `CFC.sqrt`, and Woodbury matrix identities.
- **Multivariate Gaussian probability**: `ProbabilityTheory.multivariateGaussian`,
  `ProbabilityTheory.stdGaussian`, `TauCeti.covMatrix`, affine Gaussian pushforwards, topological
  measure support, and `EuclideanSpace.gaussianCondKernel`.
