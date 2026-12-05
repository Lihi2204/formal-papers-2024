# Schmidt Decomposition of Multipartite States (`arXiv:2411.02473v5`)

Lean 4 formalization of Mithilesh Kumar, *"Schmidt Decomposition of Multipartite States"* (`arXiv:2411.02473v5`), inside `namespace Papers.arxiv_2411_02473`, proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Schmidt Decomposition of Multipartite States*
- **Author(s)**: Mithilesh Kumar
- **Copyright**: Copyright © 2026 Mithilesh Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.02473 (`arXiv:2411.02473v5`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, lemma, theorem, corollary, algorithm, observation, and diagram correspondence in `main.tex` (`arXiv:2411.02473v5`, Sections 1–6 and Figure 1) is formalized in `Papers/arxiv-2411.02473/` and exported via `Papers/arxiv-2411.02473.lean`. All theorems depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Several statements in the source manuscript require side conditions or sharpened formulations (for instance, simultaneous bi-diagonalization instead of independent Gram diagonalizers, support-restricted unit decomposability, and nonzero linear-combination scalars); each discrepancy is documented with a compiling Lean counterexample and its sharp repaired formulation in [Formalization Notes](#formalization-notes).

## Module Overview

- [`Papers/arxiv-2411.02473.lean`](Papers/arxiv_2411_02473/) — Umbrella module re-exporting all submodules in `Papers.arxiv_2411_02473`.
- [`Defs.lean`](Papers/arxiv_2411_02473/Defs.lean) — Core definitions: normalized states, pure density matrices, orthonormal families, multipartite Schmidt decompositions (`HasSchmidtDecompOfRank`, `IsSchmidtDecomposable`), `schmidtNumber`, `HasSchmidtDimension`, unitary/simultaneous diagonalizability, positive commutation, bi-diagonalizing pairs, scaled unitaries, unit decomposability, multipartite slices, subsystem partitions, and purifications.
- [`MatrixBackground.lean`](Papers/arxiv_2411_02473/MatrixBackground.lean) — Section 2 matrix prerequisites: unitary spectral theorem for normal matrices, positive semidefiniteness and spectrum coincidence of $A^\dagger A$ and $AA^\dagger$, square and rectangular SVD, simultaneous diagonalization of commuting normal matrices, Gram diagonalization of positively commuting families, scaled unitaries, orthonormal extension to `Matrix.unitaryGroup`, plus counterexamples to arbitrary SVD pairs and shared-diagonal positive commutation.
- [`BidiagContraction.lean`](Papers/arxiv_2411_02473/BidiagContraction.lean) — Tripartite/quadripartite index adapters, unitary column/row contraction identities, Frobenius norm preservation, and positive commutation from simultaneous bi-diagonalization.
- [`Tripartite.lean`](Papers/arxiv_2411_02473/Tripartite.lean) — Section 2 tripartite characterization (`isSchmidtDecomposable_tripartite_iff`, `isSchmidtDecomposable_tripartite_square_iff`), explicit tripartite reconstruction algorithm (`tripartiteAlgorithmReconstruct`), and three-qubit parity counterexamples to literal `IsDiagonalizingPair` and single-slice selection.
- [`Quadripartite.lean`](Papers/arxiv_2411_02473/Quadripartite.lean) — Section 3 quadripartite characterization (`isSchmidtDecomposable_quadripartite_iff`), explicit reconstruction (`quadripartiteAlgorithmReconstruct`), and the $|0000\rangle$ counterexample to literal `rank = 1` unit decomposability.
- [`MultipartiteCharacterization.lean`](Papers/arxiv_2411_02473/MultipartiteCharacterization.lean) — Section 4 general $n$-partite characterization (`isSchmidtDecomposable_iff_isSimultaneouslyBidiagonalizableFamily`), constructive reconstruction algorithm (`multipartiteAlgorithmReconstruct`), necessity of `IsCentralMatrixFamily`, and the $|W\rangle$-state counterexample showing `IsCentralMatrixFamily` alone is insufficient.
- [`UnitaryClassification.lean`](Papers/arxiv_2411_02473/UnitaryClassification.lean) — Section 5 classification and tensor products: local unitary equivalence (`localUnitaryEquiv_iff_perm_coeffs`), Figure 1 equivariant bijection (`schmidtBasisEquiv_equivariant`), bipartite Schmidt decomposition, 2- and 3-qubit Schmidt basis classification, absence of 3-qubit rank-3 states, $2^{\lfloor n/2 \rfloor}$ $n$-qubit bound and equal-bipartition tightness, $\binom{m-1}{n-1}$ composition count and tensor-product Schmidt dimension (`hasSchmidtDimension_groupedTensorProductState`, `tensorProduct_schmidtDimension_ways`), and the $\alpha = 0$ rank-inequality counterexample.
- [`ReducedDensity.lean`](Papers/arxiv_2411_02473/ReducedDensity.lean) — Section 5 reduced density matrices (`thm:reduced`, `thm:reducedTripartite`, and general `subsetReducedDensity_eq_mul_conjTranspose`), equality of `schmidtNumber` and reduced-density-matrix rank (`rank_marginal_eq_schmidtNumber`, `rank_subsetReducedDensity_eq_schmidtNumber`), linear-combination rank inequality (`schmidtNumber_linear_comb_ge_abs_sub`), and proof that `wState` is not Schmidt decomposable despite spanning rank-1 basis states.
- [`Purification.lean`](Papers/arxiv_2411_02473/Purification.lean) — Section 6 purification theory: existence of purifications (`exists_isPurification_of_card_ge_rank`), unitary and isometric equivalence (`exists_unitaryGroup_eq_ancillaUnitaryAct_of_isPurification`, `exists_isometry_eq_ancillaIsoAct_of_isPurification`), invariance of Schmidt decomposability and `schmidtNumber` across all ancilla dimensions (`purification_isSchmidtDecomposable_dichotomy`), and witnesses via `mixedBellDiagDensity` (`ghzPurification`) and `pureDensity wState`.
- [`ComplexityDefs.lean`](Papers/arxiv_2411_02473/ComplexityDefs.lean) — Section 5 `SCHMIDT-PARTITION` decision problem (`SchmidtPartitionInstance`, `encodeSchmidtPartition`, `schmidtPartitionLanguage`), `maxBipartitionSchmidtRank`, quantum Schmidt-rank equivalence bridge (`exists_bipartition_hasPartitionedSchmidtDecomp_iff`), and effective Chebyshev prime bound `nth_prime_le`.
- [`ComplexityVerifier.lean`](Papers/arxiv_2411_02473/ComplexityVerifier.lean) — Binary arithmetic and polynomial-time verifier `spVerify` (`spVerify_computableInPolyTime`).
- [`ComplexityNP.lean`](Papers/arxiv_2411_02473/ComplexityNP.lean) — Soundness and completeness of `spVerify`, proving unconditional membership `schmidtPartitionLanguage_inNP`.
- [`BinaryBigInt.lean`](Papers/arxiv_2411_02473/BinaryBigInt.lean) — Polynomial-time prime enumeration `primeOfIdx`, fixed-width binary arithmetic, and the polynomial-time reduction `x3cToSchmidtPartition`.
- [`ComplexityProof.lean`](Papers/arxiv_2411_02473/ComplexityProof.lean) — Unconditional `NP`-completeness of `schmidtPartitionLanguage` via prime-product Karp reduction from `exactThreeCoverLanguage` (`schmidtPartitionLanguage_isNPComplete`), optimization collapse corollaries (`inP_eq_inNP_of_computableInPolyTime_maxBipartitionSchmidtRank`), and asymmetric witness separation.
- [Formalization Notes](#formalization-notes) — Statement discrepancies in `arXiv:2411.02473v5` with Lean counterexamples and repaired formulations.

## Verification

Build and verify the formalization from the repository root with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2411_02473'
lake exe axioms --module 'Papers.arxiv_2411_02473'
```

## Formalization Notes

This document records claims and proof steps in the compiled source `main.tex` (`arXiv:2411.02473v5`, Mithilesh Kumar, *"Schmidt Decomposition of Multipartite States"*) that do not hold literally as stated under the paper's standing hypotheses, together with verified Lean 4 counterexamples and sharp repaired formulations in `Papers.arxiv_2411_02473`.

---

### 1. Independent Gram diagonalizers in SVD (Theorem 3, `main.tex:149–151`)

- **Source claim (Theorem 3, `main.tex:149–151`)**: *"For any matrix $A$, let $P$ diagonalizes $AA^\dagger$ and $Q$ diagonalizes $A^\dagger A$, then $P^\dagger A Q^\dagger$ is diagonal."*
- **Issue**: Choosing $P$ and $Q$ independently to diagonalize $AA^\dagger$ and $A^\dagger A$ does not guarantee that $P^\dagger A Q^\dagger$ is diagonal when $A$ has repeated singular values (for instance $A = I_2$), since arbitrary unitary freedom inside degenerate eigenspaces allows $P$ and $Q$ to differ by a non-diagonal unitary.
- **Lean counterexample**: `counterexample_svd_arbitrary_diagonalizing_pair` in `Papers/arxiv-2411.02473/MatrixBackground.lean`, using $A = I_2$, $P = I_2$, and $Q = H_2$ (`hadamard2`), where $P$ and $Q$ diagonalize $AA^\dagger$ and $A^\dagger A$ yet $P^\dagger A Q^\dagger = H_2$ has nonzero off-diagonal entries.
- **Sharp repair**: `exists_unitary_svd` and `exists_unitary_bidiagonalize_nonneg` in `Papers/arxiv-2411.02473/MatrixBackground.lean` (existence of a coupled unitary pair $(P, Q)$ bi-diagonalizing $A$).

### 2. Shared diagonal matrix for positively commuting families (Lemma 1, `main.tex:170–178`)

- **Source claim (Lemma 1, `main.tex:170–178`)**: *"If $\mathcal{A}$ commutes positively, then there exists unitary matrices $P$ and $Q$ such that for each $A_i \in \mathcal{A}$ (1) $A_i^\dagger A_i = Q^\dagger D_i Q$ and (2) $A_i A_i^\dagger = P D_i P^\dagger$ where $D_i$ are positive semi-definite and diagonal."*
- **Issue**: Although each pair $A_i^\dagger A_i$ and $A_i A_i^\dagger$ shares the same nonzero eigenvalue multiset (`filter_map_eigenvalues_conjTranspose_mul_self_eq`), when multiple matrices $A_i$ are diagonalized simultaneously by a single $(P, Q)$, their eigenvalues need not sit at the **same** diagonal index positions across all $i$, so a single diagonal matrix $D_i$ cannot serve both equations simultaneously. (For general $m \times n$ matrices, $A_i^\dagger A_i$ and $A_i A_i^\dagger$ also have different dimensions $n \times n$ and $m \times m$.)
- **Lean counterexample**: `counterexample_positivelyCommutes_no_diagonalizingPair` in `Papers/arxiv-2411.02473/MatrixBackground.lean`, taking $A_0 = E_{00}$ and $A_1 = E_{01}$ in $M_2(\mathbb{C})$. Here $A_0^\dagger A_0 = \mathrm{diag}(1, 0)$, $A_1^\dagger A_1 = \mathrm{diag}(0, 1)$, and $A_0 A_0^\dagger = A_1 A_1^\dagger = E_{00}$, so $\mathcal{A}$ positively commutes, yet no unitary pair $(P, Q)$ satisfies `IsDiagonalizingPair A P Q` because $A_0 A_0^\dagger = A_1 A_1^\dagger$ forces $D_0 = D_1$, contradicting $A_0^\dagger A_0 \ne A_1^\dagger A_1$.
- **Sharp repair**: `exists_unitary_simultaneous_gram_diagonalize_of_positivelyCommutes` in `Papers/arxiv-2411.02473/MatrixBackground.lean` (simultaneous unitary diagonalization of $\{A_i^\dagger A_i\}$ by $Q$ and $\{A_i A_i^\dagger\}$ by $P$ with independent nonnegative diagonal spectra $d_R(i)$ and $d_L(i)$).

### 3. Literal Theorem 5 and single-slice selection (`main.tex:205–211`, `250–254`)

- **Source claims (Theorem 5, `main.tex:205–211` and Section 2.1 Algorithm, `main.tex:250–254`)**: Theorem 5 (`\label{thm:tripartite}`) states that a tripartite state $|\psi\rangle$ is Schmidt decomposable iff its matrix set $\mathcal{A}$ positively commutes and $S = [\mathrm{diag}(P^\dagger A_i Q^\dagger)]$ is scaled unitary for a diagonalizing pair $(P, Q)$ of Lemma 1; Step 1 of the Tripartite Algorithm selects a single slice $A_i$ to compute $(P, Q)$.
- **Issue**: First, `(P, Q)` satisfying `IsDiagonalizingPair` need not bi-diagonalize every slice $A_i$ (i.e. $P^\dagger A_i Q^\dagger$ need not be diagonal), so checking whether $[\mathrm{diag}(P^\dagger A_i Q^\dagger)]$ is scaled unitary for an arbitrary `IsDiagonalizingPair` can fail even on Schmidt-decomposable states. Second, even when $(P, Q)$ bi-diagonalizes a single slice $A_0$ and diagonalizes $A_0 A_0^\dagger$ and $A_0^\dagger A_0$, it need not bi-diagonalize the remaining slices $A_i$.
- **Lean counterexamples**: `counterexample_tripartite_literal_thm` and `counterexample_tripartite_single_slice_selection` in `Papers/arxiv-2411.02473/Tripartite.lean` on the normalized three-qubit parity state `tripartiteParityState`, $\frac{1}{2}(|000\rangle + |011\rangle + |101\rangle + |110\rangle)$. Here `tripartiteParityState` is rank-2 Schmidt decomposable (`hasSchmidtDecompOfRank_tripartiteParityState`), `PositivelyCommutes A` and `IsDiagonalizingPair A 1 1` hold, and $(1, 1)$ bi-diagonalizes $A_0 = \frac{1}{2} I_2$, yet $(1, 1)$ fails to bi-diagonalize $A_1$ and `S(1, 1)` is not scaled unitary.
- **Sharp repair**: `isSchmidtDecomposable_tripartite_iff`, `isSchmidtDecomposable_tripartite_square_iff`, `isSchmidtDecomposable_tripartite_iff_exists_isRectScaledUnitary`, and `isSchmidtDecomposable_tripartite_square_iff_exists_isScaledUnitary` in `Papers/arxiv-2411.02473/Tripartite.lean`, using simultaneous bi-diagonalization (`IsBidiagonalizingPair`) and rectangular/square scaled unitaries (`IsRectScaledUnitary` / `IsScaledUnitary`).

### 4. Literal `unit decomposable` definition in Theorem 6 (Definition 10 / Theorem 6, `main.tex:265–282`)

- **Source claim (Definition 10 / Theorem 6, `main.tex:265–282`)**: Defines $\mathcal{D}$ as *unit decomposable* if **every** matrix $D_k \in \mathcal{D}$ satisfies $\mathrm{rank}(D_k) = 1$ and $D_k = \lambda_k u_k v_k^T$ with $\lambda_k \ge 0$ and unitary matrices $U = [u_k]$, $V = [v_k]$.
- **Issue**: Requiring $\mathrm{rank}(D_k) = 1$ for every $k$ fails whenever the Schmidt rank $r$ is strictly smaller than $\min(d_C, d_D)$ (since unused slices $D_k$ with $k \ge r$ are zero, having rank $0$), and requiring $U, V$ to be square unitaries forces $d_A = d_B = \min(d_C, d_D)$.
- **Lean counterexample**: `counterexample_quadripartite_literal_unitDecomposable` in `Papers/arxiv-2411.02473/Quadripartite.lean` on the 4-qubit product state `quadripartiteKet0000` ($|0000\rangle$), which is normalized and rank-1 Schmidt decomposable, yet `IsUnitDecomposableLiteral` fails for every $(P, Q) \in U(2) \times U(2)$.
- **Sharp repair**: `IsUnitDecomposable` in `Papers/arxiv-2411.02473/Defs.lean` (each $D_k = \lambda_k u_k v_k^T$ with $\lambda_k \ge 0$, $\sum_k \lambda_k^2 = 1$, and orthonormal $\{u_k\}$, $\{v_k\}$ on `{k | 0 < λ_k}`, so $\mathrm{rank}(D_k) \le 1$ with equality iff $\lambda_k > 0$) and `isSchmidtDecomposable_quadripartite_iff` in `Papers/arxiv-2411.02473/Quadripartite.lean`.

### 5. Literal `central` matrix family condition in Theorem 7 (Definition 12 / Theorem 7, `main.tex:324–336`)

- **Source claim (Definition 12 / Theorem 7, `main.tex:324–336`)**: Defines a family $\mathcal{M} = \{\mathcal{A}_i\}$ of positively commuting matrix sets as *central* if their diagonalizing pairs are of the form $(P_i, Q_N)$ sharing a common $Q_N$, and asserts in Theorem 7 (`\label{thm:main}`) that a multipartite state $|\psi\rangle$ is Schmidt decomposable if and only if its matrix set $\mathcal{M}$ is central.
- **Issue**: Having positively commuting slice families $\mathcal{A}_k$ with diagonalizing pairs $(P_k, Q_N)$ sharing $Q_N$ is necessary on uniform subsystem dimensions (`isCentralMatrixFamily_of_isSchmidtDecomposable`) but **not sufficient** for Schmidt decomposability. Gram matrices $A^\dagger A$ and $A A^\dagger$ discard non-diagonalizable slice mismatches as well as rank-1 factorizability and relative phases across the remaining $(n-1)$ subsystems; indeed, the three-qubit $|W\rangle$ state satisfies the literal centrality condition yet is not Schmidt decomposable.
- **Lean counterexample**: `counterexample_centralMatrixFamily_not_schmidtDecomposable` in `Papers/arxiv-2411.02473/MultipartiteCharacterization.lean`: the normalized three-qubit state `wState` ($\frac{1}{\sqrt{3}}(|001\rangle+|010\rangle+|100\rangle)$) satisfies `IsCentralMatrixFamily` with $P_0 = P_1 = Q = I_2$ (`isCentralMatrixFamily_wState`), yet `¬ IsSchmidtDecomposable wState` (`not_isSchmidtDecomposable_wState`).
- **Sharp repair**: `isSchmidtDecomposable_iff_isSimultaneouslyBidiagonalizableFamily` in `Papers/arxiv-2411.02473/MultipartiteCharacterization.lean`, replacing centrality of Gram diagonalizers with `IsSimultaneouslyBidiagonalizableFamily` (requiring $(P_0, \dots, P_{n-2}, Q)$ to simultaneously bi-diagonalize every slice $A^{S_{i_k, i_{n-1}}}$, which characterizes multipartite Schmidt decomposability for all $n \ge 2$ and arbitrary dimensions `d : Fin n → ℕ`).

### 6. Proof sketch of Theorem 9 (`main.tex:529–534`)

- **Source proof (Theorem 9, `main.tex:529–534`)**: Argues `NP`-completeness of `SCHMIDT-PARTITION` by taking $\log(d_i)$ of the dimensions and reducing *to* `SUBSET SUM` with threshold $\ge \log(K)$ rather than exact sum $= K$.
- **Issue**: A polynomial-time reduction *from* `SCHMIDT-PARTITION` *to* `SUBSET SUM` establishes at most upper-bound membership (not `NP`-hardness, which requires a reduction *from* a known `NP`-hard problem *to* `SCHMIDT-PARTITION`). Moreover, $\log(d_i)$ takes irrational real values rather than finite-bit integer inputs, and `SCHMIDT-PARTITION` requires both side products to be **at least** $K$ rather than equal (`schmidtPartition_asymmetric_witness` in `Papers/arxiv-2411.02473/ComplexityProof.lean` proves `dims = [2, 2, 2], target = 2` is a YES-instance even though no bipartition gives equal side products).
- **Resolution**: Theorem 9 (`\label{thm:Spart}`) itself (`schmidtPartitionLanguage` is `NP`-complete) is true and is proved unconditionally in `Papers/arxiv-2411.02473/ComplexityNP.lean` and `Papers/arxiv-2411.02473/ComplexityProof.lean` via a polynomial-time binary multiplication verifier `spVerify` and an exact integer prime-product Karp reduction `x3cToSchmidtPartition` from `exactThreeCoverLanguage`.

### 7. Nonzero scalar hypotheses in the linear-combination rank inequality (Theorem 13, `main.tex:624–645`)

- **Source claim (Theorem 13, `main.tex:624–645`)**: *"Given three multipartite Schmidt decomposable states $|\psi\rangle, |\phi\rangle$ and $|\gamma\rangle$ such that $|\psi\rangle = \alpha |\phi\rangle + \beta |\gamma\rangle$, then $Sch(\psi) \ge |Sch(\phi) - Sch(\gamma)|$."*
- **Issue**: The statement omits the hypotheses $\alpha \ne 0$ and $\beta \ne 0$ used in the rank-scaling step (`main.tex:643`, $\mathrm{rank}(\alpha A_\phi) = \mathrm{rank}(A_\phi)$ and $\mathrm{rank}(\beta A_\gamma) = \mathrm{rank}(A_\gamma)$). When $\alpha = 0$, $|\psi\rangle = \beta|\gamma\rangle$ is independent of $|\phi\rangle$, so $Sch(\phi)$ can be arbitrarily larger than $Sch(\psi) + Sch(\gamma)$.
- **Lean counterexample**: `counterexample_linear_comb_alpha_zero` in `Papers/arxiv-2411.02473/UnitaryClassification.lean`, taking two-qutrit maximally entangled $\phi$ ($Sch(\phi) = 3$), $\gamma = |00\rangle$ ($Sch(\gamma) = 1$), $\alpha = 0$, $\beta = 1$, and $\psi = \gamma$ ($Sch(\psi) = 1 < |3 - 1|$).
- **Sharp repair**: `schmidtNumber_linear_comb_ge_abs_sub` in `Papers/arxiv-2411.02473/ReducedDensity.lean` (including `α ≠ 0` and `β ≠ 0`).
