# Formalization of `arXiv:2409.00068v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled LaTeX source `main.tex` (`arXiv:2409.00068v1`).

### 1. Norm Mismatch in Invoking Hilbert Space Best Approximation (`main.tex:199–220`)

- **Source statement**: In Section 2.2 (`main.tex:199–201`, Eq. (5)), the author equips $\mathcal{M}_n(\mathbb{R})$ with the entrywise $1$-norm $|M| = \sum_{i,j} |m_{i,j}|$ and deduces existence and uniqueness of the best approximation $\tilde{B} = \operatorname{argmin}_{B \in \mathcal{B}} |H - B|$ in the subspace $\mathcal{B}$ of $w$-banded matrices from Theorem 2.1 (`main.tex:215–220`), which applies to closed convex nonempty subsets of a Hilbert space.
- **Note**: For $n \ge 2$, $(\mathcal{M}_n(\mathbb{R}), |\cdot|_1)$ violates the parallelogram identity and therefore cannot be induced by any inner product (it is a Banach space, not a Hilbert space). Moreover, best $\ell^1$-approximation onto a general linear subspace of $\mathcal{M}_n(\mathbb{R})$ is not unique.
- **Counterexamples**:
  - `entrywiseL1Norm_fails_parallelogram_fin2` (`Papers/arxiv_2409_00068/Errata.lean`): For $A = E_{0,0}$ and $B = E_{0,1}$ in $\mathcal{M}_2(\mathbb{R})$, $|A + B|_1^2 + |A - B|_1^2 = 8 \ne 4 = 2(|A|_1^2 + |B|_1^2)$.
  - `nonunique_l1_bestApprox_line_fin2` (`Papers/arxiv_2409_00068/Errata.lean`): For the $1$-dimensional subspace $L = \mathbb{R}(E_{0,0} + E_{0,1}) \subset \mathcal{M}_2(\mathbb{R})$ and target $H = E_{0,0}$, every $t(E_{0,0} + E_{0,1})$ with $t \in [0, 1]$ achieves the minimum $\ell^1$-distance $1$.
- **Resolution**: Theorem 2.1 is formalized faithfully for general real Hilbert spaces (`hilbert_existsUnique_bestApprox` in `BandApproximation.lean`), while unique best $\ell^1$-approximation in $\mathcal{B}$ (`existsUnique_bestBandApprox_entrywiseL1` in `BandApproximation.lean`) holds unconditionally because $\mathcal{B}$ is a coordinate subspace and `Matrix.bandedPart w H` minimizes every entry independently.

### 2. Diameter Upper Bound for $\mathcal{X}$ (`main.tex:234–237`)

- **Source statement**: Letting $n_1$ denote the number of entries in the $w$-band and $n_2 = n^2 - n_1$ the number of remaining entries, `main.tex:236` asserts $|X_1 - X_2| < n_1 + \epsilon n_2$ for all $X_1, X_2 \in \mathcal{X}$.
- **Note**: The sparse error matrices $E_{rr}$ are not restricted to off-band entries, and opposite signs in $X_1 = B_1 + E_1$ and $X_2 = B_2 + E_2$ contribute up to $2\epsilon$ per sparse entry rather than $\epsilon$ per off-band entry.
- **Counterexample**: `counterexample_paper_diameter_bound_fin1` (`Papers/arxiv_2409_00068/Errata.lean`): For $n = 1, w = 0, k = 1, \epsilon = 1$, we have $n_1 = 1$, $n_2 = 0$, $X_1 = [2] \in \mathcal{X}$, and $X_2 = [-1] \in \mathcal{X}$, giving $|X_1 - X_2|_1 = 3 > 1 = n_1 + \epsilon n_2$.
- **Resolution**: `entrywiseL1Norm_sub_le_of_mem_structuredApproxSet` (`Compactness.lean`) proves the sharp bound $|X_1 - X_2|_1 \le n_1 + 2\min(k, n^2)\epsilon \le n_1 + 2n^2\epsilon$.

### 3. Explicit Sparsity Budget for Closedness of $\mathcal{X}$ (`main.tex:226–229, 271–275`)

- **Source statement**: `main.tex:226–229` defines $E_{rr}$ informally as a "sparse matrix" with $\max_{i,j} |e_{i,j}| \le \epsilon$, and `main.tex:271–275` argues that entrywise limits preserve sparsity (and states strict inequality $l < \epsilon$ at line 271).
- **Formalization note**: Formalizing $k$-sparsity via an explicit support-cardinality bound `Matrix.nnz E ≤ k` (`sparseErrorSet n k ε` in `Compactness.lean`) expresses $\mathcal{S}(n, k, \epsilon)$ as a finite union of closed coordinate boxes, yielding closedness and compactness rigorously (`isClosed_sparseErrorSet`, `isCompact_structuredApproxSet`). Without an upper-bounded sparsity class (for instance, requiring an exact support size `E.nnz = 3` in $\mathcal{M}_2(\mathbb{R})$), closedness fails (`counterexample_exact_nnz_not_closed_fin2` in `Errata.lean`).

### 4. Nonzero Denominator in Normalized Dot-Product Attention (`main.tex:66`)

- **Source statement**: `main.tex:66` writes $o_j = \frac{1}{C}[\langle q_j, k_1 \rangle g(v_1) + \dots + \langle q_j, k_m \rangle g(v_m)]$ with $C = \sum_{i=1}^m \langle q_j, k_i \rangle$.
- **Formalization note**: Normalization requires $C \ne 0$ (and $C > 0$ with $\langle q_j, k_i \rangle \ge 0$ for convex-combination weights), which is stated explicitly in `sum_dotProductAttentionWeight` and `dotProductAttentionWeight_isSimplexWeight` (`Defs.lean`).

## Source & Attribution

- **Title**: *An alternative formulation of attention pooling function in translation*
- **Author(s)**: Eddie Conti
- **Copyright**: Copyright © 2024 Eddie Conti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.00068 (`arXiv:2409.00068v1`); arXiv cs.CL, math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, propositions, lemmas, and theorems in `main.tex` (`arXiv:2409.00068v1`), proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Empirical neural-network training and validation experiments on the `opus_books` dataset (Sections 2 and 2.3) are computational benchmarks rather than mathematical statements and are outside the formalization scope.

## Module Overview

- [`Papers/arxiv_2409_00068.lean`](Papers/arxiv_2409_00068/): Root export module importing all formalization components.
- [`Papers/arxiv_2409_00068/Defs.lean`](Papers/arxiv_2409_00068/Defs.lean): General attention pooling (`attentionPool`), softmax and normalized dot-product attention weights (`softmaxAttentionWeight`, `dotProductAttentionWeight`) and simplex membership, scaled dot-product attention matrices (`scaledDotProductAttention`), the alternative score formulation `Iₙ * P + E` (`structuredAttentionScores`), the structured head families $\Sigma_1, \Sigma_2, \Sigma_3$ (`isPositionalHead`, `isSyntacticHead`, `isRareTokenHead`, `isStructuredHead`) and their inclusion in `Matrix.IsBanded w w`, and the entrywise $\ell^1$ matrix norm (`entrywiseL1Norm`).
- [`Papers/arxiv_2409_00068/BandApproximation.lean`](Papers/arxiv_2409_00068/BandApproximation.lean): The linear subspace $\mathcal{B}$ of $w$-banded matrices (`bandSubmodule`), convexity and closedness, exact dimension formulas (`finrank_bandSubmodule_of_lt`, `finrank_bandSubmodule_of_lt_int`, `finrank_bandSubmodule_of_ge`), Hilbert space unique best approximation (`hilbert_existsUnique_bestApprox`, Theorem 2.1), and unique entrywise-$\ell^1$ best band approximation (`existsUnique_bestBandApprox_entrywiseL1`, `bandedPart_mem_unitInterval`).
- [`Papers/arxiv_2409_00068/Compactness.lean`](Papers/arxiv_2409_00068/Compactness.lean): The unit-interval band set $\mathcal{B}_{[0,1]}$ (`unitBandSet`), $\epsilon$-bounded $k$-sparse error matrices $\mathcal{S}(n, k, \epsilon)$ (`sparseErrorSet`), and their Minkowski sum $\mathcal{X} = \mathcal{B}_{[0,1]} + \mathcal{S}(n, k, \epsilon)$ (`structuredApproxSet`), including boundedness, sharp diameter bound (`entrywiseL1Norm_sub_le_of_mem_structuredApproxSet`), closedness (`isClosed_structuredApproxSet`), compactness (`isCompact_structuredApproxSet`), existence of a global entrywise-$\ell^1$ minimizer (`exists_min_entrywiseL1_on_structuredApproxSet`), comparison with the best band approximation (`exists_min_entrywiseL1_le_bestBandApprox`), and a concrete $4 \times 4$ non-vacuity and strict-improvement witness (`exists_nondegenerate_structuredApprox_witness`).
- [`Papers/arxiv_2409_00068/Errata.lean`](Papers/arxiv_2409_00068/Errata.lean): Explicit Lean 4 counterexamples documenting the statement discrepancies listed in `## Formalization Notes`.
