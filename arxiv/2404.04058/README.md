# Alternative Proof of the Determinant of Complete Non-Ambiguous Trees (`arXiv:2404.04058v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel Chen, *Alternative Proof of the Determinant of Complete
Non-Ambiguous Trees*, `arXiv:2404.04058v1` (2024).

## Formalization Notes

**Paper**: Daniel Chen, *Alternative Proof of the Determinant of Complete Non-Ambiguous Trees*, `arXiv:2404.04058v1` (2024).

None.

## Source & Attribution

- **Title**: *Alternative Proof of the Determinant of Complete Non-Ambiguous Trees*
- **Author(s)**: Daniel Chen
- **Copyright**: Copyright © 2024 Daniel Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.04058 (`arXiv:2404.04058v1`, `arXiv:2404.04058v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, theorems, and numerical table entries of `arXiv:2404.04058v1`
are formalized inside `namespace Papers.arxiv_2404_04058` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external axioms or unproved hypotheses. Both cited
results recalled in Sections 2 and 3 — the leaf-matrix determinant identity for complete
non-ambiguous trees (Chen–Ohlig, 2024, Proposition 2.5) and the root-removal recurrence for the
total count $T_n$ (Aval–Boussicault–Bouvel–Silimbani, 2014, Proposition 9) — are also proved from
first principles.

## Module Overview

- `Papers/arxiv_2404_04058/Defs.lean`: Non-ambiguous trees on rectangular grids
  (`IsNonAmbiguousTree`, `NonAmbiguousTree`), immediate precursors and the induced rooted binary
  tree (`natParent`, `natTreeGraph`, `isTree_natTreeGraph`, `natChildren`, `isNatLeaf`), complete
  non-ambiguous trees (`IsCompleteNonAmbiguousTree`, `CNAT`), square-grid and leaf/vertex count
  identities (`eq_of_isCompleteNonAmbiguousTree`, `card_natLeaves`, `card_natInternalVertices`,
  `card_natVertices_eq`), `{0, 1}` and leaf-permutation matrices (`CNAT.toMatrix`,
  `CNAT.leafMatrix`, `CNAT.det_toMatrix_eq_det_leafMatrix`), the Section 2 $4 \times 4$ CNAT figure
  (`cnatFigureOne`) and benchmark witness (`cnatExampleFour`), and the counting sequences
  $A_n, B_n, T_n, D_n$ (`cnatDetPosCount`, `cnatDetNegCount`, `cnatTotalCount`, `cnatDefect`) with
  initial values at $n = 0, 1, 2$.
- `Papers/arxiv_2404_04058/SubsetPermSign.lean`: Order-preserving subset-split equivalences
  (`subsetSplitEquiv`, `subsetSplitPerm`), exact permutation sign formulas (`sign_subsetSplitPerm`,
  `sign_col_trans_row_symm`), and interweaved grid and block-matrix determinant identities
  (`interweaveGrid`, `interweaveMatrix`, `det_interweaveGrid`).
- `Papers/arxiv_2404_04058/SubsetSumParity.lean`: Subset-sum parity counts $e^n_k$ and $o^n_k$
  (`evenSumSubsetCount`, `oddSumSubsetCount`), bridges to nonzero subsets of `Fin (n + 1)`,
  generating-polynomial evaluations in $\mathbb{Z}[X]$, parity balance for odd-sized subsets of
  even intervals, and signed binomial closed forms for $e^{2n-1}_{2k} - o^{2n-1}_{2k}$ and
  $e^{2n-1}_{2k+1} - o^{2n-1}_{2k+1}$ (`evenSumSubsetCount_sub_oddSumSubsetCount_two_mul_sub_one_even`,
  `evenSumSubsetCount_sub_oddSumSubsetCount_two_mul_sub_one_odd`, and integer-binder forms).
- `Papers/arxiv_2404_04058/PairSwitchAction.lean`: Elementary abelian $2$-group pair-switching
  action on subsets of $\{1, \dots, 2n - 1\}$, orbit parity cancellation on subsets containing a
  mixed pair $(2t - 1, 2t)$, enumeration of pair-symmetric leftover subsets yielding the combinatorial
  group-action proof of Lemma 4.4, and subset-complementation parity identities.
- `Papers/arxiv_2404_04058/RootDecomposition.lean`: Root-entry branch classification
  (`natRootBranch`), forward CNAT interweaving (`interweaveCNAT`, `det_interweaveCNAT`), the
  computable root-removal bijection (`cnatRootDecompEquiv`) for $n \ge 2$, and the counting
  recurrences for $T_n$, $A_n$ (Proposition 4.2, `cnatDetPosCount_rec`), and $B_n$
  (`cnatDetNegCount_rec`), together with values at $n = 3$.
- `Papers/arxiv_2404_04058/DefectTheorem.lean`: Vertex-count grid-dimension corollary
  (`dims_and_counts_of_card_natVertices`), factored recurrence for $D_n$ (Lemma 4.3,
  `cnatDefect_rec`), the main theorem evaluating $D_n = A_n - B_n$ for all $n$ (`cnatDefect_eq`,
  `cnatDefect_eq_cases`, `cnatDefect_eq_zero_of_odd`, `cnatDefect_eq_of_even`), equidistribution
  and simultaneous-equation formulas for $A_n$ and $B_n$ in terms of $T$, and exact verification
  of the Section 3 counting table through $n = 8$.
- `Papers/arxiv_2404_04058.lean`: Top-level umbrella module re-exporting the formalization.
