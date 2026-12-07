# Counting Flows of $b$-compatible Graphs (`arXiv:2409.09634`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Counting Flows of $b$-compatible Graphs*
- **Author(s)**: Houshan Fu, Xiangyu Ren, Suijie Wang
- **Copyright**: Copyright © 2025 Houshan Fu, Xiangyu Ren, Suijie Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.09634 (`arXiv:2409.09634v1`); DOI: https://doi.org/10.1016/j.aam.2025.102901; Advances in Applied Mathematics (Rank #207)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, and corollaries of the
compiled preprint `main.tex` (`arXiv:2409.09634`) on finite
multigraphs (`Graph α β`) with `TauCeti` connectivity/bonds/bridges/orientations and `PaperLib`
flow spaces, cyclomatic numbers, and bond matroids. Every theorem is proved strictly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external
megatheorems.

## Module Structure

- `Papers/arxiv_2409_09634.lean`: root module exporting the four paper modules.
- `Papers/arxiv_2409_09634/Defs.lean`: edge-subset deletion bridge (`toEdgeSet`,
  `deleteEdgeFinset`), $b$-compatibility (`IsBCompatible`, `IsBCompatibleSub`, `IsZeroSum`),
  flow counting functions (`flowCountAt`, `nowhereZeroFlowCountAt`), Kochol's domain
  `\Lambda(G)` (`InLambda`), `{0,1}`-assignings (`Assigning`, `inducedAssigning`), assigning
  polynomial specifications (`IsAssigningPoly`, `assigningPoly`, `assigningCoeff`), group
  connectivity (`IsGroupConnected`), and $b$-compatible bonds and broken bonds
  (`IsBCompatibleBond`, `IsBrokenBond`, `IsBCompatibleBrokenBond`, `nbbCount`,
  `brokenBondFreeCount`).
- `Papers/arxiv_2409_09634/CountingFormula.lean`: subset Möbius inversion
  (`subset_mobius_inversion`), Theorem 1.1 (`nowhereZeroFlowCountAt_eq_sum_isBCompatible`),
  compatibility invariance across equal assignings
  (`isBCompatibleSub_iff_of_inducedAssigning_eq`), Kochol's Theorem 1.2
  (`exists_assigning_polynomial`), and Theorem 1.3 (`isAssigningPoly_eq_sum_isBCompatible`,
  `assigningPoly_eq_sum_isBCompatible`).
- `Papers/arxiv_2409_09634/BrokenBond.lean`: Lemma 3.1 (`IsBCompatibleSub.of_subset`), Lemma 3.2
  (`isBCompatibleSub_insert_of_isBCompatibleBond`), Lemma 3.3
  (`compatiblePoly_eq_sum_nbbCount`, `nowhereZeroFlowCountAt_eq_sum_nbbCount`), Theorem 1.5
  (`assigningPoly_eq_sum_nbbCount`, `isAssigningPoly_coeff_eq_nbbCount`,
  `assigningCoeff_eq_nbbCount`), the classical Broken Bond Theorem
  (`assigningPoly_zero_eq_sum_brokenBondFreeCount`, `assigningCoeff_zero_eq_brokenBondFreeCount`,
  `assigningCoeff_zero_eq_card_spanningSubgraph`), and group-connectivity consequences including
  Corollary 3.5 (`forall_not_isBridge_of_isGroupConnected`, `connected_of_isGroupConnected`,
  `exists_threshold_isGroupConnected_of_connected_bridgeless`,
  `isGroupConnected_iff_forall_eval_assigningPoly_pos`, `isGroupConnected_of_card_eq`).
- `Papers/arxiv_2409_09634/Comparison.lean`: bond-partition correspondence with `\Lambda(G)`
  (`isBond_edgeCut_of_inLambda`, `exists_inLambda_pair_of_isBond`), Theorem 1.6
  (`assigningCoeff_le_of_assigning_le`, `assigningCoeff_zero_le`), Corollary 4.1
  (`exists_brokenBondFree_card_eq_cyclomaticNumber_of_bridgeless`,
  `brokenBondFreeCount_pos_of_bridgeless`, `assigningCoeff_zero_pos_of_bridgeless`,
  `assigningCoeff_pos_of_bridgeless`), Theorem 4.2 (`sum_nowhereZeroFlowCountAt`,
  `sum_flowCountAt`), and concrete witnesses on `B₃` and a single-bridge graph.

Foundational locally zero-sum boundary realizability (Jaeger--Linial--Payan--Tarsi 1992,
Proposition 2.1) and the `(A, b)`-flow space cardinality formula `|A|^{m(G)}` are imported from
`PaperLib.Combinatorics.NowhereZeroFlow.FlowSpace`.

## Main Results Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 2, Eq. (2.1) (Möbius inversion) | `subset_mobius_inversion` |
| Theorem 1.1 (`Flow-Polnomial`) | `nowhereZeroFlowCountAt_eq_sum_isBCompatible` |
| Theorem 1.2 (`Polynomial-Theorem`, Kochol 2022) | `exists_assigning_polynomial` |
| Theorem 1.3 (`Assigningpolynomial-Express`) | `isAssigningPoly_eq_sum_isBCompatible`, `assigningPoly_eq_sum_isBCompatible` |
| Definition (Section 1.2 / 3) | `IsBCompatibleBond`, `IsBCompatibleBrokenBond` |
| Lemma 3.1 (`Inclusion`) | `IsBCompatibleSub.of_subset` |
| Lemma 3.2 (`No-Broken-Bond`) | `isBCompatibleSub_insert_of_isBCompatibleBond` |
| Lemma 3.3 (`NBB-Theorem0`) | `compatiblePoly_eq_sum_nbbCount`, `nowhereZeroFlowCountAt_eq_sum_nbbCount` |
| Theorem 1.5 (`NBB-Theorem`) | `assigningPoly_eq_sum_nbbCount`, `isAssigningPoly_coeff_eq_nbbCount`, `assigningCoeff_eq_nbbCount` |
| Corollary (Broken Bond Theorem) | `assigningPoly_zero_eq_sum_brokenBondFreeCount`, `assigningCoeff_zero_eq_brokenBondFreeCount`, `assigningCoeff_zero_eq_card_spanningSubgraph` |
| Corollary 3.5 (`Group-Connectivity`) & Section 3 remarks | `forall_not_isBridge_of_isGroupConnected`, `connected_of_isGroupConnected`, `exists_threshold_isGroupConnected_of_connected_bridgeless`, `isGroupConnected_of_card_eq` |
| Theorem 1.6 (`Comparison`) | `assigningCoeff_le_of_assigning_le`, `assigningCoeff_zero_le` |
| Corollary 4.1 (Positivity for bridgeless graphs) | `assigningCoeff_pos_of_bridgeless` |
| Theorem 4.2 (`Decomposition Formula`) | `sum_nowhereZeroFlowCountAt`, `sum_flowCountAt` |
