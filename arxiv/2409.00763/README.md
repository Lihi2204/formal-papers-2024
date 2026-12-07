# Self-Reachable Chip Configurations on Trees (`arXiv:2409.00763v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Benjamin Lyons and McCabe Olsen,
*Self-Reachable Chip Configurations on Trees* (`arXiv:2409.00763v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

**Paper**: Benjamin Lyons, McCabe Olsen, *Self-Reachable Chip Configurations on Trees*, `arXiv:2409.00763v1` (`https://arxiv.org/abs/2409.00763`).

None.

## Source & Attribution

- **Title**: *Self-Reachable Chip Configurations on Trees*
- **Author(s)**: Benjamin Lyons, McCabe Olsen
- **Copyright**: Copyright © 2024 Benjamin Lyons, McCabe Olsen (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2409.00763> (`arXiv:2409.00763v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope and Module Structure

- Umbrella module: [`Papers/arxiv_2409_00763.lean`](Papers/arxiv_2409_00763/)
  (`'Papers.arxiv_2409_00763'`), with all paper declarations isolated inside
  `namespace Papers.arxiv_2409_00763`.
- Shared chip-firing background (`SimpleGraph.firingVector`, `SimpleGraph.chipFire`,
  `SimpleGraph.fireSeqInt`, `SimpleGraph.fire`, `SimpleGraph.IsLegalFiring`, `SimpleGraph.fireSeq`,
  `SimpleGraph.IsLegalFiringSeq`, `SimpleGraph.reachableConfigs`, and isomorphism equivariance) is
  imported from [`PaperLib/Combinatorics/ChipFiring/Reachability.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/ChipFiring/Reachability.lean)
  (building on [`PaperLib/Combinatorics/ChipFiring/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/ChipFiring/Basic.lean)
  and [`PaperLib/Combinatorics/ChipFiring/LeastAction.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/ChipFiring/LeastAction.lean)),
  alongside `SimpleGraph.IsTree`, `SimpleGraph.lapMatrix`, `SimpleGraph.Subgraph.IsSubtree`, and
  `TauCeti.IsTree.neighborSetEquivConnectedComponentCompl`.
- Every compiled definition, lemma, proposition, theorem, and corollary in
  `main.tex` (`arXiv:2409.00763v1`) is formalized completely under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms and
  zero `sorry`s.

| Module | Source section (`main.tex`) | Key Lean declarations (`namespace Papers.arxiv_2409_00763`) |
|:--- |:--- |:--- |
| [`FiringSequences.lean`](Papers/arxiv_2409_00763/FiringSequences.lean) | Section 2 (`selfreachableconfig`), Section 3 (`abelianprocess`, `AdditivityOfFiring`, `LegalityProp`, `AbelianProcessII`, `firingsequenceeachvertexonce`, `firingsequencealgorithm`, `treeinductionbasis`) | `IsSelfReachable`, `selfReachableConfigs`, `selfReachableFinset`, `fireSeq_eq_of_count_eq`, `fireSeqInt_add_of_nonneg`, `fireSeq_add`, `isLegalFiringSeq_of_le_on_mem`, `isLegalFiringSeq_append_and_symm_of_disjoint`, `fireSeq_eq_self_of_count_eq_one`, `eraseFirstOccurrences`, `eraseFirstOccurrences_legal_and_fireSeq_eq`, `leaf_pair_legal_and_fireSeq_induce` |
| [`ConnectedClosure.lean`](Papers/arxiv_2409_00763/ConnectedClosure.lean) | Section 4 connected-graph closure (`srcfireeachvertexonce`, `closureofsrcs`, `srcequivalencerelation`, `everyvertexcaneventuallyfire`) and leaf lifting | `exists_legalFiringSeq_count_eq_one`, `exists_legalFiringSeq_count_eq_one_head`, `closure_of_isSelfReachable`, `equivalence_selfReachableFinset`, `selfReachableSetoid`, `exists_reachable_isLegalFiring`, `isTree_induce_compl_of_degree_eq_one`, `extendLeafConfig`, `exists_liftLeafSeq_reachable` |
| [`TreeCharacterization.lean`](Papers/arxiv_2409_00763/TreeCharacterization.lean) | Section 4 subtree characterization (`srcsubtreeresult`, `subtreeconfigsaresrcs`, `AddChipToLeafOrNeighbor`) | `isSelfReachable_iff_forall_isSubtree`, `isSelfReachable_iff_forall_induce_isTree`, `isSelfReachable_coe_of_isSubtree`, `isSelfReachable_induce_of_isTree`, `isSelfReachable_extendLeafConfig_add_zero_iff`, `isSelfReachable_extendLeafConfig_one_iff`, `leaf_addChip_isSelfReachable_tfae` |
| [`MutualReachability.lean`](Papers/arxiv_2409_00763/MutualReachability.lean) | Section 4 mutual reachability (`srcmutualreachability`, unlabeled single-equivalence-class corollary, `pathGraph 3` witness) | `mem_reachableConfigs_iff_isSelfReachable`, `rel_selfReachableSetoid_of_isTree`, `subsingleton_quotient_selfReachableSetoid`, `filter_reachable_selfReachableFinset_eq_self`, `nonempty_selfReachableFinset_iff`, `natCard_quotient_selfReachableSetoid_eq_one`, `card_quotient_selfReachableSetoid_eq_one`, `pathGraph_three_selfReachable_witness` |
| [`Enumeration.lean`](Papers/arxiv_2409_00763/Enumeration.lean) | Section 5 (`Add Chips to SRC`, `srccountingtheorem`, `eq4.1`, OEIS A049600 remark) | `isSelfReachable_of_le`, `selfReachableClassOneEquiv`, `selfReachableClassTwoEquiv`, `selfReachableClassThreeEquiv`, `card_selfReachableFinset_leaf_rec`, `treeSelfReachableCount`, `card_selfReachableFinset_eq_treeSelfReachableCount`, `card_selfReachableFinset_eq_of_isTree`, `treeSelfReachableCount_rec`, `natCast_treeSelfReachableCount_rec`, `card_selfReachableFinset_rec_of_isTree`, `natCast_card_selfReachableFinset_rec_of_isTree`, `treeSelfReachableCount_small_values`, `four_vertex_trees_enumeration_witness` |

## Verification Commands

```bash
lake build --no-ansi -q PaperLib.Combinatorics.ChipFiring.Reachability 'Papers.arxiv_2409_00763'
lake exe runLinter --no-build PaperLib.Combinatorics.ChipFiring.Reachability 'Papers.arxiv_2409_00763'
lake exe module-system PaperLib.Combinatorics.ChipFiring.Reachability 'Papers.arxiv_2409_00763'
lake exe axioms --module PaperLib.Combinatorics.ChipFiring.Reachability --module 'Papers.arxiv_2409_00763'
```
