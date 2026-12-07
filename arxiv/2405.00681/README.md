# Delay and Overhead Efficient Transmission Scheduling for Federated Learning in UAV Swarms

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Duc N. M. Hoang, Vu Tuan Truong, Hung Duy Le, and Long Bao Le,
*"Delay and Overhead Efficient Transmission Scheduling for Federated Learning in UAV Swarms"*
(`arXiv:2405.00681v1`).

## Source & Attribution

- **Title**: *Delay and Overhead Efficient Transmission Scheduling for Federated Learning in UAV Swarms*
- **Author(s)**: Duc N. M. Hoang, Vu Tuan Truong, Hung Duy Le, Long Bao Le
- **Copyright**: Copyright © 2024 Duc N. M. Hoang, Vu Tuan Truong, Hung Duy Le, Long Bao Le (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.00681 (`arXiv:2405.00681v1`); arXiv eess.SP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All mathematical definitions, algorithms, lemmas, propositions, and worked topology examples from Sections II, III, and Appendix A of `arXiv:2405.00681v1` are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section IV consists of empirical MNIST and CIFAR-10 convolutional neural network simulation plots and is not part of the mathematical formalization.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section II-A: Federated Learning in UAV Swarms (Eqs. (1)–(2)) | `Papers/arxiv_2405_00681/Model.lean` | `weightCoeff`, `datasetWeightCoeff`, `sum_weightCoeff`, `globalObjective`, `convexOn_globalObjective`, `isMinOn_globalObjective_of_forall`, `globalModelUpdate`, `globalModelUpdate_const`, `globalModelUpdate_ones` |
| Section III-A: Root Node Selection and Associated Delay ($T^*$) | `Papers/arxiv_2405_00681/Model.lean` | `nodeEccentricity`, `nodeEccentricity_coe_eq_eccent`, `graphEccentricity`, `graphEccentricity_coe_eq_radius`, `mem_center_iff_forall_eccent_le`, `selectRootNode`, `transmissionTime`, `minTransmissionTime`, `transmissionTime_eq_minTransmissionTime_of_mem_center`, `transmissionTime_eq_minTransmissionTime_iff_mem_center` |
| Section II-D, III-B & IV-C: Communication Overhead Analysis ($N^* = |\mathcal{V}| - 1$ & SPF) | `Papers/arxiv_2405_00681/Model.lean` | `minTransmittedMessages`, `minTransmittedMessages_le_sum`, `sum_eq_minTransmittedMessages_iff`, `spfTransmissions`, `minTransmittedMessages_le_spfTransmissions`, `minTransmittedMessages_lt_spfTransmissions` |
| Section III-C (Part 1): Node Tiers $\mathcal{V}_k$ and Algorithm 1 `Scheduler` | `Papers/arxiv_2405_00681/Scheduler.lean` | `nodeTier`, `tierFinset`, `biUnion_Icc_tierFinset_union_singleton`, `sum_Icc_card_tierFinset`, `numTimeSlots`, `transmissionMatrix`, `schedulerSchedule`, `transmissionMatrix_eq_one_iff_rootParent`, `row_sum_transmissionMatrix`, `slotTransmissions_eq_card_tier`, `totalTransmissions_eq_minTransmittedMessages` |
| Section III-D: Complexity Analysis Bounds | `Papers/arxiv_2405_00681/Scheduler.lean` | `dist_le_card_sub_one`, `nodeEccentricity_le_card_sub_one`, `nodeEccentricity_le_card`, `numTimeSlots_le_card`, `schedulerMatrixEntries_le_cube` |
| Appendix A, Lemma 1: Breadth-First Tree Spanning & Eccentricity | `Papers/arxiv_2405_00681/Scheduler.lean` | `IsBfsTree`, `bfsParent`, `bfsTree`, `isBfsTree_bfsTree`, `IsBfsTree.toSpanningTree`, `IsBfsTree.card_edgeFinset`, `IsBfsTree.card_edgeFinset_le_of_connected`, `IsBfsTree.radius_eq`, `IsBfsTree.graphEccentricity_eq`, `lemma1_bfsTree`, `lemma1_canonical_bfsTree` |
| Section III-C (Part 2) & Appendix A: `NodeAction` and Proposition 1 (`\label{the1}`: `R1`, `R2`, `R3`) | `Papers/arxiv_2405_00681/Optimality.lean` | `nodeActiveSlot`, `receivingSet`, `mem_receivingSet_iff_adj_and_dist`, `receivingSet_eq_childrenFinset`, `receivingSet_root_eq_tier_one`, `nodeAction_send_iff`, `nodeAction_send_unique`, `nodeActionState`, `subtreeFinset`, `aggregatedModel`, `aggregatedModel_eq_add_sum_receivingSet`, `eq_aggregatedModel_of_rec`, `nodeActionState_eq_aggregatedModel`, `rootAggregatedModel`, `proposition1_R1`, `proposition1_R2`, `proposition1_R3`, `proposition1_scheduler_optimality`, `proposition1_canonical_scheduler` |
| Section II-D & Section III-C: 8-UAV Swarm Verification & Optimal-Root Sharpness | `Papers/arxiv_2405_00681/Examples.lean` | `exampleParentMap`, `exampleBfsTree`, `exampleSwarmGraph`, `isBfsTree_exampleBfsTree`, `mem_center_exampleSwarmGraph`, `tierFinset_example_one`, `tierFinset_example_two`, `graphEccentricity_exampleSwarmGraph`, `totalTransmissions_exampleBfsTree`, `spfTransmissions_exampleSwarmGraph`, `exampleSwarm_proposition1`, `pathThreeGraph`, `pathThree_noncenter_fails_R1_R3` |
