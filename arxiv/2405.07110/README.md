# A Vector Representation for Phylogenetic Trees (`arXiv:2405.07110v1`)

Lean 4 formalization of the mathematical definitions, algorithms, theorems, and propositions in Cedric Chauve, Caroline Colijn, and Louxin Zhang, *A Vector Representation for Phylogenetic Trees* (`arXiv:2405.07110v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Diameter of the HOP Tree Space (`results.tex`, Section 3.2 line 175 and Proposition 3(2), line 306)**
   - **Source statement**: In `arXiv:2405.07110v1` (`results.tex`, lines 175 and 306), Proposition 3(2) states that for a fixed taxa ordering, the diameter of the HOP tree space for trees on $n$ taxa is $n$ (deducing $d_{\rm HOP}(\mathbf{u}, \mathbf{v}) \le n$ on line 314 from ${\rm Sim}_{\rm HOP}(\mathbf{u}, \mathbf{v}) \ge 0$).
   - **Note**: For every $n \ge 2$ and every pair of tree representation vectors $\mathbf{u}, \mathbf{v}$ on $\{1, \dots, n\}$, Definition 1 requires $\mathbf{u}_1 = \mathbf{v}_1 = 1$ and places the first occurrence of $2$ before the second occurrence of $1$. Hence $(1, 2)$ is always a common subsequence of the first segments $\mathbf{u}_1$ and $\mathbf{v}_1$, giving ${\rm Sim}_{\rm HOP}(\mathbf{u}, \mathbf{v}) \ge |{\rm LCS}(\mathbf{u}_1, \mathbf{v}_1)| \ge 2$ and therefore
     $$d_{\rm HOP}(\mathbf{u}, \mathbf{v}) = n - {\rm Sim}_{\rm HOP}(\mathbf{u}, \mathbf{v}) \le n - 2 < n$$
     for all $n \ge 2$ (and $d_{\rm HOP}(\mathbf{u}, \mathbf{v}) = 0 = n - 1 < n$ when $n = 1$). The exact diameter for $n \ge 2$ is $n - 2$, attained by $\mathbf{u}^{(n)} = (1, 2, \dots, n, \underline{1}, \underline{2}, \dots, \underline{n})$ and $\mathbf{v}^{(n)} = (1, 2, \underline{1}, 3, \underline{2}, \dots, n, \underline{n-1}, \underline{n})$.
   - **Formalization & counterexample**: Proved in `Papers/arxiv_2405_07110/HopMetricProperties.lean` via `two_le_hopSim`, `hopDist_le_sub_two` ($d_{\rm HOP}(\mathbf{u}, \mathbf{v}) \le n - 2$ for $n \ge 2$), `hopDist_lt_of_pos` ($d_{\rm HOP}(\mathbf{u}, \mathbf{v}) < n$ for all $n \ge 1$), and `hopDist_diamLeft_diamRight` ($d_{\rm HOP}(\mathrm{diamLeft}\ n, \mathrm{diamRight}\ n) = n - 2$ for all $n \ge 2$).

## Source & Attribution

- **Title**: *A Vector Representation for Phylogenetic Trees*
- **Author(s)**: Cedric Chauve, Caroline Colijn, Louxin Zhang
- **Copyright**: Copyright © 2024 Cedric Chauve, Caroline Colijn, Louxin Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.07110 (`arXiv:2405.07110v1`); arXiv q-bio.PE (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all formal mathematical results in `arXiv:2405.07110v1` (`Section 2`, `Section 3.1`–`3.3`, and the `Appendix`) under standard Lean axioms:

- **Tree Representations & Bijection (`Section 2`, `Section 3.1`, `Appendix`)**:
  - Rooted binary phylogenetic trees (`Section 2`, `PhylogeneticTree n`), tree representation vectors (`Definition 1`, `TreeRepresentation n`), labeling taxon sequences (`Definition 2`, `LTS`), the Tree Encoding Algorithm, and the Decoding Algorithm.
  - **Theorem 1**: Bijection between leaf-isomorphism classes of rooted binary phylogenetic trees on `n` taxa and tree representation vectors (`phylogeneticTreeQuotEquiv`), together with the concrete `n = 5` decoding example (`results.tex`, lines 102–121).
  - **Appendix (`Derivation of the counting formula` and `Identity verification for phylogenetic trees`)**: The `(2n - 3)!!` enumeration formula (`card_treeRepresentation`) and linear-time identity verification (`encode_eq_iff_iso`).
- **The HOP Rearrangement Operator (`Section 3.2`)**:
  - **Definition 3**: HOP moves (`hopMove`, `IsValidHop`) and the HOP tree space graph `hopGraph n : SimpleGraph (TreeRepresentation n)`.
  - **Proposition 1(1)**: Every HOP move induces a valid Subtree-Prune-and-Regraft (SPR) rearrangement (`hop_is_spr`), together with the Figure 4 example (`fig2_hopAdj`, `fig2_isSPR`).
  - **Proposition 1(2)**: Connectedness of the HOP tree space via reduction to the caterpillar tree (`hopGraph_connected`).
  - **Proposition 1(3)** and **Equation (1)**: Exact neighborhood characterization (`hopNeighborhood_card_eq`) with quadratic lower and upper bounds (`hopNeighborhood_card_lower`, `hopNeighborhood_card_upper`).
- **HOP Distance & Metric Properties (`Section 3.3`)**:
  - **Definition 4**: HOP distance `hopDist`.
  - **Definition 5**: HOP similarity `hopSim`.
  - **Theorem 2**: Exact identity `d_HOP(u, v) = n - Sim_HOP(u, v)` (`hopDist_eq_sub_hopSim`).
  - **Proposition 2**: Common-forest characterization of the LCS vector (`prop_HOP_forest`, `prop_HOP_forest_link`), verified on the first two trees of Figure 1 (`fig2_common_forest`).
  - **Proposition 3(1)**: Longest Increasing Subsequence (LIS) reduction (`lcsLen_eq_lisLen_positionSeq`, `hopSim_eq_sum_lisLen`) and patience-sorting bound (`patienceSteps_le`, `total_patienceSteps_le`) underlying the `O(n log n)` algorithm.
  - **Proposition 3(2)**: Sharp diameter `n - 2 < n` for `n ≥ 2` (`hopDist_le_sub_two`, `hopDist_lt_of_pos`, `hopDist_diamLeft_diamRight`; see `## Formalization Notes`).
  - **Proposition 3(3)**: `MetricSpace (TreeRepresentation n)` structure (`instMetricSpaceTreeRepresentation`) and equivalence with shortest-path distance in `hopGraph n` (`hopDist_eq_hopGraph_dist`).
  - **Definition 6**: Generalized taxon-order-independent distance `mHOPDist`.
- **Clade Monotonicity & Robinson–Foulds Distance (`Appendix`, `Computing the clusters and the RF distances`)**:
  - **Proposition 4(a)**: Strict clade decrease along every labeling taxon sequence (`ltsNodes_clade_ssubset`, `ltsNodes_clade_card_strictAnti`).
  - **Proposition 4(b)**: Equal clades belong to the LTS of the same taxon (`same_lts_of_clade_eq`).
  - **RF-Distance Algorithm** (`appendix.tex`, lines 79–98): Decomposition of the Robinson–Foulds distance into symmetric differences of clades along each taxon's LTS (`rfDist_eq_sum_lts_symmDiff`).

**Out of scope**: Section 3.4 (`Generalizations`, which informally sketches extensions to polytomies and tree-child networks without formal theorem statements), Section 4 (`Experiments`, empirical simulations on synthetic and fungal datasets), and machine-level wall-clock `O(n log n)` execution bounds (formalized via the mathematical LIS reduction and patience-sorting bound).

## Module Map

| Source Section / Statement | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| `Section 2` (Preliminaries) | `Papers/arxiv_2405_07110/PhylogeneticTree.lean` | `PhylogeneticTree`, `clade`, `minTaxon`, `Iso`, `relabelTaxa` |
| `Section 3.1`, `Definition 1` | `Papers/arxiv_2405_07110/TreeRepresentation.lean` | `firstIdx`, `secondIdx`, `occAt`, `IsTreeRepresentation`, `TreeRepresentation`, `two_mul_le_secondIdx` |
| `Section 3.1`, `Definition 2`, Tree Encoding Algorithm | `Papers/arxiv_2405_07110/PhylogeneticTree.lean` | `nodeLabel`, `ltsPath`, `lts`, `encodeVec` |
| `Section 3.1`, Decoding Algorithm, `n = 5` Example, `Appendix` (Counting Formula) | `Papers/arxiv_2405_07110/TreeDecoding.lean` | `posOfNode`, `nodeAtPos`, `decodeParentAt`, `decode`, `treeRepresentationSuccEquiv`, `card_treeRepresentation`, `example5_edgeSet` |
| `Section 3.1`, `Theorem 1`, `Appendix` (Identity Verification) | `Papers/arxiv_2405_07110/TreeBijection.lean` | `isTreeRepresentation_encodeVec`, `PhylogeneticTree.encode`, `encode_decode`, `decode_encode_iso`, `encode_eq_iff_iso`, `phylogeneticTreeQuotEquiv` |
| `Section 3.1`–`3.3`, Decoded segment path structure | `Papers/arxiv_2405_07110/TreeDecodingPaths.lean` | `segment_eq_lts`, `decode_segment_sublist_props` |
| `Section 3.2`, `Definition 3` | `Papers/arxiv_2405_07110/HopOperator.lean` | `hopMove`, `IsValidHop`, `isTreeRepresentation_hopMove`, `TreeRepresentation.hop`, `HopAdj`, `hopGraph` |
| `Section 3.2`, `Proposition 1(1)`, `Figure 4` | `Papers/arxiv_2405_07110/HopIsSPR.lean` | `IsSPR`, `decodeTree`, `encodeVec_decodeTree`, `hop_is_spr`, `fig2_hopAdj`, `fig2_isSPR` |
| `Section 3.2`, `Proposition 1(2)` | `Papers/arxiv_2405_07110/HopSpaceProperties.lean` | `caterpillarRep`, `hopGraph_connected` |
| `Section 3.2`, `Proposition 1(3)`, `Equation (1)` | `Papers/arxiv_2405_07110/HopSpaceProperties.lean` | `validHopMoveSet`, `canonicalHopSet`, `hopNeighborhood`, `hopNeighborhood_card_eq`, `hopNeighborhood_card_lower`, `hopNeighborhood_card_upper` |
| `Section 3.3`, `Definition 4` | `Papers/arxiv_2405_07110/HopDistance.lean` | `HopStep`, `IsHopChain`, `hopDist` |
| `Section 3.3`, `Definition 5` | `Papers/arxiv_2405_07110/HopDistance.lean` | `lcsLen`, `segment`, `hopSim` |
| `Section 3.3`, `Theorem 2` | `Papers/arxiv_2405_07110/HopDistance.lean` | `hopDist_eq_sub_hopSim` |
| `Section 3.3`, `Proposition 2` | `Papers/arxiv_2405_07110/HopMetricProperties.lean` | `lcsVector`, `prop_HOP_forest`, `prop_HOP_forest_link`, `fig2_common_forest` |
| `Section 3.3`, `Proposition 3(1)–(3)` | `Papers/arxiv_2405_07110/HopMetricProperties.lean` | `lcsLen_eq_lisLen_positionSeq`, `patienceSteps_le`, `hopSim_eq_sum_lisLen`, `total_patienceSteps_le`, `hopDist_le_sub_two`, `hopDist_diamLeft_diamRight`, `instMetricSpaceTreeRepresentation`, `hopDist_eq_hopGraph_dist` |
| `Section 3.3`, `Definition 6` | `Papers/arxiv_2405_07110/HopMetricProperties.lean` | `mHOPDist` |
| `Appendix`, `Proposition 4(a)–(b)`, `RF-Distance Algorithm` | `Papers/arxiv_2405_07110/RobinsonFoulds.lean` | `clade_ssubset_of_mem_children`, `ltsNodes_clade_ssubset`, `ltsNodes_clade_card_strictAnti`, `same_lts_of_clade_eq`, `rfDist`, `rfDist_eq_sum_lts_symmDiff` |
