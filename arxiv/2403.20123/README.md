# Shadoks Approach to Knapsack Polygonal Packing (`arXiv:2403.20123`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 (`v4.36.0`) formalization of the mathematical definitions,
combinatorial reductions, algorithmic invariants, geometric pruning theorems, and rounding
analyses from:

> Guilherme D. da Fonseca and Yan Gerard,
> *Shadoks Approach to Knapsack Polygonal Packing*,
> `arXiv:2403.20123`, DOI `10.4230/LIPIcs.SoCG.2024.84`.

All declarations live inside `namespace Papers.arxiv_2403_20123` and are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Shadoks Approach to Knapsack Polygonal Packing*
- **Author(s)**: Guilherme D. da Fonseca, Yan Gerard
- **Copyright**: \Copyright{Guilherme D. da Fonseca and Yan Gerard}
- **Source**: https://arxiv.org/abs/2403.20123 (`arXiv:2403.20123v3`); DOI: https://doi.org/10.4230/LIPIcs.SoCG.2024.84
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The source paper is an algorithmic and engineering exposition of the first-place CG:SHOP 2024
knapsack polygonal packing solver (*Shadoks*), presenting its mathematical problem formulation,
integer-programming and graph reductions, greedy pushing heuristic, cluster preprocessing, local
search routines, and computational-geometry pruning techniques across the Abstract and Sections
1–4 (`main.tex`).

This formalization establishes every mathematical definition, equivalence, termination/soundness
invariant, geometric pruning theorem, and rounding pitfall stated in the paper on canonical
planar simple polygons (`TauCeti.SimplePolygon ℝ ℂ`), Jordan closed hulls and open interiors
(`TauCeti.filledHull`), and planar Lebesgue measure (`MeasureTheory.volume`). Section 3's
benchmark evaluation (`Table 1` and Figures 1–8) consists of empirical runtime and challenge
measurements rather than mathematical claims; the mathematical competition score formula
(`main.tex:253`) is formalized.

## Formalized Results

| Source location (`main.tex`) | Mathematical claim | Lean declaration(s) in `Papers.arxiv_2403_20123` |
| :--- | :--- | :--- |
| Abstract, §1 (`main.tex:58, 80`) | Knapsack polygonal packing model (convex container, simple polygon items, integer translations, non-overlapping interiors, quantity budgets), finiteness of feasible packings, existence of optimal packings, and total packed area bounded by container area | `Placement`, `PackingInstance`, `FitsInContainer`, `ItemsOverlap`, `IsFeasiblePacking`, `totalValue`, `finite_fitsInContainer`, `finite_isFeasiblePacking`, `exists_optimal_packing`, `sum_polyArea_le_container_area` |
| §2.1 (`main.tex:100-101`) | Overlap graph, item cliques, conflict graph, and exact equivalence with Maximum Weight Independent Set (MWIS) when all item quantities are $1$ | `overlapGraph`, `itemClique`, `conflictGraph`, `isIndepSet_overlapGraph_iff`, `isClique_itemClique`, `isFeasiblePacking_iff_isIndepSet_of_unit_quantity`, `exists_optimal_mwis_eq_optimal_restricted_packing` |
| §2.1 (`main.tex:101, 103`) | General-quantity binary integer programming formulation ($x_u + x_v \le 1$, $\sum_{v \in C_i} x_v \le q_i$) and objective-preserving bijection with feasible packings | `IsFeasibleIP`, `ipObjective`, `packingEquivIP`, `ipObjective_packingEquivIP`, `exists_optimal_ip_eq_optimal_restricted_packing` |
| §2.1 (`main.tex:105`) | Iterated Gaussian perturbation refinement preserves prior feasible solutions when $0 \in N$ and never decreases optimal value | `perturbationCandidates`, `subset_perturbationCandidates_of_zero_mem`, `perturbation_refinement_monotone` |
| §2.1 (`main.tex:107`) | Partitioning the container into interior-disjoint cells with partitioned item budgets yields a globally feasible packing whose value sums the cell values | `IsCellFeasiblePacking`, `grid_partition_union_feasible` |
| §2.2 (`main.tex:119-123`) | Soundness of greedy insertion and feasible repositioning | `CanPlaceItem`, `greedyInsert_feasible`, `greedyInsert_totalValue`, `ValidItemPos`, `reposition_feasible` |
| §2.2, §4.3 (`main.tex:125, 381-385`) | Strict dot-product monotonicity of push steps, acyclicity (loop freedom), explicit chain length bound, well-foundedness, and existence of a push-terminal position | `PushStep`, `pushStep_dot_lt`, `push_chain_strictMono_dot`, `push_chain_nodup`, `push_chain_length_le`, `pushStep_wellFounded`, `exists_push_terminal_pos` |
| §4.3 (`main.tex:383`) | Perpendicular fan directions $v = u + \alpha u'$ satisfy $u \cdot v = u \cdot u > 0$ for every $\alpha \in \mathbb{Z}$ | `fanDir`, `gridDot_fanDir`, `gridDot_fanDir_pos` |
| §4.3 (`main.tex:387-390`) | Existence of smallest $2^k$ exiting the container, soundness of the binary-jump translation loop, convexity of container containment along integer rays, exactness on downward-closed predicates, and existence of a ray-blocked position | `exists_smallest_pow_two_outside`, `binaryJumpPass`, `binaryJumpPass_valid`, `fitsInContainer_ray_convex`, `binaryJumpPass_exact_of_downward_closed`, `binaryJumpPass_exact_container`, `exists_ray_blocked_pos` |
| §4.3 (`main.tex:396, 399`) | Both negative-$k$ rounding pitfalls: halving $v = (2, 3)$ alters direction to $(1, 1)$ (allowing arbitrarily long chains), and rounding $2^k v$ can make $u \cdot \operatorname{round}(2^k v) < 0$ (verified for round-half-up, floor, and truncation) | `roundVec`, `floorVec`, `truncVec`, `rounding_alters_direction_two_three`, `rounding_dot_product_negative` |
| §2.3 (`main.tex:159, 231`) | Translating a valid cluster and unpacking its items into a packing preserves feasibility and adds cluster value | `IsValidCluster`, `shiftCluster`, `clusterValue`, `unpackCluster_feasible` |
| §2.3 (`main.tex:177, 185`) | Superlinear cluster utility formula, penalty strict decrease, and the $10 \times (10 \times 1)$ bar ($100 \times 1$) vs. square ($10 \times 10$) equal-area and equal-unpenalized-utility identity | `clusterUtility`, `clusterUtility_lt_of_penalty_lt_one`, `rectBox`, `volume_real_rectBox`, `ten_rectangles_bar_vs_square_utility` |
| §2.3 (`main.tex:196-209`) | Recursive generation-$k$ cluster characterization as connected induced subgraphs of cardinality $k$ (see Formalization Notes) and single-block containment for partition-clique compatibility graphs (*Rand* / *Shear*) | `IsGenerationCluster`, `isGenerationCluster_card`, `isGenerationCluster_connected_induce`, `isGenerationCluster_of_connected_induce`, `generationCluster_not_necessarily_connectedComponent`, `partitionCliqueGraph`, `generationCluster_subset_single_block` |
| §2.3 (`main.tex:223-226`) | Vertex-based cluster assembly translation aligns the selected item vertex onto the target cluster vertex | `vertex_assembly_aligns` |
| §2.4 (`main.tex:242-246`) | Dig-routine push along $c_i - v$ strictly increases squared distance to $v$, and non-negative-benefit conflict replacement preserves feasibility and never decreases total value | `dig_push_increases_dist`, `conflictingItems`, `digReplace`, `digReplace_feasible`, `digReplace_feasible_of_unpacked`, `digReplace_totalValue`, `digReplace_value_ge` |
| §3 (`main.tex:253`) | Competition score $(V / V_{\max})^2$ monotonicity and bounds in $[0, 1]$ | `competitionScore`, `competitionScore_mono_and_bounds` |
| §4.1 (`main.tex:367`) | Axis-parallel bounding box (`AABB`) contains `polyClosed P` for every simple polygon (convex or non-convex), and disjoint translated open bounding boxes guarantee non-overlapping items | `AABB`, `polyAABB`, `polyClosed_subset_polyAABB`, `translatedInterior_subset_translatedAABB_open`, `not_itemsOverlap_of_aabb_interiorsDisjoint` |
| §4.1 (`main.tex:369`) | Left-to-right `x`-monotone chain decomposition of any simple polygon, two-chain decomposition for every convex simple polygon, and transverse edge crossing implies overlapping Jordan interiors | `IsLeftToRightChain`, `simplePolygon_edge_chain_decomposition`, `convex_simplePolygon_two_monotone_chains`, `EdgesCrossTransversely`, `not_disjoint_polyInterior_of_crossing_edges`, `itemsOverlap_of_translated_crossing_edges` |
| §4.2 (`main.tex:373`) | Spatial grid cell indexing equivalence: overlap testing against all packed items is equivalent to testing only items sharing a grid cell | `squareGridCell`, `iUnion_squareGridCell_eq_univ`, `gridCandidates`, `exists_overlap_iff_exists_overlap_gridCandidates`, `exists_overlap_iff_exists_overlap_squareGrid` |
| Non-vacuity witnesses | Concrete convex rectangles (`mkRectPolygon`), a 6-vertex non-convex L-shaped polyomino (`lShapePolygon`, `main.tex:210`), and joint-hypothesis witnesses for touching feasible packings, push chains, transverse edge crossings, dig replacements, grid partitions, and MWIS/IP equivalence | `mkRectPolygon`, `polyClosed_mkRectPolygon`, `polyArea_mkRectPolygon`, `lShapePolygon`, `not_isConvexSimplePolygon_lShapePolygon`, `sample_touching_packing_witness`, `sample_push_sequence_witness`, `sample_crossing_edges_witness`, `sample_dig_replace_witness`, `sample_grid_partition_witness`, `sample_mwis_ip_witness` |

## Formalization Notes

- **Generation-$k$ clusters in compatibility graphs (`main.tex:197`, `arXiv:2403.20123`)**:
  In Section 2.3 (`main.tex:196-197`), the paper defines generation-$1$ clusters as single items
  and builds generation-$(k+1)$ clusters by adjoining an item compatible with at least one item
  already in a generation-$k$ cluster, then writes: *"This implies that the items within a cluster
  of generation $k$ form a connected component of size $k$ in the compatibility graphs."*
  More precisely, under this inductive construction, the generation-$k$ clusters are exactly the
  **connected induced subgraphs** of cardinality $k$ of the compatibility graph
  (`Papers.arxiv_2403_20123.isGenerationCluster_connected_induce`, with converse
  `Papers.arxiv_2403_20123.isGenerationCluster_of_connected_induce`), rather than full connected
  components of the ambient compatibility graph. In particular, when the compatibility graph is a
  clique on all items (as used for small instances in `main.tex:200`), a generation-$2$ cluster
  inside a $3$-item clique is strictly smaller than the unique connected component of size $3$;
  this is witnessed unconditionally under standard Lean axioms by
  `Papers.arxiv_2403_20123.generationCluster_not_necessarily_connectedComponent`.

## Module Structure

- `Papers/arxiv_2403_20123.lean`: Top-level umbrella re-exporting all six submodules.
- `Papers/arxiv_2403_20123/Defs.lean`: Core planar simple polygon packing definitions, Jordan
  hulls/interiors, feasibility, finiteness, optimal packing existence, and Lebesgue area bound.
- `Papers/arxiv_2403_20123/IntegerProgramming.lean`: Section 2.1 conflict graphs, unit-quantity
  MWIS equivalence, general-quantity binary IP equivalence, iterated perturbation monotonicity,
  and container/item grid partitioning.
- `Papers/arxiv_2403_20123/PushHeuristic.lean`: Sections 2.2 and 4.3 greedy placement, push step
  monotonicity/acyclicity/termination, perpendicular fan directions, binary-jump translation
  soundness and exactness, and both negative-$k$ rounding pitfalls.
- `Papers/arxiv_2403_20123/ClustersLocalSearch.lean`: Sections 2.3, 2.4, and 3 cluster unpacking,
  cluster utility and the $10 \times (10 \times 1)$ bar-vs-square example, generation-$k$
  compatibility-graph connectivity, partition-clique blocks, vertex-based assembly, dig push
  distance increase, dig replacement, and competition score monotonicity.
- `Papers/arxiv_2403_20123/CrossingGrid.lean`: Sections 4.1 and 4.2 AABB containment and pruning,
  monotone chain decomposition (general and convex two-chain), transverse edge crossing implies
  interior overlap, and spatial grid pruning equivalence.
- `Papers/arxiv_2403_20123/Witnesses.lean`: Concrete `TauCeti.SimplePolygon ℝ ℂ` constructions
  (convex rectangles and a non-convex L-shaped polyomino) and unconditional non-degenerate
  joint-hypothesis witnesses.
