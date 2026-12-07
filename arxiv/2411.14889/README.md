# Spreading in Claw-Free Cubic Graphs (`arXiv:2411.14889`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Boštjan Brešar, Jaka Hedžet, and Michael A. Henning, *Spreading in claw-free cubic graphs* (`arXiv:2411.14889`, `revised.tex`). All declarations live in `namespace Papers.arxiv_2411_14889` on canonical `SimpleGraph` carriers from `Mathlib` and `PaperLib`.

Every compiled definition, construction, lemma, proposition, theorem, corollary, observation, figure graph, and Table 1 entry of the source paper is formalized with zero `sorry`s. Three minor, repairable discrepancies in the source text are verified via explicit counterexamples and sharp repairs in [Formalization Notes](#formalization-notes) (with all downstream results proved). All results across all nine modules are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorem axioms (detailed in [Axioms](#axioms)).

## Source & Attribution

- **Title**: *Spreading in claw-free cubic graphs*
- **Author(s)**: Boštjan Brešar, Jaka Hedžet, Michael A. Henning
- **Copyright**: Copyright © 2025 Boštjan Brešar, Jaka Hedžet, Michael A. Henning (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.14889 (`arXiv:2411.14889v2`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- **`Papers/arxiv_2411_14889.lean`**: Top-level module re-exporting all nine paper submodules.
- **`Papers/arxiv_2411_14889/Defs.lean`**: `r`-neighbor bootstrap percolation (`percolationStep`, `percolationClosure`, `IsPercolatingSet`, `percolationNumber`) bridged to `SimpleGraph.neighborPercolationNum`, `(p, q)`-spreading (`spreadingStep`, `spreadingClosure`, `IsSpreadingSet`, `spreadingNumber`), bridges at `(1, k)` to `SimpleGraph.kForcingNumber` (`PaperLib/Combinatorics/GrundyDomination/KForcing.lean`), at `(1, 1)` to `SimpleGraph.zeroForcingNumber`, and at `q ≥ Δ` to `percolationNumber`, `obs_basic`, Table 1 basic cubic entries (`spreadingNumber_one_two_of_cubic`, `spreadingNumber_one_of_three_le_of_cubic`, `spreadingNumber_of_four_le_of_cubic`), and `K₄` evaluations.
- **`Papers/arxiv_2411_14889/Units.lean`**: Triangle and diamond subgraphs (`IsTriangleIn`, `IsTriangleUnit`, `IsDiamondUnit`), `Δ`-D-partitions (`IsDeltaDPartition`), canonical `units`, `triangleUnits`, `diamondUnits`, `unitCount`, uniqueness (`isDeltaDPartition_units`, `eq_units_of_isDeltaDPartition`, `lem_known`), dominating vertices inside diamond-units (`IsDominatingInUnit`, `diamondUnit_structure`), unit adjacency (`UnitsAdj`), and double-bonding (`IsDoubleBonded`).
- **`Papers/arxiv_2411_14889/Necklaces.lean`**: Reuses `SimpleGraph.diamondNecklace` and `SimpleGraph.diamondNecklaceUnit` from `PaperLib/Combinatorics/SimpleGraph/DiamondNecklace.lean`, defines `InNCubic` (`𝒩_cubic`), computes unit decompositions (`units_diamondNecklace`, `diamondUnits_diamondNecklace`, `triangleUnits_diamondNecklace`, `unitCount_diamondNecklace`), and proves `inNCubic_iff_triangleUnits_eq_empty` (`G ∈ 𝒩_cubic ↔ triangleUnits G = ∅`).
- **`Papers/arxiv_2411_14889/NecklaceFamilies.lean`**: Infinite cubic families `triangleNecklace` (`F_{2k}`, `InTCubic` / `𝒯_cubic`, `fig:Tneck`) and `triangleDiamondNecklace` (`H_{2k}`, `InHCubic` / `ℋ_cubic`, `fig:TDneck`), proving connectivity, `3`-regularity, claw-freeness, `≇ K₄`, exact unit decompositions, and `F₂ ≃g K₃ □ K₂`.
- **`Papers/arxiv_2411_14889/ThreePercolation.lean`**: `lem_subgraph_condition`, `3`-percolation / vertex-cover duality (`isPercolatingSet_iff_isVertexCover`, `percolationNumber_eq_vertexCoverNum`, `percolationNumber_eq_card_sub_indepNum`, matching `prop:relate`), Brooks' theorem (`thm_brooks`), general claw-free independence bounds (`thm_lower_bound_alpha`, `thm_upper_bound_alpha`, `thm_bounds_alpha`), and cubic specialization (`thm_bounds_alpha_cubic`, `thm_bounds_percolationNumber_cubic`).
- **`Papers/arxiv_2411_14889/ThreeSpreading.lean`**: Tightness of `thm:bounds-alpha-cubic` on `F_{2k}` and `H_{2k}` (`fig:Tneck1`, `fig:TDneck1`), `prop_sigma32` (`σ_{(3, q)}(G) = β(G)` for `q ≥ 2`), `σ_{(3, 1)}(H_{2k}) > β(H_{2k})`, `lem_independent_set_1`, `K₄` counterexamples (`lem_independent_set_2_counterexample_K4`, `lem_independent_set_counterexample_K4`) and sharp `G ≇ K₄` repairs (`lem_independent_set_2`, `lem_independent_set`, and strengthened maximum/minimum versions), and `prp_s31` (`σ_{(3, 1)}(G) ≤ β(G) + 1`, sharp on `H_{2k}`).
- **`Papers/arxiv_2411_14889/TwoPercolation.lean`**: `prop_2percolation_diamond_neck` (`m(N_k, 2) = u(N_k) + 1`), `lem_special_triangle_unit`, the `14`-vertex counterexample `adjacentUnitsCounterexampleGraph` (`obs_adjacent_units_counterexample`) and sharp adjacency repair `obs_adjacent_units`, classification `thm_2percolation`, and `cor_2percolation` (`σ_{(2, q)}(G)` for `q ≥ 3`).
- **`Papers/arxiv_2411_14889/TwoSpreading.lean`**: `prop1_22_spread_23spread` (`σ_{(2, 2)}(G) = σ_{(2, 3)}(G)` for `K₄` and `𝒩_cubic`), `prop2_22_spread_23spread` (`σ_{(2, 2)}(G) ≤ σ_{(2, 3)}(G) + 1`), `cor_sigma22_23`, `F_{2k}` `(2, 2)` evaluations (`triangleNecklace_one_spreadingNumber_two_two = 3`, `triangleNecklace_literal_set_not_spreading_two_two`, `spreadingNumber_triangleNecklace_two_two = 2k` for `k ≥ 2`), the `18`-vertex separating graph `figS22S23Graph` (`fig:s22s23`, `σ_{(2, 3)} = 5`, `σ_{(2, 2)} = 6`), and `thm_s21` (`u(G) + 1 ≤ σ_{(2, 1)}(G) ≤ u(G) + 2`).
- **`Papers/arxiv_2411_14889/ZeroForcingBounds.lean`**: `thm_davila_henning` (`a`, `b`, `ℕ`/`ℝ`/`spreading` variants), `thm_he`, `thm_he_spreading`, and standard-axiom sharpness witnesses on `N₂` and `K₃ □ K₂`.

### Shared `PaperLib/` Leaves Added

- **`PaperLib/Combinatorics/SimpleGraph/DiamondNecklace.lean`**: paper-independent definition of `SimpleGraph.diamondNecklace`, `SimpleGraph.diamondNecklaceUnit`, connectivity, `3`-regularity, claw-freeness, and `≇ K₄`.
- **`PaperLib/Combinatorics/GrundyDomination/ClawFreeCubic.lean`**: concrete evaluations of `Z(K₄)`, `Z(N₂)`, `α(N₂)`, `Z(K₃ □ K₂)`, `α(K₃ □ K₂)`, and `Z(K_{3, 3})`, together with unconditional standard-Lean-axiom proofs of `SimpleGraph.zeroForcingNumber_le_add_three_div_three_of_clawFree_cubic`, `SimpleGraph.zeroForcingNumber_le_indepNum_of_clawFree_cubic`, and `SimpleGraph.zeroForcingNumber_le_indepNum_add_one_of_clawFree_cubic`.

## Source Coverage & Table 1 Correspondence

| Paper label / entry | Lean declaration(s) | Module |
|---|---|---|
| `obs:basic` | `obs_basic`, `obs_basic_set` | `Defs.lean` |
| `thm:davila-henning`, Table 1 `(1, 1)` | `thm_davila_henning`, `thm_davila_henning_a`, `thm_davila_henning_b`, `thm_davila_henning_spreading` | `ZeroForcingBounds.lean` |
| `thm:he`, Table 1 `(1, 1)` (`n ≥ 14`) | `thm_he`, `thm_he_spreading` | `ZeroForcingBounds.lean` |
| Table 1 `(1, 2)` | `spreadingNumber_one_two_of_cubic` | `Defs.lean` |
| Table 1 `(1, ≥ 3)` | `spreadingNumber_one_of_three_le_of_cubic` | `Defs.lean` |
| Table 1 `(≥ 4, q)` | `spreadingNumber_of_four_le_of_cubic` | `Defs.lean` |
| `lem:known` | `lem_known`, `isDeltaDPartition_units`, `eq_units_of_isDeltaDPartition` | `Units.lean` |
| `N_k`, `𝒩_cubic`, `fig:N4` | `diamondNecklace`, `InNCubic`, `inNCubic_iff_triangleUnits_eq_empty` | `Necklaces.lean` |
| `F_{2k}` (`fig:Tneck`), `H_{2k}` (`fig:TDneck`) | `triangleNecklace`, `InTCubic`, `triangleDiamondNecklace`, `InHCubic` | `NecklaceFamilies.lean` |
| `lem:subgraph condition` | `lem_subgraph_condition`, `lem_subgraph_condition_set` | `ThreePercolation.lean` |
| `prop:relate` | `isPercolatingSet_iff_isVertexCover`, `percolationNumber_eq_vertexCoverNum`, `percolationNumber_eq_card_sub_indepNum` | `ThreePercolation.lean` |
| `thm:brooks` | `thm_brooks`, `thm_brooks_colorable` | `ThreePercolation.lean` |
| `thm:lower-bound-alpha`, `thm:upper-bound-alpha`, `thm:bounds-alpha` | `thm_lower_bound_alpha`, `thm_upper_bound_alpha`, `thm_bounds_alpha` | `ThreePercolation.lean` |
| `thm:bounds-alpha-cubic`, `fig:Tneck1`, `fig:TDneck1` | `thm_bounds_alpha_cubic`, `thm_bounds_percolationNumber_cubic`, `thm_bounds_alpha_cubic_tight_of_inTCubic`, `thm_bounds_alpha_cubic_tight_of_inHCubic` | `ThreePercolation.lean`, `ThreeSpreading.lean` |
| `prop:sigma32`, Table 1 `(3, ≥ 2)` | `prop_sigma32`, `spreadingNumber_three_ge_two_eq_percolationNumber_three` | `ThreeSpreading.lean` |
| `lem:independent set-1` | `lem_independent_set_1`, `lem_independent_set_1_of_diamondUnits_eq_empty` | `ThreeSpreading.lean` |
| `lem:independent set-2` | `lem_independent_set_2_counterexample_K4`, `lem_independent_set_2`, `exists_max_isIndepSet_hitting_every_triangle` | `ThreeSpreading.lean` |
| `lem:independent set` | `lem_independent_set_counterexample_K4`, `lem_independent_set`, `exists_min_isVertexCover_meeting_every_triangle_two` | `ThreeSpreading.lean` |
| `prp:s31`, Table 1 `(3, 1)` | `prp_s31`, `prp_s31_sharp`, `prp_s31_eq_of_inHCubic` | `ThreeSpreading.lean` |
| `prop:2percolation-diamond-neck` | `prop_2percolation_diamond_neck`, `percolationNumber_diamondNecklace_two` | `TwoPercolation.lean` |
| `lem:special triangle unit` | `lem_special_triangle_unit`, `lem_special_triangle_unit_card` | `TwoPercolation.lean` |
| `obs:adjacent units` | `obs_adjacent_units_counterexample`, `obs_adjacent_units` | `TwoPercolation.lean` |
| `thm:2percolation`, `cor:2percolation`, Table 1 `(2, ≥ 3)` | `thm_2percolation`, `cor_2percolation`, `cor_2percolation_three` | `TwoPercolation.lean` |
| `prop1:22-spread-23spread`, `prop2:22-spread-23spread` | `prop1_22_spread_23spread`, `prop2_22_spread_23spread` | `TwoSpreading.lean` |
| `cor:sigma22-23`, Table 1 `(2, 2)`, `fig:s22s23` | `cor_sigma22_23`, `spreadingNumber_triangleNecklace_two_two`, `figS22S23Graph`, `spreadingNumber_figS22S23Graph_two_two` | `TwoSpreading.lean` |
| `thm:s21`, Table 1 `(2, 1)` | `thm_s21` | `TwoSpreading.lean` |

The three open recognition/characterization problems at the end of Section 5 (`Concluding remarks`, `revised.tex:1506-1516`) are open questions rather than theorems and are not formalized.

## Formalization Notes

All compiled claims in `revised.tex` (`arXiv:2411.14889`) hold under this formalization, subject to three minor, repairable discrepancies in the source text, each backed by a verified counterexample and a sharp repair proved under standard Lean axioms.

### 1. Missing `G ≇ K₄` Hypothesis in `lem:independent set-2` and `lem:independent set`

- **Source location**: `revised.tex:970-973` and `revised.tex:981-984` (`\label{lem:independent set}`, `arXiv:2411.14889`).
- **Discrepancy**: Both lemmas are stated for every connected claw-free cubic graph `G`, omitting the assumption `G ≇ K₄`. In `K₄` (`completeGraph (Fin 4)`), every independent set has size at most `1` and therefore misses at least one of the four triangles of `K₄`; equivalently, every vertex cover of `K₄` has size at least `3` and therefore contains all `3` vertices of some triangle rather than `2`.
- **Counterexamples**:
  - `Papers.arxiv_2411_14889.lem_independent_set_2_counterexample_K4` (`ThreeSpreading.lean`)
  - `Papers.arxiv_2411_14889.lem_independent_set_counterexample_K4` (`ThreeSpreading.lean`)
- **Sharp repair and downstream impact**: Adding `IsEmpty (G ≃g completeGraph (Fin 4))` (`G ≇ K₄`) makes both lemmas true, yielding a maximum independent set (`|I| = α(G)`) hitting every triangle and a minimum vertex cover (`|P| = β(G)`) meeting every triangle in `2` vertices (`Papers.arxiv_2411_14889.exists_max_isIndepSet_hitting_every_triangle`, `Papers.arxiv_2411_14889.lem_independent_set_2`, `Papers.arxiv_2411_14889.exists_min_isVertexCover_meeting_every_triangle_two`, `Papers.arxiv_2411_14889.lem_independent_set`). Downstream `Proposition` `\label{prp:s31}` (`revised.tex:988-991`) still holds for all connected claw-free cubic graphs including `K₄` (`σ_{(3, 1)}(K₄) ≤ 4 = β(K₄) + 1`), formalized without excluding `K₄` in `Papers.arxiv_2411_14889.prp_s31`.

### 2. Distance-`2` Condition in `obs:adjacent units` and `thm:2percolation` Case 3

- **Source location**: `revised.tex:1133-1139` and `revised.tex:1306` (`\label{thm:2percolation}`, Case 3, `arXiv:2411.14889`).
- **Discrepancy**: `Observation` `\label{obs:adjacent units}` states that for adjacent units `U` and `V` joined by an edge `uv` (`u ∈ U`, `v ∈ V`), if `u` and another vertex `v₁ ∈ V` with `d(v₁, u) = 2` are infected, then all of `V` becomes infected. Its proof immediately writes `"Vertex v has two infected neighbors, namely u and v_1"`, which assumes `v₁` is adjacent to `v`. When `U` is a triangle-unit and `V` is a diamond-unit that are double-bonded (joined by `uv` and `u₁v₃`), the non-dominating vertex `v₁ = v₃` in `V` still satisfies `d(v₃, u) = 2` (via `v₃ - u₁ - u`), yet infecting `{u, v₃}` (or even `U ∪ {v₃}`) does not infect `V \ {v₃}`. Similarly, Case 3 of `thm:2percolation` (`revised.tex:1306`) adds a double-bonded vertex `u ∈ U₁` without explicitly requiring `u` to be adjacent to `v` (or a dominating vertex when `U₁` is a diamond-unit).
- **Counterexample**: `Papers.arxiv_2411_14889.adjacentUnitsCounterexampleGraph` (`14`-vertex connected claw-free cubic graph `≇ K₄`) and `Papers.arxiv_2411_14889.obs_adjacent_units_counterexample` (`TwoPercolation.lean`), showing `UnitsAdj G {0, 1, 2} {3, 4, 5, 6}`, `G.Adj 0 3`, `G.dist 4 0 = 2`, and `¬ ({3, 4, 5, 6} ⊆ percolationClosure G 2 {0, 4})`.
- **Sharp repair and downstream impact**: Replacing `G.dist v₁ u = 2` by `G.Adj v v₁` makes the observation exact (`Papers.arxiv_2411_14889.obs_adjacent_units` and `Papers.arxiv_2411_14889.obs_adjacent_units_subset`), and in `thm:2percolation` Case 3 picking a dominating vertex of `U₁` when `U₁` is a double-bonded diamond-unit preserves `Papers.arxiv_2411_14889.thm_2percolation` and `Papers.arxiv_2411_14889.cor_2percolation` unchanged.

### 3. `F₂` `(2, 2)`-Spreading Number and `x ↔ z` Label Swap in `revised.tex:1378`

- **Source location**: `revised.tex:1378` (Section 4 remark on `F_{2k} ∈ 𝒯_cubic`, referencing the vertex labeling at `revised.tex:376-384` and `fig:Tneck` at `revised.tex:388-473`, `arXiv:2411.14889`).
- **Discrepancy**:
  1. The remark claims `σ_{(2, 2)}(F_{2k}) = u(F_{2k}) = 2k` for `F_{2k} ∈ 𝒯_cubic` without restricting to `k ≥ 2`. For `k = 1`, `F₂ ≃g K₃ □ K₂` has `u(F₂) = 2` units, whereas `σ_{(2, 2)}(F₂) = 3` (no `2`-vertex set is `(2, 2)`-spreading in `K₃ □ K₂`).
  2. Under the text labeling of `F_{2k}` in `revised.tex:376-384` (where `xᵢ` and `zᵢ` form the two matching paths between pairs of triangles and `yᵢ` is matched across each odd–even pair `T_{2j-1}, T_{2j}`), the literal set `{zᵢ : i ∈ [2k - 1]} ∪ {x_{2k}}` stated on line `1378` fails to be `(2, 2)`-spreading for every `k ≥ 1`. In `fig:Tneck` (`revised.tex:388-473`), the `x` and `z` labels are swapped relative to lines `376-384`, and under that `fig:Tneck` labeling the set `{xᵢ : i ∈ [2k - 1]} ∪ {z_{2k}}` is indeed `(2, 2)`-spreading of size `2k` for every `k ≥ 2`.
- **Verified counterexamples and sharp evaluation**:
  - `Papers.arxiv_2411_14889.triangleNecklace_one_spreadingNumber_two_two` (`TwoSpreading.lean`): `spreadingNumber (triangleNecklace 1) 2 2 = 3`.
  - `Papers.arxiv_2411_14889.triangleNecklace_literal_set_not_spreading_two_two` (`TwoSpreading.lean`): proves that for every `k ≥ 1`, the literal text set fails to be `(2, 2)`-spreading under lines `376-384`.
  - `Papers.arxiv_2411_14889.spreadingNumber_triangleNecklace_two_two` (`TwoSpreading.lean`): proves `spreadingNumber (triangleNecklace k) 2 2 = 2 * k` for every `k ≥ 2`.
