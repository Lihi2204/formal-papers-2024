# Capacitated Tree Cover Problem with Edge Loads (`arXiv:2404.10638v1`)

Lean 4 formalization of Benjamin Rockel-Wolff, *"A Fast 3-Approximation for the Capacitated Tree
Cover Problem with Edge Loads"* (`arXiv:2404.10638v1`). Every mathematical definition, lemma,
proposition, observation, theorem, remark, and corollary in the compiled source
(`TreeCover.tex`) is formalized in
`namespace Papers.arxiv_2404_10638` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), incorporating the repairs and counterexample documented in `## Formalization Notes`.

**Scope note on algorithmic complexity**: The formalization proves full mathematical correctness,
feasibility, LP optimality, splitting bounds, the 3-approximation guarantee, and the exact
integrality gap `3`; asymptotic running-time bounds (`O(m log n)` in Theorem 1 and linear time
in Lemma 7) are computational-complexity claims not modeled in Lean's static formalization. Our
final Theorem 1 bound (`theorem_one_three_approx`) also generalizes cleanly from strict vertex
loads `b(v) < 1` to `b(v) ≤ 1` and arbitrary edge costs `c(e)` (via truncation `min(c(e), γ)` and
heavy-edge pruning).

## Formalization Notes

This document records statement and proof-sketch discrepancies identified in Benjamin
Rockel-Wolff, *"A Fast 3-Approximation for the Capacitated Tree Cover Problem with Edge Loads"*
(`arXiv:2404.10638v1`, `TreeCover.tex`), together with the
formalized counterexample and repairs used in `Papers.arxiv_2404_10638`.

### 1. Tree Splitting Edge Cost Bound (`TreeCover.tex:120, 356, 405`)

- **Compiled source claims**:
  - In the proof of Lemma 7 (`TreeCover.tex:356`), the text states that joining component trees
    `t(p)` for `p ∈ B_i` by shortcutting paths in `T` *"can only decrease the load (and cost),
    because u was metric (and c was metric)"*.
  - Section 3 (`TreeCover.tex:120`) similarly asserts that splitting overloaded trees *"may
    decrease the edge cost"*, and Section 5.3 (`TreeCover.tex:405`) asserts that edge weights
    after rounding and splitting grow by at most `1 / α`, concluding *"it is sufficient to make
    sure that α ≥ 1/2"* for a factor-`2` edge-cost bound.
- **Note**:
  - When a bin `B_i` shortcuts paths among subtrees in `T`, individual edges of `T` can be
    traversed by two distinct bin stars/paths or bypassed into leaf-to-leaf shortcuts whose
    metric cost is up to twice the original tree edge cost.
  - Under **all** standing assumptions of the paper (metric `c` and `u`, monotonicity
    `u(e) < u(f) → c(e) ≤ c(f)`, strict vertex loads `b(v) < 1`, and bounded edge costs
    `c(e) ≤ γ`), a 101-vertex star `starCounterexampleGraph` (`starCounterexampleInst`,
    `Papers/arxiv_2404_10638/TreeSplitting.lean:1331-1361`) with center load `99/100`, leaf
    loads `0`, star edge weights `u = c = 1/100`, leaf-leaf weights `u = c = 2/100`, and `γ = 1`
    has total tree load `199/100 ∈ (1, 2)` and edge cost `1`. Yet **every** feasible integral
    forest with at most `3` (`< 2 * load(T)`) components has edge cost at least `195/100 > 1`
    (`Papers.arxiv_2404_10638.star_splitting_cost_counterexample`, proved under standard Lean
    axioms).
  - Additionally, the proof sketch in `TreeCover.tex:352-356` tracks only bin weights without
    tracking explicit connector portals inside each bin, so passing `t(v) := B_k` when `v ∉ B_k`
    or shortcutting a multi-vertex bin without a portal can exceed capacity `1` or double-count
    edge loads.
- **Resolution and impact on Theorem 1**:
  - `TreeSplittingStep.lean` and `TreeSplitting.lean` formalize a repaired bottom-up
    portal-tracked algorithm (`splitTree`, `splitTree_spec`) that enforces `load ≤ 1`, produces
    `< 2 * load(T)` components whenever `load(T) > 1`, and bounds edge cost by `≤ 2 * cost(T)`.
  - Combined with threshold rounding at `α`, `RoundingAnalysis.lean` establishes edge cost
    `≤ (2 / α) * ∑ c(e) x(e)` (`finalForest_edgeCost_le`). At the paper's chosen threshold
    `α = 2/3` (Section 5.3.5, `TreeCover.tex:711`), `2 / α = 3`, so Theorem 1
    (`TreeCover.tex:80-82`, `Papers.arxiv_2404_10638.theorem_one_three_approx`) still holds
    with approximation ratio `3`. At `α = 1/2` (Section 5.3.4, Lemma 10, `TreeCover.tex:678-680`),
    the component bound `(2 + 2 u_max)(|V| - ∑ x(e))` holds
    (`finalForest_card_connectedComponent_le_half`), while the edge-cost factor is `4` rather
    than `2`.

### 2. Theorem 5 Exchange Proof: Forest-Tight Constraints (`TreeCover.tex:329`)

- **Compiled source argument (`TreeCover.tex:241-329`)**:
  - Claim 3 shows that all *load-tight* sets containing `V(G_k)` share a common edge `f ∈ Γ`.
    At `TreeCover.tex:329`, the proof perturbs `x^*(f)` downward and `x^*(e_k)` upward by
    `ε > 0` without checking whether forest constraints `(2)` (`∑_{e ∈ E(G[A])} x(e) ≤ |A| - 1`)
    containing `e_k` might become violated when `f ∉ E(G[A])`.
- **Resolution**:
  - The statement of Theorem 5 (`TreeCover.tex:181-184`) is true. `LPOptimality.lean` proves
    Claim 3 verbatim (`claim3_gamma_inter_tight_nonempty`) and proves the supermodular closure
    property showing that when any *forest-tight* set containing `e_k` exists, its minimal member
    `M_for` satisfies `M_for ⊆ S` for every load-tight set `S` containing `e_k`
    (`isForestTight_inter_of_isTightSet`). Selecting `f ∈ Γ ∩ E(G_{x*}[M_for])` satisfies all
    forest-tight and load-tight constraints simultaneously (`algoY_optimality`, `algoX_optimality`).

### 3. Section 5.3 Formula and Inequality Typos (`TreeCover.tex:436, 544, 655`)

- **Filler-edge contribution (`TreeCover.tex:436`)**:
  - Printed as `2 - (b(v) + b(w))` and `1 - b(v)`, missing the factor `2` used consistently in
    `TreeCover.tex:433, 454, 543, 547` (`2 - 2(b'(v) + b'(w))` and `1 - 2 b'(v)`). `RoundingBounds.lean`
    (`est`) uses the intended factor `2`.
- **Single-endpoint seed filler edge splitting (`TreeCover.tex:544`)**:
  - Printed as `y_1 := (1 + u(e)), x_1 := 1 - b(v_e)` and `y_2 := (1 + u(e)), x_2 := 1 - b(\bar{v})`.
    The intended split matching `TreeCover.tex:548-552` is `x_1 = (1 - b'(v_e))/(1 + u'(e))` and
    `x_2 = (1 - b'(\bar{v}))/(1 + u'(e))` (so `y_i = (1 + u'(e)) x_i`, `x_1 + x_2 = x'(e)`, and
    `x_2 ≤ x'(e) ≤ α`). Formalized in `est_ge_of_isSeedEdge` (`RoundingBounds.lean`).
- **Estimate summary direction (`TreeCover.tex:655`)**:
  - Printed as *"sums up to at most 2x(E(G)) - |V(G)|"*; the lower bound needed in
    `TreeCover.tex:669-672` is **at least** `2x(E(G)) - |V(G)|`, proved in
    `card_finalForest_le_of_beta` (`RoundingBounds.lean`).

### 4. Integrality Gap Arithmetic (`TreeCover.tex:751-752`)

- **Compiled source expression (`TreeCover.tex:751-752`)**:
  - Line 751 correctly derives `x(e_i) = 2/3 - 2ε/3` for `i ≥ 2`, while line 752 substitutes
    `(k - 1)(2/3 - ε/3)` and obtains `k/3 + (k - 1)ε/3 + 1`, omitting the factor `2` on `ε/3`.
- **Resolution**:
  - The exact objective value on `gapInstance` (`I_{k, ε}`) is `k/3 + 2(k - 1)ε/3 + 1`
    (`lpObjX_gapLPX`, `lpOptVal_gapInstance` in `IntegralityGap.lean`). With `ε = 1/k^2`, the
    asymptotic ratio `optVal / lpOptVal → 3` (`integrality_gap_at_least_three`) is unaffected.

### 5. Implicit Nonemptiness Guards and Section 6 Remark Hub Load (`TreeCover.tex:96, 107, 212-214, 757-759`)

- **LP forest constraints (`TreeCover.tex:96, 107`)**:
  - The forest constraints `x(E(G[A])) ≤ |A| - 1` (LP (2)) and `∑_{e ∈ E(A)} y(e)/(1 + u(e)) ≤ |A| - 1`
    (LP (6)) are stated for all `A ⊆ V`, but at `A = ∅` the right-hand side is `-1 < 0`.
    `IsLPFeasibleX` and `IsLPFeasibleY` (`Defs.lean`) restrict these constraints to nonempty
    subsets `A.Nonempty`.
- **Claim 2 subset nonemptiness (`TreeCover.tex:212-214`)**:
  - Claim 2 states that every subset `B ⊆ A` of a set `A ∈ 𝒜` has slack `σ(B) ≥ σ(A)`. Because
    `σ(∅) = 0` while `σ(A)` can be strictly positive, `slack_algoY_le_of_subset`
    (`LPAlgorithm.lean`) includes the mathematically necessary `B.Nonempty` hypothesis.
- **Section 6 Remark hub load (`TreeCover.tex:757-759`)**:
  - The Section 6 Remark replaces the central vertex `C` in the Theorem 11 construction with a
    `K_l` hub whose vertex and edge loads sum to `1`. Matching the `1 - ε` center load of
    `gapInstance`, `gapHubInstance` (`IntegralityGap.lean`) assigns the `K_l` hub small vertex
    and edge loads summing to `1 - ε`; this changes the `+1` term only by a constant depending on
    `l` and preserves the asymptotic integrality gap `3` (`remark_hub_integrality_gap_tendsto`,
    `remark_hub_integrality_gap_gt`).

## Source & Attribution

- **Title**: *A Fast 3-Approximation for the Capacitated Tree Cover Problem with Edge Loads*
- **Author(s)**: Benjamin Rockel-Wolff
- **Copyright**: Copyright © 2024 Benjamin Rockel-Wolff (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.10638 (`arXiv:2404.10638v1`); arXiv cs.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Inventory

- `Papers/arxiv_2404_10638.lean`: Top-level umbrella re-exporting all 11 modules below.
- `Papers/arxiv_2404_10638/Defs.lean`: `MetricEdgeWeight`, `TreeCoverInstance` (`.HasStrictVertexLoads`,
  `.HasBoundedEdgeCosts`), `IsFeasibleForest`, `forestCost`, `optVal`, LP formulations
  `IsLPFeasibleX`/`IsLPFeasibleY`, `lpObjX`/`lpObjY`, `xOfY`/`yOfX`, Definition 2 (`supportGraph`,
  `IsTightEdge`, `IsTightSet`), `slack`, integral-to-LP relaxation
  (`integral_forest_isLPFeasibleX`), and concrete non-vacuity witness `witnessInstance`
  (`witnessInstance_nonvacuous`).
- `Papers/arxiv_2404_10638/LPAlgorithm.lean`: Greedy LP algorithm (`AlgoState`, `algoStep`,
  `algoState`, `algoY`, `algoX`, `algoFamily`), `exists_sorted_edgeSeq`, `algoFamily_laminar`,
  `supportGraph_algoX_isAcyclic`, Lemma 3 (`isTightEdge_of_mem_inducedEdges_of_not_isTightSet`),
  Corollary 4 (`isTightEdge_algoY_step_cases`), Claim 1 (`slack_algoY_union_le`), Claim 2
  (`slack_algoY_le_of_subset`), and LP feasibility (`algoY_isLPFeasibleY`, `algoX_isLPFeasibleX`).
- `Papers/arxiv_2404_10638/LPOptimality.lean`: Tight-set union/intersection/no-crossing observation,
  inclusion-exclusion (`sum_biUnion_powersetCard_inclusion_exclusion`), forest-tight closure
  (`IsForestTight`, `isForestTight_inter_of_isTightSet`), Claim 3
  (`claim3_gamma_inter_tight_nonempty`), Theorem 5 (`algoY_optimality`, `algoX_optimality`), and
  Corollary 6 (`exists_acyclic_optimal_lp`).
- `Papers/arxiv_2404_10638/LPContraction.lean`: Maximal tight-edge block contraction
  (`tightBlocks`, `ContractedVert`, `contractedLoad`, `contractedSupportGraph`,
  `uncontractedEdgeEquiv`), objective/slack preservation (`card_contractedVert_sub_sum_contractedX_eq`,
  `contractedSlack_eq_slack_biUnion`), and tightness assertions (`TreeCover.tex:369-372`).
- `Papers/arxiv_2404_10638/LPStructure.lean`: Definition 8 seed vs. extension edge classification
  (`IsSeedEdge`, `IsExtensionEdge`, `seedOrExtEndpoint`, `otherEndpoint`), exact `y`-formulas
  (`contractedY_of_isSeedEdge`, `contractedY_of_isExtensionEdge`), Observation 9
  (`connectedComponent_induce_isTree`, `existsUnique_seedEdge_of_nontrivial_component`,
  `seedEdge_min_edgePos_of_component`), `card_edgeFinset_add_card_seedEdges_le`, and canonical
  incoming-edge API (`contractedInEdge`, `fillerEdge_spec_of_min_edgePos`).
- `Papers/arxiv_2404_10638/TreeSplittingStep.lean`: Portal-tracked splitting structures and step
  combinators (`TreeFrag`, `ChildItem`, `ItemWF`, `absorbPrefix`, `extractMinPortal`, `starLoad`,
  `nextFitAux`, `attachFrags`, `mkAbsorbFrag`, `mkStarFrag`).
- `Papers/arxiv_2404_10638/TreeSplitting.lean`: Recursive portal-tracked tree splitting
  (`splitTree`, `splitTree_spec`, `splitSubtree`, `splitSubtree_spec`, Lemma 7) and the
  standard-Lean-axioms cost counterexample (`star_splitting_cost_counterexample`).
- `Papers/arxiv_2404_10638/RoundingAnalysis.lean`: Threshold rounding (`roundedGraph`,
  `contractedRoundedGraph`), component equivalence (`roundedCompEquiv`,
  `roundedGraph_componentLoad_eq`), and split integral forest (`compFinset`, `compSplitGraph`,
  `finalForest`, `finalForest_isFeasibleForest`, `finalForest_edgeCost_le`).
- `Papers/arxiv_2404_10638/RoundingBounds.lean`: Edge contributions `est`
  (`card_finalForest_le_card_sub_sum_est`), extension/seed lower bounds
  (`est_ge_of_isExtensionEdge`, `est_ge_of_isSeedEdge`), general `(2 + β)` component bound
  (`card_finalForest_le_of_beta`, `finalForest_card_connectedComponent_le_general`), Lemma 10
  `(2 + 2 u_max)` bound at `α = 1/2` (`finalForest_card_connectedComponent_le_half`), and `α = 2/3`
  bound (`finalForest_card_connectedComponent_le_two_thirds`,
  `finalForest_forestCost_le_three_mul_lpObjX`).
- `Papers/arxiv_2404_10638/IntegralityGap.lean`: Optimal LP value `lpOptVal`, star integrality gap
  instance `gapInstance`, `optVal_gapInstance`, `lpOptVal_gapInstance`, Theorem 11
  (`integrality_gap_at_least_three`, `exists_gapInstance_ratio_gt`), and `K_l`-hub Remark
  (`gapHubInstance`, `lpOptValUsable`, `remark_hub_integrality_gap_tendsto`,
  `remark_hub_integrality_gap_gt`).
- `Papers/arxiv_2404_10638/MainTheorem.lean`: Edge-cost truncation (`truncateEdgeCosts`), pruned
  full algorithm (`fullAlgForest`), Theorem 1 (`theorem_one_three_approx`,
  `algForest_forestCost_le_three_mul_optVal`, `fullAlgForest_forestCost_le_three_mul_optVal`),
  Corollary 12 (`optVal_le_three_mul_lpOptVal`, `integrality_gap_le_three`,
  `integrality_gap_eq_three`), and end-to-end non-vacuity check `witnessInstance_three_approx_check`.

## Source Correspondence

| Source Section / Label | Key Formalized Declarations |
|:--- |:--- |
| Section 1 (`TreeCover.tex:60-63`) | `MetricEdgeWeight`, `TreeCoverInstance`, `IsFeasibleForest`, `forestCost`, `optVal` |
| Section 2, Theorem 1 (`TreeCover.tex:80-82`) | `algForest`, `truncateEdgeCosts`, `fullAlgForest`, `theorem_one_three_approx` |
| Section 3, LP (1)--(8) & Definition 2 (`TreeCover.tex:88-119`) | `IsLPFeasibleX`, `IsLPFeasibleY`, `lpObjX`, `lpObjY`, `xOfY`, `yOfX`, `supportGraph`, `slack`, `IsTightEdge`, `IsTightSet` |
| Section 4, Algorithm 1 (`TreeCover.tex:122-155`) | `AlgoState`, `algoStep`, `algoState`, `algoY`, `algoX`, `algoFamily`, `exists_sorted_edgeSeq`, `algoFamily_laminar` |
| Section 4, Lemma 3 & Corollary 4 (`TreeCover.tex:157-178`) | `isTightEdge_of_mem_inducedEdges_of_not_isTightSet`, `isTightEdge_algoY_step_cases` |
| Section 4, Claims 1--2 & Feasibility (`TreeCover.tex:187-230`) | `slack_algoY_union_le`, `slack_algoY_le_of_subset`, `algoY_isLPFeasibleY`, `algoX_isLPFeasibleX` |
| Section 4, Claim 3, Theorem 5 & Corollary 6 (`TreeCover.tex:181-184, 233-334`) | `claim3_gamma_inter_tight_nonempty`, `algoY_optimality`, `algoX_optimality`, `exists_acyclic_optimal_lp` |
| Section 5.1, Lemma 7 (`TreeCover.tex:343-361`) | `splitTree`, `splitTree_spec`, `splitSubtree`, `splitSubtree_spec`, `star_splitting_cost_counterexample` |
| Section 5.2, Contraction, Definition 8 & Observation 9 (`TreeCover.tex:363-401`) | `tightBlocks`, `ContractedVert`, `contractedSupportGraph`, `IsSeedEdge`, `IsExtensionEdge`, `connectedComponent_induce_isTree`, `existsUnique_seedEdge_of_nontrivial_component`, `seedEdge_min_edgePos_of_component` |
| Section 5.3, Rounding, Estimates & Lemma 10 (`TreeCover.tex:403-712`) | `roundedGraph`, `roundedCompEquiv`, `finalForest`, `est`, `est_ge_of_isExtensionEdge`, `est_ge_of_isSeedEdge`, `card_finalForest_le_of_beta`, `finalForest_card_connectedComponent_le_half`, `finalForest_card_connectedComponent_le_general`, `finalForest_forestCost_le_three_mul_lpObjX` |
| Section 6, Theorem 11, Remark & Corollary 12 (`TreeCover.tex:714-762`) | `gapInstance`, `optVal_gapInstance`, `lpOptVal_gapInstance`, `integrality_gap_at_least_three`, `gapHubInstance`, `remark_hub_integrality_gap_tendsto`, `optVal_le_three_mul_lpOptVal`, `integrality_gap_eq_three` |

## Verification

Built and checked cleanly under Lean `v4.36.0` (`Papers.arxiv_2404_10638`), passing the
module-system checker, linter, static hygiene checks, and axiom audit under standard Lean axioms.
