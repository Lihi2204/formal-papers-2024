# Note about Network Decomposition by Maximum Flow

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tianhang Lu, *"Note about network decomposition by maximum flow"* (`arXiv:2410.15718v1`).

## Formalization Notes

The notes below record minor statement discrepancies observed while formalizing Tianhang Lu, *"Note about network decomposition by maximum flow"* (`arXiv:2410.15718v1`, `main.tex`), together with the amended formulations and compiling Lean counterexample witnesses included in `Papers.arxiv_2410_15718`.

### 1. Flow-Value Objective in `(LP:max-flow)` (`main.tex`, line 90 vs. line 82)

* **Source statement**: Line 82 defines the value of an `s`–`t` flow `f` as
  $$\sum_{v \in V} f(s, v) - \sum_{v \in V} f(v, s),$$
  whereas `(LP:max-flow)` (Equation (1.1), line 90) writes the objective as $\max \sum_{v \in V} f(s, v)$ without subtracting $\sum_{v \in V} f(v, s)$. When the network has no incoming edges to `s`, the two expressions agree, but if an edge `(v, s)` carries positive flow (or part of a cycle through `s`), $\sum_{v \in V} f(s, v)$ exceeds the true `s`–`t` flow value.
* **Formalization**: `Papers.arxiv_2410_15718` formalizes the exact flow value from line 82 (`flow_val_eq_arrowSum_source` and `flow_val_eq_arrowSum_sub` in `Defs.lean` and `MinCutStructure.lean`).

### 2. Zero-Capacity Edges in the Edge Classification `(A, C, R)` (`main.tex`, Definition 2.2, lines 198–206)

* **Source statement**: Definition 2.2 defines essential edges `A = {e ∈ E | ∀ f ∈ F*, f(e) = c(e)}`, dummy I edges `C = {e ∈ E | ∃ f ∈ F*, 0 < f(e) < c(e)}`, and dummy II edges `R = {e ∈ E | ∀ f ∈ F*, f(e) = 0}`, and describes `(A, C, R)` as a partition of `E`. If an edge `e` has capacity `c(e) = 0`, then `0 ≤ f(e) ≤ c(e) = 0` holds for every feasible flow, so `e ∈ A ∩ R`.
* **Formalization**: In `Defs.lean`, `essentialEdges_union_dummyIEdges_union_dummyIIEdges` proves `A ∪ C ∪ R = E` for all nonnegative capacities `c ≥ 0`, and `disjoint_essentialEdges_dummyIIEdges_of_pos` (together with `disjoint_essentialEdges_dummyIEdges` and `disjoint_dummyIEdges_dummyIIEdges`) proves that `(A, C, R)` partitions `E` into pairwise disjoint sets whenever `c(e) > 0` for all `e ∈ E` (the standing assumption of Sections 3–5).

### 3. Converse of Removable-Vertex-Set Characterization (`main.tex`, Proposition 3.6, lines 298–304)

* **Source statement**: Proposition 3.6 states that a vertex component `B ∈ ℬ` is removable if and only if, for any maximum `s`–`t` flow `f`, the restriction `f|_{D[B]}` of `f` to the induced subgraph `D[B]` is a circulation in `D[B]`.
* **Note**: Removability of `B` implies both that `f|_{D[B]}` is a circulation in `D[B]` and that zero flow crosses the boundary of `B` (`isRemovableVertexSet_implies_zero_boundary_and_circulation`). However, `f|_{D[B]}` being a circulation in `D[B]` alone does not imply that `B` is removable, because positive flow may enter `B` from `V \ B` and leave `B` to `V \ B` in equal amounts.
* **Counterexample and formalization**:
  * **Counterexample (`not_isRemovableVertexSet_of_isInducedCirculation_witness` in `NetworkDecomposition.lean`)**: On the 3-vertex directed path `0 → 1 → 2` (`s = 0`, `t = 2`) with unit capacities, `B = {1}` is a singleton component in `maxFlowSCCFamily`, and the restriction of the unique maximum flow to `D[{1}]` has no edges and is trivially a circulation, yet removing `{1}` leaves no `0`–`2` path and reduces the maximum flow value from `1` to `0`.
  * **Amended equivalence (`isRemovableVertexSet_iff_zero_boundary` in `NetworkDecomposition.lean`)**: Under positive capacities and `s ≠ t`, `B ∈ maxFlowSCCFamily` is removable if and only if for every (equivalently, some) maximum flow `f`, `s ∉ B`, `t ∉ B`, and zero flow enters or leaves `B` (`arrowSum f.toFun Bᶜ B = 0` and `arrowSum f.toFun B Bᶜ = 0`), which in turn implies that `f|_{D[B]}` is a circulation.

### 4. Backward Closure on `C` in Corollary 4.2 (`main.tex`, lines 357–359) and Equality on `C` / Box Bounds in Section 5 (`main.tex`, lines 186–194 and 446–582)

* **Source statements**:
  1. Corollary 4.2 (lines 357–359) states that `δ⁺(S)` (`s ∈ S`, `t ∉ S`) is a minimum `s`–`t` cut if and only if `(u, v) ∈ E \ A` with `u ∈ S` implies `v ∈ S`, and `(v, u) ∈ A` with `u ∈ S` implies `v ∈ S`.
  2. Definition 5.1 (line 453) defines a potential function `π : V → ℝ` by requiring `π(u) ≤ π(v)` for all `(u, v) ∈ E \ A = C ∪ R` (and `π(u) ≥ π(v)` for `(u, v) ∈ A`, `π(s) = 1`, `π(t) = 0`), whereas Lemmas 5.2–5.6 invoke `π(u) = π(v)` for `(u, v) ∈ C` (explicitly used in line 578 of Lemma 5.6) as well as `0 ≤ π(v) ≤ 1` for all `v ∈ V` (explicitly used in line 580 of Lemma 5.6, though omitted in the statement of Equation (2.2) in lines 186–194).
* **Note**: In the residual network `D_f` of a maximum flow `f`, positive-capacity backward residual edges `(v, u) ∈ E_f` (`f(u, v) > 0`) arise not only from essential edges `(u, v) ∈ A` (`f(u, v) = c(u, v) > 0`), but also from dummy I edges `(u, v) ∈ C` (`0 < f(u, v) < c(u, v)`). Consequently, by Picard–Queyranne (Theorem 4.1), every minimum `s`–`t` cut side `S` must satisfy `u ∈ S ∧ (v, u) ∈ A ∪ C → v ∈ S`, and every valid potential function must satisfy `π(u) = π(v)` on `C` (and `π(u) ≤ π(v)` on `R`).
* **Counterexample and formalization**:
  * **Counterexamples (`not_isMinStCut_of_essentialEdges_closed_witness` in `MinCutStructure.lean` and `not_isMinStCut_of_weakPotential_witness` in `PotentialFunctions.lean`)**: On a 5-vertex network `V = Fin 5` (`s = 0`, `t = 4`) with positive capacities (`c(0, 3) = c(3, 1) = c(1, 4) = 2` and `c(0, 1) = c(3, 2) = c(1, 2) = c(2, 4) = 1`), the maximum flow value is `3` and `(1, 2) ∈ C`. The cut `S = {0, 2}` (`π = χ({0, 2})`) satisfies `s ∈ S`, `t ∉ S`, `u ∈ S ∧ (u, v) ∈ E \ A → v ∈ S`, and `u ∈ S ∧ (v, u) ∈ A → v ∈ S` (so `π(u) ≤ π(v)` on all of `E \ A`), yet `cap(δ⁺(S)) = 4 > 3`, so `S` is not a minimum `s`–`t` cut and `(diff*(π), π)` is not optimal for Equation (2.2).
  * **Amended equivalences**:
    * `isMinStCut_iff_nonEssential_and_nonDummyII_closed` (`MinCutStructure.lean`): `S` is a minimum `s`–`t` cut side if and only if `s ∈ S`, `t ∉ S`, `u ∈ S ∧ (u, v) ∈ E \ A → v ∈ S`, and `u ∈ S ∧ (v, u) ∈ A ∪ C → v ∈ S`.
    * `IsPotentialFunction` (`PotentialFunctions.lean`): requires `0 ≤ π v ≤ 1`, `π s = 1`, `π t = 0`, `π v ≤ π u` on `A`, `π u = π v` on `C`, and `π u ≤ π v` on `R`, under which Lemma 5.2 (`isMinStCut_iff_isPotentialFunction_setIndicator`), Lemma 5.3 (`convexHull_minCutIndicatorVectors_eq_image`), Lemma 5.4, Corollary 5.5 (`eq_on_mem_maxFlowSCCFamily_of_isPotentialFunction`), and Lemma 5.6 (`isMinCutDualOptimal_iff_unboundedPotential_and_eq` and `isMinCutDualOptimal_iff_isPotentialFunction_and_eq`) all hold unconditionally.

## Source & Attribution

* **Title**: Note about network decomposition by maximum flow
* **Author**: Tianhang Lu
* **Retained Copyright**: Copyright © 2024 Tianhang Lu (retained under CC BY 4.0)
* **Source**: <https://arxiv.org/abs/2410.15718> (`arXiv:2410.15718v1`, `math.OC`, submitted 2024-10-21)
* **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
* **Disclaimer of Warranties**: Provided without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>).
* **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2410_15718.lean`, `Papers/arxiv_2410_15718/*.lean`, and `Papers/arxiv_2410_15718/README.md`) is an AI-generated adaptation translating the definitions, statements, and proofs of `arXiv:2410.15718v1` into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope & Verification

All definitions, lemmas, propositions, theorems, and corollaries in Sections 1–5 of `arXiv:2410.15718v1` (`main.tex`, lines 1–589) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms:

* Sections 1–2 hold over arbitrary linearly ordered fields `K` (and ordered additive commutative groups for basic cut-flow identities) on finite directed multigraphs `Q : V → V → Type*`.
* Sections 3–5 carry the paper's standing positivity hypothesis `∀ ⦃u v : V⦄ (e : Q u v), 0 < cap e` and `s ≠ t` (and the paper's standing assumption `DummyIILiesOnStPath cap s t` in Propositions 3.7, 4.6, Corollary 4.7, and Lemma 5.4(2)–(3), passed as an explicit hypothesis).
* Four minor statement discrepancies in `arXiv:2410.15718v1` are documented in `## Formalization Notes` alongside sharp repaired equivalences and compiling counterexamples.

## Modules

* [`Papers/arxiv_2410_15718.lean`](Papers/arxiv_2410_15718/): Root umbrella re-exporting all paper modules.
* [`Papers/arxiv_2410_15718/Defs.lean`](Papers/arxiv_2410_15718/Defs.lean): Network cuts, Max-Flow Min-Cut duality, Goldman–Tucker strict complementarity, minimum-cut dual linear programs, and the `(A, C, R)` edge classification.
* [`Papers/arxiv_2410_15718/ResidualSCC.lean`](Papers/arxiv_2410_15718/ResidualSCC.lean): Residual strongly connected component invariance across maximum flows and the 5-way vertex-component classification.
* [`Papers/arxiv_2410_15718/NetworkDecomposition.lean`](Papers/arxiv_2410_15718/NetworkDecomposition.lean): Characterization of `(A, C, R)` via residual SCCs, removable vertex sets, and reachability properties of `A` and `R`.
* [`Papers/arxiv_2410_15718/MinCutStructure.lean`](Papers/arxiv_2410_15718/MinCutStructure.lean): Picard–Queyranne theorem, minimum-cut closure corollaries, representations of `A` and `R` via minimum cuts, SCC decompositions of minimum cuts, and jumps.
* [`Papers/arxiv_2410_15718/PotentialFunctions.lean`](Papers/arxiv_2410_15718/PotentialFunctions.lean): Potential functions `Π`, minimum-cut indicators, convex-hull representation of minimum-cut indicator vectors, potential-difference edge characterization, SCC constancy, and rewritten dual LP optimality.

## Source Correspondence

| Paper Item (`arXiv:2410.15718v1`) | Lean Declaration (`namespace Papers.arxiv_2410_15718`) | Module |
|:--- |:--- |:--- |
| Section 1, Theorem 1.1 (Max-Flow Min-Cut) | `NetworkEdge`, `outCutEdges`, `inCutEdges`, `IsMinStCut`, `minStCutSides`, `flow_val_eq_arrowSum_source`, `flow_val_eq_pairMinimumValue`, `exists_isMaximum_and_isMinimum_val_eq_arrowSum` | `Defs.lean` |
| Section 2, Theorem 2.1 (Goldman–Tucker) | `strict_complementarity_maxIneq`, `exists_strictlyComplementary_maxIneq_pair` | `Defs.lean` |
| Section 2, Equations (2.1) & (2.2) (dual LPs) | `IsReducedMinCutDualFeasible`, `IsMinCutDualFeasible`, `isMinCutDualFeasible_iff_isReducedMinCutDualFeasible`, `minCutDualObj`, `IsMinCutDualOptimal`, `exists_isMinCutDualOptimal` | `Defs.lean` |
| Section 2, Definition 2.2 | `IsEssentialEdge`, `IsDummyEdge`, `IsDummyIEdge`, `IsDummyIIEdge`, `essentialEdges`, `dummyEdges`, `dummyIEdges`, `dummyIIEdges`, `essentialEdges_union_dummyIEdges_union_dummyIIEdges`, `disjoint_essentialEdges_dummyIIEdges_of_pos` | `Defs.lean` |
| Section 3, Lemma 3.2 | `residualSCCFamily`, `positiveReachable_residualCapacity_iff_of_isMaximum`, `residualSCCFamily_eq_of_isMaximum`, `maxFlowSCCFamily` | `ResidualSCC.lean` |
| Section 3, Definition 3.4 (5 vertex-set types) | `IsStartVertexSet`, `IsEndVertexSet`, `IsTransferVertexSet`, `IsDirectVertexSet`, `IsRemovableVertexSet`, `mem_maxFlowSCCFamily_classification`, `mem_maxFlowSCCFamily_classification_exclusive` | `ResidualSCC.lean` |
| Section 3, Theorem 3.3 | `isDummyIEdge_iff_exists_mem_maxFlowSCCFamily`, `mem_essentialEdges_iff_pos_and_forall_mem_maxFlowSCCFamily`, `mem_dummyIIEdges_iff_zero_and_forall_mem_maxFlowSCCFamily` | `NetworkDecomposition.lean` |
| Section 3, Proposition 3.6 | `IsInducedCirculation`, `isRemovableVertexSet_implies_zero_boundary_and_circulation`, `isRemovableVertexSet_iff_zero_boundary`, `not_isRemovableVertexSet_of_isInducedCirculation_witness` | `NetworkDecomposition.lean` |
| Section 3, Proposition 3.7 | `DummyIILiesOnStPath`, `not_positiveReachable_of_isEssentialEdge`, `not_mem_start_and_not_mem_end_of_isEssentialEdge`, `not_positiveReachable_of_isDummyIIEdge`, `not_mem_start_and_not_mem_end_of_isDummyIIEdge` | `NetworkDecomposition.lean` |
| Section 4, Theorem 4.1 (Picard–Queyranne) | `isMinStCut_iff_residualClosed` | `MinCutStructure.lean` |
| Section 4, Corollary 4.2 | `isMinStCut_implies_essentialEdges_closed`, `isMinStCut_iff_nonEssential_and_nonDummyII_closed`, `not_isMinStCut_of_essentialEdges_closed_witness` | `MinCutStructure.lean` |
| Section 4, Lemma 4.3 | `essentialEdges_eq_iUnion_outCutEdges` | `MinCutStructure.lean` |
| Section 4, Lemma 4.4 | `exists_subset_maxFlowSCCFamily_sUnion_eq` | `MinCutStructure.lean` |
| Section 4, Definition 4.5 & Proposition 4.6 | `IsDummyPath`, `IsJump`, `isJump_iff_exists_isMinStCut` | `MinCutStructure.lean` |
| Section 4, Corollary 4.7 | `dummyIIEdges_eq_iUnion_inCutEdges` | `MinCutStructure.lean` |
| Section 5, Definition 5.1 & Lemma 5.2 | `IsPotentialFunction`, `potentialFunctions`, `setIndicator`, `isMinStCut_iff_isPotentialFunction_setIndicator`, `not_isMinStCut_of_weakPotential_witness` | `PotentialFunctions.lean` |
| Section 5, Lemma 5.3 (convex hull) | `cutIndicatorVector`, `minCutIndicatorVectors`, `essentialPotentialDiff`, `convexHull_minCutIndicatorVectors_eq_image` | `PotentialFunctions.lean` |
| Section 5, Lemma 5.4 | `potentialDiff`, `essentialEdges_eq_exists_potentialDiff_pos`, `dummyIEdges_eq_forall_potentialDiff_eq_zero`, `dummyIIEdges_eq_exists_potentialDiff_neg` | `PotentialFunctions.lean` |
| Section 5, Corollary 5.5 | `eq_on_mem_maxFlowSCCFamily_of_isPotentialFunction` | `PotentialFunctions.lean` |
| Section 5, Lemma 5.6 | `isMinCutDualOptimal_iff_unboundedPotential_and_eq`, `isMinCutDualOptimal_iff_isPotentialFunction_and_eq` | `PotentialFunctions.lean` |
