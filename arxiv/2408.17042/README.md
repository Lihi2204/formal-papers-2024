# E-Graphs as Circuits, and Optimal Extraction via Treewidth (`arXiv:2408.17042`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, equivalences, dynamic programming algorithm,
and circuit simplification rules from Glenn Sun, Yihong Zhang, and Haobin Ni,
*E-Graphs as Circuits, and Optimal Extraction via Treewidth* (`arXiv:2408.17042`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *E-Graphs as Circuits, and Optimal Extraction via Treewidth*
- **Author(s)**: Glenn Sun, Yihong Zhang, Haobin Ni
- **Copyright**: Copyright © 2024 Glenn Sun, Yihong Zhang, Haobin Ni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.17042 (`arXiv:2408.17042v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all mathematical definitions and propositions in Sections 2, 3, 4.1, and
Appendix A of `arXiv:2408.17042`:

1. **Circuits and e-graphs (Section 2 & Appendix A)**: weighted cyclic monotone circuits,
   valid/satisfying/minimal/acyclic/optimal evaluations, Proposition 2.3 (uniqueness of acyclic
   evaluations from inputs and minimality of optimal acyclic evaluations), e-graphs and
   extractions, the e-graph-to-circuit conversion, and Proposition 2.6 (`prop:equiv`) together
   with its full Appendix A proof of an acyclicity- and cost-preserving bijection on minimal
   satisfying extractions.
2. **Treewidth dynamic programming algorithm (Section 3)**: reuse of tree decompositions,
   treewidth, and nice tree decompositions from `CslibFrontier`, the single-output reduction
   (`addOutputGate`), locally valid partial evaluations (Definition 3.2), separator reachability
   decompositions, the $2^{(w+1)^2 + 2(w+1)}$ bag-summary bound, exact `introduce`/`forget`/`join`
   dynamic programming tables (`dpTable`, `dpOptimalCost`), backpointer witness evaluation and
   extraction recovery (`dpBackptr`, `recoverEval`, `dpOptimalEval`, `dpOptimalExtraction`), and
   end-to-end optimal e-graph extraction via treewidth (`egraph_optimal_extraction_via_treewidth`,
   `egraph_optimal_extraction_witness_via_treewidth`).
3. **Circuit simplification rules (Section 4.1)**: all seven simplification rules in
   Proposition 4.1, with clarified side conditions and sharpness counterexamples where the brief
   informal statements omit necessary hypotheses (see [Formalization Notes](#formalization-notes)).

Section 4.2 (*Simplification evaluation*) presents empirical experiments over the `extraction-gym`
dataset using the external `arboretum` heuristic tree-decomposition library, and Section 5
(*Future directions*) discusses open research directions; neither contains formal mathematical
theorems.

## Module Layout

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2408_17042.Circuit` | Weighted cyclic monotone circuits, evaluations, acyclicity, Proposition 2.3 |
| `Papers.arxiv_2408_17042.EGraph` | E-graphs, extractions, circuit translation, Proposition 2.6 & Appendix A |
| `Papers.arxiv_2408_17042.Treewidth` | Treewidth & nice tree decompositions, Step 1, Def. 3.2, separators, `BagSummary` |
| `Papers.arxiv_2408_17042.TreewidthDP` | Dynamic programming transitions, correctness, end-to-end optimal cost |
| `Papers.arxiv_2408_17042.TreewidthBackptr` | Backpointer storage, witness evaluation recovery, optimal e-graph extraction |
| `Papers.arxiv_2408_17042.SimplificationExtraction` | Proposition 4.1 Rules 1, 6, and 7 (extraction-specific rules) |
| `Papers.arxiv_2408_17042.SimplificationStructural` | Proposition 4.1 Rules 2, 3, and 4 (structural circuit rules) |
| `Papers.arxiv_2408_17042.SimplificationFactor` | Proposition 4.1 Rule 5 (distributive factoring, dual and primary cases) |
| `Papers.arxiv_2408_17042.Counterexamples` | Sharpness counterexamples for Section 3.2 and Rules 1, 3, 4, 6, and 7 |
| `Papers.arxiv_2408_17042.FactorCounterexamples` | Sharpness counterexamples for Rule 5 (including Figure 4) |

## Main Results

All declarations live in `namespace Papers.arxiv_2408_17042`.

| Source Item (`main.tex`) | Lean Declaration(s) | Notes |
| :--- | :--- | :--- |
| Def. 2.1 (`main.tex:153-155`) | `GateType`, `WeightedCircuit`, `WeightedCircuit.IsInput`, `WeightedCircuit.inputs`, `WeightedCircuit.setCost`, `WeightedCircuit.evalCost` | Faithful |
| Def. 2.2 (`main.tex:159-164`) | `WeightedCircuit.IsValidEval`, `WeightedCircuit.Satisfies`, `WeightedCircuit.IsSatisfyingEval`, `WeightedCircuit.IsMinimalSatisfyingEval`, `WeightedCircuit.inducedDigraph`, `WeightedCircuit.IsAcyclicEval`, `WeightedCircuit.IsOptimalAcyclicEval` | Faithful |
| Prop. 2.3 (`main.tex:168-177`) | `WeightedCircuit.acyclic_eval_eq_of_eq_on_inputs`, `WeightedCircuit.acyclic_true_imp_of_inputs_imp`, `WeightedCircuit.exists_minimalSatisfyingEval_le`, `WeightedCircuit.exists_optimalAcyclicEval_iff_minimal`, `WeightedCircuit.nonvacuity_proposition_2_3` | Faithful; `[Finite V]` explicit; generalized with monotonicity and minimality corollaries |
| Def. 2.4 (`main.tex:181-183`) | `EGraph`, `EGraph.classSet`, `EGraph.isPartition_classSet`, `EGraph.nodeSetCost` | Faithful; `isPartition_classSet` bridges to `Setoid.IsPartition` |
| Def. 2.5 (`main.tex:184-186`) | `EGraph.IsExtraction`, `EGraph.IsSatisfyingExtraction`, `EGraph.IsMinimalSatisfyingExtraction`, `EGraph.IsSelectedPath`, `EGraph.IsAcyclicExtraction`, `EGraph.isAcyclicExtraction_iff_no_selected_cycle`, `EGraph.extractionCost`, `EGraph.IsOptimalAcyclicExtraction` | Faithful |
| Prop. 2.6 & Appendix A (`main.tex:199-203, 446-523`) | `EGraphCircuitVertex`, `EGraph.toCircuit`, `EGraph.extractionToEval`, `EGraph.evalToExtraction`, `EGraph.minSatisfyingEquiv`, `EGraph.extractionToEval_acyclic_iff`, `EGraph.extractionToEval_cost`, `EGraph.exists_optimalAcyclicExtraction_iff_circuit`, `EGraph.witness_figure_2_egraph` | Faithful (`0 ≤ G.cost` explicit for minimal-to-all optimal equivalence) |
| Def. 3.1 (`main.tex:215-240, 250`) | `TreeDecomposition`, `treewidth`, `NiceTree`, `NiceTreeDecomposition`, `WeightedCircuit.underlyingGraph`, `WeightedCircuit.exists_niceTreeDecomposition_of_treewidth` | Direct reuse of `CslibFrontier` treewidth & nice tree decompositions |
| Def. 3.2 (`main.tex:256-258`) | `WeightedCircuit.IsLocallyValidPartialEval`, `WeightedCircuit.isLocallyValidPartialEval_univ_iff` | Faithful |
| Sec. 3.2 Step 1 (`main.tex:268`) | `WeightedCircuit.addOutputGate`, `WeightedCircuit.addOutputGateEquiv`, `WeightedCircuit.addOutputGate_acyclic_iff`, `WeightedCircuit.addOutputGate_cost` | Faithful |
| Sec. 3.2 DP, backpointers & state bound (`main.tex:274-303`) | `BagSummary`, `card_bagSummary_le`, `NeedsWitness`, `HasWitnessIn`, `SubtreeValid`, `dpTable`, `dpOptimalCost`, `dpTable_eq_some_iff`, `dpOptimalCost_eq_some_iff`, `egraph_optimal_extraction_via_treewidth`, `BagBackptr`, `dpBackptr`, `recoverEval`, `recoverEval_spec`, `dpOptimalEval`, `dpOptimalEval_spec`, `dpOptimalExtraction`, `dpOptimalExtraction_spec`, `egraph_optimal_extraction_witness_via_treewidth` | Clarified witness tracking (see Note 1 below); full witness evaluation and extraction recovery via backpointers |
| Prop. 4.1, Rule 1 (`main.tex:323`) | `WeightedCircuit.reachOutputs`, `WeightedCircuit.rule1_removeSink_sound`, `WeightedCircuit.rule1_removeUnreachable_sound` | Clarified side conditions (see Note 2 below) |
| Prop. 4.1, Rule 2 (`main.tex:325`) | `WeightedCircuit.contractInDegreeOne`, `WeightedCircuit.liftContractInDegreeOne`, `WeightedCircuit.rule2_contractInDegreeOne_equiv` | Faithful |
| Prop. 4.1, Rule 3 (`main.tex:327`) | `WeightedCircuit.contractSameGate`, `WeightedCircuit.liftContractSameGate`, `WeightedCircuit.rule3_contractSameGate_equiv` | Clarified `v ∉ G.outputs` (see Note 3 below) |
| Prop. 4.1, Rule 4 (`main.tex:329`) | `WeightedCircuit.deleteEdge`, `WeightedCircuit.rule4_deleteShortcut_equiv` | Clarified `g(wₙ) = g(u)` and edge-disjoint path (see Note 4 below) |
| Prop. 4.1, Rule 5 (`main.tex:331, 350`) | `WeightedCircuit.factorCircuit`, `WeightedCircuit.factorFwdEval`, `WeightedCircuit.factorBwdEval`, `WeightedCircuit.rule5_dual_factor_equiv`, `WeightedCircuit.rule5_primary_factor_equiv` | Clarified side conditions (see Note 5 below) |
| Prop. 4.1, Rule 6 (`main.tex:333`) | `WeightedCircuit.rule6_eval_false_of_acyclic`, `WeightedCircuit.liftRule6Eval`, `WeightedCircuit.rule6_deleteWithDedicatedInput_sound` | Forced-false lemma unconditional; deletion side conditions clarified (see Note 6 below) |
| Prop. 4.1, Rule 7 (`main.tex:335`) | `WeightedCircuit.collectVariables`, `WeightedCircuit.liftCollectVariables`, `WeightedCircuit.rule7_collectVariables_minimal_equiv`, `WeightedCircuit.rule7_collectVariables_optimal_sound` | Clarified non-output & nonnegative-cost conditions (see Note 7 below) |

### Upstream Declarations Reused

- `Mathlib.Combinatorics.Digraph.Basic` (`Digraph`)
- `Mathlib.Order.Setoid.Partition` (`Setoid.IsPartition`)
- `Cslib.Foundations.Relation.Defs` (`Relation.Acyclic`)
- `CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic` (`SimpleGraph.TreeDecomposition`, `SimpleGraph.treewidth`, `SimpleGraph.exists_width_eq_treewidth`)
- `CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Nice` (`SimpleGraph.NiceTree`, `SimpleGraph.NiceTreeDecomposition`, `SimpleGraph.TreeDecomposition.exists_niceTreeDecomposition`)

## Formalization Notes

Several informal statements in Section 3.2 and Proposition 4.1 of `arXiv:2408.17042` are written
concisely and omit edge-case side conditions that are needed for exact preservation of optimal
acyclic evaluations (and, in the case of the DP summary, for exactness of the dynamic program).
In addition, Proposition 2.3 explicitly carries `[Finite V]` (infinite cyclic-less `AND` chains can
have distinct acyclic evaluations agreeing on the empty input set), and bridging minimal satisfying
bijections (Proposition 2.6) to global optimality over all acyclic evaluations/extractions explicitly
assumes nonnegative node costs (`0 ≤ G.cost u`, since a negative-cost free input `x_u` could
otherwise lower circuit cost without selecting `u`). Below we document each clarified hypothesis,
cite the corresponding source location in `arXiv:2408.17042`, and list both the compiling sharpness
counterexample and the sharpened theorem.

1. **Section 3.2 (`main.tex:277, 303`) — Two-sided witness tracking in `BagSummary` and backpointer recovery**:
   The informal DP summary defines `known_α(u) = 1` only when `α(u) = 1` and remarks that
   `known_α` is only recorded for true vertices (`main.tex:303`). On cyclic or multi-output
   circuits, an `AND` gate evaluated to `false` inside a bag `X` also requires a justifying
   `false` in-neighbor before it is forgotten; tracking `known_α` only on `true` vertices causes
   an unextendable cheaper partial evaluation to collide with and prune the unique extendable
   optimal partial evaluation.
   - **Counterexample**: `Papers.arxiv_2408_17042.counterexample_trueOnly_known` (5-vertex
     strictly positive-cost circuit on proper subtree `U = {0, 1, 2, 3}`, separator bag
     `X = {2, 3}`, genuinely satisfying Definition 3.2 `IsLocallyValidPartialEval`).
   - **Sharpened formalization**: `BagSummary` tracks `justified : X → Bool` for both existential
     gate obligations (`OR` set to `true` and `AND` set to `false`, via `NeedsWitness` and
     `HasWitnessIn`), yielding exact DP soundness and completeness in
     `Papers.arxiv_2408_17042.dpTable_eq_some_iff`,
     `Papers.arxiv_2408_17042.dpOptimalCost_eq_some_iff`, and
     `Papers.arxiv_2408_17042.egraph_optimal_extraction_via_treewidth`, while keeping the
     explicit summary-count bound `card_bagSummary_le`: `Fintype.card (BagSummary X) ≤ 2 ^ ((w + 1) ^ 2 + 2 * (w + 1))`.
     Full witness evaluation and e-graph extraction recovery via stored DP backpointers (`main.tex:295, 303`)
     are formalized in `BagBackptr`, `dpBackptr`, `recoverEval`, `recoverEval_spec`, `dpOptimalEval`,
     `dpOptimalEval_spec`, `dpOptimalExtraction`, `dpOptimalExtraction_spec`, and
     `egraph_optimal_extraction_witness_via_treewidth`.

2. **Proposition 4.1, Rule 1 (`main.tex:323`) — Unreachable cycles and negative costs**:
   Deleting vertices that cannot reach `V_out` is unsafe without additional guards if (a) an
   unreachable region contains a cycle forced to be true whenever a shared input is active (so
   deleting it turns an unsatisfiable cyclic circuit into a satisfiable one), or (b) an
   unreachable input has negative cost (so a non-minimal evaluation can lower cost by activating
   it).
   - **Counterexamples**: `Papers.arxiv_2408_17042.rule1_counterexample_unreachable_cycle` and
     `Papers.arxiv_2408_17042.rule1_counterexample_negative_cost`.
   - **Sharpened formalization**: `WeightedCircuit.rule1_removeSink_sound` (deleting any
     out-degree-0 non-output vertex whose cost is nonnegative if it is an input) and
     `WeightedCircuit.rule1_removeUnreachable_sound` (deleting all of `V \ G.reachOutputs` when
     all unreachable inputs have nonnegative cost and the unreachable subgraph is acyclic).

3. **Proposition 4.1, Rule 3 (`main.tex:327`) — Non-output requirement on `v`**:
   Contracting an edge `(v, u)` where `v` has out-degree 1 and `g(v) = g(u)` requires `v ∉ V_out`
   (and `¬ G.IsInput v`). When `v ∈ V_out`, merging `v` into `u` — even if `u` inherits the
   output status of `v` — allows `u` to be satisfied through its other in-neighbors instead of
   `v`, strictly lowering optimal cost.
   - **Counterexample**: `Papers.arxiv_2408_17042.rule3_counterexample_output`.
   - **Sharpened formalization**: `WeightedCircuit.rule3_contractSameGate_equiv` (exact bijection
     on valid, satisfying, minimal, and acyclic evaluations under `v ≠ u`, `v ∉ G.outputs`,
     `¬ G.IsInput v`, sole out-neighbor `u`, and `G.gate v = G.gate u`).

4. **Proposition 4.1, Rule 4 (`main.tex:329`) — Last gate on the bypassing path and avoiding `(v, u)`**:
   The statement in `main.tex:329` writes $g(v) = g(w_1) = \dots = g(w_{n-1}) = g(u)$, omitting
   $g(w_n) = g(u)$ and not requiring the path from `v` to `u` to avoid the deleted edge `(v, u)`.
   Omitting either condition breaks equivalence on strictly positive-cost circuits.
   - **Counterexamples**: `Papers.arxiv_2408_17042.rule4_counterexample_missing_last_gate` and
     `Papers.arxiv_2408_17042.rule4_counterexample_reused_edge`.
   - **Sharpened formalization**: `WeightedCircuit.rule4_deleteShortcut_equiv` requires a directed
     path from `v` to `u` in `G.deleteEdge v u` of length at least 2 whose internal vertices
     $w_1, \dots, w_n$ (including $w_n$) all have the same gate type as `u`.

5. **Proposition 4.1, Rule 5 (`main.tex:331, 350`) — Factoring side conditions and Figure 4**:
   The Figure 4 caption (`main.tex:350`) states that "All gates may have additional
   inputs/outputs", and the rule text (`main.tex:331`) omits three guards needed for exact
   equivalence:
   - Each factored gate `vᵢ ∈ S` must be a non-output with sole out-neighbor `u` (if `v₁` feeds
     another gate `r`, removing `(w, v₁)` alters `v₁`'s semantics for `r`).
   - Each `vᵢ ∈ S` must retain at least one in-neighbor distinct from `w` (otherwise removing
     `(w, vᵢ)` turns `vᵢ` into an unconstrained zero-cost input).
   - In the primary AND-over-OR factoring case (`g(vᵢ) = OR`, `g(u) = AND`), cyclic feedback from
     `u` back into `S` can be broken in the factored circuit by evaluating the intermediate `AND`
     gate `a` to `false` while satisfying `u` via `w → b → u`, creating a new acyclic satisfying
     evaluation absent from `G`. Remarkably, the dual OR-over-AND case (`g(vᵢ) = AND`,
     `g(u) = OR`) needs no acyclicity/no-feedback side condition at all and holds on arbitrary
     cyclic circuits.
   - **Counterexamples**: `Papers.arxiv_2408_17042.rule5_counterexample_extra_output`,
     `Papers.arxiv_2408_17042.rule5_counterexample_no_other_input`, and
     `Papers.arxiv_2408_17042.rule5_counterexample_cyclic_feedback`.
   - **Sharpened formalization**: `WeightedCircuit.rule5_dual_factor_equiv` (OR-over-AND,
     arbitrary cyclic circuits) and `WeightedCircuit.rule5_primary_factor_equiv` (AND-over-OR,
     requiring no directed path from `u` to any `v ∈ S` in `G`).

6. **Proposition 4.1, Rule 6 (`main.tex:333, 355`) — Deleting `vₙ` from a lone OR loop**:
   The proof sketch in `main.tex:355` correctly shows that in any acyclic valid evaluation,
   `α vₙ = false` unconditionally (`WeightedCircuit.rule6_eval_false_of_acyclic`). However,
   deleting `vₙ` from the graph changes circuit validity unless (a) `vₙ ∉ G.outputs`, (b) every
   out-neighbor of `vₙ` is an `OR` gate with another in-neighbor (if `vₙ` feeds an `AND` gate
   `z`, removing a forced-`0` input lets `z` become `1`), and (c) `vₙ` has a dedicated non-output
   input vertex `x` of nonnegative cost (`0 ≤ G.cost x`, as in circuits produced by
   `EGraph.toCircuit`) that can be set to `0` when lifting evaluations back to `G` (without such
   an input, deleting `vₙ` can destroy an unavoidable true cycle in `G`).
   - **Counterexamples**: `Papers.arxiv_2408_17042.rule6_counterexample_forced_cycle` and
     `Papers.arxiv_2408_17042.rule6_counterexample_and_outneighbor`.
   - **Sharpened formalization**: `WeightedCircuit.rule6_eval_false_of_acyclic` (unconditional)
     and `WeightedCircuit.rule6_deleteWithDedicatedInput_sound`.

7. **Proposition 4.1, Rule 7 (`main.tex:335, 356`) — Non-output variables and nonnegative costs**:
   Merging two input variables `u₁, u₂` with the same AND-gate out-neighborhood requires
   `u₁, u₂ ∉ V_out` (if `u₁ ∈ V_out`, `u₁` can be `1` while `u₂ = 0` in a minimal satisfying
   evaluation). With `u₁, u₂ ∉ V_out`, minimal satisfying evaluations are in exact cost- and
   acyclicity-preserving bijection for arbitrary real costs; preserving optimal cost over *all*
   (not necessarily minimal) acyclic evaluations additionally requires `0 ≤ c(u₁)` and
   `0 ≤ c(u₂)`.
   - **Counterexamples**: `Papers.arxiv_2408_17042.rule7_counterexample_output` and
     `Papers.arxiv_2408_17042.rule7_counterexample_negative_cost`.
   - **Sharpened formalization**: `WeightedCircuit.rule7_collectVariables_minimal_equiv`
     (arbitrary real costs on minimal satisfying evaluations) and
     `WeightedCircuit.rule7_collectVariables_optimal_sound` (nonnegative costs on optimal
     acyclic evaluations).
