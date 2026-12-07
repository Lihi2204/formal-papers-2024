# Games on Graphs: A Time-Efficient Algorithm for Solving Finite Reachability and Safety Games

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Christian Giannetti, *"Games on Graphs: A Time-Efficient Algorithm for Solving Finite Reachability and Safety Games"* (`arXiv:2406.05245`), proved under standard Lean axioms with zero `sorry`s.

## Source & Attribution

- **Title**: *Games on Graphs: A Time-Efficient Algorithm for Solving Finite Reachability and Safety Games*
- **Author(s)**: Christian Giannetti
- **Copyright**: Copyright © 2024 Christian Giannetti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.05245 (`arXiv:2406.05245v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all theoretical results, algorithmic optimizations, and correctness/complexity theorems from `main.tex` (`arXiv:2406.05245`), built directly on canonical upstream types (`Mathlib`'s `Digraph`, `OrderHom.lfp`, `ENat`, and `Cslib`'s `ωSequence`, `ωSequence.infOcc`, `ωLanguage`, `ωLanguage.IsSafety`, and `Algorithms.Lean.TimeM`). The empirical Python benchmarking harness and timing tables in Sections 1.4–1.5 and 4 are computational experiments rather than mathematical theorems and are out of scope.

### Module Structure

- [Defs.lean](Papers/arxiv_2406_05245/Defs.lean): Deterministic turn-based game graphs (`GameGraph`), successors/predecessors, transpose graphs (`Gᵀ`), player-role swapping, infinite plays (`Cslib.ωSequence`), initial plays, history-dependent and memoryless strategies, unique outcomes `σ ^ τ`, reachability/safety winning conditions (`Cslib.ωLanguage`), `infOcc`, and finite-horizon safety (`Cslib.ωLanguage.IsSafety`).
- [Determinacy.lean](Papers/arxiv_2406_05245/Determinacy.lean): Controllable predecessors (`cpre`), inductive attractor stages (`attrStep`), stabilization in `≤ |V|` stages, `OrderHom.lfp` characterization, `ℕ∞` rank properties `(i)` and `(ii)`, constructive rank-descent and trap strategies, **Theorem of determinacy of reachability games**, **Duality of reachability and safety games**, and positional determinacy corollaries.
- [AdjList.lean](Papers/arxiv_2406_05245/AdjList.lean): Adjacency-list representation (`AdjListGameGraph`), solver output bundle (`GameSolution`), and linear-time transpose adjacency-list and out-degree construction (`buildTranspose`) in `Cslib.Algorithms.Lean.TimeM ℕ`.
- [LinearTime.lean](Papers/arxiv_2406_05245/LinearTime.lean): Verified `O(|V| + |E|)` worklist / out-degree-counter solvers (`solveReachabilityLinear`, `solveSafetyLinear`) computing both winning regions and uniform memoryless winning strategies for the **First corollary** and **Second corollary**.
- [Algorithms.lean](Papers/arxiv_2406_05245/Algorithms.lean): Reachability formulation (`Form1`), Transpose Graph Optimization (`TGO`), Processed List Optimization (`forceSafeBackwardProcessed` with `Nodup` check trace), Current Set Optimization (`CurrentSetInv`), exact forward–backward step duality, and termination, equivalence, and correctness of all four algorithms (`naivePurelyForward`, `naivePurelyBackward`, `improvedPurelyBackward`, `multiplePerspective`), plus heuristic independence and the single perspective-switch theorem.
- [Witnesses.lean](Papers/arxiv_2406_05245/Witnesses.lean): Concrete non-vacuity witnesses on a 5-vertex cyclic mixed-ownership arena (`sampleArena`) exercising both backward and forward steps with a mid-run perspective switch, processed-list deduplication, and linear-time execution, together with a dead-end sharpness witness (`deadEndArena`).
- [arxiv-2406.05245.lean](Papers/arxiv_2406_05245/): Top-level umbrella module re-exporting all submodules.

## Main Results Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2406_05245`) |
| :--- | :--- |
| Game graph, plays, strategies, outcome `σ ^ τ` (`L118-125`) | `GameGraph`, `GameGraph.Strategy`, `GameGraph.outcome`, `GameGraph.outcome_unique` |
| Reachability, safety, `Inf`, finite-move remark (`L127-139`) | `reachabilityCondition`, `safetyCondition`, `infOcc`, `isSafety_safetyCondition`, `isSafety_compl_reachabilityCondition` |
| Inductive attractor & `≤ \|V\|` stabilization (`L148-155`) | `GameGraph.attrStep`, `GameGraph.attrStep_stabilizes`, `GameGraph.attr_eq_lfp` |
| Rank function & properties `(i)` and `(ii)` (`L163-192`) | `GameGraph.attrRank`, `GameGraph.attrRank_prop_i`, `GameGraph.attrRank_prop_ii` |
| Theorem of determinacy of reachability games (`L145-194`) | `reachabilityGame_determinacy`, `winningRegion_reachabilityGame_player0`, `winningRegion_reachabilityGame_player1` |
| First corollary (uniform memoryless + `O(\|V\| + \|E\|)`) (`L200`) | `reachabilityGame_positional_determinacy`, `first_corollary_reachability_linear_time`, `solveReachabilityLinear_time`, `solveReachabilityLinear_correct` |
| Duality of reachability and safety games (`L202-215`) | `safety_reachability_duality`, `safety_reachability_strategy_duality`, `winningRegion_safetyGame_eq_dual_player0` |
| Second corollary (safety uniform memoryless + `O(\|V\| + \|E\|)`) (`L216`) | `safetyGame_positional_determinacy`, `second_corollary_safety_linear_time`, `solveSafetyLinear_time`, `solveSafetyLinear_correct` |
| Straight + transpose graph construction (`L218-225`, `L376`) | `AdjListGameGraph`, `buildTranspose`, `buildTranspose_time`, `buildTranspose_mem` |
| Equation (1) & Naive purely forward algorithm (`L252-276`) | `forceReachForm1`, `naivePurelyForward`, `naivePurelyForward_correct` |
| Transpose graph optimization (`TGO`) (`L282-313`, `L660-681`) | `transposeNbrs`, `forceReachTGO_eq_reachComp`, `forceReachTGO_eq_naiveForceReach`, `forceSafeTGO_eq_safetyCompForm1` |
| Current set optimization (`L331-348`, `L630-637`) | `CurrentSetInv`, `lose_union_stepBackward_eq_full`, `currentSetInv_after_backward` |
| Processed list optimization (`L349-356`, `L640-654`) | `forceSafeBackwardProcessed`, `forceSafeBackwardProcessed_spec` |
| Improved purely backward (`ReachGame`) (`L357-358`, `L682-749`) | `improvedPurelyBackward`, `improvedPurelyBackward_correct`, `compl_improvedPurelyBackward_eq_naivePurelyForward` |
| Multiple-perspective algorithm (`OptAlgo`) & heuristic (`L359-365`, `L547-596`) | `stepForward_eq_sdiff_stepBackward`, `card_eq_iff_eq_of_subset`, `multiplePerspectiveWithHeuristic_eq_naivePurelyForward`, `multiplePerspective_correct`, `multiplePerspectiveDefault_correct` |
| At most one perspective switch (`L389` fn.) | `TraceAtMostOneSwitch`, `multiplePerspective_at_most_one_switch` |

## Formalization Notes

1. **Deadlock-free standing assumption and isolated-vertex semantics (`main.tex:121-123`, `256`, `306-313`, `597`):**
   Infinite plays `π ∈ V^ω` and total strategies `σ : V* V_p → V` in Section 1.1–1.2 require every vertex to have at least one outgoing edge (`GameGraph.NoDeadEnds`). Under `NoDeadEnds`, Equation (1)'s `Safety_comp(X) = {v ∈ V_S | E⁺(v) ⊆ X}` (`main.tex:256`) and Section 3.2's hybrid transpose formulation `{v ∈ V_S ∩ N_{Gᵀ}(X) | E⁺(v) ⊆ X}` (`main.tex:306-313`) coincide identically (`forceSafeTGO_eq_safetyCompForm1`). When dead-end `V_S` vertices are permitted (as in footnote 8, `main.tex:597`, and `FORCE_SAFE_FORWARD`, `main.tex:607-609`), the two expressions differ on dead-end `V_S` nodes (`deadEndArena_form1_ne_tgo` in `Witnesses.lean`), while `STEP_FORWARD` (with footnote 8's isolated-node branch) and `STEP_BACKWARD` remain exact De Morgan duals on all finite graphs (`stepForward_eq_sdiff_stepBackward`).

2. **Appendix pseudocode presentation clarifications (`main.tex:194`, `291`, `565-576`, `611`, `672-674`, `699-705`):**
   - In the prose proof on `main.tex:194`, `v₀ ∈ F \ Attr⁰(F)` is a typographical slip for `v₀ ∈ V \ Attr⁰(F)` (matching `main.tex:160`).
   - On `main.tex:291`, the set-builder formula for `N_{Gᵀ}` is formalized using the unambiguous verbal definition on `main.tex:293`: `⋃_{x ∈ X} Neighbors(Gᵀ, x)`.
   - In `OptAlgo` (`main.tex:565-576`), `Win_new` is compared against the pre-update `Win` (matching footnote 7 on `main.tex:596`) before advancing the loop state in both branches, and `Win △ F` is computed against the pre-update `Win`.
   - In `FORCE_SAFE_FORWARD` (`main.tex:611`) and `NAIVE_FORCE_REACH` (`main.tex:672-674`), the shadowed loop variable `u` is disambiguated to `v` as intended by the function specifications.
   - In `ReachGame` (`main.tex:699-705`), the loop body recomputes `Q' ← Q ∪ F` at each iteration before testing `Q ≠ Q'`.
