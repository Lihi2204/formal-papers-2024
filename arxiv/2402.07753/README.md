# Engineering Weighted Connectivity Augmentation Algorithms (`arXiv:2402.07753`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results, algorithms, and worked examples from *Engineering Weighted Connectivity Augmentation Algorithms* (`arXiv:2402.07753`). All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Engineering Weighted Connectivity Augmentation Algorithms*
- **Author(s)**: Marcelo Fonseca Faraj, Ernestine Großmann, Felix Joos, Thomas Möller, Christian Schulz
- **Copyright**: Copyright © 2024 Marcelo Fonseca Faraj, Ernestine Großmann, Felix Joos, Thomas Möller, Christian Schulz (`\Copyright{Marcelo Fonseca Faraj, Ernestine Großmann, Felix Joos, Thomas Möller, Christian Schulz}`)
- **Source**: https://arxiv.org/abs/2402.07753 (`arXiv:2402.07753v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live inside `namespace Papers.arxiv_2402_07753` and are exported via `Papers/arxiv_2402_07753.lean`:

- **`Papers/arxiv_2402_07753/Defs.lean`**: Weighted multigraph cuts (reusing `Cslib.WeightedCut`), edge connectivity (reusing `TauCeti`'s `SimpleGraph.edgeConnectivity` and `Cslib.Algorithms.Lean.MaxFlow` / Menger's theorem), WCAP validity (`IsValidWCAP`, `IsValidSimpleWCAP`), cactus graphs (`IsCactus`, edge bound `2|E_c| ≤ 3(|V_c| - 1)`, parity of cycle edges crossing any cut, integral doubled cactus weights `cactusWeightDoubled` with `minCut = 2k`), and cactus representations (`IsCactusRepresentation`, `cactusLinks`, `IsLinkLift`).
- **`Papers/arxiv_2402_07753/CactusAndMST.lean`**: Theorem 1 (`thm:sol`), disconnected-graph MST reduction, Theorem 2 (`thm:mst`) instantiated with `Cslib.Algorithms.Lean.Kruskal.kruskalGraph`, Algorithm 1 (`GWC`, `algo:gwc`), and the exact ILP formulation (`eq:ilp`).
- **`Papers/arxiv_2402_07753/LinearTimeCheck.lean`**: Theorem 3 (`thm:linearTimeCheck`) — two-round cactus max-flow + one-round residual search via `Cslib.Algorithms.Lean.MaxFlow` with instrumented adjacency-list search `resSearch`, exact linear step bound `≤ 16|V_c|` (`Cslib.CostIsBigO`), and Algorithm 2 (`MSTConnect`, `algo:mst`) with correctness, minimality, cost monotonicity, and `O(|V_c|^2)` pruning step bound.
- **`Papers/arxiv_2402_07753/LocalSearch.lean`**: Algorithm 3 (`LS(k)`, `algo:ls`), alternating-path swap candidates (`IsAlternatingPath`, `IsSwapCandidate`, `swapCandidatesFinset`), exact combinatorial candidate-set bound `|X| = O(|V_c|^(⌊k/2⌋) · Δ² + |V_c|^(⌈k/2⌉))`, per-swap `O(|V_c|)` validity checking (`swapValidCheck`), `t`-disjoint-MSF link reduction (`reduceLinkSet`), and unconditional termination + local optimality + parameterized step bound (`lsRun_spec`).
- **`Papers/arxiv_2402_07753/LocalSearchAnalysis.lean`**: General cycle-graph cactus theorem (`cycleGraph_isCactus`), compiling 5-vertex cycle counterexample (`ls_recomputations_exceed_card_verts`) refuting the `≤ |V_c|` re-computation claim at `main.tex:564`, and sharp Theorem 4 (`thm:ls`) complexity bounds via `Cslib.CostIsBigO` (general parameterized bound, `O(|V_c|)`-swap bound, and unconditional uniform-weight bound with explicit `LS(3)` and `LS(5)` corollaries).
- **`Papers/arxiv_2402_07753/Examples.lean`**: Concrete worked examples from Figure 1 (`fig:cactus-contraction`, 7-vertex graph → 4-vertex weighted cactus) and Figure 2 (`fig:example`, 8-cycle `L_MST` → `MSTConnect` → `LS(3)` globally optimal 4-link solution), providing non-degenerate joint-hypothesis witnesses for all major results.

## Mapping to Source Paper (`main.tex`)

| Paper Item | Source Location | Lean Declaration(s) |
| --- | --- | --- |
| Cuts, WCAP & cactus definitions | `main.tex:194-213` | `IsValidWCAP`, `IsValidSimpleWCAP`, `IsCactus`, `IsCactusRepresentation`, `edgeConnectivity_eq_minCut`, `minCut_cactusWeightDoubled` |
| Disconnected-graph MST reduction | `main.tex:206` | `minCut_eq_zero_of_not_connected`, `disconnected_wcap_iff_connected_sup`, `connected_sup_iff_component_connected` |
| Figure 1 (`fig:cactus-contraction`) | `main.tex:214-271` | `fig1Graph`, `fig1Cactus`, `fig1Map`, `fig1_isCactusRepresentation`, `fig1_theorem1_and_ilp_witness`, `fig1DisposableWitness` |
| Theorem 1 (`thm:sol`) | `main.tex:335-337` | `cactus_solution_is_valid_wcap`, `cactus_solution_is_valid_simple_wcap`, `wcap_solution_projects_to_cactus`, `wcap_optimal_of_cactus_optimal` |
| Algorithm 1 (`GWC`, `algo:gwc`) | `main.tex:338-367` | `gwc`, `gwc_isValidWCAP`, `gwc_card_le` |
| Algorithm 2 (`MSTConnect`, `algo:mst`) | `main.tex:372-396, 415-416` | `mstConnect`, `mstConnect_spec` |
| Theorem 2 (`thm:mst`) | `main.tex:397-403` | `spanningForest_isValidWCAP`, `msf_isValidWCAP`, `kruskalGraph_isValidWCAP` |
| Theorem 3 (`thm:linearTimeCheck`) | `main.tex:404-414` | `cactus_two_round_maxFlow`, `disposable_iff_exists_augPath_after_cactus_flow`, `disposableCheck`, `disposableCheck_correct`, `disposableCheck_steps_le`, `disposableCheck_costIsBigO` |
| Algorithm 3 (`LS(k)`, `algo:ls`) | `main.tex:420-459` | `reduceLinkSet`, `swapCandidatesFinset`, `swapValidCheck`, `LSExecution`, `lsRun`, `lsRun_spec` |
| Figure 2 (`fig:example`) | `main.tex:460-556` | `fig2Cactus`, `fig2MST`, `fig2MSTConnectSol`, `fig2OptimalSol`, `fig2_pipeline_and_optimality`, `fig2UnitCostLSWitness` |
| Theorem 4 (`thm:ls`) & `LS(3)`/`LS(5)` | `main.tex:557-566` | `card_swapCandidates_le`, `ls_recomputations_exceed_card_verts`, `ls_general_costIsBigO`, `ls_boundedSwaps_costIsBigO`, `ls_unitCost_costIsBigO`, `ls3_unitCost_costIsBigO`, `ls5_unitCost_costIsBigO` |
| Exact ILP (`eq:ilp`) | `main.tex:571-576` | `IsILPFeasible`, `isRootedILPFeasible_iff_isILPFeasible`, `isILPFeasible_iff_isValidWCAP`, `ilp_optimal_iff_wcap_optimal` |

## Formalization Notes

1. **Number of re-computations of `X` in the proof of Theorem 4 (`main.tex:564`, `arXiv:2402.07753`)**:
   The proof of Theorem 4 (`main.tex:564`) states that Algorithm 3 (`LS(k)`) performs *"at most `|V_c|` re-computations of the set `X`"* before multiplying `|V_c| · |X|` by the `O(|V_c|)` per-swap validity check. For general weighted instances this intermediate bound does not hold, because an improving swap can replace a heavier link with two lighter links (or replace one link by another of equal cardinality) and previously removed links can re-enter the solution later.
   - **Verified counterexample (`ls_recomputations_exceed_card_verts`)**: On the 5-vertex cycle cactus `C_5` (`|V_c| = 5`, `k_conn = 2`, `c5Cactus`) with the ten distinct positive integer link weights in `c5Cost`, the exact `t = 2` disjoint-MST link reduction `L' = T₁ ∪ T₂` (`c5_reduceLinkSet_eq`), and the inclusion-minimal minimum-cardinality valid initial augmentation `S₀ = {s(0, 2), s(1, 4), s(3, 4)}` (`c5InitSol_valid_and_minimal`, `|S₀| = 3`), every execution of `LS(3)` (independent of tie-breaking, as every step has a strictly unique optimal valid candidate) executes **6 > 5 = `|V_c|`** improving swaps (re-computations of `X`).
   - **Sharp repairs proved**:
     - The combinatorial candidate-set bound `|X| = O(|V_c|^(⌊k/2⌋) · Δ² + |V_c|^(⌈k/2⌉))` (`main.tex:565`) holds unconditionally (`card_swapCandidates_le`).
     - For general nonnegative weights with `R` improving swaps, `LS(k)` runs in `O((R + 1) · |V_c| · (|V_c|^(⌊k/2⌋) · Δ² + |V_c|^(⌈k/2⌉)))` validity-check steps (`ls_general_costIsBigO`), recovering Theorem 4's exact `O(|V_c|² · (|V_c|^(⌊k/2⌋) · Δ² + |V_c|^(⌈k/2⌉)))` whenever `R ≤ c_R · |V_c|` (`ls_boundedSwaps_costIsBigO`).
     - Under uniform positive link weights (as in Figure 2, `main.tex:461`: *"All links have weight 1"*) with `|S₀| ≤ |V_c|`, every improving swap strictly decreases `|S|`, so `R ≤ |S₀| ≤ |V_c|` holds unconditionally (`lsExecution_unitCost_swaps_le`), yielding Theorem 4 (`ls_unitCost_costIsBigO`) and its explicit `LS(3)` and `LS(5)` bounds (`ls3_unitCost_costIsBigO`, `ls5_unitCost_costIsBigO`) without any extra hypothesis on `R`.
2. **Minor notation clarifications**:
   - At `main.tex:209`, the cactus pullback of a minimum cut `c_C` is written with `Π(v) ∈ c_C` (`c_G = {v ∈ V | Π(v) ∈ c_C}`), which is formalized directly via `Cslib.WeightedCut.pullbackCut`.
   - At `main.tex:438` (Algorithm 3 pseudocode), the update line writes `S ← swap(S', L_in, L_out)` instead of updating the working solution `S' ← swap(S', L_in, L_out)`; `lsLoop` implements the intended update to `S'`.
   - For odd connectivity `k`, cactus cycle edges have half-integral weight `k / 2`; we represent cactus capacities integrally in doubled scale (`cactusWeightDoubled`: tree edges `2k`, cycle edges `k`, links `2`), preserving all cut comparisons and divisibility (`minCut = 2k`, augmented minimum cut `≥ 2k + 2`).
