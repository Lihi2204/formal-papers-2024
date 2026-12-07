# Full Characterization of the Depth Overhead for Quantum Circuit Compilation with Arbitrary Qubit Connectivity Constraint

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Pei Yuan and Shengyu Zhang, *Full Characterization of the Depth Overhead for Quantum Circuit Compilation with Arbitrary Qubit Connectivity Constraint* (`arXiv:2402.02403`, published in *Quantum*, DOI `10.22331/q-2025-05-28-1757`).

Every compiled definition, lemma, algorithm, equation, and theorem of `main.tex` is formalized without `sorry` under standard Lean axioms inside `namespace Papers.arxiv_2402_02403`, building on `Mathlib`, `Cslib` (`Cslib.Algorithms.Lean.TimeM`), `CslibFrontier` (`Cslib.Quantum`, `Cslib.Complexity.NP`/`NPComplete`, `Cslib.Complexity.Graph`, `Cslib.Complexity.ThreeSATThree`, and multi-tape polynomial-time Turing machine encodings), and `PaperLib` (`PaperLib.Combinatorics.SimpleGraph.RootedTree`, `PaperLib.Combinatorics.SimpleGraph.TreeGluing`).

## Source & Attribution

- **Title**: *Full Characterization of the Depth Overhead for Quantum Circuit Compilation with Arbitrary Qubit Connectivity Constraint*
- **Author(s)**: Pei Yuan, Shengyu Zhang
- **Copyright**: Copyright © 2024 Pei Yuan, Shengyu Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.02403 (`arXiv:2402.02403v2`); DOI: https://doi.org/10.22331/q-2025-05-28-1757
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Result Mapping

All declarations live under `namespace Papers.arxiv_2402_02403`.

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Lemma 1 (`lem:permutation_decom`, L201) | `exists_involution_mul_involution`, `involutionDecompLeft`, `involutionDecompRight`, `involutionDecomp_mul` | `Involution` |
| Eq. (7) (`eq:rt`, L206) | `MatchingStep`, `RoutingProtocol`, `routingDist`, `routingNumber` | `RoutingBase`, `Routing` |
| Eq. (8) (`eq:rt-n`, L231) | `routingDist_isTree_le`, `routingNumber_isTree_le`, `routingNumber_le_three_mul_card` | `TreeBubble`, `TreeRouting`, `Routing` |
| Eq. (1) (`eq:do`, L141) & Eq. (24) (`eq:circuit-routing-correspondence`, L635) | `GateOp`, `Layer`, `LayeredCircuit`, `LayeredCircuit.IsCompliant`, `LayeredCircuit.exists_compliant_swapCircuit_iff_exists_routingProtocol` | `Circuit` |
| Eq. (26) (`eq:npc-reduction`, L687) & `doh(G, C)` / `doh(G)` | `LayeredCircuit.SwapEquiv`, `LayeredCircuit.minCompliantDepth`, `LayeredCircuit.depthOverheadCircuit`, `LayeredCircuit.depthOverhead`, `LayeredCircuit.minCompliantDepth_swapCircuit_eq_routingDist` | `SwapEquiv` |
| Lemma 2 (`lem:ub-by-matching`, L242) | `depthOverhead_le_by_matching` | `Characterization` |
| Lemma 3 (`lem:bottleneck`, L271) | `bottleneck_bound`, `bottleneck_real_bound` | `Routing` |
| Algorithm 1 (`alg:set_construction`, L326) & Lemma 4 (`lem:graph_partition`, L289) | `graphPartitionTimed`, `graphPartitionTimed_time_le`, `graphPartition_spec` | `GraphPartition` |
| Theorem 5 (`thm:depthoverhead_ub`, L441) | `depthOverheadCircuit_le_44`, `depthOverhead_le` (`doh(G) ≤ 44 * rt(G)`) | `Characterization` |
| Theorem 6 (`thm:depthoverhead_lb`, L467) & Eq. (2) (`eq:doh-rt`, L149) | `depthOverhead_ge` (`rt(G) / 2 ≤ doh(G)`), `depthOverhead_theta_routingNumber`, `characterization_nonvacuous_witness` | `Characterization` |
| Lemma 7 (`lem:path_rout`, L521) & 2D Grid (Table 1) | `routingNumber_pathGraph`, `routingNumber_pathGraph_le`, `routingNumber_gridGraph_le` | `PathAndGrid` |
| Theorem 8 (`thm:reduction_routing`, L526) & Rigetti Aspen-M | `routingNumber_reduction`, `routingNumber_reduction_of_disjoint_paths`, `cycleGridGraph`, `routingNumber_cycleGrid_le` | `Reduction` |
| Theorem 9 (L576) & Eq. (23) (`eq:brackwall-black`, L586) | `brickwallGraph`, `routingDist_brickwall_black`, `routingNumber_brickwall_le` | `BrickwallGraph`, `BrickwallBlack`, `Brickwall` |
| Lemma 10 (`lem:routing_npc`, L650) | `RoutingDecisionFixed`, `RoutingDecision`, `polyTimeReducible_threeSATThree_routingDecisionFixed`, `routingDecisionFixed_npComplete`, `routingDecision_npComplete` | `HardnessRoutingNP`, `HardnessRoutingGadget`, `HardnessRoutingForward`, `HardnessRouting` |
| Theorem 11 (`thm:depthoverhead_npc`, L656) | `DepthOverheadDecision`, `depthOverheadDecision_mem_NP`, `polyTimeReducible_routingDecision_depthOverheadDecision`, `depthOverheadDecision_npComplete`, `hardness_nonvacuous_witness` | `HardnessDepthDefs`, `HardnessDepthVerifier`, `HardnessDepthNP`, `Hardness` |

## Module Overview

- `Involution.lean` — Constructive involution decomposition of finite permutations (`π = σ₁ * σ₂`, Lemma 1).
- `RoutingBase.lean` — Matching-step routing protocols, routing distance `rt(G, π)`, routing number `rt(G)` (Eq. (7)), and the coarse bound `rt(G) ≤ 2n²`.
- `TreeBubble.lean` — Tree centroid existence (`exists_centroid_of_isTree`) and greedy `0`-`1` tree-bubbling potential (`phi_step_ineq`).
- `TreeRouting.lean` — Alon–Chung–Graham (1994) linear routing bound `rt(G) ≤ 3n` (`routingNumber_le_three_mul_card`, Eq. (8)) via tree-centroid bubbling and parallel branch induction.
- `Routing.lean` — Re-exports `RoutingBase` and `TreeRouting` and proves the bottleneck lower bound (Lemma 3).
- `Circuit.lean` — Layered `n`-qubit quantum circuits over `Cslib.Quantum`, `G`-compliance, SWAP-circuit unitary semantics, and Equation (24).
- `SwapEquiv.lean` — SWAP-tracking equivalence `SwapEquiv`, depth overhead `doh(G, C)` and `doh(G)`, Equation (26), and the `StrictSwapEquiv` counterexample on `P₄`.
- `GraphPartition.lean` — Algorithm 1 timed in `Cslib.Algorithms.Lean.TimeM ℕ` (`≤ 4n³`) and its specification (Lemma 4).
- `ClusterCompile.lean` — Single-layer compilation via low-diameter clusters and circuit zipping.
- `Characterization.lean` — Lemma 2, Theorem 5 (`doh(G) ≤ 44 * rt(G)`), Theorem 6 (`rt(G) / 2 ≤ doh(G)`), `doh(G) = Θ(rt(G))`, and a concrete non-vacuity witness.
- `PathAndGrid.lean` — Lemma 7 (`rt(P_n) = n` for `n ≥ 3`, with boundary cases `n = 1, 2`) and 2D grid routing (`≤ 2 min(m, n) + max(m, n)`).
- `Reduction.lean` — Theorem 8 (routing number reduction across graphs), Rigetti Aspen-M cycle-grid routing, and boundary witnesses on `C₄` and `P₃`.
- `BrickwallGraph.lean`, `BrickwallBlack.lean`, `Brickwall.lean` — Brick-wall / heavy-hex graph construction, black-vertex routing bound, and Theorem 9 (`rt(G) ≤ 1260 (b₁ + b₂)(n₁ + b₂ n₂)`).
- `HardnessRoutingNP.lean`, `HardnessRoutingGadget.lean`, `HardnessRoutingForward.lean`, `HardnessRouting.lean` — NP membership and polynomial-time Karp reduction from `3SAT-3` (`Cslib.Complexity.ThreeSATThree`) proving Lemma 10 for fixed `k ≥ 3` and general `k ≥ 3`.
- `HardnessDepthDefs.lean`, `HardnessDepthVerifier.lean`, `HardnessDepthNP.lean`, `Hardness.lean` — Universal Clifford+T+SWAP circuit encoding, polynomial-time NP verifier, constructive involution-layer Karp reduction from `RoutingDecision`, Theorem 11 (`depthOverheadDecision_npComplete`), and concrete YES/NO witnesses.

## Formalization Notes

During formalization against `main.tex` (`arXiv:2402.02403`), three minor boundary or definitional subtleties were identified and resolved with explicit compiling witnesses under standard Lean axioms:

1. **Path routing number boundary cases (`lem:path_rout`, `main.tex:521`)**: Lemma 7 states `rt(P_n) = n` for a path graph on `n` vertices. For `n = 1` and `n = 2`, the routing number is strictly smaller (`rt(P_1) = 0` and `rt(P_2) = 1`), while `rt(P_n) = n` holds exactly for all `n ≥ 3` (matching Alon–Chung–Graham 1994). The formalization proves the exact identity for `n ≥ 3` (`Papers.arxiv_2402_02403.routingNumber_pathGraph`), the universal upper bound `rt(P_n) ≤ n` (`Papers.arxiv_2402_02403.routingNumber_pathGraph_le`), and the two boundary values (`Papers.arxiv_2402_02403.routingNumber_pathGraph_one` and `Papers.arxiv_2402_02403.routingNumber_pathGraph_two`).
2. **Subset routing and even-length paths in the graph reduction (`thm:reduction_routing`, `main.tex:526–549`)**:
   - In the proof of Theorem 8 (`main.tex:532` vs. `main.tex:545`), routing a single permutation `π_i` realizing all edges in a matching `E'_i` does not automatically bound the routing distance of an arbitrary subset `S ⊆ E'_i`: on the 4-cycle `C₄` with `E'_1 = {(0, 2), (1, 3)}`, `rt(C₄, (0, 2)(1, 3)) ≤ 2`, whereas the single transposition `(0, 2)` requires `rt(C₄, (0, 2)) ≥ 3` (proved in `Papers.arxiv_2402_02403.c4_subset_routing_counterexample`). Accordingly, `Papers.arxiv_2402_02403.routingNumber_reduction` takes the subset-routing hypothesis `∀ S ⊆ E'_i, rt(G, prod S) ≤ k_i`, and `Papers.arxiv_2402_02403.routingNumber_reduction_of_disjoint_paths` discharges it directly from vertex-disjoint paths (matching all applications in Section 4).
   - At `main.tex:549`, swapping the two endpoints of a path of even length `L` takes `L + 1` rounds rather than `L` rounds: on `P₃` (`L = 2`), `rt(P₃, (0, 2)) = 3` (proved in `Papers.arxiv_2402_02403.p3_even_path_swap_counterexample`). The path-swap lemma `Papers.arxiv_2402_02403.routingDist_pathGraph_swap_endpoints` uses `L + 1` (with `L` for odd `L` in `Papers.arxiv_2402_02403.routingDist_pathGraph_swap_endpoints_odd`), and the downstream Rigetti Aspen-M and brick-wall bounds hold unconditionally under this sharp count.
3. **SWAP equivalence for SWAP circuits in Appendix A (`main.tex:641` vs. Eq. (26) / `eq:npc-reduction`, `main.tex:687`)**: Appendix A describes `C' ~ C` informally as inserting SWAP gates into `C` while keeping all gates of `C`, and then applies Equation (26) (`min_{C' ~ C} d(C') = rt(G, π)`) to a depth-2 SWAP circuit `C_π` realizing `π`. If `C' ~ C` is read literally as preserving every gate of `C` including its SWAP gates (`Papers.arxiv_2402_02403.LayeredCircuit.StrictSwapEquiv`), then on `P₄` the 4-cycle `π = (0, 3, 2, 1)` satisfies `rt(P₄, π) ≤ 3`, yet every `P₄`-compliant `StrictSwapEquiv` compilation of any 2-involution decomposition of `π` has depth at least `4` (proved in `Papers.arxiv_2402_02403.LayeredCircuit.strictSwapEquiv_eq21_counterexample`). Under the standard SWAP-tracking equivalence `Papers.arxiv_2402_02403.LayeredCircuit.SwapEquiv` (which tracks all non-SWAP gates under the accumulated qubit permutation and matches the total SWAP permutation), unitary equivalence (`SwapEquiv.matrix_eq`, `SwapEquiv.eval_eq`), Equation (26) (`LayeredCircuit.minCompliantDepth_swapCircuit_eq_routingDist`), Theorems 5–6, and Theorem 11 all hold seamlessly.
