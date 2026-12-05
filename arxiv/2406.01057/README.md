# Knapsack with Vertex Cover, Set Cover, and Hitting Set (`arXiv:2406.01057`)

Lean 4 (`v4.36.0`) formalization of Palash Dey, Ashlesha Hota, Sudeshna Kolay, and Sipra Singh,
*Knapsack with Vertex Cover, Set Cover, and Hitting Set*, `arXiv:2406.01057v1`
(DOI `10.1016/j.tcs.2026.116321`).

Every compiled definition, algorithm, observation, theorem, and corollary from Sections 2–5 of
`main.tex` is formalized in `namespace Papers.arxiv_2406_01057`
with zero `sorry`, zero `admit`, and zero `native_decide`, compiling solely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of `Mathlib` and `CslibFrontier`.

## Source & Attribution

- **Title**: *Knapsack with Vertex Cover, Set Cover, and Hitting Set*
- **Author(s)**: Palash Dey, Ashlesha Hota, Sudeshna Kolay, Sipra Singh
- **Copyright**: Copyright © 2026 Palash Dey, Ashlesha Hota, Sudeshna Kolay, Sipra Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.01057 (`arXiv:2406.01057v1`); DOI: https://doi.org/10.1016/j.tcs.2026.116321
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Scope |
| :--- | :--- |
| `Papers.arxiv_2406_01057` | Umbrella module re-exporting all 11 sub-modules |
| `Papers.arxiv_2406_01057.Defs` | Section 2 definitions, optimization functionals, binary/unary complexity encodings, decision languages, duality, and non-vacuity/separation witnesses |
| `Papers.arxiv_2406_01057.NPCompleteness` | Section 3 strong NP-completeness of `VCKnapsack`, `VCKBudget`, `MinimalVCKnapsack`, and NP-completeness of `MaxMinimalVertexCover` |
| `Papers.arxiv_2406_01057.NPCompletenessTreeMin` | Section 3 polynomial-time tree recognition, NP-completeness of `MinimalVCKnapsackTree`, and strong NP- / coNP-hardness of `MinVCKnapsack` |
| `Papers.arxiv_2406_01057.ApproximationCore` | Section 4 naive LP integrality gap, Knapsack-Cover LP, combined vs. separated duals, primal–dual Algorithm 1, its phase-reversed `max(2, f)` repair, and `d`-Hitting Set / Vertex Cover corollaries |
| `Papers.arxiv_2406_01057.ApproximationGreedy` | Section 4 greedy dual-fitting Set Cover and Algorithm 2 |
| `Papers.arxiv_2406_01057.ApproximationHardness` | Section 4 always-feasible `0/1`-gap hardness of approximation for Set Cover Knapsack, `d`-Hitting Set Knapsack, and Vertex Cover Knapsack with Budgeted Weight |
| `Papers.arxiv_2406_01057.MinimalApproximationHardness` | Section 4 always-feasible `0/1`-gap hardness of approximation for budgeted-weight and target-value Minimal Vertex Cover Knapsack |
| `Papers.arxiv_2406_01057.ParameterizedDP` | Section 5 shared nice-tree infrastructure, dual DP for `VCKnapsack` on bounded-treewidth graphs and trees, and join-node quadratic witness |
| `Papers.arxiv_2406_01057.ParameterizedBudgetDP` | Section 5 amortized DP for `VCKBudget` on trees |
| `Papers.arxiv_2406_01057.ParameterizedMinDP` | Section 5 dual DP for `MinVCKnapsack` on bounded-treewidth graphs |
| `Papers.arxiv_2406_01057.ParameterizedMinimalDP` | Section 5 three-state dual DP for `MinimalVCKnapsack` on bounded-treewidth graphs |

## Correspondence with `main.tex`

All declarations below reside in `namespace Papers.arxiv_2406_01057`.

### Section 2: Preliminaries

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Definition 2.1 (`main.tex:158–166`) | `IsVCKnapsackSol`, `VCKnapsackInst`, `VCKnapsack` |
| Definition 2.2 (`main.tex:168–176`) | `IsVCKBudgetSol`, `VCKBudgetInst`, `VCKBudget` |
| Definition 2.3 (`main.tex:178–186`) | `IsMinVertexCover`, `IsMinVCKSol`, `MinVCKnapsack` |
| Definition 2.4 (`main.tex:188–196`) | `IsMinimalVertexCover`, `IsMinimalVCKSol`, `MinimalVCKnapsack`, `MinimalVCKnapsackTree` |
| Definition 2.5: Treewidth (`main.tex:198–209`) | Upstream `SimpleGraph.TreeDecomposition`, `SimpleGraph.NiceTree`, `SimpleGraph.NiceTreeDecomposition` (`CslibFrontier`) |

### Section 3: Classical NP-Completeness

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Definition 3.1 (`main.tex:236–238`) | Upstream `Cslib.Complexity.VertexCover` (`CslibFrontier`) |
| Theorem 3.2 (`main.tex:242–244`) | `VCKnapsack_npComplete_unary`, `VCKnapsack_npComplete` |
| Theorem 3.3 (`main.tex:423–425`) | `VCKBudget_npComplete_unary`, `VCKBudget_npComplete` |
| Theorem 3.4 (`main.tex:706–708`) | `MaxMinimalVertexCover_npComplete`, `MinimalVCKnapsack_npComplete_unary`, `MinimalVCKnapsack_npComplete` (see Formalization Notes §4) |
| Theorem 3.5 (`main.tex:731–733`) | `MinimalVCKnapsackTree_mem_NP`, `MinimalVCKnapsackTree_npComplete` |
| Observation 3.6 (`main.tex:813–815`) | `MinVCKnapsack_npHard_unary`, `MinVCKnapsack_coNPHard_unary`, `MinVCKnapsack_mem_NP_imp_NP_eq_coNP`, `MinVCKnapsack_mem_NP_unary_imp_NP_eq_coNP` |

### Section 4: Polynomial-Time Approximation Algorithms

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Definitions 4.1, 4.2 (`main.tex:821–838`) | `IsVCKTVFeasible`, `vcktvOpt`, `IsVCKBWFeasible`, `vckbwOpt` |
| Observation 4.3: naive LP integrality gap (`main.tex:852–854`) | `vcktvLPOpt_le_vcktvOpt`, `vcktv_lp_integrality_gap` |
| Definitions 4.4, 4.5, 4.6 (`main.tex:857–869`) | `IsSetCover`, `setCoverOpt`, `IsSetCoverKTVFeasible`, `setCoverKTVOpt`, `IsSetCoverKBWFeasible`, `setCoverKBWOpt` |
| Definitions 4.7, 4.8, 4.9 (`main.tex:874–889`) | `IsHittingSet`, `IsBoundedRankFamily`, `IsHittingSetKTVFeasible`, `hittingSetKTVOpt`, `IsHittingSetKBWFeasible`, `hittingSetKBWOpt` |
| KC-LP & duals (`main.tex:902–920`) | `IsSetCoverKTVKCLPFeasible`, `IsSetCoverKTVCombinedDualFeasible`, `setCoverKTV_weak_duality`, `setCoverKTV_weak_duality_opt` (see Formalization Notes §1) |
| Algorithm 1 & Theorem 4.10 (`main.tex:922–1003`) | `pdscApprox`, `pdscApprox_cost_le`, `reversedPDSCApprox`, `reversedPDSCApprox_cost_le` (see Formalization Notes §2) |
| Corollary 4.11 (`main.tex:1007–1009`) | `hittingSetReversedPDSCApprox`, `hittingSetKTV_reversedPDSCApprox_cost_le`, `hittingSetKTV_pdscApprox_cost_le` |
| Algorithm 2 & Theorem 4.12 (`main.tex:1015–1127`) | `greedyDualFitApprox`, `greedySetCoverPhase_cost_le`, `greedyDualFitApprox_cost_le` (see Formalization Notes §3) |
| Corollary 4.13 (`main.tex:1132–1134`) | `vcktvApprox`, `vcktv_reversedPDSCApprox_cost_le` |
| Theorem 4.14 (`main.tex:1138–1140`) | `P_eq_NP_of_setCoverKBW_approx` |
| Corollary 4.15 (`main.tex:1147–1149`) | `P_eq_NP_of_hittingSetKBW_approx` |
| Corollary 4.16 (`main.tex:1153–1155`) | `P_eq_NP_of_vckbw_approx` |
| Theorem 4.17 (`main.tex:1159–1161`) | `P_eq_NP_of_minimalVCKBW_approx`, `P_eq_NP_of_minimalVCKTV_approx` |

### Section 5: Parameterized Complexity

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Theorem 5.1 (`main.tex:1172–1174`) | `vckDPSolve`, `vckDPSolve_eq_true_iff`, `vckDPOps_le`, `vck_treewidth_algorithm` (see Formalization Notes §5) |
| Corollary 5.2 (`main.tex:1219–1221`) | `joinCardPairs_le_sq`, `vckBudgetTreeDPSolve`, `vckBudgetTreeDPSolve_eq_true_iff`, `vckBudgetDPOps_le`, `vckBudget_tree_algorithm` |
| Theorem 5.3 (`main.tex:1225–1227`) | `minVCCard_spec`, `minVCKDPSolve`, `minVCKDPSolve_eq_true_iff`, `minVCK_treewidth_algorithm` |
| Theorem 5.4 (`main.tex:1231–1233`) | `minimalVCKDPSolve`, `minimalVCKDPSolve_eq_true_iff`, `minimalVCKDPOps_le`, `minimalVCK_treewidth_algorithm` (see Formalization Notes §5) |
| Corollary 5.5 (`main.tex:1326–1328`) | `vck_tree_algorithm` |

## Upstream Reuse

The formalization builds directly on canonical `Mathlib` and `CslibFrontier` carriers:

- **Graphs & Trees**: `SimpleGraph`, `SimpleGraph.IsVertexCover`, `SimpleGraph.IsTree`,
  `SimpleGraph.TreeDecomposition`, `SimpleGraph.NiceTree`, `SimpleGraph.NiceTreeDecomposition`
  (including `NiceTreeDecomposition.exists_of_treewidth_le` and treewidth-`≤ 1` tree
  decompositions from `CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.*`).
- **Complexity & Reductions**: `Cslib.Complexity.P`, `Cslib.Complexity.NP`, `Cslib.Complexity.coNP`,
  `Cslib.Complexity.NPComplete`, `Cslib.Complexity.NPHard`, `Cslib.Complexity.coNPHard`,
  `Cslib.Complexity.VertexCover`, `Cslib.Complexity.Knapsack`, `Cslib.Complexity.SAT`,
  `Cslib.Complexity.SetSystem`, `CslibFrontier.Computability.Complexity.CookLevin.Completeness`,
  and polynomial-time combinators from `CslibFrontier.Computability.Machines.Turing.MultiTape.*`.
- **Harmonic numbers**: `harmonic` (`Mathlib.NumberTheory.Harmonic.Defs`).

## Formalization Notes

During formalization of `arXiv:2406.01057v1`, five mathematical discrepancies were observed in
the compiled source (`main.tex`). In every case, the paper's
headline claims remain true (or hold with the sharp adjusted bound below), a compiling witness
under standard Lean axioms is included in the repository, and the corresponding repaired
theorem is proved in full:

1. **Separated vs. combined KC-LP dual (`main.tex:915–920`)**:
   The dual written in the paper places the knapsack-cover variables `y(A, i)` and the set-cover
   variables `z(e)` in two separate constraints, `∑_{A} y(A, i) · α_A(i) ≤ w_i` and
   `∑_{e ∈ S_i} z(e) ≤ w_i`, rather than summing them together in a single constraint. That
   separated dual violates weak duality against the KC-LP, as witnessed by
   `separatedDual_violates_weak_duality` (producing a feasible instance with dual objective `2`
   and optimal primal cost `1`). Combining both sums into the single constraint
   `∑_{A} y(A, i) · α_A(i) + ∑_{e ∈ S_i} z(e) ≤ w_i` (`IsSetCoverKTVCombinedDualFeasible`)
   restores weak duality (`setCoverKTV_weak_duality`, `setCoverKTV_weak_duality_opt`).

2. **Algorithm 1 and Theorem 4.10 (`main.tex:922–1003`)**:
   Running the knapsack-cover primal–dual phase before the set-cover primal–dual phase produces
   two dual vectors `(y, z)` that are individually feasible but may violate the combined dual
   constraint by up to a factor of `2`; consequently, the literal `pdscApprox` achieves
   `(2 + f) * OPT` (`pdscApprox_cost_le`), and does not satisfy `f * OPT` even at `f = 2`, as
   witnessed by `pdscApprox_not_freq_approx` (on a 4-set instance with `f = 2`, `OPT = 100`,
   and algorithm cost `287 > 200`). Reversing the phase order — executing the set-cover
   primal–dual phase first on residual weights `w_i - ∑_{e ∈ S_i} z(e)` before the
   knapsack-cover phase (`reversedPDSCApprox`) — maintains combined dual feasibility and yields
   the sharp bound `max 2 f * OPT` (`reversedPDSCApprox_cost_le`), recovering the `d`-factor
   approximation for `d`-Hitting Set (`d ≥ 2`, `hittingSetKTV_reversedPDSCApprox_cost_le`,
   Corollary 4.11) and the `2`-factor approximation for Vertex Cover
   (`vcktv_reversedPDSCApprox_cost_le`, Corollary 4.13).

3. **Algorithm 2 and Theorem 4.12 (`main.tex:1015–1127`)**:
   By the same separated-dual interaction, running `knapsackCoverPhase` followed by
   `greedySetCoverPhase` (`greedyDualFitApprox`) achieves `(2 + H_g) * OPT`
   (`greedyDualFitApprox_cost_le`), while the literal `max 2 H_g * OPT` bound stated in
   Theorem 4.12 does not hold in general, as witnessed by
   `greedyDualFitApprox_not_max_two_harmonic_approx` for both `g = 1` (`287 > 200`) and `g = 4`
   (`287 > (25 / 12) * 100`).

4. **Unit-weight reduction sketch for Theorem 3.4 (`main.tex:715–726`)**:
   The reduction from `MaxMinimalVertexCover` to `MinimalVCKnapsack` sketched at `main.tex:715–726`
   sets every vertex weight and value to `1` and sets `size = target = k`, which restricts
   solutions to covers of cardinality *exactly* `k` rather than *at least* `k` and can map a
   yes-instance to a no-instance. This is witnessed on the star `K_{1,3}` at `k = 2` by
   `minimalVCKnapsack_unit_reduction_counterexample` (where the three leaves form a minimal cover
   of size `3 ≥ 2`, yet the only minimal covers have sizes `1` and `3`). Setting all vertex
   weights to `0`, all values to `1`, `size = 0`, and `target = k` (`satToMinimalVCKnapsack`)
   repairs the reduction and proves strong NP-completeness (`MinimalVCKnapsack_npComplete_unary`,
   `MinimalVCKnapsack_npComplete`).

5. **Section 5 parameterized DP join complexity and Theorem 5.4 transitions (`main.tex:1172–1331`)**:
   - At a nice-tree join node, convolving two DP tables indexed by `0 .. M` (where
     `M = min s d` or `min s (∑ α)`) evaluates `(M + 1)^2` pairs in the worst case rather than
     `O(M)`, as witnessed by `join_table_all_pairs_card`, and handling `s = 0` or `d = 0`
     requires the `+ 1` offset. The formalized operation bounds record `(min s d + 1)^2`
     (Theorem 5.1, `vckDPOps_le`; Theorem 5.3; Theorem 5.4, `minimalVCKDPOps_le`; Corollary 5.5,
     `vck_tree_algorithm`) and `(n + 1)^2 · (min s (∑ α) + 1)^2` (Corollary 5.2,
     `vckBudgetDPOps_le`).
   - In Theorem 5.4 (`main.tex:1275, 1283, 1292, 1298`), tracking exact
     forgotten-vertex weights and values (`U \ T.bag`) with three bag states (`BagState`: `out`,
     `done`, `need`) resolves four transition issues in the source table recurrences: charging
     bag-vertex weights consistently only upon forgetting, demoting `done` neighbors when
     introducing a vertex outside `U`, requiring a forgotten cover vertex to be in state `done`
     (rather than `need`), and combining left/right subtrees at a join node without
     double-counting or subtracting bag-vertex contributions. This yields exact soundness and
     completeness (`minimalVCKDPSolve_eq_true_iff`) within `5^{tw + 1} ≤ 8^{tw + 1}` bag
     configurations per node (`minimalVCKDPOps_le`, `minimalVCK_treewidth_algorithm`).
