# Resource-aware scheduling of multiple quantum circuits on a hardware device

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Debasmita Bhoumik, Ritajit Majumdar, and Susmita Sur-Kolay,
*Resource-aware scheduling of multiple quantum circuits on a hardware device* (`arXiv:2407.08930v1`).

## Scope & Overview

This package formalizes all theoretical definitions, algorithms, correctness proofs, worst-case
complexity bounds, ILP/graph equivalences, NP-hardness reductions, and appendix lemmata from
`arXiv:2407.08930v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Where literal statements or pseudocode lines in the source preprint omit a necessary hypothesis,
reverse an inequality sign, or contain a pseudocode typo, this formalization proves both a
concrete compiling counterexample to the literal formulation and the corresponding sharp repaired
theorem (documented in `## Formalization Notes` below). Empirical simulation and hardware benchmark
tables in Section 5 (`main.tex:482–572`) are experimental evaluations rather than mathematical
theorems; the theoretical mirrored-circuit identity (`main.tex:477`) is formalized in
`ILPAndHardness.lean`.

## Module Structure

- [`Papers/arxiv_2407_08930/Defs.lean`](Papers/arxiv_2407_08930/Defs.lean): Hardware coupling graphs (`SimpleGraph V`),
  layout distance (`layoutDist`), `b`-overlap (`HasBOverlap`, `IsBNonOverlapping`, `HasLeBOverlap`),
  boundary qubits (`boundaryQubits`, `boundaryQubitsFinset`), `ε`-filtered layouts
  (`epsilonLayouts`), scheduling instances (`SchedulingInstance`), compatibility graphs
  (`CompatVertex`, `compatibilityGraph`), edge-weight inversion (`rawEdgeWeight`, `compatEdgeWeight`),
  valid parallel schedules (`IsValidParallelSchedule`), and ILP constraints/objective
  (`SatisfiesILPLiteral`, `SatisfiesILPPairwise`, `SatisfiesILPBigM`, `ilpObjective`).
- [`Papers/arxiv_2407_08930/Overlap.lean`](Papers/arxiv_2407_08930/Overlap.lean): Boundary-qubit overlap characterization
  (Lemma 1 / Theorem 6, Appendix A), timed Algorithm 1 (`findBoundaryM`) and Lemma 2 (Appendix B),
  and timed Algorithm 2 (`checkOverlapLeM`, `checkOverlapLtM`) and Lemma 3 (Appendix C), together
  with counterexamples and sharp repairs.
- [`Papers/arxiv_2407_08930/ILPAndHardness.lean`](Papers/arxiv_2407_08930/ILPAndHardness.lean): ILP feasibility equivalence
  with compatibility-graph cliques and objective properties (Section 3.2), disjoint-circuit
  marginalization (Section 3.2.1), mirrored-circuit identity (Section 5), and polynomial-time
  NP-hardness reductions from `Cslib.Complexity.Partition` (via Bin Packing) and
  `Cslib.Complexity.IndependentSet` (Section 3.2.2).
- [`Papers/arxiv_2407_08930/CompatGraph.lean`](Papers/arxiv_2407_08930/CompatGraph.lean): Appendix E lemmata
  (Lemma 7, Lemma 8), sparse planar ladder-graph perimeter counterexample, 4-pass timed
  Algorithm 3 (`buildCompatGraphM`, executing vertex enumeration, pairwise overlap/raw weights,
  maximum raw weight, and real-valued edge-weight inversion inside `TimeM ℕ`) and Lemma 4
  (Appendix D), plus an unconditional non-degenerate 6-qubit `2 × 3` hardware witness
  (`grid2x3_nonvacuity_witness`).
- [`Papers/arxiv_2407_08930/BFS.lean`](Papers/arxiv_2407_08930/BFS.lean): Layer-by-layer timed Breadth-First
  Search connected-component decomposition (`bfsComponentsM`) inside `TimeM ℕ` running in
  `≤ 2|V| + 2|E|` ticks, with component partition (`bfsComponentsM_spec`) and component edge-count
  (`bfsComponent_edges_length`) guarantees.
- [`Papers/arxiv_2407_08930/MaximalClique.lean`](Papers/arxiv_2407_08930/MaximalClique.lean): Counterexamples to literal
  Algorithm 4 pseudocode and repaired timed greedy maximal-clique selection (`selectionProcessM`)
  executing `bfsComponentsM`, `Cslib.Algorithms.Lean.TimeM.mergeSort`, `greedyCliqueScanWithEdgesM`,
  and `sumEdgeWeightsM` over `selected_edges` inside `TimeM ℕ` (Algorithm 4, Lemma 5, Appendix F),
  plus an unconditional 5-vertex 2-component non-vacuity witness
  (`selectionProcessM_nonvacuity_witness`).

## Upstream Libraries Reused

- **Mathlib**: `SimpleGraph`, `SimpleGraph.edist`, `SimpleGraph.IsClique`, `Maximal`,
  `SimpleGraph.ConnectedComponent`, `SimpleGraph.IsTree`, `Matrix.unitaryGroup`, `Real.log`,
  `Nat.clog`.
- **CSLib**: `Cslib.Algorithms.Lean.TimeM` (`TimeM`),
  `Cslib.Algorithms.Lean.MergeSort.MergeSort` (`TimeM.mergeSort`, `TimeM.mergeSort_perm`,
  `TimeM.mergeSort_time`, `TimeM.mergeSort_same_length`).
- **cslib-frontier**: `CslibFrontier.Algorithms.Lean.BinPacking.Basic` (`BinPacking.IsPacking`),
  `CslibFrontier.Computability.PCP.Approximation.BinPacking` (`BinPacking.encBinPacking`),
  `CslibFrontier.Computability.Complexity.Problems.Partition` (`Partition`, `Partition_npHard`),
  `CslibFrontier.Computability.Complexity.Problems.IndependentSet` (`IndependentSet`,
  `IndependentSet_npHard`, `Graph.distinctVertices`, `Graph.computableInPolyTime_distinctVertices`),
  `CslibFrontier.Computability.Complexity.Reduction` (`PolyTimeReducible`, `NPHard`).

## Main Results Mapping

All declarations live in `namespace Papers.arxiv_2407_08930`.

| Source item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Sec. 3 (`136, 143, 218`) | `layoutDist`, `HasBOverlap`, `IsBNonOverlapping`, `HasLeBOverlap`, `boundaryQubits`, `epsilonLayouts`, `optimal_mem_epsilonLayouts` | Overlap distance, boundary qubits, and `ε`-filtered layouts |
| Lemma 1 / Theorem 6 (Appendix A, `145–148, 590–597`) | `layoutDist_eq_boundaryQubits_of_disjoint`, `hasBOverlap_iff_boundaryQubits_of_disjoint`, `hasBOverlap_iff_disjoint_or_boundary`, `thm_overlap_counterexample_nonDisjoint` | Counterexample without disjointness; exact boundary reduction for disjoint layouts and full characterization with `¬Disjoint` pre-check |
| Alg. 1 & Lemma 2 (`156–178, 599–603`) | `findBoundaryM`, `findBoundaryM_ret_set`, `findBoundaryM_ret_toFinset`, `findBoundaryM_time_le`, `alg1_literal_returns_outer_boundary_counterexample`, `planar_starGraph_unbounded_degree_counterexample` | Literal `q'` and planar-degree counterexamples; repaired `findBoundaryM` correctness and `(Δ + 1) · |l|` complexity under max degree `≤ Δ` |
| Alg. 2 & Lemma 3 (`182–213, 605–611`) | `checkOverlapLeM`, `checkOverlapLeM_ret_iff`, `checkOverlapLeM_time_le`, `checkOverlapLtM`, `checkOverlapLtM_ret_iff`, `checkOverlapLtM_time_le`, `alg2_lt_vs_le_counterexample` | `< b` vs. `≤ b` distinction; correctness and `O(max(n₁, n₂) + k₁ · k₂)` complexity for both variants |
| Sec. 3.2 ILP (Eqs. (1)–(4), `253–294`) | `SatisfiesILPPairwise`, `SatisfiesILPBigM`, `satisfiesILPPairwise_iff_satisfiesILPBigM`, `isClique_scheduleOfILP`, `satisfiesILPPairwise_ilpOfSchedule`, `ilpObjective_le_zero`, `ilpObjective_neg_of_strict`, `ilp_constraint2_literal_counterexample`, `ilpObjective_trades_off_cardinality_vs_noise` | Literal Eq. (3) counterexample; pairwise/big-M equivalence with compatibility cliques; objective sign and cardinality-vs-noise tradeoff |
| Sec. 3.2.1 (`298–301`) | `prodBitstringDist`, `marginalDist`, `marginalDist_prodBitstringDist` | Exact recovery of each circuit's distribution by marginalizing out disjoint concurrent circuits |
| Sec. 3.2.2 (`303–307`) | `BinPackingDecision_npHard`, `polyTimeReducible_BinPackingDecision_NoiseAwareIDS`, `NoiseAwareIDS_npHard`, `exists_hardwareBatchSchedule_iff_binPacking`, `HardwareSingleBatch_npHard` | Formal polynomial-time NP-hardness reductions via Bin Packing and Independent Set, plus exact `m`-qubit hardware batching equivalence |
| Alg. 3 & Lemma 4 (`318–354, 613–632`) | `compatibilityGraph`, `compatEdgeWeight`, `buildCompatGraphM`, `buildCompatGraphM_verts_mem_iff`, `buildCompatGraphM_ret_mem_iff`, `buildCompatGraphM_time_le`, `buildCompatGraphM_time_le_linear_of_perimeter`, `alg3_boundary_product_not_linear_counterexample`, `grid2x3_nonvacuity_witness` | Exact 4-pass weighted compatibility-graph construction inside `TimeM ℕ`, sparse planar ladder counterexample, general `O((N·M)² · (n + kMax²))` bound, sharp `O((N·M)² · n)` bound under `kMax² ≤ c · n`, and `2 × 3` witness |
| Appendix E Lemma 7 (`636–649`) | `sum_mul_log_le_sum_mul_log_sum`, `sum_mul_clog_le_sum_mul_clog_sum` | `∑ M_g log M_g ≤ (∑ M_g) log (∑ M_g)` in both `ℝ` and `Nat.clog 2` |
| Appendix E Lemma 8 (`651–663`) | `lemma_b_literal_counterexample`, `sum_mul_le_mul_sum_real`, `sum_mul_le_mul_sum_nat` | Counterexample to reversed literal inequality and repaired `∑ M_g · N_g ≤ (∑ M_g) · (∑ N_g)` |
| Alg. 4 & Lemma 5 (`378–462, 665–675`) | `bfsComponentsM`, `bfsComponentsM_spec`, `bfsComponentsM_time_le`, `greedyCliqueComponentM`, `sumEdgeWeightsM`, `selectionProcessM`, `selectionProcessM_isMaximalClique`, `compatibilityGraph_selectionProcessM_isMaximalSchedule`, `selectionProcessM_time_le`, `selectionProcessM_time_le_of_edges_pos`, `selectionProcessM_time_le_real_log`, `alg4_literal_triangle_not_maximal`, `alg4_literal_zero_weight_empty`, `alg4_edgeless_time_counterexample`, `selectionProcessM_nonvacuity_witness` | Counterexamples to literal pseudocode; genuine timed BFS + greedy selection + edge-weight summation producing a maximal clique/schedule in `O(|V|·|E| + |E| log |E|)` (for `|E| ≥ 1`) with 5-vertex witness |
| Sec. 5 mirrored circuit (`477`) | `mirrored_unitary_apply` | Appending `U†` to `U` yields the identity action `(U† · U) ψ = ψ` |

## Formalization Notes

The following clarifications document places where the literal wording or pseudocode in
`arXiv:2407.08930v1` requires a mild side condition or correction; in every case the formalization
proves both a compiling counterexample to the literal formulation and the repaired theorem under
standard Lean axioms:

1. **Disjointness hypothesis in Lemma 1 / Theorem 6 (Appendix A, `main.tex:145–148, 590–597`, `arXiv:2407.08930v1`)**:
   The literal statement claims that the overlap between two layouts `l₁` and `l₂` is determined by
   the distance between their boundary qubits alone, without assuming `Disjoint l₁ l₂`. On the
   4-qubit path graph `P₄`, `l₁ = {0, 1, 2}` and `l₂ = {1, 2, 3}` share qubits `1` and `2`
   (`layoutDist = 0`), whereas their boundary-qubit sets `{2}` and `{1}` have `layoutDist = 1`
   (`Papers.arxiv_2407_08930.thm_overlap_counterexample_nonDisjoint`). For any disjoint layouts
   `l₁` and `l₂`, the exact boundary reduction holds
   (`Papers.arxiv_2407_08930.layoutDist_eq_boundaryQubits_of_disjoint`), and combined with the
   `0`-overlap disjointness check performed in Algorithm 2 (`main.tex:189`), it yields a complete
   characterization for arbitrary layouts
   (`Papers.arxiv_2407_08930.hasBOverlap_iff_disjoint_or_boundary`).
2. **Algorithm 1 pseudocode line 6 and planar-degree argument in Lemma 2 (`main.tex:167, 602`, `arXiv:2407.08930v1`)**:
   Line 6 of Algorithm 1 (`main.tex:167`) literally writes `Add q' to boundary` for an external
   neighbor `q' ∉ L_i` rather than adding `q ∈ L_i`, which collects the exterior neighborhood
   instead of the layout's boundary qubits (`Papers.arxiv_2407_08930.alg1_literal_returns_outer_boundary_counterexample`
   on `P₃`). In addition, Appendix B (`main.tex:602`) argues that planarity of the coupling graph
   implies bounded vertex degree; however, the star graphs `K_{1,m}` are trees (hence planar) while
   the center qubit has unbounded degree `m`
   (`Papers.arxiv_2407_08930.planar_starGraph_unbounded_degree_counterexample`). The repaired
   algorithm `Papers.arxiv_2407_08930.findBoundaryM` adds `q ∈ L_i` once an outside neighbor is
   found, recovers `boundaryQubits` exactly (`Papers.arxiv_2407_08930.findBoundaryM_ret_set`), and
   runs in `≤ (Δ + 1) · |l|` steps on any hardware graph of maximum degree at most `Δ`
   (`Papers.arxiv_2407_08930.findBoundaryM_time_le`).
3. **Strict (`< b`) vs. non-strict (`≤ b`) buffer threshold in Algorithm 2 (`main.tex:136, 199, 513`, `arXiv:2407.08930v1`)**:
   Section 3 (`main.tex:136`) defines `b`-overlap via strict inequality `d(q_a, q_b) < b`, whereas
   Algorithm 2 (`main.tex:199`) checks `d ≤ b` (which matches Section 5.2, `main.tex:513`, where
   `b = 1` means a 1-qubit gap, i.e., `d ≥ 2`, equivalent to `(b + 1)`-overlap under `<`). These
   two conventions differ on adjacent disjoint layouts (`Papers.arxiv_2407_08930.alg2_lt_vs_le_counterexample`
   on `P₃`). Both `checkOverlapLeM` and `checkOverlapLtM` are formalized with exact correctness and
   `O(max(n₁, n₂) + k₁ · k₂)` complexity (`Papers.arxiv_2407_08930.checkOverlapLeM_ret_iff`,
   `Papers.arxiv_2407_08930.checkOverlapLtM_ret_iff`,
   `Papers.arxiv_2407_08930.checkOverlapLeM_time_le`,
   `Papers.arxiv_2407_08930.checkOverlapLtM_time_le`). (Appendix C, `main.tex:608`, also contains
   a minor wording slip writing "`0`-overlapping" where the algorithm enters the branch for
   `0`-non-overlapping layouts.)
4. **ILP overlap constraint (Eq. (3), `main.tex:269–273`) and objective tradeoff (Eq. (4), `main.tex:294`, `arXiv:2407.08930v1`)**:
   Writing `x_{ij} + ∑_{k ≠ i} ∑_{l: j ∩_b l ≠ ∅} x_{kl} ≤ 1` for every `(i, j)` imposes
   `∑_{k ≠ i} ∑_{l: j ∩_b l ≠ ∅} x_{kl} ≤ 1` even when `x_{ij} = 0`, which rejects valid parallel
   schedules whenever an unused layout `j` overlaps two mutually compatible scheduled layouts
   (`Papers.arxiv_2407_08930.ilp_constraint2_literal_counterexample` on `P₃`; note also that
   `main.tex:273` writes `|C|` constraints where the `(i, j)`-indexed inequality has `|C| · |L|`
   constraints). Replacing Eq. (3) with pairwise non-overlap `x_{ij} + x_{kl} ≤ 1`
   (`SatisfiesILPPairwise`) or its equivalent big-M linearization `|C| · x_{ij} + ilpOverlapSum ≤ |C|`
   (`SatisfiesILPBigM`) restores an exact correspondence with cliques of `compatibilityGraph`
   (`Papers.arxiv_2407_08930.satisfiesILPPairwise_iff_satisfiesILPBigM`,
   `Papers.arxiv_2407_08930.isClique_scheduleOfILP`,
   `Papers.arxiv_2407_08930.satisfiesILPPairwise_ilpOfSchedule`). Furthermore, while
   `main.tex:294` informally describes the ILP solution as yielding the largest subset of circuits,
   the weighted objective Eq. (4) balances fidelity against cardinality, so a single low-noise
   circuit can strictly beat two noisier circuits
   (`Papers.arxiv_2407_08930.ilpObjective_trades_off_cardinality_vs_noise`).
5. **Boundary-product term in Algorithm 3 / Lemma 4 (`main.tex:351–354, 616–622`, `arXiv:2407.08930v1`)**:
   Appendix D (`main.tex:616–622`) assumes that the Algorithm 2 runtime `max(|l_i|, |l_j|) + k_i · k_j`
   is dominated by the maximum layout size `n`. On the sparse planar degree-`≤ 3` `2 × n` ladder
   graph (`ladderGraph n`), the disjoint top and bottom row layouts of size `n` have `k₁ = k₂ = n`
   boundary qubits, so `k₁ · k₂ = n²` is not `O(n)`
   (`Papers.arxiv_2407_08930.alg3_boundary_product_not_linear_counterexample`). The 4-pass timed
   implementation `Papers.arxiv_2407_08930.buildCompatGraphM` executes vertex generation, pairwise
   overlap checks with raw weights, maximum raw-weight scan, and real-valued edge-weight inversion
   `max_weight - w₀(e)` inside `TimeM ℕ`; its general worst-case bound is
   `N + N · M + (N · M)² · ((2 · Δ + 3) · n + kMax² + 3) = O((N·M)² · (n + kMax²))`
   (`Papers.arxiv_2407_08930.buildCompatGraphM_time_le`), and the paper's `O((N·M)² · n)` bound
   holds sharply (`≤ (2 · Δ + c + 8) · (N · M)² · n`) whenever `1 ≤ N · M`, `1 ≤ n`, and
   layout perimeters satisfy `kMax² ≤ c · n` (for instance, compact 2D regions with `k = O(√n)`)
   (`Papers.arxiv_2407_08930.buildCompatGraphM_time_le_linear_of_perimeter`).
6. **Reversed inequality in Appendix E Lemma 8 (`main.tex:651–663`, `arXiv:2407.08930v1`)**:
   The printed statement and final display line write `N · M ≤ ∑_g N_g · M_g` instead of
   `∑_g N_g · M_g ≤ N · M`, which fails already for `M₁ = M₂ = N₁ = N₂ = 1` (`4 ≰ 2`,
   `Papers.arxiv_2407_08930.lemma_b_literal_counterexample`). The corrected direction
   `∑_g M_g · N_g ≤ (∑_g M_g) · (∑_g N_g)` — which is the direction actually applied in Appendix F
   (`main.tex:670`) — is proved in both `ℝ` and `ℕ`
   (`Papers.arxiv_2407_08930.sum_mul_le_mul_sum_real`,
   `Papers.arxiv_2407_08930.sum_mul_le_mul_sum_nat`).
7. **Algorithm 4 branch conditions, zero-weight selection, and edgeless graphs (Lemma 5, `main.tex:390, 419, 432, 449, 461, 668–674`, `arXiv:2407.08930v1`)**:
   Three literal details in Algorithm 4 fail on valid compatibility graphs:
   - Lines 419 and 432 test `l_u ∈ selected_layouts` / `l_v ∈ selected_layouts` when adding a new
     vertex `u` or `v`, which fails to extend a selected edge `(0, 1)` to the third vertex `2` in a
     triangle `K₃` (`Papers.arxiv_2407_08930.alg4_literal_triangle_not_maximal`).
   - Initializing `max_clique_weight = 0` (`main.tex:390`) and testing strict `weight > max_clique_weight`
     (`main.tex:449`) returns `∅` on a single-edge Algorithm 3 graph whose inverted weight is
     `max_weight - w₀(e) = 0` (`Papers.arxiv_2407_08930.alg4_literal_zero_weight_empty`).
   - On an edgeless graph with `|V| ≥ 1` and `|E| = 0`, edge iteration leaves `∅` instead of a
     singleton `{v}`, and the asymptotic expression `|V| · |E| + |E| log |E|` vanishes while BFS
     requires `|V|` steps (`Papers.arxiv_2407_08930.alg4_edgeless_time_counterexample`).

   The repaired algorithm `Papers.arxiv_2407_08930.selectionProcessM` executes layer-by-layer BFS
   (`bfsComponentsM` in `BFS.lean`, `≤ 2|V| + 2|E|`), sorts component edges via
   `Cslib.Algorithms.Lean.TimeM.mergeSort`, branches on vertex membership (`u ∈ S` vs. `v ∈ S`),
   seeds isolated components with a single vertex, sums `selected_edges` weights via
   `sumEdgeWeightsM`, and selects the heaviest component clique via `Option`. It always returns a
   genuine `Maximal G.IsClique` (`Papers.arxiv_2407_08930.selectionProcessM_isMaximalClique`,
   `Papers.arxiv_2407_08930.compatibilityGraph_selectionProcessM_isMaximalSchedule`) in time
   `≤ 4|V| + 4|E| + 4|V|·|E| + |E|·⌈log₂ |E|⌉` (`Papers.arxiv_2407_08930.selectionProcessM_time_le`),
   which simplifies to `O(|V|·|E| + |E| log |E|)` whenever `1 ≤ |E|`
   (`Papers.arxiv_2407_08930.selectionProcessM_time_le_of_edges_pos`,
   `Papers.arxiv_2407_08930.selectionProcessM_time_le_real_log`).

## Source & Attribution

- **Title**: *Resource-aware scheduling of multiple quantum circuits on a hardware device*
- **Author(s)**: Debasmita Bhoumik, Ritajit Majumdar, Susmita Sur-Kolay
- **Copyright**: Copyright © 2024 Debasmita Bhoumik, Ritajit Majumdar, Susmita Sur-Kolay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.08930 (`arXiv:2407.08930v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
