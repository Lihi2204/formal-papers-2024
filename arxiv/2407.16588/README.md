# A Faster Branching Algorithm for the Maximum $k$-Defective Clique Problem

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chunyu Luo, Yi Zhou, Zhengren Wang, and Mingyu Xiao,
*A Faster Branching Algorithm for the Maximum $k$-Defective Clique Problem* (`arXiv:2407.16588`).
All definitions, algorithms, correctness proofs, worst-case complexity bounds, upper-bounding
rules, dominance relations, and repair witnesses are proved unconditionally under standard Lean
axioms with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *A Faster Branching Algorithm for the Maximum $k$-Defective Clique Problem*
- **Author(s)**: Chunyu Luo, Yi Zhou, Zhengren Wang, Mingyu Xiao
- **Copyright**: Copyright © 2024 Chunyu Luo, Yi Zhou, Zhengren Wang, Mingyu Xiao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.16588 (`arXiv:2407.16588v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

Every mathematical definition, lemma, algorithm, theorem, and bounding rule compiled in `main.tex`
(together with the prior-work `Sorting` bound comparison of Section 4.3) is formalized in
`namespace Papers.arxiv_2407_16588`:

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Definition 1 (`main.tex:283-286, 298-300`): $k$-defective clique, maximum $k$-defective clique | `IsKDefectiveClique`, `IsNontrivialMaxKDefectiveClique`, `HasNontrivialKDefectiveClique` |
| Lemma 1 (`main.tex:289-295`): Two-hop distance property & sharpness | `twoHop_property`, `twoHop_sharpness` |
| Definition 2 (`main.tex:309-319`): $k$-defective set, $|D| \le 2k$, unique partition $Q = D(Q) \sqcup C(Q)$ | `IsKDefectiveSet`, `IsKDefectiveSet.card_le_two_mul`, `maximalKDefectiveSet`, `maximalKDefectiveSet_unique_maximal`, `partition_kDefectiveClique`, `union_kDefectiveSet_clique` |
| Definition 3 (`main.tex:347-351`): Feasible solution & $\omega_k(I)$ | `IsFeasibleSolution`, `omegaK`, `omegaK_eq_sup_kDefectiveSet` |
| Algorithm 1 (`alg: branch_framework`, `main.tex:378-410`): `Branching` | `MaxCliqueSubroutine`, `bruteForceMaxClique`, `branchingAux`, `branchingLiteral`, `branching`, `branching_correct`, `branchingPolyTimed`, `branchingPolyTimed_spec`, `branchingPolyTimed_time_le` |
| Lemma 2 (`lemma:kdsEnum`, `main.tex:432-435`): Exactness & $O^*(|R|^{2k}\gamma_c^{|CN(P)|})$ complexity of Algorithm 1 | `branchingAux_time_le`, `branching_lemma` |
| Lemma 3 (`main.tex:461-464`): Decomposition into $n$ pairs $(I'_i, I''_i)$ ($P = \{v_i\}$ and $P = \emptyset$) | `IsForwardDegeneracyOrdering`, `isForwardDegeneracyOrdering_iff_isDegeneracyOrdering`, `exists_forwardDegeneracyOrdering_degeneracy`, `decomposition_lemma` |
| Algorithm 2 (`alg: 2hop_branch_framework`, `main.tex:484-505`) & Theorem 1 (`main.tex:509-516`): `DnBk` and $O^*(\gamma_c^{d(G)})$ worst-case time | `dnbk`, `dnbkLiteral`, `dnbkWithOrdering_correct`, `dnbkWithOrdering_time_le`, `dnbk_theorem`, `dnbkLiteral_correct_and_time`, `dnbk_nonvacuity_witness`, `greedyDegeneracyOrderingTimed`, `greedyDegeneracyOrderingTimed_spec`, `dnbkPolyTimed`, `dnbkPolyTimed_theorem` |
| Bounding Rule 1 (`bounding_packing`, `main.tex:565-568`): Packing Bound | `packingCount`, `packingBound`, `packingBoundResidual`, `omegaK_le_packingBoundResidual`, `omegaK_le_packingBound` |
| Bounding Rule 2 (`bounding_coloring`, `main.tex:572-575`): Coloring Bound | `IndepPartition`, `IndepPartition.ofColoring`, `coloringCap`, `le_coloringCap_iff_choose_two_le`, `omegaK_le_coloringBound_of_cover`, `omegaK_le_coloringBound` |
| Definition 4 (`main.tex:589-591`) & Conflict Rules 1–5 (`main.tex:594-600`) | `IsConflict`, `conflictRule1`–`conflictRule5`, `combinedConflictRule`, `conflictRule1_sound`–`conflictRule5_sound`, `combinedConflictRule_sound` |
| Bounding Rule 3 (`bounding_pack_color_exclusive`, `main.tex:611-624`): `OPT` | `IsOptFeasible`, `optBound`, `optBound_valid_of_lt`, `omegaK_le_max_optBound`, `optBound_pruning_sound` |
| `DPBound` (`subsec:packcolor`, `main.tex:642-656`): exact relaxed `OPT` & $O(\chi \cdot r(P)^2)$ bottom-up DP | `dpTableT`, `dpRecurrence`, `dpBottomUpTimed`, `dpBottomUpTimed_correct`, `dpBottomUpTimed_time_le`, `dpStep1Timed`, `dpBoundTimed`, `dpBoundTimed_correct`, `dpBoundTimed_time_le`, `dpBound`, `dpBound_eq_relaxedOpt`, `omegaK_le_dpBound` |
| Algorithm 3 (`alg:algub2`, `main.tex:681-726`): `PackColorConf` | `greedyConflictScan`, `greedyConflictPartition`, `greedyConflictReps`, `packColorConfT`, `packColorConfBound`, `optBound_le_packColorConfBound`, `packColorConfBound_valid_of_lt`, `packColorConfBound_pruning_sound` |
| Section 4.3 (`subsec_discuss_bound`, `main.tex:739-755`): Bound Dominance Hierarchy & `Sorting` Bound | `sortingWeight`, `sortingCount`, `sortingBound`, `dpBound_eq_sortingBound`, `omegaK_le_sortingBound`, `packColorConfBound_le_dpBound`, `packColorConfBound_le_sortingBound`, `dpBound_le_coloringBound`, `dpBound_le_packingBoundResidual`, `dpBound_le_packingBound`, `sortingBound_le_coloringBound`, `sortingBound_le_packingBoundResidual`, `sortingBound_le_packingBound`, `dominance_chain`, `dominance_chain_sorting`, `packColorConfBound_strictly_tighter_witness`, `sortingBound_nonvacuity_witness`, `packing_coloring_incomparable` |

## Formalization Notes

Three minor technical discrepancies in `main.tex` (`arXiv:2407.16588`)
were identified during formalization. Each is repairable with a small sharp adjustment; in every
case we formalize both the literal source formulation (with a concrete compiling counterexample
proved under standard Lean axioms) and the repaired theorem:

1. **Algorithm 1 base case at $r(P) = 0$ (`alg: branch_framework`, `main.tex:390`, and Lemma 2, `main.tex:432-435`).**
   When $r(P) = 0$ and $R \neq \emptyset$, line 390 of Algorithm 1 immediately computes
   $\mathrm{MC}(G[CN(P)]) \cup P$ without checking that every vertex of $P$ has a non-neighbor
   *within $P$* (line 386 only tests whether a vertex of $P$ is adjacent to all of $P \cup R$).
   If a vertex $u \in P$ is adjacent to all of $P \setminus \{u\}$ while having a non-neighbor in
   $R$, then $P$ is not a $k$-defective set, so $\mathrm{MC}(G[CN(P)]) \cup P$ can be a
   $k$-defective clique whose maximal $k$-defective set is strictly smaller than $P$ and hence not
   a feasible solution of $I = (G, P, R)$.
   - **Witness**: `Papers.arxiv_2407_16588.literal_branching_counterexample` constructs a 7-vertex
     graph with $k = 4$, $P_0 = \{0, 1, 2\}$, $R_0 = \{3, 4, 5\}$ (with a unique maximum-weight
     branching vertex at every step) where $\omega_4(I) = 5$ yet `branchingLiteral` returns a set
     of size at least $6$.
   - **Sharp repair**: Checking `IsKDefectiveSet G k P` in the $r(P) = 0$ base case restores
     exactness for every instance $I = (G, P, R)$ (`branching_correct` and `branching_lemma`) with
     the same $O^*(|R|^{2k}\gamma_c^{|CN(P)|})$ complexity. Moreover, because every leaf candidate
     returned by literal Algorithm 1 on both $I'_i$ ($P = \{v_i\}$) and $I''_i$ ($P = \emptyset$) is
     still a valid $k$-defective clique of $G$ (`branchingAux_sound`, lifted via
     `isKDefectiveClique_induce_iff`), while completeness (`branchingAux_complete`) together with
     Lemma 3 (`decomposition_lemma`) ensures the maximum over all $2n$ sub-instances is at least
     $\omega_k(G, \emptyset, V)$, `dnbkLiteral_correct_and_time` proves that global `DnBk` remains
     exact and achieves the Theorem 1 $O^*(\gamma_c^{d(G)})$ bound even when paired with literal
     Algorithm 1.

2. **Bounding Rule 3 (`bounding_pack_color_exclusive`, `main.tex:611-624`) and Algorithm 3 (`PackColorConf`, `main.tex:686`) when $lb = \omega_k(I)$.**
   Definition 4 (`main.tex:589-591`) defines conflict vertices as pairs that cannot coexist in any
   feasible solution of size *strictly larger* than $lb$, and Conflict Rules 4–5 enforce this
   strict-improvement inequality ($\le lb$). Consequently, when $lb = \omega_k(I)$, two vertices of
   an optimal solution of size $\omega_k(I)$ may legitimately be marked conflicting, causing
   $\mathrm{OPT} < \omega_k(I)$.
   - **Witness**: `Papers.arxiv_2407_16588.literal_optBound_counterexample` constructs the
     connected 5-vertex graph $K_5 - \{0, 1\} - \{2, 3\}$ with $k = 2$, $P = \{2, 3\}$,
     $R = \{0, 1, 4\}$, $lb = 5$, and independent partition $\Pi_0 = \{0, 1\}, \Pi_1 = \{4\}$,
     where $\omega_2(I) = 5$ (non-trivial, $\ge k + 2$) while Conflict Rule 5 marks $\{0, 1\}$ as
     conflicting and gives `optBound = 4 < 5`.
   - **Sharp repair**: Bounding Rule 3 and Algorithm 3 hold whenever $lb < \omega_k(I)$
     (`optBound_valid_of_lt`, `packColorConfBound_valid_of_lt`), equivalently
     $\omega_k(I) \le \max(\mathrm{OPT}, lb) \le \max(\mathrm{PackColorConf}, lb)$, which is
     precisely what branch-and-bound pruning requires (`optBound_pruning_sound`,
     `packColorConfBound_pruning_sound`: $\mathrm{UB} \le lb \implies \omega_k(I) \le lb$).

3. **`DPBound` recurrence index (`main.tex:648`).**
   Step 2 of `DPBound` prints $f(i, r) = \max_{r' \in \{0, \dots, r\}} (f(i - 1, r') + t(i - 1, r - r'))$,
   indexing $t$ at $i - 1$ rather than $i$ and thus omitting color class $\Pi_i$.
   - **Witness**: `Papers.arxiv_2407_16588.literal_dpBound_counterexample` constructs a connected
     4-vertex star graph with $k = 1$, $P = \{0, 3\}$, $R = \{1, 2\}$, and
     $\Pi_0 = \{1\}, \Pi_1 = \{2\}$, where $\omega_1(I) = 3 = k + 2$ (non-trivial) and the
     repaired `dpBound = 3`, whereas `dpBoundLiteral = 2 < 3`.
   - **Sharp repair**: Using $t(i, r - r')$ in `dpRecurrence` makes `dpBound` equal to the
     conflict-free relaxation of `OPT` (`dpBound_eq_relaxedOpt`) and unconditionally upper-bound
     $\omega_k(I)$ (`omegaK_le_dpBound`).

*Clarification on Definition 2 (`main.tex:317`)*: The prose remark in `main.tex:317` briefly
describes the maximal $k$-defective set $D(Q)$ via single-vertex extensions; uniqueness of $D(Q)$
and the canonical partition $Q = D(Q) \sqcup C(Q)$ require inclusion-maximality over all
$k$-defective subsets of $Q$ (illustrated by `singleVertexMaximal_not_unique_witness`, where
`maximalKDefectiveSet` is defined via the canonical non-universal vertex set
$\{u \in Q \mid \exists v \in Q,\, v \ne u \wedge \neg G.\mathrm{Adj}\ u\ v\}$ and proved
uniquely inclusion-maximal in `maximalKDefectiveSet_unique_maximal`).

*Note on prior-work bounds and initial heuristic (`main.tex:479, 579, 743-746`)*: The prior-work
`Sorting` bound (`chang2023efficient`) is formalized as `sortingBound` and proved equal to
`dpBound` (`dpBound_eq_sortingBound`, `dominance_chain_sorting`). The external `Club` bound
(`jin2024kd`) and the linear-time initial heuristic (`chang2023efficient`, `main.tex:479, 492`)
are only cited in `main.tex`, with their definitions deferred to a separate supplementary appendix
not included in `main.tex`.

*Note on cost model (`main.tex:432-435, 471, 509-516, 654-656`)*: `branchingAux`, `dnbk`, and
`dpBottomUpTimed` track recursive search-tree nodes, maximum-clique oracle calls, and bottom-up DP
table transitions via `TimeM`. In addition, `branchingPolyTimed` explicitly charges polynomial
$O((|V|+1)^2)$ per-node overhead, `greedyDegeneracyOrderingTimed` and `dnbkPolyTimed`
(`dnbkPolyTimed_theorem`) constructively compute a forward degeneracy ordering in polynomial
time ($O(|V|^3)$, absorbed into $O^*(\gamma_c^{d(G)})$ alongside subproblem construction and
per-node branching work), and `dpBoundTimed` (`dpBoundTimed_time_le`) explicitly times Step 1's
$O(|V \setminus P|)$ counting-sort and two-pointer table construction together with Step 2's
$O(\chi \cdot r(P)^2)$ bottom-up DP (`main.tex:654-656`).

## Module Layout & Upstream Reuse

- `Papers/arxiv_2407_16588/Defs.lean`: Core definitions, Lemma 1, and canonical $k$-defective set decomposition.
- `Papers/arxiv_2407_16588/Branching.lean`: Algorithm 1 (`Branching`), Lemma 2, polynomial-per-node cost model (`branchingPolyTimed`), and literal base-case witness.
- `Papers/arxiv_2407_16588/Decomposition.lean`: Degeneracy bridge, Lemma 3, Algorithm 2 (`DnBk`), constructive degeneracy-ordering and polynomial-overhead `dnbkPolyTimed`, and Theorem 1.
- `Papers/arxiv_2407_16588/UpperBounds.lean`: Packing Bound, Coloring Bound, Conflict Rules 1–5, and Bounding Rule 3 (`OPT`).
- `Papers/arxiv_2407_16588/DPBound.lean`: `DPBound`, Step 1 linear-time counting-sort/two-pointer preprocessing + step-counted bottom-up DP (`dpBoundTimed`), and literal recurrence witness.
- `Papers/arxiv_2407_16588/PackColorConf.lean`: Algorithm 3 (`PackColorConf`), `Sorting` bound equivalence, dominance hierarchy, and separation witnesses.

Upstream libraries reused directly:
- `PaperLib.Combinatorics.SimpleGraph.Degeneracy` (`SimpleGraph.degeneracy`,
  `SimpleGraph.IsDegeneracyOrdering`, `SimpleGraph.isDegenerate_degeneracy_of_finite`) for graph
  degeneracy and degeneracy orderings in `Decomposition.lean`.
- `Cslib.Algorithms.Lean.TimeM` (`TimeM`) for explicit running-time accounting in Algorithm 1,
  Algorithm 2 (`DnBk`), and bottom-up `DPBound`.
- `Mathlib.Combinatorics.SimpleGraph.{Clique,Finite,Metric,DegreeSum,Coloring.Vertex}`,
  `Mathlib.Data.Multiset.Sort`, `Mathlib.Analysis.Real.Sqrt`, and `Mathlib.Data.Nat.Sqrt`.
