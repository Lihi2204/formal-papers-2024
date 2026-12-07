# Finding maximum matchings in RDV graphs efficiently

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Therese Biedl and Prashant Gokhale, *"Finding maximum matchings in RDV
graphs efficiently"* (`arXiv:2406.03632`).

Every compiled definition, algorithm, theorem, observation, lemma, counterexample, and graph-class
separation claim in `main.tex` (up to `\end{document}`, excluding
`\iffalse...\fi` blocks) is formalized and proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Finding maximum matchings in RDV graphs efficiently*
- **Author(s)**: Therese Biedl, Prashant Gokhale
- **Copyright**: Copyright © 2024 Therese Biedl, Prashant Gokhale (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.03632 (`arXiv:2406.03632v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2406_03632.lean` — Root entry point re-exporting all 12 submodules.
- `Papers/arxiv_2406_03632/Defs.lean` — Algorithms 1 and 2 (`greedyMatching`,
  `delayedGreedyMatching`, and their exact equivalence), Definitions 1–3 (`CliqueTreeRep`,
  `RootedCliqueTreeRep`, `IsBottomUpOrder`, `RDVRep`, `IsRDVGraph`), and Section 4 `Δ`-leaf rooted
  clique-trees (`BoundedLeafCliqueTreeRep`).
- `Papers/arxiv_2406_03632/GreedyOptimality.lean` — Appendix A Lemma
  (`rdv_max_top_depth_isSimpleVertex`), strong elimination orderings, strong chordality of RDV
  graphs (`IsRDVGraph.isStronglyChordal`), Dahlhaus–Karpinski optimality, and Theorem 1
  (`rdv_greedyMatching_isMaximumMatching`, `rdv_delayedGreedyMatching_isMaximumMatching`).
- `Papers/arxiv_2406_03632/Geometry.lean` — Planar tree coordinates (`OrderedRootedTree`),
  Definition 4 (`horizSeg`, `vertSeg`, `upwardRay`), Theorem 2
  (`rdv_adj_iff_vertSeg_inter_horizSeg`), Observation 1 (`rdv_upwardRay_inter_iff_vertSeg_inter`,
  `rdv_firstHit_upwardRay_iff_max_y`), disjointness perturbation counterexample and repairs,
  Section 4 `Δ`-leaf geometric reduction, and linear-size RDV representation
  (`IsRDVGraph.exists_linear_rdvRep`).
- `Papers/arxiv_2406_03632/EulerTour.lean` — Pure compressed Euler-tour bracket encoding and
  deepest-active-ancestor theorem (`deepest_active_ancestor_spec`), plus Word-RAM `fillRangeProg`.
- `Papers/arxiv_2406_03632/SegTree.lean` — Verified 1-indexed unsigned-offset Word-RAM segment tree
  (`segInitProg`, `segUpdateProg`, `segQueryProg`) supporting `O(log n)` update and positive-suffix
  descent.
- `Papers/arxiv_2406_03632/WordRAMLayout.lean` — CSR input encoding (`BoundedLeafInstance`,
  `encodeBoundedLeafInput`), static linear workspace layout (`rdvWorkspace`), and DFS-to-Euler-tour
  certificate (`BoundedLeafInstance.toCompressedEulerTour`).
- `Papers/arxiv_2406_03632/WordRAMPrep.lean` — Word-RAM preprocessing routines (`markTopProg`,
  `computePow2Prog`, `bucketSortProg`).
- `Papers/arxiv_2406_03632/WordRAMDFS.lean` — Iterative Word-RAM DFS computing node depths and
  compressed Euler-tour timestamps (`dfsProg`).
- `Papers/arxiv_2406_03632/WordRAMGreedyBase.lean` & `WordRAMGreedyLoop.lean` — Word-RAM
  delayed-greedy loop (`greedyPhaseProg`) with per-node FIFO active queues and `O(log n)` segment
  tree queries.
- `Papers/arxiv_2406_03632/WordRAMAlgorithm.lean` — End-to-end Word-RAM pipeline (`rdvMatchingProg`)
  and compiled width-blind standard-basis Word-RAM machine theorems proving Theorem 4
  (`exists_boundedLeaf_greedy_wordRAM_program`), Theorem 3
  (`exists_rdv_maxMatching_wordRAM_program`), and the `O(n log n)` linear-size RDV corollary
  (`exists_rdv_maxMatching_wordRAM_nlogn`).
- `Papers/arxiv_2406_03632/Examples.lean` — Section 4 / Figure 3 4-trampoline counterexample,
  Appendix B / Figures 1 and 4 graph-class separations (RDV vs. permutation and circular-arc graphs,
  asteroidal triple, and opposite separation `C₄`), and concrete joint non-vacuity witnesses for
  Theorems 1–4 and Observation 1.

## Implementation Notes

- **Self-contained `O(log n)` dynamic query structure for Theorems 3 and 4 (`main.tex:383-396,
  517-525`)**: The preprint invokes dynamic orthogonal ray shooting (Giyora–Kaplan 2009) as a
  black-box `O(log n)`-time, linear-space data structure. Rather than axiomatizing an external data
  structure, we exploit the tree structure of the RDV segments directly and implement a
  self-contained linear-space, `O(log n)` worst-case deepest-active-ancestor query structure via a
  compressed Euler tour and 1-indexed segment tree compiled to a single width-blind standard-basis
  `Cslib.WordRAM.Program .standard r` (`¬prog.ReadsWidth`), achieving the exact `O(|T| + n log n)`
  (Theorem 3), `O(n log n)` (linear-size RDV corollary), and `O(|T| + Δ n log n)` (Theorem 4) step
  bounds unconditionally under standard Lean axioms.

## Formalization Notes

1. **Sign of the horizontal-segment disjointness perturbation (`main.tex:386-388`,
   `arXiv:2406.03632`)**: To satisfy ray-shooting data structures that require pairwise disjoint
   horizontal segments, the preprint suggests adding `+(n - i) / n` to the `y`-coordinate of
   `s(v_i)` without adjusting the query rays `q⃗(v_j)`. Because `y`-coordinates increase downward
   (distance from the root) and `q⃗(v_j)` shoots upward from `(x(b(v_j)), y(b(v_j)))` toward smaller
   `y`, adding a positive shift moves `s(v_i)` strictly below the ray origin whenever
   `y(t(v_i)) = y(b(v_j))`, causing the unshifted ray `q⃗(v_j)` to miss `s(v_i)`. This is witnessed
   under standard Lean axioms by `Papers.arxiv_2406_03632.shiftedHorizSegPlus_unshifted_ray_counterexample`
   on the 2-vertex RDV graph `K₂` over the 2-node rooted path tree. Both natural repairs are
   verified in `Geometry.lean`: subtracting `(i + 1) / (n + 1)` from `y(s(v_i))` with unshifted
   rays (`Papers.arxiv_2406_03632.shiftedHorizSegMinus_spec`), or adding `(n - 1) / n` to the
   ray origin `y(b(v_j))` alongside the literal `+(n - (i + 1)) / n` shift
   (`Papers.arxiv_2406_03632.shiftedHorizSegPlus_shiftedUpwardRayPlus_spec`). Both preserve
   pairwise disjointness, exact adjacency equivalence for `i < j`, and strict alignment between
   maximum perturbed `y` and minimum index `i`.

## Theorem Correspondence

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Algorithm 1 (`alg:greedy_basic`, `main.tex:66-82`) | `greedyMatching`, `greedyMatching_isMatching`, `greedyPairsOn_fst_lt_snd` | Source: finite graph `G` with vertex order `v₁, …, vₙ`. Lean: `{V : Type*} (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V)`; exact match, all typeclasses inferable. | Produces valid `SimpleGraph.Subgraph.IsMatching` adding `(i, j)` with `i < j` to minimum unmatched neighbor `j`. | `Mathlib` `SimpleGraph`, `SimpleGraph.Subgraph.IsMatching`, `subgraphOfPairs`. | Verified on concrete graphs (`fourTrampoline`, `rdvSeparationGraph`); no totalization leaks or dummy binders. | `FAITHFUL` |
| Algorithm 2 & equivalence (`alg:greedy_delay`, `main.tex:91, 99-116, 275`) | `delayedGreedyMatching`, `delayedGreedyMatching_isMatching`, `delayedGreedyPairsOn_eq_greedyPairsOn`, `delayedGreedyMatching_eq_greedyMatching` | Source: finite graph `G` with vertex order `v₁, …, vₙ`. Lean: `{V : Type*} (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V)`. | Delayed-greedy maintains free set `F`, matches each `v_j` with minimum-index neighbor in `F`, and returns the exact same matching subgraph as Algorithm 1. | `Mathlib` `SimpleGraph`, `Finset.min'`, `delayedGreedyFold`. | Exact subgraph equality proved for all finite graphs and orderings without extra assumptions. | `FAITHFUL` |
| Definition 1 (`main.tex:205-206`) | `CliqueTreeRep` | Source: host tree `T` and vertex subtrees `T(v)`. Lean: `{V U : Type*} (G : SimpleGraph V) (T : SimpleGraph U)` with `T.IsTree`, connected induced subtrees, and edge iff nonempty intersection. | Universe-polymorphic structure faithfully capturing clique-tree representations of chordal graphs. | `Mathlib` `SimpleGraph.IsTree`, `SimpleGraph.induce`, `SimpleGraph.Connected`. | Non-vacuously inhabited on `fourTrampolineRootedRep` and `rdvSepRep`; genuine Mathlib trees. | `FAITHFUL` |
| Definition 2 & coordinates (`main.tex:212-222`) | `RootedCliqueTreeRep`, `RootedCliqueTreeRep.top`, `RootedCliqueTreeRep.IsBottomUpOrder`, `OrderedRootedTree` | Source: rooted clique-tree `(T, root)`, topmost node `t(v)`, bottom-up order sorting by decreasing `y(t(v))`, planar coordinates `(x(i), y(i))` and `r(i)`. Lean matches 1:1. | Unique topmost node `existsUnique_top`; bottom-up monotonicity `dist_le`; exact ancestor characterization `isAncestor_iff_coords`. | `PaperLib.Combinatorics.SimpleGraph.RootedTree` (`IsAncestor`, `IsChild`, `uniquePath`), `SimpleGraph.dist`. | `OrderedRootedTree.exists_of_isTree` inhabits coordinates on every finite rooted tree; root depth `0` guarded. | `FAITHFUL` |
| Definition 3 (`main.tex:239-241`) | `downwardPath`, `RDVRep`, `IsRDVGraph` | Source: rooted clique-tree where each `T(v)` is a downward path from `t(v)` to `b(v)`. Lean: `RDVRep` extends `RootedCliqueTreeRep` with `top_isAncestor_bot` and `subtree_eq_downwardPath`. | Universe-polymorphic predicate `IsRDVGraph.{u}` matching Gavril / Monma–Wei RDV graphs. | `PaperLib` `IsTree.IsAncestor`, `RootedCliqueTreeRep`. | Non-vacuously inhabited on `rdvSepRep`; separated from `fourTrampoline` and `cycleGraph 4`. | `FAITHFUL` |
| Appendix A Lemma & strong chordality (`main.tex:258, 558-568`) | `IsSimpleVertex`, `IsOrderedStrongElimination`, `IsStronglyChordal`, `rdv_max_top_depth_isSimpleVertex`, `rdv_bottomUp_isOrderedStrongElimination`, `IsRDVGraph.isStronglyChordal` | Source: graph `G` with RDV representation `R` and vertex `v₁` maximizing `y(t(v₁))`. Lean: `(R : RDVRep G T root) {v₁ : V}` with `∀ w, T.dist root (R.topNode w) ≤ T.dist root (R.topNode v₁)`. | `v₁` is simple (`IsSimpleVertex`), every bottom-up order is an ordered strong elimination ordering, and every finite RDV graph is strongly chordal. | `Mathlib` `SimpleGraph.Walk.IsCycle`, `PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination`. | Proved unconditionally; checked on `rdvSepRep` and contrasted with `fourTrampoline_not_isStronglyChordal`. | `FAITHFUL` |
| Theorem 1 (`thm:RDVstronglyChordal`, `main.tex:268-271`) | `rdv_greedyMatching_isMaximumMatching`, `rdv_delayedGreedyMatching_isMaximumMatching` | Source: graph `G` with RDV representation `R` and bottom-up enumeration `σ`. Lean: `(R : RDVRep G T root) {n : ℕ} (σ : Fin n ≃ V) (hbu : R.IsBottomUpOrder σ)`. | Both `greedyMatching G σ` and `delayedGreedyMatching G σ` satisfy `SimpleGraph.Subgraph.IsMaximumMatching`. | `Mathlib` `SimpleGraph.Subgraph.IsMaximumMatching`, `CslibFrontier` `Berge` (`IsMaximumMatching`). | Jointly witnessed on `rdvSeparationGraph` in `theorem1_joint_witness` (cardinality `3`). | `FAITHFUL` |
| Definition 4 (`main.tex:292-302`) | `horizSeg`, `vertSeg`, `upwardRay`, `horizSeg_eq_segment`, `vertSeg_eq_segment` | Source: `s(v)` from `(x(t(v)), y(t(v)))` to `(x(r(t(v))), y(t(v)))`; `q(v)` from `(x(b(v)), y(b(v)))` to `(x(b(v)), y(t(v)))`; upward ray `q⃗(v)`. Lean matches 1:1 in `ℝ × ℝ`. | Coincides with Mathlib's `segment ℝ` (`horizSeg_eq_segment`, `vertSeg_eq_segment`). | `Mathlib` `segment ℝ`, `OrderedRootedTree`. | Explicit endpoint coordinates checked; `y` increases downward matching `main.tex:221`. | `FAITHFUL` |
| Theorem 2 (`thm:RDVgeometric`, `main.tex:320-324`) | `rdv_adj_iff_vertSeg_inter_horizSeg` | Source: RDV representation `R`, ordered tree coordinates `O`, bottom-up enumeration `σ`, indices `i < j`. Lean: `(O : OrderedRootedTree T root) (R : RDVRep G T root) {n : ℕ} (σ : Fin n ≃ V) (hbu : R.IsBottomUpOrder σ) {i j : Fin n} (hij : i < j)`. | `G.Adj (σ i) (σ j) ↔ (vertSeg O R (σ j) ∩ horizSeg O R.toRootedCliqueTreeRep (σ i)).Nonempty`. | `OrderedRootedTree`, `RDVRep`, `vertSeg`, `horizSeg`. | Jointly witnessed on `rdvSepRep` in `theorem2_obs1_joint_witness` (both positive and negative pairs). | `FAITHFUL` |
| Observation 1 (`main.tex:367-374`) | `rdv_upwardRay_inter_iff_vertSeg_inter`, `rdv_firstHit_upwardRay_iff_max_y` | Source: RDV representation `R`, ordered tree `O`, bottom-up order `σ`, indices `i < j` (and any two hit segments `s(i₁), s(i₂)` for travel-distance comparison). Lean matches 1:1. | Upward ray `q⃗(v_j)` hits `s(v_i)` iff `q(v_j)` does, and minimizing upward travel distance to the first hit is equivalent to maximizing `y(t(·))`. | `upwardRay`, `vertSeg`, `horizSeg`. | Jointly witnessed in `theorem2_obs1_joint_witness`; `y` orientation consistent with `main.tex:377`. | `FAITHFUL` |
| Disjointness perturbation remark (`main.tex:386-388`) | `shiftedHorizSegPlus_unshifted_ray_counterexample`, `shiftedHorizSegMinus_spec`, `shiftedHorizSegPlus_shiftedUpwardRayPlus_spec` | Source claims adding `+(n - i)/n` to `y(s(v_i))` makes segments disjoint without affecting ray-shooting outcomes. | Counterexample proves unshifted ray misses edges with `y(t(v_i)) = y(b(v_j))`; two repairs prove pairwise disjointness, exact adjacency equivalence, and strict `y`/`i` alignment. | `shiftedHorizSegPlus`, `shiftedHorizSegMinus`, `shiftedUpwardRayPlus`, `upwardRay`. | Concrete `K₂` counterexample proved under standard Lean axioms; both repairs proved for all `RDVRep`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Theorem 3 (`thm:RDVmain`, `main.tex:393-396`) | `exists_rdv_maxMatching_wordRAM_program` | Source: `n`-vertex graph `G` with RDV representation `R` on host tree `T`. Lean: single fixed width-blind `prog : Program .standard r` (`¬prog.ReadsWidth`), universal constant `C`, all `1 ≤ m`, `R : RDVRep G T root`, and word widths `w` fitting linear workspace `rdvWorkspace m n L`. | Halts in `≤ C * (m + n * (Nat.clog 2 (n + 1) + 1) + 1)` Word-RAM steps outputting both cardinality and decoded edge set `readMatchingEdgeSet` of a genuine `M.IsMaximumMatching`. | `Cslib.WordRAM.Program .standard`, `Runs`, `step`, `Fits`, `BoundedLeafInstance`, `RDVRep`. | Jointly witnessed at `w = 16` on `rdvSepRep` in `theorem3_wordRAM_joint_witness`; zero black-box axioms. | `FAITHFUL` |
| Linear-size RDV tree & `O(n log n)` corollary (`main.tex:131-134, 407-410`) | `IsRDVGraph.exists_linear_rdvRep`, `exists_rdv_maxMatching_wordRAM_nlogn` | Source: any `n`-vertex RDV graph `G`. Lean: `{n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsRDVGraph G)` (plus `[Fintype V]` for `exists_linear_rdvRep`). | `G` admits an RDV representation with `1 ≤ m ≤ n + 1` nodes, on which the same fixed Word-RAM program computes a maximum matching in `O(n log n)` steps. | `IsRDVGraph`, `RDVRep`, `Cslib.WordRAM.Program .standard`. | `m = 1` edge case for `n = 0` guarded (`1 ≤ m ≤ n + 1`); exact `O(n log n)` step bound verified. | `FAITHFUL` |
| Theorem 4 (`main.tex:517-525`) | `RootedCliqueTreeRep.toBoundedLeaf`, `boundedLeaf_adj_iff_exists_leafVertSeg_inter_horizSeg`, `boundedLeaf_adj_iff_exists_leafUpwardRay_inter_horizSeg`, `exists_boundedLeaf_greedy_wordRAM_program` | Source: graph `G` with rooted clique-tree `T` where every subtree has at most `Δ` leaves. Lean: `BoundedLeafCliqueTreeRep G T root Δ` / `BoundedLeafInstance`, all word widths `w` fitting `rdvWorkspace m n L`. | Geometric `Δ`-leaf ray reduction holds; the single fixed width-blind Word-RAM program executes bottom-up greedy matching in `O(\lvert T\rvert + Δ n log n)` steps. | `BoundedLeafCliqueTreeRep`, `leafVertSeg`, `leafUpwardRay`, `Cslib.WordRAM.Program .standard`. | Jointly witnessed at `w = 16` on `fourTrampolineBoundedLeafRep` (`Δ = 2`) in `theorem4_wordRAM_joint_witness`. | `FAITHFUL` |
| Section 4 / Figure 3 4-trampoline (`main.tex:527-536`) | `IsDirectedPathGraph`, `fourTrampoline`, `fourTrampolineBoundedLeafRep`, `fourTrampoline_bottomUp`, `fourTrampoline_isDirectedPathGraph`, `fourTrampoline_greedyMatching_card`, `fourTrampolinePerfectMatching_card`, `fourTrampoline_greedyMatching_not_isMaximum`, `fourTrampoline_not_isStronglyChordal`, `fourTrampoline_not_isRDVGraph` | Source: 8-vertex 4-trampoline with 2-leaf star clique-tree and Figure 3 bottom-up order. Lean matches Figure 3 vertices, edges, and order 1:1. | Directed path graph with `Δ = 2` leaves per subtree; greedy returns `{(v₁,v₆),(v₂,v₅),(v₃,v₈)}` (size `3`), missing size-`4` perfect matching; neither strongly chordal nor RDV. | `fourTrampoline`, `star4Tree`, `IsDirectedPathGraph`, `IsStronglyChordal`, `IsRDVGraph`. | Verified without `native_decide`; matches Figure 3 caption edge-for-edge. | `FAITHFUL` |
| Section 1 & Appendix B / Figures 1 & 4 separations (`main.tex:152, 224-229, 571-589`) | `rdvSeparationGraph`, `isRDVGraph_rdvSeparationGraph`, `rdvSeparationGraph_isAsteroidalTriple`, `rdvSeparationGraph_delete_v2_not_comparability`, `rdvSeparationGraph_not_permutation`, `rdvSeparationGraph_not_circularArcOn`, `rdvSeparationGraph_not_circularArc`, `isCircularArcGraph_rdvSeparationGraph_delete_v2`, `cycleGraph_four_isPermutationGraph`, `cycleGraph_four_isCircularArcGraph`, `cycleGraph_four_not_isRDVGraph` | Source: 7-vertex graph `G` of Figures 1 & 4, `G \ {v₂}`, and opposite separation witnessing RDV graphs are incomparable with permutation and circular-arc graphs. | `G` is RDV with asteroidal triple `{v₁, v₃, v₇}`, neither comparability/permutation nor circular-arc (on any `CircularOrder`), while `G \ {v₂}` is circular-arc on `Real.Angle`; `C₄` is permutation and circular-arc but not RDV. | `SimpleGraph`, `PartialOrder`, `LinearOrder`, `Real.Angle`, `CircularOrder`, `Set.cIcc`, `SimpleGraph.cycleGraph`. | Circular-arc impossibility proved for all `[CircularOrder S]`; positive models realized explicitly on `Real.Angle`. | `GENERALIZES` |
