module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimon Boehmer, Lukas Lee George, Fanny
   Hauser, Jesse Palarus, "Arcee: An OCM-Solver", arXiv:2411.17596,
   https://arxiv.org/abs/2411.17596. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.DFS.SCC
public import Papers.arxiv_2411_17596.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith

/-!
# Penalty Graph–FAS Equivalence and Graph Splitting

This module formalizes Section 2 (`main.tex:335-342`), Section 3.1 (`main.tex:351-364`), and the
exact-solver equivalence premise of Section 5 (`main.tex:501`) of Boehmer, George, Hauser, and
Palarus, *"Arcee: An OCM-Solver"* (`arXiv:2411.17596`).

## Main definitions

* `Papers.arxiv_2411_17596.concatPartitionOrders`: concatenates per-block linear orderings
  according to a block assignment `block : B → Fin k`.
* `Papers.arxiv_2411_17596.OCMInstance.HasNonOverlappingIntervals`: non-overlapping neighborhood
  interval condition for a block partition of the free vertices (`main.tex:359, 363`).
* `Papers.arxiv_2411_17596.OCMInstance.IsTripleFreePartition`: the literal triple-exclusion
  condition written in `main.tex:358` (used to exhibit the formalization-note counterexample).

## Main results

* `Papers.arxiv_2411_17596.OCMInstance.trivialLowerBound_le_crossingCount`: every linear
  ordering incurs at least `trivialLowerBound G` crossings (`main.tex:470`).
* `Papers.arxiv_2411_17596.OCMInstance.crossingCount_eq_trivialLowerBound_add_fasWeight`:
  $\mathrm{cr}(\pi) = L + w(X(\pi))$ (`main.tex:335, 341`).
* `Papers.arxiv_2411_17596.OCMInstance.optCrossings_eq_trivialLowerBound_add_optFASWeight`,
  `Papers.arxiv_2411_17596.OCMInstance.isOptimalOrder_of_isOptimalFAS_topological`,
  `Papers.arxiv_2411_17596.OCMInstance.isOptimalFAS_reversedArcs_of_isOptimalOrder`: exact
  equivalence between OCM and Weighted FAS on the penalty graph $G_p$ (`main.tex:335, 501`).
* `Papers.arxiv_2411_17596.OCMInstance.sccSplitting_isOptimalOrder`,
  `Papers.arxiv_2411_17596.OCMInstance.isSCCCondensation_penaltyGraph_sccs`: optimality of
  splitting along strongly connected components of $G_p$ in condensation topological order
  (`main.tex:352-356`), wired to `Cslib.Algorithms.Lean.DFS.sccs`.
* `Papers.arxiv_2411_17596.OCMInstance.partitionSplitting_isOptimalOrder`,
  `Papers.arxiv_2411_17596.OCMInstance.isolated_vertex_crossingCount_eq`: optimality of
  large-graph neighborhood-interval partition splitting and arbitrary placement of isolated free
  vertices (`main.tex:358-364`).
* `Papers.arxiv_2411_17596.counterexample_tripleFree_partition_not_optimal`: compiling
  counterexample showing the literal triple-exclusion phrasing of `main.tex:358` alone does not
  guarantee partition-splitting optimality without non-overlapping neighborhood intervals.
-/

public section

namespace Papers.arxiv_2411_17596

/-! ### Part 1: Trivial Lower Bound and Penalty Graph–FAS Equivalence -/

namespace OCMInstance

variable {A B : Type*} [Fintype A] [LinearOrder A] [Fintype B]

/-- **Trivial Lower Bound (`main.tex:470`)**: every linear ordering of `B` has at least
$L = \sum_{\{u, v\} \subseteq B,\, u \neq v} \min(c_{uv}, c_{vu})$ crossings. -/
theorem trivialLowerBound_le_crossingCount [DecidableEq B] (G : OCMInstance A B)
    [DecidableRel G.adj] (π : Order B) :
    G.trivialLowerBound ≤ G.crossingCount π := by
  rw [G.trivialLowerBound_eq_sum_lt π, G.crossingCount_eq_sum π]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-- The trivial lower bound $L$ is at most the optimal crossing number of `G` (`main.tex:470`). -/
theorem trivialLowerBound_le_optCrossings [DecidableEq B] (G : OCMInstance A B)
    [DecidableRel G.adj] : G.trivialLowerBound ≤ G.optCrossings := by
  obtain ⟨π, hπ⟩ := G.exists_crossingCount_eq_optCrossings
  rw [← hπ]
  exact G.trivialLowerBound_le_crossingCount π

/-- **Fundamental Crossing–Penalty Identity (`main.tex:335, 341`)**: the total crossing count of
any linear ordering `π` equals the trivial lower bound plus the total weight of penalty-graph arcs
reversed by `π`. -/
theorem crossingCount_eq_trivialLowerBound_add_fasWeight [DecidableEq B] (G : OCMInstance A B)
    [DecidableRel G.adj] (π : Order B) :
    G.crossingCount π =
      G.trivialLowerBound +
        fasWeight G.penaltyWeightedDigraph (reversedArcs G.penaltyGraph π) := by
  rw [G.crossingCount_eq_sum π, G.trivialLowerBound_eq_sum_lt π, fasWeight_eq_sum]
  have hrev :
      (∑ e ∈ reversedArcs G.penaltyGraph π, G.penaltyWeightedDigraph.weight e.1 e.2) =
        ∑ u : B, ∑ v : B,
          if π u < π v then
            (if G.crossingNum v u < G.crossingNum u v then
              G.crossingNum u v - G.crossingNum v u else 0)
          else 0 := by
    rw [sum_reversedArcs, Finset.sum_comm]
    congr 1; ext u; congr 1; ext v
    simp only [penaltyGraph_adj, penaltyWeightedDigraph_weight]
    by_cases huv : π u < π v
    · simp only [huv, ↓reduceIte, and_true]
    · simp only [huv, ↓reduceIte, and_false]
  rw [hrev, ← Finset.sum_add_distrib]
  congr 1; ext u
  rw [← Finset.sum_add_distrib]
  congr 1; ext v
  by_cases huv : π u < π v
  · simp only [huv, ↓reduceIte]
    by_cases hlt : G.crossingNum v u < G.crossingNum u v
    · rw [min_eq_right (le_of_lt hlt)]
      simp only [hlt, ↓reduceIte]
      omega
    · rw [min_eq_left (not_lt.mp hlt)]
      simp only [hlt, ↓reduceIte, add_zero]
  · simp only [huv, ↓reduceIte, add_zero]

/-- If `π` is a topological ordering of `D \ X`, then every arc of `D` reversed by `π` must belong
to `X`. -/
theorem reversedArcs_subset_of_isTopologicalOrdering {V : Type*} [Fintype V]
    {D : Digraph V} [DecidableRel D.Adj] {X : Finset (V × V)} {π : Order V}
    (hπ : IsTopologicalOrdering (deleteArcs D X) π) :
    reversedArcs D π ⊆ X := by
  intro ⟨u, v⟩ he
  rcases (mem_reversedArcs D π).mp he with ⟨huv, hlt⟩
  by_contra hnot
  exact lt_asymm hlt
    ((isTopologicalOrdering_iff _ _).mp hπ u v ((deleteArcs_adj D X u v).mpr ⟨huv, hnot⟩))

/-- Every topological ordering `π` of `G_p \ X` has crossing count at most `L + w(X)`. -/
theorem crossingCount_le_trivialLowerBound_add_fasWeight [DecidableEq B] (G : OCMInstance A B)
    [DecidableRel G.adj] {X : Finset (B × B)} {π : Order B}
    (hπ : IsTopologicalOrdering (deleteArcs G.penaltyGraph X) π) :
    G.crossingCount π ≤ G.trivialLowerBound + fasWeight G.penaltyWeightedDigraph X := by
  rw [G.crossingCount_eq_trivialLowerBound_add_fasWeight π]
  exact Nat.add_le_add_left (fasWeight_mono _ (reversedArcs_subset_of_isTopologicalOrdering hπ)) _

/-- **OCM / Weighted FAS Value Equivalence (`main.tex:335, 501`)**: the optimal OCM crossing count
equals the trivial lower bound plus the minimum Weighted Feedback Arc Set weight of the penalty
graph $G_p$. -/
theorem optCrossings_eq_trivialLowerBound_add_optFASWeight [DecidableEq B] (G : OCMInstance A B)
    [DecidableRel G.adj] :
    G.optCrossings = G.trivialLowerBound + optFASWeight G.penaltyWeightedDigraph := by
  apply le_antisymm
  · obtain ⟨X, hXopt⟩ := exists_isOptimalFAS G.penaltyWeightedDigraph
    have hXfas : IsFeedbackArcSet G.penaltyGraph X := by
      simpa only [penaltyWeightedDigraph_graph] using (isOptimalFAS_iff _ _).mp hXopt |>.1
    have hacyc : Relation.Acyclic (deleteArcs G.penaltyGraph X).Adj :=
      ((isFeedbackArcSet_iff _ _).mp hXfas).2
    obtain ⟨π, hπ⟩ := (acyclic_iff_exists_isTopologicalOrdering _).mp hacyc
    have hle := G.crossingCount_le_trivialLowerBound_add_fasWeight hπ
    have hoptX : fasWeight G.penaltyWeightedDigraph X = optFASWeight G.penaltyWeightedDigraph :=
      ((isOptimalFAS_iff_eq_optFASWeight G.penaltyWeightedDigraph X).mp hXopt).2
    rw [hoptX] at hle
    exact le_trans (G.optCrossings_le π) hle
  · obtain ⟨π, hπopt⟩ := G.exists_isOptimalOrder
    have hoptπ : G.crossingCount π = G.optCrossings :=
      (G.isOptimalOrder_iff_eq_optCrossings π).mp hπopt
    rw [← hoptπ, G.crossingCount_eq_trivialLowerBound_add_fasWeight π]
    have hfas : IsFeedbackArcSet G.penaltyWeightedDigraph.graph
        (reversedArcs G.penaltyGraph π) := by
      rw [penaltyWeightedDigraph_graph]
      exact isFeedbackArcSet_reversedArcs G.penaltyGraph G.penaltyGraph_irrefl π
    exact Nat.add_le_add_left (optFASWeight_le G.penaltyWeightedDigraph hfas) _

/-- **Optimal FAS to Optimal OCM Order (`main.tex:335, 501`)**: removing any optimal Feedback Arc
Set `X` from $G_p$ and taking any topological ordering `π` of $G_p \setminus X$ yields an optimal
OCM ordering of `B`. -/
theorem isOptimalOrder_of_isOptimalFAS_topological (G : OCMInstance A B)
    [DecidableRel G.adj] {X : Finset (B × B)} {π : Order B}
    (hX : IsOptimalFAS G.penaltyWeightedDigraph X)
    (hπ : IsTopologicalOrdering (deleteArcs G.penaltyGraph X) π) :
    G.IsOptimalOrder π := by
  classical
  rw [G.isOptimalOrder_iff_eq_optCrossings]
  apply le_antisymm
  · have hle := G.crossingCount_le_trivialLowerBound_add_fasWeight hπ
    have hoptX := ((isOptimalFAS_iff_eq_optFASWeight G.penaltyWeightedDigraph X).mp hX).2
    rw [G.optCrossings_eq_trivialLowerBound_add_optFASWeight, ← hoptX]
    exact hle
  · exact G.optCrossings_le π

/-- **Optimal OCM Order to Optimal FAS (`main.tex:335, 501`)**: for any optimal OCM ordering `π`,
its set of reversed penalty-graph arcs is an optimal Feedback Arc Set of $G_p$ (and `π` is a
topological ordering of $G_p \setminus X(\pi)$). -/
theorem isOptimalFAS_reversedArcs_of_isOptimalOrder (G : OCMInstance A B)
    [DecidableRel G.adj] {π : Order B} (hπ : G.IsOptimalOrder π) :
    IsOptimalFAS G.penaltyWeightedDigraph (reversedArcs G.penaltyGraph π) := by
  classical
  rw [isOptimalFAS_iff_eq_optFASWeight]
  refine ⟨?_, ?_⟩
  · rw [penaltyWeightedDigraph_graph]
    exact isFeedbackArcSet_reversedArcs G.penaltyGraph G.penaltyGraph_irrefl π
  · have h1 := G.crossingCount_eq_trivialLowerBound_add_fasWeight π
    have h2 := (G.isOptimalOrder_iff_eq_optCrossings π).mp hπ
    have h3 := G.optCrossings_eq_trivialLowerBound_add_optFASWeight
    omega

/-- Because every arc of $G_p$ has strictly positive weight, for an optimal FAS `X` and any
topological ordering `π` of $G_p \setminus X$, the reversed arcs of `π` equal `X` exactly. -/
theorem reversedArcs_eq_of_isOptimalFAS_topological (G : OCMInstance A B)
    [DecidableRel G.adj] {X : Finset (B × B)} {π : Order B}
    (hX : IsOptimalFAS G.penaltyWeightedDigraph X)
    (hπ : IsTopologicalOrdering (deleteArcs G.penaltyGraph X) π) :
    reversedArcs G.penaltyGraph π = X := by
  classical
  have hsub : reversedArcs G.penaltyGraph π ⊆ X := reversedArcs_subset_of_isTopologicalOrdering hπ
  have hopt_rev : IsOptimalFAS G.penaltyWeightedDigraph (reversedArcs G.penaltyGraph π) :=
    G.isOptimalFAS_reversedArcs_of_isOptimalOrder
      (G.isOptimalOrder_of_isOptimalFAS_topological hX hπ)
  have hw_eq : fasWeight G.penaltyWeightedDigraph (reversedArcs G.penaltyGraph π) =
      fasWeight G.penaltyWeightedDigraph X := by
    have h1 := ((isOptimalFAS_iff_eq_optFASWeight _ _).mp hopt_rev).2
    have h2 := ((isOptimalFAS_iff_eq_optFASWeight _ _).mp hX).2
    exact h1.trans h2.symm
  by_contra hne
  have hssub : reversedArcs G.penaltyGraph π ⊂ X := ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
  obtain ⟨e, heX, hen⟩ := Finset.exists_of_ssubset hssub
  have hXfas : IsFeedbackArcSet G.penaltyGraph X := by
    simpa only [penaltyWeightedDigraph_graph] using ((isOptimalFAS_iff _ _).mp hX).1
  have hpos : 0 < G.penaltyWeightedDigraph.weight e.1 e.2 :=
    G.penaltyWeightedDigraph_weight_pos (((isFeedbackArcSet_iff _ _).mp hXfas).1 e heX)
  have hsplit : fasWeight G.penaltyWeightedDigraph X =
      fasWeight G.penaltyWeightedDigraph (reversedArcs G.penaltyGraph π) +
        ∑ f ∈ X \ reversedArcs G.penaltyGraph π, G.penaltyWeightedDigraph.weight f.1 f.2 := by
    rw [fasWeight_eq_sum, fasWeight_eq_sum]
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
  have hge : G.penaltyWeightedDigraph.weight e.1 e.2 ≤
      ∑ f ∈ X \ reversedArcs G.penaltyGraph π, G.penaltyWeightedDigraph.weight f.1 f.2 :=
    Finset.single_le_sum (f := fun f : B × B => G.penaltyWeightedDigraph.weight f.1 f.2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨heX, hen⟩)
  omega

/-- Every optimal FAS `X` of $G_p$ admits a topological ordering of $G_p \setminus X$, which is an
optimal OCM ordering (`main.tex:335`). -/
theorem exists_topological_optimalOrder_of_isOptimalFAS (G : OCMInstance A B)
    [DecidableRel G.adj] {X : Finset (B × B)} (hX : IsOptimalFAS G.penaltyWeightedDigraph X) :
    ∃ π : Order B, IsTopologicalOrdering (deleteArcs G.penaltyGraph X) π ∧ G.IsOptimalOrder π := by
  have hXfas : IsFeedbackArcSet G.penaltyGraph X := by
    simpa only [penaltyWeightedDigraph_graph] using ((isOptimalFAS_iff _ _).mp hX).1
  obtain ⟨π, hπ⟩ :=
    (acyclic_iff_exists_isTopologicalOrdering _).mp ((isFeedbackArcSet_iff _ _).mp hXfas).2
  exact ⟨π, hπ, G.isOptimalOrder_of_isOptimalFAS_topological hX hπ⟩

end OCMInstance

/-! ### Part 2: Partition Concatenation and Graph Splitting -/

section ConcatPartition

variable {B : Type*} [Fintype B]

private theorem concatPartitionKey_injective {k : ℕ} (block : B → Fin k)
    (πs : ∀ i : Fin k, Order {b : B // block b = i}) :
    Function.Injective (fun b : B => toLex ((block b).val, (πs (block b) ⟨b, rfl⟩).val)) := by
  intro u v huv
  have h1 : (block u).val = (block v).val := congrArg (fun p => (ofLex p).1) huv
  have hb : block u = block v := Fin.ext h1
  have h2 : (πs (block u) ⟨u, rfl⟩).val = (πs (block v) ⟨v, rfl⟩).val :=
    congrArg (fun p => (ofLex p).2) huv
  have h2' : (πs (block v) ⟨u, hb⟩).val = (πs (block v) ⟨v, rfl⟩).val := by
    have aux : ∀ {i j : Fin k} (hu : block u = i) (hv : block v = j) (hij : i = j),
        (πs i ⟨u, hu⟩).val = (πs j ⟨v, hv⟩).val →
        (πs j ⟨u, hu.trans hij⟩).val = (πs j ⟨v, hv⟩).val := by
      rintro i _ hu hv rfl h; exact h
    exact aux rfl rfl hb h2
  have hfin : πs (block v) ⟨u, hb⟩ = πs (block v) ⟨v, rfl⟩ := Fin.ext h2'
  exact congrArg Subtype.val ((πs (block v)).injective hfin)

/-- Concatenation of per-block linear orderings `πs` according to a block assignment
`block : B → Fin k`, placing all vertices of block `i` before all vertices of block `j` whenever
`i < j` and ordering vertices within block `i` by `πs i` (`main.tex:354, 362`). -/
noncomputable def concatPartitionOrders {k : ℕ} (block : B → Fin k)
    (πs : ∀ i : Fin k, Order {b : B // block b = i}) : Order B :=
  orderOfInjective
    (fun b : B => toLex ((block b).val, (πs (block b) ⟨b, rfl⟩).val))
    (concatPartitionKey_injective block πs)

/-- `concatPartitionOrders` compares vertices lexicographically by block index, then by the
within-block ordering `πs`. -/
theorem concatPartitionOrders_lt_iff {k : ℕ} (block : B → Fin k)
    (πs : ∀ i : Fin k, Order {b : B // block b = i}) (u v : B) :
    concatPartitionOrders block πs u < concatPartitionOrders block πs v ↔
      block u < block v ∨
        ∃ h : block u = block v, πs (block v) ⟨u, h⟩ < πs (block v) ⟨v, rfl⟩ := by
  rw [concatPartitionOrders, orderOfInjective_lt_iff, Prod.Lex.toLex_lt_toLex]
  have aux : ∀ {i j : Fin k} (hu : block u = i) (hv : block v = j) (hij : i = j),
      ((πs i ⟨u, hu⟩).val < (πs j ⟨v, hv⟩).val) ↔
        (πs j ⟨u, hu.trans hij⟩ < πs j ⟨v, hv⟩) := by
    rintro i _ hu hv rfl; exact Iff.rfl
  constructor
  · rintro (hlt | ⟨heq, hlt⟩)
    · exact Or.inl hlt
    · have hb : block u = block v := Fin.ext heq
      exact Or.inr ⟨hb, (aux rfl rfl hb).mp hlt⟩
  · rintro (hlt | ⟨hb, hlt⟩)
    · exact Or.inl hlt
    · exact Or.inr ⟨congrArg Fin.val hb, (aux rfl rfl hb).mpr hlt⟩

/-- Within each block, `concatPartitionOrders` restricts back to the given sub-ordering `πs i`. -/
theorem restrictOrder_concatPartitionOrders_lt_iff {k : ℕ} (block : B → Fin k)
    (πs : ∀ i : Fin k, Order {b : B // block b = i}) (i : Fin k)
    (u v : {b : B // block b = i}) :
    restrictOrder (concatPartitionOrders block πs) {b : B | block b = i} u <
        restrictOrder (concatPartitionOrders block πs) {b : B | block b = i} v ↔
      πs i u < πs i v := by
  rw [restrictOrder_lt_iff, concatPartitionOrders_lt_iff]
  rcases u with ⟨u, hu⟩
  rcases v with ⟨v, hv⟩
  cases hv
  simp only [hu, lt_self_iff_false, false_or, exists_true_left]

end ConcatPartition

namespace OCMInstance

variable {A B : Type*} [Fintype A] [LinearOrder A] [Fintype B]

/-- For any block assignment `block : B → Fin k` and any linear ordering `π` of `B`, total
crossings decompose into within-block crossings plus cross-block crossings. -/
theorem crossingCount_eq_sum_blocks_add_cross (G : OCMInstance A B) [DecidableRel G.adj]
    {k : ℕ} (block : B → Fin k) (π : Order B) :
    G.crossingCount π =
      (∑ i : Fin k,
          (G.induceFree {b : B | block b = i}).crossingCount
            (restrictOrder π {b : B | block b = i})) +
        ∑ u : B, ∑ v : B,
          if block u ≠ block v ∧ π u < π v then G.crossingNum u v else 0 := by
  classical
  have hwithin :
      (∑ i : Fin k,
          (G.induceFree {b : B | block b = i}).crossingCount
            (restrictOrder π {b : B | block b = i})) =
        ∑ u : B, ∑ v : B,
          if block u = block v ∧ π u < π v then G.crossingNum u v else 0 := by
    have hinner : ∀ i : Fin k,
        (G.induceFree {b : B | block b = i}).crossingCount
            (restrictOrder π {b : B | block b = i}) =
          ∑ u : B, ∑ v : B,
            if block u = i ∧ block v = i ∧ π u < π v then G.crossingNum u v else 0 := by
      intro i
      rw [crossingCount_eq_sum]
      simp_rw [restrictOrder_lt_iff, crossingNum_induceFree]
      have hsub1 : ∀ f : B → ℕ,
          (∑ u : {b : B | block b = i}, f u.1) =
            ∑ u ∈ Finset.univ.filter (fun b : B => block b = i), f u := fun f =>
        (Finset.sum_subtype (Finset.univ.filter fun b : B => block b = i)
          (p := fun b : B => b ∈ {b : B | block b = i}) (by intro x; simp) f).symm
      rw [hsub1 (fun u => ∑ v : {b : B | block b = i},
        if π u < π v.1 then G.crossingNum u v.1 else 0)]
      trans ∑ u ∈ Finset.univ.filter (fun b : B => block b = i),
          ∑ v ∈ Finset.univ.filter (fun b : B => block b = i),
            if π u < π v then G.crossingNum u v else 0
      · refine Finset.sum_congr rfl fun u _ =>
          hsub1 (fun v => if π u < π v then G.crossingNum u v else 0)
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : block u = i
        · simp only [hu, ↓reduceIte, true_and]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : block v = i <;> simp [hv]
        · simp [hu]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single (block u)]
    · by_cases h : block u = block v ∧ π u < π v
      · simp [h.1, h.2]
      · by_cases hbv : block v = block u
        · have hnot : ¬ π u < π v := fun hlt => h ⟨hbv.symm, hlt⟩
          simp [hbv, hnot]
        · have hne : block u ≠ block v := Ne.symm hbv
          simp [hbv, hne]
    · intro i _ hne
      simp [Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hwithin, crossingCount_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hb : block u = block v <;> by_cases hlt : π u < π v <;> simp [hb, hlt]

/-- **General Topological Block Splitting Optimality**: if a block partition `block : B → Fin k`
satisfies $c_{uv} \le c_{vu}$ for every cross-block pair with `block u < block v`, then
concatenating optimal orderings of each block yields a globally optimal OCM ordering of `B`. -/
theorem blockSplitting_isOptimalOrder (G : OCMInstance A B) [DecidableRel G.adj]
    {k : ℕ} (block : B → Fin k)
    (hcross : ∀ u v : B, block u < block v → G.crossingNum u v ≤ G.crossingNum v u)
    (πs : ∀ i : Fin k, Order {b : B // block b = i})
    (hopt : ∀ i : Fin k, (G.induceFree {b : B | block b = i}).IsOptimalOrder (πs i)) :
    G.IsOptimalOrder (concatPartitionOrders block πs) := by
  classical
  rw [isOptimalOrder_iff]
  intro σ
  set π := concatPartitionOrders block πs
  rw [G.crossingCount_eq_sum_blocks_add_cross block π,
    G.crossingCount_eq_sum_blocks_add_cross block σ]
  apply Nat.add_le_add
  · refine Finset.sum_le_sum fun i _ => ?_
    have hsame : (G.induceFree {b : B | block b = i}).crossingCount
        (restrictOrder π {b : B | block b = i}) =
        (G.induceFree {b : B | block b = i}).crossingCount (πs i) := by
      simp only [crossingCount_eq_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      exact if_congr (restrictOrder_concatPartitionOrders_lt_iff block πs i u v) rfl rfl
    rw [hsame]
    exact (isOptimalOrder_iff _ _).mp (hopt i) _
  · have hπ_cross :
        (∑ u : B, ∑ v : B, if block u ≠ block v ∧ π u < π v then G.crossingNum u v else 0) =
          ∑ u : B, ∑ v : B,
            if block u < block v then min (G.crossingNum u v) (G.crossingNum v u) else 0 := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have hlt_iff : block u ≠ block v ∧ π u < π v ↔ block u < block v := by
        rw [concatPartitionOrders_lt_iff]
        constructor
        · rintro ⟨hne, hlt | ⟨heq, _⟩⟩
          · exact hlt
          · exact absurd heq hne
        · intro hlt
          exact ⟨ne_of_lt hlt, Or.inl hlt⟩
      by_cases hlt : block u < block v
      · have hcond : block u ≠ block v ∧ π u < π v := hlt_iff.mpr hlt
        simp only [hcond.1, hcond.2, hlt, ↓reduceIte, ne_eq, not_false_eq_true, and_self,
          min_eq_left (hcross u v hlt)]
      · have hcond : ¬ (block u ≠ block v ∧ π u < π v) := fun h => hlt (hlt_iff.mp h)
        simp only [hcond, hlt, ↓reduceIte]
    have hσ_cross :
        (∑ u : B, ∑ v : B,
            if block u < block v then min (G.crossingNum u v) (G.crossingNum v u) else 0) ≤
          ∑ u : B, ∑ v : B,
            if block u ≠ block v ∧ σ u < σ v then G.crossingNum u v else 0 := by
      have h1 :
          (∑ u : B, ∑ v : B,
              if block u < block v then min (G.crossingNum u v) (G.crossingNum v u) else 0) =
            ∑ u : B, ∑ v : B,
              if block u ≠ block v ∧ σ u < σ v then
                min (G.crossingNum u v) (G.crossingNum v u)
              else 0 := by
        have hdouble :
            2 * (∑ u : B, ∑ v : B,
                if block u < block v then min (G.crossingNum u v) (G.crossingNum v u) else 0) =
              2 * (∑ u : B, ∑ v : B,
                if block u ≠ block v ∧ σ u < σ v then
                  min (G.crossingNum u v) (G.crossingNum v u)
                else 0) := by
          let f : B → B → ℕ := fun u v =>
            if block u ≠ block v then min (G.crossingNum u v) (G.crossingNum v u) else 0
          have hsym : ∀ u v, f u v = f v u := by
            intro u v
            by_cases h : block u = block v
            · simp [f, h]
            · simp [f, h, Ne.symm h, min_comm]
          have hleft :
              (∑ u : B, ∑ v : B, if u = v then 0 else f u v) =
                2 * ∑ u : B, ∑ v : B,
                  if block u < block v then min (G.crossingNum u v) (G.crossingNum v u) else 0 := by
            have hsplit : ∀ u v : B,
                (if u = v then 0 else f u v) =
                  (if block u < block v then min (G.crossingNum u v) (G.crossingNum v u) else 0) +
                    (if block v < block u then min (G.crossingNum u v) (G.crossingNum v u)
                      else 0) := by
              intro u v
              rcases lt_trichotomy (block u) (block v) with hlt | heq | hgt
              · have huv : u ≠ v := fun h => by subst h; exact lt_irrefl _ hlt
                simp [f, huv, ne_of_lt hlt, hlt, not_lt_of_gt hlt]
              · by_cases huv : u = v <;> simp [f, huv, heq]
              · have huv : u ≠ v := fun h => by subst h; exact lt_irrefl _ hgt
                simp [f, huv, ne_of_gt hgt, hgt, not_lt_of_gt hgt]
            simp_rw [hsplit, Finset.sum_add_distrib]
            have hswap :
                (∑ u : B, ∑ v : B,
                    if block v < block u then min (G.crossingNum u v) (G.crossingNum v u) else 0) =
                  ∑ u : B, ∑ v : B,
                    if block u < block v then min (G.crossingNum u v) (G.crossingNum v u)
                    else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
              simp [min_comm]
            rw [hswap, two_mul]
          have hright := sum_offDiag_eq_two_mul_sum_lt (B := B) hsym σ
          have hr_eq :
              (∑ u : B, ∑ v : B, if σ u < σ v then f u v else 0) =
                ∑ u : B, ∑ v : B,
                  if block u ≠ block v ∧ σ u < σ v then
                    min (G.crossingNum u v) (G.crossingNum v u)
                  else 0 := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            by_cases hb : block u ≠ block v <;> by_cases hlt : σ u < σ v <;> simp [f, hb, hlt]
          rw [← hleft, hright, hr_eq]
        omega
      rw [h1]
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    rw [hπ_cross]
    exact hσ_cross

/-! ### Part 3: Method 1 — Strongly Connected Component Splitting of $G_p$ -/

/-- Kosaraju's algorithm (`Cslib.Algorithms.Lean.DFS.sccs`) computes a valid topological SCC
condensation of the penalty graph $G_p$ (`main.tex:352-356`). -/
theorem isSCCCondensation_penaltyGraph_sccs [DecidableEq B] (G : OCMInstance A B)
    [DecidableRel G.adj] {vs : List B} (hvs : ∀ v : B, v ∈ vs) :
    Cslib.Algorithms.Lean.DFS.IsSCCCondensation (digraphAdjList G.penaltyGraph)
      (Cslib.Algorithms.Lean.DFS.sccs (digraphAdjList G.penaltyGraph) vs) :=
  Cslib.Algorithms.Lean.DFS.isSCCCondensation_sccs hvs

/-- For any topological SCC condensation `comps` of the penalty graph $G_p$, if `u` belongs to an
earlier component than `v`, then $c_{uv} \le c_{vu}$ (`main.tex:355`). -/
theorem crossingNum_le_of_sccIndex_lt [DecidableEq B] (G : OCMInstance A B) [DecidableRel G.adj]
    {comps : List (List B)}
    (hcond : Cslib.Algorithms.Lean.DFS.IsSCCCondensation (digraphAdjList G.penaltyGraph) comps)
    {u v : B}
    (hlt : Cslib.Algorithms.Lean.DFS.indexComponents comps u <
      Cslib.Algorithms.Lean.DFS.indexComponents comps v) :
    G.crossingNum u v ≤ G.crossingNum v u := by
  by_contra hgt
  push Not at hgt
  have hedge : Cslib.Algorithms.Lean.DFS.Edge (digraphAdjList G.penaltyGraph) v u :=
    (dfsEdge_digraphAdjList_iff G.penaltyGraph v u).mpr ((G.penaltyGraph_adj v u).mpr hgt)
  have hle : Cslib.Algorithms.Lean.DFS.indexComponents comps v ≤
      Cslib.Algorithms.Lean.DFS.indexComponents comps u :=
    hcond.indexComponents_le_of_edge hedge
  omega

/-- **SCC Splitting Optimality Theorem (`main.tex:352-356`)**: given any topological SCC
condensation `comps` of the penalty graph $G_p$ (in particular `Cslib.Algorithms.Lean.DFS.sccs`),
solving each strongly connected component optimally and concatenating the solutions in
condensation topological order yields a globally optimal OCM ordering of `B`. -/
theorem sccSplitting_isOptimalOrder [DecidableEq B] (G : OCMInstance A B) [DecidableRel G.adj]
    {comps : List (List B)}
    (hcond : Cslib.Algorithms.Lean.DFS.IsSCCCondensation (digraphAdjList G.penaltyGraph) comps)
    (πs : ∀ i : Fin comps.length,
      Order {b : B // (⟨Cslib.Algorithms.Lean.DFS.indexComponents comps b,
        hcond.indexComponents_lt b⟩ : Fin comps.length) = i})
    (hopt : ∀ i : Fin comps.length,
      (G.induceFree {b : B | (⟨Cslib.Algorithms.Lean.DFS.indexComponents comps b,
        hcond.indexComponents_lt b⟩ : Fin comps.length) = i}).IsOptimalOrder (πs i)) :
    G.IsOptimalOrder
      (concatPartitionOrders
        (fun b : B => (⟨Cslib.Algorithms.Lean.DFS.indexComponents comps b,
          hcond.indexComponents_lt b⟩ : Fin comps.length)) πs) := by
  refine G.blockSplitting_isOptimalOrder _ (fun u v hlt => ?_) πs hopt
  exact G.crossingNum_le_of_sccIndex_lt hcond hlt

/-! ### Part 4: Method 2 — Neighborhood-Interval Partition Splitting & Isolated Vertices -/

/-- Non-overlapping neighborhood interval condition for an ordered block partition
`block : B → Fin k` (`main.tex:359, 363`): whenever `i < j`, every neighbor of block `i` is `≤`
every neighbor of block `j` in the fixed order of `A`. -/
def HasNonOverlappingIntervals (G : OCMInstance A B) {k : ℕ} (block : B → Fin k) : Prop :=
  ∀ u v : B, block u < block v → ∀ a₁ a₂ : A, G.adj a₁ u → G.adj a₂ v → a₁ ≤ a₂

/-- Strict disjoint neighborhood interval condition (`main.tex:363`): whenever `i < j`, every
neighbor of block `i` strictly precedes every neighbor of block `j`. -/
def HasStrictlyOrderedIntervals (G : OCMInstance A B) {k : ℕ} (block : B → Fin k) : Prop :=
  ∀ u v : B, block u < block v → ∀ a₁ a₂ : A, G.adj a₁ u → G.adj a₂ v → a₁ < a₂

omit [Fintype A] [Fintype B] in
theorem hasStrictlyOrderedIntervals_iff (G : OCMInstance A B) {k : ℕ} (block : B → Fin k) :
    G.HasStrictlyOrderedIntervals block ↔
      ∀ u v : B, block u < block v → ∀ a₁ a₂ : A, G.adj a₁ u → G.adj a₂ v → a₁ < a₂ := by
  rfl

omit [Fintype A] [Fintype B] in
theorem HasStrictlyOrderedIntervals.hasNonOverlappingIntervals {G : OCMInstance A B} {k : ℕ}
    {block : B → Fin k} (h : G.HasStrictlyOrderedIntervals block) :
    G.HasNonOverlappingIntervals block :=
  fun u v hlt a₁ a₂ h₁ h₂ => le_of_lt (h u v hlt a₁ a₂ h₁ h₂)

omit [Fintype B] in
/-- Under non-overlapping neighborhood intervals, every pair `(u, v)` with `block u < block v`
has zero crossings `c_{uv} = 0` (`main.tex:359-363`). -/
theorem crossingNum_eq_zero_of_hasNonOverlappingIntervals (G : OCMInstance A B)
    [DecidableRel G.adj] {k : ℕ} {block : B → Fin k}
    (hpart : G.HasNonOverlappingIntervals block) {u v : B} (hlt : block u < block v) :
    G.crossingNum u v = 0 :=
  (G.crossingNum_eq_zero_iff u v).mpr fun a₁ a₂ h₁ h₂ => hpart u v hlt a₂ a₁ h₂ h₁

/-- Under non-overlapping neighborhood intervals, concatenating block orderings incurs zero
cross-block crossings, so total crossings equal the exact sum of per-block crossings. -/
theorem crossingCount_concatPartitionOrders_of_hasNonOverlappingIntervals (G : OCMInstance A B)
    [DecidableRel G.adj] {k : ℕ} {block : B → Fin k}
    (hpart : G.HasNonOverlappingIntervals block)
    (πs : ∀ i : Fin k, Order {b : B // block b = i}) :
    G.crossingCount (concatPartitionOrders block πs) =
      ∑ i : Fin k, (G.induceFree {b : B | block b = i}).crossingCount (πs i) := by
  classical
  set π := concatPartitionOrders block πs
  rw [G.crossingCount_eq_sum_blocks_add_cross block π]
  have hzero :
      (∑ u : B, ∑ v : B, if block u ≠ block v ∧ π u < π v then G.crossingNum u v else 0) = 0 := by
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    split_ifs with h
    · have hlt : block u < block v := by
        rw [concatPartitionOrders_lt_iff] at h
        rcases h.2 with hlt | ⟨heq, _⟩
        · exact hlt
        · exact absurd heq h.1
      exact G.crossingNum_eq_zero_of_hasNonOverlappingIntervals hpart hlt
    · rfl
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [crossingCount_eq_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  exact if_congr (restrictOrder_concatPartitionOrders_lt_iff block πs i u v) rfl rfl

/-- **Neighborhood-Interval Partition Splitting Optimality (`main.tex:359-363`)**: if the free
vertices are partitioned into blocks with non-overlapping neighborhood intervals ordered along `A`,
then concatenating optimal orderings of each block yields a globally optimal OCM ordering of `B`. -/
theorem partitionSplitting_isOptimalOrder (G : OCMInstance A B) [DecidableRel G.adj]
    {k : ℕ} {block : B → Fin k} (hpart : G.HasNonOverlappingIntervals block)
    (πs : ∀ i : Fin k, Order {b : B // block b = i})
    (hopt : ∀ i : Fin k, (G.induceFree {b : B | block b = i}).IsOptimalOrder (πs i)) :
    G.IsOptimalOrder (concatPartitionOrders block πs) := by
  refine G.blockSplitting_isOptimalOrder block (fun u v hlt => ?_) πs hopt
  rw [G.crossingNum_eq_zero_of_hasNonOverlappingIntervals hpart hlt]
  exact Nat.zero_le _

/-- Corollary for strictly separated neighborhood intervals (`main.tex:363`). -/
theorem partitionSplitting_isOptimalOrder_of_strict (G : OCMInstance A B) [DecidableRel G.adj]
    {k : ℕ} {block : B → Fin k} (hpart : G.HasStrictlyOrderedIntervals block)
    (πs : ∀ i : Fin k, Order {b : B // block b = i})
    (hopt : ∀ i : Fin k, (G.induceFree {b : B | block b = i}).IsOptimalOrder (πs i)) :
    G.IsOptimalOrder (concatPartitionOrders block πs) :=
  G.partitionSplitting_isOptimalOrder hpart.hasNonOverlappingIntervals πs hopt

/-- **Isolated Vertex Insertion Invariance (`main.tex:364`)**: an isolated free vertex `b₀` has
zero effect on total crossings regardless of where it is placed in a linear ordering `π`. -/
theorem isolated_vertex_crossingCount_eq [DecidableEq B] (G : OCMInstance A B)
    [DecidableRel G.adj] {b₀ : B} (hiso : ∀ a : A, ¬ G.adj a b₀) (π : Order B) :
    G.crossingCount π =
      (G.induceFree {b : B | b ≠ b₀}).crossingCount (restrictOrder π {b : B | b ≠ b₀}) := by
  rw [crossingCount_eq_sum, crossingCount_eq_sum]
  simp_rw [restrictOrder_lt_iff, crossingNum_induceFree]
  have hsub : ∀ f : B → ℕ,
      (∑ u : {b : B | b ≠ b₀}, f u.1) =
        ∑ u ∈ Finset.univ.filter (fun b : B => b ≠ b₀), f u := fun f =>
    (Finset.sum_subtype (Finset.univ.filter fun b : B => b ≠ b₀)
      (p := fun b : B => b ∈ {b : B | b ≠ b₀}) (by intro x; simp) f).symm
  rw [hsub (fun u => ∑ v : {b : B | b ≠ b₀}, if π u < π v.1 then G.crossingNum u v.1 else 0)]
  trans ∑ u ∈ Finset.univ.filter (fun b : B => b ≠ b₀),
      ∑ v ∈ Finset.univ.filter (fun b : B => b ≠ b₀),
        if π u < π v then G.crossingNum u v else 0
  · refine (Finset.sum_subset (Finset.filter_subset (fun b : B => b ≠ b₀) Finset.univ)
        fun u _ hu => ?_).symm.trans ?_
    · have hub : u = b₀ := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu
        exact hu
      subst hub
      refine Finset.sum_eq_zero fun v _ => ?_
      split_ifs
      · exact G.crossingNum_eq_zero_of_isolated_left hiso v
      · rfl
    · refine Finset.sum_congr rfl fun u _ => ?_
      exact (Finset.sum_subset (Finset.filter_subset (fun b : B => b ≠ b₀) Finset.univ)
        fun v _ hv => by
        have hvb : v = b₀ := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hv
          exact hv
        subst hvb
        split_ifs
        · exact G.crossingNum_eq_zero_of_isolated_right u hiso
        · rfl).symm
  · refine Finset.sum_congr rfl fun u _ =>
      (hsub (fun v => if π u < π v then G.crossingNum u v else 0)).symm

/-- Corollary (`main.tex:364`): inserting an isolated free vertex at any position into an optimal
ordering of `B \ {b₀}` yields an optimal ordering of `B`. -/
theorem isOptimalOrder_of_isolated_restrict [DecidableEq B] (G : OCMInstance A B)
    [DecidableRel G.adj] {b₀ : B} (hiso : ∀ a : A, ¬ G.adj a b₀) {π : Order B}
    (hopt : (G.induceFree {b : B | b ≠ b₀}).IsOptimalOrder (restrictOrder π {b : B | b ≠ b₀})) :
    G.IsOptimalOrder π := by
  rw [isOptimalOrder_iff]
  intro σ
  rw [G.isolated_vertex_crossingCount_eq hiso π, G.isolated_vertex_crossingCount_eq hiso σ]
  exact (isOptimalOrder_iff _ _).mp hopt (restrictOrder σ {b : B | b ≠ b₀})

/-- The literal triple-exclusion condition stated in `main.tex:358`: there are no fixed vertices
$u < v < w \in A$ and distinct blocks $B_i \neq B_j$ with $u, w \in N(B_i)$ and $v \in N(B_j)$. -/
def IsTripleFreePartition (G : OCMInstance A B) {k : ℕ} (block : B → Fin k) : Prop :=
  ¬ ∃ (u v w : A) (b₁ b₂ b₃ : B),
    u < v ∧ v < w ∧ block b₁ = block b₂ ∧ block b₁ ≠ block b₃ ∧
      G.adj u b₁ ∧ G.adj w b₂ ∧ G.adj v b₃

end OCMInstance

/-! ### Part 5: Formalization Note Counterexample for Literal `main.tex:358` -/

/-- Counterexample instance on `A = Fin 2` and `B = Fin 3` with $N(0) = \{0\}$, $N(1) = \{1\}$,
and $N(2) = \{0, 1\}$, partitioned into $B_0 = \{0, 1\}$ and $B_1 = \{2\}$. -/
def tripleFreeCounterexample : OCMInstance (Fin 2) (Fin 3) where
  adj a b := (b = 0 ∧ a = 0) ∨ (b = 1 ∧ a = 1) ∨ b = 2

instance instDecidableRelTripleFreeCounterexample :
    DecidableRel tripleFreeCounterexample.adj :=
  fun a b => inferInstanceAs (Decidable ((b = 0 ∧ a = 0) ∨ (b = 1 ∧ a = 1) ∨ b = 2))

/-- Block partition `{0, 1}` vs `{2}` of `Fin 3`. -/
def tripleFreeCounterexampleBlock : Fin 3 → Fin 2
  | 0 => 0
  | 1 => 0
  | 2 => 1

/-- **Formalization Note Counterexample (`main.tex:358`)**: the literal triple-exclusion condition
of `main.tex:358` holds for `tripleFreeCounterexample` with blocks `{0, 1}` and `{2}` (both blocks
nonempty), yet **every** ordering that keeps block `{0, 1}` contiguous (placing `{0, 1}` either
all before `2` or all after `2`) has at least `1` crossing, whereas the global ordering `(0, 2, 1)`
has `0` crossings. Thus `HasNonOverlappingIntervals` (`main.tex:359, 363`) is strictly required. -/
theorem counterexample_tripleFree_partition_not_optimal :
    tripleFreeCounterexample.IsTripleFreePartition tripleFreeCounterexampleBlock ∧
      (∀ i : Fin 2, ∃ b : Fin 3, tripleFreeCounterexampleBlock b = i) ∧
      (∃ π : Order (Fin 3), tripleFreeCounterexample.crossingCount π = 0) ∧
      (∀ π : Order (Fin 3),
        ((∀ b, tripleFreeCounterexampleBlock b = 0 → π b < π 2) ∨
          (∀ b, tripleFreeCounterexampleBlock b = 0 → π 2 < π b)) →
        1 ≤ tripleFreeCounterexample.crossingCount π) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨u, v, w, _, _, _, huv, hvw, _, _, _, _, _⟩
    omega
  · intro i
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  · let π0 : Order (Fin 3) :=
      { toFun := fun b => match b with | 0 => 0 | 1 => 2 | 2 => 1
        invFun := fun i => match i with | 0 => 0 | 1 => 2 | 2 => 1
        left_inv := by intro b; fin_cases b <;> rfl
        right_inv := by intro i; fin_cases i <;> rfl }
    refine ⟨π0, ?_⟩
    rw [OCMInstance.crossingCount_eq_sum]
    simp only [OCMInstance.crossingNum_eq_card]
    decide
  · intro π hblock
    have hc12 : tripleFreeCounterexample.crossingNum 1 2 = 1 := by
      rw [OCMInstance.crossingNum_eq_card]; decide
    have hc20 : tripleFreeCounterexample.crossingNum 2 0 = 1 := by
      rw [OCMInstance.crossingNum_eq_card]; decide
    rcases hblock with hbefore | hafter
    · have h12 : π 1 < π 2 := hbefore 1 rfl
      rw [OCMInstance.crossingCount_eq_sum]
      calc 1 = if π 1 < π 2 then tripleFreeCounterexample.crossingNum 1 2 else 0 := by
            simp [h12, hc12]
        _ ≤ ∑ v : Fin 3, if π 1 < π v then tripleFreeCounterexample.crossingNum 1 v else 0 :=
            Finset.single_le_sum
              (f := fun v : Fin 3 =>
                if π 1 < π v then tripleFreeCounterexample.crossingNum 1 v else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ (2 : Fin 3))
        _ ≤ ∑ u : Fin 3, ∑ v : Fin 3,
              if π u < π v then tripleFreeCounterexample.crossingNum u v else 0 :=
            Finset.single_le_sum
              (f := fun u : Fin 3 => ∑ v : Fin 3,
                if π u < π v then tripleFreeCounterexample.crossingNum u v else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ (1 : Fin 3))
    · have h20 : π 2 < π 0 := hafter 0 rfl
      rw [OCMInstance.crossingCount_eq_sum]
      calc 1 = if π 2 < π 0 then tripleFreeCounterexample.crossingNum 2 0 else 0 := by
            simp [h20, hc20]
        _ ≤ ∑ v : Fin 3, if π 2 < π v then tripleFreeCounterexample.crossingNum 2 v else 0 :=
            Finset.single_le_sum
              (f := fun v : Fin 3 =>
                if π 2 < π v then tripleFreeCounterexample.crossingNum 2 v else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin 3))
        _ ≤ ∑ u : Fin 3, ∑ v : Fin 3,
              if π u < π v then tripleFreeCounterexample.crossingNum u v else 0 :=
            Finset.single_le_sum
              (f := fun u : Fin 3 => ∑ v : Fin 3,
                if π u < π v then tripleFreeCounterexample.crossingNum u v else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ (2 : Fin 3))

end Papers.arxiv_2411_17596

end
