module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Bordihn, Helena Schulz,
   "Determinism in Multi-Soliton Automata", arXiv:2409.06969, https://arxiv.org/abs/2409.06969,
   DOI: https://doi.org/10.4204/EPTCS.407.4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Multi-Soliton Automata: Core Definitions and Fundamental Invariants

This module formalizes the foundational definitions of weighted graphs, soliton graphs, bursts,
position maps, configuration trails, multi-soliton automata, determinism notions (determinism,
strong determinism, perfect determinism, degree of non-determinism), impervious paths,
indecomposable soliton graphs, and chestnuts from Bordihn and Schulz,
*Determinism in Multi-Soliton Automata* (`arXiv:2409.06969`, Sections 2–3).

## Main definitions

* `SemiAutomaton`: Finite non-deterministic semi-automaton (`main.tex:91-111`).
* `WeightedGraph`, `WeightedGraph.IsSolitonGraph`: Finite undirected weighted graphs and soliton
  graphs (`def:solGraph`, `main.tex:139-154`).
* `Burst`, `SolitonPos`, `PositionMap`, `initialPosMap`, `IsFinalPosMap`, `IsPotentialSuccessor`:
  Input bursts, position maps, initial/final position maps, and potential successor maps
  (`def:burst`–`def:potSucMap`, `main.tex:184-284`).
* `Configuration`, `IsConfigTrail`, `IsLegalTrail`, `IsTotalLegalConfigTrail`, `solitonPath`:
  Configurations, legal/total configuration trails, and soliton paths
  (`def:configTrail`–`main.tex:400`).
* `result`, `states`, `solitonAutomaton`, `AutomatonIsDeterministic`,
  `AutomatonIsStronglyDeterministic`, `possibleSuccessors`, `SuccEquiv`, `IsPerfectTrail`,
  `AutomatonIsPerfectlyDeterministic`, `degreeOfNondeterminism`: Results, reachable state sets,
  multi-soliton automata, determinism hierarchies, and degree of non-determinism
  (`def:result`–`main.tex:533`).
* `WeightedGraph.IsDeterministic`, `WeightedGraph.IsStronglyDeterministic`,
  `WeightedGraph.IsPerfectlyDeterministic`, `IsUsedEdgeInTrail`, `WeightedGraph.IsImperviousPath`,
  `WeightedGraph.IsIndecomposable`, `WeightedGraph.IsChestnut`: Graph-level determinism,
  impervious paths, indecomposability, and chestnuts (`def:graphDet`–`def:chestnut`,
  `main.tex:608-652`).

## Main results

* `WeightedGraph.IsSolitonGraph.isBinaryWeighted` and
  `WeightedGraph.IsSolitonGraph.existsUnique_weight_two`: Every edge of a soliton graph has weight
  `1` or `2`, and every interior node is incident to a unique weight-`2` edge.
* `WeightedGraph.isIndecomposable_iff_no_imperviousEdge`: Indecomposability is equivalent to
  connectedness together with the absence of impervious edges.
-/

public section

namespace Papers.arxiv_2409_06969

/-! ### Semi-Automata (`main.tex:91-111`) -/

/-- A non-deterministic semi-automaton `(Q, α, τ)` with non-empty transition images
(`main.tex:91-97`). -/
@[ext]
public structure SemiAutomaton (Q : Type*) (α : Type*) where
  /-- Transition function `τ : Q × α → 2^Q`. -/
  trans : Q → α → Set Q
  /-- Every state-symbol pair has at least one successor state. -/
  trans_nonempty : ∀ q a, (trans q a).Nonempty

/-- Extension of the transition function of a semi-automaton to sets of states and finite words
(`main.tex:99-103`). -/
public def SemiAutomaton.extTrans {Q α : Type*} (A : SemiAutomaton Q α) :
    Set Q → List α → Set Q
  | R, [] => R
  | R, a :: v => A.extTrans (⋃ q ∈ R, A.trans q a) v

/-- A semi-automaton is deterministic if `|τ(q, a)| = 1` for all `q ∈ Q` and `a ∈ α`
(`main.tex:108-110`). -/
public def SemiAutomaton.IsDeterministic {Q α : Type*} (A : SemiAutomaton Q α) : Prop :=
  ∀ q a, (A.trans q a).ncard = 1

/-- Two input words are equivalent in a semi-automaton if they induce the same state-set
transformation (`main.tex:111`). -/
public def SemiAutomaton.EquivWords {Q α : Type*} (A : SemiAutomaton Q α) (u v : List α) :
    Prop :=
  ∀ R, A.extTrans R u = A.extTrans R v

/-! ### Weighted Graphs and Soliton Graphs (`main.tex:113-154`) -/

/-- A simple undirected weighted graph `G = (N, E, w)` with symmetric non-negative integer edge
weights positive precisely on edges (`main.tex:113-128`). -/
@[ext]
public structure WeightedGraph (N : Type*) where
  /-- The underlying undirected loopless simple graph `(N, E)`. -/
  graph : SimpleGraph N
  /-- The symmetric weight function `w : N × N → ℕ`. -/
  weight : N → N → ℕ
  /-- Edge weights are symmetric. -/
  weight_symm : ∀ u v, weight u v = weight v u
  /-- Edge weights are positive if and only if the endpoints are adjacent. -/
  weight_pos_iff : ∀ u v, 0 < weight u v ↔ graph.Adj u v

namespace WeightedGraph

/-- Weight is zero off edges. -/
public theorem weight_eq_zero_iff {N : Type*} (G : WeightedGraph N) {u v : N} :
    G.weight u v = 0 ↔ ¬ G.graph.Adj u v := by
  rw [← G.weight_pos_iff]
  omega

/-- Weight on a non-edge is zero. -/
public theorem weight_of_not_adj {N : Type*} (G : WeightedGraph N) {u v : N}
    (h : ¬ G.graph.Adj u v) : G.weight u v = 0 :=
  G.weight_eq_zero_iff.mpr h

/-- Diagonal weight vanishes because simple graphs are loopless. -/
@[simp]
public theorem weight_self {N : Type*} (G : WeightedGraph N) (u : N) : G.weight u u = 0 :=
  G.weight_of_not_adj (G.graph.loopless.irrefl u)

/-- The vicinity `V(n) = {n' | (n, n') ∈ E}` of a node (`main.tex:130`). -/
public def vicinity {N : Type*} (G : WeightedGraph N) (n : N) : Set N :=
  G.graph.neighborSet n

/-- The degree `d(n) = |V(n)|` of a node (`main.tex:131`). -/
public noncomputable def nodeDegree {N : Type*} (G : WeightedGraph N) (n : N) : ℕ :=
  (G.vicinity n).ncard

/-- The weight `w(n) = ∑_{n' ∈ V(n)} w(n, n')` of a node (`main.tex:132`). -/
public noncomputable def nodeWeight {N : Type*} (G : WeightedGraph N) (n : N) : ℕ :=
  ∑ᶠ v : N, G.weight n v

/-- A node is isolated if `d(n) = 0` (`main.tex:133`). -/
public def IsIsolated {N : Type*} (G : WeightedGraph N) (n : N) : Prop :=
  G.nodeDegree n = 0

/-- A node is exterior if `d(n) = 1` (`main.tex:134`). -/
public def IsExterior {N : Type*} (G : WeightedGraph N) (n : N) : Prop :=
  G.nodeDegree n = 1

/-- A node is interior if `d(n) > 1` (`main.tex:134-135`). -/
public def IsInterior {N : Type*} (G : WeightedGraph N) (n : N) : Prop :=
  1 < G.nodeDegree n

/-- A weighted graph has binary weights if every edge has weight `1` or `2` (`main.tex:297`). -/
public def IsBinaryWeighted {N : Type*} (G : WeightedGraph N) : Prop :=
  ∀ u v, G.graph.Adj u v → G.weight u v = 1 ∨ G.weight u v = 2

/-- Condition for a weighted graph to be a soliton graph (`def:solGraph`, `main.tex:139-154`). -/
public structure IsSolitonGraph {N : Type*} (G : WeightedGraph N) : Prop where
  /-- `N` is finite. -/
  finite_nodes : Finite N
  /-- `N` is non-empty. -/
  nonempty_nodes : Nonempty N
  /-- Every node satisfies `1 ≤ d(n) ≤ 3`. -/
  degree_bounds : ∀ n, 1 ≤ G.nodeDegree n ∧ G.nodeDegree n ≤ 3
  /-- Exterior nodes have weight in `{1, 2}`. -/
  exterior_weight : ∀ n, G.IsExterior n → G.nodeWeight n = 1 ∨ G.nodeWeight n = 2
  /-- Interior nodes satisfy `w(n) = d(n) + 1`. -/
  interior_weight : ∀ n, G.IsInterior n → G.nodeWeight n = G.nodeDegree n + 1
  /-- Every connected component has at least one exterior node. -/
  component_has_exterior :
    ∀ c : G.graph.ConnectedComponent, ∃ n, G.graph.connectedComponentMk n = c ∧ G.IsExterior n

/-- On a finite node set, `nodeDegree` agrees with the `Finset` cardinality of neighbors. -/
public theorem nodeDegree_eq_card_filter {N : Type*} [Fintype N] (G : WeightedGraph N)
    [DecidableRel G.graph.Adj] (n : N) :
    G.nodeDegree n = (Finset.univ.filter (fun v ↦ G.graph.Adj n v)).card := by
  unfold nodeDegree vicinity
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  simp [SimpleGraph.mem_neighborSet]

/-- On a finite node set, `nodeWeight` equals the `Finset.sum` over all nodes. -/
public theorem nodeWeight_eq_sum {N : Type*} [Fintype N] (G : WeightedGraph N) (n : N) :
    G.nodeWeight n = ∑ v : N, G.weight n v := by
  unfold nodeWeight
  exact finsum_eq_sum_of_fintype _

/-- On a finite node set, `nodeWeight` equals the sum over adjacent neighbors. -/
public theorem nodeWeight_eq_sum_filter {N : Type*} [Fintype N] (G : WeightedGraph N)
    [DecidableRel G.graph.Adj] (n : N) :
    G.nodeWeight n = ∑ v ∈ Finset.univ.filter (fun v ↦ G.graph.Adj n v), G.weight n v := by
  rw [G.nodeWeight_eq_sum]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro v _ hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
  exact G.weight_of_not_adj hv

/-- On a finite node set, a node is exterior iff it has a unique neighbor. -/
public theorem isExterior_iff_existsUnique_adj {N : Type*} [Finite N] (G : WeightedGraph N)
    (n : N) : G.IsExterior n ↔ ∃! v, G.graph.Adj n v := by
  classical
  have := Fintype.ofFinite N
  unfold IsExterior
  rw [G.nodeDegree_eq_card_filter, Finset.card_eq_one]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_, ?_⟩
    · have : v ∈ Finset.univ.filter (fun u ↦ G.graph.Adj n u) := by rw [hv]; simp
      simpa using this
    · intro u hu
      have : u ∈ Finset.univ.filter (fun x ↦ G.graph.Adj n x) := by simpa using hu
      rw [hv] at this
      exact Finset.mem_singleton.mp this
  · rintro ⟨v, hv, huniq⟩
    refine ⟨v, ?_⟩
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨huniq u, fun h ↦ h ▸ hv⟩

/-- If `n` is exterior with neighbor `v`, then `nodeWeight G n = G.weight n v`. -/
public theorem nodeWeight_of_isExterior {N : Type*} [Finite N] (G : WeightedGraph N) {n v : N}
    (hex : G.IsExterior n) (hadj : G.graph.Adj n v) : G.nodeWeight n = G.weight n v := by
  classical
  have := Fintype.ofFinite N
  rw [G.nodeWeight_eq_sum_filter]
  have huniq := (G.isExterior_iff_existsUnique_adj n).mp hex
  have hfilt : Finset.univ.filter (fun u ↦ G.graph.Adj n u) = {v} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hu ↦ (huniq.unique hu hadj), fun h ↦ h ▸ hadj⟩
  rw [hfilt, Finset.sum_singleton]

/-- Every node in a soliton graph is either exterior or interior. -/
public theorem IsSolitonGraph.isExterior_or_isInterior {N : Type*} {G : WeightedGraph N}
    (hG : G.IsSolitonGraph) (n : N) : G.IsExterior n ∨ G.IsInterior n := by
  have h1 := (hG.degree_bounds n).1
  unfold IsExterior IsInterior
  omega

/-- Exterior and interior nodes are mutually exclusive. -/
public theorem not_isExterior_and_isInterior {N : Type*} (G : WeightedGraph N) (n : N) :
    ¬ (G.IsExterior n ∧ G.IsInterior n) := by
  unfold IsExterior IsInterior
  omega

/-- Every interior node of a soliton graph is incident to a unique weight-`2` edge, and all other
incident edges have weight `1` (`main.tex:162`). -/
public theorem IsSolitonGraph.existsUnique_weight_two {N : Type*} {G : WeightedGraph N}
    (hG : G.IsSolitonGraph) {n : N} (hint : G.IsInterior n) :
    (∃! v, G.graph.Adj n v ∧ G.weight n v = 2) ∧
    (∀ v, G.graph.Adj n v → G.weight n v = 1 ∨ G.weight n v = 2) := by
  classical
  have := hG.finite_nodes
  have := Fintype.ofFinite N
  set S := Finset.univ.filter (fun v ↦ G.graph.Adj n v)
  have hdeg : G.nodeDegree n = S.card := G.nodeDegree_eq_card_filter n
  have hsum : ∑ v ∈ S, G.weight n v = S.card + 1 := by
    rw [← G.nodeWeight_eq_sum_filter, ← hdeg]
    exact hG.interior_weight n hint
  have hpos : ∀ v ∈ S, 1 ≤ G.weight n v := by
    intro v hv
    have hadj : G.graph.Adj n v := (Finset.mem_filter.mp hv).2
    exact (G.weight_pos_iff n v).mpr hadj
  have hExcess : ∑ v ∈ S, (G.weight n v - 1) = 1 := by
    have hsplit : ∑ v ∈ S, (G.weight n v - 1) + ∑ _v ∈ S, 1 = ∑ v ∈ S, G.weight n v := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v hv
      have := hpos v hv
      omega
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsplit
    omega
  have hle : ∀ v ∈ S, G.weight n v - 1 ≤ 1 := by
    intro v hv
    have := Finset.single_le_sum (f := fun u ↦ G.weight n u - 1)
      (fun u _ ↦ Nat.zero_le _) hv
    omega
  have hex : ∃ v ∈ S, G.weight n v - 1 = 1 := by
    by_contra hall
    push Not at hall
    have hzero : ∑ v ∈ S, (G.weight n v - 1) = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      have h1 := hle v hv
      have h2 := hall v hv
      omega
    omega
  rcases hex with ⟨v₀, hv₀S, hv₀⟩
  have huniq : ∀ v ∈ S, G.weight n v - 1 = 1 → v = v₀ := by
    intro v hvS hv
    by_contra hne
    have hpair : (G.weight n v - 1) + (G.weight n v₀ - 1) ≤ ∑ u ∈ S, (G.weight n u - 1) := by
      have hsub : ({v, v₀} : Finset N) ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hvS
        · exact Finset.mem_singleton.mp hx' ▸ hv₀S
      have hle' := Finset.sum_le_sum_of_subset_of_nonneg (f := fun u ↦ G.weight n u - 1)
        hsub (fun _ _ _ ↦ Nat.zero_le _)
      rw [Finset.sum_pair hne] at hle'
      exact hle'
    omega
  refine ⟨⟨v₀, ⟨(Finset.mem_filter.mp hv₀S).2, ?_⟩, ?_⟩, ?_⟩
  · have := hpos v₀ hv₀S; omega
  · intro v ⟨hadj, hw⟩
    exact huniq v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hadj⟩) (by omega)
  · intro v hadj
    have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hadj⟩
    have h1 := hpos v hvS
    have h2 := hle v hvS
    omega

/-- Every edge of a soliton graph has weight `1` or `2` (`main.tex:160-162`). -/
public theorem IsSolitonGraph.isBinaryWeighted {N : Type*} {G : WeightedGraph N}
    (hG : G.IsSolitonGraph) : G.IsBinaryWeighted := by
  have := hG.finite_nodes
  intro u v hadj
  rcases hG.isExterior_or_isInterior u with hex | hint
  · rw [← G.nodeWeight_of_isExterior hex hadj]
    exact hG.exterior_weight u hex
  · exact (hG.existsUnique_weight_two hint).2 v hadj

/-- Every interior node of a soliton graph has an adjacent neighbor other than a given neighbor
whose edge weight differs from a given weight in `{1, 2}`. -/
public theorem IsSolitonGraph.exists_adj_ne_weight {N : Type*} {G : WeightedGraph N}
    (hG : G.IsSolitonGraph) {u v : N} (hint : G.IsInterior v) (huv : G.graph.Adj u v) :
    ∃ w, w ≠ u ∧ G.graph.Adj v w ∧ G.weight u v ≠ G.weight v w := by
  classical
  have := hG.finite_nodes
  have := Fintype.ofFinite N
  rcases hG.existsUnique_weight_two hint with ⟨⟨v₂, ⟨hv₂adj, hv₂w⟩, hv₂uniq⟩, hbin⟩
  have hvu : G.graph.Adj v u := huv.symm
  rcases hbin u hvu with hw1 | hw2
  · refine ⟨v₂, ?_, hv₂adj, ?_⟩
    · rintro rfl
      omega
    · rw [G.weight_symm, hw1, hv₂w]
      omega
  · have hdeg : 2 ≤ (Finset.univ.filter (fun x ↦ G.graph.Adj v x)).card := by
      rw [← G.nodeDegree_eq_card_filter]
      exact hint
    have hcard : 1 ≤ ((Finset.univ.filter (fun x ↦ G.graph.Adj v x)).erase u).card := by
      have hu : u ∈ Finset.univ.filter (fun x ↦ G.graph.Adj v x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvu⟩
      rw [Finset.card_erase_of_mem hu]
      omega
    obtain ⟨w, hwmem⟩ := Finset.card_pos.mp hcard
    have hwne : w ≠ u := (Finset.mem_erase.mp hwmem).1
    have hwadj : G.graph.Adj v w := (Finset.mem_filter.mp (Finset.mem_erase.mp hwmem).2).2
    refine ⟨w, hwne, hwadj, ?_⟩
    have huv2 : u = v₂ := hv₂uniq u ⟨hvu, hw2⟩
    have hww1 : G.weight v w = 1 := by
      rcases hbin w hwadj with h1 | h2
      · exact h1
      · exfalso
        exact hwne ((hv₂uniq w ⟨hwadj, h2⟩).trans huv2.symm)
    rw [G.weight_symm, hw2, hww1]
    omega

/-- In a soliton graph, every node has at least one adjacent neighbor. -/
public theorem IsSolitonGraph.exists_adj {N : Type*} {G : WeightedGraph N}
    (hG : G.IsSolitonGraph) (n : N) : ∃ v, G.graph.Adj n v := by
  classical
  have := hG.finite_nodes
  have := Fintype.ofFinite N
  have h1 := (hG.degree_bounds n).1
  rw [G.nodeDegree_eq_card_filter] at h1
  obtain ⟨v, hv⟩ := Finset.card_pos.mp h1
  exact ⟨v, (Finset.mem_filter.mp hv).2⟩

/-- Every soliton graph has at least one exterior node. -/
public theorem IsSolitonGraph.exists_exterior {N : Type*} {G : WeightedGraph N}
    (hG : G.IsSolitonGraph) : ∃ e, G.IsExterior e := by
  obtain ⟨v⟩ := hG.nonempty_nodes
  obtain ⟨e, _, he⟩ := hG.component_has_exterior (G.graph.connectedComponentMk v)
  exact ⟨e, he⟩

end WeightedGraph

/-! ### Bursts and Position Maps (`def:burst`–`def:potSucMap`, `main.tex:184-284`) -/

/-- A burst `s₁ ‖_{k₁} s₂ ‖_{k₂} ⋯ s_m ⊥` of length `m ≥ 1` over a symbol alphabet `S`
(`def:burst`, `main.tex:184-203`). -/
@[ext]
public structure Burst (S : Type*) where
  /-- The first symbol `s₁`. -/
  head : S
  /-- The remaining `(k_j, s_{j+1})` pairs. -/
  tail : List (ℕ × S)
  deriving DecidableEq

namespace Burst

/-- The length `m ≥ 1` of a burst (`main.tex:196`). -/
public abbrev length {S : Type*} (b : Burst S) : ℕ :=
  b.tail.length + 1

/-- Every burst has positive length. -/
public theorem length_pos {S : Type*} (b : Burst S) : 0 < b.length :=
  Nat.succ_pos _

/-- The `i`-th symbol `s_{i+1}` (0-indexed) of a burst. -/
public def symbol {S : Type*} (b : Burst S) (i : Fin b.length) : S :=
  match i with
  | ⟨0, _⟩ => b.head
  | ⟨j + 1, hj⟩ => (b.tail[j]'(Nat.lt_of_succ_lt_succ hj)).2

/-- Evaluation of `Burst.symbol` at index `0`. -/
public theorem symbol_zero {S : Type*} (b : Burst S) :
    b.symbol ⟨0, b.length_pos⟩ = b.head := by
  rfl

/-- Evaluation of `Burst.symbol` at a successor index. -/
public theorem symbol_succ {S : Type*} (b : Burst S) (j : ℕ) (hj : j + 1 < b.length) :
    b.symbol ⟨j + 1, hj⟩ = (b.tail[j]'(Nat.lt_of_succ_lt_succ hj)).2 := by
  rfl

/-- The `j`-th inter-symbol delay `k_{j+1}` (0-indexed) of a burst. -/
public def delay {S : Type*} (b : Burst S) (j : Fin b.tail.length) : ℕ :=
  (b.tail[j.val]'j.isLt).1

/-- Explicit formula for `Burst.delay`. -/
public theorem delay_eq {S : Type*} (b : Burst S) (j : Fin b.tail.length) :
    b.delay j = (b.tail[j.val]'j.isLt).1 := by
  rfl

/-- The cumulative arrival time `∑_{r=0}^{i-1} k_r` of the `i`-th soliton (`main.tex:210`). -/
public def arrivalTime {S : Type*} (b : Burst S) (i : Fin b.length) : ℕ :=
  ((b.tail.take i.val).map Prod.fst).sum

/-- The first soliton always arrives at time `0`. -/
public theorem arrivalTime_zero {S : Type*} (b : Burst S) :
    b.arrivalTime ⟨0, b.length_pos⟩ = 0 := by
  simp [arrivalTime]

/-- Recurrence for arrival times: `arrivalTime (j + 1) = arrivalTime j + delay j`. -/
public theorem arrivalTime_succ {S : Type*} (b : Burst S) (j : ℕ) (hj : j + 1 < b.length) :
    b.arrivalTime ⟨j + 1, hj⟩ =
      b.arrivalTime ⟨j, Nat.lt_of_succ_lt hj⟩ + b.delay ⟨j, Nat.lt_of_succ_lt_succ hj⟩ := by
  unfold arrivalTime delay
  have hj' : j < b.tail.length := Nat.lt_of_succ_lt_succ hj
  rw [List.take_add_one, List.getElem?_eq_getElem hj', Option.toList_some, List.map_append,
    List.sum_append]
  simp

/-- Arrival times are monotone non-decreasing in the soliton index. -/
public theorem arrivalTime_mono {S : Type*} (b : Burst S) {i j : Fin b.length} (hij : i ≤ j) :
    b.arrivalTime i ≤ b.arrivalTime j := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  change i ≤ j at hij
  induction j with
  | zero =>
    have : i = 0 := Nat.le_zero.mp hij
    subst this
    exact le_rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hle : i ≤ j := Nat.lt_succ_iff.mp hlt
      calc b.arrivalTime ⟨i, hi⟩
        _ ≤ b.arrivalTime ⟨j, Nat.lt_of_succ_lt hj⟩ := ih (Nat.lt_of_succ_lt hj) hle
        _ ≤ b.arrivalTime ⟨j + 1, hj⟩ := by
          rw [b.arrivalTime_succ j hj]
          exact Nat.le_add_right _ _

/-- A single-soliton burst `s ⊥`. -/
public abbrev single {S : Type*} (s : S) : Burst S :=
  ⟨s, []⟩

/-- A two-soliton burst `s₁ ‖_k s₂ ⊥`. -/
public abbrev pair {S : Type*} (s₁ : S) (k : ℕ) (s₂ : S) : Burst S :=
  ⟨s₁, [(k, s₂)]⟩

/-- The set `B_m(S)` of bursts of length `m` (`main.tex:198`). -/
public def ofLength (S : Type*) (m : ℕ) : Set (Burst S) :=
  {b | b.length = m}

/-- The set `B_{≤ m}(S)` of bursts of length at most `m` (`main.tex:201`). -/
public def ofLengthLe (S : Type*) (m : ℕ) : Set (Burst S) :=
  {b | b.length ≤ m}

public theorem single_length {S : Type*} (s : S) : (single s).length = 1 := by rfl

public theorem single_symbol {S : Type*} (s : S) (i : Fin (single s).length) :
    (single s).symbol i = s := by
  fin_cases i
  rfl

public theorem pair_length {S : Type*} (s₁ : S) (k : ℕ) (s₂ : S) :
    (pair s₁ k s₂).length = 2 := by rfl

public theorem pair_symbol_zero {S : Type*} (s₁ : S) (k : ℕ) (s₂ : S) :
    (pair s₁ k s₂).symbol ⟨0, Nat.zero_lt_succ 1⟩ = s₁ := by rfl

public theorem pair_symbol_one {S : Type*} (s₁ : S) (k : ℕ) (s₂ : S) :
    (pair s₁ k s₂).symbol ⟨1, Nat.lt_succ_self 1⟩ = s₂ := by rfl

public theorem pair_arrivalTime_one {S : Type*} (s₁ : S) (k : ℕ) (s₂ : S) :
    (pair s₁ k s₂).arrivalTime ⟨1, Nat.lt_succ_self 1⟩ = k := by
  simp [arrivalTime]

end Burst

/-- A burst over `N × N` is valid for a soliton graph `G` if every entry and exit node is exterior
(`main.tex:205-207`). -/
public def IsBurstFor {N : Type*} (G : WeightedGraph N) (b : Burst (N × N)) : Prop :=
  ∀ i : Fin b.length, G.IsExterior (b.symbol i).1 ∧ G.IsExterior (b.symbol i).2

/-- A set of bursts for `G` is a subset `B ⊆ B(X × X)` (`main.tex:206`). -/
public def IsBurstSetFor {N : Type*} (G : WeightedGraph N) (B : Set (Burst (N × N))) : Prop :=
  ∀ b ∈ B, IsBurstFor G b

/-- The position of a soliton: either at a node `v ∈ N` or a non-negative integer `t ∈ ℕ₀`
(`t = 0` means exited; `t ≥ 1` means waiting `t` steps to enter) (`def:posMap`,
`main.tex:213-224`). -/
public inductive SolitonPos (N : Type*) where
  /-- The soliton is currently at node `v ∈ N`. -/
  | node (v : N)
  /-- The soliton is at integer state `t ∈ ℕ₀` (`0` = exited, `t ≥ 1` = waiting `t` steps). -/
  | wait (t : ℕ)
  deriving DecidableEq

/-- A position map for `m` solitons maps `Fin m` into `N ⊔ ℕ₀` (`def:posMap`, `main.tex:216`). -/
public abbrev PositionMap (N : Type*) (m : ℕ) := Fin m → SolitonPos N

/-- The initial position map `π_b` for a burst `b` (`def:iniPosMap`, `main.tex:226-238`). -/
public def initialPosMap {N : Type*} (b : Burst (N × N)) : PositionMap N b.length :=
  fun i ↦
    let t := b.arrivalTime i
    if t = 0 then .node (b.symbol i).1 else .wait t

/-- Soliton `0` always starts at its entry node `(b.symbol 0).1`. -/
public theorem initialPosMap_zero {N : Type*} (b : Burst (N × N)) :
    initialPosMap b ⟨0, b.length_pos⟩ = .node (b.symbol ⟨0, b.length_pos⟩).1 := by
  simp [initialPosMap, Burst.arrivalTime]

/-- Equivalence with the piecewise recurrence in Definition 4 (`def:iniPosMap`, `main.tex:232-237`):
if `b.arrivalTime i = 0` then `π_b(i) = n_i`, else `π_b(i) = arrivalTime b i`. -/
public theorem initialPosMap_eq_wait_add_delay {N : Type*} (b : Burst (N × N))
    (j : ℕ) (hj : j + 1 < b.length) (hpos : 0 < b.arrivalTime ⟨j, Nat.lt_of_succ_lt hj⟩) :
    initialPosMap b ⟨j + 1, hj⟩ =
      .wait (b.arrivalTime ⟨j, Nat.lt_of_succ_lt hj⟩ +
        b.delay ⟨j, Nat.lt_of_succ_lt_succ hj⟩) := by
  unfold initialPosMap
  rw [b.arrivalTime_succ j hj]
  have hne : b.arrivalTime ⟨j, Nat.lt_of_succ_lt hj⟩ +
      b.delay ⟨j, Nat.lt_of_succ_lt_succ hj⟩ ≠ 0 := by omega
  simp only [hne, ↓reduceIte]

/-- A position map is final if every soliton has exited (`π(i) = 0`) (`def:finPosMap`,
`main.tex:260-263`). -/
public def IsFinalPosMap {N : Type*} {m : ℕ} (π : PositionMap N m) : Prop :=
  ∀ i, π i = .wait 0

/-- An initial position map is never final because soliton `0` starts at a node. -/
public theorem not_isFinalPosMap_initialPosMap {N : Type*} (b : Burst (N × N)) :
    ¬ IsFinalPosMap (initialPosMap b) := by
  intro hfin
  have h0 := hfin ⟨0, b.length_pos⟩
  rw [initialPosMap_zero] at h0
  cases h0

/-- Coherent potential successor relation (`def:potSucMap`, `main.tex:269-284`, harmonized with
`def:configTrail` conditions 2(b), 2(c)(ii), and 2(c)(iii) so that a soliton at `v = n_i'` may
either enter along an incident edge or exit to `0`; see `README.md` `## Formalization Notes`). -/
public def IsPotentialSuccessor {N : Type*} (G : WeightedGraph N)
    (b : Burst (N × N)) (π π' : PositionMap N b.length) : Prop :=
  ∀ i : Fin b.length,
    match π i with
    | .wait 0 => π' i = .wait 0
    | .wait 1 => π' i = .node (b.symbol i).1
    | .wait (t + 2) => π' i = .wait (t + 1)
    | .node v =>
      (∃ u, G.graph.Adj v u ∧ π' i = .node u) ∨ (v = (b.symbol i).2 ∧ π' i = .wait 0)

/-- The literal piecewise definition of potential successor from `main.tex:278-282`, where moving
along an edge requires `π(i) ≠ n_i'`. Included to state the incompatibility theorem in
`GraphDeterminism.lean`. -/
public def IsLiteralPotentialSuccessor {N : Type*} (G : WeightedGraph N)
    (b : Burst (N × N)) (π π' : PositionMap N b.length) : Prop :=
  ∀ i : Fin b.length,
    match π i with
    | .wait 0 => π' i = .wait 0
    | .wait 1 => π' i = .node (b.symbol i).1
    | .wait (t + 2) => π' i = .wait (t + 1)
    | .node v =>
      (v ≠ (b.symbol i).2 ∧ ∃ u, G.graph.Adj v u ∧ π' i = .node u) ∨
      (v = (b.symbol i).2 ∧ π' i = .wait 0)

/-! ### Configurations and Configuration Trails (`def:configTrail`, `main.tex:289-400`) -/

/-- A configuration `(G', π)` consisting of a weighted graph and a position map for `m` solitons
(`def:configTrail` item 1, `main.tex:296-298`). -/
@[ext]
public structure Configuration (N : Type*) (m : ℕ) where
  /-- The current weighted graph `G'`. -/
  graph : WeightedGraph N
  /-- The current position map `π`. -/
  pos : PositionMap N m

/-- A configuration `(G', π)` is valid for `G` if `G'` shares the underlying graph `(N, E)` and
has edge weights in `{1, 2}` (`def:configTrail` item 1, `main.tex:296-298`). -/
public def IsConfigurationFor {N : Type*} (G : WeightedGraph N) {m : ℕ}
    (c : Configuration N m) : Prop :=
  c.graph.graph = G.graph ∧ c.graph.IsBinaryWeighted

/-- Edge-weight update predicate for a single configuration step: every edge traversed by at least
one soliton flips `w ↦ 3 - w`, while all other edges keep their weight
(`def:configTrail` items 2(b) and 2(c)(vi), `main.tex:309-315, 342-349`). -/
public def IsWeightUpdate {N : Type*} {m : ℕ} (G G' : WeightedGraph N)
    (π π' : PositionMap N m) : Prop :=
  G'.graph = G.graph ∧
  ∀ u v,
    (((∃ i : Fin m, (π i = .node u ∧ π' i = .node v) ∨ (π i = .node v ∧ π' i = .node u)) ∧
      G.graph.Adj u v) → G'.weight u v = 3 - G.weight u v) ∧
    (¬ ((∃ i : Fin m, (π i = .node u ∧ π' i = .node v) ∨ (π i = .node v ∧ π' i = .node u)) ∧
      G.graph.Adj u v) → G'.weight u v = G.weight u v)

/-- The updated weighted graph is uniquely determined by `(G, π, π')`. -/
public theorem IsWeightUpdate.unique {N : Type*} {m : ℕ} {G G₁ G₂ : WeightedGraph N}
    {π π' : PositionMap N m} (h₁ : IsWeightUpdate G G₁ π π')
    (h₂ : IsWeightUpdate G G₂ π π') : G₁ = G₂ := by
  apply WeightedGraph.ext (h₁.1.trans h₂.1.symm)
  funext u v
  by_cases h :
      (∃ i : Fin m, (π i = .node u ∧ π' i = .node v) ∨ (π i = .node v ∧ π' i = .node u)) ∧
        G.graph.Adj u v
  · exact ((h₁.2 u v).1 h).trans ((h₂.2 u v).1 h).symm
  · exact ((h₁.2 u v).2 h).trans ((h₂.2 u v).2 h).symm

/-- Binary weights are preserved under `IsWeightUpdate`. -/
public theorem IsWeightUpdate.isBinaryWeighted {N : Type*} {m : ℕ} {G G' : WeightedGraph N}
    {π π' : PositionMap N m} (hbin : G.IsBinaryWeighted) (hupd : IsWeightUpdate G G' π π') :
    G'.IsBinaryWeighted := by
  intro u v hadj
  rw [hupd.1] at hadj
  have h12 := hbin u v hadj
  by_cases h :
      (∃ i : Fin m, (π i = .node u ∧ π' i = .node v) ∨ (π i = .node v ∧ π' i = .node u)) ∧
        G.graph.Adj u v
  · rw [(hupd.2 u v).1 h]
    rcases h12 with h1 | h2 <;> omega
  · rw [(hupd.2 u v).2 h]
    exact h12

/-- Existence of the unique updated weighted graph given binary weights. -/
public theorem IsWeightUpdate.exists {N : Type*} {m : ℕ} (G : WeightedGraph N)
    (hbin : G.IsBinaryWeighted) (π π' : PositionMap N m) :
    ∃ G', IsWeightUpdate G G' π π' := by
  classical
  refine ⟨{
    graph := G.graph
    weight := fun u v ↦
      if (∃ i : Fin m, (π i = .node u ∧ π' i = .node v) ∨ (π i = .node v ∧ π' i = .node u)) ∧
          G.graph.Adj u v
      then 3 - G.weight u v
      else G.weight u v
    weight_symm := fun u v ↦ by
      have hiff :
          ((∃ i : Fin m, (π i = .node u ∧ π' i = .node v) ∨ (π i = .node v ∧ π' i = .node u)) ∧
            G.graph.Adj u v) ↔
          ((∃ i : Fin m, (π i = .node v ∧ π' i = .node u) ∨ (π i = .node u ∧ π' i = .node v)) ∧
            G.graph.Adj v u) := by
        constructor <;> rintro ⟨⟨i, h | h⟩, hadj⟩
        · exact ⟨⟨i, Or.inr h⟩, hadj.symm⟩
        · exact ⟨⟨i, Or.inl h⟩, hadj.symm⟩
        · exact ⟨⟨i, Or.inr h⟩, hadj.symm⟩
        · exact ⟨⟨i, Or.inl h⟩, hadj.symm⟩
      simp only [hiff, G.weight_symm u v]
    weight_pos_iff := fun u v ↦ by
      split_ifs with h
      · rcases hbin u v h.2 with hw1 | hw2
        · simp [hw1, h.2]
        · simp [hw2, h.2]
      · exact G.weight_pos_iff u v
  }, rfl, fun u v ↦ ⟨fun h ↦ by simp [h], fun h ↦ by simp [h]⟩⟩

/-- A finite sequence of configurations `C = [(G₀, π₀), ..., (G_k, π_k)]` is a configuration trail
for `G` and `b` (`def:configTrail` item 2, `main.tex:300-353`). -/
public structure IsConfigTrail {N : Type*} (G : WeightedGraph N) (b : Burst (N × N))
    (C : List (Configuration N b.length)) : Prop where
  /-- The sequence is non-empty. -/
  nonempty : 0 < C.length
  /-- Every element is a valid configuration for `G`. -/
  all_config : ∀ c ∈ C, IsConfigurationFor G c
  /-- Condition 2(a): `(G₀, π₀) = (G, π_b)`. -/
  init : C[0]'nonempty = ⟨G, initialPosMap b⟩
  /-- Condition 2(b) when `C.length > 1`: potential successor, active solitons stay in `N`, and
  edge weights update accordingly. -/
  step_one :
    ∀ h1 : 1 < C.length,
      IsPotentialSuccessor G b (C[0]'(Nat.lt_trans Nat.zero_lt_one h1)).pos (C[1]'h1).pos ∧
      (∀ i v, (C[0]'(Nat.lt_trans Nat.zero_lt_one h1)).pos i = .node v →
        ∃ u, (C[1]'h1).pos i = .node u) ∧
      IsWeightUpdate (C[0]'(Nat.lt_trans Nat.zero_lt_one h1)).graph (C[1]'h1).graph
        (C[0]'(Nat.lt_trans Nat.zero_lt_one h1)).pos (C[1]'h1).pos
  /-- Condition 2(c) for all `j ≥ 2` with `j < C.length`. -/
  step_ge_two :
    ∀ (j : ℕ) (hj : j < C.length) (hj2 : 2 ≤ j),
      let c₂ := C[j - 2]'(by omega)
      let c₁ := C[j - 1]'(by omega)
      let c₀ := C[j]'hj
      ¬ IsFinalPosMap c₁.pos ∧
      IsPotentialSuccessor G b c₁.pos c₀.pos ∧
      (∀ i v, c₁.pos i = .node v → G.IsExterior v → c₂.pos i = .wait 1 →
        ∃ u, c₀.pos i = .node u) ∧
      (∀ i v, c₁.pos i = .node v → G.IsExterior v → v = (b.symbol i).2 →
        (∃ w, c₂.pos i = .node w) → c₀.pos i = .wait 0) ∧
      (∀ i u v w, c₂.pos i = .node u → c₁.pos i = .node v → G.IsInterior v →
        c₀.pos i = .node w → c₂.graph.weight u v ≠ c₁.graph.weight v w) ∧
      (∀ i, c₀.pos i ≠ .wait 0 → c₀.pos i ≠ c₁.pos i ∧ c₀.pos i ≠ c₂.pos i) ∧
      IsWeightUpdate c₁.graph c₀.graph c₁.pos c₀.pos

/-- Non-empty prefixes of a configuration trail are configuration trails. -/
public theorem IsConfigTrail.take {N : Type*} {G : WeightedGraph N} {b : Burst (N × N)}
    {C : List (Configuration N b.length)} (hC : IsConfigTrail G b C)
    {k : ℕ} (hk0 : 0 < k) (hkle : k ≤ C.length) :
    IsConfigTrail G b (C.take k) where
  nonempty := by simp [List.length_take]; omega
  all_config c hc := hC.all_config c (List.mem_of_mem_take hc)
  init := by
    simp only [List.getElem_take]
    exact hC.init
  step_one h1 := by
    have h1' : 1 < C.length := by
      simp only [List.length_take] at h1
      omega
    simpa [List.getElem_take] using hC.step_one h1'
  step_ge_two j hj hj2 := by
    have hj' : j < C.length := by
      simp only [List.length_take] at hj
      omega
    simpa [List.getElem_take] using hC.step_ge_two j hj' hj2

/-- A configuration trail is legal if no two solitons simultaneously traverse the same edge in the
same or opposite directions (`def:configTrail` item 3, `main.tex:355-366`). -/
public def IsLegalTrail {N : Type*} {m : ℕ} (G : WeightedGraph N)
    (C : List (Configuration N m)) : Prop :=
  ∀ (j : ℕ) (hj : j < C.length), 1 ≤ j →
    (∀ i i' v, i ≠ i' → (C[j - 1]'(by omega)).pos i = .node v →
      (C[j - 1]'(by omega)).pos i' = .node v → (C[j]'hj).pos i ≠ (C[j]'hj).pos i') ∧
    (∀ i i' u v, (C[j - 1]'(by omega)).pos i = .node u →
      (C[j - 1]'(by omega)).pos i' = .node v → G.graph.Adj u v →
      (C[j]'hj).pos i ≠ .node v ∨ (C[j]'hj).pos i' ≠ .node u)

/-- A configuration trail is total if its last position map is final (`def:configTrail` item 4,
`main.tex:367-370`). -/
public def IsTotalTrail {N : Type*} {m : ℕ} (C : List (Configuration N m)) : Prop :=
  ∃ h : C ≠ [], IsFinalPosMap (C.getLast h).pos

/-- A configuration trail is partial if its last position map is not final (`def:configTrail`
item 4, `main.tex:367-370`). -/
public def IsPartialTrail {N : Type*} {m : ℕ} (C : List (Configuration N m)) : Prop :=
  ∃ h : C ≠ [], ¬ IsFinalPosMap (C.getLast h).pos

/-- A total legal configuration trail for `G` and `b`. -/
public def IsTotalLegalConfigTrail {N : Type*} (G : WeightedGraph N) (b : Burst (N × N))
    (C : List (Configuration N b.length)) : Prop :=
  IsConfigTrail G b C ∧ IsLegalTrail G C ∧ IsTotalTrail C

/-- Edge `(u, v)` is used by soliton `i` in configuration trail `C` (`main.tex:399`). -/
public def IsUsedBySolitonInTrail {N : Type*} {m : ℕ} (C : List (Configuration N m))
    (i : Fin m) (u v : N) : Prop :=
  ∃ (j : ℕ) (hj : j < C.length), 1 ≤ j ∧
    (((C[j - 1]'(by omega)).pos i = .node u ∧ (C[j]'hj).pos i = .node v) ∨
     ((C[j - 1]'(by omega)).pos i = .node v ∧ (C[j]'hj).pos i = .node u))

/-- The soliton path of soliton `i` in a configuration trail `C`: the list of nodes visited by
soliton `i` (`main.tex:387-399`). -/
public def solitonPath {N : Type*} {m : ℕ} (C : List (Configuration N m)) (i : Fin m) : List N :=
  C.filterMap fun c ↦
    match c.pos i with
    | .node v => some v
    | .wait _ => none

/-! ### Result, States, Multi-Soliton Automata, and Determinism (`main.tex:403-533`) -/

/-- The result `Result(G, b)` of burst `b` on `G` (`def:result`, `main.tex:403-410`). -/
public def result {N : Type*} (G : WeightedGraph N) (b : Burst (N × N)) :
    Set (WeightedGraph N) :=
  {G' | ∃ C, IsTotalLegalConfigTrail G b C ∧ ∃ h : C ≠ [], (C.getLast h).graph = G'}

/-- The result `Result(G, B) = ⋃_{b ∈ B} Result(G, b)` of a set of bursts (`main.tex:414-418`). -/
public def resultOfSet {N : Type*} (G : WeightedGraph N) (B : Set (Burst (N × N))) :
    Set (WeightedGraph N) :=
  ⋃ b ∈ B, result G b

/-- The `i`-fold iterated result `Result^i(G, B)` (`main.tex:419-426`). -/
public def resultIter {N : Type*} (G : WeightedGraph N) (B : Set (Burst (N × N))) :
    ℕ → Set (WeightedGraph N)
  | 0 => {G}
  | i + 1 => ⋃ G' ∈ resultIter G B i, resultOfSet G' B

/-- The reachable state set `States(G, B) = Result*(G, B) = ⋃_{i ≥ 0} Result^i(G, B)`
(`main.tex:428-438`). -/
public def states {N : Type*} (G : WeightedGraph N) (B : Set (Burst (N × N))) :
    Set (WeightedGraph N) :=
  ⋃ i, resultIter G B i

/-- The initial graph `G` is always in `states G B`. -/
public theorem self_mem_states {N : Type*} (G : WeightedGraph N) (B : Set (Burst (N × N))) :
    G ∈ states G B :=
  Set.mem_iUnion.mpr ⟨0, Set.mem_singleton G⟩

/-- Reachable states are closed under `result` for bursts in `B`. -/
public theorem mem_states_of_mem_result {N : Type*} {G G' G'' : WeightedGraph N}
    {B : Set (Burst (N × N))} {b : Burst (N × N)}
    (hG' : G' ∈ states G B) (hb : b ∈ B) (hG'' : G'' ∈ result G' b) :
    G'' ∈ states G B := by
  rcases Set.mem_iUnion.mp hG' with ⟨i, hi⟩
  refine Set.mem_iUnion.mpr ⟨i + 1, ?_⟩
  exact Set.mem_biUnion hi (Set.mem_biUnion hb hG'')

/-- Monotonicity of `states` in the burst set `B`. -/
public theorem states_mono {N : Type*} (G : WeightedGraph N) {B₁ B₂ : Set (Burst (N × N))}
    (hsub : B₁ ⊆ B₂) : states G B₁ ⊆ states G B₂ := by
  intro G' hG'
  rcases Set.mem_iUnion.mp hG' with ⟨i, hi⟩
  refine Set.mem_iUnion.mpr ⟨i, ?_⟩
  clear hG'
  induction i generalizing G' with
  | zero => exact hi
  | succ i ih =>
    rcases Set.mem_iUnion₂.mp hi with ⟨G₀, hG₀, hres⟩
    rcases Set.mem_iUnion₂.mp hres with ⟨b, hb, hG'⟩
    exact Set.mem_biUnion (ih hG₀) (Set.mem_biUnion (hsub hb) hG')

/-- Transitivity of reachability: if `G' ∈ states G B` and `G'' ∈ states G' B'`, then
`G'' ∈ states G (B ∪ B')`. -/
public theorem mem_states_union_of_mem_states {N : Type*} {G G' G'' : WeightedGraph N}
    {B B' : Set (Burst (N × N))} (hG' : G' ∈ states G B) (hG'' : G'' ∈ states G' B') :
    G'' ∈ states G (B ∪ B') := by
  rcases Set.mem_iUnion.mp hG'' with ⟨k, hk⟩
  clear hG''
  induction k generalizing G'' with
  | zero =>
    rw [resultIter, Set.mem_singleton_iff] at hk
    subst hk
    exact states_mono G Set.subset_union_left hG'
  | succ k ih =>
    rcases Set.mem_iUnion₂.mp hk with ⟨G₁, hG₁, hres⟩
    rcases Set.mem_iUnion₂.mp hres with ⟨b, hb, hG''⟩
    exact mem_states_of_mem_result (ih hG₁) (Or.inr hb) hG''

/-- The transition function of the `B`-soliton automaton `A_B(G)` (`def:MultSolAuto`,
`main.tex:439-443`). -/
public noncomputable def solitonAutomatonTrans {N : Type*} (G : WeightedGraph N)
    (B : Set (Burst (N × N))) (G' : {H // H ∈ states G B}) (b : {x // x ∈ B}) :
    Set {H // H ∈ states G B} := by
  classical
  exact if (result G'.1 b.1).Nonempty then
    {H | H.1 ∈ result G'.1 b.1}
  else
    {G'}

/-- The `B`-soliton automaton `A_B(G)` as a `SemiAutomaton` (`def:MultSolAuto`,
`main.tex:435-444`). -/
public noncomputable def solitonAutomaton {N : Type*} (G : WeightedGraph N)
    (B : Set (Burst (N × N))) : SemiAutomaton {H // H ∈ states G B} {x // x ∈ B} where
  trans := solitonAutomatonTrans G B
  trans_nonempty G' b := by
    classical
    unfold solitonAutomatonTrans
    split_ifs with hne
    · rcases hne with ⟨H, hH⟩
      exact ⟨⟨H, mem_states_of_mem_result G'.2 b.2 hH⟩, hH⟩
    · exact ⟨G', Set.mem_singleton G'⟩

/-- `A_B(G)` is deterministic if `|Result(G', b)| = 1` for all `G' ∈ States(G, B)` and `b ∈ B`
(`def:det` (I), `main.tex:459`). -/
public def AutomatonIsDeterministic {N : Type*} (G : WeightedGraph N)
    (B : Set (Burst (N × N))) : Prop :=
  ∀ G' ∈ states G B, ∀ b ∈ B, (result G' b).ncard = 1

/-- `A_B(G)` is strongly deterministic if for every `G' ∈ States(G, B)` and `b ∈ B`, there is at
most one total legal configuration trail (`def:det` (II), `main.tex:460`). -/
public def AutomatonIsStronglyDeterministic {N : Type*} (G : WeightedGraph N)
    (B : Set (Burst (N × N))) : Prop :=
  ∀ G' ∈ states G B, ∀ b ∈ B, ∀ C₁ C₂,
    IsTotalLegalConfigTrail G' b C₁ → IsTotalLegalConfigTrail G' b C₂ → C₁ = C₂

/-- The set `SC(C)` of possible successor position maps extending configuration trail `C`
(`def:sc`, `main.tex:476-480`). -/
public def possibleSuccessors {N : Type*} (G : WeightedGraph N) (b : Burst (N × N))
    (C : List (Configuration N b.length)) : Set (PositionMap N b.length) :=
  {π' | ∃ G', IsConfigTrail G b (C ++ [⟨G', π'⟩])}

/-- Successor-equivalence `(G_i, π_i) ≡_{SC} (G_j, π_j)` of two configurations in a trail `C`
(`def:succEquiv`, `main.tex:482-488`). -/
public def SuccEquiv {N : Type*} (G : WeightedGraph N) (b : Burst (N × N))
    (C : List (Configuration N b.length)) (i j : ℕ) : Prop :=
  ∃ (hi : i < C.length) (hj : j < C.length),
    C[i]'hi = C[j]'hj ∧
    possibleSuccessors G b (C.take (i + 1)) = possibleSuccessors G b (C.take (j + 1))

/-- A configuration trail is imperfect if it contains two distinct indices with
successor-equivalent configurations (`def:imperfect`, `main.tex:490-494`). -/
public def IsImperfectTrail {N : Type*} (G : WeightedGraph N) (b : Burst (N × N))
    (C : List (Configuration N b.length)) : Prop :=
  ∃ i j, i < j ∧ j < C.length ∧ SuccEquiv G b C i j

/-- A configuration trail is perfect if it is not imperfect (`def:imperfect`, `main.tex:494`). -/
public def IsPerfectTrail {N : Type*} (G : WeightedGraph N) (b : Burst (N × N))
    (C : List (Configuration N b.length)) : Prop :=
  ¬ IsImperfectTrail G b C

/-- If all position maps along `C` are pairwise distinct, then `C` is automatically perfect. -/
public theorem isPerfectTrail_of_pairwise_pos_ne {N : Type*} {G : WeightedGraph N}
    {b : Burst (N × N)} {C : List (Configuration N b.length)}
    (hdist : ∀ (i j : ℕ) (hi : i < C.length) (hj : j < C.length),
      i < j → (C[i]'hi).pos ≠ (C[j]'hj).pos) :
    IsPerfectTrail G b C := by
  rintro ⟨i, j, hij, _, ⟨hi, hj, heq, _⟩⟩
  exact hdist i j hi hj hij (congrArg Configuration.pos heq)

/-- `A_B(G)` is perfectly deterministic if for every `G' ∈ States(G, B)` and `b ∈ B`, there is at
most one perfect total legal configuration trail (`def:perfectDet`, `main.tex:520-522`). -/
public def AutomatonIsPerfectlyDeterministic {N : Type*} (G : WeightedGraph N)
    (B : Set (Burst (N × N))) : Prop :=
  ∀ G' ∈ states G B, ∀ b ∈ B, ∀ C₁ C₂,
    IsTotalLegalConfigTrail G' b C₁ → IsPerfectTrail G' b C₁ →
    IsTotalLegalConfigTrail G' b C₂ → IsPerfectTrail G' b C₂ → C₁ = C₂

/-- The degree of non-determinism of `A_B(G)`: the smallest integer `g ≥ 1` such that
`|Result(G', b)| ≤ g` for all `G' ∈ States(G, B)` and `b ∈ B` (`main.tex:530-533`). -/
public noncomputable def degreeOfNondeterminism {N : Type*} (G : WeightedGraph N)
    (B : Set (Burst (N × N))) : ℕ :=
  sInf {g : ℕ | 1 ≤ g ∧ ∀ G' ∈ states G B, ∀ b ∈ B, (result G' b).ncard ≤ g}

/-! ### Graph Determinism, Impervious Paths, Indecomposability, and Chestnuts
(`main.tex:608-652`) -/

namespace WeightedGraph

/-- Graph determinism (`def:graphDet` (I), `main.tex:613`). -/
public def IsDeterministic {N : Type*} (G : WeightedGraph N) : Prop :=
  ∀ B, IsBurstSetFor G B → AutomatonIsDeterministic G B

/-- Graph strong determinism (`def:graphDet` (II), `main.tex:614`). -/
public def IsStronglyDeterministic {N : Type*} (G : WeightedGraph N) : Prop :=
  ∀ B, IsBurstSetFor G B → AutomatonIsStronglyDeterministic G B

/-- Graph perfect determinism (`def:graphDet` (III), `main.tex:615`). -/
public def IsPerfectlyDeterministic {N : Type*} (G : WeightedGraph N) : Prop :=
  ∀ B, IsBurstSetFor G B → AutomatonIsPerfectlyDeterministic G B

/-- Strong determinism implies perfect determinism. -/
public theorem IsStronglyDeterministic.isPerfectlyDeterministic {N : Type*} {G : WeightedGraph N}
    (h : G.IsStronglyDeterministic) : G.IsPerfectlyDeterministic :=
  fun B hB G' hG' b hb C₁ C₂ hC₁ _ hC₂ _ ↦ h B hB G' hG' b hb C₁ C₂ hC₁ hC₂

/-- Strong determinism is preserved for every reachable state `G' ∈ states G B`. -/
public theorem IsStronglyDeterministic.of_mem_states {N : Type*} {G G' : WeightedGraph N}
    {B : Set (Burst (N × N))} (hdet : G.IsStronglyDeterministic) (hB : IsBurstSetFor G B)
    (hG' : G' ∈ states G B) (hgraph : G'.graph = G.graph) :
    G'.IsStronglyDeterministic := by
  intro B' hB' H hH b hb C₁ C₂ hC₁ hC₂
  have hB'_for_G : IsBurstSetFor G B' := by
    intro x hx i
    have hxi := hB' x hx i
    simpa [IsExterior, nodeDegree, vicinity, hgraph] using hxi
  have hBunion : IsBurstSetFor G (B ∪ B') := fun x hx ↦
    hx.elim (hB x) (hB'_for_G x)
  have hH_mem : H ∈ states G (B ∪ B') := mem_states_union_of_mem_states hG' hH
  exact hdet (B ∪ B') hBunion H hH_mem b (Or.inr hb) C₁ C₂ hC₁ hC₂

end WeightedGraph

/-- An undirected edge `(u, v)` is used in a configuration trail `C` (`def:usedEdge`,
`main.tex:628-631`). -/
public def IsUsedEdgeInTrail {N : Type*} {m : ℕ} (C : List (Configuration N m)) (u v : N) :
    Prop :=
  ∃ i : Fin m, IsUsedBySolitonInTrail C i u v

namespace WeightedGraph

/-- An edge `(u, v)` of `G` is impervious if it is never used in any total legal configuration
trail starting from any reachable state `G' ∈ states G B` (`def:imperv`, `main.tex:633-635`). -/
public def IsImperviousEdge {N : Type*} (G : WeightedGraph N) (u v : N) : Prop :=
  G.graph.Adj u v ∧
  ∀ B, IsBurstSetFor G B → ∀ G' ∈ states G B, ∀ b ∈ B, ∀ C,
    IsTotalLegalConfigTrail G' b C → ¬ IsUsedEdgeInTrail C u v

/-- A non-trivial simple path `p` in `G` is impervious if every edge along `p` is impervious
(`def:imperv`, `main.tex:633-635`). -/
public def IsImperviousPath {N : Type*} (G : WeightedGraph N) {n n' : N}
    (p : G.graph.Walk n n') : Prop :=
  p.IsPath ∧ 0 < p.length ∧ ∀ d ∈ p.darts, G.IsImperviousEdge d.fst d.snd

/-- A soliton graph is indecomposable if it is connected and contains no impervious path
(`def:indecomp`, `main.tex:638, 641-643`; connectedness follows `main.tex:638` and
Dassow–Jürgensen 1990 — see `README.md` `## Formalization Notes`). -/
public def IsIndecomposable {N : Type*} (G : WeightedGraph N) : Prop :=
  G.graph.Connected ∧ ∀ {n n' : N} (p : G.graph.Walk n n'), ¬ G.IsImperviousPath p

/-- Indecomposability is equivalent to connectedness together with having no impervious edges. -/
public theorem isIndecomposable_iff_no_imperviousEdge {N : Type*} (G : WeightedGraph N) :
    G.IsIndecomposable ↔ G.graph.Connected ∧ ∀ u v, ¬ G.IsImperviousEdge u v := by
  constructor
  · rintro ⟨hconn, hno⟩
    refine ⟨hconn, fun u v himp ↦ ?_⟩
    have hadj : G.graph.Adj u v := himp.1
    let p : G.graph.Walk u v := SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil
    have hpath : p.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
      (by simp [hadj.ne])
    apply hno p
    refine ⟨hpath, by simp [p], ?_⟩
    intro d hd
    simp only [p, SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_nil,
      List.mem_singleton] at hd
    rw [hd]
    exact himp
  · rintro ⟨hconn, hno⟩
    refine ⟨hconn, fun p hp ↦ ?_⟩
    rcases hp with ⟨_, hlen, hall⟩
    have hne : p.darts ≠ [] := by
      intro hnil
      have := p.length_darts
      rw [hnil] at this
      simp at this
      omega
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil p.darts hne
    exact hno d.fst d.snd (hall d hd)

/-- A chestnut is an indecomposable soliton graph consisting of a unique cycle `c` of even length
and paths leading into `c` such that (I) entry points into `c` have even distances and (II) paths
leading into `c` meet only at even distances from entry into `c` (`def:chestnut`,
`main.tex:645-652`). -/
public def IsChestnut {N : Type*} (G : WeightedGraph N) : Prop :=
  G.IsIndecomposable ∧
  ∃ (v₀ : N) (c : G.graph.Walk v₀ v₀),
    c.IsCycle ∧ Even c.length ∧
    (∀ {u : N} (c' : G.graph.Walk u u), c'.IsCycle → ∀ e, e ∈ c'.edges ↔ e ∈ c.edges) ∧
    (∀ u ∈ c.support, ∀ v ∈ c.support,
      G.nodeDegree u = 3 → G.nodeDegree v = 3 → Even (G.graph.dist u v)) ∧
    (∀ w ∉ c.support, G.nodeDegree w = 3 →
      ∀ u ∈ c.support,
        (G.graph.deleteEdges {e | e ∈ c.edges}).Reachable w u → Even (G.graph.dist w u))

end WeightedGraph

/-! ### Fundamental Invariants of Configuration Trails -/

/-- Every configuration in a configuration trail has the same underlying graph `G.graph` and
binary weights. -/
public theorem IsConfigTrail.graph_eq {N : Type*} {G : WeightedGraph N} {b : Burst (N × N)}
    {C : List (Configuration N b.length)} (hC : IsConfigTrail G b C)
    {j : ℕ} (hj : j < C.length) : (C[j]'hj).graph.graph = G.graph :=
  (hC.all_config _ (List.getElem_mem hj)).1

/-- Every configuration in a configuration trail has binary weights. -/
public theorem IsConfigTrail.isBinaryWeighted {N : Type*} {G : WeightedGraph N}
    {b : Burst (N × N)} {C : List (Configuration N b.length)} (hC : IsConfigTrail G b C)
    {j : ℕ} (hj : j < C.length) : (C[j]'hj).graph.IsBinaryWeighted :=
  (hC.all_config _ (List.getElem_mem hj)).2

/-- For every step `j ≥ 1` of a configuration trail, `C[j].pos` is a potential successor of
`C[j - 1].pos`. -/
public theorem IsConfigTrail.potentialSuccessor_step {N : Type*} {G : WeightedGraph N}
    {b : Burst (N × N)} {C : List (Configuration N b.length)} (hC : IsConfigTrail G b C)
    {j : ℕ} (hj : j < C.length) (hj1 : 1 ≤ j) :
    IsPotentialSuccessor G b (C[j - 1]'(by omega)).pos (C[j]'hj).pos := by
  rcases Nat.eq_or_lt_of_le hj1 with rfl | hj2
  · exact (hC.step_one hj).1
  · exact (hC.step_ge_two j hj hj2).2.1

/-- For every step `j ≥ 1` of a configuration trail, `C[j].graph` is the weight update of
`C[j - 1].graph`. -/
public theorem IsConfigTrail.weightUpdate_step {N : Type*} {G : WeightedGraph N}
    {b : Burst (N × N)} {C : List (Configuration N b.length)} (hC : IsConfigTrail G b C)
    {j : ℕ} (hj : j < C.length) (hj1 : 1 ≤ j) :
    IsWeightUpdate (C[j - 1]'(by omega)).graph (C[j]'hj).graph
      (C[j - 1]'(by omega)).pos (C[j]'hj).pos := by
  rcases Nat.eq_or_lt_of_le hj1 with rfl | hj2
  · exact (hC.step_one hj).2.2
  · exact (hC.step_ge_two j hj hj2).2.2.2.2.2.2

/-- If a soliton moves from `.node u` to `.node v` in one step of a configuration trail, then
`G.graph.Adj u v`. -/
public theorem IsPotentialSuccessor.adj_of_node_node {N : Type*} {G : WeightedGraph N}
    {b : Burst (N × N)} {π π' : PositionMap N b.length}
    (hp : IsPotentialSuccessor G b π π') {i : Fin b.length} {u v : N}
    (hu : π i = .node u) (hv : π' i = .node v) : G.graph.Adj u v := by
  have hi := hp i
  rw [hu] at hi
  rcases hi with ⟨w, hadj, hw⟩ | ⟨_, h0⟩
  · rw [hv] at hw
    cases hw
    exact hadj
  · rw [hv] at h0
    cases h0

/-! ### Semantic API Lemmas -/

/-- Characterization of binary-weighted graphs. -/
public theorem WeightedGraph.isBinaryWeighted_iff {N : Type*} (G : WeightedGraph N) :
    G.IsBinaryWeighted ↔ ∀ u v, G.graph.Adj u v → G.weight u v = 1 ∨ G.weight u v = 2 :=
  Iff.rfl

/-- Characterization of exterior nodes. -/
public theorem WeightedGraph.isExterior_iff {N : Type*} (G : WeightedGraph N) (n : N) :
    G.IsExterior n ↔ G.nodeDegree n = 1 :=
  Iff.rfl

/-- Characterization of interior nodes. -/
public theorem WeightedGraph.isInterior_iff {N : Type*} (G : WeightedGraph N) (n : N) :
    G.IsInterior n ↔ 1 < G.nodeDegree n :=
  Iff.rfl

/-- `nodeDegree` depends only on the underlying simple graph. -/
public theorem WeightedGraph.nodeDegree_of_graph_eq {N : Type*} {G G' : WeightedGraph N}
    (h : G'.graph = G.graph) (n : N) : G'.nodeDegree n = G.nodeDegree n := by
  simp [nodeDegree, vicinity, h]

/-- `IsExterior` depends only on the underlying simple graph. -/
public theorem WeightedGraph.isExterior_of_graph_eq {N : Type*} {G G' : WeightedGraph N}
    (h : G'.graph = G.graph) {n : N} : G'.IsExterior n ↔ G.IsExterior n := by
  simp [IsExterior, nodeDegree_of_graph_eq h]

/-- `IsInterior` depends only on the underlying simple graph. -/
public theorem WeightedGraph.isInterior_of_graph_eq {N : Type*} {G G' : WeightedGraph N}
    (h : G'.graph = G.graph) {n : N} : G'.IsInterior n ↔ G.IsInterior n := by
  simp [IsInterior, nodeDegree_of_graph_eq h]

/-- `IsBurstFor` depends only on the underlying simple graph. -/
public theorem isBurstFor_of_graph_eq {N : Type*} {G G' : WeightedGraph N}
    (h : G'.graph = G.graph) {b : Burst (N × N)} : IsBurstFor G' b ↔ IsBurstFor G b := by
  simp [IsBurstFor, WeightedGraph.isExterior_of_graph_eq h]

/-- Characterization of `IsBurstFor`. -/
public theorem isBurstFor_iff {N : Type*} (G : WeightedGraph N) (b : Burst (N × N)) :
    IsBurstFor G b ↔
      ∀ i : Fin b.length, G.IsExterior (b.symbol i).1 ∧ G.IsExterior (b.symbol i).2 :=
  Iff.rfl

/-- Characterization of `IsBurstSetFor`. -/
public theorem isBurstSetFor_iff {N : Type*} (G : WeightedGraph N) (B : Set (Burst (N × N))) :
    IsBurstSetFor G B ↔ ∀ b ∈ B, IsBurstFor G b :=
  Iff.rfl

/-- Explicit evaluation of `initialPosMap`. -/
public theorem initialPosMap_eq {N : Type*} (b : Burst (N × N)) (i : Fin b.length) :
    initialPosMap b i =
      if b.arrivalTime i = 0 then .node (b.symbol i).1 else .wait (b.arrivalTime i) := by
  rfl

/-- If `initialPosMap b i = .node v`, then `v = (b.symbol i).1` and `b.arrivalTime i = 0`. -/
public theorem initialPosMap_eq_node_iff {N : Type*} (b : Burst (N × N)) (i : Fin b.length)
    (v : N) :
    initialPosMap b i = .node v ↔ b.arrivalTime i = 0 ∧ (b.symbol i).1 = v := by
  rw [initialPosMap_eq]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Characterization of `IsFinalPosMap`. -/
public theorem isFinalPosMap_iff {N : Type*} {m : ℕ} (π : PositionMap N m) :
    IsFinalPosMap π ↔ ∀ i, π i = .wait 0 :=
  Iff.rfl

/-- Characterization of `IsPotentialSuccessor`. -/
public theorem isPotentialSuccessor_iff {N : Type*} (G : WeightedGraph N) (b : Burst (N × N))
    (π π' : PositionMap N b.length) :
    IsPotentialSuccessor G b π π' ↔
      ∀ i : Fin b.length,
        match π i with
        | .wait 0 => π' i = .wait 0
        | .wait 1 => π' i = .node (b.symbol i).1
        | .wait (t + 2) => π' i = .wait (t + 1)
        | .node v =>
          (∃ u, G.graph.Adj v u ∧ π' i = .node u) ∨ (v = (b.symbol i).2 ∧ π' i = .wait 0) :=
  Iff.rfl

/-- Characterization of `IsLiteralPotentialSuccessor`. -/
public theorem isLiteralPotentialSuccessor_iff {N : Type*} (G : WeightedGraph N)
    (b : Burst (N × N)) (π π' : PositionMap N b.length) :
    IsLiteralPotentialSuccessor G b π π' ↔
      ∀ i : Fin b.length,
        match π i with
        | .wait 0 => π' i = .wait 0
        | .wait 1 => π' i = .node (b.symbol i).1
        | .wait (t + 2) => π' i = .wait (t + 1)
        | .node v =>
          (v ≠ (b.symbol i).2 ∧ ∃ u, G.graph.Adj v u ∧ π' i = .node u) ∨
          (v = (b.symbol i).2 ∧ π' i = .wait 0) :=
  Iff.rfl

/-- Characterization of `IsConfigurationFor`. -/
public theorem isConfigurationFor_iff {N : Type*} (G : WeightedGraph N) {m : ℕ}
    (c : Configuration N m) :
    IsConfigurationFor G c ↔ c.graph.graph = G.graph ∧ c.graph.IsBinaryWeighted :=
  Iff.rfl

/-- Characterization of `IsWeightUpdate`. -/
public theorem isWeightUpdate_iff {N : Type*} {m : ℕ} (G G' : WeightedGraph N)
    (π π' : PositionMap N m) :
    IsWeightUpdate G G' π π' ↔
      G'.graph = G.graph ∧
      ∀ u v,
        (((∃ i : Fin m, (π i = .node u ∧ π' i = .node v) ∨ (π i = .node v ∧ π' i = .node u)) ∧
          G.graph.Adj u v) → G'.weight u v = 3 - G.weight u v) ∧
        (¬ ((∃ i : Fin m, (π i = .node u ∧ π' i = .node v) ∨ (π i = .node v ∧ π' i = .node u)) ∧
          G.graph.Adj u v) → G'.weight u v = G.weight u v) :=
  Iff.rfl

/-- Characterization of `IsLegalTrail`. -/
public theorem isLegalTrail_iff {N : Type*} {m : ℕ} (G : WeightedGraph N)
    (C : List (Configuration N m)) :
    IsLegalTrail G C ↔
      ∀ (j : ℕ) (hj : j < C.length), 1 ≤ j →
        (∀ i i' v, i ≠ i' → (C[j - 1]'(by omega)).pos i = .node v →
          (C[j - 1]'(by omega)).pos i' = .node v → (C[j]'hj).pos i ≠ (C[j]'hj).pos i') ∧
        (∀ i i' u v, (C[j - 1]'(by omega)).pos i = .node u →
          (C[j - 1]'(by omega)).pos i' = .node v → G.graph.Adj u v →
          (C[j]'hj).pos i ≠ .node v ∨ (C[j]'hj).pos i' ≠ .node u) :=
  Iff.rfl

/-- Characterization of `IsTotalTrail`. -/
public theorem isTotalTrail_iff {N : Type*} {m : ℕ} (C : List (Configuration N m)) :
    IsTotalTrail C ↔ ∃ h : C ≠ [], IsFinalPosMap (C.getLast h).pos :=
  Iff.rfl

/-- Characterization of `IsTotalLegalConfigTrail`. -/
public theorem isTotalLegalConfigTrail_iff {N : Type*} (G : WeightedGraph N) (b : Burst (N × N))
    (C : List (Configuration N b.length)) :
    IsTotalLegalConfigTrail G b C ↔ IsConfigTrail G b C ∧ IsLegalTrail G C ∧ IsTotalTrail C :=
  Iff.rfl

/-- Membership characterization for `result`. -/
public theorem mem_result_iff {N : Type*} (G G' : WeightedGraph N) (b : Burst (N × N)) :
    G' ∈ result G b ↔
      ∃ C, IsTotalLegalConfigTrail G b C ∧ ∃ h : C ≠ [], (C.getLast h).graph = G' :=
  Iff.rfl

/-- Membership characterization for `resultOfSet`. -/
public theorem mem_resultOfSet_iff {N : Type*} (G G' : WeightedGraph N)
    (B : Set (Burst (N × N))) :
    G' ∈ resultOfSet G B ↔ ∃ b ∈ B, G' ∈ result G b := by
  simp [resultOfSet]

/-- Base-case membership characterization for `resultIter`. -/
public theorem mem_resultIter_zero_iff {N : Type*} (G G' : WeightedGraph N)
    (B : Set (Burst (N × N))) :
    G' ∈ resultIter G B 0 ↔ G' = G :=
  Iff.rfl

/-- Inductive-step membership characterization for `resultIter`. -/
public theorem mem_resultIter_succ_iff {N : Type*} (G G' : WeightedGraph N)
    (B : Set (Burst (N × N))) (i : ℕ) :
    G' ∈ resultIter G B (i + 1) ↔ ∃ G₀ ∈ resultIter G B i, ∃ b ∈ B, G' ∈ result G₀ b := by
  simp [resultIter, resultOfSet]

/-- Membership characterization for `states`. -/
public theorem mem_states_iff {N : Type*} (G G' : WeightedGraph N) (B : Set (Burst (N × N))) :
    G' ∈ states G B ↔ ∃ i, G' ∈ resultIter G B i :=
  Set.mem_iUnion

/-- Induction principle for membership in `states G B`. -/
public theorem states_induction {N : Type*} {G : WeightedGraph N} {B : Set (Burst (N × N))}
    {P : WeightedGraph N → Prop} (hbase : P G)
    (hstep : ∀ G₀, P G₀ → ∀ b ∈ B, ∀ G₁, G₁ ∈ result G₀ b → P G₁)
    {G' : WeightedGraph N} (hG' : G' ∈ states G B) : P G' := by
  rcases Set.mem_iUnion.mp hG' with ⟨i, hi⟩
  clear hG'
  induction i generalizing G' with
  | zero =>
    rw [mem_resultIter_zero_iff] at hi
    exact hi ▸ hbase
  | succ i ih =>
    rcases (mem_resultIter_succ_iff G G' B i).mp hi with ⟨G₀, hG₀, b, hb, hmem⟩
    exact hstep G₀ (ih hG₀) b hb G' hmem

/-- Characterization of `AutomatonIsStronglyDeterministic`. -/
public theorem automatonIsStronglyDeterministic_iff {N : Type*} (G : WeightedGraph N)
    (B : Set (Burst (N × N))) :
    AutomatonIsStronglyDeterministic G B ↔
      ∀ G' ∈ states G B, ∀ b ∈ B, ∀ C₁ C₂,
        IsTotalLegalConfigTrail G' b C₁ → IsTotalLegalConfigTrail G' b C₂ → C₁ = C₂ :=
  Iff.rfl

/-- Characterization of `AutomatonIsPerfectlyDeterministic`. -/
public theorem automatonIsPerfectlyDeterministic_iff {N : Type*} (G : WeightedGraph N)
    (B : Set (Burst (N × N))) :
    AutomatonIsPerfectlyDeterministic G B ↔
      ∀ G' ∈ states G B, ∀ b ∈ B, ∀ C₁ C₂,
        IsTotalLegalConfigTrail G' b C₁ → IsPerfectTrail G' b C₁ →
        IsTotalLegalConfigTrail G' b C₂ → IsPerfectTrail G' b C₂ → C₁ = C₂ :=
  Iff.rfl

/-- Characterization of `WeightedGraph.IsStronglyDeterministic`. -/
public theorem WeightedGraph.isStronglyDeterministic_iff {N : Type*} (G : WeightedGraph N) :
    G.IsStronglyDeterministic ↔
      ∀ B, IsBurstSetFor G B → AutomatonIsStronglyDeterministic G B :=
  Iff.rfl

/-- Characterization of `WeightedGraph.IsPerfectlyDeterministic`. -/
public theorem WeightedGraph.isPerfectlyDeterministic_iff {N : Type*} (G : WeightedGraph N) :
    G.IsPerfectlyDeterministic ↔
      ∀ B, IsBurstSetFor G B → AutomatonIsPerfectlyDeterministic G B :=
  Iff.rfl

/-- Characterization of `IsUsedEdgeInTrail`. -/
public theorem isUsedEdgeInTrail_iff {N : Type*} {m : ℕ} (C : List (Configuration N m))
    (u v : N) :
    IsUsedEdgeInTrail C u v ↔
      ∃ (i : Fin m) (j : ℕ) (hj : j < C.length), 1 ≤ j ∧
        (((C[j - 1]'(by omega)).pos i = .node u ∧ (C[j]'hj).pos i = .node v) ∨
         ((C[j - 1]'(by omega)).pos i = .node v ∧ (C[j]'hj).pos i = .node u)) :=
  Iff.rfl

/-- Characterization of `WeightedGraph.IsImperviousEdge`. -/
public theorem WeightedGraph.isImperviousEdge_iff {N : Type*} (G : WeightedGraph N) (u v : N) :
    G.IsImperviousEdge u v ↔
      G.graph.Adj u v ∧
      ∀ B, IsBurstSetFor G B → ∀ G' ∈ states G B, ∀ b ∈ B, ∀ C,
        IsTotalLegalConfigTrail G' b C → ¬ IsUsedEdgeInTrail C u v :=
  Iff.rfl

/-- Characterization of `WeightedGraph.IsChestnut`. -/
public theorem WeightedGraph.isChestnut_iff {N : Type*} (G : WeightedGraph N) :
    G.IsChestnut ↔
      G.IsIndecomposable ∧
      ∃ (v₀ : N) (c : G.graph.Walk v₀ v₀),
        c.IsCycle ∧ Even c.length ∧
        (∀ {u : N} (c' : G.graph.Walk u u), c'.IsCycle → ∀ e, e ∈ c'.edges ↔ e ∈ c.edges) ∧
        (∀ u ∈ c.support, ∀ v ∈ c.support,
          G.nodeDegree u = 3 → G.nodeDegree v = 3 → Even (G.graph.dist u v)) ∧
        (∀ w ∉ c.support, G.nodeDegree w = 3 →
          ∀ u ∈ c.support,
            (G.graph.deleteEdges {e | e ∈ c.edges}).Reachable w u → Even (G.graph.dist w u)) :=
  Iff.rfl

/-- `degreeOfNondeterminism` as `sInf` of upper bounds `≥ 1`. -/
public theorem degreeOfNondeterminism_eq_sInf {N : Type*} (G : WeightedGraph N)
    (B : Set (Burst (N × N))) :
    degreeOfNondeterminism G B =
      sInf {g : ℕ | 1 ≤ g ∧ ∀ G' ∈ states G B, ∀ b ∈ B, (result G' b).ncard ≤ g} := by
  rfl

end Papers.arxiv_2409_06969

end
