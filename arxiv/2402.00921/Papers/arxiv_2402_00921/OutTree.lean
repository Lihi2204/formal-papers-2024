module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Allocation of
   Indivisible Items with a Common Preference Graph: Minimizing Total Dissatisfaction",
   arXiv:2402.00921, https://arxiv.org/abs/2402.00921. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2402_00921.Preliminaries
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Polyforests, Polytrees, Out-Trees (Observation 12), Modular Intervals, and Example 2

Foundational tree/acyclicity lemmas, Observation `th:same-tree-const-MINSUM` for out-trees,
cyclic modular intervals `[a, b]_k`, and Example `ex:diss` (Figure `fig:polytree`) from
`arXiv:2402.00921`.

## Main definitions

* `Papers.arxiv_2402_00921.IsPolyforest`, `IsPolytree`, `IsOutTree`: polyforests, polytrees,
  and out-trees rooted at `r`.
* `Papers.arxiv_2402_00921.SetConnected`, `AvoidWalk`: induced connectedness and vertex-avoiding
  undirected walks in `underlying G`.
* `Papers.arxiv_2402_00921.outTreeDepth`, `outTreeAllocation`: level-by-depth optimal allocation
  on out-trees.
* `Papers.arxiv_2402_00921.modRange`, `cyclicInterval`: modular consecutive agent subsets and
  cyclic intervals `[a, b]_k ⊆ Fin k`.
* `Papers.arxiv_2402_00921.examplePolytree`, `exampleAllocation`: the 8-vertex polytree and
  3-agent allocation of Example `ex:diss`.

## Main results

* `Papers.arxiv_2402_00921.isGood_iff_card_dominatingAgents`: cardinality characterization of
  good allocations.
* `Papers.arxiv_2402_00921.outTreeAllocation_isGood`, `outTreeAllocation_isOptimal`
  (Observation `th:same-tree-const-MINSUM`): level-by-depth allocation is good and optimal on
  every finite out-tree.
* `Papers.arxiv_2402_00921.modRange_eq_cyclicInterval`, `card_modRange`: algebraic identities
  for cyclic intervals `[a, b]_k`.
* `Papers.arxiv_2402_00921.examplePolytree_isPolytree`,
  `examplePolytree_dissatisfactions_base`: verification of Example `ex:diss` (`δ(a₁) = 2`,
  `δ(a₂) = 5`, `δ(a₃) = 4`).

## References

* N. Chiarelli, C. Dallard, A. Darmann, S. Lendl, M. Milanič, P. Muršič, U. Pferschy,
  *Allocation of Indivisible Items with a Common Preference Graph: Minimizing Total
  Dissatisfaction*, arXiv:2402.00921.
-/

public section

namespace Papers.arxiv_2402_00921

open Relation

/-! ### Cardinality characterization of good allocations -/

/-- An allocation `π` is good iff every vertex `v` is dominated by exactly `min(|K|, |pred[v]|)`
agents. -/
theorem isGood_iff_card_dominatingAgents {V K : Type*} [Fintype V] [Fintype K]
    {G : Digraph V} {π : Allocation V K} :
    IsGood G π ↔
      ∀ v : V, (dominatingAgents G π v).card = min (Fintype.card K) (predClosed G v).card := by
  rw [isGood_iff]
  refine forall_congr' fun v => ?_
  rw [← card_dominatingAgents_eq_card_predClosed_iff G π v]
  have hleK : (dominatingAgents G π v).card ≤ Fintype.card K := by
    simpa [Finset.card_univ] using Finset.card_le_univ (dominatingAgents G π v)
  have hleP : (dominatingAgents G π v).card ≤ (predClosed G v).card :=
    card_dominatingAgents_le_card_predClosed G π v
  have hall_iff : (∀ i : K, agentDominates G π i v) ↔
      (dominatingAgents G π v).card = Fintype.card K := by
    rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
    simp only [mem_dominatingAgents]
  rw [hall_iff]
  omega

/-! ### Graph classes and acyclic underlying-graph lemmas -/

/-- A directed graph is a *polyforest* if it is a DAG whose underlying undirected graph is
acyclic. -/
def IsPolyforest {V : Type*} (G : Digraph V) : Prop :=
  IsDAG G ∧ (underlying G).IsAcyclic

theorem isPolyforest_iff {V : Type*} {G : Digraph V} :
    IsPolyforest G ↔ IsDAG G ∧ (underlying G).IsAcyclic := by rfl

theorem IsPolyforest.isDAG {V : Type*} {G : Digraph V} (h : IsPolyforest G) : IsDAG G := h.1

theorem IsPolyforest.isAcyclic {V : Type*} {G : Digraph V} (h : IsPolyforest G) :
    (underlying G).IsAcyclic := h.2

/-- A directed graph is a *polytree* if it is a DAG whose underlying undirected graph is a
tree. -/
def IsPolytree {V : Type*} (G : Digraph V) : Prop :=
  IsDAG G ∧ (underlying G).IsTree

theorem isPolytree_iff {V : Type*} {G : Digraph V} :
    IsPolytree G ↔ IsDAG G ∧ (underlying G).IsTree := by rfl

theorem IsPolytree.isDAG {V : Type*} {G : Digraph V} (h : IsPolytree G) : IsDAG G := h.1

theorem IsPolytree.isTree {V : Type*} {G : Digraph V} (h : IsPolytree G) :
    (underlying G).IsTree := h.2

theorem IsPolytree.isPolyforest {V : Type*} {G : Digraph V} (h : IsPolytree G) :
    IsPolyforest G :=
  ⟨h.1, h.2.isAcyclic⟩

/-- A directed graph is an *out-tree* rooted at `r` if it is a polytree in which `r` dominates
every vertex. -/
def IsOutTree {V : Type*} (G : Digraph V) (r : V) : Prop :=
  IsPolytree G ∧ ∀ v : V, ReflTransGen G.Adj r v

theorem isOutTree_iff {V : Type*} {G : Digraph V} {r : V} :
    IsOutTree G r ↔ IsPolytree G ∧ ∀ v : V, ReflTransGen G.Adj r v := by rfl

/-- `SetConnected H S` asserts that the subset `S` induces a connected subgraph of `H`. -/
def SetConnected {V : Type*} (H : SimpleGraph V) (S : Set V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∃ p : H.Walk a b, ∀ x ∈ p.support, x ∈ S

theorem setConnected_iff {V : Type*} {H : SimpleGraph V} {S : Set V} :
    SetConnected H S ↔ ∀ a ∈ S, ∀ b ∈ S, ∃ p : H.Walk a b, ∀ x ∈ p.support, x ∈ S := by rfl

/-- `AvoidWalk G v u z` asserts that there is an undirected walk in `underlying G` from `u` to `z`
not passing through `v`. -/
def AvoidWalk {V : Type*} (G : Digraph V) (v u z : V) : Prop :=
  ∃ p : (underlying G).Walk u z, v ∉ p.support

theorem avoidWalk_iff {V : Type*} {G : Digraph V} {v u z : V} :
    AvoidWalk G v u z ↔ ∃ p : (underlying G).Walk u z, v ∉ p.support := by rfl

section TreeLemmas

variable {V : Type*} {G : Digraph V}

private theorem mem_support_append_or {H : SimpleGraph V} {a b c : V}
    {p : H.Walk a b} {q : H.Walk b c} {x : V} (hx : x ∈ (p.append q).support) :
    x ∈ p.support ∨ x ∈ q.support := by
  rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
  rcases hx with hp | hqt
  · exact Or.inl hp
  · exact Or.inr (List.mem_of_mem_tail hqt)

theorem walk_of_reflTransGen (hG : IsDAG G) {a b : V} (h : ReflTransGen G.Adj a b) :
    ∃ p : (underlying G).Walk a b,
      ∀ x ∈ p.support, ReflTransGen G.Adj a x ∧ ReflTransGen G.Adj x b := by
  induction h with
  | refl =>
    exact ⟨SimpleGraph.Walk.nil, fun x hx => by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      subst hx; exact ⟨ReflTransGen.refl, ReflTransGen.refl⟩⟩
  | @tail c d hac hcd ih =>
    obtain ⟨p, hp⟩ := ih
    have hadj : (underlying G).Adj c d := underlying_adj.mpr ⟨hG.ne_of_adj hcd, Or.inl hcd⟩
    refine ⟨p.concat hadj, fun x hx => ?_⟩
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hx
    rcases hx with hxp | rfl
    · exact ⟨(hp x hxp).1, ReflTransGen.tail (hp x hxp).2 hcd⟩
    · exact ⟨ReflTransGen.tail hac hcd, ReflTransGen.refl⟩

theorem avoidWalk_of_predClosed [Fintype V] (hG : IsDAG G) {u v w : V} (huv : G.Adj u v)
    (hw : w ∈ predClosed G u) : AvoidWalk G v u w := by
  obtain ⟨p, hp⟩ := walk_of_reflTransGen hG ((mem_predClosed G).mp hw)
  refine ⟨p.reverse, fun hv => ?_⟩
  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
  have hvu : ReflTransGen G.Adj v u := (hp v hv).2
  exact (isDAG_iff.mp hG) v (TransGen.tail' hvu huv)

theorem avoidWalk_of_succClosed [Fintype V] (hG : IsDAG G) {u v w : V} (huv : G.Adj v u)
    (hw : w ∈ succClosed G u) : AvoidWalk G v u w := by
  obtain ⟨p, hp⟩ := walk_of_reflTransGen hG ((mem_succClosed G).mp hw)
  refine ⟨p, fun hv => ?_⟩
  have huv' : ReflTransGen G.Adj u v := (hp v hv).1
  exact (isDAG_iff.mp hG) v (TransGen.head' huv huv')

theorem not_avoidWalk_of_ne_adj (hA : (underlying G).IsAcyclic) {v u₁ u₂ : V}
    (h1 : (underlying G).Adj u₁ v) (h2 : (underlying G).Adj u₂ v) (hne : u₁ ≠ u₂) :
    ¬ AvoidWalk G v u₁ u₂ := by
  classical
  rintro ⟨p, hv⟩
  let q : (underlying G).Path u₁ u₂ := p.toPath
  have hqv : v ∉ q.1.support := fun h => hv (SimpleGraph.Walk.support_toPath_subset_support p h)
  have hpath1 : (SimpleGraph.Walk.cons h1.symm q.1).IsPath :=
    SimpleGraph.Walk.IsPath.cons q.2 hqv
  have hpath2 : (SimpleGraph.Walk.cons h2.symm SimpleGraph.Walk.nil).IsPath :=
    SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [h2.ne'])
  have heq : (⟨SimpleGraph.Walk.cons h1.symm q.1, hpath1⟩ : (underlying G).Path v u₂) =
      ⟨SimpleGraph.Walk.cons h2.symm SimpleGraph.Walk.nil, hpath2⟩ :=
    (hA.subsingleton_path v u₂).elim _ _
  have hsnd : u₁ = u₂ := by
    have h := congrArg (fun r : (underlying G).Path v u₂ => r.1.snd) heq
    simpa [SimpleGraph.Walk.snd] using h
  exact hne hsnd

theorem avoidWalk_disjoint_of_connected (hA : (underlying G).IsAcyclic) {S : Set V}
    (hS : SetConnected (underlying G) S) {v u z : V}
    (hv : v ∈ S) (hu : u ∉ S) (huv : (underlying G).Adj u v) (hz : z ∈ S) :
    ¬ AvoidWalk G v u z := by
  classical
  rintro ⟨p, hpv⟩
  obtain ⟨q, hqS⟩ := hS v hv z hz
  let q' : (underlying G).Path v z := q.toPath
  have hqu : u ∉ q'.1.support := fun h =>
    hu (hqS u (SimpleGraph.Walk.support_toPath_subset_support q h))
  have hpath1 : (SimpleGraph.Walk.cons huv q'.1).IsPath :=
    SimpleGraph.Walk.IsPath.cons q'.2 hqu
  let p' : (underlying G).Path u z := p.toPath
  have heq : (⟨SimpleGraph.Walk.cons huv q'.1, hpath1⟩ : (underlying G).Path u z) = p' :=
    (hA.subsingleton_path u z).elim _ _
  have hv2 : v ∈ p'.1.support := by
    rw [← heq]
    simp [SimpleGraph.Walk.start_mem_support]
  exact hpv (SimpleGraph.Walk.support_toPath_subset_support p hv2)

theorem unique_neighbor_in_connected (hA : (underlying G).IsAcyclic) {S : Set V}
    (hS : SetConnected (underlying G) S) {v u w : V}
    (hv : v ∈ S) (hu : u ∉ S) (huv : (underlying G).Adj u v)
    (hw : w ∈ S) (huw : (underlying G).Adj u w) : w = v := by
  by_contra hne
  have haw : AvoidWalk G v u w := ⟨SimpleGraph.Walk.cons huw SimpleGraph.Walk.nil, by
    simp [huv.ne', Ne.symm hne]⟩
  exact avoidWalk_disjoint_of_connected hA hS hv hu huv hw haw

theorem predClosed_disjoint_of_inNeighbors [Fintype V] (hF : IsPolyforest G) {v u₁ u₂ : V}
    (h1 : G.Adj u₁ v) (h2 : G.Adj u₂ v) (hne : u₁ ≠ u₂) :
    Disjoint (predClosed G u₁) (predClosed G u₂) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  obtain ⟨p1, hp1⟩ := avoidWalk_of_predClosed hF.1 h1 hw1
  obtain ⟨p2, hp2⟩ := avoidWalk_of_predClosed hF.1 h2 hw2
  have hwalk : AvoidWalk G v u₁ u₂ := ⟨p1.append p2.reverse, fun hv => by
    rcases mem_support_append_or hv with h | h
    · exact hp1 h
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h
      exact hp2 h⟩
  exact not_avoidWalk_of_ne_adj hF.2
    (underlying_adj.mpr ⟨hF.1.ne_of_adj h1, Or.inl h1⟩)
    (underlying_adj.mpr ⟨hF.1.ne_of_adj h2, Or.inl h2⟩) hne hwalk

theorem card_pred_eq_sum_inNeighbors [Fintype V] (hF : IsPolyforest G) (v : V) :
    (pred G v).card = ∑ u ∈ inNeighbors G v, (predClosed G u).card := by
  classical
  rw [pred_eq_biUnion_inNeighbors G hF.1 v, Finset.card_biUnion]
  intro u₁ hu₁ u₂ hu₂ hne
  exact predClosed_disjoint_of_inNeighbors hF
    ((mem_inNeighbors G).mp hu₁) ((mem_inNeighbors G).mp hu₂) hne

theorem setConnected_insert_of_adj {H : SimpleGraph V} {S : Set V} (hS : SetConnected H S)
    {v u : V} (hv : v ∈ S) (huv : H.Adj v u) : SetConnected H (insert u S) := by
  intro a ha b hb
  rcases Set.mem_insert_iff.mp ha with rfl | haS <;>
  rcases Set.mem_insert_iff.mp hb with rfl | hbS
  · exact ⟨SimpleGraph.Walk.nil, fun x hx => by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx; subst hx; left; rfl⟩
  · obtain ⟨p, hp⟩ := hS v hv b hbS
    exact ⟨SimpleGraph.Walk.cons huv.symm p, fun x hx => by
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact Or.inl rfl
      · exact Or.inr (hp x hx')⟩
  · obtain ⟨p, hp⟩ := hS a haS v hv
    exact ⟨p.concat huv, fun x hx => by
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx' | rfl
      · exact Or.inr (hp x hx')
      · exact Or.inl rfl⟩
  · obtain ⟨p, hp⟩ := hS a haS b hbS
    exact ⟨p, fun x hx => Or.inr (hp x hx)⟩

theorem setConnected_union_star {H : SimpleGraph V} {S T : Set V} (hS : SetConnected H S)
    {v : V} (hv : v ∈ S) (hT : ∀ u ∈ T, H.Adj v u) : SetConnected H (S ∪ T) := by
  have hwalk_v : ∀ a ∈ S ∪ T, ∃ p : H.Walk a v, ∀ x ∈ p.support, x ∈ S ∪ T := by
    intro a ha
    rcases ha with haS | haT
    · obtain ⟨p, hp⟩ := hS a haS v hv
      exact ⟨p, fun x hx => Or.inl (hp x hx)⟩
    · exact ⟨SimpleGraph.Walk.cons (hT a haT).symm SimpleGraph.Walk.nil, fun x hx => by
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Or.inr haT
        · exact Or.inl hv⟩
  intro a ha b hb
  obtain ⟨p, hp⟩ := hwalk_v a ha
  obtain ⟨q, hq⟩ := hwalk_v b hb
  refine ⟨p.append q.reverse, fun x hx => ?_⟩
  rcases mem_support_append_or hx with h | h
  · exact hp x h
  · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h
    exact hq x h

end TreeLemmas

/-! ### Out-trees (Observation `th:same-tree-const-MINSUM`) -/

section OutTree

variable {V : Type*} {G : Digraph V} {r : V}

theorem isOutTree_isSource (hT : IsOutTree G r) : IsSource G r := by
  rw [isSource_iff]
  intro u hur
  exact (isDAG_iff.mp hT.1.1) r (TransGen.tail' (hT.2 u) hur)

theorem isOutTree_unique_inNeighbor [Finite V] (hT : IsOutTree G r) {v u₁ u₂ : V}
    (h1 : G.Adj u₁ v) (h2 : G.Adj u₂ v) : u₁ = u₂ := by
  have _ : Fintype V := Fintype.ofFinite V
  by_contra hne
  have hdisj := predClosed_disjoint_of_inNeighbors hT.1.isPolyforest h1 h2 hne
  exact Finset.disjoint_left.mp hdisj ((mem_predClosed G).mpr (hT.2 u₁))
    ((mem_predClosed G).mpr (hT.2 u₂))

variable [Fintype V]

theorem isOutTree_pred_eq_predClosed (hT : IsOutTree G r) {u v : V} (huv : G.Adj u v) :
    pred G v = predClosed G u := by
  classical
  rw [pred_eq_biUnion_inNeighbors G hT.1.1 v]
  have hin : inNeighbors G v = {u} := by
    ext w
    simp only [mem_inNeighbors, Finset.mem_singleton]
    exact ⟨fun hw => isOutTree_unique_inNeighbor hT hw huv, fun hw => hw ▸ huv⟩
  rw [hin, Finset.singleton_biUnion]

/-- Depth of a vertex `v` in an out-tree: the number of strict predecessors `|pred(v)|`, equal to
the length of the unique directed path from the root to `v`. -/
noncomputable def outTreeDepth (G : Digraph V) (v : V) : ℕ :=
  (pred G v).card

theorem outTreeDepth_root (hT : IsOutTree G r) : outTreeDepth G r = 0 := by
  have hsrc := isSource_iff.mp (isOutTree_isSource hT)
  have hp : pred G r = ∅ := by
    ext u
    simp only [mem_pred_of_isDAG G hT.1.1, Finset.notMem_empty, iff_false]
    intro h
    cases h with
    | single e => exact hsrc u e
    | tail _ e => exact hsrc _ e
  simp [outTreeDepth, hp]

theorem outTreeDepth_succ (hT : IsOutTree G r) {u v : V} (huv : G.Adj u v) :
    outTreeDepth G v = outTreeDepth G u + 1 := by
  rw [outTreeDepth, isOutTree_pred_eq_predClosed hT huv, card_predClosed, outTreeDepth]

theorem outTree_exists_predClosed_with_depth (hT : IsOutTree G r) (v : V) :
    ∀ d ≤ outTreeDepth G v, ∃ w ∈ predClosed G v, outTreeDepth G w = d := by
  have hpath : ∀ w : V, ReflTransGen G.Adj r w →
      ∀ d ≤ outTreeDepth G w, ∃ x ∈ predClosed G w, outTreeDepth G x = d := by
    intro w h
    induction h with
    | refl =>
      intro d hd
      rw [outTreeDepth_root hT] at hd
      have hd0 : d = 0 := by omega
      subst hd0
      exact ⟨r, self_mem_predClosed G r, outTreeDepth_root hT⟩
    | @tail a b hra hab ih =>
      intro d hd
      rw [outTreeDepth_succ hT hab] at hd
      by_cases htop : d = outTreeDepth G a + 1
      · exact ⟨b, self_mem_predClosed G b, by rw [outTreeDepth_succ hT hab, htop]⟩
      · obtain ⟨x, hxa, hxd⟩ := ih d (by omega)
        exact ⟨x, predClosed_subset_of_reflTransGen G (ReflTransGen.single hab) hxa, hxd⟩
  exact hpath v (hT.2 v)

/-- Level-by-depth allocation for an out-tree `G` and `k` agents (Observation
`th:same-tree-const-MINSUM`): assigns each vertex `v` of depth `d < k` to agent `d`. -/
noncomputable def outTreeAllocation (G : Digraph V) (k : ℕ) : Allocation V (Fin k) :=
  Allocation.ofLabeling fun v =>
    if h : outTreeDepth G v < k then some ⟨outTreeDepth G v, h⟩ else none

theorem outTreeAllocation_toLabeling (G : Digraph V) (k : ℕ) (v : V) :
    (outTreeAllocation G k).toLabeling v =
      if h : outTreeDepth G v < k then some ⟨outTreeDepth G v, h⟩ else none := by
  simp [outTreeAllocation, Allocation.toLabeling_ofLabeling]

/-- **Observation `th:same-tree-const-MINSUM` (goodness)**: `outTreeAllocation G k` is a good
allocation on every finite out-tree `G`. -/
theorem outTreeAllocation_isGood (hT : IsOutTree G r) (k : ℕ) :
    IsGood G (outTreeAllocation G k) := by
  rw [isGood_iff_card_dominatingAgents]
  intro v
  have hdom_mem : ∀ i : Fin k, i ∈ dominatingAgents G (outTreeAllocation G k) v ↔
      i.val ≤ outTreeDepth G v := by
    intro i
    rw [mem_dominatingAgents, agentDominates_iff_predClosed]
    constructor
    · rintro ⟨w, hw, hlab⟩
      simp only [outTreeAllocation, Allocation.toLabeling_ofLabeling] at hlab
      split_ifs at hlab with hlt
      · have hi : i.val = outTreeDepth G w := congrArg Fin.val (Option.some.inj hlab).symm
        rw [hi, outTreeDepth, outTreeDepth]
        have hsub : predClosed G w ⊆ predClosed G v :=
          predClosed_subset_of_reflTransGen G ((mem_predClosed G).mp hw)
        have hcard := Finset.card_le_card hsub
        rw [card_predClosed, card_predClosed] at hcard
        omega
    · intro hle
      obtain ⟨w, hw, hwd⟩ := outTree_exists_predClosed_with_depth hT v i.val hle
      refine ⟨w, hw, ?_⟩
      simp only [outTreeAllocation, Allocation.toLabeling_ofLabeling]
      have hlt : outTreeDepth G w < k := hwd ▸ i.isLt
      simp only [hlt, ↓reduceDIte]
      exact congrArg some (Fin.ext hwd)
  rw [Fintype.card_fin]
  have hcard : (dominatingAgents G (outTreeAllocation G k) v).card =
      (Finset.range (min k (predClosed G v).card)).card := by
    refine Finset.card_nbij Fin.val (fun i hi => ?_) (fun _ _ _ _ h => Fin.ext h) ?_
    · rw [Finset.mem_coe, Finset.mem_range, card_predClosed, ← outTreeDepth]
      have h1 := (hdom_mem i).mp (Finset.mem_coe.mp hi)
      have h2 := i.isLt
      omega
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_range] at hm
      have hmk : m < k := (lt_min_iff.mp hm).1
      have hmp : m < (predClosed G v).card := (lt_min_iff.mp hm).2
      rw [card_predClosed, ← outTreeDepth] at hmp
      exact ⟨⟨m, hmk⟩, Finset.mem_coe.mpr ((hdom_mem ⟨m, hmk⟩).mpr (by dsimp; omega)), rfl⟩
  rw [hcard, Finset.card_range]

/-- **Observation `th:same-tree-const-MINSUM` (optimality)**: `outTreeAllocation G k` is optimal
on every finite out-tree `G`. -/
theorem outTreeAllocation_isOptimal (hT : IsOutTree G r) (k : ℕ) :
    IsOptimal G (outTreeAllocation G k) :=
  (outTreeAllocation_isGood hT k).isOptimal

end OutTree

/-! ### Modular intervals and cyclic intervals `[a, b]_k` -/

section ModularIntervals

/-- Modular consecutive agent range `{ (b + r) mod k | 0 ≤ r < m } ⊆ Fin k`. -/
def modRange (k : ℕ) (hk : 0 < k) (b : Fin k) (m : ℕ) : Finset (Fin k) :=
  (Finset.range m).image fun r => ⟨(b.val + r) % k, Nat.mod_lt _ hk⟩

theorem mem_modRange {k : ℕ} {hk : 0 < k} {b j : Fin k} {m : ℕ} :
    j ∈ modRange k hk b m ↔ ∃ r < m, (b.val + r) % k = j.val := by
  simp only [modRange, Finset.mem_image, Finset.mem_range, Fin.ext_iff]

theorem modRange_zero {k : ℕ} (hk : 0 < k) (b : Fin k) : modRange k hk b 0 = ∅ := by
  simp [modRange]

theorem modRange_succ {k : ℕ} (hk : 0 < k) (b : Fin k) (m : ℕ) :
    modRange k hk b (m + 1) =
      insert ⟨(b.val + m) % k, Nat.mod_lt _ hk⟩ (modRange k hk b m) := by
  simp [modRange, Finset.range_add_one, Finset.image_insert]

theorem modRange_add {k : ℕ} (hk : 0 < k) (b : Fin k) (m₁ m₂ : ℕ) :
    modRange k hk b (m₁ + m₂) =
      modRange k hk b m₁ ∪ modRange k hk ⟨(b.val + m₁) % k, Nat.mod_lt _ hk⟩ m₂ := by
  ext j
  simp only [mem_modRange, Finset.mem_union]
  constructor
  · rintro ⟨r, hr, hmod⟩
    by_cases h1 : r < m₁
    · exact Or.inl ⟨r, h1, hmod⟩
    · refine Or.inr ⟨r - m₁, by omega, ?_⟩
      have hmod' : ((b.val + m₁) % k + (r - m₁)) % k = (b.val + r) % k := by
        rw [Nat.mod_add_mod]
        congr 1; omega
      rw [hmod', hmod]
  · rintro (⟨r, hr, hmod⟩ | ⟨r, hr, hmod⟩)
    · exact ⟨r, by omega, hmod⟩
    · refine ⟨m₁ + r, by omega, ?_⟩
      have hmod' : (b.val + (m₁ + r)) % k = ((b.val + m₁) % k + r) % k := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [hmod', hmod]

theorem modRange_eq_univ_of_le {k : ℕ} (hk : 0 < k) (b : Fin k) {m : ℕ} (hm : k ≤ m) :
    modRange k hk b m = Finset.univ := by
  ext j
  simp only [mem_modRange, Finset.mem_univ, iff_true]
  refine ⟨(j.val + k - b.val) % k, (Nat.mod_lt _ hk).trans_le hm, ?_⟩
  have hb := b.isLt
  have hj := j.isLt
  rw [Nat.add_mod_mod]
  have h1 : b.val + (j.val + k - b.val) = j.val + k := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

theorem card_modRange {k : ℕ} (hk : 0 < k) (b : Fin k) (m : ℕ) :
    (modRange k hk b m).card = min k m := by
  by_cases hm : m ≤ k
  · rw [min_eq_right hm, modRange, Finset.card_image_of_injOn, Finset.card_range]
    intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    have hval : (b.val + r₁) % k = (b.val + r₂) % k := congrArg Fin.val heq
    have hb := b.isLt
    have hmod : ∀ r < m, (b.val + r) % k =
        if b.val + r < k then b.val + r else b.val + r - k := by
      intro r hr
      by_cases hlt : b.val + r < k
      · simp only [hlt, ↓reduceIte, Nat.mod_eq_of_lt hlt]
      · simp only [hlt, ↓reduceIte]
        have hsub : b.val + r = (b.val + r - k) + k := by omega
        conv_lhs => rw [hsub]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod r₁ hr₁, hmod r₂ hr₂] at hval
    split_ifs at hval <;> omega
  · have hkm : k ≤ m := by omega
    rw [min_eq_left hkm, modRange_eq_univ_of_le hk b hkm, Finset.card_univ, Fintype.card_fin]

/-- Cyclic modular interval `[a, b]_k ⊆ Fin k` from Section 4 of `arXiv:2402.00921`:
`[a mod k, b mod k]` if `(a mod k) ≤ (b mod k)`, and `[a mod k, k - 1] ∪ [0, b mod k]`
otherwise. -/
def cyclicInterval (k : ℕ) (_hk : 0 < k) (a b : ℤ) : Finset (Fin k) :=
  Finset.univ.filter fun j : Fin k =>
    let am := (a % (k : ℤ)).toNat
    let bm := (b % (k : ℤ)).toNat
    if am ≤ bm then am ≤ j.val ∧ j.val ≤ bm
    else am ≤ j.val ∨ j.val ≤ bm

theorem modRange_eq_cyclicInterval {k : ℕ} (hk : 0 < k) (b q : Fin k) {m : ℕ}
    (hm_pos : 0 < m) (hm_le : m ≤ k) (hq : q.val = (b.val + (m - 1)) % k) :
    modRange k hk b m = cyclicInterval k hk ((q.val : ℤ) - (m - 1 : ℕ)) (q.val : ℤ) := by
  have hb := b.isLt
  have hqlt := q.isLt
  have ham : (((q.val : ℤ) - (m - 1 : ℕ)) % (k : ℤ)).toNat = b.val := by
    have hmod_eq : ((q.val : ℤ) - (m - 1 : ℕ)) % (k : ℤ) = (b.val : ℤ) := by
      have hdiv : ((b.val + (m - 1) : ℕ) : ℤ) =
          (k : ℤ) * (((b.val + (m - 1)) / k : ℕ) : ℤ) + (q.val : ℤ) := by
        rw [hq]; exact_mod_cast (Nat.div_add_mod (b.val + (m - 1)) k).symm
      have hdiff : (q.val : ℤ) - (m - 1 : ℕ) =
          (b.val : ℤ) + (k : ℤ) * (-(((b.val + (m - 1)) / k : ℕ) : ℤ)) := by
        push_cast at hdiv ⊢; linarith
      rw [hdiff, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (Int.natCast_nonneg b.val) (Int.ofNat_lt.mpr hb)]
    rw [hmod_eq]
    exact Int.toNat_natCast b.val
  have hbm : ((q.val : ℤ) % (k : ℤ)).toNat = q.val := by
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg q.val) (Int.ofNat_lt.mpr hqlt)]
    exact Int.toNat_natCast q.val
  ext j
  rw [mem_modRange, cyclicInterval, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, ham, hbm]
  have hj := j.isLt
  by_cases hwrap : b.val + (m - 1) < k
  · have hqval : q.val = b.val + (m - 1) := by
      rw [hq, Nat.mod_eq_of_lt hwrap]
    have hle : b.val ≤ q.val := by omega
    simp only [hle, ↓reduceIte]
    rw [hqval]
    constructor
    · rintro ⟨r, hr, hmod⟩
      have hlt : b.val + r < k := by omega
      rw [Nat.mod_eq_of_lt hlt] at hmod
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨j.val - b.val, by omega, ?_⟩
      have hlt : b.val + (j.val - b.val) < k := by omega
      rw [Nat.mod_eq_of_lt hlt]; omega
  · have hqval : q.val = b.val + (m - 1) - k := by
      have hsub : b.val + (m - 1) = (b.val + (m - 1) - k) + k := by omega
      conv_lhs => rw [hq, hsub]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hgt : ¬ b.val ≤ q.val := by omega
    simp only [hgt, ↓reduceIte]
    rw [hqval]
    constructor
    · rintro ⟨r, hr, hmod⟩
      by_cases hlt : b.val + r < k
      · rw [Nat.mod_eq_of_lt hlt] at hmod; left; omega
      · have hsub : b.val + r = (b.val + r - k) + k := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod
        right; omega
    · rintro (h1 | h2)
      · refine ⟨j.val - b.val, by omega, ?_⟩
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · refine ⟨j.val + k - b.val, by omega, ?_⟩
        have hsub : b.val + (j.val + k - b.val) = j.val + k := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

end ModularIntervals

/-! ### Example 2 (`ex:diss`, Figure `fig:polytree`) -/

/-- The 8-vertex polytree of Example `ex:diss` (Figure `fig:polytree`), indexing items `1, …, 8`
as `0, …, 7 : Fin 8`: arcs `1→3`, `2→6`, `3→6`, `4→6`, `4→7`, `5→7`, `6→8`. -/
def examplePolytree : Digraph (Fin 8) where
  Adj u v :=
    (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 5) ∨ (u = 2 ∧ v = 5) ∨
    (u = 3 ∧ v = 5) ∨ (u = 3 ∧ v = 6) ∨ (u = 4 ∧ v = 6) ∨ (u = 5 ∧ v = 7)

/-- The concrete 3-agent allocation in Example `ex:diss`:
`a₁ ↦ {2, 4, 5}`, `a₂ ↦ {6, 7}`, `a₃ ↦ {1, 3, 8}`. -/
noncomputable def exampleAllocation : Allocation (Fin 8) (Fin 3) :=
  Allocation.ofLabeling fun v =>
    if v = 1 ∨ v = 3 ∨ v = 4 then some 0
    else if v = 5 ∨ v = 6 then some 1
    else some 2

theorem examplePolytree_isPolytree : IsPolytree examplePolytree := by
  have hdag : IsDAG examplePolytree := by
    rw [isDAG_iff]
    intro v hv
    have hlt : ∀ a b : Fin 8, TransGen examplePolytree.Adj a b → a.val < b.val := by
      intro a b h
      induction h with
      | single e =>
        rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ e ih =>
        rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact Nat.lt_irrefl v.val (hlt v v hv)
  have hconn : (underlying examplePolytree).Connected := by
    refine ⟨fun a b => ?_⟩
    have hreach5 : ∀ v : Fin 8, (underlying examplePolytree).Reachable v 5 := by
      have e02 : (underlying examplePolytree).Adj 0 2 :=
        underlying_adj.mpr ⟨by decide, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
      have e15 : (underlying examplePolytree).Adj 1 5 :=
        underlying_adj.mpr ⟨by decide, Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      have e25 : (underlying examplePolytree).Adj 2 5 :=
        underlying_adj.mpr ⟨by decide, Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
      have e35 : (underlying examplePolytree).Adj 3 5 :=
        underlying_adj.mpr ⟨by decide, Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
      have e36 : (underlying examplePolytree).Adj 3 6 :=
        underlying_adj.mpr ⟨by decide,
          Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩
      have e46 : (underlying examplePolytree).Adj 4 6 :=
        underlying_adj.mpr ⟨by decide,
          Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))⟩
      have e57 : (underlying examplePolytree).Adj 5 7 :=
        underlying_adj.mpr ⟨by decide,
          Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))⟩
      intro v
      fin_cases v
      · exact e02.reachable.trans e25.reachable
      · exact e15.reachable
      · exact e25.reachable
      · exact e35.reachable
      · exact e46.reachable.trans (e36.symm.reachable.trans e35.reachable)
      · exact SimpleGraph.Reachable.refl 5
      · exact e36.symm.reachable.trans e35.reachable
      · exact e57.symm.reachable
    exact (hreach5 a).trans (hreach5 b).symm
  have htree : (underlying examplePolytree).IsTree := by
    classical
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    have hedge : (underlying examplePolytree).edgeFinset =
        {s(0, 2), s(1, 5), s(2, 5), s(3, 5), s(3, 6), s(4, 6), s(5, 7)} := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, underlying_adj]
        simp only [examplePolytree, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
        fin_cases a <;> fin_cases b <;> decide
    have hcard_e : Nat.card (underlying examplePolytree).edgeSet =
        (underlying examplePolytree).edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [hcard_e, hedge, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  exact ⟨hdag, htree⟩

/-- Ground-truth verification of **Example `ex:diss`**: `δ(a₁) = 2`, `δ(a₂) = 5`, `δ(a₃) = 4`. -/
theorem examplePolytree_dissatisfactions_base :
    dissatisfaction examplePolytree exampleAllocation 0 = 2 ∧
    dissatisfaction examplePolytree exampleAllocation 1 = 5 ∧
    dissatisfaction examplePolytree exampleAllocation 2 = 4 := by
  classical
  have hreach : ∀ a b : Fin 8, ReflTransGen examplePolytree.Adj a b ↔
      a = b ∨ (a = 0 ∧ (b = 2 ∨ b = 5 ∨ b = 7)) ∨ (a = 1 ∧ (b = 5 ∨ b = 7)) ∨
      (a = 2 ∧ (b = 5 ∨ b = 7)) ∨ (a = 3 ∧ (b = 5 ∨ b = 6 ∨ b = 7)) ∨
      (a = 4 ∧ b = 6) ∨ (a = 5 ∧ b = 7) := by
    intro a b
    constructor
    · intro h
      induction h with
      | refl => exact Or.inl rfl
      | @tail c d hac hcd ih =>
        rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases a <;> simp at ih ⊢
    · intro h
      have a02 : examplePolytree.Adj 0 2 := Or.inl ⟨rfl, rfl⟩
      have a15 : examplePolytree.Adj 1 5 := Or.inr (Or.inl ⟨rfl, rfl⟩)
      have a25 : examplePolytree.Adj 2 5 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have a35 : examplePolytree.Adj 3 5 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      have a36 : examplePolytree.Adj 3 6 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      have a46 : examplePolytree.Adj 4 6 :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
      have a57 : examplePolytree.Adj 5 7 :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
      fin_cases a <;> fin_cases b <;> simp at h
      all_goals first
        | exact ReflTransGen.refl
        | exact ReflTransGen.single a02
        | exact ReflTransGen.single a15
        | exact ReflTransGen.single a25
        | exact ReflTransGen.single a35
        | exact ReflTransGen.single a36
        | exact ReflTransGen.single a46
        | exact ReflTransGen.single a57
        | exact ReflTransGen.head a02 (ReflTransGen.single a25)
        | exact ReflTransGen.head a02 (ReflTransGen.head a25 (ReflTransGen.single a57))
        | exact ReflTransGen.head a15 (ReflTransGen.single a57)
        | exact ReflTransGen.head a25 (ReflTransGen.single a57)
        | exact ReflTransGen.head a35 (ReflTransGen.single a57)
  have hd : ∀ i : Fin 3, dissatisfaction examplePolytree exampleAllocation i =
      (Finset.univ.filter fun v : Fin 8 =>
        ¬ ∃ u : Fin 8, (if u = 1 ∨ u = 3 ∨ u = 4 then some (0 : Fin 3)
          else if u = 5 ∨ u = 6 then some 1 else some 2) = some i ∧
          (u = v ∨ (u = 0 ∧ (v = 2 ∨ v = 5 ∨ v = 7)) ∨ (u = 1 ∧ (v = 5 ∨ v = 7)) ∨
           (u = 2 ∧ (v = 5 ∨ v = 7)) ∨ (u = 3 ∧ (v = 5 ∨ v = 6 ∨ v = 7)) ∨
           (u = 4 ∧ v = 6) ∨ (u = 5 ∧ v = 7))).card := by
    intro i
    rw [dissatisfaction_eq_card_filter]
    congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, agentDominates_iff,
      exampleAllocation, Allocation.mem_ofLabeling_assign, hreach]
  refine ⟨?_, ?_, ?_⟩
  · rw [hd 0]; decide
  · rw [hd 1]; decide
  · rw [hd 2]; decide

end Papers.arxiv_2402_00921
