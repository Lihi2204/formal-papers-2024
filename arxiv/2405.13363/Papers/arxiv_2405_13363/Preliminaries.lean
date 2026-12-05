module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myungho Choi, Hojin Chu, Suh-Ryung Kim,
   "Competition-common enemy graphs of degree-bounded digraphs", arXiv:2405.13363,
   https://arxiv.org/abs/2405.13363. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Competition
public import PaperLib.Combinatorics.SimpleGraph.MaxDegreeTwo
public import Papers.arxiv_2405_13363.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Preliminaries for `(2, 2)`-Degree-Bounded CCE Graphs (`arXiv:2405.13363v1`, Section 2)

Degree bounds, component classification into paths and cycles, neighborhood properties at
degree-`2` vertices, non-adjacency degree bounds, path-alignment propagation along shared
common prey, and neighbor relations for common prey and predators along paths and cycles in
CCE graphs of `(2, 2)`-degree-bounded digraphs, inside `namespace Papers.arxiv_2405_13363`,
under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2405_13363
open SimpleGraph

variable {V : Type*}

/-! ### 1. Set Cardinality Helpers and Degree Bounds -/

private lemma not_three_mem_of_ncard_le_two {S : Set V} (hfin : S.Finite) (hle : S.ncard ≤ 2)
    {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : False := by
  have hsub : ({a, b, c} : Set V) ⊆ S := by
    rintro x (rfl | rfl | rfl) <;> assumption
  have h3 : ({a, b, c} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac]) (Set.toFinite _), Set.ncard_pair hbc]
  have := Set.ncard_le_ncard hsub hfin
  omega

private lemma eq_or_eq_of_ncard_le_two {S : Set V} (hfin : S.Finite) (hle : S.ncard ≤ 2)
    {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) : c = a ∨ c = b := by
  by_contra h
  push Not at h
  exact not_three_mem_of_ncard_le_two hfin hle ha hb hc hab h.1.symm h.2.symm

private lemma eq_pair_of_ncard_le_two {S : Set V} (hfin : S.Finite) (hle : S.ncard ≤ 2)
    {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) : S = {a, b} := by
  ext c
  exact ⟨fun hc ↦ eq_or_eq_of_ncard_le_two hfin hle ha hb hc hab, fun hc ↦ by
    rcases hc with rfl | rfl <;> assumption⟩

private lemma exists_ne_mem_of_two_le_ncard {S : Set V} (hfin : S.Finite) (hle : 2 ≤ S.ncard)
    (a : V) (ha : a ∈ S) : ∃ b ∈ S, b ≠ a := by
  have hdiff : (S \ {a}).ncard + 1 = S.ncard := Set.ncard_sdiff_singleton_add_one ha hfin
  have hpos : 0 < (S \ {a}).ncard := by omega
  obtain ⟨b, hb⟩ := (Set.ncard_pos (hfin.subset Set.sdiff_subset)).mp hpos
  exact ⟨b, hb.1, hb.2⟩

private lemma exists_pair_of_two_le_ncard {S : Set V} (hfin : S.Finite) (hle : 2 ≤ S.ncard) :
    ∃ a b : V, a ∈ S ∧ b ∈ S ∧ a ≠ b := by
  have hpos : 0 < S.ncard := by omega
  obtain ⟨a, ha⟩ := (Set.ncard_pos hfin).mp hpos
  obtain ⟨b, hb, hba⟩ := exists_ne_mem_of_two_le_ncard hfin hle a ha
  exact ⟨a, b, ha, hb, hba.symm⟩

private def copyCast {W : Type*} {P : SimpleGraph W} {G H : SimpleGraph V}
    (h : G = H) (f : Copy P G) : Copy P H where
  toHom := ⟨f, fun hab ↦ h ▸ f.toHom.map_adj hab⟩
  injective' := f.injective

@[simp] private lemma copyCast_apply {W : Type*} {P : SimpleGraph W} {G H : SimpleGraph V}
    (h : G = H) (f : Copy P G) (x : W) : copyCast h f x = f x := rfl

private lemma uniqueCommonPrey_comm_of_existsUnique {D : Digraph V} {u v : V}
    (h : ∃! x : V, D.Adj u x ∧ D.Adj v x) :
    uniqueCommonPrey D u v = uniqueCommonPrey D v u := by
  obtain ⟨x, hx, hu⟩ := h
  have h1 : uniqueCommonPrey D u v = x := uniqueCommonPrey_eq ⟨x, hx, hu⟩ hx
  have h2 : uniqueCommonPrey D v u = x :=
    uniqueCommonPrey_eq ⟨x, ⟨hx.2, hx.1⟩, fun y hy ↦ hu y ⟨hy.2, hy.1⟩⟩ ⟨hx.2, hx.1⟩
  exact h1.trans h2.symm

private lemma uniqueCommonPred_comm_of_existsUnique {D : Digraph V} {u v : V}
    (h : ∃! y : V, D.Adj y u ∧ D.Adj y v) :
    uniqueCommonPred D u v = uniqueCommonPred D v u := by
  simpa [uniqueCommonPrey_reverse] using
    uniqueCommonPrey_comm_of_existsUnique (D := D.reverse) (by simpa [Digraph.reverse_adj] using h)

/-- In a `(2, 2)`-degree-bounded digraph `D`, two distinct in-neighbors of `x` exhaust
`D.inNeighborSet x`. -/
theorem inNeighborSet_eq_pair_of_adj {D : Digraph V} (hD : D.IsDegreeBounded 2 2) {u₁ u₂ x : V}
    (h1 : D.Adj u₁ x) (h2 : D.Adj u₂ x) (hne : u₁ ≠ u₂) :
    D.inNeighborSet x = {u₁, u₂} :=
  eq_pair_of_ncard_le_two (hD.inNeighborSet_finite x) (hD.ncard_inNeighborSet_le x)
    ((Digraph.mem_inNeighborSet_iff).mpr h1) ((Digraph.mem_inNeighborSet_iff).mpr h2) hne

/-- In a `(2, 2)`-degree-bounded digraph `D`, two distinct out-neighbors of `x` exhaust
`D.outNeighborSet x`. -/
theorem outNeighborSet_eq_pair_of_adj {D : Digraph V} (hD : D.IsDegreeBounded 2 2) {x v₁ v₂ : V}
    (h1 : D.Adj x v₁) (h2 : D.Adj x v₂) (hne : v₁ ≠ v₂) :
    D.outNeighborSet x = {v₁, v₂} :=
  eq_pair_of_ncard_le_two (hD.outNeighborSet_finite x) (hD.ncard_outNeighborSet_le x)
    ((Digraph.mem_outNeighborSet_iff).mpr h1) ((Digraph.mem_outNeighborSet_iff).mpr h2) hne

/-- Every CCE neighbor pair `(u, v)` shares `uniqueCommonPrey D u v` as a common prey. -/
theorem adj_uniqueCommonPrey_of_cceGraph_adj {D : Digraph V} {u v : V}
    (huv : D.cceGraph.Adj u v) :
    D.Adj u (uniqueCommonPrey D u v) ∧ D.Adj v (uniqueCommonPrey D u v) :=
  mem_commonPreys_iff.mp (uniqueCommonPrey_mem
    ((cceGraph_adj_iff_commonPreys_commonPreds D u v).mp huv).2.1)

/-- Every CCE neighbor pair `(u, v)` shares `uniqueCommonPred D u v` as a common predator. -/
theorem adj_uniqueCommonPred_of_cceGraph_adj {D : Digraph V} {u v : V}
    (huv : D.cceGraph.Adj u v) :
    D.Adj (uniqueCommonPred D u v) u ∧ D.Adj (uniqueCommonPred D u v) v :=
  mem_commonPreds_iff.mp (uniqueCommonPred_mem
    ((cceGraph_adj_iff_commonPreys_commonPreds D u v).mp huv).2.2)

private lemma cceGraph_neighborMap_inj {D : Digraph V} (hD : D.IsDegreeBounded 2 2) (v : V) :
    Function.Injective (fun u : D.cceGraph.neighborSet v ↦
      (⟨uniqueCommonPrey D v u.1, (adj_uniqueCommonPrey_of_cceGraph_adj u.2).1⟩ :
        D.outNeighborSet v)) := by
  rintro ⟨u₁, h1⟩ ⟨u₂, h2⟩ heq
  have hval : uniqueCommonPrey D v u₁ = uniqueCommonPrey D v u₂ := congrArg Subtype.val heq
  by_contra hne
  have hu12 : u₁ ≠ u₂ := fun h ↦ hne (Subtype.ext h)
  have hx1 := adj_uniqueCommonPrey_of_cceGraph_adj h1
  have hx2 := adj_uniqueCommonPrey_of_cceGraph_adj h2
  exact not_three_mem_of_ncard_le_two
    (hD.inNeighborSet_finite (uniqueCommonPrey D v u₁))
    (hD.ncard_inNeighborSet_le (uniqueCommonPrey D v u₁))
    ((Digraph.mem_inNeighborSet_iff).mpr hx1.1)
    ((Digraph.mem_inNeighborSet_iff).mpr hx1.2)
    ((Digraph.mem_inNeighborSet_iff).mpr (hval ▸ hx2.2))
    ((Digraph.cceGraph_adj D v u₁).mp h1).1
    ((Digraph.cceGraph_adj D v u₂).mp h2).1
    hu12

/-- Every vertex in the CCE graph of a `(2, 2)`-degree-bounded digraph has finitely many
CCE neighbors. -/
theorem cceGraph_neighborSet_finite {D : Digraph V} (hD : D.IsDegreeBounded 2 2) (v : V) :
    (D.cceGraph.neighborSet v).Finite := by
  have : Finite (D.outNeighborSet v) := (hD.outNeighborSet_finite v).to_subtype
  have : Finite (D.cceGraph.neighborSet v) :=
    Finite.of_injective _ (cceGraph_neighborMap_inj hD v)
  exact Set.toFinite _

/-- Every vertex in the CCE graph of a `(2, 2)`-degree-bounded digraph has at most `2`
CCE neighbors. -/
theorem ncard_cceGraph_neighborSet_le_two {D : Digraph V} (hD : D.IsDegreeBounded 2 2) (v : V) :
    (D.cceGraph.neighborSet v).ncard ≤ 2 := by
  have : Finite (D.outNeighborSet v) := (hD.outNeighborSet_finite v).to_subtype
  have hle : Nat.card (D.cceGraph.neighborSet v) ≤ Nat.card (D.outNeighborSet v) :=
    Nat.card_le_card_of_injective _ (cceGraph_neighborMap_inj hD v)
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hle
  exact hle.trans (hD.ncard_outNeighborSet_le v)

/-- Every vertex in the CCE graph of a finite `(2, 2)`-degree-bounded digraph has degree at
most `2`. -/
theorem cceGraph_degree_le_two [Fintype V] {D : Digraph V} (hD : D.IsDegreeBounded 2 2) (v : V)
    [DecidableRel D.cceGraph.Adj] : D.cceGraph.degree v ≤ 2 := by
  rw [← SimpleGraph.ncard_neighborSet]
  exact ncard_cceGraph_neighborSet_le_two hD v

/-- Every connected component of the CCE graph of a finite `(2, 2)`-degree-bounded digraph
is a path or a cycle. -/
theorem pathOrCycleComponents_of_isDegreeBounded [Finite V] {D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) : PathOrCycleComponents D.cceGraph := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hcomp := (forall_degree_le_two_iff_forall_connectedComponent (G := D.cceGraph)).mp
    (fun v ↦ cceGraph_degree_le_two hD v)
  refine pathOrCycleComponents_iff.mpr fun c ↦ ?_
  rcases hcomp c with ⟨n, hn, hiso⟩ | ⟨n, hn, hiso⟩
  · exact .inl (isPathComp_iff.mpr ⟨n, hn, hiso⟩)
  · exact .inr (isCycleComp_iff.mpr ⟨n, hn, hiso⟩)

/-- Every connected component of a finite `(2, 2)`-bounded CCE graph is a path or a cycle. -/
theorem pathOrCycleComponents_of_isBoundedCCEGraph [Finite V] {G : SimpleGraph V}
    (hG : G.IsBoundedCCEGraph 2 2) : PathOrCycleComponents G := by
  obtain ⟨D, hD, rfl⟩ := isBoundedCCEGraph_iff.mp hG
  exact pathOrCycleComponents_of_isDegreeBounded hD

/-! ### 2. Neighborhoods and Common Prey/Predators at Degree-`2` Vertices -/

/-- Two distinct CCE neighbors of `u` exhaust `D.cceGraph.neighborSet u`. -/
theorem cceGraph_neighborSet_eq_pair_of_adj {D : Digraph V} (hD : D.IsDegreeBounded 2 2)
    {u v₁ v₂ : V} (h1 : D.cceGraph.Adj u v₁) (h2 : D.cceGraph.Adj u v₂) (hne : v₁ ≠ v₂) :
    D.cceGraph.neighborSet u = {v₁, v₂} :=
  eq_pair_of_ncard_le_two (cceGraph_neighborSet_finite hD u)
    (ncard_cceGraph_neighborSet_le_two hD u) h1 h2 hne

/-- If `v₁ ≠ v₂` are both adjacent to `u` in `D.cceGraph`, then the common preys of `(u, v₁)`
and `(u, v₂)` are distinct and form all of `D.outNeighborSet u`. -/
theorem outNeighborSet_eq_pair_uniqueCommonPrey_of_adj {D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) {u v₁ v₂ : V} (h1 : D.cceGraph.Adj u v₁)
    (h2 : D.cceGraph.Adj u v₂) (hne : v₁ ≠ v₂) :
    uniqueCommonPrey D u v₁ ≠ uniqueCommonPrey D u v₂ ∧
      D.outNeighborSet u = {uniqueCommonPrey D u v₁, uniqueCommonPrey D u v₂} := by
  have hx1 := adj_uniqueCommonPrey_of_cceGraph_adj h1
  have hx2 := adj_uniqueCommonPrey_of_cceGraph_adj h2
  have hne_x : uniqueCommonPrey D u v₁ ≠ uniqueCommonPrey D u v₂ := fun heq ↦
    not_three_mem_of_ncard_le_two (hD.inNeighborSet_finite (uniqueCommonPrey D u v₁))
      (hD.ncard_inNeighborSet_le (uniqueCommonPrey D u v₁))
      ((Digraph.mem_inNeighborSet_iff).mpr hx1.1)
      ((Digraph.mem_inNeighborSet_iff).mpr hx1.2)
      ((Digraph.mem_inNeighborSet_iff).mpr (heq ▸ hx2.2))
      ((Digraph.cceGraph_adj D u v₁).mp h1).1
      ((Digraph.cceGraph_adj D u v₂).mp h2).1 hne
  exact ⟨hne_x, outNeighborSet_eq_pair_of_adj hD hx1.1 hx2.1 hne_x⟩

/-- If `v₁ ≠ v₂` are both adjacent to `u` in `D.cceGraph`, then the common predators of `(u, v₁)`
and `(u, v₂)` are distinct and form all of `D.inNeighborSet u`. -/
theorem inNeighborSet_eq_pair_uniqueCommonPred_of_adj {D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) {u v₁ v₂ : V} (h1 : D.cceGraph.Adj u v₁)
    (h2 : D.cceGraph.Adj u v₂) (hne : v₁ ≠ v₂) :
    uniqueCommonPred D u v₁ ≠ uniqueCommonPred D u v₂ ∧
      D.inNeighborSet u = {uniqueCommonPred D u v₁, uniqueCommonPred D u v₂} := by
  have h := outNeighborSet_eq_pair_uniqueCommonPrey_of_adj hD.reverse
    (by simpa [Digraph.cceGraph_reverse] using h1)
    (by simpa [Digraph.cceGraph_reverse] using h2) hne
  simpa [uniqueCommonPrey_reverse, Digraph.outNeighborSet_reverse] using h

/-- A vertex with at least `2` CCE neighbors has exactly `2` CCE neighbors. -/
theorem ncard_cceGraph_neighborSet_eq_two_of_two_le {D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) {u : V} (hu : 2 ≤ (D.cceGraph.neighborSet u).ncard) :
    (D.cceGraph.neighborSet u).ncard = 2 :=
  le_antisymm (ncard_cceGraph_neighborSet_le_two hD u) hu

/-- A vertex with at least `2` CCE neighbors has out-neighborhood cardinality `2`. -/
theorem ncard_outNeighborSet_eq_two_of_two_le_ncard_cceGraph {D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) {u : V} (hu : 2 ≤ (D.cceGraph.neighborSet u).ncard) :
    (D.outNeighborSet u).ncard = 2 := by
  obtain ⟨v₁, v₂, h1, h2, hne⟩ := exists_pair_of_two_le_ncard (cceGraph_neighborSet_finite hD u) hu
  obtain ⟨hne_x, hpair⟩ := outNeighborSet_eq_pair_uniqueCommonPrey_of_adj hD h1 h2 hne
  rw [hpair, Set.ncard_pair hne_x]

/-- A vertex with at least `2` CCE neighbors has in-neighborhood cardinality `2`. -/
theorem ncard_inNeighborSet_eq_two_of_two_le_ncard_cceGraph {D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) {u : V} (hu : 2 ≤ (D.cceGraph.neighborSet u).ncard) :
    (D.inNeighborSet u).ncard = 2 := by
  simpa [Digraph.outNeighborSet_reverse, Digraph.cceGraph_reverse] using
    ncard_outNeighborSet_eq_two_of_two_le_ncard_cceGraph hD.reverse
      (by simpa [Digraph.cceGraph_reverse] using hu)

/-- If `u` has at least `2` CCE neighbors and `D.cceGraph.Adj u v`, then `u` and `v` have a
unique common prey in `D`. -/
theorem existsUnique_commonPrey_of_two_le_ncard_cceGraph {D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) {u v : V} (hu : 2 ≤ (D.cceGraph.neighborSet u).ncard)
    (huv : D.cceGraph.Adj u v) : ∃! x : V, D.Adj u x ∧ D.Adj v x := by
  obtain ⟨w, hw, hwv⟩ := exists_ne_mem_of_two_le_ncard (cceGraph_neighborSet_finite hD u) hu v huv
  obtain ⟨_, hpair⟩ := outNeighborSet_eq_pair_uniqueCommonPrey_of_adj hD huv hw hwv.symm
  refine ⟨uniqueCommonPrey D u v, adj_uniqueCommonPrey_of_cceGraph_adj huv, fun x ⟨hux, hvx⟩ ↦ ?_⟩
  have hxmem : x ∈ D.outNeighborSet u := (Digraph.mem_outNeighborSet_iff).mpr hux
  rw [hpair, Set.mem_insert_iff, Set.mem_singleton_iff] at hxmem
  rcases hxmem with rfl | rfl
  · rfl
  · exfalso
    have hwx := (adj_uniqueCommonPrey_of_cceGraph_adj hw).2
    exact not_three_mem_of_ncard_le_two (hD.inNeighborSet_finite (uniqueCommonPrey D u w))
      (hD.ncard_inNeighborSet_le (uniqueCommonPrey D u w))
      ((Digraph.mem_inNeighborSet_iff).mpr hux)
      ((Digraph.mem_inNeighborSet_iff).mpr hvx)
      ((Digraph.mem_inNeighborSet_iff).mpr hwx)
      ((Digraph.cceGraph_adj D u v).mp huv).1
      ((Digraph.cceGraph_adj D u w).mp hw).1
      hwv.symm

/-- If `u` has at least `2` CCE neighbors and `D.cceGraph.Adj u v`, then `u` and `v` have a
unique common predator in `D`. -/
theorem existsUnique_commonPred_of_two_le_ncard_cceGraph {D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) {u v : V} (hu : 2 ≤ (D.cceGraph.neighborSet u).ncard)
    (huv : D.cceGraph.Adj u v) : ∃! y : V, D.Adj y u ∧ D.Adj y v := by
  simpa [Digraph.reverse_adj] using existsUnique_commonPrey_of_two_le_ncard_cceGraph hD.reverse
    (by simpa [Digraph.cceGraph_reverse] using hu) (by simpa [Digraph.cceGraph_reverse] using huv)

/-- On a finite vertex type, a vertex of CCE degree `2` in a `(2, 2)`-degree-bounded digraph
has in-degree `2`. -/
theorem inDegree_eq_two_of_cceGraph_degree_eq_two [Fintype V] {D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) {u : V} [DecidableRel D.cceGraph.Adj]
    (hu : D.cceGraph.degree u = 2) : D.inDegree u = 2 := by
  rw [Digraph.inDegree_eq_ncard]
  apply ncard_inNeighborSet_eq_two_of_two_le_ncard_cceGraph hD
  rw [SimpleGraph.ncard_neighborSet, hu]

/-- On a finite vertex type, a vertex of CCE degree `2` in a `(2, 2)`-degree-bounded digraph
has out-degree `2`. -/
theorem outDegree_eq_two_of_cceGraph_degree_eq_two [Fintype V] {D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) {u : V} [DecidableRel D.cceGraph.Adj]
    (hu : D.cceGraph.degree u = 2) : D.outDegree u = 2 := by
  rw [Digraph.outDegree_eq_ncard]
  apply ncard_outNeighborSet_eq_two_of_two_le_ncard_cceGraph hD
  rw [SimpleGraph.ncard_neighborSet, hu]

/-- On a finite vertex type, a vertex of CCE degree `2` and any CCE neighbor have a unique
common prey. -/
theorem existsUnique_commonPrey_of_cceGraph_degree_eq_two [Fintype V] {D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) {u v : V} [DecidableRel D.cceGraph.Adj]
    (hu : D.cceGraph.degree u = 2) (huv : D.cceGraph.Adj u v) :
    ∃! x : V, D.Adj u x ∧ D.Adj v x := by
  refine existsUnique_commonPrey_of_two_le_ncard_cceGraph hD ?_ huv
  rw [SimpleGraph.ncard_neighborSet, hu]

/-- On a finite vertex type, a vertex of CCE degree `2` and any CCE neighbor have a unique
common predator. -/
theorem existsUnique_commonPred_of_cceGraph_degree_eq_two [Fintype V] {D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) {u v : V} [DecidableRel D.cceGraph.Adj]
    (hu : D.cceGraph.degree u = 2) (huv : D.cceGraph.Adj u v) :
    ∃! y : V, D.Adj y u ∧ D.Adj y v := by
  refine existsUnique_commonPred_of_two_le_ncard_cceGraph hD ?_ huv
  rw [SimpleGraph.ncard_neighborSet, hu]

/-! ### 3. Interior Vertices and Edges on Path and Cycle Copies -/

/-- Consecutive vertices along a path copy in `D.cceGraph` are adjacent in `D.cceGraph`. -/
theorem cceGraph_adj_pathGraph_succ {D : Digraph V} {m : ℕ}
    (v : Copy (pathGraph m) D.cceGraph) {i : ℕ} (hi : i + 1 < m) :
    D.cceGraph.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩) :=
  v.toHom.map_adj (pathGraph_adj.mpr (.inl rfl))

/-- An interior vertex of a path copy in `D.cceGraph` has CCE neighborhood consisting of its
two path neighbors. -/
theorem cceGraph_neighborSet_pathGraph_interior {D : Digraph V} (hD : D.IsDegreeBounded 2 2)
    {m : ℕ} (v : Copy (pathGraph m) D.cceGraph) {i : ℕ} (hi0 : 0 < i) (hi1 : i + 1 < m) :
    D.cceGraph.neighborSet (v ⟨i, by omega⟩) = {v ⟨i - 1, by omega⟩, v ⟨i + 1, hi1⟩} := by
  have hadj1 : D.cceGraph.Adj (v ⟨i, by omega⟩) (v ⟨i - 1, by omega⟩) :=
    v.toHom.map_adj (pathGraph_adj.mpr (.inr (by dsimp; omega)))
  have hadj2 : D.cceGraph.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi1⟩) :=
    cceGraph_adj_pathGraph_succ v hi1
  have hne : v ⟨i - 1, by omega⟩ ≠ v ⟨i + 1, hi1⟩ :=
    v.injective.ne (by rw [ne_eq, Fin.ext_iff]; dsimp; omega)
  exact cceGraph_neighborSet_eq_pair_of_adj hD hadj1 hadj2 hne

/-- An interior vertex of a path copy in `D.cceGraph` has at least `2` CCE neighbors. -/
theorem two_le_ncard_cceGraph_neighborSet_pathGraph_interior {D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) {m : ℕ} (v : Copy (pathGraph m) D.cceGraph) {i : ℕ}
    (hi0 : 0 < i) (hi1 : i + 1 < m) :
    2 ≤ (D.cceGraph.neighborSet (v ⟨i, by omega⟩)).ncard := by
  have hne : v ⟨i - 1, by omega⟩ ≠ v ⟨i + 1, hi1⟩ :=
    v.injective.ne (by rw [ne_eq, Fin.ext_iff]; dsimp; omega)
  rw [cceGraph_neighborSet_pathGraph_interior hD v hi0 hi1, Set.ncard_pair hne]

/-- Consecutive vertices along a path of length at least `2` (`3 ≤ m`) in `D.cceGraph` have a
unique common prey. -/
theorem existsUnique_commonPrey_of_pathGraph {D : Digraph V} (hD : D.IsDegreeBounded 2 2)
    {m : ℕ} (v : Copy (pathGraph m) D.cceGraph) (hm : 3 ≤ m) {i : ℕ} (hi : i + 1 < m) :
    ∃! x : V, D.Adj (v ⟨i, by omega⟩) x ∧ D.Adj (v ⟨i + 1, hi⟩) x := by
  have hadj := cceGraph_adj_pathGraph_succ v hi
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact (existsUnique_commonPrey_of_two_le_ncard_cceGraph hD
      (two_le_ncard_cceGraph_neighborSet_pathGraph_interior hD v (i := 1) (by omega) (by omega))
      hadj.symm).imp fun x ⟨⟨h1, h2⟩, hu⟩ ↦ ⟨⟨h2, h1⟩, fun y ⟨hy1, hy2⟩ ↦ hu y ⟨hy2, hy1⟩⟩
  · exact existsUnique_commonPrey_of_two_le_ncard_cceGraph hD
      (two_le_ncard_cceGraph_neighborSet_pathGraph_interior hD v hi0 hi) hadj

/-- Consecutive vertices along a path of length at least `2` (`3 ≤ m`) in `D.cceGraph` have a
unique common predator. -/
theorem existsUnique_commonPred_of_pathGraph {D : Digraph V} (hD : D.IsDegreeBounded 2 2)
    {m : ℕ} (v : Copy (pathGraph m) D.cceGraph) (hm : 3 ≤ m) {i : ℕ} (hi : i + 1 < m) :
    ∃! y : V, D.Adj y (v ⟨i, by omega⟩) ∧ D.Adj y (v ⟨i + 1, hi⟩) := by
  have hadj := cceGraph_adj_pathGraph_succ v hi
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact (existsUnique_commonPred_of_two_le_ncard_cceGraph hD
      (two_le_ncard_cceGraph_neighborSet_pathGraph_interior hD v (i := 1) (by omega) (by omega))
      hadj.symm).imp fun y ⟨⟨h1, h2⟩, hu⟩ ↦ ⟨⟨h2, h1⟩, fun z ⟨hz1, hz2⟩ ↦ hu z ⟨hz2, hz1⟩⟩
  · exact existsUnique_commonPred_of_two_le_ncard_cceGraph hD
      (two_le_ncard_cceGraph_neighborSet_pathGraph_interior hD v hi0 hi) hadj

/-- Out-neighborhood of an interior vertex on a path copy in `D.cceGraph`. -/
theorem outNeighborSet_pathGraph_interior {D : Digraph V} (hD : D.IsDegreeBounded 2 2)
    {m : ℕ} (v : Copy (pathGraph m) D.cceGraph) {i : ℕ} (hi0 : 0 < i) (hi1 : i + 1 < m) :
    D.outNeighborSet (v ⟨i, by omega⟩) =
      {uniqueCommonPrey D (v ⟨i - 1, by omega⟩) (v ⟨i, by omega⟩),
        uniqueCommonPrey D (v ⟨i, by omega⟩) (v ⟨i + 1, hi1⟩)} := by
  have h1 : D.cceGraph.Adj (v ⟨i, by omega⟩) (v ⟨i - 1, by omega⟩) :=
    v.toHom.map_adj (pathGraph_adj.mpr (.inr (by dsimp; omega)))
  have h2 := cceGraph_adj_pathGraph_succ v hi1
  have hne : v ⟨i - 1, by omega⟩ ≠ v ⟨i + 1, hi1⟩ :=
    v.injective.ne (by rw [ne_eq, Fin.ext_iff]; dsimp; omega)
  have hpair := (outNeighborSet_eq_pair_uniqueCommonPrey_of_adj hD h1 h2 hne).2
  have hcomm : uniqueCommonPrey D (v ⟨i, by omega⟩) (v ⟨i - 1, by omega⟩) =
      uniqueCommonPrey D (v ⟨i - 1, by omega⟩) (v ⟨i, by omega⟩) := by
    refine uniqueCommonPrey_comm_of_existsUnique ?_
    have hu := existsUnique_commonPrey_of_pathGraph hD v (by omega) (i := i - 1) (by omega)
    have hfin : ∀ p, (⟨i - 1 + 1, p⟩ : Fin m) = ⟨i, by omega⟩ :=
      fun _ ↦ Fin.ext (by dsimp; omega)
    rw [hfin _] at hu
    exact hu.imp fun x ⟨⟨hx1, hx2⟩, huniq⟩ ↦ ⟨⟨hx2, hx1⟩, fun y hy ↦ huniq y ⟨hy.2, hy.1⟩⟩
  simpa [hcomm] using hpair

/-- In-neighborhood of an interior vertex on a path copy in `D.cceGraph`. -/
theorem inNeighborSet_pathGraph_interior {D : Digraph V} (hD : D.IsDegreeBounded 2 2)
    {m : ℕ} (v : Copy (pathGraph m) D.cceGraph) {i : ℕ} (hi0 : 0 < i) (hi1 : i + 1 < m) :
    D.inNeighborSet (v ⟨i, by omega⟩) =
      {uniqueCommonPred D (v ⟨i - 1, by omega⟩) (v ⟨i, by omega⟩),
        uniqueCommonPred D (v ⟨i, by omega⟩) (v ⟨i + 1, hi1⟩)} := by
  simpa [Digraph.outNeighborSet_reverse, uniqueCommonPrey_reverse] using
    outNeighborSet_pathGraph_interior hD.reverse (copyCast D.cceGraph_reverse.symm v) hi0 hi1

private lemma fin_pred_ne_succ {m : ℕ} [NeZero m] (hm : 3 ≤ m) (i : Fin m) : i - 1 ≠ i + 1 := by
  intro h
  have h1 : i = i + (1 + 1) := by
    calc
      i = i - 1 + 1 := (sub_add_cancel i 1).symm
      _ = i + 1 + 1 := by rw [h]
      _ = i + (1 + 1) := add_assoc i 1 1
  have h2 := left_eq_add.mp h1
  have hv := congrArg Fin.val h2
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega : 2 < m)] at hv

private lemma fin_ne_add_one {m : ℕ} [NeZero m] (hm : 2 ≤ m) (i : Fin m) : i ≠ i + 1 := by
  intro h
  have h1 := left_eq_add.mp h
  have hv := congrArg Fin.val h1
  simp [Nat.mod_eq_of_lt (by omega : 1 < m)] at hv

/-- Consecutive vertices along a cycle copy (`3 ≤ m`) in `D.cceGraph` are adjacent in
`D.cceGraph`. -/
theorem cceGraph_adj_cycleGraph_succ {D : Digraph V} {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (v : Copy (cycleGraph m) D.cceGraph) (i : Fin m) :
    D.cceGraph.Adj (v i) (v (i + 1)) :=
  v.toHom.map_adj (TauCeti.cycleGraph_adj_add_one hm i)

/-- Every vertex of a cycle copy (`3 ≤ m`) in `D.cceGraph` has CCE neighborhood `{v (i - 1),
v (i + 1)}`. -/
theorem cceGraph_neighborSet_cycleGraph {D : Digraph V} (hD : D.IsDegreeBounded 2 2)
    {m : ℕ} [NeZero m] (hm : 3 ≤ m) (v : Copy (cycleGraph m) D.cceGraph) (i : Fin m) :
    D.cceGraph.neighborSet (v i) = {v (i - 1), v (i + 1)} := by
  have h1 : D.cceGraph.Adj (v i) (v (i - 1)) := by
    have hadj := cceGraph_adj_cycleGraph_succ hm v (i - 1)
    rw [sub_add_cancel] at hadj
    exact hadj.symm
  have h2 := cceGraph_adj_cycleGraph_succ hm v i
  exact cceGraph_neighborSet_eq_pair_of_adj hD h1 h2 (v.injective.ne (fin_pred_ne_succ hm i))

/-- Every vertex of a cycle copy (`3 ≤ m`) in `D.cceGraph` has at least `2` CCE neighbors. -/
theorem two_le_ncard_cceGraph_neighborSet_cycleGraph {D : Digraph V} (hD : D.IsDegreeBounded 2 2)
    {m : ℕ} [NeZero m] (hm : 3 ≤ m) (v : Copy (cycleGraph m) D.cceGraph) (i : Fin m) :
    2 ≤ (D.cceGraph.neighborSet (v i)).ncard := by
  have hne : v (i - 1) ≠ v (i + 1) := v.injective.ne (fin_pred_ne_succ hm i)
  rw [cceGraph_neighborSet_cycleGraph hD hm v i, Set.ncard_pair hne]

/-- Consecutive vertices along a cycle copy (`3 ≤ m`) in `D.cceGraph` have a unique common
prey. -/
theorem existsUnique_commonPrey_of_cycleGraph {D : Digraph V} (hD : D.IsDegreeBounded 2 2)
    {m : ℕ} [NeZero m] (hm : 3 ≤ m) (v : Copy (cycleGraph m) D.cceGraph) (i : Fin m) :
    ∃! x : V, D.Adj (v i) x ∧ D.Adj (v (i + 1)) x :=
  existsUnique_commonPrey_of_two_le_ncard_cceGraph hD
    (two_le_ncard_cceGraph_neighborSet_cycleGraph hD hm v i) (cceGraph_adj_cycleGraph_succ hm v i)

/-- Consecutive vertices along a cycle copy (`3 ≤ m`) in `D.cceGraph` have a unique common
predator. -/
theorem existsUnique_commonPred_of_cycleGraph {D : Digraph V} (hD : D.IsDegreeBounded 2 2)
    {m : ℕ} [NeZero m] (hm : 3 ≤ m) (v : Copy (cycleGraph m) D.cceGraph) (i : Fin m) :
    ∃! y : V, D.Adj y (v i) ∧ D.Adj y (v (i + 1)) :=
  existsUnique_commonPred_of_two_le_ncard_cceGraph hD
    (two_le_ncard_cceGraph_neighborSet_cycleGraph hD hm v i) (cceGraph_adj_cycleGraph_succ hm v i)

/-- Out-neighborhood of a vertex on a cycle copy (`3 ≤ m`) in `D.cceGraph`. -/
theorem outNeighborSet_cycleGraph {D : Digraph V} (hD : D.IsDegreeBounded 2 2)
    {m : ℕ} [NeZero m] (hm : 3 ≤ m) (v : Copy (cycleGraph m) D.cceGraph) (i : Fin m) :
    D.outNeighborSet (v i) =
      {uniqueCommonPrey D (v (i - 1)) (v i), uniqueCommonPrey D (v i) (v (i + 1))} := by
  have h1 : D.cceGraph.Adj (v i) (v (i - 1)) := by
    have hadj := cceGraph_adj_cycleGraph_succ hm v (i - 1)
    rw [sub_add_cancel] at hadj
    exact hadj.symm
  have h2 := cceGraph_adj_cycleGraph_succ hm v i
  have hpair := (outNeighborSet_eq_pair_uniqueCommonPrey_of_adj hD h1 h2
    (v.injective.ne (fin_pred_ne_succ hm i))).2
  have hcomm : uniqueCommonPrey D (v i) (v (i - 1)) = uniqueCommonPrey D (v (i - 1)) (v i) := by
    refine uniqueCommonPrey_comm_of_existsUnique ?_
    have hu := existsUnique_commonPrey_of_cycleGraph hD hm v (i - 1)
    rw [sub_add_cancel] at hu
    exact hu.imp fun x ⟨⟨hx1, hx2⟩, huniq⟩ ↦ ⟨⟨hx2, hx1⟩, fun y hy ↦ huniq y ⟨hy.2, hy.1⟩⟩
  simpa [hcomm] using hpair

/-- In-neighborhood of a vertex on a cycle copy (`3 ≤ m`) in `D.cceGraph`. -/
theorem inNeighborSet_cycleGraph {D : Digraph V} (hD : D.IsDegreeBounded 2 2)
    {m : ℕ} [NeZero m] (hm : 3 ≤ m) (v : Copy (cycleGraph m) D.cceGraph) (i : Fin m) :
    D.inNeighborSet (v i) =
      {uniqueCommonPred D (v (i - 1)) (v i), uniqueCommonPred D (v i) (v (i + 1))} := by
  simpa [Digraph.outNeighborSet_reverse, uniqueCommonPrey_reverse] using
    outNeighborSet_cycleGraph hD.reverse hm (copyCast D.cceGraph_reverse.symm v) i

/-! ### 4. Non-Adjacent Common Prey/Predators Have CCE Degree at Most One -/

/-- Contrapositive form without `[Fintype V]`: if `u` has at least `2` CCE neighbors and `w`
preys on both `u` and `v ≠ u`, then `u` and `v` are adjacent in `D.cceGraph`. -/
theorem cceGraph_adj_of_two_le_ncard_of_commonPred {D : Digraph V} (hD : D.IsDegreeBounded 2 2)
    {w u v : V} (hu : 2 ≤ (D.cceGraph.neighborSet u).ncard) (hwu : D.Adj w u)
    (hwv : D.Adj w v) (hne : u ≠ v) : D.cceGraph.Adj u v := by
  obtain ⟨z₁, z₂, hz1, hz2, hz12⟩ :=
    exists_pair_of_two_le_ncard (cceGraph_neighborSet_finite hD u) hu
  obtain ⟨_, hpair⟩ := inNeighborSet_eq_pair_uniqueCommonPred_of_adj hD hz1 hz2 hz12
  have hwmem : w ∈ D.inNeighborSet u := (Digraph.mem_inNeighborSet_iff).mpr hwu
  rw [hpair, Set.mem_insert_iff, Set.mem_singleton_iff] at hwmem
  have hex : ∃ z : V, D.cceGraph.Adj u z ∧ D.Adj w z := by
    rcases hwmem with rfl | rfl
    · exact ⟨z₁, hz1, (adj_uniqueCommonPred_of_cceGraph_adj hz1).2⟩
    · exact ⟨z₂, hz2, (adj_uniqueCommonPred_of_cceGraph_adj hz2).2⟩
  obtain ⟨z, huz, hwz⟩ := hex
  have huv_eq : z = v := by
    rcases eq_or_eq_of_ncard_le_two (hD.outNeighborSet_finite w) (hD.ncard_outNeighborSet_le w)
      ((Digraph.mem_outNeighborSet_iff).mpr hwu) ((Digraph.mem_outNeighborSet_iff).mpr hwv)
      ((Digraph.mem_outNeighborSet_iff).mpr hwz) hne with hzu | hzv
    · exact False.elim (((Digraph.cceGraph_adj D u z).mp huz).1 hzu.symm)
    · exact hzv
  exact huv_eq ▸ huz

/-- Dual contrapositive form without `[Fintype V]`: if `u` has at least `2` CCE neighbors and
`u ≠ v` both prey on `w`, then `u` and `v` are adjacent in `D.cceGraph`. -/
theorem cceGraph_adj_of_two_le_ncard_of_commonPrey {D : Digraph V} (hD : D.IsDegreeBounded 2 2)
    {w u v : V} (hu : 2 ≤ (D.cceGraph.neighborSet u).ncard) (huw : D.Adj u w)
    (hvw : D.Adj v w) (hne : u ≠ v) : D.cceGraph.Adj u v := by
  simpa [Digraph.cceGraph_reverse] using cceGraph_adj_of_two_le_ncard_of_commonPred hD.reverse
    (by simpa [Digraph.cceGraph_reverse] using hu) huw hvw hne

/-- Two non-adjacent prey `u, v` of `w` each have at most `1` CCE neighbor. -/
theorem ncard_cceGraph_neighborSet_le_one_of_commonPred_not_adj {D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) {w u v : V} (hwu : D.Adj w u) (hwv : D.Adj w v)
    (hne : u ≠ v) (hnadj : ¬ D.cceGraph.Adj u v) :
    (D.cceGraph.neighborSet u).ncard ≤ 1 ∧ (D.cceGraph.neighborSet v).ncard ≤ 1 := by
  refine ⟨Nat.lt_succ_iff.mp (Nat.lt_of_not_le fun hu ↦
    hnadj (cceGraph_adj_of_two_le_ncard_of_commonPred hD hu hwu hwv hne)),
    Nat.lt_succ_iff.mp (Nat.lt_of_not_le fun hv ↦
      hnadj (cceGraph_adj_of_two_le_ncard_of_commonPred hD hv hwv hwu hne.symm).symm)⟩

/-- Two non-adjacent predators `u, v` of `w` each have at most `1` CCE neighbor. -/
theorem ncard_cceGraph_neighborSet_le_one_of_commonPrey_not_adj {D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) {w u v : V} (huw : D.Adj u w) (hvw : D.Adj v w)
    (hne : u ≠ v) (hnadj : ¬ D.cceGraph.Adj u v) :
    (D.cceGraph.neighborSet u).ncard ≤ 1 ∧ (D.cceGraph.neighborSet v).ncard ≤ 1 := by
  simpa [Digraph.cceGraph_reverse] using
    ncard_cceGraph_neighborSet_le_one_of_commonPred_not_adj hD.reverse huw hvw hne
      (by simpa [Digraph.cceGraph_reverse] using hnadj)

/-- Two prey of a vertex not adjacent in `D.cceGraph` each have CCE degree at most `1`. -/
theorem degree_le_one_of_commonPred_not_adj [Fintype V] {D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) {w u v : V} [DecidableRel D.cceGraph.Adj]
    (hwu : D.Adj w u) (hwv : D.Adj w v) (hne : u ≠ v) (hnadj : ¬ D.cceGraph.Adj u v) :
    D.cceGraph.degree u ≤ 1 ∧ D.cceGraph.degree v ≤ 1 := by
  simp_rw [← SimpleGraph.ncard_neighborSet]
  exact ncard_cceGraph_neighborSet_le_one_of_commonPred_not_adj hD hwu hwv hne hnadj

/-- Two predators of a vertex not adjacent in `D.cceGraph` each have CCE degree at most `1`. -/
theorem degree_le_one_of_commonPrey_not_adj [Fintype V] {D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) {w u v : V} [DecidableRel D.cceGraph.Adj]
    (huw : D.Adj u w) (hvw : D.Adj v w) (hne : u ≠ v) (hnadj : ¬ D.cceGraph.Adj u v) :
    D.cceGraph.degree u ≤ 1 ∧ D.cceGraph.degree v ≤ 1 := by
  simp_rw [← SimpleGraph.ncard_neighborSet]
  exact ncard_cceGraph_neighborSet_le_one_of_commonPrey_not_adj hD huw hvw hne hnadj

/-- Contrapositive corollary: if `2 ≤ D.cceGraph.degree u` and `w` preys on both `u` and
`v ≠ u`, then `D.cceGraph.Adj u v`. -/
theorem cceGraph_adj_of_two_le_degree_of_commonPred [Fintype V] {D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) {w u v : V} [DecidableRel D.cceGraph.Adj]
    (hdeg : 2 ≤ D.cceGraph.degree u) (hwu : D.Adj w u) (hwv : D.Adj w v) (hne : u ≠ v) :
    D.cceGraph.Adj u v := by
  rw [← SimpleGraph.ncard_neighborSet] at hdeg
  exact cceGraph_adj_of_two_le_ncard_of_commonPred hD hdeg hwu hwv hne

/-- Dual contrapositive corollary: if `2 ≤ D.cceGraph.degree u` and `u ≠ v` both prey on `w`,
then `D.cceGraph.Adj u v`. -/
theorem cceGraph_adj_of_two_le_degree_of_commonPrey [Fintype V] {D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) {w u v : V} [DecidableRel D.cceGraph.Adj]
    (hdeg : 2 ≤ D.cceGraph.degree u) (huw : D.Adj u w) (hvw : D.Adj v w) (hne : u ≠ v) :
    D.cceGraph.Adj u v := by
  rw [← SimpleGraph.ncard_neighborSet] at hdeg
  exact cceGraph_adj_of_two_le_ncard_of_commonPrey hD hdeg huw hvw hne

/-! ### 5. Alignment Along Paths (`prop:key1` and `thm:key2`) -/

/-- If `u₀ → vₜ`, `u₁ → vₜ`, and `u₁ → vₜ₊₁` along two paths `u` (`ℓ ≥ 3`) and `v` in
`D.cceGraph`, then the unique common prey of `uᵢ` and `uᵢ₊₁` is `v_{t+i}` for all
`i < min (ℓ - 1) (m - t)`. -/
theorem uniqueCommonPrey_eq_of_pathGraph_start {D : Digraph V} (hD : D.IsDegreeBounded 2 2)
    {ℓ m t : ℕ} (u : Copy (pathGraph ℓ) D.cceGraph) (v : Copy (pathGraph m) D.cceGraph)
    (hℓ : 3 ≤ ℓ) (ht : t + 1 < m)
    (h0t : D.Adj (u ⟨0, by omega⟩) (v ⟨t, by omega⟩))
    (h1t : D.Adj (u ⟨1, by omega⟩) (v ⟨t, by omega⟩))
    (h1t1 : D.Adj (u ⟨1, by omega⟩) (v ⟨t + 1, ht⟩)) :
    ∀ i : ℕ, i < min (ℓ - 1) (m - t) →
      ∃ (hi1 : i < ℓ) (hi2 : i + 1 < ℓ) (hti : t + i < m),
        uniqueCommonPrey D (u ⟨i, hi1⟩) (u ⟨i + 1, hi2⟩) = v ⟨t + i, hti⟩ ∧
          D.Adj (u ⟨i, hi1⟩) (v ⟨t + i, hti⟩) ∧
          D.Adj (u ⟨i + 1, hi2⟩) (v ⟨t + i, hti⟩) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    rcases i with _ | _ | k
    · refine ⟨by omega, by omega, by omega, ?_, h0t, h1t⟩
      exact uniqueCommonPrey_eq (existsUnique_commonPrey_of_pathGraph hD u hℓ (i := 0) (by omega))
        ⟨h0t, h1t⟩
    · have hadj12 := cceGraph_adj_pathGraph_succ u (i := 1) (by omega)
      let x := uniqueCommonPrey D (u ⟨1, by omega⟩) (u ⟨1 + 1, by omega⟩)
      have hx_adj : D.Adj (u ⟨1, by omega⟩) x ∧ D.Adj (u ⟨1 + 1, by omega⟩) x :=
        adj_uniqueCommonPrey_of_cceGraph_adj hadj12
      have hne_v : v ⟨t, by omega⟩ ≠ v ⟨t + 1, ht⟩ :=
        v.injective.ne (by rw [ne_eq, Fin.ext_iff]; dsimp; omega)
      have hout := outNeighborSet_eq_pair_of_adj hD h1t h1t1 hne_v
      have hx_mem : x ∈ D.outNeighborSet (u ⟨1, by omega⟩) :=
        (Digraph.mem_outNeighborSet_iff).mpr hx_adj.1
      rw [hout, Set.mem_insert_iff, Set.mem_singleton_iff] at hx_mem
      have hxeq : x = v ⟨t + 1, ht⟩ := by
        rcases hx_mem with hx0 | hx1
        · exfalso
          rw [hx0] at hx_adj
          exact not_three_mem_of_ncard_le_two
            (hD.inNeighborSet_finite (v ⟨t, by omega⟩))
            (hD.ncard_inNeighborSet_le (v ⟨t, by omega⟩))
            ((Digraph.mem_inNeighborSet_iff).mpr h0t)
            ((Digraph.mem_inNeighborSet_iff).mpr h1t)
            ((Digraph.mem_inNeighborSet_iff).mpr hx_adj.2)
            (u.injective.ne (by rw [ne_eq, Fin.ext_iff]; dsimp; omega))
            (u.injective.ne (by rw [ne_eq, Fin.ext_iff]; dsimp; omega))
            (u.injective.ne (by rw [ne_eq, Fin.ext_iff]; dsimp; omega))
        · exact hx1
      refine ⟨by omega, by omega, ht, hxeq, h1t1, hxeq ▸ hx_adj.2⟩
    · obtain ⟨hk0_1, hk0_2, htk0, -, huk, huk1⟩ := ih k (by omega) (by omega)
      obtain ⟨hk1_1, hk1_2, htk1, -, huk1', huk2⟩ := ih (k + 1) (by omega) (by omega)
      have huk2' : D.Adj (u ⟨k + 2, by omega⟩) (v ⟨t + k + 1, by omega⟩) := huk2
      have hu2_deg : 2 ≤ (D.cceGraph.neighborSet (u ⟨k + 2, by omega⟩)).ncard :=
        two_le_ncard_cceGraph_neighborSet_pathGraph_interior hD u (i := k + 2) (by omega)
          (by omega)
      have hout_card := ncard_outNeighborSet_eq_two_of_two_le_ncard_cceGraph hD hu2_deg
      obtain ⟨w, hw_mem, hw_ne⟩ := exists_ne_mem_of_two_le_ncard
        (hD.outNeighborSet_finite (u ⟨k + 2, by omega⟩)) (by omega)
        (v ⟨t + k + 1, by omega⟩) ((Digraph.mem_outNeighborSet_iff).mpr huk2')
      have hw_adj : D.Adj (u ⟨k + 2, by omega⟩) w := (Digraph.mem_outNeighborSet_iff).mp hw_mem
      have hv_deg : 2 ≤ (D.cceGraph.neighborSet (v ⟨t + k + 1, by omega⟩)).ncard :=
        two_le_ncard_cceGraph_neighborSet_pathGraph_interior hD v (i := t + k + 1) (by omega)
          (by omega)
      have hvw_cce := cceGraph_adj_of_two_le_ncard_of_commonPred hD hv_deg huk2' hw_adj hw_ne.symm
      have hnb_v := cceGraph_neighborSet_pathGraph_interior hD v (i := t + k + 1) (by omega)
        (by omega)
      have hw_nb : w ∈ D.cceGraph.neighborSet (v ⟨t + k + 1, by omega⟩) := hvw_cce
      rw [hnb_v, Set.mem_insert_iff, Set.mem_singleton_iff] at hw_nb
      have hw_eq : w = v ⟨t + (k + 2), by omega⟩ := by
        rcases hw_nb with hw0 | hw1
        · exfalso
          exact not_three_mem_of_ncard_le_two
            (hD.inNeighborSet_finite (v ⟨t + k, htk0⟩))
            (hD.ncard_inNeighborSet_le (v ⟨t + k, htk0⟩))
            ((Digraph.mem_inNeighborSet_iff).mpr huk)
            ((Digraph.mem_inNeighborSet_iff).mpr huk1)
            ((Digraph.mem_inNeighborSet_iff).mpr (hw0 ▸ hw_adj))
            (u.injective.ne (by rw [ne_eq, Fin.ext_iff]; dsimp; omega))
            (u.injective.ne (by rw [ne_eq, Fin.ext_iff]; dsimp; omega))
            (u.injective.ne (by rw [ne_eq, Fin.ext_iff]; dsimp; omega))
        · exact hw1.trans (congrArg v (Fin.ext (by dsimp; omega)))
      have hu2_next : D.Adj (u ⟨k + 2, by omega⟩) (v ⟨t + (k + 2), by omega⟩) := hw_eq ▸ hw_adj
      have hadj23 := cceGraph_adj_pathGraph_succ u (i := k + 2) (by omega)
      let x := uniqueCommonPrey D (u ⟨k + 2, by omega⟩) (u ⟨k + 2 + 1, by omega⟩)
      have hx_adj : D.Adj (u ⟨k + 2, by omega⟩) x ∧ D.Adj (u ⟨k + 2 + 1, by omega⟩) x :=
        adj_uniqueCommonPrey_of_cceGraph_adj hadj23
      have hne_v : v ⟨t + k + 1, by omega⟩ ≠ v ⟨t + (k + 2), by omega⟩ :=
        v.injective.ne (by rw [ne_eq, Fin.ext_iff]; dsimp; omega)
      have hout_u2 := outNeighborSet_eq_pair_of_adj hD huk2' hu2_next hne_v
      have hx_mem : x ∈ D.outNeighborSet (u ⟨k + 2, by omega⟩) :=
        (Digraph.mem_outNeighborSet_iff).mpr hx_adj.1
      rw [hout_u2, Set.mem_insert_iff, Set.mem_singleton_iff] at hx_mem
      have hx_eq : x = v ⟨t + (k + 2), by omega⟩ := by
        rcases hx_mem with hx0 | hx1
        · exfalso
          rw [hx0] at hx_adj
          exact not_three_mem_of_ncard_le_two
            (hD.inNeighborSet_finite (v ⟨t + k + 1, by omega⟩))
            (hD.ncard_inNeighborSet_le (v ⟨t + k + 1, by omega⟩))
            ((Digraph.mem_inNeighborSet_iff).mpr huk1')
            ((Digraph.mem_inNeighborSet_iff).mpr huk2')
            ((Digraph.mem_inNeighborSet_iff).mpr hx_adj.2)
            (u.injective.ne (by rw [ne_eq, Fin.ext_iff]; dsimp; omega))
            (u.injective.ne (by rw [ne_eq, Fin.ext_iff]; dsimp; omega))
            (u.injective.ne (by rw [ne_eq, Fin.ext_iff]; dsimp; omega))
        · exact hx1
      refine ⟨by omega, by omega, by omega, hx_eq, hu2_next, hx_eq ▸ hx_adj.2⟩

/-- Direct-index corollary of `uniqueCommonPrey_eq_of_pathGraph_start`. -/
theorem adj_of_pathGraph_start {D : Digraph V} (hD : D.IsDegreeBounded 2 2)
    {ℓ m t : ℕ} (u : Copy (pathGraph ℓ) D.cceGraph) (v : Copy (pathGraph m) D.cceGraph)
    (hℓ : 3 ≤ ℓ) (ht : t + 1 < m)
    (h0t : D.Adj (u ⟨0, by omega⟩) (v ⟨t, by omega⟩))
    (h1t : D.Adj (u ⟨1, by omega⟩) (v ⟨t, by omega⟩))
    (h1t1 : D.Adj (u ⟨1, by omega⟩) (v ⟨t + 1, ht⟩))
    {i : ℕ} (hi : i < min (ℓ - 1) (m - t)) (hi1 : i < ℓ) (hi2 : i + 1 < ℓ)
    (hti : t + i < m) :
    uniqueCommonPrey D (u ⟨i, hi1⟩) (u ⟨i + 1, hi2⟩) = v ⟨t + i, hti⟩ ∧
      D.Adj (u ⟨i, hi1⟩) (v ⟨t + i, hti⟩) ∧ D.Adj (u ⟨i + 1, hi2⟩) (v ⟨t + i, hti⟩) := by
  obtain ⟨_, _, _, h1, h2, h3⟩ :=
    uniqueCommonPrey_eq_of_pathGraph_start hD u v hℓ ht h0t h1t h1t1 i hi
  exact ⟨h1, h2, h3⟩

/-- Dual path-alignment propagation for `uniqueCommonPred`, obtained via `D.reverse`. -/
theorem uniqueCommonPred_eq_of_pathGraph_start {D : Digraph V} (hD : D.IsDegreeBounded 2 2)
    {ℓ m t : ℕ} (u : Copy (pathGraph ℓ) D.cceGraph) (v : Copy (pathGraph m) D.cceGraph)
    (hℓ : 3 ≤ ℓ) (ht : t + 1 < m)
    (h0t : D.Adj (v ⟨t, by omega⟩) (u ⟨0, by omega⟩))
    (h1t : D.Adj (v ⟨t, by omega⟩) (u ⟨1, by omega⟩))
    (h1t1 : D.Adj (v ⟨t + 1, ht⟩) (u ⟨1, by omega⟩)) :
    ∀ i : ℕ, i < min (ℓ - 1) (m - t) →
      ∃ (hi1 : i < ℓ) (hi2 : i + 1 < ℓ) (hti : t + i < m),
        uniqueCommonPred D (u ⟨i, hi1⟩) (u ⟨i + 1, hi2⟩) = v ⟨t + i, hti⟩ ∧
          D.Adj (v ⟨t + i, hti⟩) (u ⟨i, hi1⟩) ∧
          D.Adj (v ⟨t + i, hti⟩) (u ⟨i + 1, hi2⟩) := by
  simpa [uniqueCommonPrey_reverse, Digraph.reverse_adj] using
    uniqueCommonPrey_eq_of_pathGraph_start hD.reverse
      (copyCast D.cceGraph_reverse.symm u) (copyCast D.cceGraph_reverse.symm v)
      hℓ ht h0t h1t h1t1

/-- Self-alignment along a path `v` in `D.cceGraph`: if `uniqueCommonPrey D (v 0) (v 1) = v t`
with `2 ≤ t < m`, then for all `i < m - t`, `uniqueCommonPrey D (v i) (v (i + 1)) = v (t + i)`
and `uniqueCommonPred D (v (t + i - 1)) (v (t + i)) = v i`. -/
theorem uniqueCommonPrey_and_pred_eq_of_pathGraph_self {D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) {m t : ℕ} (v : Copy (pathGraph m) D.cceGraph)
    (hm : 3 ≤ m) (ht₂ : 2 ≤ t) (htm : t < m)
    (hprey : uniqueCommonPrey D (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) = v ⟨t, htm⟩) :
    ∀ i : ℕ, i < m - t →
      ∃ (hi1 : i < m) (hi2 : i + 1 < m) (hti : t + i < m) (hti1 : t + i - 1 < m),
        uniqueCommonPrey D (v ⟨i, hi1⟩) (v ⟨i + 1, hi2⟩) = v ⟨t + i, hti⟩ ∧
          D.Adj (v ⟨i, hi1⟩) (v ⟨t + i, hti⟩) ∧
          D.Adj (v ⟨i + 1, hi2⟩) (v ⟨t + i, hti⟩) ∧
          uniqueCommonPred D (v ⟨t + i - 1, hti1⟩) (v ⟨t + i, hti⟩) = v ⟨i, hi1⟩ ∧
          D.Adj (v ⟨i, hi1⟩) (v ⟨t + i - 1, hti1⟩) := by
  have h01_adj := adj_uniqueCommonPrey_of_cceGraph_adj (cceGraph_adj_pathGraph_succ v (i := 0)
    (by omega))
  have h0t : D.Adj (v ⟨0, by omega⟩) (v ⟨t, htm⟩) := hprey ▸ h01_adj.1
  have h1t : D.Adj (v ⟨1, by omega⟩) (v ⟨t, htm⟩) := hprey ▸ h01_adj.2
  have hin_t : D.inNeighborSet (v ⟨t, htm⟩) = {v ⟨0, by omega⟩, v ⟨1, by omega⟩} :=
    inNeighborSet_eq_pair_of_adj hD h0t h1t
      (v.injective.ne (by rw [ne_eq, Fin.ext_iff]; dsimp; omega))
  have hpred_adj : D.Adj (uniqueCommonPred D (v ⟨t - 1, by omega⟩) (v ⟨t, htm⟩))
      (v ⟨t - 1, by omega⟩) ∧
      D.Adj (uniqueCommonPred D (v ⟨t - 1, by omega⟩) (v ⟨t, htm⟩)) (v ⟨t, htm⟩) := by
    have h := adj_uniqueCommonPred_of_cceGraph_adj
      (cceGraph_adj_pathGraph_succ v (i := t - 1) (by omega))
    have ht_fin : ∀ p, (⟨t - 1 + 1, p⟩ : Fin m) = ⟨t, htm⟩ :=
      fun _ ↦ Fin.ext (by dsimp; omega)
    rw [ht_fin _] at h
    exact h
  have hpred_or : uniqueCommonPred D (v ⟨t - 1, by omega⟩) (v ⟨t, htm⟩) = v ⟨0, by omega⟩ ∨
      uniqueCommonPred D (v ⟨t - 1, by omega⟩) (v ⟨t, htm⟩) = v ⟨1, by omega⟩ := by
    have hmem : uniqueCommonPred D (v ⟨t - 1, by omega⟩) (v ⟨t, htm⟩) ∈
        D.inNeighborSet (v ⟨t, htm⟩) := (Digraph.mem_inNeighborSet_iff).mpr hpred_adj.2
    rwa [hin_t, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  have hpred_ne1 : uniqueCommonPred D (v ⟨t - 1, by omega⟩) (v ⟨t, htm⟩) ≠ v ⟨1, by omega⟩ := by
    intro hyeq
    have h1t1 : D.Adj (v ⟨1, by omega⟩) (v ⟨t - 1, by omega⟩) := hyeq ▸ hpred_adj.1
    let v_rev : Copy (pathGraph m) D.cceGraph := v.comp (TauCeti.pathGraphRevIso m).toCopy
    let s : ℕ := m - 1 - t
    have hs_rev : v_rev ⟨s, by omega⟩ = v ⟨t, htm⟩ := by
      change v (TauCeti.pathGraphRevIso m ⟨s, by omega⟩) = v ⟨t, htm⟩
      rw [TauCeti.pathGraphRevIso_apply]
      congr 1; exact Fin.ext (by simp [Fin.val_rev, s]; omega)
    have hs1_rev : v_rev ⟨s + 1, by omega⟩ = v ⟨t - 1, by omega⟩ := by
      change v (TauCeti.pathGraphRevIso m ⟨s + 1, by omega⟩) = v ⟨t - 1, by omega⟩
      rw [TauCeti.pathGraphRevIso_apply]
      congr 1; exact Fin.ext (by simp [Fin.val_rev, s]; omega)
    have hprop := uniqueCommonPrey_eq_of_pathGraph_start hD v v_rev hm (t := s) (by omega)
      (hs_rev.symm ▸ h0t) (hs_rev.symm ▸ h1t) (hs1_rev.symm ▸ h1t1)
    let k : ℕ := t / 2
    obtain ⟨_, _, hsk, _, hvk, hvk1⟩ := hprop k (by omega)
    have hrev_k : v_rev ⟨s + k, hsk⟩ = v ⟨t - k, by omega⟩ := by
      change v (TauCeti.pathGraphRevIso m ⟨s + k, hsk⟩) = v ⟨t - k, by omega⟩
      rw [TauCeti.pathGraphRevIso_apply]
      congr 1; exact Fin.ext (by simp [Fin.val_rev, s]; omega)
    rcases Nat.mod_two_eq_zero_or_one t with heven | hodd
    · have hk_eq : t - k = k := by omega
      have hfin1 : ∀ p, (⟨k, p⟩ : Fin m) = ⟨t - k, by omega⟩ :=
        fun _ ↦ Fin.ext (by dsimp; omega)
      rw [hrev_k, ← hfin1 (by omega)] at hvk
      exact hD.isLoopless.not_adj_self _ hvk
    · have hk_eq : t - k = k + 1 := by omega
      have hfin1 : ∀ p, (⟨k + 1, p⟩ : Fin m) = ⟨t - k, by omega⟩ :=
        fun _ ↦ Fin.ext (by dsimp; omega)
      rw [hrev_k, ← hfin1 (by omega)] at hvk1
      exact hD.isLoopless.not_adj_self _ hvk1
  have hpred0 : uniqueCommonPred D (v ⟨t - 1, by omega⟩) (v ⟨t, htm⟩) = v ⟨0, by omega⟩ :=
    hpred_or.resolve_right hpred_ne1
  have h0t1 : D.Adj (v ⟨0, by omega⟩) (v ⟨t - 1, by omega⟩) := hpred0 ▸ hpred_adj.1
  intro i hi
  by_cases hmt1 : m - t = 1
  · obtain rfl : i = 0 := by omega
    exact ⟨by omega, by omega, htm, by omega, hprey, h0t, h1t, hpred0, h0t1⟩
  · have ht1 : t + 1 < m := by omega
    have hnext_adj := adj_uniqueCommonPred_of_cceGraph_adj
      (cceGraph_adj_pathGraph_succ v (i := t) ht1)
    have hz_mem : uniqueCommonPred D (v ⟨t, htm⟩) (v ⟨t + 1, ht1⟩) ∈
        D.inNeighborSet (v ⟨t, htm⟩) := (Digraph.mem_inNeighborSet_iff).mpr hnext_adj.1
    rw [hin_t, Set.mem_insert_iff, Set.mem_singleton_iff] at hz_mem
    have hz_ne0 : uniqueCommonPred D (v ⟨t, htm⟩) (v ⟨t + 1, ht1⟩) ≠ v ⟨0, by omega⟩ := by
      intro hzeq
      exact not_three_mem_of_ncard_le_two
        (hD.outNeighborSet_finite (v ⟨0, by omega⟩))
        (hD.ncard_outNeighborSet_le (v ⟨0, by omega⟩))
        ((Digraph.mem_outNeighborSet_iff).mpr h0t1)
        ((Digraph.mem_outNeighborSet_iff).mpr h0t)
        ((Digraph.mem_outNeighborSet_iff).mpr (hzeq ▸ hnext_adj.2))
        (v.injective.ne (by rw [ne_eq, Fin.ext_iff]; dsimp; omega))
        (v.injective.ne (by rw [ne_eq, Fin.ext_iff]; dsimp; omega))
        (v.injective.ne (by rw [ne_eq, Fin.ext_iff]; dsimp; omega))
    have hz1 : uniqueCommonPred D (v ⟨t, htm⟩) (v ⟨t + 1, ht1⟩) = v ⟨1, by omega⟩ :=
      hz_mem.resolve_left hz_ne0
    have h1t_next : D.Adj (v ⟨1, by omega⟩) (v ⟨t + 1, ht1⟩) := hz1 ▸ hnext_adj.2
    have hkey1 := uniqueCommonPrey_eq_of_pathGraph_start hD v v hm ht1 h0t h1t h1t_next
    cases i with
    | zero =>
      exact ⟨by omega, by omega, htm, by omega, hprey, h0t, h1t, hpred0, h0t1⟩
    | succ j =>
      obtain ⟨_, _, htj, -, -, hj1_t⟩ := hkey1 j (by omega)
      obtain ⟨hi1, hi2, hti, hprey_i, hadj_i, hadj_i1⟩ := hkey1 (j + 1) (by omega)
      have hti1 : t + (j + 1) - 1 < m := by omega
      have hfin_j1 : ∀ p, (⟨j + 1, p⟩ : Fin m) = ⟨j + 1, hi1⟩ := fun _ ↦ Fin.ext rfl
      have hfin_t : ∀ p, (⟨t + j, p⟩ : Fin m) = ⟨t + (j + 1) - 1, hti1⟩ := fun _ ↦ Fin.ext rfl
      have hadj_prev : D.Adj (v ⟨j + 1, hi1⟩) (v ⟨t + (j + 1) - 1, hti1⟩) := by
        rw [hfin_j1 _, hfin_t _] at hj1_t
        exact hj1_t
      have huniq_pred := existsUnique_commonPred_of_pathGraph hD v hm (i := t + (j + 1) - 1)
        (by omega)
      have hfin_next : ∀ p, (⟨t + (j + 1) - 1 + 1, p⟩ : Fin m) = ⟨t + (j + 1), hti⟩ :=
        fun _ ↦ Fin.ext (by dsimp; omega)
      rw [hfin_next _] at huniq_pred
      have hpred_eq := uniqueCommonPred_eq huniq_pred ⟨hadj_prev, hadj_i⟩
      exact ⟨hi1, hi2, hti, hti1, hprey_i, hadj_i, hadj_i1, hpred_eq, hadj_prev⟩

/-- Direct-index corollary of `uniqueCommonPrey_and_pred_eq_of_pathGraph_self`. -/
theorem uniqueCommonPrey_and_pred_eq_of_pathGraph_self_direct {D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) {m t : ℕ} (v : Copy (pathGraph m) D.cceGraph)
    (hm : 3 ≤ m) (ht₂ : 2 ≤ t) (htm : t < m)
    (hprey : uniqueCommonPrey D (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) = v ⟨t, htm⟩)
    {i : ℕ} (hi : i < m - t) (hi1 : i < m) (hi2 : i + 1 < m) (hti : t + i < m)
    (hti1 : t + i - 1 < m) :
    uniqueCommonPrey D (v ⟨i, hi1⟩) (v ⟨i + 1, hi2⟩) = v ⟨t + i, hti⟩ ∧
      D.Adj (v ⟨i, hi1⟩) (v ⟨t + i, hti⟩) ∧ D.Adj (v ⟨i + 1, hi2⟩) (v ⟨t + i, hti⟩) ∧
      uniqueCommonPred D (v ⟨t + i - 1, hti1⟩) (v ⟨t + i, hti⟩) = v ⟨i, hi1⟩ ∧
      D.Adj (v ⟨i, hi1⟩) (v ⟨t + i - 1, hti1⟩) := by
  obtain ⟨_, _, _, _, h1, h2, h3, h4, h5⟩ :=
    uniqueCommonPrey_and_pred_eq_of_pathGraph_self hD v hm ht₂ htm hprey i hi
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Dual self-alignment along a path `v` in `D.cceGraph` starting from `uniqueCommonPred`. -/
theorem uniqueCommonPred_and_prey_eq_of_pathGraph_self {D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) {m t : ℕ} (v : Copy (pathGraph m) D.cceGraph)
    (hm : 3 ≤ m) (ht₂ : 2 ≤ t) (htm : t < m)
    (hpred : uniqueCommonPred D (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) = v ⟨t, htm⟩) :
    ∀ i : ℕ, i < m - t →
      ∃ (hi1 : i < m) (hi2 : i + 1 < m) (hti : t + i < m) (hti1 : t + i - 1 < m),
        uniqueCommonPred D (v ⟨i, hi1⟩) (v ⟨i + 1, hi2⟩) = v ⟨t + i, hti⟩ ∧
          D.Adj (v ⟨t + i, hti⟩) (v ⟨i, hi1⟩) ∧
          D.Adj (v ⟨t + i, hti⟩) (v ⟨i + 1, hi2⟩) ∧
          uniqueCommonPrey D (v ⟨t + i - 1, hti1⟩) (v ⟨t + i, hti⟩) = v ⟨i, hi1⟩ ∧
          D.Adj (v ⟨t + i - 1, hti1⟩) (v ⟨i, hi1⟩) := by
  simpa [uniqueCommonPrey_reverse, uniqueCommonPred_reverse, Digraph.reverse_adj] using
    uniqueCommonPrey_and_pred_eq_of_pathGraph_self hD.reverse
      (copyCast D.cceGraph_reverse.symm v) hm ht₂ htm
      (by simpa [uniqueCommonPrey_reverse] using hpred)

/-! ### 6. Injectivity and Neighbor Relations Along Paths and Cycles -/

/-- Distinct edges of a path copy in `D.cceGraph` have distinct unique common prey. -/
theorem uniqueCommonPrey_ne_of_pathGraph {D : Digraph V} (hD : D.IsDegreeBounded 2 2)
    {m : ℕ} (v : Copy (pathGraph m) D.cceGraph)
    {i j : ℕ} (hi : i + 1 < m) (hj : j + 1 < m) (hne : i ≠ j) :
    uniqueCommonPrey D (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩) ≠
      uniqueCommonPrey D (v ⟨j, by omega⟩) (v ⟨j + 1, hj⟩) := by
  intro heq
  have hi_adj := adj_uniqueCommonPrey_of_cceGraph_adj (cceGraph_adj_pathGraph_succ v hi)
  have hj_adj := adj_uniqueCommonPrey_of_cceGraph_adj (cceGraph_adj_pathGraph_succ v hj)
  have hj1' : D.Adj (v ⟨j, by omega⟩) (uniqueCommonPrey D (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩)) :=
    heq ▸ hj_adj.1
  have hj2' : D.Adj (v ⟨j + 1, hj⟩) (uniqueCommonPrey D (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩)) :=
    heq ▸ hj_adj.2
  have hfin := hD.inNeighborSet_finite (uniqueCommonPrey D (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩))
  have hle := hD.ncard_inNeighborSet_le (uniqueCommonPrey D (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩))
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact not_three_mem_of_ncard_le_two hfin hle
      ((Digraph.mem_inNeighborSet_iff).mpr hi_adj.1)
      ((Digraph.mem_inNeighborSet_iff).mpr hi_adj.2)
      ((Digraph.mem_inNeighborSet_iff).mpr hj2')
      (v.injective.ne (by rw [ne_eq, Fin.ext_iff]; dsimp; omega))
      (v.injective.ne (by rw [ne_eq, Fin.ext_iff]; dsimp; omega))
      (v.injective.ne (by rw [ne_eq, Fin.ext_iff]; dsimp; omega))
  · exact not_three_mem_of_ncard_le_two hfin hle
      ((Digraph.mem_inNeighborSet_iff).mpr hi_adj.1)
      ((Digraph.mem_inNeighborSet_iff).mpr hi_adj.2)
      ((Digraph.mem_inNeighborSet_iff).mpr hj1')
      (v.injective.ne (by rw [ne_eq, Fin.ext_iff]; dsimp; omega))
      (v.injective.ne (by rw [ne_eq, Fin.ext_iff]; dsimp; omega))
      (v.injective.ne (by rw [ne_eq, Fin.ext_iff]; dsimp; omega))

/-- The map `i ↦ v^+_{i,i+1}` on edges of a path copy in `D.cceGraph` is injective. -/
theorem uniqueCommonPrey_injective_of_pathGraph {D : Digraph V} (hD : D.IsDegreeBounded 2 2)
    {m : ℕ} (v : Copy (pathGraph m) D.cceGraph) :
    Function.Injective (fun i : {i : ℕ // i + 1 < m} ↦
      uniqueCommonPrey D (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, i.2⟩)) := fun i j heq ↦ by
  by_contra hne
  exact uniqueCommonPrey_ne_of_pathGraph hD v i.2 j.2 (fun h ↦ hne (Subtype.ext h)) heq

/-- Distinct edges of a path copy in `D.cceGraph` have distinct unique common predators. -/
theorem uniqueCommonPred_ne_of_pathGraph {D : Digraph V} (hD : D.IsDegreeBounded 2 2)
    {m : ℕ} (v : Copy (pathGraph m) D.cceGraph)
    {i j : ℕ} (hi : i + 1 < m) (hj : j + 1 < m) (hne : i ≠ j) :
    uniqueCommonPred D (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩) ≠
      uniqueCommonPred D (v ⟨j, by omega⟩) (v ⟨j + 1, hj⟩) := by
  simpa [uniqueCommonPrey_reverse] using
    uniqueCommonPrey_ne_of_pathGraph hD.reverse (copyCast D.cceGraph_reverse.symm v) hi hj hne

/-- The map `i ↦ v^-_{i,i+1}` on edges of a path copy in `D.cceGraph` is injective. -/
theorem uniqueCommonPred_injective_of_pathGraph {D : Digraph V} (hD : D.IsDegreeBounded 2 2)
    {m : ℕ} (v : Copy (pathGraph m) D.cceGraph) :
    Function.Injective (fun i : {i : ℕ // i + 1 < m} ↦
      uniqueCommonPred D (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, i.2⟩)) := fun i j heq ↦ by
  by_contra hne
  exact uniqueCommonPred_ne_of_pathGraph hD v i.2 j.2 (fun h ↦ hne (Subtype.ext h)) heq

/-- Along a path copy in `D.cceGraph`, for `1 ≤ i` and `i + 2 < m`, any CCE neighbor of
`v^+_{i,i+1}` is `v^+_{i-1,i}` or `v^+_{i+1,i+2}`. -/
theorem cceGraph_adj_uniqueCommonPrey_of_pathGraph {D : Digraph V} (hD : D.IsDegreeBounded 2 2)
    {m i : ℕ} (v : Copy (pathGraph m) D.cceGraph) (hi0 : 1 ≤ i) (hi2 : i + 2 < m) {w : V}
    (hadj : D.cceGraph.Adj (uniqueCommonPrey D (v ⟨i, by omega⟩) (v ⟨i + 1, by omega⟩)) w) :
    w = uniqueCommonPrey D (v ⟨i - 1, by omega⟩) (v ⟨i, by omega⟩) ∨
      w = uniqueCommonPrey D (v ⟨i + 1, by omega⟩) (v ⟨i + 2, hi2⟩) := by
  let x := uniqueCommonPrey D (v ⟨i, by omega⟩) (v ⟨i + 1, by omega⟩)
  have hx_adj := adj_uniqueCommonPrey_of_cceGraph_adj (cceGraph_adj_pathGraph_succ v (i := i)
    (by omega))
  have hin_x : D.inNeighborSet x = {v ⟨i, by omega⟩, v ⟨i + 1, by omega⟩} :=
    inNeighborSet_eq_pair_of_adj hD hx_adj.1 hx_adj.2
      (v.injective.ne (by rw [ne_eq, Fin.ext_iff]; dsimp; omega))
  have hxw : x ≠ w := ((Digraph.cceGraph_adj D x w).mp hadj).1
  have hy_adj := adj_uniqueCommonPred_of_cceGraph_adj hadj
  have hy_mem : uniqueCommonPred D x w ∈ D.inNeighborSet x :=
    (Digraph.mem_inNeighborSet_iff).mpr hy_adj.1
  rw [hin_x, Set.mem_insert_iff, Set.mem_singleton_iff] at hy_mem
  rcases hy_mem with hy0 | hy1
  · left
    have hviw : D.Adj (v ⟨i, by omega⟩) w := hy0 ▸ hy_adj.2
    let x' := uniqueCommonPrey D (v ⟨i - 1, by omega⟩) (v ⟨i, by omega⟩)
    have hfin_i : ∀ p, (⟨i - 1 + 1, p⟩ : Fin m) = ⟨i, by omega⟩ :=
      fun _ ↦ Fin.ext (by dsimp; omega)
    have hx'_adj : D.Adj (v ⟨i, by omega⟩) x' := by
      have h := adj_uniqueCommonPrey_of_cceGraph_adj (cceGraph_adj_pathGraph_succ v (i := i - 1)
        (by omega))
      have h2 := h.2
      rw [hfin_i _] at h2
      exact h2
    have hne_xx' : x ≠ x' := by
      have hne := uniqueCommonPrey_ne_of_pathGraph hD v (i := i) (j := i - 1) (by omega)
        (by omega) (by omega)
      rw [hfin_i _] at hne
      exact hne
    exact (eq_or_eq_of_ncard_le_two (hD.outNeighborSet_finite (v ⟨i, by omega⟩))
      (hD.ncard_outNeighborSet_le (v ⟨i, by omega⟩))
      ((Digraph.mem_outNeighborSet_iff).mpr hx_adj.1)
      ((Digraph.mem_outNeighborSet_iff).mpr hx'_adj)
      ((Digraph.mem_outNeighborSet_iff).mpr hviw) hne_xx').resolve_left hxw.symm
  · right
    have hvi1w : D.Adj (v ⟨i + 1, by omega⟩) w := hy1 ▸ hy_adj.2
    let x'' := uniqueCommonPrey D (v ⟨i + 1, by omega⟩) (v ⟨i + 2, hi2⟩)
    have hx''_adj := (adj_uniqueCommonPrey_of_cceGraph_adj (cceGraph_adj_pathGraph_succ v
      (i := i + 1) hi2)).1
    have hne_xx'' : x ≠ x'' :=
      uniqueCommonPrey_ne_of_pathGraph hD v (i := i) (j := i + 1) (by omega) hi2 (by omega)
    exact (eq_or_eq_of_ncard_le_two (hD.outNeighborSet_finite (v ⟨i + 1, by omega⟩))
      (hD.ncard_outNeighborSet_le (v ⟨i + 1, by omega⟩))
      ((Digraph.mem_outNeighborSet_iff).mpr hx_adj.2)
      ((Digraph.mem_outNeighborSet_iff).mpr hx''_adj)
      ((Digraph.mem_outNeighborSet_iff).mpr hvi1w) hne_xx'').resolve_left hxw.symm

/-- Along a path copy in `D.cceGraph`, for `1 ≤ i` and `i + 2 < m`, any CCE neighbor of
`v^-_{i,i+1}` is `v^-_{i-1,i}` or `v^-_{i+1,i+2}`. -/
theorem cceGraph_adj_uniqueCommonPred_of_pathGraph {D : Digraph V} (hD : D.IsDegreeBounded 2 2)
    {m i : ℕ} (v : Copy (pathGraph m) D.cceGraph) (hi0 : 1 ≤ i) (hi2 : i + 2 < m) {w : V}
    (hadj : D.cceGraph.Adj (uniqueCommonPred D (v ⟨i, by omega⟩) (v ⟨i + 1, by omega⟩)) w) :
    w = uniqueCommonPred D (v ⟨i - 1, by omega⟩) (v ⟨i, by omega⟩) ∨
      w = uniqueCommonPred D (v ⟨i + 1, by omega⟩) (v ⟨i + 2, hi2⟩) := by
  simpa [uniqueCommonPrey_reverse, Digraph.cceGraph_reverse] using
    cceGraph_adj_uniqueCommonPrey_of_pathGraph hD.reverse (copyCast D.cceGraph_reverse.symm v)
      hi0 hi2 (by simpa [uniqueCommonPrey_reverse, Digraph.cceGraph_reverse] using hadj)

/-- Distinct edges of a cycle copy (`3 ≤ m`) in `D.cceGraph` have distinct unique common prey. -/
theorem uniqueCommonPrey_ne_of_cycleGraph {D : Digraph V} (hD : D.IsDegreeBounded 2 2)
    {m : ℕ} [NeZero m] (hm : 3 ≤ m) (v : Copy (cycleGraph m) D.cceGraph) {i j : Fin m}
    (hne : i ≠ j) :
    uniqueCommonPrey D (v i) (v (i + 1)) ≠ uniqueCommonPrey D (v j) (v (j + 1)) := by
  intro heq
  have hi_adj := adj_uniqueCommonPrey_of_cceGraph_adj (cceGraph_adj_cycleGraph_succ hm v i)
  have hj_adj := adj_uniqueCommonPrey_of_cceGraph_adj (cceGraph_adj_cycleGraph_succ hm v j)
  have hj1' : D.Adj (v j) (uniqueCommonPrey D (v i) (v (i + 1))) := heq ▸ hj_adj.1
  have hj2' : D.Adj (v (j + 1)) (uniqueCommonPrey D (v i) (v (i + 1))) := heq ▸ hj_adj.2
  have hfin := hD.inNeighborSet_finite (uniqueCommonPrey D (v i) (v (i + 1)))
  have hle := hD.ncard_inNeighborSet_le (uniqueCommonPrey D (v i) (v (i + 1)))
  have hi_ne : i ≠ i + 1 := fin_ne_add_one (by omega) i
  by_cases hj_succ : j = i + 1
  · have hi_j1 : i ≠ j + 1 := by
      rw [hj_succ]
      have h := fin_pred_ne_succ hm (i + 1)
      simpa [add_sub_cancel_right] using h
    have hi1_j1 : i + 1 ≠ j + 1 := by
      rw [hj_succ]
      exact fin_ne_add_one (by omega) (i + 1)
    exact not_three_mem_of_ncard_le_two hfin hle
      ((Digraph.mem_inNeighborSet_iff).mpr hi_adj.1)
      ((Digraph.mem_inNeighborSet_iff).mpr hi_adj.2)
      ((Digraph.mem_inNeighborSet_iff).mpr hj2')
      (v.injective.ne hi_ne) (v.injective.ne hi_j1) (v.injective.ne hi1_j1)
  · exact not_three_mem_of_ncard_le_two hfin hle
      ((Digraph.mem_inNeighborSet_iff).mpr hi_adj.1)
      ((Digraph.mem_inNeighborSet_iff).mpr hi_adj.2)
      ((Digraph.mem_inNeighborSet_iff).mpr hj1')
      (v.injective.ne hi_ne) (v.injective.ne hne) (v.injective.ne (Ne.symm hj_succ))

/-- The map `i ↦ v^+_{i,i+1}` on edges of a cycle copy (`3 ≤ m`) in `D.cceGraph` is injective. -/
theorem uniqueCommonPrey_injective_of_cycleGraph {D : Digraph V} (hD : D.IsDegreeBounded 2 2)
    {m : ℕ} [NeZero m] (hm : 3 ≤ m) (v : Copy (cycleGraph m) D.cceGraph) :
    Function.Injective (fun i : Fin m ↦ uniqueCommonPrey D (v i) (v (i + 1))) := by
  intro i j heq
  by_contra hne
  exact uniqueCommonPrey_ne_of_cycleGraph hD hm v hne heq

/-- Distinct edges of a cycle copy (`3 ≤ m`) in `D.cceGraph` have distinct unique common
predators. -/
theorem uniqueCommonPred_ne_of_cycleGraph {D : Digraph V} (hD : D.IsDegreeBounded 2 2)
    {m : ℕ} [NeZero m] (hm : 3 ≤ m) (v : Copy (cycleGraph m) D.cceGraph) {i j : Fin m}
    (hne : i ≠ j) :
    uniqueCommonPred D (v i) (v (i + 1)) ≠ uniqueCommonPred D (v j) (v (j + 1)) := by
  simpa [uniqueCommonPrey_reverse] using
    uniqueCommonPrey_ne_of_cycleGraph hD.reverse hm (copyCast D.cceGraph_reverse.symm v) hne

/-- The map `i ↦ v^-_{i,i+1}` on edges of a cycle copy (`3 ≤ m`) in `D.cceGraph` is injective. -/
theorem uniqueCommonPred_injective_of_cycleGraph {D : Digraph V} (hD : D.IsDegreeBounded 2 2)
    {m : ℕ} [NeZero m] (hm : 3 ≤ m) (v : Copy (cycleGraph m) D.cceGraph) :
    Function.Injective (fun i : Fin m ↦ uniqueCommonPred D (v i) (v (i + 1))) := by
  intro i j heq
  by_contra hne
  exact uniqueCommonPred_ne_of_cycleGraph hD hm v hne heq

/-- Along a cycle copy (`3 ≤ m`) in `D.cceGraph`, any CCE neighbor of `v^+_{i,i+1}` is
`v^+_{i-1,i}` or `v^+_{i+1,i+2}`. -/
theorem cceGraph_adj_uniqueCommonPrey_of_cycleGraph {D : Digraph V} (hD : D.IsDegreeBounded 2 2)
    {m : ℕ} [NeZero m] (hm : 3 ≤ m) (v : Copy (cycleGraph m) D.cceGraph) (i : Fin m) {w : V}
    (hadj : D.cceGraph.Adj (uniqueCommonPrey D (v i) (v (i + 1))) w) :
    w = uniqueCommonPrey D (v (i - 1)) (v i) ∨
      w = uniqueCommonPrey D (v (i + 1)) (v (i + 2)) := by
  let x := uniqueCommonPrey D (v i) (v (i + 1))
  have hx_adj := adj_uniqueCommonPrey_of_cceGraph_adj (cceGraph_adj_cycleGraph_succ hm v i)
  have hin_x : D.inNeighborSet x = {v i, v (i + 1)} :=
    inNeighborSet_eq_pair_of_adj hD hx_adj.1 hx_adj.2
      (v.injective.ne (fin_ne_add_one (by omega) i))
  have hxw : x ≠ w := ((Digraph.cceGraph_adj D x w).mp hadj).1
  have hy_adj := adj_uniqueCommonPred_of_cceGraph_adj hadj
  have hy_mem : uniqueCommonPred D x w ∈ D.inNeighborSet x :=
    (Digraph.mem_inNeighborSet_iff).mpr hy_adj.1
  rw [hin_x, Set.mem_insert_iff, Set.mem_singleton_iff] at hy_mem
  rcases hy_mem with hy0 | hy1
  · left
    have hviw : D.Adj (v i) w := hy0 ▸ hy_adj.2
    let x' := uniqueCommonPrey D (v (i - 1)) (v i)
    have hx'_adj : D.Adj (v i) x' := by
      have h := adj_uniqueCommonPrey_of_cceGraph_adj (cceGraph_adj_cycleGraph_succ hm v (i - 1))
      rw [sub_add_cancel] at h
      exact h.2
    have hne_xx' : x ≠ x' := by
      have hne := uniqueCommonPrey_ne_of_cycleGraph hD hm v (i := i) (j := i - 1)
        (fun h ↦ fin_ne_add_one (by omega) (i - 1) (by rw [sub_add_cancel]; exact h.symm))
      rwa [sub_add_cancel] at hne
    exact (eq_or_eq_of_ncard_le_two (hD.outNeighborSet_finite (v i))
      (hD.ncard_outNeighborSet_le (v i))
      ((Digraph.mem_outNeighborSet_iff).mpr hx_adj.1)
      ((Digraph.mem_outNeighborSet_iff).mpr hx'_adj)
      ((Digraph.mem_outNeighborSet_iff).mpr hviw) hne_xx').resolve_left hxw.symm
  · right
    have hvi1w : D.Adj (v (i + 1)) w := hy1 ▸ hy_adj.2
    have h12 : (i + 1) + 1 = i + 2 :=
      Fin.ext (by simp [Fin.val_add, Nat.add_assoc, Nat.add_mod_mod])
    let x'' := uniqueCommonPrey D (v (i + 1)) (v (i + 2))
    have hx''_adj : D.Adj (v (i + 1)) x'' := by
      have h := adj_uniqueCommonPrey_of_cceGraph_adj (cceGraph_adj_cycleGraph_succ hm v (i + 1))
      rw [h12] at h
      exact h.1
    have hne_xx'' : x ≠ x'' := by
      have hne := uniqueCommonPrey_ne_of_cycleGraph hD hm v (i := i) (j := i + 1)
        (fin_ne_add_one (by omega) i)
      rwa [h12] at hne
    exact (eq_or_eq_of_ncard_le_two (hD.outNeighborSet_finite (v (i + 1)))
      (hD.ncard_outNeighborSet_le (v (i + 1)))
      ((Digraph.mem_outNeighborSet_iff).mpr hx_adj.2)
      ((Digraph.mem_outNeighborSet_iff).mpr hx''_adj)
      ((Digraph.mem_outNeighborSet_iff).mpr hvi1w) hne_xx'').resolve_left hxw.symm

/-- Along a cycle copy (`3 ≤ m`) in `D.cceGraph`, any CCE neighbor of `v^-_{i,i+1}` is
`v^-_{i-1,i}` or `v^-_{i+1,i+2}`. -/
theorem cceGraph_adj_uniqueCommonPred_of_cycleGraph {D : Digraph V} (hD : D.IsDegreeBounded 2 2)
    {m : ℕ} [NeZero m] (hm : 3 ≤ m) (v : Copy (cycleGraph m) D.cceGraph) (i : Fin m) {w : V}
    (hadj : D.cceGraph.Adj (uniqueCommonPred D (v i) (v (i + 1))) w) :
    w = uniqueCommonPred D (v (i - 1)) (v i) ∨
      w = uniqueCommonPred D (v (i + 1)) (v (i + 2)) := by
  simpa [uniqueCommonPrey_reverse, Digraph.cceGraph_reverse] using
    cceGraph_adj_uniqueCommonPrey_of_cycleGraph hD.reverse hm
      (copyCast D.cceGraph_reverse.symm v) i
      (by simpa [uniqueCommonPrey_reverse, Digraph.cceGraph_reverse] using hadj)

end Papers.arxiv_2405_13363
