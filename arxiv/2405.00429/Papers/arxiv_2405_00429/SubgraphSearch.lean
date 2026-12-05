module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Paluch, Mateusz Wasylkiewicz,
   "Clique-free t-matchings in degree-bounded graphs", arXiv:2405.00429 (v1),
   https://arxiv.org/abs/2405.00429v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00429.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring

/-!
# Finding Forbidden Subgraphs (Algorithm 2)

Formalizes Subsection 6.3 (`running.tex:103-185`) of Paluch and Wasylkiewicz
(`arXiv:2405.00429v1`): common-neighbor bounds (`edgeGamma*`), `lem:find-kpq-friend`
(`findKpqFriend`, `find_kpq_friend`), overlap transitivity (`kpq_overlap_transitive`), and
Algorithm 2 (`algFindKpq`, `algFindKpq_correct_and_linear_cost`). Structural complement
observations for `lem:find-kpq-naive` and Subsection 6.4 potential characterizations live in
`Papers.arxiv_2405_00429.SubgraphSearchObs`.
-/

@[expose] public section

namespace Papers.arxiv_2405_00429

open SimpleGraph PaperLib.SimpleGraph Finset

/-! ### 1. Common Neighbors, Edge Neighborhoods, and Bounded-Degree Edge Covering -/

section CommonNeighbors

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finset of common neighbors of `u` and `v` in `G`. -/
def commonNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Finset V :=
  G.neighborFinset u ∩ G.neighborFinset v

/-- Definitional unfolding of `commonNeighbors`. -/
theorem commonNeighbors_def (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    commonNeighbors G u v = G.neighborFinset u ∩ G.neighborFinset v := rfl

/-- Membership characterization for `commonNeighbors`. -/
@[simp] theorem mem_commonNeighbors {G : SimpleGraph V} [DecidableRel G.Adj] {u v w : V} :
    w ∈ commonNeighbors G u v ↔ G.Adj u w ∧ G.Adj v w := by simp [commonNeighbors_def]

/-- The common-neighbor set `Γ(u, v)` of an edge `(u, v)`. -/
def edgeGamma (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Finset V := commonNeighbors G u v

/-- The private-neighbor set `Γ₀(u, v)` of `u` outside `Γ(u, v)` and `{v}`. -/
def edgeGammaLeft (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Finset V :=
  (G.neighborFinset u).erase v \ commonNeighbors G u v

/-- The private-neighbor set `Γ₁(u, v)` of `v` outside `Γ(u, v)` and `{u}`. -/
def edgeGammaRight (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Finset V :=
  (G.neighborFinset v).erase u \ commonNeighbors G u v

/-- Definitional unfolding of `edgeGamma`. -/
theorem edgeGamma_def (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    edgeGamma G u v = commonNeighbors G u v := rfl

/-- Definitional unfolding of `edgeGammaLeft`. -/
theorem edgeGammaLeft_def (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    edgeGammaLeft G u v = (G.neighborFinset u).erase v \ commonNeighbors G u v := rfl

/-- Definitional unfolding of `edgeGammaRight`. -/
theorem edgeGammaRight_def (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    edgeGammaRight G u v = (G.neighborFinset v).erase u \ commonNeighbors G u v := rfl

/-- Neither endpoint belongs to `edgeGamma G u v`. -/
theorem endpoints_notMem_edgeGamma (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    u ∉ edgeGamma G u v ∧ v ∉ edgeGamma G u v := by simp [edgeGamma_def]

/-- In a `t`-bounded graph `G`, any edge `(u, v)` satisfies `|Γ(u, v)| + |Γ₀(u, v)| ≤ t`. -/
theorem edgeGamma_card_add_le {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (hG : IsBoundedGraph G t) {u v : V} (hadj : G.Adj u v) :
    (edgeGamma G u v).card + (edgeGammaLeft G u v).card ≤ t := by
  have hsub : commonNeighbors G u v ⊆ (G.neighborFinset u).erase v := fun w hw ↦
    Finset.mem_erase.mpr ⟨(G.ne_of_adj (mem_commonNeighbors.mp hw).2).symm,
      (G.mem_neighborFinset u w).mpr (mem_commonNeighbors.mp hw).1⟩
  rw [edgeGamma_def, edgeGammaLeft_def, Nat.add_comm, Finset.card_sdiff_add_card_eq_card hsub,
    Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr hadj), G.card_neighborFinset_eq_degree]
  have := (isBoundedGraph_iff G t).mp hG u; omega

/-- Symmetric bound `|Γ(u, v)| + |Γ₁(u, v)| ≤ t` for any edge `(u, v)` of a `t`-bounded graph. -/
theorem edgeGamma_card_add_right_le {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (hG : IsBoundedGraph G t) {u v : V} (hadj : G.Adj u v) :
    (edgeGamma G u v).card + (edgeGammaRight G u v).card ≤ t := by
  simpa only [edgeGamma_def, edgeGammaRight_def, edgeGammaLeft_def, commonNeighbors_def,
    Finset.inter_comm] using edgeGamma_card_add_le hG hadj.symm

private lemma kpq_sdiff_class_subset_neighborFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {p q : ℕ} {H : G.EquipartiteSubgraph p q} {c₀ : Finset V} (hc₀ : c₀ ∈ H.classes) {v : V}
    (hv : v ∈ c₀) : H.verts \ c₀ ⊆ G.neighborFinset v ∧ (H.verts \ c₀).card = (p - 1) * q :=
  ⟨fun u hu ↦ by
    obtain ⟨c₁, hc₁, hu₁⟩ := EquipartiteSubgraph.mem_verts.mp (Finset.mem_sdiff.mp hu).1
    exact (G.mem_neighborFinset v u).mpr
      (H.adj_of_ne c₀ hc₀ c₁ hc₁ (fun h ↦ (Finset.mem_sdiff.mp hu).2 (h ▸ hu₁)) v hv u hu₁),
   by rw [Finset.card_sdiff_of_subset (fun _ ↦ EquipartiteSubgraph.mem_verts_of_mem hc₀),
       H.card_verts, H.card_mem c₀ hc₀, Nat.mul_sub_right_distrib, Nat.one_mul]⟩

/-- In a `((p - 1) * q)`-bounded graph, any vertex `v` in a color class `c` of a `K^p_q` subgraph
`H` has at most one neighbor outside `H.verts \ c`. -/
theorem kpq_extra_neighbors_card_le_one {G : SimpleGraph V} [DecidableRel G.Adj] {p q : ℕ}
    (hG : IsBoundedGraph G ((p - 1) * q)) {H : G.EquipartiteSubgraph p q} {c : Finset V}
    (hc : c ∈ H.classes) {v : V} (hv : v ∈ c) : (G.neighborFinset v \ (H.verts \ c)).card ≤ 1 := by
  obtain ⟨hsub, hcard⟩ := kpq_sdiff_class_subset_neighborFinset hc hv
  rw [Finset.card_sdiff_of_subset hsub, G.card_neighborFinset_eq_degree, hcard]
  have := (isBoundedGraph_iff G ((p - 1) * q)).mp hG v; omega

/-- In a `((p - 1) * q)`-bounded graph, among any two distinct neighbors of `v ∈ c` (a class of
`H : G.EquipartiteSubgraph p q`), at least one lies in `H.verts \ c`. -/
theorem kpq_mem_sdiff_or_of_adj {G : SimpleGraph V} [DecidableRel G.Adj] {p q : ℕ}
    (hG : IsBoundedGraph G ((p - 1) * q)) {H : G.EquipartiteSubgraph p q} {c : Finset V}
    (hc : c ∈ H.classes) {v u₁ u₂ : V} (hv : v ∈ c) (h1 : G.Adj v u₁) (h2 : G.Adj v u₂)
    (hne : u₁ ≠ u₂) : u₁ ∈ H.verts \ c ∨ u₂ ∈ H.verts \ c := by
  by_contra hnot; push Not at hnot
  have hle := Finset.card_le_card (show ({u₁, u₂} : Finset V) ⊆ G.neighborFinset v \ (H.verts \ c)
    from fun w hw ↦ (Finset.mem_insert.mp hw).elim
      (fun h ↦ Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v w).mpr (h ▸ h1), h ▸ hnot.1⟩)
      (fun h ↦ Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset v w).mpr (Finset.mem_singleton.mp h ▸ h2),
         Finset.mem_singleton.mp h ▸ hnot.2⟩))
  rw [Finset.card_pair hne] at hle; have := kpq_extra_neighbors_card_le_one hG hc hv; omega

omit [DecidableEq V] in
/-- Every vertex belonging to a `K^p_q` subgraph of `G` has degree at least `(p - 1) * q` in `G`. -/
theorem degree_ge_of_mem_kpq {G : SimpleGraph V} [DecidableRel G.Adj] {p q : ℕ}
    {H : G.EquipartiteSubgraph p q} {v : V} (hv : v ∈ H.verts) : (p - 1) * q ≤ G.degree v := by
  classical
  obtain ⟨c₀, hc₀, hv₀⟩ := EquipartiteSubgraph.mem_verts.mp hv
  obtain ⟨hsub, hcard⟩ := kpq_sdiff_class_subset_neighborFinset hc₀ hv₀
  rw [← hcard, ← G.card_neighborFinset_eq_degree]; exact Finset.card_le_card hsub

/-- **Bounded-degree edge covering**: in a `((p - 1) * q)`-bounded graph `G`, if `v ∈ H.verts` for
some `H : G.EquipartiteSubgraph p q`, then for any two distinct neighbors `u₁ ≠ u₂` of `v`, at
least one of `s(v, u₁)`, `s(v, u₂)` belongs to `H.edges`. -/
theorem kpq_contains_one_of_two_edges {G : SimpleGraph V} [DecidableRel G.Adj] {p q : ℕ}
    (hG : IsBoundedGraph G ((p - 1) * q)) {H : G.EquipartiteSubgraph p q} {v u₁ u₂ : V}
    (hv : v ∈ H.verts) (hu₁ : G.Adj v u₁) (hu₂ : G.Adj v u₂) (hne : u₁ ≠ u₂) :
    s(v, u₁) ∈ H.edges ∨ s(v, u₂) ∈ H.edges := by
  obtain ⟨c₀, hc₀, hv₀⟩ := EquipartiteSubgraph.mem_verts.mp hv
  have toEdge : ∀ u, u ∈ H.verts \ c₀ → s(v, u) ∈ H.edges := fun u hu ↦ by
    obtain ⟨c₁, hc₁, hu₁⟩ := EquipartiteSubgraph.mem_verts.mp (Finset.mem_sdiff.mp hu).1
    exact EquipartiteSubgraph.mk_mem_edges.mpr
      ⟨c₀, hc₀, c₁, hc₁, fun h ↦ (Finset.mem_sdiff.mp hu).2 (h ▸ hu₁), hv₀, hu₁⟩
  exact (kpq_mem_sdiff_or_of_adj hG hc₀ hv₀ hu₁ hu₂ hne).imp (toEdge u₁) (toEdge u₂)

end CommonNeighbors

/-! ### 2. Lemma `lem:find-kpq-friend` and Its Two Inner Claims (`running.tex:114-137`) -/

section FindKpqFriend

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- First inner claim of `lem:find-kpq-friend` (`running.tex:119-124`): if `v₁ ∈ H.verts` in a
`((p - 1) * q)`-bounded graph `G`, then among any two distinct neighbors `u₁ ≠ u₂` of `v₁` and
any two distinct neighbors `z₁ u ≠ z₂ u` (each `≠ v₁`) of each `u ∈ {u₁, u₂}`, some `(u, z)` has
both `s(v₁, u)` and `s(u, z)` in `H.edges` (with `v₁ ≠ z`). -/
theorem find_kpq_friend_claim_one {G : SimpleGraph V} [DecidableRel G.Adj] {p q : ℕ}
    (hG : IsBoundedGraph G ((p - 1) * q)) {H : G.EquipartiteSubgraph p q}
    {v₁ u₁ u₂ : V} (hv₁ : v₁ ∈ H.verts) (hu₁ : G.Adj v₁ u₁) (hu₂ : G.Adj v₁ u₂)
    (hu₁₂ : u₁ ≠ u₂) (z₁ z₂ : V → V)
    (hz₁ : ∀ u ∈ ({u₁, u₂} : Finset V), G.Adj u (z₁ u) ∧ z₁ u ≠ v₁)
    (hz₂ : ∀ u ∈ ({u₁, u₂} : Finset V), G.Adj u (z₂ u) ∧ z₂ u ≠ v₁)
    (hzne : ∀ u ∈ ({u₁, u₂} : Finset V), z₁ u ≠ z₂ u) :
    ∃ u ∈ ({u₁, u₂} : Finset V), ∃ z ∈ ({z₁ u, z₂ u} : Finset V),
      s(v₁, u) ∈ H.edges ∧ s(u, z) ∈ H.edges ∧ v₁ ≠ z := by
  obtain ⟨u, hu_mem, hvu⟩ : ∃ u ∈ ({u₁, u₂} : Finset V), s(v₁, u) ∈ H.edges :=
    (kpq_contains_one_of_two_edges hG hv₁ hu₁ hu₂ hu₁₂).elim
      (fun h ↦ ⟨u₁, by simp, h⟩) (fun h ↦ ⟨u₂, by simp, h⟩)
  exact (kpq_contains_one_of_two_edges hG
      (EquipartiteSubgraph.mem_verts_of_mem_edges hvu (Sym2.mem_mk_right _ _))
      (hz₁ u hu_mem).1 (hz₂ u hu_mem).1 (hzne u hu_mem)).elim
    (fun hz ↦ ⟨u, hu_mem, z₁ u, by simp, hvu, hz, (hz₁ u hu_mem).2.symm⟩)
    (fun hz ↦ ⟨u, hu_mem, z₂ u, by simp, hvu, hz, (hz₂ u hu_mem).2.symm⟩)

omit [Fintype V] in
/-- Removing two distinct color classes from `H : G.EquipartiteSubgraph p q` leaves `(p - 2) * q`
vertices. -/
theorem kpq_sdiff_union_card {G : SimpleGraph V} {p q : ℕ} {H : G.EquipartiteSubgraph p q}
    {c₁ c₂ : Finset V} (hc₁ : c₁ ∈ H.classes) (hc₂ : c₂ ∈ H.classes) (hne : c₁ ≠ c₂) :
    (H.verts \ (c₁ ∪ c₂)).card = (p - 2) * q := by
  have hdisj : Disjoint c₁ c₂ := H.pairwiseDisjoint hc₁ hc₂ hne
  rw [Finset.card_sdiff_of_subset (Finset.union_subset
      (fun _ hx ↦ EquipartiteSubgraph.mem_verts_of_mem hc₁ hx)
      (fun _ hx ↦ EquipartiteSubgraph.mem_verts_of_mem hc₂ hx)),
    H.card_verts, Finset.card_union_of_disjoint hdisj, H.card_mem c₁ hc₁, H.card_mem c₂ hc₂]
  apply Nat.sub_eq_of_eq_add; rcases Nat.exists_eq_add_of_le' H.two_le with ⟨k, hk⟩
  rw [hk]; simp only [Nat.add_sub_cancel]; ring

/-- Second inner claim of `lem:find-kpq-friend` (`running.tex:125-136`): if `s(w₁, u)` and
`s(w₂, u)` belong to `H.edges`, then `w₁` and `w₂` have at least `max (p - 2) 1 * q` common
neighbors in `G`. -/
theorem find_kpq_friend_claim_two {G : SimpleGraph V} [DecidableRel G.Adj] {p q : ℕ}
    {H : G.EquipartiteSubgraph p q} {w₁ w₂ u : V}
    (hw₁ : s(w₁, u) ∈ H.edges) (hw₂ : s(w₂, u) ∈ H.edges) :
    max (p - 2) 1 * q ≤ (commonNeighbors G w₁ w₂).card := by
  obtain ⟨c₁, hc₁, cu₁, hcu₁, h1u, hw₁c, huc₁⟩ := EquipartiteSubgraph.mk_mem_edges.mp hw₁
  obtain ⟨c₂, hc₂, cu₂, hcu₂, h2u, hw₂c, huc₂⟩ := EquipartiteSubgraph.mk_mem_edges.mp hw₂
  obtain rfl := H.eq_of_mem_classes hcu₁ hcu₂ huc₁ huc₂
  by_cases hc12 : c₁ = c₂
  · subst hc12
    exact (Nat.mul_le_mul_right q (by have := H.two_le; omega)).trans
      ((kpq_sdiff_class_subset_neighborFinset hc₁ hw₁c).2 ▸ Finset.card_le_card fun x hx ↦
        mem_commonNeighbors.mpr
          ⟨(G.mem_neighborFinset w₁ x).mp ((kpq_sdiff_class_subset_neighborFinset hc₁ hw₁c).1 hx),
           (G.mem_neighborFinset w₂ x).mp ((kpq_sdiff_class_subset_neighborFinset hc₁ hw₂c).1 hx)⟩)
  · have h3p : 3 ≤ p := by
      have hle := Finset.card_le_card (show ({c₁, c₂, cu₁} : Finset (Finset V)) ⊆ H.classes from
        by simp [Finset.insert_subset_iff, hc₁, hc₂, hcu₁])
      rwa [Finset.card_insert_of_notMem (by simp [hc12, h1u]),
        Finset.card_insert_of_notMem (by simp [h2u]), Finset.card_singleton, H.card_classes] at hle
    rw [show max (p - 2) 1 = p - 2 by omega, ← kpq_sdiff_union_card hc₁ hc₂ hc12]
    exact Finset.card_le_card fun x hx ↦ by
      rw [Finset.mem_sdiff, Finset.mem_union] at hx
      obtain ⟨cx, hcx, hxm⟩ := EquipartiteSubgraph.mem_verts.mp hx.1
      exact mem_commonNeighbors.mpr
        ⟨H.adj_of_ne c₁ hc₁ cx hcx (fun h ↦ hx.2 (Or.inl (h ▸ hxm))) w₁ hw₁c x hxm,
         H.adj_of_ne c₂ hc₂ cx hcx (fun h ↦ hx.2 (Or.inr (h ▸ hxm))) w₂ hw₂c x hxm⟩

/-- Candidate list for `lem:find-kpq-friend`: at most 2 neighbors of `v₁` and 2 of each. -/
noncomputable def findKpqFriendCandidates (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ : V) :
    List V :=
  ((G.neighborFinset v₁).toList.take 2).flatMap fun u ↦
    ((G.neighborFinset u).erase v₁).toList.take 2

/-- `findKpqFriendCandidates` inspects at most 4 candidates in total. -/
theorem findKpqFriendCandidates_length_le (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ : V) :
    (findKpqFriendCandidates G v₁).length ≤ 4 := by
  have hsum : ∀ (l : List V) (f : V → List V), (∀ x ∈ l, (f x).length ≤ 2) →
      (l.flatMap f).length ≤ 2 * l.length := fun l f hf ↦ by
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]
                     have := hf a (by simp); have := ih (fun x hx ↦ hf x (by simp [hx])); omega
  have := hsum ((G.neighborFinset v₁).toList.take 2)
    (fun u ↦ ((G.neighborFinset u).erase v₁).toList.take 2) (fun _ _ ↦ List.length_take_le 2 _)
  have := List.length_take_le 2 (G.neighborFinset v₁).toList; unfold findKpqFriendCandidates; omega

/-- Candidate-search procedure for `lem:find-kpq-friend` (`running.tex:114-118`). -/
noncomputable def findKpqFriend (G : SimpleGraph V) [DecidableRel G.Adj] (p q : ℕ) (v₁ : V) :
    Option V :=
  (findKpqFriendCandidates G v₁).find? fun z ↦
    decide (max (p - 2) 1 * q ≤ (commonNeighbors G v₁ z).card)

omit [Fintype V] [DecidableEq V] in
private lemma toList_take_two_of_two_le {s : Finset V} (hs : 2 ≤ s.card) :
    ∃ a b, a ∈ s ∧ b ∈ s ∧ a ≠ b ∧ s.toList.take 2 = [a, b] := by
  have hlen : (s.toList.take 2).length = 2 := by rw [List.length_take, Finset.length_toList]; omega
  have hnd : (s.toList.take 2).Nodup := s.nodup_toList.take
  match heq : s.toList.take 2 with
  | [a, b] => rw [heq] at hnd
              exact ⟨a, b, Finset.mem_toList.mp (List.mem_of_mem_take (by rw [heq]; simp)),
                Finset.mem_toList.mp (List.mem_of_mem_take (by rw [heq]; simp)),
                by simpa using (List.nodup_cons.mp hnd).1, rfl⟩
  | [] | [_] | _ :: _ :: _ :: _ => simp [heq] at hlen

/-- **Lemma `lem:find-kpq-friend` (`running.tex:114-137`)**: in a `((p - 1) * q)`-bounded graph
`G` with `3 ≤ (p - 1) * q`, `findKpqFriend G p q v₁` either returns `none` (certifying `v₁` is in
no `K^p_q` of `G`) or `some v₂` with `v₂ ≠ v₁` and `max (p - 2) 1 * q ≤ |commonNeighbors v₁ v₂|`. -/
theorem find_kpq_friend {G : SimpleGraph V} [DecidableRel G.Adj] {p q : ℕ}
    (hG : IsBoundedGraph G ((p - 1) * q)) (ht : 3 ≤ (p - 1) * q) (v₁ : V) :
    match findKpqFriend G p q v₁ with
    | none => ¬ ∃ H : G.EquipartiteSubgraph p q, v₁ ∈ H.verts
    | some v₂ => v₂ ≠ v₁ ∧ max (p - 2) 1 * q ≤ (commonNeighbors G v₁ v₂).card := by
  cases hres : findKpqFriend G p q v₁ with
  | none =>
    rintro ⟨H, hv₁⟩
    obtain ⟨u₁, u₂, hu₁, hu₂, hu₁₂, htake1⟩ := toList_take_two_of_two_le (s := G.neighborFinset v₁)
      (by rw [G.card_neighborFinset_eq_degree]; have := degree_ge_of_mem_kpq hv₁; omega)
    obtain ⟨u, hu_take, hvu⟩ : ∃ u ∈ (G.neighborFinset v₁).toList.take 2, s(v₁, u) ∈ H.edges :=
      (kpq_contains_one_of_two_edges hG hv₁ ((G.mem_neighborFinset v₁ u₁).mp hu₁)
        ((G.mem_neighborFinset v₁ u₂).mp hu₂) hu₁₂).elim
        (fun h ↦ ⟨u₁, by rw [htake1]; simp, h⟩) (fun h ↦ ⟨u₂, by rw [htake1]; simp, h⟩)
    have huV := EquipartiteSubgraph.mem_verts_of_mem_edges hvu (Sym2.mem_mk_right _ _)
    obtain ⟨z₁, z₂, hz₁, hz₂, hz₁₂, htake2⟩ := toList_take_two_of_two_le
      (s := (G.neighborFinset u).erase v₁) (by
        rw [Finset.card_erase_of_mem
          ((G.mem_neighborFinset u v₁).mpr (H.adj_of_mk_mem_edges hvu).symm),
          G.card_neighborFinset_eq_degree]; have := degree_ge_of_mem_kpq huV; omega)
    obtain ⟨z, hz_take, huz⟩ :
        ∃ z ∈ ((G.neighborFinset u).erase v₁).toList.take 2, s(u, z) ∈ H.edges :=
      (kpq_contains_one_of_two_edges hG huV
        ((G.mem_neighborFinset u z₁).mp (Finset.mem_of_mem_erase hz₁))
        ((G.mem_neighborFinset u z₂).mp (Finset.mem_of_mem_erase hz₂)) hz₁₂).elim
        (fun h ↦ ⟨z₁, by rw [htake2]; simp, h⟩) (fun h ↦ ⟨z₂, by rw [htake2]; simp, h⟩)
    have hcn := find_kpq_friend_claim_two hvu (Sym2.eq_swap ▸ huz); unfold findKpqFriend at hres
    exact absurd (List.find?_eq_none.mp hres z (List.mem_flatMap.mpr ⟨u, hu_take, hz_take⟩))
      (by simp [hcn])
  | some v₂ =>
    unfold findKpqFriend at hres
    obtain ⟨u, _, hv₂_take⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hres)
    exact ⟨Finset.ne_of_mem_erase (Finset.mem_toList.mp (List.mem_of_mem_take hv₂_take)),
      of_decide_eq_true (List.find?_eq_some_iff_append.mp hres).1⟩

/-- Arithmetic bound showing `max (p - 2) 1 * q` is at least `t / 2` for `t = (p - 1) * q`. -/
theorem two_mul_max_sub_two_ge_t {p q : ℕ} (hp : 2 ≤ p) (_hq : 1 ≤ q) :
    (p - 1) * q ≤ 2 * (max (p - 2) 1 * q) :=
  (Nat.mul_le_mul_right q (by omega : p - 1 ≤ 2 * max (p - 2) 1)).trans_eq (Nat.mul_assoc 2 _ q)

end FindKpqFriend

/-! ### 3. Overlap Transitivity for Bounded `K^p_q` Subgraphs (`running.tex:170-179`) -/

section OverlapTransitivity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For `3 ≤ p` in a `((p - 1) * q)`-bounded graph, overlapping `K^p_q`s satisfy
`|H.verts \ H'.verts| ≤ 1`. -/
theorem card_sdiff_kpq_le_one_of_three_le {G : SimpleGraph V} [DecidableRel G.Adj] {p q : ℕ}
    (hp : 3 ≤ p) (hG : IsBoundedGraph G ((p - 1) * q))
    {H H' : G.EquipartiteSubgraph p q} (hov : (H.verts ∩ H'.verts).Nonempty) :
    (H.verts \ H'.verts).card ≤ 1 := by
  obtain ⟨v, hv⟩ := hov; rw [Finset.mem_inter] at hv; by_contra hgt
  obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hgt)
  rw [Finset.mem_sdiff] at hw₁ hw₂
  obtain ⟨c₁, hc₁, hw₁c⟩ := EquipartiteSubgraph.mem_verts.mp hw₁.1
  obtain ⟨c₂, hc₂, hw₂c⟩ := EquipartiteSubgraph.mem_verts.mp hw₂.1
  obtain ⟨cv, hcv, hvc⟩ := EquipartiteSubgraph.mem_verts.mp hv.1
  have habsurd : ∀ u ∈ H.verts, u ∈ H'.verts → u ∉ c₁ → u ∉ c₂ → False := fun u huH huH' huc₁
      huc₂ ↦ by
    obtain ⟨cu, hcu, hucu⟩ := EquipartiteSubgraph.mem_verts.mp huH
    obtain ⟨du, hdu, hudu⟩ := EquipartiteSubgraph.mem_verts.mp huH'
    exact (kpq_mem_sdiff_or_of_adj hG hdu hudu
      (H.adj_of_ne cu hcu c₁ hc₁ (fun h ↦ huc₁ (h ▸ hucu)) u hucu w₁ hw₁c)
      (H.adj_of_ne cu hcu c₂ hc₂ (fun h ↦ huc₂ (h ▸ hucu)) u hucu w₂ hw₂c) hw12).elim
      (fun h ↦ hw₁.2 (Finset.mem_sdiff.mp h).1) (fun h ↦ hw₂.2 (Finset.mem_sdiff.mp h).1)
  by_cases hv12 : v ∉ c₁ ∧ v ∉ c₂
  · exact habsurd v hv.1 hv.2 hv12.1 hv12.2
  · have hcv_eq : cv = c₁ ∨ cv = c₂ := (not_and_or.mp hv12).imp
      (fun h ↦ H.eq_of_mem_classes hcv hc₁ hvc (not_not.mp h))
      (fun h ↦ H.eq_of_mem_classes hcv hc₂ hvc (not_not.mp h))
    have h2q : 2 ≤ q := by
      obtain ⟨w, hwc, hne⟩ : ∃ w ∈ cv, v ≠ w := hcv_eq.elim
        (fun h ↦ ⟨w₁, h ▸ hw₁c, fun e ↦ hw₁.2 (e ▸ hv.2)⟩)
        (fun h ↦ ⟨w₂, h ▸ hw₂c, fun e ↦ hw₂.2 (e ▸ hv.2)⟩)
      have hle := Finset.card_le_card (show ({v, w} : Finset V) ⊆ cv by
        simp [Finset.insert_subset_iff, hvc, hwc])
      rwa [Finset.card_pair hne, H.card_mem cv hcv] at hle
    obtain ⟨c₃, hc₃_mem⟩ : (H.classes \ ({c₁, c₂} : Finset (Finset V))).Nonempty := by
      rw [← Finset.card_pos]; have : ({c₁, c₂} : Finset (Finset V)).card ≤ 2 := Finset.card_le_two
      have := Finset.le_card_sdiff ({c₁, c₂} : Finset (Finset V)) H.classes
      rw [H.card_classes] at this; omega
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc₃_mem
    obtain ⟨hc₃, hc31, hc32⟩ := hc₃_mem
    obtain ⟨dv, hdv, hvd⟩ := EquipartiteSubgraph.mem_verts.mp hv.2
    have hc3v : c₃ ≠ cv := by rcases hcv_eq with rfl | rfl <;> assumption
    have hc3_le : (c₃ \ H'.verts).card ≤ 1 := (Finset.card_le_card fun x hx ↦
      Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v x).mpr
        (H.adj_of_ne cv hcv c₃ hc₃ hc3v.symm v hvc x (Finset.mem_sdiff.mp hx).1),
        fun h ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp h).1⟩).trans
      (kpq_extra_neighbors_card_le_one hG hdv hvd)
    obtain ⟨u, hu⟩ : (c₃ ∩ H'.verts).Nonempty := Finset.card_pos.mp (by
      have := Finset.card_sdiff_add_card_inter c₃ H'.verts; rw [H.card_mem c₃ hc₃] at this; omega)
    exact habsurd u (EquipartiteSubgraph.mem_verts_of_mem hc₃ (Finset.mem_inter.mp hu).1)
      (Finset.mem_inter.mp hu).2
      (Finset.disjoint_left.mp (H.pairwiseDisjoint hc₃ hc₁ hc31) (Finset.mem_inter.mp hu).1)
      (Finset.disjoint_left.mp (H.pairwiseDisjoint hc₃ hc₂ hc32) (Finset.mem_inter.mp hu).1)

/-- For `p = 2` and `2 ≤ q` in a `q`-bounded graph, overlapping `K_{q,q}`s satisfy
`|H.verts \ H'.verts| ≤ 2`. -/
theorem card_sdiff_kpq_le_two_of_two {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    (hq : 2 ≤ q) (hG : IsBoundedGraph G q)
    {H H' : G.EquipartiteSubgraph 2 q} (hov : (H.verts ∩ H'.verts).Nonempty) :
    (H.verts \ H'.verts).card ≤ 2 := by
  have hother : ∀ {K : G.EquipartiteSubgraph 2 q} {c : Finset V}, c ∈ K.classes →
      ∃ d ∈ K.classes, d ≠ c ∧ K.verts \ c = d ∧ K.verts \ d = c := fun {K} {c} hc ↦ by
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hc, K.card_classes])
    have hde : d ∈ K.classes.erase c := hd ▸ Finset.mem_singleton_self d
    have hdm := Finset.mem_of_mem_erase hde; have hdc := Finset.ne_of_mem_erase hde
    have hpair : K.classes = {c, d} := (Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, hc, hdm])
      (by rw [Finset.card_pair hdc.symm, K.card_classes])).symm
    have hdisj := K.pairwiseDisjoint hc hdm hdc.symm
    refine ⟨d, hdm, hdc, ?_, ?_⟩ <;>
    · ext x; rw [Finset.mem_sdiff, EquipartiteSubgraph.mem_verts, hpair]
      simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
      exact ⟨fun h ↦ by tauto, fun h ↦ ⟨by tauto,
        Finset.disjoint_left.mp (by first | exact hdisj | exact hdisj.symm) h⟩⟩
  obtain ⟨v, hv⟩ := hov; rw [Finset.mem_inter] at hv
  obtain ⟨c₁, hc₁, hvc₁⟩ := EquipartiteSubgraph.mem_verts.mp hv.1
  obtain ⟨d₁, hd₁, hvd₁⟩ := EquipartiteSubgraph.mem_verts.mp hv.2
  obtain ⟨c₂, hc₂, _, hHc₁, hHc₂⟩ := hother hc₁; obtain ⟨d₂, hd₂, _, hH'd₁, hH'd₂⟩ := hother hd₁
  have hstep : ∀ (a : V) (ca cb da db : Finset V), ca ∈ H.classes → da ∈ H'.classes →
      a ∈ ca → a ∈ da → H.verts \ ca = cb → H'.verts \ da = db → (cb \ db).card ≤ 1 :=
    fun a ca cb da db hca hda haca hada hHca hH'da ↦ (Finset.card_le_card
      (Finset.sdiff_subset_sdiff (hHca ▸ (kpq_sdiff_class_subset_neighborFinset hca haca).1)
        (hH'da ▸ Finset.Subset.refl _))).trans
      (kpq_extra_neighbors_card_le_one (by simpa using hG) hda hada)
  have hc2_le := hstep v c₁ c₂ d₁ d₂ hc₁ hd₁ hvc₁ hvd₁ hHc₁ hH'd₁
  obtain ⟨u, hu⟩ : (c₂ ∩ d₂).Nonempty := Finset.card_pos.mp (by
    have := Finset.card_sdiff_add_card_inter c₂ d₂; rw [H.card_mem c₂ hc₂] at this; omega)
  have hc1_le := hstep u c₂ c₁ d₂ d₁ hc₂ hd₂ (Finset.mem_inter.mp hu).1
    (Finset.mem_inter.mp hu).2 hHc₂ hH'd₂
  have hunion : H.verts \ H'.verts ⊆ (c₁ \ d₁) ∪ (c₂ \ d₂) := fun x hx ↦
    if hx1 : x ∈ c₁ then Finset.mem_union_left _ (Finset.mem_sdiff.mpr
      ⟨hx1, fun h ↦ (Finset.mem_sdiff.mp hx).2 (EquipartiteSubgraph.mem_verts_of_mem hd₁ h)⟩)
    else Finset.mem_union_right _ (Finset.mem_sdiff.mpr
      ⟨hHc₁ ▸ Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, hx1⟩,
       fun h ↦ (Finset.mem_sdiff.mp hx).2 (EquipartiteSubgraph.mem_verts_of_mem hd₂ h)⟩)
  exact ((Finset.card_le_card hunion).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add hc1_le hc2_le)

/-- **Overlap transitivity (`running.tex:170-179`)**: in a `((p - 1) * q)`-bounded graph `G` with
`3 ≤ (p - 1) * q`, if `H₁` shares a vertex with `H₂` and with `H₃`, then `H₂` and `H₃` share a
vertex. -/
theorem kpq_overlap_transitive {G : SimpleGraph V} [DecidableRel G.Adj] {p q : ℕ}
    (ht : 3 ≤ (p - 1) * q) (hG : IsBoundedGraph G ((p - 1) * q))
    {H₁ H₂ H₃ : G.EquipartiteSubgraph p q}
    (h12 : (H₁.verts ∩ H₂.verts).Nonempty) (h13 : (H₁.verts ∩ H₃.verts).Nonempty) :
    (H₂.verts ∩ H₃.verts).Nonempty := by
  have hsub : H₁.verts \ (H₂.verts ∩ H₃.verts) ⊆ (H₁.verts \ H₂.verts) ∪ (H₁.verts \ H₃.verts) :=
    fun x hx ↦ by
      rw [Finset.mem_sdiff, Finset.mem_inter, not_and_or] at hx
      exact hx.2.elim (fun h ↦ Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx.1, h⟩))
        (fun h ↦ Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx.1, h⟩))
  obtain ⟨w, hw⟩ : (H₁.verts ∩ (H₂.verts ∩ H₃.verts)).Nonempty := Finset.card_pos.mp (by
    have := Finset.card_sdiff_add_card_inter H₁.verts (H₂.verts ∩ H₃.verts)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have := H₁.card_verts; have := H₁.two_le; have := H₁.one_le
    by_cases hp3 : 3 ≤ p
    · have := card_sdiff_kpq_le_one_of_three_le hp3 hG h12
      have := card_sdiff_kpq_le_one_of_three_le hp3 hG h13
      have : p * q = (p - 1) * q + q := by rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      omega
    · obtain rfl : p = 2 := by omega
      have hq3 : 3 ≤ q := by simpa using ht
      have hGq : IsBoundedGraph G q := by simpa using hG
      have := card_sdiff_kpq_le_two_of_two (by omega) hGq h12
      have := card_sdiff_kpq_le_two_of_two (by omega) hGq h13; omega)
  exact ⟨w, (Finset.mem_inter.mp hw).2⟩

end OverlapTransitivity

/-! ### 4. Algorithm 2 (`alg:find-kpq-main`) Correctness and `O(m)` Cost (`running.tex:141-185`) -/

section Algorithm2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Common-neighbor exclusion (Step 8 of Algorithm 2, `running.tex:165`)**: if neither `v₁` nor
`v₂` (`v₁ ≠ v₂`) belongs to any `K^p_q` of `G`, then no `w ∈ commonNeighbors G v₁ v₂` does. -/
theorem common_neighbor_notMem_kpq {G : SimpleGraph V} [DecidableRel G.Adj] {p q : ℕ}
    (hG : IsBoundedGraph G ((p - 1) * q)) {v₁ v₂ : V} (hne : v₁ ≠ v₂)
    (h1 : ¬ ∃ H : G.EquipartiteSubgraph p q, v₁ ∈ H.verts)
    (h2 : ¬ ∃ H : G.EquipartiteSubgraph p q, v₂ ∈ H.verts)
    {w : V} (hw : w ∈ commonNeighbors G v₁ v₂) :
    ¬ ∃ H : G.EquipartiteSubgraph p q, w ∈ H.verts := fun ⟨H, hwH⟩ ↦
  (kpq_contains_one_of_two_edges hG hwH (mem_commonNeighbors.mp hw).1.symm
    (mem_commonNeighbors.mp hw).2.symm hne).elim
    (fun he ↦ h1 ⟨H, EquipartiteSubgraph.mem_verts_of_mem_edges he (Sym2.mem_mk_right _ _)⟩)
    (fun he ↦ h2 ⟨H, EquipartiteSubgraph.mem_verts_of_mem_edges he (Sym2.mem_mk_right _ _)⟩)

/-- The active subgraph `G_S` retaining only edges of `G` with both endpoints in `S`. -/
def activeSubgraph (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj u v := u ∈ S ∧ v ∈ S ∧ G.Adj u v
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun u h ↦ G.loopless.irrefl u h.2.2⟩

/-- Decidable adjacency on `activeSubgraph G S`. -/
instance instDecidableRelActiveSubgraph (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    DecidableRel (activeSubgraph G S).Adj := fun u v ↦
  inferInstanceAs (Decidable (u ∈ S ∧ v ∈ S ∧ G.Adj u v))

private lemma isBoundedGraph_activeSubgraph {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (hG : IsBoundedGraph G t) (S : Finset V) : IsBoundedGraph (activeSubgraph G S) t := fun v ↦
  ((activeSubgraph G S).card_neighborFinset_eq_degree v ▸ Finset.card_le_card fun u hu ↦
    (G.mem_neighborFinset v u).mpr (((activeSubgraph G S).mem_neighborFinset v u).mp hu).2.2).trans
    (G.card_neighborFinset_eq_degree v ▸ (isBoundedGraph_iff G t).mp hG v)

private def restrictKpq {G : SimpleGraph V} {p q : ℕ} {S : Finset V}
    (H : G.EquipartiteSubgraph p q) (hsub : H.verts ⊆ S) :
    (activeSubgraph G S).EquipartiteSubgraph p q :=
  mkEquipartiteSubgraph H.classes H.two_le H.one_le H.card_classes H.card_mem
    fun c₁ hc₁ c₂ hc₂ hne u hu v hv ↦ ⟨hsub (EquipartiteSubgraph.mem_verts_of_mem hc₁ hu),
      hsub (EquipartiteSubgraph.mem_verts_of_mem hc₂ hv), H.adj_of_ne c₁ hc₁ c₂ hc₂ hne u hu v hv⟩

private def liftKpq {G : SimpleGraph V} {p q : ℕ} {S : Finset V}
    (H : (activeSubgraph G S).EquipartiteSubgraph p q) :
    {H' : G.EquipartiteSubgraph p q // H'.verts = H.verts ∧ H'.verts ⊆ S} :=
  let H' : G.EquipartiteSubgraph p q :=
    mkEquipartiteSubgraph H.classes H.two_le H.one_le H.card_classes H.card_mem
      (fun c₁ hc₁ c₂ hc₂ hne u hu v hv ↦ (H.adj_of_ne c₁ hc₁ c₂ hc₂ hne u hu v hv).2.2)
  have hv_eq : H'.verts = H.verts := eq_verts_of_classes_eq rfl
  ⟨H', hv_eq, fun v hv ↦ by
      rw [hv_eq] at hv
      obtain ⟨e, he, hve⟩ := EquipartiteSubgraph.mem_verts_iff_exists_mem_edges.mp hv
      induction e using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact (H.adj_of_mk_mem_edges he).1
        · exact (H.adj_of_mk_mem_edges he).2.1⟩

/-- The finset of all `K^p_q` subgraphs of `G` contained in the active vertex set `S`. -/
noncomputable def kpqsIn (G : SimpleGraph V) (p q : ℕ) (S : Finset V) :
    Finset (G.EquipartiteSubgraph p q) := Finset.univ.filter fun H ↦ H.verts ⊆ S

/-- Output state of Algorithm 2 (`alg:find-kpq-main`): emitted `K^p_q` subgraphs, emitted
overlapping pairs, and cumulative phase work counter. -/
structure AlgFindKpqResult (G : SimpleGraph V) (p q : ℕ) where
  /-- All `K^p_q` subgraphs emitted by Algorithm 2. -/
  found : Finset (G.EquipartiteSubgraph p q)
  /-- All ordered pairs of distinct overlapping `K^p_q` subgraphs emitted by Algorithm 2. -/
  overlaps : Finset (G.EquipartiteSubgraph p q × G.EquipartiteSubgraph p q)
  /-- Total work charged across all removal phases. -/
  work : ℕ

/-- Recursive phase loop of Algorithm 2 (`alg:find-kpq-main`, `running.tex:145-152`) on `S`. -/
noncomputable def algFindKpqLoop (G : SimpleGraph V) [DecidableRel G.Adj] (p q : ℕ)
    (S : Finset V) : AlgFindKpqResult G p q :=
  if hS : S.Nonempty then
    let v₁ : V := hS.choose; let t : ℕ := (p - 1) * q; let GS := activeSubgraph G S
    match findKpqFriend GS p q v₁ with
    | none =>
      let r := algFindKpqLoop G p q (S.erase v₁)
      { found := r.found, overlaps := r.overlaps, work := t + r.work }
    | some v₂ =>
      let cand := (kpqsIn G p q S).filter fun H ↦ v₁ ∈ H.verts ∨ v₂ ∈ H.verts
      if hcand : cand.Nonempty then
        let batch := (kpqsIn G p q S).filter fun H' ↦ (hcand.choose.verts ∩ H'.verts).Nonempty
        let r := algFindKpqLoop G p q (S \ hcand.choose.verts)
        { found := batch ∪ r.found, overlaps := batch.offDiag ∪ r.overlaps, work := t * t + r.work }
      else
        let r := algFindKpqLoop G p q (S \ insert v₁ (insert v₂ (commonNeighbors GS v₁ v₂)))
        { found := r.found, overlaps := r.overlaps, work := t * t + r.work }
  else { found := ∅, overlaps := ∅, work := 0 }
termination_by S.card
decreasing_by
  · exact Finset.card_erase_lt_of_mem hS.choose_spec
  · exact card_lt_card (sdiff_ssubset
      (mem_filter.mp (mem_filter.mp hcand.choose_spec).1).2 hcand.choose.verts_nonempty)
  · exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦ by
      have hm : hS.choose ∈
          S \ insert hS.choose (insert v₂ (commonNeighbors (activeSubgraph G S) hS.choose v₂)) := by
        rw [heq]; exact hS.choose_spec
      exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_insert_self _ _)⟩)

/-- **Algorithm 2 (`alg:find-kpq-main`, `running.tex:141-155`)**: removes all vertices of degree
`< (p - 1) * q` in Step 1 and runs `algFindKpqLoop` on the remaining active set. -/
noncomputable def algFindKpq (G : SimpleGraph V) [DecidableRel G.Adj] (p q : ℕ) :
    AlgFindKpqResult G p q :=
  algFindKpqLoop G p q (Finset.univ.filter fun v ↦ (p - 1) * q ≤ G.degree v)

private lemma work_step_le {t c r s w : ℕ} (hs : r + c = s) (hw : w ≤ 2 * t * r)
    (ht : t ≤ 2 * c) : t * t + w ≤ 2 * t * s := by
  have h1 : t * t ≤ t * (2 * c) := Nat.mul_le_mul_left t ht
  have h2 : t * (2 * c) = 2 * t * c := by ring
  rw [← hs, Nat.mul_add]; omega

private lemma algFindKpqLoop_spec {G : SimpleGraph V} [DecidableRel G.Adj] {p q : ℕ}
    (hp : 2 ≤ p) (hq : 1 ≤ q) (ht : 3 ≤ (p - 1) * q)
    (hG : IsBoundedGraph G ((p - 1) * q)) (S : Finset V) :
    let res := algFindKpqLoop G p q S
    res.found = kpqsIn G p q S ∧
    (∀ H₁ H₂ : G.EquipartiteSubgraph p q, (H₁, H₂) ∈ res.overlaps ↔
      H₁ ∈ kpqsIn G p q S ∧ H₂ ∈ kpqsIn G p q S ∧ H₁ ≠ H₂ ∧ (H₁.verts ∩ H₂.verts).Nonempty) ∧
    res.work ≤ 2 * ((p - 1) * q) * S.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    unfold algFindKpqLoop; by_cases hS : S.Nonempty <;> simp only [hS, ↓reduceDIte]
    · set v₁ := hS.choose; have hv₁ := hS.choose_spec
      set t := (p - 1) * q; set GS := activeSubgraph G S
      have hGS := isBoundedGraph_activeSubgraph hG S; have hfr_spec := find_kpq_friend hGS ht v₁
      cases hfr : findKpqFriend GS p q v₁ with
      | none =>
        rw [hfr] at hfr_spec; dsimp only
        obtain ⟨ih_f, ih_o, ih_w⟩ := ih _ (hn ▸ Finset.card_erase_lt_of_mem hv₁) (S.erase v₁) rfl
        have hkeq : kpqsIn G p q (S.erase v₁) = kpqsIn G p q S := by
          ext H; simp only [kpqsIn, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ h.trans (Finset.erase_subset _ _), fun hsub u hu ↦
            Finset.mem_erase.mpr
              ⟨fun e ↦ hfr_spec
                ⟨restrictKpq H hsub,
                  (eq_verts_of_classes_eq (H₁ := restrictKpq H hsub) (H₂ := H) rfl).symm ▸ e ▸ hu⟩,
                hsub hu⟩⟩
        have hce : (S.erase v₁).card + 1 = S.card := Finset.card_erase_add_one hv₁
        refine ⟨ih_f.trans hkeq, fun _ _ ↦ by rw [ih_o, hkeq], ?_⟩
        rw [← hn, ← hce, Nat.mul_add, Nat.mul_one]
        change (algFindKpqLoop G p q (S.erase v₁)).work ≤ 2 * t * (S.erase v₁).card at ih_w
        omega
      | some v₂ =>
        rw [hfr] at hfr_spec; dsimp only; obtain ⟨hv2_ne, hv2_cn⟩ := hfr_spec
        set cand := (kpqsIn G p q S).filter fun H ↦ v₁ ∈ H.verts ∨ v₂ ∈ H.verts
        by_cases hcand : cand.Nonempty <;> simp only [hcand, ↓reduceDIte]
        · set H := hcand.choose
          have hH_sub := (Finset.mem_filter.mp (Finset.mem_filter.mp hcand.choose_spec).1).2
          obtain ⟨ih_f, ih_o, ih_w⟩ := ih _
            (hn ▸ Finset.card_lt_card (Finset.sdiff_ssubset hH_sub H.verts_nonempty)) _ rfl
          set batch := (kpqsIn G p q S).filter fun H' ↦ (H.verts ∩ H'.verts).Nonempty
          have toSd : ∀ K ∈ kpqsIn G p q S, ¬ (H.verts ∩ K.verts).Nonempty →
              K ∈ kpqsIn G p q (S \ H.verts) := fun K hKS hnot ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun u hu ↦ Finset.mem_sdiff.mpr
              ⟨(Finset.mem_filter.mp hKS).2 hu, fun huH ↦ hnot ⟨u, Finset.mem_inter.mpr ⟨huH, hu⟩⟩⟩⟩
          have fromSd : kpqsIn G p q (S \ H.verts) ⊆ kpqsIn G p q S := fun K hK ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hK).2.trans Finset.sdiff_subset⟩
          have hfound : batch ∪ kpqsIn G p q (S \ H.verts) = kpqsIn G p q S := by
            ext H'; rw [Finset.mem_union]
            exact ⟨fun h ↦ h.elim (fun h ↦ (Finset.mem_filter.mp h).1) (fun h ↦ fromSd h),
              fun hsub ↦ if hov : (H.verts ∩ H'.verts).Nonempty
                then Or.inl (Finset.mem_filter.mpr ⟨hsub, hov⟩) else Or.inr (toSd H' hsub hov)⟩
          refine ⟨by rw [ih_f, hfound], fun H₁ H₂ ↦ ?_, by
            rw [← hn]; exact work_step_le (Finset.card_sdiff_add_card_eq_card hH_sub) ih_w
              (by rw [H.card_verts]; have := Nat.mul_le_mul_right q (Nat.sub_le p 1); omega)⟩
          rw [Finset.mem_union, Finset.mem_offDiag, ih_o]
          refine ⟨fun h ↦ h.elim (fun ⟨h1b, h2b, hne⟩ ↦ ⟨(Finset.mem_filter.mp h1b).1,
              (Finset.mem_filter.mp h2b).1, hne, kpq_overlap_transitive ht hG
                (Finset.mem_filter.mp h1b).2 (Finset.mem_filter.mp h2b).2⟩)
            (fun ⟨h1s, h2s, hne, hov⟩ ↦ ⟨fromSd h1s, fromSd h2s, hne, hov⟩),
            fun ⟨h1S, h2S, hne, hov⟩ ↦ ?_⟩
          by_cases h1b : (H.verts ∩ H₁.verts).Nonempty
          · exact Or.inl ⟨Finset.mem_filter.mpr ⟨h1S, h1b⟩, Finset.mem_filter.mpr ⟨h2S,
              kpq_overlap_transitive ht hG (Finset.inter_comm H.verts H₁.verts ▸ h1b) hov⟩, hne⟩
          · exact Or.inr ⟨toSd H₁ h1S h1b, toSd H₂ h2S fun h2b ↦ h1b (kpq_overlap_transitive ht hG
              (Finset.inter_comm H.verts H₂.verts ▸ h2b)
              (Finset.inter_comm H₁.verts H₂.verts ▸ hov)), hne, hov⟩
        · set R := insert v₁ (insert v₂ (commonNeighbors GS v₁ v₂))
          have hRsub : R ⊆ S := fun w hw ↦ (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ hv₁) fun hw ↦
            (Finset.mem_insert.mp hw).elim (fun h ↦ by
              unfold findKpqFriend at hfr
              obtain ⟨u, _, ht2⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hfr)
              exact h ▸ ((GS.mem_neighborFinset u v₂).mp (Finset.mem_of_mem_erase
                (Finset.mem_toList.mp (List.mem_of_mem_take ht2)))).2.1)
            (fun h ↦ (mem_commonNeighbors.mp h).1.2.1)
          obtain ⟨ih_f, ih_o, ih_w⟩ := ih _ (hn ▸ Finset.card_lt_card
            (Finset.sdiff_ssubset hRsub ⟨v₁, Finset.mem_insert_self _ _⟩)) (S \ R) rfl
          have hno : ∀ i, (i = v₁ ∨ i = v₂) → ¬ ∃ K : GS.EquipartiteSubgraph p q, i ∈ K.verts :=
            fun i hi ⟨K, hK⟩ ↦ let ⟨K', hK'eq, hK'sub⟩ := liftKpq K
              hcand ⟨K', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK'sub⟩,
                hi.imp (fun (h : i = v₁) ↦ h ▸ hK'eq ▸ hK) (fun (h : i = v₂) ↦ h ▸ hK'eq ▸ hK)⟩⟩
          have hkeq : kpqsIn G p q (S \ R) = kpqsIn G p q S := by
            ext H; simp only [kpqsIn, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun h ↦ h.trans Finset.sdiff_subset, fun hsub w hw ↦
              Finset.mem_sdiff.mpr ⟨hsub hw, fun hwR ↦ (Finset.mem_insert.mp hwR).elim
                (fun h1 ↦ hno v₁ (Or.inl rfl)
                  ⟨restrictKpq H hsub,
                    (eq_verts_of_classes_eq (H₁ := restrictKpq H hsub) (H₂ := H) rfl).symm ▸
                      h1 ▸ hw⟩)
                fun hwR ↦ (Finset.mem_insert.mp hwR).elim
                  (fun h2 ↦ hno v₂ (Or.inr rfl)
                    ⟨restrictKpq H hsub,
                      (eq_verts_of_classes_eq (H₁ := restrictKpq H hsub) (H₂ := H) rfl).symm ▸
                        h2 ▸ hw⟩)
                  (fun hcn ↦ common_neighbor_notMem_kpq hGS hv2_ne.symm (hno v₁ (Or.inl rfl))
                    (hno v₂ (Or.inr rfl)) hcn
                    ⟨restrictKpq H hsub,
                      (eq_verts_of_classes_eq (H₁ := restrictKpq H hsub) (H₂ := H) rfl).symm ▸
                        hw⟩)⟩⟩
          exact ⟨ih_f.trans hkeq, fun _ _ ↦ by rw [ih_o, hkeq], by
            rw [← hn]; exact work_step_le (Finset.card_sdiff_add_card_eq_card hRsub) ih_w (by
              have hle : (commonNeighbors GS v₁ v₂).card ≤ R.card := Finset.card_le_card fun _ hx ↦
                Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
              have hcn : max (p - 2) 1 * q ≤ (commonNeighbors GS v₁ v₂).card := hv2_cn
              have h2m := two_mul_max_sub_two_ge_t hp hq
              change (p - 1) * q ≤ 2 * R.card; omega)⟩
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hS
      have hkpq : kpqsIn G p q ∅ = ∅ := by ext H; simp [kpqsIn, H.verts_nonempty.ne_empty]
      exact ⟨hkpq.symm, fun _ _ ↦ by simp [hkpq], by simp⟩

/-- **Claim (`running.tex:157-185`)**: Algorithm 2 (`algFindKpq G p q`) finds every `K^p_q` of `G`,
detects all and only pairs of distinct overlapping `K^p_q`s, and incurs total phase work at most
`2 * t * |S₀| ≤ 4 * |E(G)|` (linear `O(m)` amortized cost). -/
theorem algFindKpq_correct_and_linear_cost {G : SimpleGraph V} [DecidableRel G.Adj] {p q : ℕ}
    (hp : 2 ≤ p) (hq : 1 ≤ q) (ht : 3 ≤ (p - 1) * q)
    (hG : IsBoundedGraph G ((p - 1) * q)) :
    let res := algFindKpq G p q
    let S₀ := Finset.univ.filter fun v : V ↦ (p - 1) * q ≤ G.degree v
    (∀ H : G.EquipartiteSubgraph p q, H ∈ res.found) ∧
    (∀ H₁ H₂ : G.EquipartiteSubgraph p q,
      (H₁, H₂) ∈ res.overlaps ↔ H₁ ≠ H₂ ∧ (H₁.verts ∩ H₂.verts).Nonempty) ∧
    res.work ≤ 2 * ((p - 1) * q) * S₀.card ∧
    2 * ((p - 1) * q) * S₀.card ≤ 4 * G.edgeFinset.card := by
  set S₀ := Finset.univ.filter fun v : V ↦ (p - 1) * q ≤ G.degree v
  have hspec := algFindKpqLoop_spec hp hq ht hG S₀
  have hkpq_univ : kpqsIn G p q S₀ = Finset.univ := by
    ext H; simp only [kpqsIn, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, degree_ge_of_mem_kpq hv⟩
  refine ⟨fun H ↦ by rw [algFindKpq, hspec.1, hkpq_univ]; exact Finset.mem_univ H,
    fun H₁ H₂ ↦ by rw [algFindKpq, hspec.2.1, hkpq_univ]; simp, hspec.2.2, ?_⟩
  have hhand : (p - 1) * q * S₀.card ≤ 2 * G.edgeFinset.card :=
    (by rw [Finset.sum_const, smul_eq_mul, mul_comm] : (p - 1) * q * S₀.card = ∑ _ ∈ S₀, _).trans_le
      ((Finset.sum_le_sum fun _ hv ↦ (Finset.mem_filter.mp hv).2).trans
        ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans_eq
          G.sum_degrees_eq_twice_card_edges))
  rw [Nat.mul_assoc]; omega

end Algorithm2


end Papers.arxiv_2405_00429
