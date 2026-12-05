module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Rockel-Wolff, "A Fast
   3-Approximation for the Capacitated Tree Cover Problem with Edge Loads", arXiv:2404.10638
   (v1), https://arxiv.org/abs/2404.10638. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10638.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Star
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Capacitated Tree Cover with Edge Loads: Portal-Tracked Tree Splitting Primitives

Defines list union helpers (including `sum_map_toList`), `TreeFrag`, `ValidFrag`, `sectorFinset`,
`ChildItem`, `ItemWF`, `absorbPrefix`, `extractMinPortal`, `starLoad`, `nextFitAux`,
`attachFrags`, `mkAbsorbFrag`, and `mkStarFrag` for the portal-tracked tree-splitting algorithm
Benjamin Rockel-Wolff, *"A Fast 3-Approximation for the Capacitated Tree Cover Problem with
Edge Loads"* (`arXiv:2404.10638v1`).

## Source correspondence

* Section 5.1 (`TreeCover.tex:343-361`): portal-tracked tree-splitting primitives.

## Formalization Notes

* See `Papers/arxiv_2404_10638/TreeSplitting.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_10638

open scoped BigOperators

section ListHelpers

/-- Union of a list of finsets. -/
@[expose] def listUnion {α : Type*} [DecidableEq α] : List (Finset α) → Finset α
  | [] => ∅
  | s :: ss => s ∪ listUnion ss

lemma listUnion_nil {α : Type*} [DecidableEq α] : listUnion ([] : List (Finset α)) = ∅ := rfl

lemma listUnion_cons {α : Type*} [DecidableEq α] (s : Finset α) (ss : List (Finset α)) :
    listUnion (s :: ss) = s ∪ listUnion ss := rfl

lemma mem_listUnion {α : Type*} [DecidableEq α] {x : α} {L : List (Finset α)} :
    x ∈ listUnion L ↔ ∃ s ∈ L, x ∈ s := by
  induction L with | nil => simp [listUnion] | cons _ _ ih => simp [listUnion, ih]

lemma listUnion_append {α : Type*} [DecidableEq α] (L₁ L₂ : List (Finset α)) :
    listUnion (L₁ ++ L₂) = listUnion L₁ ∪ listUnion L₂ := by
  induction L₁ with | nil => simp [listUnion] | cons _ _ ih =>
    simp [listUnion, ih, Finset.union_assoc]

lemma listUnion_perm {α : Type*} [DecidableEq α] {L₁ L₂ : List (Finset α)}
    (h : L₁.Perm L₂) : listUnion L₁ = listUnion L₂ := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [listUnion, ih]
  | swap _ _ _ => simp only [listUnion]; rw [Finset.union_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma listUnion_map_listUnion {α β : Type*} [DecidableEq β]
    (L : List (List α)) (f : α → Finset β) :
    listUnion (L.map fun B ↦ listUnion (B.map f)) = listUnion (L.flatten.map f) := by
  induction L with | nil => simp [listUnion] | cons _ _ ih =>
    simp only [List.map_cons, listUnion, List.flatten_cons, List.map_append, listUnion_append, ih]

lemma disjoint_listUnion_right {α : Type*} [DecidableEq α] {s : Finset α}
    {L : List (Finset α)} (h : ∀ t ∈ L, Disjoint s t) : Disjoint s (listUnion L) := by
  induction L with | nil => simp [listUnion] | cons t _ ih =>
    rw [listUnion, Finset.disjoint_union_right]
    exact ⟨h t (by simp), ih fun u hu ↦ h u (by simp [hu])⟩

lemma disjoint_listUnion_left {α : Type*} [DecidableEq α] {L : List (Finset α)}
    {t : Finset α} (h : ∀ s ∈ L, Disjoint s t) : Disjoint (listUnion L) t :=
  (disjoint_listUnion_right fun s hs ↦ (h s hs).symm).symm

lemma card_listUnion_of_pairwise {α : Type*} [DecidableEq α] {L : List (Finset α)}
    (h : L.Pairwise Disjoint) : (listUnion L).card = (L.map Finset.card).sum := by
  induction L with | nil => simp [listUnion] | cons _ _ ih =>
    rw [List.pairwise_cons] at h; rw [listUnion,
      Finset.card_union_of_disjoint (disjoint_listUnion_right h.1), ih h.2]; simp

lemma sum_listUnion_of_pairwise {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {L : List (Finset α)} (h : L.Pairwise Disjoint) (f : α → β) :
    (listUnion L).sum f = (L.map fun s ↦ s.sum f).sum := by
  induction L with | nil => simp [listUnion] | cons _ _ ih =>
    rw [List.pairwise_cons] at h; rw [listUnion,
      Finset.sum_union (disjoint_listUnion_right h.1), ih h.2]; simp

lemma pairwise_disjoint_flatten {α : Type*} [DecidableEq α]
    {L : List (List (Finset α))} (h1 : ∀ l ∈ L, l.Pairwise Disjoint)
    (h2 : L.Pairwise fun l₁ l₂ ↦ Disjoint (listUnion l₁) (listUnion l₂)) :
    L.flatten.Pairwise Disjoint := by
  induction L with | nil => simp | cons l _ ih =>
    rw [List.pairwise_cons] at h2; rw [List.flatten_cons, List.pairwise_append]
    refine ⟨h1 l (by simp), ih (fun a ha ↦ h1 a (by simp [ha])) h2.2, fun s hs t ht ↦ ?_⟩
    obtain ⟨m, hm, htm⟩ := List.mem_flatten.mp ht
    exact Finset.disjoint_left.mpr fun x hxs hxt ↦ Finset.disjoint_left.mp (h2.1 m hm)
      (mem_listUnion.mpr ⟨s, hs, hxs⟩) (mem_listUnion.mpr ⟨t, htm, hxt⟩)

lemma pairwise_disjoint_perm {α : Type*} {L₁ L₂ : List (Finset α)} (hp : L₁.Perm L₂)
    (h : L₁.Pairwise Disjoint) : L₂.Pairwise Disjoint :=
  (hp.pairwise_iff (fun {_ _} h ↦ h.symm)).mp h

lemma pairwise_listUnion_of_flatten {α : Type*} [DecidableEq α]
    {L : List (List (Finset α))} (h : L.flatten.Pairwise Disjoint) :
    (L.map listUnion).Pairwise Disjoint := by
  induction L with | nil => simp | cons _ _ ih =>
    rw [List.flatten_cons, List.pairwise_append] at h
    refine List.pairwise_cons.mpr ⟨fun s hs ↦ ?_, ih h.2.1⟩
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hs
    exact disjoint_listUnion_left fun a ha ↦ disjoint_listUnion_right fun b hb ↦
      h.2.2 a ha b (List.mem_flatten.mpr ⟨C, hC, hb⟩)

lemma pairwise_of_mem_flatten {α : Type*} {R : α → α → Prop} {L : List (List α)}
    (h : L.flatten.Pairwise R) {B : List α} (hB : B ∈ L) : B.Pairwise R := by
  obtain ⟨_, _, rfl⟩ := List.append_of_mem hB
  simp only [List.flatten_append, List.flatten_cons, List.pairwise_append] at h; exact h.2.1.1

lemma list_sum_map_le {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with | nil => simp | cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun x hx ↦ h x (by simp [hx]))

lemma list_sum_map_add_lt_of_mem {α : Type*} (l : List α) (f g : α → ℝ) (c : ℝ)
    (hle : ∀ x ∈ l, f x ≤ g x) {x₀ : α} (hx₀ : x₀ ∈ l) (hlt : f x₀ + c < g x₀) :
    (l.map f).sum + c < (l.map g).sum := by
  induction l with | nil => simp at hx₀ | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx₀ with rfl | hmem
    · linarith [list_sum_map_le as f g fun z hz ↦ hle z (by simp [hz])]
    · linarith [hle a (by simp), ih (fun z hz ↦ hle z (by simp [hz])) hmem]

lemma mem_le_sum_map {α : Type*} (l : List α) (f : α → ℝ)
    (hnn : ∀ x ∈ l, 0 ≤ f x) {x₀ : α} (hx₀ : x₀ ∈ l) : f x₀ ≤ (l.map f).sum := by
  induction l with | nil => simp at hx₀ | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have hs : 0 ≤ (as.map f).sum := List.sum_nonneg fun r hr ↦ by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr; exact hnn z (by simp [hz])
    rcases List.mem_cons.mp hx₀ with rfl | hm
    · linarith
    · linarith [hnn a (by simp), ih (fun z hz ↦ hnn z (by simp [hz])) hm]

lemma list_sum_map_const {α : Type*} (l : List α) (c : ℝ) :
    (l.map fun _ ↦ c).sum = (l.length : ℝ) * c := by
  induction l with | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons,
    List.length_cons, Nat.cast_add, Nat.cast_one, ih]; ring

lemma list_sum_map_mul_left {α : Type*} (c : ℝ) (l : List α) (f : α → ℝ) :
    (l.map fun x ↦ c * f x).sum = c * (l.map f).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]; ring

lemma list_sum_map_add {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun x ↦ f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]; ring

lemma sum_flatten_map_eq {α : Type*} (L : List (List α)) (f : α → ℝ) :
    (L.flatten.map f).sum = (L.map fun B ↦ (B.map f).sum).sum := by
  induction L with | nil => simp | cons _ _ ih =>
    simp only [List.flatten_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      ih]

lemma length_flatten_cast {α β : Type*} (l : List α) (f : α → List β) :
    ((l.map f).flatten.length : ℝ) = (l.map fun x ↦ ((f x).length : ℝ)).sum := by
  induction l with | nil => simp | cons _ _ ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, Nat.cast_add, List.sum_cons,
      ih]

lemma sum_map_toList {α : Type*} (s : Finset α) (f : α → ℝ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList s]; rfl

lemma listUnion_map_toList {V α : Type*} [DecidableEq α]
    (s : Finset V) (f : V → Finset α) : listUnion (s.toList.map f) = s.biUnion f := by
  ext x; simp [mem_listUnion]

end ListHelpers

section TreeFragAndSectors

/-- Tree fragment tracked during bottom-up splitting. -/
structure TreeFrag (V : Type*) where
  /-- Vertex set of the fragment. -/
  verts : Finset V
  /-- Edge set of the fragment. -/
  edges : Finset (Sym2 V)
  /-- Designated connection portal vertex. -/
  portal : V
  /-- Reserved load slack toward the parent. -/
  d_u : ℝ
  /-- Reserved edge cost toward the parent. -/
  d_c : ℝ

/-- Validity predicate for a `TreeFrag`: portal inside `verts`, valid edges, induced tree. -/
@[expose] def ValidFrag {V : Type*} (U : TreeFrag V) : Prop :=
  U.portal ∈ U.verts ∧ (∀ e ∈ U.edges, ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ U.verts) ∧
    ((SimpleGraph.fromEdgeSet (U.edges : Set (Sym2 V))).induce (U.verts : Set V)).IsTree

private lemma image_edgeSet_induce_fromEdgeSet {V : Type*} {E : Finset (Sym2 V)}
    {S : Finset V} (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ S) :
    Sym2.map Subtype.val ''
        ((SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).induce (S : Set V)).edgeSet =
      (E : Set (Sym2 V)) := by
  ext e; induction e using Sym2.inductionOn with | _ x y =>
    constructor
    · rintro ⟨e', he', heeq⟩; induction e' using Sym2.inductionOn with | _ a b =>
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj, SimpleGraph.fromEdgeSet_adj] at he'
        exact (by simpa using heeq : s(a.1, b.1) = s(x, y)) ▸ he'.1
    · intro he; refine ⟨s(⟨x, (hE _ he).2 x (by simp)⟩, ⟨y, (hE _ he).2 y (by simp)⟩), ?_, by simp⟩
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj, SimpleGraph.fromEdgeSet_adj]
      exact ⟨he, fun h ↦ (hE _ he).1 (Sym2.mk_isDiag_iff.mpr h)⟩

private lemma ncard_edgeSet_induce_fromEdgeSet {V : Type*} {E : Finset (Sym2 V)} {S : Finset V}
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ S) :
    ((SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).induce (S : Set V)).edgeSet.ncard = E.card := by
  conv_rhs => rw [← Set.ncard_coe_finset E, ← image_edgeSet_induce_fromEdgeSet hE,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

lemma isTree_fromEdgeSet_induce_of_connected {V : Type*} [Finite V]
    {E : Finset (Sym2 V)} {S : Finset V} (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ S)
    (hConn : ((SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).induce (S : Set V)).Connected)
    (hCard : E.card + 1 = S.card) :
    ((SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).induce (S : Set V)).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]; refine ⟨hConn, ?_⟩
  rw [Nat.card_coe_set_eq, ncard_edgeSet_induce_fromEdgeSet hE, Nat.card_coe_set_eq,
    Set.ncard_coe_finset]
  exact hCard

lemma ValidFrag.card_edges_add_one {V : Type*} [Finite V] {U : TreeFrag V}
    (hU : ValidFrag U) : U.edges.card + 1 = U.verts.card := by
  classical
  have hnc := (SimpleGraph.isTree_iff_connected_and_card.mp hU.2.2).2
  rwa [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    ncard_edgeSet_induce_fromEdgeSet hU.2.1] at hnc

lemma ValidFrag.treeLoad_nonneg {V : Type*} (I : TreeCoverInstance V) {U : TreeFrag V} :
    0 ≤ treeLoad I U.verts U.edges :=
  treeLoad_def .. ▸ add_nonneg (Finset.sum_nonneg fun _ _ ↦ I.b_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ I.u_nonneg _)

lemma pairwise_edges_disjoint_of_verts {V : Type*} {L : List (TreeFrag V)}
    (hV : ∀ U ∈ L, ValidFrag U) (hD : (L.map TreeFrag.verts).Pairwise Disjoint) :
    (L.map TreeFrag.edges).Pairwise Disjoint := by
  induction L with | nil => simp | cons U _ ih =>
    rw [List.map_cons, List.pairwise_cons] at hD ⊢
    refine ⟨fun E hE ↦ ?_, ih (fun W hW ↦ hV W (by simp [hW])) hD.2⟩
    obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hE; rw [Finset.disjoint_left]; intro e heU heW
    induction e using Sym2.inductionOn with | _ x _ =>
      exact Finset.disjoint_left.mp (hD.1 W.verts (List.mem_map.mpr ⟨W, hW, rfl⟩))
        (((hV U (by simp)).2.1 _ heU).2 x (by simp))
        (((hV W (by simp [hW])).2.1 _ heW).2 x (by simp))

/-- Subtree vertex finset `sectorFinset hT r v` rooted at `v` in tree `T` rooted at `r`. -/
noncomputable def sectorFinset {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun x ↦ x ∈ hT.sector r v

lemma mem_sectorFinset_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    {hT : T.IsTree} {r v x : V} : x ∈ sectorFinset hT r v ↔ x ∈ hT.sector r v := by
  classical
  simp [sectorFinset]

lemma self_mem_sectorFinset {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r v : V) : v ∈ sectorFinset hT r v :=
  mem_sectorFinset_iff.mpr (hT.self_mem_sector r v)

lemma sectorFinset_root {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) : sectorFinset hT r r = Finset.univ := by
  ext x; simp [mem_sectorFinset_iff]

lemma sectorFinset_card_lt_of_isChild {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {r v c : V} (hc : hT.IsChild r v c) :
    (sectorFinset hT r c).card < (sectorFinset hT r v).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨fun _ hx ↦ mem_sectorFinset_iff.mpr (hT.isAncestor_trans hc.isAncestor
      (mem_sectorFinset_iff.mp hx)), fun h ↦ ?_⟩)
  exact hT.notMem_sector_of_isChild hc (mem_sectorFinset_iff.mp (h ▸ self_mem_sectorFinset hT r v))

lemma sectorFinset_eq_insert_biUnion {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r v : V) :
    sectorFinset hT r v =
      insert v ((hT.childrenFinset r v).biUnion fun c ↦ sectorFinset hT r c) := by
  ext x; simp only [mem_sectorFinset_iff, Finset.mem_insert, Finset.mem_biUnion,
    hT.mem_childrenFinset_iff]
  simpa only [Set.mem_insert_iff, Set.mem_iUnion, hT.mem_children_iff, exists_prop] using
    Set.ext_iff.mp (hT.sector_eq_insert_biUnion_children r v) x

lemma inducedEdges_sectorFinset_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r v : V) :
    inducedEdges T (sectorFinset hT r v) = ((hT.childrenFinset r v).image fun c ↦ s(v, c)) ∪
      (hT.childrenFinset r v).biUnion fun c ↦ inducedEdges T (sectorFinset hT r c) := by
  ext e; induction e using Sym2.inductionOn with | _ x y =>
    simp only [mem_inducedEdges_mk_iff, Finset.mem_union, Finset.mem_image,
      Finset.mem_biUnion, hT.mem_childrenFinset_iff, mem_sectorFinset_iff]
    constructor
    · rintro ⟨hxy, hx, hy⟩
      have step : ∀ a b, hT.IsChild r a b → a ∈ hT.sector r v → b ∈ hT.sector r v →
          (∃ c, hT.IsChild r v c ∧ s(v, c) = s(a, b)) ∨
            ∃ c, hT.IsChild r v c ∧ T.Adj a b ∧ a ∈ hT.sector r c ∧ b ∈ hT.sector r c := by
        intro a b hab ha _; by_cases hav : a = v
        · subst hav; exact Or.inl ⟨b, hab, rfl⟩
        · obtain ⟨c, ⟨hvc, hac⟩, -⟩ := hT.mem_sector_ne_iff_existsUnique_child.mp ⟨ha, hav⟩
          exact Or.inr ⟨c, hvc, hab.adj, hac, hT.isAncestor_trans hac hab.isAncestor⟩
      rcases hT.adj_iff_isChild_or_isChild.mp hxy with h1 | h2
      · exact step x y h1 hx hy
      · rw [Sym2.eq_swap]; rcases step y x h2 hy hx with h1 | ⟨c, hvc, hyx, hyc, hxc⟩
        · exact Or.inl h1
        · exact Or.inr ⟨c, hvc, hyx.symm, hxc, hyc⟩
    · rintro (⟨c, hvc, heq⟩ | ⟨c, hvc, hadj, hxc, hyc⟩)
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hvc.adj, hT.self_mem_sector r v, hvc.isAncestor⟩
        · exact ⟨hvc.adj.symm, hvc.isAncestor, hT.self_mem_sector r v⟩
      · exact ⟨hadj, hT.isAncestor_trans hvc.isAncestor hxc,
          hT.isAncestor_trans hvc.isAncestor hyc⟩

lemma sector_children_disjoint {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (r v : V) :
    Set.PairwiseDisjoint (hT.childrenFinset r v : Set V) fun c ↦ sectorFinset hT r c := by
  intro c₁ hc₁ c₂ hc₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro x hx₁ hx₂
  rw [mem_sectorFinset_iff] at hx₁ hx₂
  exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne
    (hT.mem_childrenFinset_iff.mp hc₁) (hT.mem_childrenFinset_iff.mp hc₂) hne) hx₁ hx₂

lemma sum_inducedEdges_sectorFinset {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r v : V) (w : Sym2 V → ℝ) :
    ∑ e ∈ inducedEdges T (sectorFinset hT r v), w e =
      (∑ c ∈ hT.childrenFinset r v, w s(v, c)) +
        ∑ c ∈ hT.childrenFinset r v, ∑ e ∈ inducedEdges T (sectorFinset hT r c), w e := by
  let C := hT.childrenFinset r v; have hdisjC := sector_children_disjoint hT r v
  have hdisjE : Disjoint (C.image fun c ↦ s(v, c))
      (C.biUnion fun c ↦ inducedEdges T (sectorFinset hT r c)) := by
    rw [Finset.disjoint_left]; intro e he₁ he₂
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨c₂, hc₂, he₂⟩ := Finset.mem_biUnion.mp he₂
    exact hT.notMem_sector_of_isChild (hT.mem_childrenFinset_iff.mp hc₂)
      (mem_sectorFinset_iff.mp (mem_inducedEdges_mk_iff.mp he₂).2.1)
  have hinj : Set.InjOn (fun c ↦ s(v, c)) (C : Set V) := fun _ _ c₂ hc₂ heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h (hT.mem_childrenFinset_iff.mp hc₂).ne
  rw [inducedEdges_sectorFinset_eq hT r v, Finset.sum_union hdisjE, Finset.sum_image hinj,
    Finset.sum_biUnion fun _ hc₁ _ hc₂ hne ↦
      disjoint_inducedEdges_of_disjoint T (hdisjC hc₁ hc₂ hne)]

lemma treeLoad_sectorFinset_eq {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r v : V) :
    treeLoad I (sectorFinset hT r v) (inducedEdges T (sectorFinset hT r v)) =
      I.b v + ∑ c ∈ hT.childrenFinset r v,
        (treeLoad I (sectorFinset hT r c) (inducedEdges T (sectorFinset hT r c)) +
          I.u s(v, c)) := by
  have hvnot : v ∉ (hT.childrenFinset r v).biUnion fun c ↦ sectorFinset hT r c := by
    rw [Finset.mem_biUnion]; rintro ⟨c, hc, hvc⟩
    exact hT.notMem_sector_of_isChild (hT.mem_childrenFinset_iff.mp hc)
      (mem_sectorFinset_iff.mp hvc)
  have hVb : ∑ x ∈ sectorFinset hT r v, I.b x =
      I.b v + ∑ c ∈ hT.childrenFinset r v, ∑ x ∈ sectorFinset hT r c, I.b x := by
    rw [sectorFinset_eq_insert_biUnion hT r v, Finset.sum_insert hvnot,
      Finset.sum_biUnion (sector_children_disjoint hT r v)]
  rw [treeLoad_def, hVb, sum_inducedEdges_sectorFinset hT r v I.u, add_assoc]
  congr 1; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [treeLoad_def]; ring

lemma edgeCost_sectorFinset_eq {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r v : V) :
    ∑ e ∈ inducedEdges T (sectorFinset hT r v), I.c e =
      ∑ c ∈ hT.childrenFinset r v,
        ((∑ e ∈ inducedEdges T (sectorFinset hT r c), I.c e) + I.c s(v, c)) := by
  rw [sum_inducedEdges_sectorFinset hT r v I.c, add_comm, ← Finset.sum_add_distrib]

end TreeFragAndSectors

section PortalStepHelpers

/-- Recursive splitting result and summary statistics for one child subtree. -/
structure ChildItem (V : Type*) where
  /-- Child vertex at the root of this subtree. -/
  child : V
  /-- Complete fragments already emitted below `child`. -/
  emitted : List (TreeFrag V)
  /-- Remaining fragment attached to `child`. -/
  rem : TreeFrag V
  /-- Total subtree load below `child` including edge `(v, child)`. -/
  wc : ℝ
  /-- Upper-bounded load slack from `v` to `rem.portal`. -/
  uf : ℝ
  /-- Upper-bounded edge cost from `v` to `rem.portal`. -/
  cf : ℝ
  /-- Weight `treeLoad rem + uf` relevant when attaching to `v`. -/
  wf : ℝ

/-- Weight/portal consistency invariant for a `ChildItem` relative to parent `v`. -/
@[expose] def ItemWF {V : Type*} (I : TreeCoverInstance V) (v : V) (z : ChildItem V) : Prop :=
  z.uf = I.u s(v, z.rem.portal) ∧ z.cf = I.c s(v, z.rem.portal) ∧
    z.wf = treeLoad I z.rem.verts z.rem.edges + z.uf

lemma ItemWF_def {V : Type*} (I : TreeCoverInstance V) (v : V) (z : ChildItem V) :
    ItemWF I v z ↔ z.uf = I.u s(v, z.rem.portal) ∧ z.cf = I.c s(v, z.rem.portal) ∧
      z.wf = treeLoad I z.rem.verts z.rem.edges + z.uf :=
  Iff.rfl

/-- Greedily absorb light child items into `acc` while total load stays at most `1`. -/
noncomputable def absorbPrefix {V : Type*} (acc : ℝ) :
    List (ChildItem V) → List (ChildItem V) × List (ChildItem V)
  | [] => ([], [])
  | x :: xs => by
    classical
    exact if acc + x.wf ≤ 1 then
      let pr := absorbPrefix (acc + x.wf) xs; (x :: pr.1, pr.2)
    else ([], x :: xs)

lemma absorbPrefix_append {V : Type*} (acc : ℝ) (L : List (ChildItem V)) :
    (absorbPrefix acc L).1 ++ (absorbPrefix acc L).2 = L := by
  classical
  induction L generalizing acc with | nil => simp [absorbPrefix] | cons x _ ih =>
    dsimp [absorbPrefix]; split_ifs
    · simp [ih (acc + x.wf)]
    · rfl

lemma absorbPrefix_sum_le {V : Type*} (acc : ℝ) (L : List (ChildItem V))
    (hacc : acc ≤ 1) : acc + ((absorbPrefix acc L).1.map (·.wf)).sum ≤ 1 := by
  classical
  induction L generalizing acc with
  | nil => simpa [absorbPrefix] using hacc
  | cons x _ ih =>
    dsimp [absorbPrefix]; split_ifs with h
    · simpa [add_assoc] using ih (acc + x.wf) h
    · simpa using hacc

private lemma absorbPrefix_head_gt {V : Type*} (acc : ℝ) (L : List (ChildItem V))
    (x : ChildItem V) (xs : List (ChildItem V)) (hrem : (absorbPrefix acc L).2 = x :: xs) :
    1 < acc + ((absorbPrefix acc L).1.map (·.wf)).sum + x.wf := by
  classical
  induction L generalizing acc with
  | nil => simp [absorbPrefix] at hrem
  | cons y _ ih =>
    dsimp [absorbPrefix] at hrem ⊢; split_ifs at hrem with h
    · simp only [h, ↓reduceIte, List.map_cons, List.sum_cons]; linarith [ih (acc + y.wf) hrem]
    · simp only [List.cons.injEq] at hrem; rcases hrem with ⟨rfl, _⟩
      simp only [h, ↓reduceIte, List.map_nil, List.sum_nil, add_zero]; linarith

lemma absorbPrefix_rem_gt {V : Type*} (acc : ℝ) (L : List (ChildItem V))
    (hsort : L.Pairwise fun a b ↦ a.wf ≤ b.wf) :
    ∀ y ∈ (absorbPrefix acc L).2, 1 < acc + ((absorbPrefix acc L).1.map (·.wf)).sum + y.wf := by
  cases hrem : (absorbPrefix acc L).2 with
  | nil => intro _ hy; simp at hy
  | cons x xs =>
    have happ := absorbPrefix_append acc L; rw [hrem] at happ
    have hpx := List.pairwise_cons.mp (List.pairwise_append.mp (by
      simpa [happ] using hsort : ((absorbPrefix acc L).1 ++ x :: xs).Pairwise _)).2.1
    have hgt := absorbPrefix_head_gt acc L x xs hrem
    intro y hy; rcases List.mem_cons.mp hy with rfl | hm
    · exact hgt
    · linarith [hpx.1 y hm]

/-- Extract the child item with lexicographically smallest `(uf, cf)` portal pair. -/
noncomputable def extractMinPortal {V : Type*} (x : ChildItem V) :
    List (ChildItem V) → ChildItem V × List (ChildItem V)
  | [] => (x, [])
  | y :: ys => by
    classical
    let mr := extractMinPortal x ys
    exact if y.uf < mr.1.uf ∨ (y.uf = mr.1.uf ∧ y.cf ≤ mr.1.cf) then
      (y, mr.1 :: mr.2) else (mr.1, y :: mr.2)

lemma extractMinPortal_perm {V : Type*} (x : ChildItem V) (xs : List (ChildItem V)) :
    ((extractMinPortal x xs).1 :: (extractMinPortal x xs).2).Perm (x :: xs) := by
  classical
  induction xs with | nil => simp [extractMinPortal] | cons y ys ih =>
    dsimp [extractMinPortal]; split_ifs
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)
    · exact ((List.Perm.swap y _ _).trans (List.Perm.cons y ih)).trans (List.Perm.swap x y ys)

lemma extractMinPortal_length {V : Type*} (x : ChildItem V) (xs : List (ChildItem V)) :
    (extractMinPortal x xs).2.length = xs.length := by
  simpa only [List.length_cons, Nat.succ.injEq] using (extractMinPortal_perm x xs).length_eq

lemma extractMinPortal_le {V : Type*} (I : TreeCoverInstance V) (v : V)
    (x : ChildItem V) (xs : List (ChildItem V)) (hitem : ∀ z ∈ x :: xs, ItemWF I v z) :
    ∀ z ∈ x :: xs, (extractMinPortal x xs).1.uf ≤ z.uf ∧ (extractMinPortal x xs).1.cf ≤ z.cf := by
  classical
  induction xs with
  | nil => intro z hz; simp only [List.mem_singleton] at hz; subst hz; simp [extractMinPortal]
  | cons y ys ih =>
    have ihm := ih fun z hz ↦ hitem z (by simp only [List.mem_cons] at hz ⊢; tauto)
    have hm_mem : (extractMinPortal x ys).1 ∈ x :: y :: ys := by
      have h := (extractMinPortal_perm x ys).subset List.mem_cons_self
      simp only [List.mem_cons] at h ⊢; tauto
    have hmy := (hitem _ hm_mem).1; have hcy := (hitem _ hm_mem).2.1
    have hyu := (hitem y (by simp)).1; have hyc := (hitem y (by simp)).2.1
    dsimp [extractMinPortal]; split_ifs with hlt
    · have hmc : y.cf ≤ (extractMinPortal x ys).1.cf := by
        rcases hlt with h1 | ⟨_, h2⟩
        · rw [hyu, hmy] at h1; rw [hyc, hcy]; exact I.u_lt_imp_c_le _ _ h1
        · exact h2
      have hmu : y.uf ≤ (extractMinPortal x ys).1.uf := by rcases hlt with h1 | ⟨h1, _⟩ <;> linarith
      intro z hz; rw [List.mem_cons, List.mem_cons] at hz
      rcases hz with hzx | hzy | hm'
      · rw [hzx]; exact ⟨hmu.trans (ihm x (by simp)).1, hmc.trans (ihm x (by simp)).2⟩
      · rw [hzy]; exact ⟨le_rfl, le_rfl⟩
      · exact ⟨hmu.trans (ihm z (by simp [hm'])).1, hmc.trans (ihm z (by simp [hm'])).2⟩
    · push Not at hlt
      have hmc : (extractMinPortal x ys).1.cf ≤ y.cf := by
        rcases lt_or_eq_of_le hlt.1 with h1 | h1
        · rw [hmy, hyu] at h1; rw [hcy, hyc]; exact I.u_lt_imp_c_le _ _ h1
        · exact le_of_lt (hlt.2 h1.symm)
      intro z hz; rw [List.mem_cons, List.mem_cons] at hz
      rcases hz with hzx | hzy | hm'
      · rw [hzx]; exact ihm x (by simp)
      · rw [hzy]; exact ⟨hlt.1, hmc⟩
      · exact ihm z (by simp [hm'])

/-- Upper bound on the total load of a star bin merging `ChildItem` fragments via `min`-portal. -/
@[expose] noncomputable def starLoad {V : Type*} (I : TreeCoverInstance V) :
    List (ChildItem V) → ℝ
  | [] => 0
  | [x] => treeLoad I x.rem.verts x.rem.edges
  | x :: y :: rest => ((x :: y :: rest).map (·.wf)).sum +
      (rest.length : ℝ) * (extractMinPortal x (y :: rest)).1.uf

lemma starLoad_singleton {V : Type*} (I : TreeCoverInstance V) (x : ChildItem V) :
    starLoad I [x] = treeLoad I x.rem.verts x.rem.edges :=
  rfl

private lemma nextFit_not_fit_half {V : Type*} (I : TreeCoverInstance V) (v : V)
    (y : ChildItem V) (cur : List (ChildItem V)) (hcur : cur ≠ [])
    (hdesc : ∀ z ∈ cur, y.wf ≤ z.wf) (hitem : ∀ z ∈ y :: cur, ItemWF I v z)
    (hgt : 1 < starLoad I (y :: cur)) : (1 / 2 : ℝ) < (cur.map (·.wf)).sum := by
  cases cur with | nil => exact absurd rfl hcur | cons z zs =>
    have hmin := extractMinPortal_le I v y (z :: zs) hitem
    let m := (extractMinPortal y (z :: zs)).1
    have hyz : y.wf ≤ z.wf := hdesc z (by simp)
    have hzs : (zs.length : ℝ) * m.uf ≤ (zs.map (·.wf)).sum := by
      simpa [list_sum_map_const] using list_sum_map_le zs (fun _ ↦ m.uf) (·.wf) fun w hw ↦ by
        have hw' : w ∈ y :: z :: zs := by simp [hw]
        linarith [(hmin w hw').1, ValidFrag.treeLoad_nonneg I (U := w.rem), (hitem w hw').2.2]
    have hstar : starLoad I (y :: z :: zs) =
        y.wf + z.wf + (zs.map (·.wf)).sum + (zs.length : ℝ) * m.uf := by
      simp [starLoad, m, add_assoc]
    rw [hstar] at hgt; simp only [List.map_cons, List.sum_cons]; linarith

/-- Next-Fit packing of leftover child items into star bins under `starLoad ≤ 1`. -/
noncomputable def nextFitAux {V : Type*} (I : TreeCoverInstance V)
    (cur : List (ChildItem V)) :
    List (ChildItem V) → List (List (ChildItem V)) × List (ChildItem V)
  | [] => ([], cur)
  | y :: ys => by
    classical
    exact if starLoad I (y :: cur) ≤ 1 then nextFitAux I (y :: cur) ys
      else let res := nextFitAux I [y] ys; (cur :: res.1, res.2)

lemma nextFitAux_flatten_perm {V : Type*} (I : TreeCoverInstance V)
    (cur rem : List (ChildItem V)) :
    ((nextFitAux I cur rem).2 :: (nextFitAux I cur rem).1).flatten.Perm (cur ++ rem) := by
  classical
  induction rem generalizing cur with | nil => simp [nextFitAux] | cons y ys ih =>
    dsimp [nextFitAux]; split_ifs
    · exact (ih (y :: cur)).trans List.perm_middle.symm
    · have h1 : (cur :: (nextFitAux I [y] ys).2 :: (nextFitAux I [y] ys).1).flatten.Perm
          ((nextFitAux I [y] ys).2 :: cur :: (nextFitAux I [y] ys).1).flatten := by
        simp only [List.flatten_cons]
        simpa [List.append_assoc] using (List.Perm.append_right ((nextFitAux I [y] ys).1.flatten)
          (List.perm_append_comm (l₁ := cur) (l₂ := (nextFitAux I [y] ys).2)))
      exact h1.symm.trans (List.Perm.append_left cur (ih [y]))

lemma nextFitAux_props {V : Type*} (I : TreeCoverInstance V) (v : V)
    (cur rem : List (ChildItem V)) (hcur : cur ≠ []) (hstar : starLoad I cur ≤ 1)
    (hitem : ∀ z ∈ cur ++ rem, ItemWF I v z ∧ z.wf ≤ 1)
    (hdesc : ∀ z ∈ cur, ∀ y ∈ rem, y.wf ≤ z.wf)
    (hpair : rem.Pairwise fun a b ↦ b.wf ≤ a.wf) :
    let res := nextFitAux I cur rem
    res.2 ≠ [] ∧ starLoad I res.2 ≤ 1 ∧
      ∀ B ∈ res.1, B ≠ [] ∧ starLoad I B ≤ 1 ∧ (1 / 2 : ℝ) < (B.map (·.wf)).sum := by
  classical
  induction rem generalizing cur with
  | nil => exact ⟨hcur, hstar, fun _ h ↦ by simp [nextFitAux] at h⟩
  | cons y ys ih =>
    rw [List.pairwise_cons] at hpair; dsimp [nextFitAux]; split_ifs with hfit
    · refine ih (y :: cur) (List.cons_ne_nil y cur) hfit
        (fun z hz ↦ hitem z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto))
        (fun z hz u hu ↦ ?_) hpair.2
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hpair.1 u hu
      · exact hdesc z hz' u (by simp [hu])
    · push Not at hfit
      have hhalf := nextFit_not_fit_half I v y cur hcur (fun z hz ↦ hdesc z hz y (by simp))
        (fun z hz ↦ (hitem z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto)).1)
        hfit
      have hy_star : starLoad I [y] ≤ 1 := by
        have hy := hitem y (by simp)
        have h3 : 0 ≤ y.uf := by rw [hy.1.1]; exact I.u_nonneg _
        dsimp [starLoad]; linarith [hy.1.2.2, hy.2]
      have ih2 := ih [y] (List.cons_ne_nil y []) hy_star
        (fun z hz ↦ hitem z (by simp only [List.mem_append, List.mem_cons,
          List.not_mem_nil] at hz ⊢; tauto))
        (fun z hz u hu ↦ by simp only [List.mem_singleton] at hz; subst hz; exact hpair.1 u hu)
        hpair.2
      exact ⟨ih2.1, ih2.2.1, fun B hB ↦ by
        rcases List.mem_cons.mp hB with rfl | hB'
        · exact ⟨hcur, hstar, hhalf⟩
        · exact ih2.2.2 B hB'⟩

private lemma hubEdges_nodup {V : Type*} (p : V) (L : List (TreeFrag V))
    (hV : ∀ U ∈ L, ValidFrag U) (hp : ∀ U ∈ L, p ∉ U.verts)
    (hD : (L.map TreeFrag.verts).Pairwise Disjoint) : (L.map fun U ↦ s(p, U.portal)).Nodup := by
  induction L with | nil => simp | cons U _ ih =>
    rw [List.map_cons, List.nodup_cons]; rw [List.map_cons, List.pairwise_cons] at hD
    refine ⟨fun hmem ↦ ?_, ih (fun W hW ↦ hV W (by simp [hW]))
      (fun W hW ↦ hp W (by simp [hW])) hD.2⟩
    obtain ⟨W, hW, heq⟩ := List.mem_map.mp hmem
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact Finset.disjoint_left.mp (hD.1 W.verts (List.mem_map.mpr ⟨W, hW, rfl⟩))
        (hV U (by simp)).1 (h ▸ (hV W (by simp [hW])).1)
    · exact hp U (by simp) (h ▸ (hV U (by simp)).1)

private lemma sum_edges_card_eq_verts {V : Type*} [Finite V] (L : List (TreeFrag V))
    (hV : ∀ U ∈ L, ValidFrag U) :
    (L.map fun U ↦ U.edges.card).sum + L.length = (L.map fun U ↦ U.verts.card).sum := by
  induction L with | nil => simp | cons U _ ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := (hV U (by simp)).card_edges_add_one
    have h2 := ih (fun W hW ↦ hV W (by simp [hW])); omega

/-- Attach fragment list `L` to base fragment `R₀` via portal edges from `R₀.portal`. -/
@[expose] def attachFrags {V : Type*} [DecidableEq V]
    (R₀ : TreeFrag V) (L : List (TreeFrag V)) (du dc : ℝ) : TreeFrag V where
  verts := R₀.verts ∪ listUnion (L.map TreeFrag.verts)
  edges := R₀.edges ∪ listUnion (L.map TreeFrag.edges) ∪
    (L.map fun U ↦ s(R₀.portal, U.portal)).toFinset
  portal := R₀.portal; d_u := du; d_c := dc

lemma attachFrags_props {V : Type*} [Finite V] [DecidableEq V]
    (I : TreeCoverInstance V) (R₀ : TreeFrag V) (L : List (TreeFrag V)) (du dc : ℝ)
    (hV₀ : ValidFrag R₀) (hV : ∀ U ∈ L, ValidFrag U)
    (hD₀ : ∀ U ∈ L, Disjoint R₀.verts U.verts)
    (hD : (L.map TreeFrag.verts).Pairwise Disjoint) :
    let A := attachFrags R₀ L du dc
    ValidFrag A ∧
      ∑ v ∈ A.verts, I.b v = (∑ v ∈ R₀.verts, I.b v) + (L.map fun U ↦ ∑ v ∈ U.verts, I.b v).sum ∧
      ∀ f : Sym2 V → ℝ, ∑ e ∈ A.edges, f e = (∑ e ∈ R₀.edges, f e) +
        (L.map fun U ↦ ∑ e ∈ U.edges, f e).sum + (L.map fun U ↦ f s(R₀.portal, U.portal)).sum := by
  let A := attachFrags R₀ L du dc; have hdisjE := pairwise_edges_disjoint_of_verts hV hD
  have hdisj_v₀ : Disjoint R₀.verts (listUnion (L.map TreeFrag.verts)) :=
    disjoint_listUnion_right fun s hs ↦ by
      obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hs; exact hD₀ U hU
  have hdisjE₀ : Disjoint R₀.edges (listUnion (L.map TreeFrag.edges)) := by
    rw [Finset.disjoint_left]; intro e he₀ heL
    obtain ⟨_, hE, heE⟩ := mem_listUnion.mp heL; obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hE
    induction e using Sym2.inductionOn with | _ x _ =>
      exact Finset.disjoint_left.mp (hD₀ U hU)
        ((hV₀.2.1 _ he₀).2 x (by simp)) (((hV U hU).2.1 _ heE).2 x (by simp))
  have hp_not : ∀ U ∈ L, R₀.portal ∉ U.verts := fun U hU ↦
    Finset.disjoint_left.mp (hD₀ U hU) hV₀.1
  have hEnodup := hubEdges_nodup R₀.portal L hV hp_not hD
  have hdisjE_hub : Disjoint (R₀.edges ∪ listUnion (L.map TreeFrag.edges))
      (L.map fun U ↦ s(R₀.portal, U.portal)).toFinset := by
    rw [Finset.disjoint_left]; intro e he₁ he₂
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he₂)
    rcases Finset.mem_union.mp he₁ with he₀ | heL
    · exact Finset.disjoint_left.mp (hD₀ U hU) ((hV₀.2.1 _ he₀).2 U.portal (by simp)) (hV U hU).1
    · obtain ⟨_, hE, heE⟩ := mem_listUnion.mp heL; obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hE
      exact hp_not W hW (((hV W hW).2.1 _ heE).2 R₀.portal (by simp))
  have hEprop : ∀ e ∈ A.edges, ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ A.verts := by
    intro e he; simp only [A, attachFrags, Finset.mem_union, List.mem_toFinset, List.mem_map,
      mem_listUnion] at he
    rcases he with (he₀ | ⟨_, ⟨U, hU, rfl⟩, heU⟩) | ⟨U, hU, rfl⟩
    · exact ⟨(hV₀.2.1 e he₀).1, fun x hx ↦ Finset.mem_union_left _ ((hV₀.2.1 e he₀).2 x hx)⟩
    · exact ⟨((hV U hU).2.1 e heU).1, fun x hx ↦ Finset.mem_union_right _ (mem_listUnion.mpr
        ⟨U.verts, List.mem_map.mpr ⟨U, hU, rfl⟩, ((hV U hU).2.1 e heU).2 x hx⟩)⟩
    · refine ⟨fun hd ↦ hp_not U hU ((Sym2.mk_isDiag_iff.mp hd) ▸ (hV U hU).1), fun x hx ↦ ?_⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact Finset.mem_union_left _ hV₀.1
      · exact Finset.mem_union_right _
          (mem_listUnion.mpr ⟨U.verts, List.mem_map.mpr ⟨U, hU, rfl⟩, (hV U hU).1⟩)
  have hp_mem : A.portal ∈ A.verts := Finset.mem_union_left _ hV₀.1
  let HA := (SimpleGraph.fromEdgeSet (A.edges : Set (Sym2 V))).induce (A.verts : Set V)
  let hHom : ∀ {S : Finset V} {E : Finset (Sym2 V)}, S ⊆ A.verts → E ⊆ A.edges →
      ((SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).induce (S : Set V)) →g HA :=
    fun hS hE ↦ ⟨fun a ↦ ⟨a.1, hS a.2⟩, fun {a b} hadj ↦ by
      rw [SimpleGraph.induce_adj, SimpleGraph.fromEdgeSet_adj] at hadj ⊢
      exact ⟨hE hadj.1, hadj.2⟩⟩
  have hConn : HA.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨A.portal, hp_mem⟩, fun ⟨w, hw⟩ ↦ ?_⟩
    rcases Finset.mem_union.mp hw with hw₀ | hwL
    · exact (hV₀.2.2.connected ⟨R₀.portal, hV₀.1⟩ ⟨w, hw₀⟩).map
        (hHom Finset.subset_union_left fun _ h ↦
          Finset.mem_union_left _ (Finset.mem_union_left _ h))
    · obtain ⟨_, hS, hwS⟩ := mem_listUnion.mp hwL; obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hS
      have hsubV : U.verts ⊆ A.verts := fun a ha ↦ Finset.mem_union_right _
        (mem_listUnion.mpr ⟨U.verts, List.mem_map.mpr ⟨U, hU, rfl⟩, ha⟩)
      have hadj : HA.Adj ⟨A.portal, hp_mem⟩ ⟨U.portal, hsubV (hV U hU).1⟩ := by
        rw [SimpleGraph.induce_adj, SimpleGraph.fromEdgeSet_adj]
        exact ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨U, hU, rfl⟩)),
          fun h ↦ hp_not U hU ((show R₀.portal = U.portal from h) ▸ (hV U hU).1)⟩
      exact hadj.reachable.trans (((hV U hU).2.2.connected ⟨U.portal, (hV U hU).1⟩ ⟨w, hwS⟩).map
        (hHom hsubV fun _ h ↦ Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_listUnion.mpr ⟨U.edges, List.mem_map.mpr ⟨U, hU, rfl⟩, h⟩))))
  have hVcard : A.verts.card = R₀.verts.card + (L.map fun U ↦ U.verts.card).sum := by
    dsimp [A, attachFrags]
    rw [Finset.card_union_of_disjoint hdisj_v₀, card_listUnion_of_pairwise hD, List.map_map]; rfl
  have hEcard : A.edges.card = R₀.edges.card + (L.map fun U ↦ U.edges.card).sum + L.length := by
    dsimp [A, attachFrags]
    rw [Finset.card_union_of_disjoint hdisjE_hub, Finset.card_union_of_disjoint hdisjE₀,
      card_listUnion_of_pairwise hdisjE, List.toFinset_card_of_nodup hEnodup,
      List.length_map, List.map_map]; rfl
  have h0_card := hV₀.card_edges_add_one; have hL_card := sum_edges_card_eq_verts L hV
  refine ⟨⟨hp_mem, hEprop, isTree_fromEdgeSet_induce_of_connected hEprop hConn
      (by rw [hEcard, hVcard]; omega)⟩, ?_, fun f ↦ ?_⟩
  · dsimp [A, attachFrags]
    rw [Finset.sum_union hdisj_v₀, sum_listUnion_of_pairwise hD, List.map_map]; rfl
  · dsimp [A, attachFrags]
    rw [Finset.sum_union hdisjE_hub, Finset.sum_union hdisjE₀,
      sum_listUnion_of_pairwise hdisjE, List.sum_toFinset _ hEnodup, List.map_map, List.map_map]
    rfl

/-- Trivial singleton tree fragment on `{v}` with portal `v`. -/
@[expose] def singletonFrag {V : Type*} (v : V) : TreeFrag V :=
  { verts := {v}, edges := ∅, portal := v, d_u := 0, d_c := 0 }

lemma validFrag_singletonFrag {V : Type*} [Finite V] (v : V) :
    ValidFrag (singletonFrag v) := by
  refine ⟨Finset.mem_singleton_self v, fun e he ↦ by simp [singletonFrag] at he, ?_⟩
  refine isTree_fromEdgeSet_induce_of_connected (fun e he ↦ by simp [singletonFrag] at he) ?_
    (by simp [singletonFrag])
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨v, Finset.mem_singleton_self v⟩, fun ⟨w, hw⟩ ↦ ?_⟩
  simp only [singletonFrag, Finset.mem_coe, Finset.mem_singleton] at hw
  subst hw; exact SimpleGraph.Reachable.rfl

/-- Tree fragment obtained by absorbing prefix items `P` onto singleton vertex `v`. -/
@[expose] noncomputable def mkAbsorbFrag {V : Type*} [DecidableEq V]
    (v : V) (P : List (ChildItem V)) : TreeFrag V :=
  attachFrags (singletonFrag v) (P.map (·.rem)) 0 0

lemma mkAbsorbFrag_portal {V : Type*} [DecidableEq V] (v : V) (P : List (ChildItem V)) :
    (mkAbsorbFrag v P).portal = v :=
  rfl

lemma mkAbsorbFrag_d_u {V : Type*} [DecidableEq V] (v : V) (P : List (ChildItem V)) :
    (mkAbsorbFrag v P).d_u = 0 :=
  rfl

lemma mkAbsorbFrag_d_c {V : Type*} [DecidableEq V] (v : V) (P : List (ChildItem V)) :
    (mkAbsorbFrag v P).d_c = 0 :=
  rfl

lemma mkAbsorbFrag_verts_eq {V : Type*} [DecidableEq V] (v : V) (P : List (ChildItem V)) :
    (mkAbsorbFrag v P).verts = insert v (listUnion (P.map fun x ↦ x.rem.verts)) := by
  simp [mkAbsorbFrag, attachFrags, singletonFrag, List.map_map, Function.comp_def]

lemma mkAbsorbFrag_props {V : Type*} [Finite V] [DecidableEq V]
    (I : TreeCoverInstance V) (v : V) (P : List (ChildItem V))
    (hV : ∀ x ∈ P, ValidFrag x.rem) (hv : ∀ x ∈ P, v ∉ x.rem.verts)
    (hD : (P.map fun x ↦ x.rem.verts).Pairwise Disjoint) (hitem : ∀ x ∈ P, ItemWF I v x) :
    ValidFrag (mkAbsorbFrag v P) ∧
      treeLoad I (mkAbsorbFrag v P).verts (mkAbsorbFrag v P).edges =
        I.b v + (P.map (·.wf)).sum ∧
      ∑ e ∈ (mkAbsorbFrag v P).edges, I.c e =
        (P.map fun x ↦ ∑ e ∈ x.rem.edges, I.c e).sum + (P.map (·.cf)).sum := by
  have hP := attachFrags_props I (singletonFrag v) (P.map (·.rem)) 0 0 (validFrag_singletonFrag v)
    (fun U hU ↦ by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hU; exact hV x hx)
    (fun U hU ↦ by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hU; simpa [singletonFrag] using hv x hx)
    (by simpa only [List.map_map, Function.comp_def] using hD)
  refine ⟨hP.1, ?_, ?_⟩
  · dsimp [mkAbsorbFrag]; rw [treeLoad_def, hP.2.1, hP.2.2 I.u]
    simp only [singletonFrag, Finset.sum_singleton, Finset.sum_empty, zero_add, List.map_map,
      Function.comp_def]
    have h1 : (P.map fun x ↦ ∑ v ∈ x.rem.verts, I.b v).sum +
        (P.map fun x ↦ ∑ e ∈ x.rem.edges, I.u e).sum + (P.map fun x ↦ I.u s(v, x.rem.portal)).sum =
        (P.map (·.wf)).sum := by
      rw [← list_sum_map_add, ← list_sum_map_add]; congr 1
      exact List.map_congr_left fun x hx ↦ by rw [(hitem x hx).2.2, treeLoad_def, (hitem x hx).1]
    linarith
  · dsimp [mkAbsorbFrag]; rw [hP.2.2 I.c]
    simp only [singletonFrag, Finset.sum_empty, zero_add, List.map_map, Function.comp_def]
    congr 2; exact List.map_congr_left fun x hx ↦ (hitem x hx).2.1.symm

/-- Tree fragment obtained by merging a star bin `x :: xs` through its minimum portal. -/
@[expose] noncomputable def mkStarFrag {V : Type*} [DecidableEq V]
    (x : ChildItem V) (xs : List (ChildItem V)) : TreeFrag V :=
  let mr := extractMinPortal x xs
  attachFrags mr.1.rem (mr.2.map (·.rem)) mr.1.uf mr.1.cf

lemma mkStarFrag_verts_eq {V : Type*} [DecidableEq V]
    (x : ChildItem V) (xs : List (ChildItem V)) :
    (mkStarFrag x xs).verts = listUnion ((x :: xs).map fun z ↦ z.rem.verts) := by
  have h1 : (mkStarFrag x xs).verts = listUnion
      (((extractMinPortal x xs).1 :: (extractMinPortal x xs).2).map fun z ↦ z.rem.verts) := by
    simp [mkStarFrag, attachFrags, listUnion, List.map_map, Function.comp_def]
  exact h1.trans (listUnion_perm ((extractMinPortal_perm x xs).map _))

lemma mkStarFrag_props {V : Type*} [Finite V] [DecidableEq V]
    (I : TreeCoverInstance V) (v : V) (x : ChildItem V) (xs : List (ChildItem V))
    (hV : ∀ z ∈ x :: xs, ValidFrag z.rem)
    (hD : ((x :: xs).map fun z ↦ z.rem.verts).Pairwise Disjoint)
    (hitem : ∀ z ∈ x :: xs, ItemWF I v z) :
    let U := mkStarFrag x xs
    ValidFrag U ∧ U.d_u = I.u s(v, U.portal) ∧ U.d_c = I.c s(v, U.portal) ∧
      (∀ z ∈ x :: xs, U.d_u ≤ z.uf ∧ U.d_c ≤ z.cf) ∧
      treeLoad I U.verts U.edges ≤ starLoad I (x :: xs) ∧
      treeLoad I U.verts U.edges + U.d_u ≤ ((x :: xs).map (·.wf)).sum + (xs.length : ℝ) * U.d_u ∧
      ∑ e ∈ U.edges, I.c e ≤
        ((x :: xs).map fun z ↦ (∑ e ∈ z.rem.edges, I.c e) + 2 * z.cf).sum - 2 * U.d_c := by
  let mr := extractMinPortal x xs; let m := mr.1; let rest := mr.2
  have hperm : (m :: rest).Perm (x :: xs) := extractMinPortal_perm x xs
  have hVm : ∀ z ∈ m :: rest, ValidFrag z.rem := fun z hz ↦ hV z (hperm.subset hz)
  have hDm := pairwise_disjoint_perm (hperm.symm.map fun z ↦ z.rem.verts) hD
  rw [List.map_cons, List.pairwise_cons] at hDm
  have hP := attachFrags_props I m.rem (rest.map (·.rem)) m.uf m.cf (hVm m (by simp))
    (fun U hU ↦ by obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hU; exact hVm z (by simp [hz]))
    (fun U hU ↦ by obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hU
                   exact hDm.1 z.rem.verts (List.mem_map.mpr ⟨z, hz, rfl⟩))
    (by simpa only [List.map_map, Function.comp_def] using hDm.2)
  have hmin := extractMinPortal_le I v x xs hitem
  have hm_mem : m ∈ x :: xs := hperm.subset (by simp)
  have htri_u : (rest.map fun z ↦ I.u s(m.rem.portal, z.rem.portal)).sum ≤
      (rest.length : ℝ) * m.uf + (rest.map (·.uf)).sum := by
    have h1 := list_sum_map_le rest (fun z ↦ I.u s(m.rem.portal, z.rem.portal))
      (fun z ↦ m.uf + z.uf) fun z hz ↦ by
        rw [(hitem m hm_mem).1, (hitem z (hperm.subset (by simp [hz]))).1, Sym2.eq_swap (a := v)]
        exact I.u_metric.tri m.rem.portal v z.rem.portal
    rwa [list_sum_map_add, list_sum_map_const] at h1
  have hlen : rest.length = xs.length := extractMinPortal_length x xs
  have hle_ext : treeLoad I (mkStarFrag x xs).verts (mkStarFrag x xs).edges +
      (mkStarFrag x xs).d_u ≤
      ((x :: xs).map (·.wf)).sum + (xs.length : ℝ) * (mkStarFrag x xs).d_u := by
    have hwf_s : ((m :: rest).map fun z ↦ treeLoad I z.rem.verts z.rem.edges).sum + m.uf +
        (rest.map (·.uf)).sum = ((x :: xs).map (·.wf)).sum := by
      rw [← (hperm.map (·.wf)).sum_eq]
      have h1 : (m :: rest).map (fun z ↦ treeLoad I z.rem.verts z.rem.edges + z.uf) =
          (m :: rest).map (·.wf) :=
        List.map_congr_left fun z hz ↦ (hitem z (hperm.subset hz)).2.2.symm
      rw [← h1, list_sum_map_add]; simp only [List.map_cons, List.sum_cons]; ring
    change treeLoad I _ _ + m.uf ≤ _ + (xs.length : ℝ) * m.uf
    dsimp [mkStarFrag]; rw [treeLoad_def, hP.2.1, hP.2.2 I.u, ← hlen]
    simp only [List.map_map, Function.comp_def, List.map_cons, List.sum_cons,
      treeLoad_def] at hwf_s ⊢
    rw [list_sum_map_add] at hwf_s; linarith
  have hstar_le : treeLoad I (mkStarFrag x xs).verts (mkStarFrag x xs).edges ≤
      starLoad I (x :: xs) := by
    have hdu_m : (mkStarFrag x xs).d_u = m.uf := rfl
    cases xs with
    | nil =>
      have hm_eq : m = x := List.singleton_perm_singleton.mp
        ((List.length_eq_zero_iff.mp hlen) ▸ hperm)
      simp only [List.map_cons, List.map_nil, List.sum_nil, List.sum_cons, List.length_nil,
        Nat.cast_zero, zero_mul, add_zero, hdu_m, hm_eq] at hle_ext
      dsimp [starLoad]; linarith [(hitem x (by simp)).2.2,
        show 0 ≤ x.uf by rw [(hitem x (by simp)).1]; exact I.u_nonneg _]
    | cons y ys =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        hdu_m] at hle_ext
      dsimp [starLoad]; change _ ≤ _ + (ys.length : ℝ) * m.uf
      simp only [List.map_cons, List.sum_cons]; linarith
  have hcost : ∑ e ∈ (mkStarFrag x xs).edges, I.c e ≤
      ((x :: xs).map fun z ↦ (∑ e ∈ z.rem.edges, I.c e) + 2 * z.cf).sum -
        2 * (mkStarFrag x xs).d_c := by
    change _ ≤ _ - 2 * m.cf; dsimp [mkStarFrag]
    rw [hP.2.2 I.c, ← (hperm.map fun z ↦ (∑ e ∈ z.rem.edges, I.c e) + 2 * z.cf).sum_eq]
    simp only [List.map_map, Function.comp_def, List.map_cons, List.sum_cons, list_sum_map_add]
    have htri_c := list_sum_map_le rest (fun z ↦ I.c s(m.rem.portal, z.rem.portal))
      (fun z ↦ 2 * z.cf) fun z hz ↦ by
        have htri := I.c_metric.tri m.rem.portal v z.rem.portal
        have hmz : m.cf ≤ z.cf := (hmin z (hperm.subset (by simp [hz]))).2
        rw [(hitem m hm_mem).2.1, (hitem z (hperm.subset (by simp [hz]))).2.1,
          Sym2.eq_swap (a := v)] at hmz
        rw [(hitem z (hperm.subset (by simp [hz]))).2.1]; linarith
    linarith
  exact ⟨hP.1, (hitem m hm_mem).1, (hitem m hm_mem).2.1, hmin, hstar_le, hle_ext, hcost⟩

end PortalStepHelpers


end Papers.arxiv_2404_10638

end
