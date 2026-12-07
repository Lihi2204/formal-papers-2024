module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.DiagramQuotients
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Syntactic Removal of Hanging Double Edges (`lem:syntactic-removal`)

Formalizes Appendix A.1 (`app-omitted-proofs.tex:43-58`) of Jones and Pesenti,
*"Fourier Analysis of Iterative Algorithms"* (`arXiv:2404.07881v2`), proving the exact algebraic
identity for removing a hanging unlabeled double edge in both vector and scalar diagrams.
-/

public section

noncomputable section

open Finset Set
open scoped BigOperators

namespace Papers.arxiv_2404_07881

/-! ### Section 1: Hanging Double Edge Removal (`lem:syntactic-removal`) -/

/-- Canonical bijection deleting a single nonzero vertex `w` from `Fin (m + 1)` while preserving
the root `0`. -/
def deleteNonZeroEquiv {m : ℕ} (w : Fin (m + 1)) (hw : w ≠ 0) :
    { v : Fin (m + 1) // v ≠ w } ≃ Fin m := by
  have hm : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    exact hw (Fin.eq_zero w)
  have hcard : Fintype.card { v : Fin (m + 1) // v ≠ w } = m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    omega
  let e₀ : { v : Fin (m + 1) // v ≠ w } ≃ Fin m := Fintype.equivFinOfCardEq hcard
  exact e₀.trans (Equiv.swap (e₀ ⟨0, hw.symm⟩) ⟨0, hm⟩)

theorem deleteNonZeroEquiv_zero {m : ℕ} (w : Fin (m + 1)) (hw : w ≠ 0) :
    (deleteNonZeroEquiv w hw ⟨0, hw.symm⟩).val = 0 := by
  dsimp only [deleteNonZeroEquiv]
  simp

namespace VectorDiagram

/-- Predicate that a vector diagram $\alpha$ has a hanging unlabeled double edge between `u` and a
non-root leaf vertex `w` (`app-omitted-proofs.tex`, Lemma `lem:syntactic-removal`). If `u ≠ 0`, we
also require `u` to remain incident to some other edge so that removing `w` leaves a valid diagram
with no isolated non-root vertices. -/
@[expose] def HasHangingDoubleEdge (α : VectorDiagram) (u w : Fin (α.numNonRoot + 1)) : Prop :=
  w ≠ 0 ∧ u ≠ w ∧
  α.edges1.count s(u, w) = 2 ∧
  (∀ e ∈ α.edges1, w ∈ e → e = s(u, w)) ∧
  (∀ e ∈ α.edges2, w ∉ e) ∧
  (u ≠ 0 → ∃ e ∈ α.allEdges, u ∈ e ∧ e ≠ s(u, w))

/-- Diagram $\alpha_2$ obtained by replacing the hanging unlabeled double edge `s(u, w)` with a
single 2-labeled edge (`lem:syntactic-removal`). -/
abbrev replaceHangingDoubleEdge (α : VectorDiagram) (u w : Fin (α.numNonRoot + 1))
    (_h : α.HasHangingDoubleEdge u w) : VectorDiagram where
  numNonRoot := α.numNonRoot
  edges1 := (α.edges1.erase s(u, w)).erase s(u, w)
  edges2 := s(u, w) ::ₘ α.edges2
  no_isolated_nonroot := by
    intro v hv
    by_cases hvw : v = w
    · refine ⟨s(u, w), Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)), ?_⟩
      rw [hvw]; exact Sym2.mem_mk_right u w
    · obtain ⟨e, he, hmem⟩ := α.no_isolated_nonroot v hv
      by_cases heq : e = s(u, w)
      · refine ⟨s(u, w), Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)), ?_⟩
        rwa [← heq]
      · refine ⟨e, ?_, hmem⟩
        rcases Multiset.mem_add.mp he with h1 | h2
        · refine Multiset.mem_add.mpr (Or.inl ?_)
          have h1' : e ∈ α.edges1.erase s(u, w) := (Multiset.mem_erase_of_ne heq).mpr h1
          exact (Multiset.mem_erase_of_ne heq).mpr h1'
        · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h2))

private lemma edges1_eq_cons_cons_of_hanging (α : VectorDiagram)
    {u w : Fin (α.numNonRoot + 1)} (h : α.HasHangingDoubleEdge u w) :
    α.edges1 = s(u, w) ::ₘ s(u, w) ::ₘ ((α.edges1.erase s(u, w)).erase s(u, w)) := by
  have hmem1 : s(u, w) ∈ α.edges1 := Multiset.count_pos.mp (by rw [h.2.2.1]; omega)
  have hmem2 : s(u, w) ∈ α.edges1.erase s(u, w) := by
    rw [← Multiset.count_pos, Multiset.count_erase_self, h.2.2.1]
    omega
  rw [Multiset.cons_erase hmem2, Multiset.cons_erase hmem1]

/-- Diagram $\alpha_0$ obtained by removing both the hanging double edge `s(u, w)` and the hanging
vertex `w` (`lem:syntactic-removal`). -/
abbrev removeHangingDoubleEdge (α : VectorDiagram) (u w : Fin (α.numNonRoot + 1))
    (h : α.HasHangingDoubleEdge u w) : VectorDiagram :=
  have hpos : 0 < α.numNonRoot := by
    by_contra h0
    have hm0 : α.numNonRoot = 0 := by omega
    have hw0 : w = 0 := by ext; omega
    exact h.1 hw0
  let eDel : { v : Fin (α.numNonRoot + 1) // v ≠ w } ≃ Fin ((α.numNonRoot - 1) + 1) :=
    (deleteNonZeroEquiv w h.1).trans (finCongr (by omega))
  let mapV : Fin (α.numNonRoot + 1) → Fin ((α.numNonRoot - 1) + 1) :=
    fun v ↦ if hv : v = w then 0 else eDel ⟨v, hv⟩
  let rem1 := (α.edges1.erase s(u, w)).erase s(u, w)
  { numNonRoot := α.numNonRoot - 1
    edges1 := rem1.map (Sym2.map mapV)
    edges2 := α.edges2.map (Sym2.map mapV)
    no_isolated_nonroot := by
      intro x hx
      obtain ⟨⟨v, hvw⟩, hvx⟩ := eDel.surjective x
      have hv0 : v ≠ 0 := by
        intro h0; subst h0
        have hdel0 : (deleteNonZeroEquiv w h.1 ⟨0, h.1.symm⟩).val = 0 :=
          deleteNonZeroEquiv_zero w h.1
        have hx0 : x = 0 := by
          ext; rw [← hvx]; exact hdel0
        exact hx hx0
      have hmapv : mapV v = x := by
        dsimp only [mapV]; rw [dite_eq_right hvw, hvx]
      have hex : ∃ e ∈ α.allEdges, v ∈ e ∧ e ≠ s(u, w) := by
        by_cases hvu : v = u
        · subst hvu; exact h.2.2.2.2.2 hv0
        · obtain ⟨e, he, hmem⟩ := α.no_isolated_nonroot v hv0
          refine ⟨e, he, hmem, ?_⟩
          intro heq; subst heq
          rcases Sym2.mem_iff.mp hmem with rfl | rfl
          · exact hvu rfl
          · exact hvw rfl
      obtain ⟨e, he, hmem, hne⟩ := hex
      refine ⟨e.map mapV, ?_, Sym2.mem_map.mpr ⟨v, hmem, hmapv⟩⟩
      rcases Multiset.mem_add.mp he with h1 | h2
      · refine Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ ?_))
        exact (Multiset.mem_erase_of_ne hne).mpr ((Multiset.mem_erase_of_ne hne).mpr h1)
      · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h2)) }

theorem removeHangingDoubleEdge_numNonRoot_eq (α : VectorDiagram) (u w : Fin (α.numNonRoot + 1))
    (h : α.HasHangingDoubleEdge u w) :
    (α.removeHangingDoubleEdge u w h).numNonRoot = α.numNonRoot - 1 := rfl

theorem removeHangingDoubleEdge_edges1 (α : VectorDiagram) (u w : Fin (α.numNonRoot + 1))
    (h : α.HasHangingDoubleEdge u w) :
    (α.removeHangingDoubleEdge u w h).edges1 =
      have hpos : 0 < α.numNonRoot := by
        by_contra h0
        have hw0 : w = 0 := by ext; omega
        exact h.1 hw0
      let eDel : { v : Fin (α.numNonRoot + 1) // v ≠ w } ≃ Fin ((α.numNonRoot - 1) + 1) :=
        (deleteNonZeroEquiv w h.1).trans (finCongr (by omega))
      let mapV : Fin (α.numNonRoot + 1) → Fin ((α.numNonRoot - 1) + 1) :=
        fun v ↦ if hv : v = w then 0 else eDel ⟨v, hv⟩
      ((α.edges1.erase s(u, w)).erase s(u, w)).map (Sym2.map mapV) := rfl

theorem removeHangingDoubleEdge_edges2 (α : VectorDiagram) (u w : Fin (α.numNonRoot + 1))
    (h : α.HasHangingDoubleEdge u w) :
    (α.removeHangingDoubleEdge u w h).edges2 =
      have hpos : 0 < α.numNonRoot := by
        by_contra h0
        have hw0 : w = 0 := by ext; omega
        exact h.1 hw0
      let eDel : { v : Fin (α.numNonRoot + 1) // v ≠ w } ≃ Fin ((α.numNonRoot - 1) + 1) :=
        (deleteNonZeroEquiv w h.1).trans (finCongr (by omega))
      let mapV : Fin (α.numNonRoot + 1) → Fin ((α.numNonRoot - 1) + 1) :=
        fun v ↦ if hv : v = w then 0 else eDel ⟨v, hv⟩
      α.edges2.map (Sym2.map mapV) := rfl

theorem replaceHangingDoubleEdge_edgeWeight (α : VectorDiagram) {u w : Fin (α.numNonRoot + 1)}
    (h : α.HasHangingDoubleEdge u w) :
    (α.replaceHangingDoubleEdge u w h).edgeWeight = α.edgeWeight := by
  have h1 := edges1_eq_cons_cons_of_hanging α h
  dsimp only [edgeWeight_eq, replaceHangingDoubleEdge]
  conv_rhs => rw [h1]
  simp only [Multiset.card_cons]
  omega

theorem removeHangingDoubleEdge_numNonRoot (α : VectorDiagram) {u w : Fin (α.numNonRoot + 1)}
    (h : α.HasHangingDoubleEdge u w) :
    (α.removeHangingDoubleEdge u w h).numNonRoot + 1 = α.numNonRoot := by
  have hpos : 0 < α.numNonRoot := by
    by_contra h0
    have : w = 0 := by ext; omega
    exact h.1 this
  dsimp only [removeHangingDoubleEdge]
  omega

theorem removeHangingDoubleEdge_edgeWeight (α : VectorDiagram) {u w : Fin (α.numNonRoot + 1)}
    (h : α.HasHangingDoubleEdge u w) :
    (α.removeHangingDoubleEdge u w h).edgeWeight + 2 = α.edgeWeight := by
  have h1 := edges1_eq_cons_cons_of_hanging α h
  dsimp only [edgeWeight_eq, removeHangingDoubleEdge]
  conv_rhs => rw [h1]
  simp only [Multiset.card_map, Multiset.card_cons]
  omega

theorem replaceHangingDoubleEdge_isolatedSet_card_lt (α : VectorDiagram)
    {u w : Fin (α.numNonRoot + 1)} (h : α.HasHangingDoubleEdge u w) :
    (α.replaceHangingDoubleEdge u w h).isolatedSet.card < α.isolatedSet.card := by
  have h1 := edges1_eq_cons_cons_of_hanging α h
  have hnot_rem1 : s(u, w) ∉ (α.edges1.erase s(u, w)).erase s(u, w) := by
    rw [← Multiset.count_eq_zero, Multiset.count_erase_self, Multiset.count_erase_self, h.2.2.1]
  have hnot_e2 : s(u, w) ∉ α.edges2 := fun hm ↦ h.2.2.2.2.1 _ hm (Sym2.mem_mk_right u w)
  have hw_in : w ∈ α.isolatedSet := by
    simp only [isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨h.1, fun e he hmem ↦ ?_⟩
    rcases Multiset.mem_add.mp he with he1 | he2
    · have heq : e = s(u, w) := h.2.2.2.1 e he1 hmem
      subst heq
      right
      dsimp only [allEdges_eq]
      rw [Multiset.count_add, h.2.2.1]
      omega
    · exact absurd hmem (h.2.2.2.2.1 e he2)
  have hw_not : w ∉ (α.replaceHangingDoubleEdge u w h).isolatedSet := by
    simp only [isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_forall]
    intro _
    refine ⟨s(u, w), Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)),
      Sym2.mem_mk_right u w, ?_⟩
    push Not
    refine ⟨by rw [Sym2.mk_isDiag_iff]; exact h.2.1, ?_⟩
    dsimp only [allEdges_eq, replaceHangingDoubleEdge]
    rw [Multiset.count_add, Multiset.count_eq_zero.mpr hnot_rem1, Multiset.count_cons_self,
      Multiset.count_eq_zero.mpr hnot_e2]
    omega
  have hsub : (α.replaceHangingDoubleEdge u w h).isolatedSet ⊆ α.isolatedSet := by
    intro v hv
    simp only [isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    refine ⟨hv.1, fun e he hmem ↦ ?_⟩
    by_cases heq : e = s(u, w)
    · subst heq; right
      dsimp only [allEdges_eq]
      rw [Multiset.count_add, h.2.2.1]; omega
    · have he' : e ∈ (α.replaceHangingDoubleEdge u w h).allEdges := by
        rcases Multiset.mem_add.mp he with he1 | he2
        · refine Multiset.mem_add.mpr (Or.inl ?_)
          exact (Multiset.mem_erase_of_ne heq).mpr ((Multiset.mem_erase_of_ne heq).mpr he1)
        · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem he2))
      rcases hv.2 e he' hmem with hd | hcnt
      · exact Or.inl hd
      · right
        dsimp only [allEdges_eq, replaceHangingDoubleEdge] at hcnt ⊢
        rw [Multiset.count_add, Multiset.count_erase_of_ne heq, Multiset.count_erase_of_ne heq,
          Multiset.count_cons_of_ne heq] at hcnt
        rw [Multiset.count_add]
        exact hcnt
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦
    hw_not (heq ▸ hw_in)⟩)

theorem removeHangingDoubleEdge_isolatedSet_card (α : VectorDiagram)
    {u w : Fin (α.numNonRoot + 1)} (h : α.HasHangingDoubleEdge u w) :
    (α.removeHangingDoubleEdge u w h).isolatedSet.card + 1 = α.isolatedSet.card := by
  classical
  have hpos : 0 < α.numNonRoot := by
    by_contra h0
    have : w = 0 := by ext; omega
    exact h.1 this
  let eDel : { v : Fin (α.numNonRoot + 1) // v ≠ w } ≃ Fin ((α.numNonRoot - 1) + 1) :=
    (deleteNonZeroEquiv w h.1).trans (finCongr (by omega))
  let mapV : Fin (α.numNonRoot + 1) → Fin ((α.numNonRoot - 1) + 1) :=
    fun v ↦ if hv : v = w then 0 else eDel ⟨v, hv⟩
  let rem1 := (α.edges1.erase s(u, w)).erase s(u, w)
  have hrem_no_w : ∀ e ∈ rem1 + α.edges2, w ∉ e := by
    intro e he hmem
    rcases Multiset.mem_add.mp he with h1 | h2
    · have h1' : e ∈ α.edges1 := Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase h1)
      have heq : e = s(u, w) := h.2.2.2.1 e h1' hmem
      subst heq
      have hcnt : rem1.count s(u, w) = 0 := by
        dsimp only [rem1]
        rw [Multiset.count_erase_self, Multiset.count_erase_self, h.2.2.1]
      exact Multiset.count_eq_zero.mp hcnt h1
    · exact h.2.2.2.2.1 e h2 hmem
  have hmap_inj : ∀ e₁ ∈ rem1 + α.edges2, ∀ e₂ ∈ rem1 + α.edges2,
      e₁.map mapV = e₂.map mapV → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ heq
    induction e₁ using Sym2.ind with | _ a b =>
    induction e₂ using Sym2.ind with | _ c d =>
    have ha : a ≠ w := fun ha ↦ hrem_no_w _ he₁ (ha ▸ Sym2.mem_mk_left a b)
    have hb : b ≠ w := fun hb ↦ hrem_no_w _ he₁ (hb ▸ Sym2.mem_mk_right a b)
    have hc : c ≠ w := fun hc ↦ hrem_no_w _ he₂ (hc ▸ Sym2.mem_mk_left c d)
    have hd : d ≠ w := fun hd ↦ hrem_no_w _ he₂ (hd ▸ Sym2.mem_mk_right c d)
    simp only [Sym2.map_mk, mapV, dite_eq_right ha, dite_eq_right hb, dite_eq_right hc,
      dite_eq_right hd, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' : a = c := congrArg Subtype.val (eDel.injective h1)
      have h2' : b = d := congrArg Subtype.val (eDel.injective h2)
      rw [h1', h2']
    · have h1' : a = d := congrArg Subtype.val (eDel.injective h1)
      have h2' : b = c := congrArg Subtype.val (eDel.injective h2)
      rw [h1', h2', Sym2.eq_swap]
  have hcount_eq : ∀ e ∈ rem1 + α.edges2,
      ((α.removeHangingDoubleEdge u w h).allEdges).count (e.map mapV) =
        (rem1 + α.edges2).count e := by
    intro e he
    have hall : (α.removeHangingDoubleEdge u w h).allEdges =
        (rem1 + α.edges2).map (Sym2.map mapV) := by
      dsimp only [allEdges_eq, removeHangingDoubleEdge]
      rw [Multiset.map_add]
    rw [hall, Multiset.count_map]
    have hfilt : (rem1 + α.edges2).filter (fun e' ↦ e.map mapV = e'.map mapV) =
        (rem1 + α.edges2).filter (fun e' ↦ e = e') := by
      refine Multiset.filter_congr fun e' he' ↦ ?_
      exact ⟨fun hEq ↦ hmap_inj e he e' he' hEq, fun hEq ↦ hEq ▸ rfl⟩
    rw [hfilt, Multiset.count_eq_card_filter_eq]
  have hw_in : w ∈ α.isolatedSet := by
    simp only [isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨h.1, fun e he hmem ↦ ?_⟩
    rcases Multiset.mem_add.mp he with he1 | he2
    · have heq := h.2.2.2.1 e he1 hmem
      subst heq; right; dsimp only [allEdges_eq]; rw [Multiset.count_add, h.2.2.1]; omega
    · exact absurd hmem (h.2.2.2.2.1 e he2)
  have hbij : (α.removeHangingDoubleEdge u w h).isolatedSet.card =
      (α.isolatedSet.erase w).card := by
    refine Finset.card_bij (fun x _ ↦ (eDel.symm x).1) ?_ ?_ ?_
    · intro x hx
      simp only [isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine Finset.mem_erase.mpr ⟨(eDel.symm x).2, ?_⟩
      simp only [isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      have hv0 : (eDel.symm x).1 ≠ 0 := by
        intro h0
        have hdel0 : (eDel ⟨0, h.1.symm⟩).val = 0 := deleteNonZeroEquiv_zero w h.1
        have hs : eDel.symm x = ⟨0, h.1.symm⟩ := Subtype.ext h0
        have hx0 : x = 0 := by
          ext; rw [← eDel.apply_symm_apply x, hs]; exact hdel0
        exact hx.1 hx0
      refine ⟨hv0, fun e he hmem ↦ ?_⟩
      by_cases heq : e = s(u, w)
      · subst heq; right; dsimp only [allEdges_eq]; rw [Multiset.count_add, h.2.2.1]; omega
      · have he_rem : e ∈ rem1 + α.edges2 := by
          rcases Multiset.mem_add.mp he with h1 | h2
          · exact Multiset.mem_add.mpr (Or.inl
              ((Multiset.mem_erase_of_ne heq).mpr ((Multiset.mem_erase_of_ne heq).mpr h1)))
          · exact Multiset.mem_add.mpr (Or.inr h2)
        have hmap_x : mapV (eDel.symm x).1 = x := by
          dsimp only [mapV]; rw [dite_eq_right (eDel.symm x).2, eDel.apply_symm_apply]
        have he_img : e.map mapV ∈ (α.removeHangingDoubleEdge u w h).allEdges := by
          have hall : (α.removeHangingDoubleEdge u w h).allEdges =
              (rem1 + α.edges2).map (Sym2.map mapV) := by
            dsimp only [allEdges_eq, removeHangingDoubleEdge]; rw [Multiset.map_add]
          rw [hall]; exact Multiset.mem_map_of_mem _ he_rem
        rcases hx.2 (e.map mapV) he_img (Sym2.mem_map.mpr ⟨_, hmem, hmap_x⟩) with hd | hcnt
        · left
          induction e using Sym2.ind with | _ a b =>
          have ha : a ≠ w := fun ha ↦ hrem_no_w _ he_rem (ha ▸ Sym2.mem_mk_left a b)
          have hb : b ≠ w := fun hb ↦ hrem_no_w _ he_rem (hb ▸ Sym2.mem_mk_right a b)
          simp only [Sym2.map_mk, Sym2.mk_isDiag_iff, mapV, dite_eq_right ha,
            dite_eq_right hb] at hd ⊢
          exact congrArg Subtype.val (eDel.injective hd)
        · right
          rw [hcount_eq e he_rem] at hcnt
          dsimp only [allEdges_eq, rem1] at hcnt ⊢
          rw [Multiset.count_add, Multiset.count_erase_of_ne heq,
            Multiset.count_erase_of_ne heq] at hcnt
          rw [Multiset.count_add]
          exact hcnt
    · intro x₁ _ x₂ _ heq
      have hs : eDel.symm x₁ = eDel.symm x₂ := Subtype.ext heq
      exact eDel.symm.injective hs
    · intro v hv
      obtain ⟨hvw, hv_iso⟩ := Finset.mem_erase.mp hv
      simp only [isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hv_iso
      refine ⟨eDel ⟨v, hvw⟩, ?_, by simp⟩
      simp only [isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      have hx0 : eDel ⟨v, hvw⟩ ≠ 0 := by
        intro h0
        have hdel0 : eDel ⟨0, h.1.symm⟩ = 0 := by
          ext; exact deleteNonZeroEquiv_zero w h.1
        have := congrArg Subtype.val (eDel.injective (h0.trans hdel0.symm))
        exact hv_iso.1 this
      refine ⟨hx0, fun e' he' hmem' ↦ ?_⟩
      have hall : (α.removeHangingDoubleEdge u w h).allEdges =
          (rem1 + α.edges2).map (Sym2.map mapV) := by
        dsimp only [allEdges_eq, removeHangingDoubleEdge]; rw [Multiset.map_add]
      rw [hall] at he'
      obtain ⟨e, he_rem, rfl⟩ := Multiset.mem_map.mp he'
      have hv_mem : v ∈ e := by
        obtain ⟨a, hae, hmapa⟩ := Sym2.mem_map.mp hmem'
        have haw : a ≠ w := fun haw ↦ hrem_no_w e he_rem (haw ▸ hae)
        dsimp only [mapV] at hmapa
        rw [dite_eq_right haw] at hmapa
        have hav : a = v := congrArg Subtype.val (eDel.injective hmapa)
        rwa [← hav]
      have he_all : e ∈ α.allEdges := by
        rcases Multiset.mem_add.mp he_rem with h1 | h2
        · exact Multiset.mem_add.mpr (Or.inl
            (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase h1)))
        · exact Multiset.mem_add.mpr (Or.inr h2)
      have he_ne : e ≠ s(u, w) := fun heq ↦ by
        subst heq; exact hrem_no_w _ he_rem (Sym2.mem_mk_right u w)
      rcases hv_iso.2 e he_all hv_mem with hd | hcnt
      · left
        induction e using Sym2.ind with | _ a b =>
        simp only [Sym2.mk_isDiag_iff, Sym2.map_mk] at hd ⊢
        rw [hd]
      · right
        rw [hcount_eq e he_rem]
        dsimp only [allEdges_eq, rem1] at hcnt ⊢
        rw [Multiset.count_add, Multiset.count_erase_of_ne he_ne,
          Multiset.count_erase_of_ne he_ne]
        rw [Multiset.count_add] at hcnt
        exact hcnt
  rw [hbij, Finset.card_erase_add_one hw_in]

/-- **Syntactic removal of a hanging double edge** (`app-omitted-proofs.tex`,
Lemma `lem:syntactic-removal`):
$$Z_\alpha = Z_{\alpha_0} - \frac{|V(\alpha)| - 1}{n} Z_{\alpha_0} + Z_{\alpha_2}\,.$$ -/
theorem syntactic_removal (α : VectorDiagram) {u w : Fin (α.numNonRoot + 1)}
    (h : α.HasHangingDoubleEdge u w) {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) :
    α.evalVector A i =
      (α.removeHangingDoubleEdge u w h).evalVector A i -
        ((α.numNonRoot : ℝ) / (n : ℝ)) * (α.removeHangingDoubleEdge u w h).evalVector A i +
        (α.replaceHangingDoubleEdge u w h).evalVector A i := by
  classical
  have hpos : 0 < α.numNonRoot := by
    by_contra h0
    have : w = 0 := by ext; omega
    exact h.1 this
  have h1 := edges1_eq_cons_cons_of_hanging α h
  let rem1 := (α.edges1.erase s(u, w)).erase s(u, w)
  have hrem_no_w : ∀ e ∈ rem1 + α.edges2, w ∉ e := by
    intro e he hmem
    rcases Multiset.mem_add.mp he with h1' | h2'
    · have h1'' : e ∈ α.edges1 := Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase h1')
      have heq : e = s(u, w) := h.2.2.2.1 e h1'' hmem
      subst heq
      have hcnt : rem1.count s(u, w) = 0 := by
        dsimp only [rem1]
        rw [Multiset.count_erase_self, Multiset.count_erase_self, h.2.2.1]
      exact Multiset.count_eq_zero.mp hcnt h1'
    · exact h.2.2.2.2.1 e h2' hmem
  have hsplit : α.evalVector A i =
      (α.replaceHangingDoubleEdge u w h).evalVector A i +
      (n : ℝ)⁻¹ * ∑ φ ∈ Finset.univ.filter (fun φ : Fin (α.numNonRoot + 1) ↪ Fin n ↦ φ 0 = i),
        (rem1.map (fun e ↦ sym2Entry A (e.map φ))).prod *
        (α.edges2.map (fun e ↦ sym2Entry A (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod := by
    simp only [evalVector_eq]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    conv_lhs => rw [h1]
    simp only [Multiset.map_cons, Multiset.prod_cons]
    ring
  rw [hsplit]
  suffices htail :
      (n : ℝ)⁻¹ * ∑ φ ∈ Finset.univ.filter (fun φ : Fin (α.numNonRoot + 1) ↪ Fin n ↦ φ 0 = i),
        (rem1.map (fun e ↦ sym2Entry A (e.map φ))).prod *
        (α.edges2.map (fun e ↦ sym2Entry A (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod =
      (1 - (α.numNonRoot : ℝ) / (n : ℝ)) *
        (α.removeHangingDoubleEdge u w h).evalVector A i by
    rw [htail]; ring
  let eDel : { v : Fin (α.numNonRoot + 1) // v ≠ w } ≃ Fin ((α.numNonRoot - 1) + 1) :=
    (deleteNonZeroEquiv w h.1).trans (finCongr (by omega))
  let mapV : Fin (α.numNonRoot + 1) → Fin ((α.numNonRoot - 1) + 1) :=
    fun v ↦ if hv : v = w then 0 else eDel ⟨v, hv⟩
  let restrict : (Fin (α.numNonRoot + 1) ↪ Fin n) → (Fin ((α.numNonRoot - 1) + 1) ↪ Fin n) :=
    fun φ ↦ ⟨fun x ↦ φ (eDel.symm x).1, fun x₁ x₂ hx ↦
      eDel.symm.injective (Subtype.ext (φ.injective hx))⟩
  have hrestrict_zero : ∀ φ : Fin (α.numNonRoot + 1) ↪ Fin n, restrict φ 0 = φ 0 := by
    intro φ
    change φ (eDel.symm 0).1 = φ 0
    congr 1
    have hdel0 : eDel ⟨0, h.1.symm⟩ = 0 := by ext; exact deleteNonZeroEquiv_zero w h.1
    have := eDel.symm_apply_apply ⟨0, h.1.symm⟩
    rw [hdel0] at this
    exact congrArg Subtype.val this
  have hprod_eq : ∀ φ : Fin (α.numNonRoot + 1) ↪ Fin n,
      (rem1.map (fun e ↦ sym2Entry A (e.map φ))).prod *
        (α.edges2.map (fun e ↦ sym2Entry A (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod =
      ((α.removeHangingDoubleEdge u w h).edges1.map
          (fun e ↦ sym2Entry A (e.map (restrict φ)))).prod *
        ((α.removeHangingDoubleEdge u w h).edges2.map
          (fun e ↦ sym2Entry A (e.map (restrict φ)) ^ 2 - (n : ℝ)⁻¹)).prod := by
    intro φ
    dsimp only [removeHangingDoubleEdge]
    rw [Multiset.map_map, Multiset.map_map]
    have hcomp : ∀ e ∈ rem1 + α.edges2, (e.map mapV).map (restrict φ) = e.map φ := by
      intro e he
      induction e using Sym2.ind with | _ a b =>
      have ha : a ≠ w := fun ha ↦ hrem_no_w _ he (ha ▸ Sym2.mem_mk_left a b)
      have hb : b ≠ w := fun hb ↦ hrem_no_w _ he (hb ▸ Sym2.mem_mk_right a b)
      simp only [Sym2.map_mk, mapV, dite_eq_right ha, dite_eq_right hb]
      change s(φ (eDel.symm (eDel ⟨a, ha⟩)).1, φ (eDel.symm (eDel ⟨b, hb⟩)).1) = s(φ a, φ b)
      simp
    congr 1
    · congr 1
      refine Multiset.map_congr rfl fun e he ↦ ?_
      dsimp only [Function.comp_apply]
      rw [hcomp e (Multiset.mem_add.mpr (Or.inl he))]
    · congr 1
      refine Multiset.map_congr rfl fun e he ↦ ?_
      dsimp only [Function.comp_apply]
      rw [hcomp e (Multiset.mem_add.mpr (Or.inr he))]
  have hsum_eq :
      (∑ φ ∈ Finset.univ.filter (fun φ : Fin (α.numNonRoot + 1) ↪ Fin n ↦ φ 0 = i),
        (rem1.map (fun e ↦ sym2Entry A (e.map φ))).prod *
        (α.edges2.map (fun e ↦ sym2Entry A (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod) =
      ((n - α.numNonRoot : ℕ) : ℝ) * (α.removeHangingDoubleEdge u w h).evalVector A i := by
    simp only [evalVector_eq]
    rw [Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := restrict)
      (t := Finset.univ.filter (fun ψ : Fin ((α.numNonRoot - 1) + 1) ↪ Fin n ↦ ψ 0 = i))
      (fun φ hφ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hrestrict_zero]; exact (Finset.mem_filter.mp hφ).2⟩)]
    refine Finset.sum_congr rfl fun ψ hψ ↦ ?_
    have hψ0 : ψ 0 = i := (Finset.mem_filter.mp hψ).2
    have hconst : ∀ φ ∈ (Finset.univ.filter
          (fun φ : Fin (α.numNonRoot + 1) ↪ Fin n ↦ φ 0 = i)).filter (fun φ ↦ restrict φ = ψ),
        (rem1.map (fun e ↦ sym2Entry A (e.map φ))).prod *
          (α.edges2.map (fun e ↦ sym2Entry A (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod =
        ((α.removeHangingDoubleEdge u w h).edges1.map (fun e ↦ sym2Entry A (e.map ψ))).prod *
          ((α.removeHangingDoubleEdge u w h).edges2.map
            (fun e ↦ sym2Entry A (e.map ψ) ^ 2 - (n : ℝ)⁻¹)).prod := by
      intro φ hφ
      rw [hprod_eq φ, (Finset.mem_filter.mp hφ).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    norm_cast
    have hfib_card :
        ((Finset.univ.filter (fun φ : Fin (α.numNonRoot + 1) ↪ Fin n ↦ φ 0 = i)).filter
          (fun φ ↦ restrict φ = ψ)).card =
        (Finset.univ.filter (fun y : Fin n ↦ y ∉ Set.range ψ)).card := by
      refine Finset.card_bij (fun φ _ ↦ φ w) ?_ ?_ ?_
      · intro φ hφ
        have hreq : restrict φ = ψ := (Finset.mem_filter.mp hφ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rintro ⟨x, hx⟩
        rw [← hreq] at hx
        exact (eDel.symm x).2 (φ.injective hx)
      · intro φ₁ hφ₁ φ₂ hφ₂ hw_eq
        have hr1 : restrict φ₁ = ψ := (Finset.mem_filter.mp hφ₁).2
        have hr2 : restrict φ₂ = ψ := (Finset.mem_filter.mp hφ₂).2
        ext v
        by_cases hvw : v = w
        · subst hvw; exact congrArg Fin.val hw_eq
        · have h1 := congrFun (congrArg DFunLike.coe hr1) (eDel ⟨v, hvw⟩)
          have h2 := congrFun (congrArg DFunLike.coe hr2) (eDel ⟨v, hvw⟩)
          change φ₁ (eDel.symm (eDel ⟨v, hvw⟩)).1 = ψ (eDel ⟨v, hvw⟩) at h1
          change φ₂ (eDel.symm (eDel ⟨v, hvw⟩)).1 = ψ (eDel ⟨v, hvw⟩) at h2
          rw [eDel.symm_apply_apply] at h1 h2
          exact congrArg Fin.val (h1.trans h2.symm)
      · intro y hy
        have hynot : y ∉ Set.range ψ := (Finset.mem_filter.mp hy).2
        let φ : Fin (α.numNonRoot + 1) ↪ Fin n :=
          ⟨fun v ↦ if hv : v = w then y else ψ (eDel ⟨v, hv⟩), by
            intro a b hab
            dsimp only at hab
            by_cases ha : a = w <;> by_cases hb : b = w
            · rw [ha, hb]
            · rw [dite_eq_left ha, dite_eq_right hb] at hab
              exact absurd ⟨eDel ⟨b, hb⟩, hab.symm⟩ hynot
            · rw [dite_eq_right ha, dite_eq_left hb] at hab
              exact absurd ⟨eDel ⟨a, ha⟩, hab⟩ hynot
            · rw [dite_eq_right ha, dite_eq_right hb] at hab
              exact congrArg Subtype.val (eDel.injective (ψ.injective hab))⟩
        have hφ0 : φ 0 = i := by
          change (if hv : (0 : Fin (α.numNonRoot + 1)) = w then y else ψ (eDel ⟨0, hv⟩)) = i
          rw [dite_eq_right h.1.symm]
          have hdel0 : eDel ⟨0, h.1.symm⟩ = 0 := by ext; exact deleteNonZeroEquiv_zero w h.1
          rw [hdel0, hψ0]
        have hφr : restrict φ = ψ := by
          apply Function.Embedding.ext; intro x
          change (if hv : (eDel.symm x).1 = w then y else ψ (eDel ⟨(eDel.symm x).1, hv⟩)) = ψ x
          rw [dite_eq_right (eDel.symm x).2, eDel.apply_symm_apply]
        exact ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ0⟩, hφr⟩,
          by change (if hv : w = w then y else ψ (eDel ⟨w, hv⟩)) = y; exact dite_eq_left rfl⟩
    rw [hfib_card]
    have hrange_card : (Finset.univ.image ψ).card = α.numNonRoot := by
      rw [Finset.card_image_of_injective _ ψ.injective, Finset.card_fin]
      omega
    have hfilt_eq : Finset.univ.filter (fun y : Fin n ↦ y ∉ Set.range ψ) =
        Finset.univ \ Finset.univ.image ψ := by
      ext y; simp [Set.mem_range]
    rw [hfilt_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hrange_card]
  rw [hsum_eq]
  by_cases hle : α.numNonRoot ≤ n
  · rw [Nat.cast_sub hle]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn0]
  · have hzero : (α.removeHangingDoubleEdge u w h).evalVector A i = 0 := by
      simp only [evalVector_eq]
      refine Finset.sum_eq_zero fun ψ _ ↦ ?_
      have hcard := Fintype.card_le_of_injective ψ ψ.injective
      simp only [Fintype.card_fin] at hcard
      omega
    rw [hzero, mul_zero, mul_zero, mul_zero]

end VectorDiagram

namespace ScalarDiagram

/-- Predicate that a scalar diagram $\alpha$ has a hanging unlabeled double edge between `u` and
`w` (`app-omitted-proofs.tex`, Lemma `lem:syntactic-removal`, scalar analog). -/
@[expose] def HasHangingDoubleEdge (α : ScalarDiagram) (u w : Fin α.numVerts) : Prop :=
  u ≠ w ∧
  α.edges1.count s(u, w) = 2 ∧
  (∀ e ∈ α.edges1, w ∈ e → e = s(u, w)) ∧
  (∀ e ∈ α.edges2, w ∉ e) ∧
  (∃ e ∈ α.allEdges, u ∈ e ∧ e ≠ s(u, w))

/-- Scalar diagram $\alpha_2$ obtained by replacing the hanging double edge `s(u, w)` with a
single 2-labeled edge. -/
abbrev replaceHangingDoubleEdge (α : ScalarDiagram) (u w : Fin α.numVerts)
    (_h : α.HasHangingDoubleEdge u w) : ScalarDiagram where
  numVerts := α.numVerts
  edges1 := (α.edges1.erase s(u, w)).erase s(u, w)
  edges2 := s(u, w) ::ₘ α.edges2
  no_isolated := by
    intro v
    by_cases hvw : v = w
    · refine ⟨s(u, w), Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)), ?_⟩
      rw [hvw]; exact Sym2.mem_mk_right u w
    · obtain ⟨e, he, hmem⟩ := α.no_isolated v
      by_cases heq : e = s(u, w)
      · refine ⟨s(u, w), Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)), ?_⟩
        rwa [← heq]
      · refine ⟨e, ?_, hmem⟩
        rcases Multiset.mem_add.mp he with h1 | h2
        · exact Multiset.mem_add.mpr (Or.inl
            ((Multiset.mem_erase_of_ne heq).mpr ((Multiset.mem_erase_of_ne heq).mpr h1)))
        · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h2))

private lemma edges1_eq_cons_cons_of_hanging (α : ScalarDiagram)
    {u w : Fin α.numVerts} (h : α.HasHangingDoubleEdge u w) :
    α.edges1 = s(u, w) ::ₘ s(u, w) ::ₘ ((α.edges1.erase s(u, w)).erase s(u, w)) := by
  have hmem1 : s(u, w) ∈ α.edges1 := Multiset.count_pos.mp (by rw [h.2.1]; omega)
  have hmem2 : s(u, w) ∈ α.edges1.erase s(u, w) := by
    rw [← Multiset.count_pos, Multiset.count_erase_self, h.2.1]; omega
  rw [Multiset.cons_erase hmem2, Multiset.cons_erase hmem1]

/-- Scalar diagram $\alpha_0$ obtained by removing the hanging double edge `s(u, w)` and vertex
`w`. -/
abbrev removeHangingDoubleEdge (α : ScalarDiagram) (u w : Fin α.numVerts)
    (h : α.HasHangingDoubleEdge u w) : ScalarDiagram :=
  have hcard : Fintype.card { v : Fin α.numVerts // v ≠ w } = α.numVerts - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let eDel : { v : Fin α.numVerts // v ≠ w } ≃ Fin (α.numVerts - 1) :=
    Fintype.equivFinOfCardEq hcard
  have hpos : 0 < α.numVerts - 1 := by
    have : 1 < α.numVerts := by simpa using Fintype.one_lt_card_iff.mpr ⟨u, w, h.1⟩
    omega
  let mapV : Fin α.numVerts → Fin (α.numVerts - 1) :=
    fun v ↦ if hv : v = w then ⟨0, hpos⟩ else eDel ⟨v, hv⟩
  let rem1 := (α.edges1.erase s(u, w)).erase s(u, w)
  { numVerts := α.numVerts - 1
    edges1 := rem1.map (Sym2.map mapV)
    edges2 := α.edges2.map (Sym2.map mapV)
    no_isolated := by
      intro x
      obtain ⟨⟨v, hvw⟩, hvx⟩ := eDel.surjective x
      have hmapv : mapV v = x := by dsimp only [mapV]; rw [dite_eq_right hvw, hvx]
      have hex : ∃ e ∈ α.allEdges, v ∈ e ∧ e ≠ s(u, w) := by
        by_cases hvu : v = u
        · subst hvu; exact h.2.2.2.2
        · obtain ⟨e, he, hmem⟩ := α.no_isolated v
          refine ⟨e, he, hmem, fun heq ↦ ?_⟩
          subst heq
          rcases Sym2.mem_iff.mp hmem with rfl | rfl
          · exact hvu rfl
          · exact hvw rfl
      obtain ⟨e, he, hmem, hne⟩ := hex
      refine ⟨e.map mapV, ?_, Sym2.mem_map.mpr ⟨v, hmem, hmapv⟩⟩
      rcases Multiset.mem_add.mp he with h1 | h2
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _
          ((Multiset.mem_erase_of_ne hne).mpr ((Multiset.mem_erase_of_ne hne).mpr h1))))
      · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h2)) }

theorem removeHangingDoubleEdge_numVerts_eq (α : ScalarDiagram) (u w : Fin α.numVerts)
    (h : α.HasHangingDoubleEdge u w) :
    (α.removeHangingDoubleEdge u w h).numVerts = α.numVerts - 1 := rfl

theorem removeHangingDoubleEdge_edges1 (α : ScalarDiagram) (u w : Fin α.numVerts)
    (h : α.HasHangingDoubleEdge u w) :
    (α.removeHangingDoubleEdge u w h).edges1 =
      let eDel : { v : Fin α.numVerts // v ≠ w } ≃ Fin (α.numVerts - 1) :=
        Fintype.equivFinOfCardEq
          (by rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique])
      have hpos : 0 < α.numVerts - 1 := by
        have := Fintype.one_lt_card_iff.mpr ⟨u, w, h.1⟩; simp at this; omega
      ((α.edges1.erase s(u, w)).erase s(u, w)).map
        (Sym2.map fun v ↦ if hv : v = w then ⟨0, hpos⟩ else eDel ⟨v, hv⟩) := rfl

theorem removeHangingDoubleEdge_edges2 (α : ScalarDiagram) (u w : Fin α.numVerts)
    (h : α.HasHangingDoubleEdge u w) :
    (α.removeHangingDoubleEdge u w h).edges2 =
      let eDel : { v : Fin α.numVerts // v ≠ w } ≃ Fin (α.numVerts - 1) :=
        Fintype.equivFinOfCardEq
          (by rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique])
      have hpos : 0 < α.numVerts - 1 := by
        have := Fintype.one_lt_card_iff.mpr ⟨u, w, h.1⟩; simp at this; omega
      α.edges2.map
        (Sym2.map fun v ↦ if hv : v = w then ⟨0, hpos⟩ else eDel ⟨v, hv⟩) := rfl

theorem replaceHangingDoubleEdge_edgeWeight (α : ScalarDiagram) {u w : Fin α.numVerts}
    (h : α.HasHangingDoubleEdge u w) :
    (α.replaceHangingDoubleEdge u w h).edgeWeight = α.edgeWeight := by
  have h1 := edges1_eq_cons_cons_of_hanging α h
  dsimp only [edgeWeight_eq, replaceHangingDoubleEdge]
  conv_rhs => rw [h1]
  simp only [Multiset.card_cons]; omega

theorem removeHangingDoubleEdge_numVerts (α : ScalarDiagram) {u w : Fin α.numVerts}
    (h : α.HasHangingDoubleEdge u w) :
    (α.removeHangingDoubleEdge u w h).numVerts + 1 = α.numVerts := by
  have hlt : 1 < α.numVerts := by simpa using Fintype.one_lt_card_iff.mpr ⟨u, w, h.1⟩
  dsimp only [removeHangingDoubleEdge]; omega

theorem removeHangingDoubleEdge_edgeWeight (α : ScalarDiagram) {u w : Fin α.numVerts}
    (h : α.HasHangingDoubleEdge u w) :
    (α.removeHangingDoubleEdge u w h).edgeWeight + 2 = α.edgeWeight := by
  have h1 := edges1_eq_cons_cons_of_hanging α h
  dsimp only [edgeWeight_eq, removeHangingDoubleEdge]
  conv_rhs => rw [h1]
  simp only [Multiset.card_map, Multiset.card_cons]; omega

theorem replaceHangingDoubleEdge_isolatedSet_card_lt (α : ScalarDiagram) {u w : Fin α.numVerts}
    (h : α.HasHangingDoubleEdge u w) :
    (α.replaceHangingDoubleEdge u w h).isolatedSet.card < α.isolatedSet.card := by
  have hnot_rem1 : s(u, w) ∉ (α.edges1.erase s(u, w)).erase s(u, w) := by
    rw [← Multiset.count_eq_zero, Multiset.count_erase_self, Multiset.count_erase_self, h.2.1]
  have hnot_e2 : s(u, w) ∉ α.edges2 := fun hm ↦ h.2.2.2.1 _ hm (Sym2.mem_mk_right u w)
  have hw_in : w ∈ α.isolatedSet := by
    simp only [isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    intro e he hmem
    rcases Multiset.mem_add.mp he with he1 | he2
    · have heq := h.2.2.1 e he1 hmem
      subst heq; right; dsimp only [allEdges_eq]; rw [Multiset.count_add, h.2.1]; omega
    · exact absurd hmem (h.2.2.2.1 e he2)
  have hw_not : w ∉ (α.replaceHangingDoubleEdge u w h).isolatedSet := by
    simp only [isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and, not_forall]
    refine ⟨s(u, w), Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)),
      Sym2.mem_mk_right u w, ?_⟩
    push Not
    refine ⟨by rw [Sym2.mk_isDiag_iff]; exact h.1, ?_⟩
    dsimp only [allEdges_eq, replaceHangingDoubleEdge]
    rw [Multiset.count_add, Multiset.count_eq_zero.mpr hnot_rem1, Multiset.count_cons_self,
      Multiset.count_eq_zero.mpr hnot_e2]; omega
  have hsub : (α.replaceHangingDoubleEdge u w h).isolatedSet ⊆ α.isolatedSet := by
    intro v hv
    simp only [isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    intro e he hmem
    by_cases heq : e = s(u, w)
    · subst heq; right; dsimp only [allEdges_eq]; rw [Multiset.count_add, h.2.1]; omega
    · have he' : e ∈ (α.replaceHangingDoubleEdge u w h).allEdges := by
        rcases Multiset.mem_add.mp he with he1 | he2
        · exact Multiset.mem_add.mpr (Or.inl
            ((Multiset.mem_erase_of_ne heq).mpr ((Multiset.mem_erase_of_ne heq).mpr he1)))
        · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem he2))
      rcases hv e he' hmem with hd | hcnt
      · exact Or.inl hd
      · right
        dsimp only [allEdges_eq, replaceHangingDoubleEdge] at hcnt ⊢
        rw [Multiset.count_add, Multiset.count_erase_of_ne heq, Multiset.count_erase_of_ne heq,
          Multiset.count_cons_of_ne heq] at hcnt
        rw [Multiset.count_add]; exact hcnt
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦
    hw_not (heq ▸ hw_in)⟩)

theorem removeHangingDoubleEdge_isolatedSet_card (α : ScalarDiagram) {u w : Fin α.numVerts}
    (h : α.HasHangingDoubleEdge u w) :
    (α.removeHangingDoubleEdge u w h).isolatedSet.card + 1 = α.isolatedSet.card := by
  classical
  have hcard : Fintype.card { v : Fin α.numVerts // v ≠ w } = α.numVerts - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let eDel : { v : Fin α.numVerts // v ≠ w } ≃ Fin (α.numVerts - 1) :=
    Fintype.equivFinOfCardEq hcard
  have hpos : 0 < α.numVerts - 1 := by
    have : 1 < α.numVerts := by simpa using Fintype.one_lt_card_iff.mpr ⟨u, w, h.1⟩
    omega
  let mapV : Fin α.numVerts → Fin (α.numVerts - 1) :=
    fun v ↦ if hv : v = w then ⟨0, hpos⟩ else eDel ⟨v, hv⟩
  let rem1 := (α.edges1.erase s(u, w)).erase s(u, w)
  have hrem_no_w : ∀ e ∈ rem1 + α.edges2, w ∉ e := by
    intro e he hmem
    rcases Multiset.mem_add.mp he with h1 | h2
    · have h1' := Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase h1)
      have heq := h.2.2.1 e h1' hmem
      subst heq
      have hcnt : rem1.count s(u, w) = 0 := by
        dsimp only [rem1]
        rw [Multiset.count_erase_self, Multiset.count_erase_self, h.2.1]
      exact Multiset.count_eq_zero.mp hcnt h1
    · exact h.2.2.2.1 e h2 hmem
  have hmap_inj : ∀ e₁ ∈ rem1 + α.edges2, ∀ e₂ ∈ rem1 + α.edges2,
      e₁.map mapV = e₂.map mapV → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ heq
    induction e₁ using Sym2.ind with | _ a b =>
    induction e₂ using Sym2.ind with | _ c d =>
    have ha : a ≠ w := fun ha ↦ hrem_no_w _ he₁ (ha ▸ Sym2.mem_mk_left a b)
    have hb : b ≠ w := fun hb ↦ hrem_no_w _ he₁ (hb ▸ Sym2.mem_mk_right a b)
    have hc : c ≠ w := fun hc ↦ hrem_no_w _ he₂ (hc ▸ Sym2.mem_mk_left c d)
    have hd : d ≠ w := fun hd ↦ hrem_no_w _ he₂ (hd ▸ Sym2.mem_mk_right c d)
    simp only [Sym2.map_mk, mapV, dite_eq_right ha, dite_eq_right hb, dite_eq_right hc,
      dite_eq_right hd, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' : a = c := congrArg Subtype.val (eDel.injective h1)
      have h2' : b = d := congrArg Subtype.val (eDel.injective h2)
      rw [h1', h2']
    · have h1' : a = d := congrArg Subtype.val (eDel.injective h1)
      have h2' : b = c := congrArg Subtype.val (eDel.injective h2)
      rw [h1', h2', Sym2.eq_swap]
  have hcount_eq : ∀ e ∈ rem1 + α.edges2,
      ((α.removeHangingDoubleEdge u w h).allEdges).count (e.map mapV) =
        (rem1 + α.edges2).count e := by
    intro e he
    have hall : (α.removeHangingDoubleEdge u w h).allEdges =
        (rem1 + α.edges2).map (Sym2.map mapV) := by
      dsimp only [allEdges_eq, removeHangingDoubleEdge]; rw [Multiset.map_add]
    rw [hall, Multiset.count_map]
    have hfilt : (rem1 + α.edges2).filter (fun e' ↦ e.map mapV = e'.map mapV) =
        (rem1 + α.edges2).filter (fun e' ↦ e = e') :=
      Multiset.filter_congr fun e' he' ↦
        ⟨fun hEq ↦ hmap_inj e he e' he' hEq, fun hEq ↦ hEq ▸ rfl⟩
    rw [hfilt, Multiset.count_eq_card_filter_eq]
  have hw_in : w ∈ α.isolatedSet := by
    simp only [isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    intro e he hmem
    rcases Multiset.mem_add.mp he with he1 | he2
    · have heq := h.2.2.1 e he1 hmem
      subst heq; right; dsimp only [allEdges_eq]; rw [Multiset.count_add, h.2.1]; omega
    · exact absurd hmem (h.2.2.2.1 e he2)
  have hbij : (α.removeHangingDoubleEdge u w h).isolatedSet.card =
      (α.isolatedSet.erase w).card := by
    refine Finset.card_bij (fun x _ ↦ (eDel.symm x).1) ?_ ?_ ?_
    · intro x hx
      simp only [isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine Finset.mem_erase.mpr ⟨(eDel.symm x).2, ?_⟩
      simp only [isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      intro e he hmem
      by_cases heq : e = s(u, w)
      · subst heq; right; dsimp only [allEdges_eq]; rw [Multiset.count_add, h.2.1]; omega
      · have he_rem : e ∈ rem1 + α.edges2 := by
          rcases Multiset.mem_add.mp he with h1 | h2
          · exact Multiset.mem_add.mpr (Or.inl
              ((Multiset.mem_erase_of_ne heq).mpr ((Multiset.mem_erase_of_ne heq).mpr h1)))
          · exact Multiset.mem_add.mpr (Or.inr h2)
        have hmap_x : mapV (eDel.symm x).1 = x := by
          dsimp only [mapV]; rw [dite_eq_right (eDel.symm x).2, eDel.apply_symm_apply]
        have he_img : e.map mapV ∈ (α.removeHangingDoubleEdge u w h).allEdges := by
          have hall : (α.removeHangingDoubleEdge u w h).allEdges =
              (rem1 + α.edges2).map (Sym2.map mapV) := by
            dsimp only [allEdges_eq, removeHangingDoubleEdge]; rw [Multiset.map_add]
          rw [hall]; exact Multiset.mem_map_of_mem _ he_rem
        rcases hx (e.map mapV) he_img (Sym2.mem_map.mpr ⟨_, hmem, hmap_x⟩) with hd | hcnt
        · left
          induction e using Sym2.ind with | _ a b =>
          have ha : a ≠ w := fun ha ↦ hrem_no_w _ he_rem (ha ▸ Sym2.mem_mk_left a b)
          have hb : b ≠ w := fun hb ↦ hrem_no_w _ he_rem (hb ▸ Sym2.mem_mk_right a b)
          simp only [Sym2.map_mk, Sym2.mk_isDiag_iff, mapV, dite_eq_right ha,
            dite_eq_right hb] at hd ⊢
          exact congrArg Subtype.val (eDel.injective hd)
        · right
          rw [hcount_eq e he_rem] at hcnt
          dsimp only [allEdges_eq, rem1] at hcnt ⊢
          rw [Multiset.count_add, Multiset.count_erase_of_ne heq,
            Multiset.count_erase_of_ne heq] at hcnt
          rw [Multiset.count_add]; exact hcnt
    · intro x₁ _ x₂ _ heq; exact eDel.symm.injective (Subtype.ext heq)
    · intro v hv
      obtain ⟨hvw, hv_iso⟩ := Finset.mem_erase.mp hv
      simp only [isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hv_iso
      refine ⟨eDel ⟨v, hvw⟩, ?_, by simp⟩
      simp only [isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      intro e' he' hmem'
      have hall : (α.removeHangingDoubleEdge u w h).allEdges =
          (rem1 + α.edges2).map (Sym2.map mapV) := by
        dsimp only [allEdges_eq, removeHangingDoubleEdge]; rw [Multiset.map_add]
      rw [hall] at he'
      obtain ⟨e, he_rem, rfl⟩ := Multiset.mem_map.mp he'
      have hv_mem : v ∈ e := by
        obtain ⟨a, hae, hmapa⟩ := Sym2.mem_map.mp hmem'
        have haw : a ≠ w := fun haw ↦ hrem_no_w e he_rem (haw ▸ hae)
        dsimp only [mapV] at hmapa; rw [dite_eq_right haw] at hmapa
        have hav : a = v := congrArg Subtype.val (eDel.injective hmapa)
        rwa [← hav]
      have he_all : e ∈ α.allEdges := by
        rcases Multiset.mem_add.mp he_rem with h1 | h2
        · exact Multiset.mem_add.mpr (Or.inl
            (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase h1)))
        · exact Multiset.mem_add.mpr (Or.inr h2)
      have he_ne : e ≠ s(u, w) := fun heq ↦ by
        subst heq; exact hrem_no_w _ he_rem (Sym2.mem_mk_right u w)
      rcases hv_iso e he_all hv_mem with hd | hcnt
      · left
        induction e using Sym2.ind with | _ a b =>
        simp only [Sym2.mk_isDiag_iff, Sym2.map_mk] at hd ⊢; rw [hd]
      · right
        rw [hcount_eq e he_rem]
        dsimp only [allEdges_eq, rem1] at hcnt ⊢
        rw [Multiset.count_add, Multiset.count_erase_of_ne he_ne,
          Multiset.count_erase_of_ne he_ne]
        rw [Multiset.count_add] at hcnt; exact hcnt
  rw [hbij, Finset.card_erase_add_one hw_in]

/-- **Syntactic removal of a hanging double edge in a scalar diagram**
(`lem:syntactic-removal`, scalar analog). -/
theorem syntactic_removal (α : ScalarDiagram) {u w : Fin α.numVerts}
    (h : α.HasHangingDoubleEdge u w) {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    α.evalScalar A =
      (α.removeHangingDoubleEdge u w h).evalScalar A -
        (((α.numVerts - 1 : ℕ) : ℝ) / (n : ℝ)) * (α.removeHangingDoubleEdge u w h).evalScalar A +
        (α.replaceHangingDoubleEdge u w h).evalScalar A := by
  classical
  have hlt : 1 < α.numVerts := by simpa using Fintype.one_lt_card_iff.mpr ⟨u, w, h.1⟩
  have h1 := edges1_eq_cons_cons_of_hanging α h
  let rem1 := (α.edges1.erase s(u, w)).erase s(u, w)
  have hrem_no_w : ∀ e ∈ rem1 + α.edges2, w ∉ e := by
    intro e he hmem
    rcases Multiset.mem_add.mp he with h1' | h2'
    · have h1'' := Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase h1')
      have heq := h.2.2.1 e h1'' hmem
      subst heq
      have hcnt : rem1.count s(u, w) = 0 := by
        dsimp only [rem1]
        rw [Multiset.count_erase_self, Multiset.count_erase_self, h.2.1]
      exact Multiset.count_eq_zero.mp hcnt h1'
    · exact h.2.2.2.1 e h2' hmem
  have hsplit : α.evalScalar A =
      (α.replaceHangingDoubleEdge u w h).evalScalar A +
      (n : ℝ)⁻¹ * ∑ φ : Fin α.numVerts ↪ Fin n,
        (rem1.map (fun e ↦ sym2Entry A (e.map φ))).prod *
        (α.edges2.map (fun e ↦ sym2Entry A (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod := by
    simp only [evalScalar_eq]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    conv_lhs => rw [h1]
    simp only [Multiset.map_cons, Multiset.prod_cons]; ring
  rw [hsplit]
  suffices htail :
      (n : ℝ)⁻¹ * ∑ φ : Fin α.numVerts ↪ Fin n,
        (rem1.map (fun e ↦ sym2Entry A (e.map φ))).prod *
        (α.edges2.map (fun e ↦ sym2Entry A (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod =
      (1 - ((α.numVerts - 1 : ℕ) : ℝ) / (n : ℝ)) *
        (α.removeHangingDoubleEdge u w h).evalScalar A by
    rw [htail]; ring
  have hcard : Fintype.card { v : Fin α.numVerts // v ≠ w } = α.numVerts - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let eDel : { v : Fin α.numVerts // v ≠ w } ≃ Fin (α.numVerts - 1) :=
    Fintype.equivFinOfCardEq hcard
  have hpos : 0 < α.numVerts - 1 := by omega
  let mapV : Fin α.numVerts → Fin (α.numVerts - 1) :=
    fun v ↦ if hv : v = w then ⟨0, hpos⟩ else eDel ⟨v, hv⟩
  let restrict : (Fin α.numVerts ↪ Fin n) → (Fin (α.numVerts - 1) ↪ Fin n) :=
    fun φ ↦ ⟨fun x ↦ φ (eDel.symm x).1, fun x₁ x₂ hx ↦
      eDel.symm.injective (Subtype.ext (φ.injective hx))⟩
  have hprod_eq : ∀ φ : Fin α.numVerts ↪ Fin n,
      (rem1.map (fun e ↦ sym2Entry A (e.map φ))).prod *
        (α.edges2.map (fun e ↦ sym2Entry A (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod =
      ((α.removeHangingDoubleEdge u w h).edges1.map
          (fun e ↦ sym2Entry A (e.map (restrict φ)))).prod *
        ((α.removeHangingDoubleEdge u w h).edges2.map
          (fun e ↦ sym2Entry A (e.map (restrict φ)) ^ 2 - (n : ℝ)⁻¹)).prod := by
    intro φ
    dsimp only [removeHangingDoubleEdge]
    rw [Multiset.map_map, Multiset.map_map]
    have hcomp : ∀ e ∈ rem1 + α.edges2, (e.map mapV).map (restrict φ) = e.map φ := by
      intro e he
      induction e using Sym2.ind with | _ a b =>
      have ha : a ≠ w := fun ha ↦ hrem_no_w _ he (ha ▸ Sym2.mem_mk_left a b)
      have hb : b ≠ w := fun hb ↦ hrem_no_w _ he (hb ▸ Sym2.mem_mk_right a b)
      simp only [Sym2.map_mk, mapV, dite_eq_right ha, dite_eq_right hb]
      change s(φ (eDel.symm (eDel ⟨a, ha⟩)).1, φ (eDel.symm (eDel ⟨b, hb⟩)).1) = s(φ a, φ b)
      simp
    congr 1
    · congr 1
      refine Multiset.map_congr rfl fun e he ↦ ?_
      dsimp only [Function.comp_apply]
      rw [hcomp e (Multiset.mem_add.mpr (Or.inl he))]
    · congr 1
      refine Multiset.map_congr rfl fun e he ↦ ?_
      dsimp only [Function.comp_apply]
      rw [hcomp e (Multiset.mem_add.mpr (Or.inr he))]
  have hsum_eq :
      (∑ φ : Fin α.numVerts ↪ Fin n,
        (rem1.map (fun e ↦ sym2Entry A (e.map φ))).prod *
        (α.edges2.map (fun e ↦ sym2Entry A (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod) =
      ((n - (α.numVerts - 1) : ℕ) : ℝ) * (α.removeHangingDoubleEdge u w h).evalScalar A := by
    simp only [evalScalar_eq]
    rw [Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := restrict) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    have hconst : ∀ φ ∈ Finset.univ.filter (fun φ : Fin α.numVerts ↪ Fin n ↦ restrict φ = ψ),
        (rem1.map (fun e ↦ sym2Entry A (e.map φ))).prod *
          (α.edges2.map (fun e ↦ sym2Entry A (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod =
        ((α.removeHangingDoubleEdge u w h).edges1.map (fun e ↦ sym2Entry A (e.map ψ))).prod *
          ((α.removeHangingDoubleEdge u w h).edges2.map
            (fun e ↦ sym2Entry A (e.map ψ) ^ 2 - (n : ℝ)⁻¹)).prod := by
      intro φ hφ; rw [hprod_eq φ, (Finset.mem_filter.mp hφ).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1; norm_cast
    have hfib : (Finset.univ.filter (fun φ : Fin α.numVerts ↪ Fin n ↦ restrict φ = ψ)).card =
        (Finset.univ.filter (fun y : Fin n ↦ y ∉ Set.range ψ)).card := by
      refine Finset.card_bij (fun φ _ ↦ φ w) ?_ ?_ ?_
      · intro φ hφ
        have hreq : restrict φ = ψ := (Finset.mem_filter.mp hφ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rintro ⟨x, hx⟩; rw [← hreq] at hx
        exact (eDel.symm x).2 (φ.injective hx)
      · intro φ₁ hφ₁ φ₂ hφ₂ hw_eq
        have hr1 : restrict φ₁ = ψ := (Finset.mem_filter.mp hφ₁).2
        have hr2 : restrict φ₂ = ψ := (Finset.mem_filter.mp hφ₂).2
        ext v
        by_cases hvw : v = w
        · subst hvw; exact congrArg Fin.val hw_eq
        · have h1 := congrFun (congrArg DFunLike.coe hr1) (eDel ⟨v, hvw⟩)
          have h2 := congrFun (congrArg DFunLike.coe hr2) (eDel ⟨v, hvw⟩)
          change φ₁ (eDel.symm (eDel ⟨v, hvw⟩)).1 = ψ (eDel ⟨v, hvw⟩) at h1
          change φ₂ (eDel.symm (eDel ⟨v, hvw⟩)).1 = ψ (eDel ⟨v, hvw⟩) at h2
          rw [eDel.symm_apply_apply] at h1 h2
          exact congrArg Fin.val (h1.trans h2.symm)
      · intro y hy
        have hynot : y ∉ Set.range ψ := (Finset.mem_filter.mp hy).2
        let φ : Fin α.numVerts ↪ Fin n :=
          ⟨fun v ↦ if hv : v = w then y else ψ (eDel ⟨v, hv⟩), by
            intro a b hab
            dsimp only at hab
            by_cases ha : a = w <;> by_cases hb : b = w
            · rw [ha, hb]
            · rw [dite_eq_left ha, dite_eq_right hb] at hab
              exact absurd ⟨eDel ⟨b, hb⟩, hab.symm⟩ hynot
            · rw [dite_eq_right ha, dite_eq_left hb] at hab
              exact absurd ⟨eDel ⟨a, ha⟩, hab⟩ hynot
            · rw [dite_eq_right ha, dite_eq_right hb] at hab
              exact congrArg Subtype.val (eDel.injective (ψ.injective hab))⟩
        have hφr : restrict φ = ψ := by
          apply Function.Embedding.ext; intro x
          change (if hv : (eDel.symm x).1 = w then y else ψ (eDel ⟨(eDel.symm x).1, hv⟩)) = ψ x
          rw [dite_eq_right (eDel.symm x).2, eDel.apply_symm_apply]
        exact ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφr⟩,
          by change (if hv : w = w then y else ψ (eDel ⟨w, hv⟩)) = y; exact dite_eq_left rfl⟩
    rw [hfib]
    have hrange_card : (Finset.univ.image ψ).card = α.numVerts - 1 := by
      rw [Finset.card_image_of_injective _ ψ.injective, Finset.card_fin]
    have hfilt_eq : Finset.univ.filter (fun y : Fin n ↦ y ∉ Set.range ψ) =
        Finset.univ \ Finset.univ.image ψ := by
      ext y; simp [Set.mem_range]
    rw [hfilt_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hrange_card]
  rw [hsum_eq]
  by_cases hle : α.numVerts - 1 ≤ n
  · rw [Nat.cast_sub hle]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn0]
  · have hzero : (α.removeHangingDoubleEdge u w h).evalScalar A = 0 := by
      simp only [evalScalar_eq]
      refine Finset.sum_eq_zero fun ψ _ ↦ ?_
      have hcard := Fintype.card_le_of_injective ψ ψ.injective
      simp only [Fintype.card_fin] at hcard
      omega
    rw [hzero, mul_zero, mul_zero, mul_zero]

end ScalarDiagram


end Papers.arxiv_2404_07881
