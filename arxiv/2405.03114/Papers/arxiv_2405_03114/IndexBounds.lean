/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Title: Weakly Negative Circles Versus Best Clustering in Signed Graphs.
Authors: Michael G. Gottstein, Leila Parsaei-Majd, Thomas Zaslavsky.
Source: arXiv:2405.03114 (2024-05-05), https://arxiv.org/abs/2405.03114
Copyright © 2024 Michael G. Gottstein, Leila Parsaei-Majd, Thomas Zaslavsky.
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
This AI-generated Lean 4 formalization adapted from the source preprint is provided without
warranties (see Section 5 of CC BY 4.0). No endorsement by the authors is implied. -/

public import PaperLib.Combinatorics.SignedGraph.Basic
public import PaperLib.Combinatorics.SignedGraph.Cactus
public import PaperLib.Combinatorics.SignedGraph.Looped

/-!
# Equality Cases, $K_4$ Separation, and Vertex-Intersection Bounds for Inclusterability

This module formalizes the characterization of equality in the sandwich inequality
$w(\Sigma) \le Q(\Sigma) \le t(\Sigma)$, the strict-separation counterexample on $K_4$, and the
vertex-intersection observation for isolated weakly negative circles from Gottstein, Parsaei-Majd,
and Zaslavsky, *Weakly Negative Circles Versus Best Clustering in Signed Graphs*
(`arXiv:2405.03114`, `main.tex`).

## Main declarations

* **Equality characterization (`Q = t`, `w = t`, pairwise edge-disjointness)**:
  * `SignedGraph.inclusterabilityIndex_eq_weaklyNegCircleCount_of_pairwise_disjoint`
  * `SignedGraph.weaklyNegPackingNum_eq_weaklyNegCircleCount_iff_pairwise_disjoint`
  * `SignedGraph.inclusterabilityIndex_lt_weaklyNegCircleCount_of_not_pairwise_disjoint`
  * `SignedGraph.tfae_inclusterabilityIndex_eq_weaklyNegCircleCount`
* **The `K₄` strict-separation witness (`w = 1 < Q = 2 < t = 4`)**:
  * `SignedGraph.k4TwoNeg`, `SignedGraph.k4TwoNeg_loopless`, `SignedGraph.k4TwoNeg_simple`
  * `SignedGraph.isWeaklyNegCircle_k4TwoNeg_iff`
  * `SignedGraph.weaklyNegPackingNum_k4TwoNeg`
  * `SignedGraph.inclusterabilityIndex_k4TwoNeg`
  * `SignedGraph.weaklyNegCircleCount_k4TwoNeg`
  * `SignedGraph.k4TwoNeg_invariants`
* **Vertex-intersection observation for edge-disjoint weakly negative circles**:
  * `SignedGraph.inter_circleVertexSet_subsingleton_of_disjoint_weaklyNegCircle`
  * `SignedGraph.ncard_inter_circleVertexSet_le_one_of_disjoint_weaklyNegCircle`

## Source correspondence

Corresponds to `main.tex`:

* Proposition (`main.tex`, lines 50–57):
  `SignedGraph.inclusterabilityIndex_eq_weaklyNegCircleCount_of_pairwise_disjoint`,
  `SignedGraph.weaklyNegPackingNum_eq_weaklyNegCircleCount_iff_pairwise_disjoint`,
  `SignedGraph.inclusterabilityIndex_lt_weaklyNegCircleCount_of_not_pairwise_disjoint`,
  `SignedGraph.tfae_inclusterabilityIndex_eq_weaklyNegCircleCount`.
* `K₄` separation example (`main.tex`, line 63):
  `SignedGraph.k4TwoNeg`, `SignedGraph.k4TwoNeg_loopless`, `SignedGraph.k4TwoNeg_simple`,
  `SignedGraph.isWeaklyNegCircle_k4TwoNeg_iff`, `SignedGraph.weaklyNegPackingNum_k4TwoNeg`,
  `SignedGraph.inclusterabilityIndex_k4TwoNeg`, `SignedGraph.weaklyNegCircleCount_k4TwoNeg`,
  `SignedGraph.k4TwoNeg_invariants`.
* Observation (`main.tex`, lines 67–69):
  `SignedGraph.inter_circleVertexSet_subsingleton_of_disjoint_weaklyNegCircle`,
  `SignedGraph.ncard_inter_circleVertexSet_le_one_of_disjoint_weaklyNegCircle`.
-/

@[expose] public section

open Set
open scoped Graph

universe u v

namespace Papers.«arxiv_2405_03114»

open _root_.SignedGraph

namespace SignedGraph

/-! ### Equality in the Packing–Inclusterability–Count Sandwich -/

section EqualityCharacterization

variable {α : Type u} {β : Type v} {Sg : SignedGraph α β}

private theorem weaklyNegCircleCount_le_weaklyNegPackingNum_of_pairwise_disjoint
    [Finite E(Sg.graph)]
    (hdisj : ∀ C₁ C₂, Sg.IsWeaklyNegCircle C₁ → Sg.IsWeaklyNegCircle C₂ →
      C₁ ≠ C₂ → Disjoint C₁ C₂) :
    Sg.weaklyNegCircleCount ≤ Sg.weaklyNegPackingNum := by
  classical
  let W : Finset (Set β) := Sg.finite_weaklyNegCircleSet.toFinset
  have hW_mem : ∀ C ∈ W, Sg.IsWeaklyNegCircle C := fun C hC ↦
    (Finite.mem_toFinset Sg.finite_weaklyNegCircleSet).mp hC
  have hW_disj : (W : Set (Set β)).PairwiseDisjoint id := fun C₁ hC₁ C₂ hC₂ hne ↦
    hdisj C₁ C₂ (hW_mem C₁ hC₁) (hW_mem C₂ hC₂) hne
  have hcard : W.card = Sg.weaklyNegCircleCount := by
    rw [weaklyNegCircleCount_def, ← Set.ncard_coe_finset W]
    congr 1
    ext C
    simp [W]
  exact hcard ▸ Sg.card_le_weaklyNegPackingNum hW_mem hW_disj

/-- If every two distinct weakly negative circles of a finite-edge signed multigraph are
edge-disjoint, then the inclusterability index equals the total weakly negative circle count. -/
theorem inclusterabilityIndex_eq_weaklyNegCircleCount_of_pairwise_disjoint [Finite E(Sg.graph)]
    (hdisj : ∀ C₁ C₂, Sg.IsWeaklyNegCircle C₁ → Sg.IsWeaklyNegCircle C₂ →
      C₁ ≠ C₂ → Disjoint C₁ C₂) :
    Sg.inclusterabilityIndex = Sg.weaklyNegCircleCount := by
  have hwt : Sg.weaklyNegCircleCount ≤ Sg.weaklyNegPackingNum :=
    weaklyNegCircleCount_le_weaklyNegPackingNum_of_pairwise_disjoint hdisj
  have hwQ := Sg.weaklyNegPackingNum_le_inclusterabilityIndex
  have hQt := Sg.inclusterabilityIndex_le_weaklyNegCircleCount
  omega

/-- On a finite-edge signed multigraph, the weakly negative circle packing number equals the
weakly negative circle count if and only if every two distinct weakly negative circles are
edge-disjoint. -/
theorem weaklyNegPackingNum_eq_weaklyNegCircleCount_iff_pairwise_disjoint [Finite E(Sg.graph)] :
    Sg.weaklyNegPackingNum = Sg.weaklyNegCircleCount ↔
      ∀ C₁ C₂, Sg.IsWeaklyNegCircle C₁ → Sg.IsWeaklyNegCircle C₂ →
        C₁ ≠ C₂ → Disjoint C₁ C₂ := by
  constructor
  · intro hwt C₁ C₂ hC₁ hC₂ hne
    obtain ⟨F, hF, hdisj, hcard⟩ := Sg.exists_maximal_weaklyNegPacking
    have hFsub : (F : Set (Set β)) ⊆ {C : Set β | Sg.IsWeaklyNegCircle C} := fun C hC ↦ hF C hC
    have hFcard : ({C : Set β | Sg.IsWeaklyNegCircle C}).ncard ≤ (F : Set (Set β)).ncard := by
      rw [Set.ncard_coe_finset, hcard, hwt, weaklyNegCircleCount_def]
    have hFeq : (F : Set (Set β)) = {C : Set β | Sg.IsWeaklyNegCircle C} :=
      Set.eq_of_subset_of_ncard_le hFsub hFcard Sg.finite_weaklyNegCircleSet
    have hC₁F : C₁ ∈ (F : Set (Set β)) := hFeq ▸ hC₁
    have hC₂F : C₂ ∈ (F : Set (Set β)) := hFeq ▸ hC₂
    exact hdisj hC₁F hC₂F hne
  · intro hdisj
    have hle := Sg.weaklyNegPackingNum_le_weaklyNegCircleCount
    have hge := weaklyNegCircleCount_le_weaklyNegPackingNum_of_pairwise_disjoint hdisj
    omega

/-- If two distinct weakly negative circles `C₁ ≠ C₂` of a finite-edge signed multigraph share an
edge, then the inclusterability index is strictly less than the weakly negative circle count. -/
theorem inclusterabilityIndex_lt_weaklyNegCircleCount_of_not_pairwise_disjoint
    [Finite E(Sg.graph)] {C₁ C₂ : Set β}
    (hC₁ : Sg.IsWeaklyNegCircle C₁) (hC₂ : Sg.IsWeaklyNegCircle C₂)
    (hne : C₁ ≠ C₂) (hshare : (C₁ ∩ C₂).Nonempty) :
    Sg.inclusterabilityIndex < Sg.weaklyNegCircleCount := by
  classical
  obtain ⟨e₀, he₀₁, he₀₂⟩ := hshare
  let W : Set (Set β) := {C : Set β | Sg.IsWeaklyNegCircle C}
  let W' : Set (Set β) := W \ {C₂}
  have hWfin : W.Finite := Sg.finite_weaklyNegCircleSet
  have hW'fin : W'.Finite := hWfin.subset Set.sdiff_subset
  let f : W' → β := fun C ↦
    if C.1 = C₁ then e₀ else C.2.1.1.nonempty.some
  have hf_mem : ∀ C : W', f C ∈ C.1 := fun C ↦ by
    dsimp only [f]
    split_ifs with h
    · exact h ▸ he₀₁
    · exact C.2.1.1.nonempty.some_mem
  let S : Set β := Set.range f
  have hhit : ∀ C, Sg.IsWeaklyNegCircle C → (C ∩ S).Nonempty := by
    intro C hC
    by_cases hCeq : C = C₂
    · subst hCeq
      exact ⟨e₀, he₀₂, ⟨⟨C₁, hC₁, hne⟩, by simp [f]⟩⟩
    · have hCW' : C ∈ W' := ⟨hC, hCeq⟩
      exact ⟨f ⟨C, hCW'⟩, hf_mem ⟨C, hCW'⟩, ⟨⟨C, hCW'⟩, rfl⟩⟩
  obtain ⟨P, hP⟩ := Sg.exists_partition_disagreeSet_subset_of_forall_not_disjoint hhit
  have _ : Finite W' := hW'fin.to_subtype
  have hSfin : S.Finite := Set.finite_range f
  have hS_le : S.ncard ≤ W'.ncard := by
    rw [show S = f '' Set.univ by simp [S], ← Nat.card_coe_set_eq]
    exact (Set.ncard_image_le (Set.toFinite Set.univ)).trans (by simp [Nat.card_coe_set_eq])
  have hW_eq : W.ncard = W'.ncard + 1 := by
    have hC₂_not : C₂ ∉ W' := fun h ↦ h.2 rfl
    have hC₂_ins : insert C₂ W' = W := by
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem (show C₂ ∈ W from hC₂)]
    rw [← hC₂_ins, Set.ncard_insert_of_notMem hC₂_not hW'fin]
  have hQ_le : Sg.inclusterabilityIndex ≤ S.ncard :=
    (Sg.inclusterabilityIndex_le_ncard_disagreeSet P).trans (Set.ncard_le_ncard hP hSfin)
  have ht_eq : W.ncard = Sg.weaklyNegCircleCount := rfl
  omega

/-- On a finite-edge signed multigraph, equality of the inclusterability index with the total
weakly negative circle count, equality of the packing number with the total count, and pairwise
edge-disjointness of all weakly negative circles are equivalent. -/
theorem tfae_inclusterabilityIndex_eq_weaklyNegCircleCount [Finite E(Sg.graph)] :
    List.TFAE
      [Sg.inclusterabilityIndex = Sg.weaklyNegCircleCount,
       Sg.weaklyNegPackingNum = Sg.weaklyNegCircleCount,
       ∀ C₁ C₂, Sg.IsWeaklyNegCircle C₁ → Sg.IsWeaklyNegCircle C₂ →
         C₁ ≠ C₂ → Disjoint C₁ C₂] := by
  tfae_have 1 → 3 := by
    intro hQt
    by_contra hnot
    push Not at hnot
    obtain ⟨C₁, C₂, hC₁, hC₂, hne, hndisj⟩ := hnot
    have hlt := inclusterabilityIndex_lt_weaklyNegCircleCount_of_not_pairwise_disjoint
      hC₁ hC₂ hne (Set.not_disjoint_iff_nonempty_inter.mp hndisj)
    omega
  tfae_have 3 → 2 := weaklyNegPackingNum_eq_weaklyNegCircleCount_iff_pairwise_disjoint.mpr
  tfae_have 2 → 1 := by
    intro hwt
    have hwQ := Sg.weaklyNegPackingNum_le_inclusterabilityIndex
    have hQt := Sg.inclusterabilityIndex_le_weaklyNegCircleCount
    omega
  tfae_finish

end EqualityCharacterization

/-! ### The `K₄` Strict-Separation Counterexample (`w = 1 < Q = 2 < t = 4`) -/

section K4Counterexample

/-- Complete graph `K₄` on `Fin 4` with two nonadjacent negative edges `s(0, 1)` and `s(2, 3)`
and positive edges forming the complementary `4`-cycle. -/
def k4TwoNeg : SignedGraph (Fin 4) (Sym2 (Fin 4)) where
  graph := Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))
  sign e := if e = s(0, 1) ∨ e = s(2, 3) then .neg else .pos

/-- The underlying graph of `SignedGraph.k4TwoNeg` is loopless. -/
theorem k4TwoNeg_loopless : k4TwoNeg.graph.Loopless :=
  inferInstanceAs (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).Loopless

/-- The underlying graph of `SignedGraph.k4TwoNeg` is simple. -/
theorem k4TwoNeg_simple : k4TwoNeg.graph.Simple :=
  inferInstanceAs (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).Simple

private theorem k4TwoNeg_posGraph_isLink_iff (e : Sym2 (Fin 4)) (x y : Fin 4) :
    k4TwoNeg.posGraph.IsLink e x y ↔
      e = s(x, y) ∧ x ≠ y ∧ ¬ (e = s(0, 1) ∨ e = s(2, 3)) := by
  rw [posGraph_isLink]
  dsimp only [k4TwoNeg]
  rw [Graph.ofSimpleGraph_isLink]
  constructor
  · rintro ⟨hsign, rfl, hmem⟩
    have hne : x ≠ y := by simpa [SimpleGraph.completeGraph_eq_top] using hmem
    by_cases h : s(x, y) = s(0, 1) ∨ s(x, y) = s(2, 3)
    · rw [ite_eq_left h] at hsign
      cases hsign
    · exact ⟨rfl, hne, h⟩
  · rintro ⟨rfl, hne, h⟩
    exact ⟨ite_eq_right h, rfl, by simpa [SimpleGraph.completeGraph_eq_top] using hne⟩

private theorem k4TwoNeg_posGraph_walk_01_edges {p : k4TwoNeg.posGraph.Walk 0 1}
    (hp : p.IsPath) :
    {f | f ∈ p.edges} = {s(1, 2), s(0, 2)} ∨ {f | f ∈ p.edges} = {s(1, 3), s(0, 3)} := by
  cases p with
  | @cons _ v₁ _ e₁ h₁ p₁ =>
    obtain ⟨rfl, hv₁_ne, hne₁⟩ := (k4TwoNeg_posGraph_isLink_iff e₁ 0 v₁).mp h₁
    have hp₁ : p₁.IsPath ∧ (0 : Fin 4) ∉ p₁.support := (Graph.Walk.isPath_cons _ _ _).mp hp
    fin_cases v₁ <;> dsimp only at *
    · exact (hv₁_ne rfl).elim
    · exact (hne₁ (Or.inl rfl)).elim
    · cases p₁ with
      | @cons _ v₂ _ e₂ h₂ p₂ =>
        obtain ⟨rfl, hv₂_ne, hne₂⟩ := (k4TwoNeg_posGraph_isLink_iff e₂ 2 v₂).mp h₂
        have hp₂ : p₂.IsPath := ((Graph.Walk.isPath_cons _ _ _).mp hp₁.1).1
        fin_cases v₂ <;> dsimp only at *
        · exact (hp₁.2 (by simp)).elim
        · have hnil : p₂ = .nil := (Graph.Walk.isPath_iff_nil.mp hp₂).eq_nil
          subst hnil
          left
          ext f
          simp only [mem_ofPred_eq, Graph.Walk.edges_cons, Graph.Walk.edges_nil,
            List.mem_cons, List.not_mem_nil, or_false, mem_insert_iff, mem_singleton_iff]
          change f = s(0, 2) ∨ f = s(2, 1) ↔ f = s(1, 2) ∨ f = s(0, 2)
          rw [show s((2 : Fin 4), 1) = s(1, 2) from Sym2.eq_swap]
          exact or_comm
        · exact (hv₂_ne rfl).elim
        · exact (hne₂ (Or.inr rfl)).elim
    · cases p₁ with
      | @cons _ v₂ _ e₂ h₂ p₂ =>
        obtain ⟨rfl, hv₂_ne, hne₂⟩ := (k4TwoNeg_posGraph_isLink_iff e₂ 3 v₂).mp h₂
        have hp₂ : p₂.IsPath := ((Graph.Walk.isPath_cons _ _ _).mp hp₁.1).1
        fin_cases v₂ <;> dsimp only at *
        · exact (hp₁.2 (by simp)).elim
        · have hnil : p₂ = .nil := (Graph.Walk.isPath_iff_nil.mp hp₂).eq_nil
          subst hnil
          right
          ext f
          simp only [mem_ofPred_eq, Graph.Walk.edges_cons, Graph.Walk.edges_nil,
            List.mem_cons, List.not_mem_nil, or_false, mem_insert_iff, mem_singleton_iff]
          change f = s(0, 3) ∨ f = s(3, 1) ↔ f = s(1, 3) ∨ f = s(0, 3)
          rw [show s((3 : Fin 4), 1) = s(1, 3) from Sym2.eq_swap]
          exact or_comm
        · exact (hne₂ (Or.inr Sym2.eq_swap)).elim
        · exact (hv₂_ne rfl).elim

private theorem k4TwoNeg_posGraph_walk_23_edges {p : k4TwoNeg.posGraph.Walk 2 3}
    (hp : p.IsPath) :
    {f | f ∈ p.edges} = {s(0, 2), s(0, 3)} ∨ {f | f ∈ p.edges} = {s(1, 2), s(1, 3)} := by
  cases p with
  | @cons _ v₁ _ e₁ h₁ p₁ =>
    obtain ⟨rfl, hv₁_ne, hne₁⟩ := (k4TwoNeg_posGraph_isLink_iff e₁ 2 v₁).mp h₁
    have hp₁ : p₁.IsPath ∧ (2 : Fin 4) ∉ p₁.support := (Graph.Walk.isPath_cons _ _ _).mp hp
    fin_cases v₁ <;> dsimp only at *
    · cases p₁ with
      | @cons _ v₂ _ e₂ h₂ p₂ =>
        obtain ⟨rfl, hv₂_ne, hne₂⟩ := (k4TwoNeg_posGraph_isLink_iff e₂ 0 v₂).mp h₂
        have hp₂ : p₂.IsPath := ((Graph.Walk.isPath_cons _ _ _).mp hp₁.1).1
        fin_cases v₂ <;> dsimp only at *
        · exact (hv₂_ne rfl).elim
        · exact (hne₂ (Or.inl rfl)).elim
        · exact (hp₁.2 (by simp)).elim
        · have hnil : p₂ = .nil := (Graph.Walk.isPath_iff_nil.mp hp₂).eq_nil
          subst hnil
          left
          ext f
          simp [Sym2.eq_swap]
    · cases p₁ with
      | @cons _ v₂ _ e₂ h₂ p₂ =>
        obtain ⟨rfl, hv₂_ne, hne₂⟩ := (k4TwoNeg_posGraph_isLink_iff e₂ 1 v₂).mp h₂
        have hp₂ : p₂.IsPath := ((Graph.Walk.isPath_cons _ _ _).mp hp₁.1).1
        fin_cases v₂ <;> dsimp only at *
        · exact (hne₂ (Or.inl Sym2.eq_swap)).elim
        · exact (hv₂_ne rfl).elim
        · exact (hp₁.2 (by simp)).elim
        · have hnil : p₂ = .nil := (Graph.Walk.isPath_iff_nil.mp hp₂).eq_nil
          subst hnil
          right
          ext f
          simp [Sym2.eq_swap]
    · exact (hv₁_ne rfl).elim
    · exact (hne₁ (Or.inr rfl)).elim

private theorem isWeaklyNegCircle_k4TwoNeg_of_triangle (u w v : Fin 4) (e : Sym2 (Fin 4))
    (heneg : e ∈ k4TwoNeg.negEdgeSet) (hlink : k4TwoNeg.graph.IsLink e u v)
    (h1 : k4TwoNeg.posGraph.IsLink s(u, w) u w)
    (h2 : k4TwoNeg.posGraph.IsLink s(w, v) w v)
    (hnodup : [u, w, v].Nodup) :
    k4TwoNeg.IsWeaklyNegCircle {e, s(w, v), s(u, w)} := by
  let p : k4TwoNeg.posGraph.Walk u v := Graph.Walk.cons s(u, w) h1 h2.toWalk
  have hp : p.IsPath := by
    simpa [p, Graph.Walk.isPath_def] using hnodup
  have hset : insert e {f | f ∈ p.edges} = {e, s(w, v), s(u, w)} := by
    ext f
    simp [p, or_comm]
  exact hset ▸ isWeaklyNegCircle_iff_exists_posGraph_isPath.mpr
    ⟨e, heneg, u, v, hlink, p, hp, rfl⟩

/-- The weakly negative circles of `SignedGraph.k4TwoNeg` are precisely the four triangles. -/
theorem isWeaklyNegCircle_k4TwoNeg_iff (C : Set (Sym2 (Fin 4))) :
    k4TwoNeg.IsWeaklyNegCircle C ↔
      C = {s(0, 1), s(1, 2), s(0, 2)} ∨
      C = {s(0, 1), s(1, 3), s(0, 3)} ∨
      C = {s(2, 3), s(0, 2), s(0, 3)} ∨
      C = {s(2, 3), s(1, 2), s(1, 3)} := by
  constructor
  · intro hC
    obtain ⟨e, heneg, u, v, hlink, p, hp, rfl⟩ :=
      isWeaklyNegCircle_iff_exists_posGraph_isPath.mp hC
    have he_eq : e = s(0, 1) ∨ e = s(2, 3) := by
      have he' := (k4TwoNeg.mem_negEdgeSet_iff).mp heneg
      dsimp only [k4TwoNeg] at he'
      split_ifs at he' with h
      · exact h
      · cases he'.2
    have hlink_eq : e = s(u, v) :=
      (by simpa [k4TwoNeg, Graph.ofSimpleGraph_isLink] using hlink : e = s(u, v) ∧ _).1
    rcases he_eq with rfl | rfl
    · have huv : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
        simpa [Sym2.eq_iff] using hlink_eq.symm
      have hpedg : {f | f ∈ p.edges} = {s(1, 2), s(0, 2)} ∨
          {f | f ∈ p.edges} = {s(1, 3), s(0, 3)} := by
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact k4TwoNeg_posGraph_walk_01_edges hp
        · have hp' : p.reverse.IsPath := (Graph.Walk.isPath_reverse p).mpr hp
          simpa [Graph.Walk.edges_reverse] using k4TwoNeg_posGraph_walk_01_edges hp'
      rcases hpedg with hpedg | hpedg
      · left; rw [hpedg]
      · right; left; rw [hpedg]
    · have huv : (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by
        simpa [Sym2.eq_iff] using hlink_eq.symm
      have hpedg : {f | f ∈ p.edges} = {s(0, 2), s(0, 3)} ∨
          {f | f ∈ p.edges} = {s(1, 2), s(1, 3)} := by
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact k4TwoNeg_posGraph_walk_23_edges hp
        · have hp' : p.reverse.IsPath := (Graph.Walk.isPath_reverse p).mpr hp
          simpa [Graph.Walk.edges_reverse] using k4TwoNeg_posGraph_walk_23_edges hp'
      rcases hpedg with hpedg | hpedg
      · right; right; left; rw [hpedg]
      · right; right; right; rw [hpedg]
  · rintro (rfl | rfl | rfl | rfl)
    · simpa [Sym2.eq_swap] using isWeaklyNegCircle_k4TwoNeg_of_triangle 0 2 1 s(0, 1)
        (by simp [k4TwoNeg, Graph.edgeSet_ofSimpleGraph])
        (by simp [k4TwoNeg, Graph.ofSimpleGraph_isLink])
        ((k4TwoNeg_posGraph_isLink_iff _ _ _).mpr ⟨rfl, by decide, by decide⟩)
        ((k4TwoNeg_posGraph_isLink_iff _ _ _).mpr ⟨rfl, by decide, by decide⟩)
        (by decide)
    · simpa [Sym2.eq_swap] using isWeaklyNegCircle_k4TwoNeg_of_triangle 0 3 1 s(0, 1)
        (by simp [k4TwoNeg, Graph.edgeSet_ofSimpleGraph])
        (by simp [k4TwoNeg, Graph.ofSimpleGraph_isLink])
        ((k4TwoNeg_posGraph_isLink_iff _ _ _).mpr ⟨rfl, by decide, by decide⟩)
        ((k4TwoNeg_posGraph_isLink_iff _ _ _).mpr ⟨rfl, by decide, by decide⟩)
        (by decide)
    · simpa [Sym2.eq_swap, Set.pair_comm] using
        isWeaklyNegCircle_k4TwoNeg_of_triangle 2 0 3 s(2, 3)
          (by simp [k4TwoNeg, Graph.edgeSet_ofSimpleGraph])
          (by simp [k4TwoNeg, Graph.ofSimpleGraph_isLink])
          ((k4TwoNeg_posGraph_isLink_iff _ _ _).mpr ⟨rfl, by decide, by decide⟩)
          ((k4TwoNeg_posGraph_isLink_iff _ _ _).mpr ⟨rfl, by decide, by decide⟩)
          (by decide)
    · simpa [Sym2.eq_swap, Set.pair_comm] using
        isWeaklyNegCircle_k4TwoNeg_of_triangle 2 1 3 s(2, 3)
          (by simp [k4TwoNeg, Graph.edgeSet_ofSimpleGraph])
          (by simp [k4TwoNeg, Graph.ofSimpleGraph_isLink])
          ((k4TwoNeg_posGraph_isLink_iff _ _ _).mpr ⟨rfl, by decide, by decide⟩)
          ((k4TwoNeg_posGraph_isLink_iff _ _ _).mpr ⟨rfl, by decide, by decide⟩)
          (by decide)

/-- The weakly negative circle packing number of `SignedGraph.k4TwoNeg` is `1`. -/
theorem weaklyNegPackingNum_k4TwoNeg : k4TwoNeg.weaklyNegPackingNum = 1 := by
  have h1 : k4TwoNeg.IsWeaklyNegCircle {s(0, 1), s(1, 2), s(0, 2)} :=
    (isWeaklyNegCircle_k4TwoNeg_iff _).mpr (Or.inl rfl)
  have hw_ge : 1 ≤ k4TwoNeg.weaklyNegPackingNum := by
    simpa using k4TwoNeg.card_le_weaklyNegPackingNum
      (F := {{s((0 : Fin 4), 1), s(1, 2), s(0, 2)}}) (by simpa) (by simp)
  obtain ⟨F, hF, hdisj, hcard⟩ := k4TwoNeg.exists_maximal_weaklyNegPacking
  have hw_le : k4TwoNeg.weaklyNegPackingNum ≤ 1 := by
    rw [← hcard]
    by_contra! hgt
    obtain ⟨C₁, hC₁F, C₂, hC₂F, hne⟩ := Finset.one_lt_card.mp hgt
    have hd : Disjoint C₁ C₂ := hdisj hC₁F hC₂F hne
    rcases (isWeaklyNegCircle_k4TwoNeg_iff C₁).mp (hF C₁ hC₁F) with rfl | rfl | rfl | rfl <;>
      rcases (isWeaklyNegCircle_k4TwoNeg_iff C₂).mp (hF C₂ hC₂F) with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact disjoint_left.mp hd (Or.inl rfl) (Or.inl rfl)
    · exact disjoint_left.mp hd (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
    · exact disjoint_left.mp hd (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
    · exact disjoint_left.mp hd (Or.inl rfl) (Or.inl rfl)
    · exact (hne rfl).elim
    · exact disjoint_left.mp hd (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))
    · exact disjoint_left.mp hd (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
    · exact disjoint_left.mp hd (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
    · exact disjoint_left.mp hd (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))
    · exact (hne rfl).elim
    · exact disjoint_left.mp hd (Or.inl rfl) (Or.inl rfl)
    · exact disjoint_left.mp hd (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
    · exact disjoint_left.mp hd (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
    · exact disjoint_left.mp hd (Or.inl rfl) (Or.inl rfl)
    · exact (hne rfl).elim
  omega

/-- The inclusterability index of `SignedGraph.k4TwoNeg` is `2`. -/
theorem inclusterabilityIndex_k4TwoNeg : k4TwoNeg.inclusterabilityIndex = 2 := by
  have hneg : k4TwoNeg.negEdgeSet = {s(0, 1), s(2, 3)} := by
    ext e
    simp only [mem_negEdgeSet_iff, mem_insert_iff, mem_singleton_iff]
    dsimp only [k4TwoNeg]
    constructor
    · rintro ⟨_, hsign⟩
      split_ifs at hsign with h
      exact h
    · rintro (rfl | rfl) <;> simp [Graph.edgeSet_ofSimpleGraph]
  have hQ_le : k4TwoNeg.inclusterabilityIndex ≤ 2 := by
    have hle := k4TwoNeg.inclusterabilityIndex_le_ncard_negEdgeSet
    rw [hneg, Set.ncard_insert_of_notMem (by decide), Set.ncard_singleton] at hle
    exact hle
  obtain ⟨P, hP⟩ := k4TwoNeg.exists_optimal_clustering
  have hT₁ : k4TwoNeg.IsWeaklyNegCircle {s(0, 1), s(1, 2), s(0, 2)} :=
    (isWeaklyNegCircle_k4TwoNeg_iff _).mpr (Or.inl rfl)
  have hT₂ : k4TwoNeg.IsWeaklyNegCircle {s(0, 1), s(1, 3), s(0, 3)} :=
    (isWeaklyNegCircle_k4TwoNeg_iff _).mpr (Or.inr (Or.inl rfl))
  have hT₃ : k4TwoNeg.IsWeaklyNegCircle {s(2, 3), s(0, 2), s(0, 3)} :=
    (isWeaklyNegCircle_k4TwoNeg_iff _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hQ_ge : 2 ≤ k4TwoNeg.inclusterabilityIndex := by
    by_contra! hlt
    rw [← hP] at hlt
    have hle1 : (k4TwoNeg.disagreeSet P).ncard ≤ 1 := by omega
    obtain ⟨e, hsub⟩ : ∃ e, k4TwoNeg.disagreeSet P ⊆ {e} := by
      rcases (Set.ncard_le_one (k4TwoNeg.finite_disagreeSet P)).mp hle1 |>
        fun h ↦ (Set.eq_empty_or_nonempty (k4TwoNeg.disagreeSet P)) with hem | ⟨e, he⟩
      · exact ⟨s(0, 1), hem ▸ Set.empty_subset _⟩
      · exact ⟨e, fun f hf ↦ by
          have := (Set.ncard_le_one (k4TwoNeg.finite_disagreeSet P)).mp hle1 f hf e he
          simp [this]⟩
    obtain ⟨e₁, he₁T, he₁P⟩ := hT₁.exists_mem_disagreeSet P
    obtain ⟨e₂, he₂T, he₂P⟩ := hT₂.exists_mem_disagreeSet P
    obtain ⟨e₃, he₃T, he₃P⟩ := hT₃.exists_mem_disagreeSet P
    have he₁ : e ∈ ({s(0, 1), s(1, 2), s(0, 2)} : Set (Sym2 (Fin 4))) :=
      (Set.mem_singleton_iff.mp (hsub he₁P)) ▸ he₁T
    have he₂ : e ∈ ({s(0, 1), s(1, 3), s(0, 3)} : Set (Sym2 (Fin 4))) :=
      (Set.mem_singleton_iff.mp (hsub he₂P)) ▸ he₂T
    have he₃ : e ∈ ({s(2, 3), s(0, 2), s(0, 3)} : Set (Sym2 (Fin 4))) :=
      (Set.mem_singleton_iff.mp (hsub he₃P)) ▸ he₃T
    simp only [mem_insert_iff, mem_singleton_iff] at he₁ he₂ he₃
    rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with h2 | h2 | h2 <;>
      rcases he₃ with h3 | h3 | h3
    all_goals revert h2 h3; decide
  omega

/-- The weakly negative circle count of `SignedGraph.k4TwoNeg` is `4`. -/
theorem weaklyNegCircleCount_k4TwoNeg : k4TwoNeg.weaklyNegCircleCount = 4 := by
  rw [weaklyNegCircleCount_def]
  have hset : {C : Set (Sym2 (Fin 4)) | k4TwoNeg.IsWeaklyNegCircle C} =
      {{s(0, 1), s(1, 2), s(0, 2)}, {s(0, 1), s(1, 3), s(0, 3)},
        {s(2, 3), s(0, 2), s(0, 3)}, {s(2, 3), s(1, 2), s(1, 3)}} := by
    ext C
    simpa [mem_insert_iff, mem_singleton_iff] using isWeaklyNegCircle_k4TwoNeg_iff C
  rw [hset]
  have h1 : ({s((0 : Fin 4), 1), s(1, 2), s(0, 2)} : Set (Sym2 (Fin 4))) ∉
      ({{s(0, 1), s(1, 3), s(0, 3)}, {s(2, 3), s(0, 2), s(0, 3)},
        {s(2, 3), s(1, 2), s(1, 3)}} : Set (Set (Sym2 (Fin 4)))) := by
    rintro (h | h | h)
    · have : s((1 : Fin 4), 2) ∈ ({s(0, 1), s(1, 3), s(0, 3)} : Set (Sym2 (Fin 4))) :=
        h ▸ by simp
      revert this; decide
    · have : s((0 : Fin 4), 1) ∈ ({s(2, 3), s(0, 2), s(0, 3)} : Set (Sym2 (Fin 4))) :=
        h ▸ by simp
      revert this; decide
    · have : s((0 : Fin 4), 1) ∈ ({s(2, 3), s(1, 2), s(1, 3)} : Set (Sym2 (Fin 4))) :=
        h ▸ by simp
      revert this; decide
  have h2 : ({s((0 : Fin 4), 1), s(1, 3), s(0, 3)} : Set (Sym2 (Fin 4))) ∉
      ({{s(2, 3), s(0, 2), s(0, 3)}, {s(2, 3), s(1, 2), s(1, 3)}} :
        Set (Set (Sym2 (Fin 4)))) := by
    rintro (h | h)
    · have : s((0 : Fin 4), 1) ∈ ({s(2, 3), s(0, 2), s(0, 3)} : Set (Sym2 (Fin 4))) :=
        h ▸ by simp
      revert this; decide
    · have : s((0 : Fin 4), 1) ∈ ({s(2, 3), s(1, 2), s(1, 3)} : Set (Sym2 (Fin 4))) :=
        h ▸ by simp
      revert this; decide
  have h3 : ({s((2 : Fin 4), 3), s(0, 2), s(0, 3)} : Set (Sym2 (Fin 4))) ∉
      ({{s(2, 3), s(1, 2), s(1, 3)}} : Set (Set (Sym2 (Fin 4)))) := by
    intro h
    have : s((0 : Fin 4), 2) ∈ ({s(2, 3), s(1, 2), s(1, 3)} : Set (Sym2 (Fin 4))) :=
      h ▸ by simp
    revert this; decide
  rw [Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2,
    Set.ncard_insert_of_notMem h3, Set.ncard_singleton]

/-- On `SignedGraph.k4TwoNeg`, `w = 1`, `Q = 2`, `t = 4`, and `w < Q < t`. -/
theorem k4TwoNeg_invariants :
    k4TwoNeg.weaklyNegPackingNum = 1 ∧
      k4TwoNeg.inclusterabilityIndex = 2 ∧
      k4TwoNeg.weaklyNegCircleCount = 4 ∧
      k4TwoNeg.weaklyNegPackingNum < k4TwoNeg.inclusterabilityIndex ∧
      k4TwoNeg.inclusterabilityIndex < k4TwoNeg.weaklyNegCircleCount := by
  have hw := weaklyNegPackingNum_k4TwoNeg
  have hQ := inclusterabilityIndex_k4TwoNeg
  have ht := weaklyNegCircleCount_k4TwoNeg
  omega

end K4Counterexample

/-! ### Vertex Intersections with Isolated Weakly Negative Circles -/

section VertexIntersection

variable {α : Type u} {β : Type v} {Sg : SignedGraph α β}

private theorem exists_takeUntil_first_mem {G : Graph α β} [DecidableEq α] {S : Set α}
    {x y : α} (p : G.Walk x y) (hex : ∃ w ∈ p.support, w ∈ S) :
    ∃ (a : α) (ha : a ∈ p.support), a ∈ S ∧
      ∀ w ∈ (p.takeUntil a ha).support, w ≠ a → w ∉ S := by
  induction p with
  | nil =>
    obtain ⟨w, hw, hwS⟩ := hex
    rw [Graph.Walk.support_nil, List.mem_singleton] at hw
    subst hw
    refine ⟨w, Graph.Walk.nil.start_mem_support, hwS, fun z hz hne ↦ ?_⟩
    rw [Graph.Walk.takeUntil_first, Graph.Walk.support_nil, List.mem_singleton] at hz
    exact (hne hz).elim
  | @cons x y z e h p' ih =>
    by_cases hxS : x ∈ S
    · exact ⟨x, (p'.cons e h).start_mem_support, hxS, fun w hw hwx ↦ by
        simp only [Graph.Walk.takeUntil_first, Graph.Walk.support_nil,
          List.mem_singleton] at hw
        exact (hwx hw).elim⟩
    · have hex' : ∃ w ∈ p'.support, w ∈ S := by
        obtain ⟨w, hw, hwS⟩ := hex
        simp only [Graph.Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact (hxS hwS).elim
        · exact ⟨w, hw, hwS⟩
      obtain ⟨a, ha, haS, hfirst⟩ := ih hex'
      have hxa : x ≠ a := fun heq ↦ hxS (heq ▸ haS)
      have ha_cons : a ∈ (Graph.Walk.cons e h p').support := by
        simp [Graph.Walk.support_cons, ha]
      refine ⟨a, ha_cons, haS, fun w hw hwa ↦ ?_⟩
      rw [Graph.Walk.takeUntil_cons_of_ne e h p' hxa ha_cons,
        Graph.Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact hxS
      · exact hfirst w hw hwa

private theorem false_of_pos_chord_of_disjoint_weaklyNegCircle
    {W : Set β} (hW : Sg.IsWeaklyNegCircle W)
    (hdisj : ∀ C', Sg.IsWeaklyNegCircle C' → C' ≠ W → Disjoint W C')
    {a b : α} (haW : a ∈ Sg.graph.circleVertexSet W) (hbW : b ∈ Sg.graph.circleVertexSet W)
    (hab : a ≠ b) {r : Sg.graph.Walk a b} (hr : r.IsPath)
    (hinter : ∀ w ∈ r.support, w ≠ a → w ≠ b → w ∉ Sg.graph.circleVertexSet W)
    (hr_disj : Disjoint {f | f ∈ r.edges} W)
    (hr_pos : ∀ f ∈ r.edges, Sg.sign f = .pos) : False := by
  obtain ⟨q₁, q₂, _, _, _, hunion, _, hC₁, hC₂⟩ :=
    hW.1.exists_theta_circles_of_chord haW hbW hab hr hinter hr_disj
  obtain ⟨eNeg, ⟨heNegW, heNeg_sign⟩, huniq⟩ := hW.2
  have hr_ne : r.edges ≠ [] := by
    simp only [ne_eq, Graph.Walk.edges_eq_nil]
    exact fun hnil ↦ hab hnil.eq
  obtain ⟨f₀, hf₀⟩ := List.exists_mem_of_ne_nil r.edges hr_ne
  have hf₀W : f₀ ∉ W := disjoint_left.mp hr_disj hf₀
  have check_branch : ∀ {q : Sg.graph.Walk a b}, {f | f ∈ q.edges} ⊆ W → eNeg ∈ q.edges →
      Sg.graph.IsCircle ({f | f ∈ q.edges} ∪ {f | f ∈ r.edges}) → False := by
    intro q hqW heNeg_q hC
    let W' : Set β := {f | f ∈ q.edges} ∪ {f | f ∈ r.edges}
    have hW' : Sg.IsWeaklyNegCircle W' := by
      refine ⟨hC, eNeg, ⟨Or.inl heNeg_q, heNeg_sign⟩, fun g ⟨hgW', hgneg⟩ ↦ ?_⟩
      rcases hgW' with hgq | hgr
      · exact huniq g ⟨hqW hgq, hgneg⟩
      · exact (Graph.Sign.pos_ne_neg ((hr_pos g hgr).symm.trans hgneg)).elim
    have hW'ne : W' ≠ W := fun heq ↦ hf₀W (heq ▸ Or.inr hf₀)
    exact disjoint_left.mp (hdisj W' hW' hW'ne) heNegW (Or.inl heNeg_q)
  have heNeg_union : eNeg ∈ {f | f ∈ q₁.edges} ∪ {f | f ∈ q₂.edges} := hunion ▸ heNegW
  rcases heNeg_union with heNeg_q₁ | heNeg_q₂
  · exact check_branch (hunion ▸ subset_union_left) heNeg_q₁ hC₁
  · exact check_branch (hunion ▸ subset_union_right) heNeg_q₂ hC₂

private theorem false_of_allPos_edge_start_notMem
    {W C : Set β} (hW : Sg.IsWeaklyNegCircle W)
    (hdisj : ∀ C', Sg.IsWeaklyNegCircle C' → C' ≠ W → Disjoint W C')
    (hCpos : Sg.IsAllPosCircle C)
    {e : β} {u₀ v₀ u v : α} (heC : e ∈ C)
    (hl : Sg.graph.IsLink e u₀ v₀) (hu₀W : u₀ ∉ Sg.graph.circleVertexSet W)
    (huW : u ∈ Sg.graph.circleVertexSet W) (huC : u ∈ Sg.graph.circleVertexSet C)
    (hvW : v ∈ Sg.graph.circleVertexSet W) (hvC : v ∈ Sg.graph.circleVertexSet C)
    (huv : u ≠ v) : False := by
  classical
  let S₀ : Set α := Sg.graph.circleVertexSet W
  obtain ⟨q₀, hq₀, -, hq₀_edges, hq₀_sup⟩ := hCpos.1.exists_isPath_split_of_mem heC hl
  have hu_q₀ : u ∈ q₀.support := (Set.ext_iff.mp hq₀_sup u).mpr huC
  have hv_q₀ : v ∈ q₀.support := (Set.ext_iff.mp hq₀_sup v).mpr hvC
  obtain ⟨a, ha_q₀, haW, ha_first⟩ := exists_takeUntil_first_mem q₀ ⟨u, hu_q₀, huW⟩
  let q₁ : Sg.graph.Walk u₀ a := q₀.takeUntil a ha_q₀
  have hq₁ : q₁.IsPath := hq₀.takeUntil ha_q₀
  have hu₀a : u₀ ≠ a := fun h ↦ hu₀W (h ▸ haW)
  have hq₁_len : 1 ≤ q₁.length :=
    Nat.pos_of_ne_zero fun hz ↦ hu₀a (Graph.Walk.eq_of_length_eq_zero hz)
  have hq₀_sup_eq :
      q₀.support = q₁.support ++ (q₀.dropUntil a ha_q₀).support.tail := by
    have h1 := congrArg Graph.Walk.support (q₀.takeUntil_append_dropUntil ha_q₀)
    rw [Graph.Walk.support_append] at h1
    exact h1.symm
  have hq_disj : q₁.support.Disjoint (q₀.dropUntil a ha_q₀).support.tail := by
    have hnodup := hq₀.support_nodup
    rw [hq₀_sup_eq] at hnodup
    exact List.disjoint_of_nodup_append hnodup
  let b : α := if u = a then v else u
  have hb_q₀ : b ∈ q₀.support := by dsimp [b]; split_ifs <;> assumption
  have hbW : b ∈ S₀ := by dsimp [b]; split_ifs <;> assumption
  have hba : b ≠ a := by
    dsimp [b]
    split_ifs with h
    · exact fun h' ↦ huv (h.trans h'.symm)
    · exact h
  have hb_tail : b ∈ (q₀.dropUntil a ha_q₀).support.tail := by
    rw [hq₀_sup_eq, List.mem_append] at hb_q₀
    exact hb_q₀.resolve_left fun hmem ↦ ha_first b hmem hba hbW
  have hb_drop : b ∈ (q₀.dropUntil a ha_q₀).support := List.mem_of_mem_tail hb_tail
  have ha_v₀ : a ≠ v₀ := by
    rintro rfl
    have hnil : q₀.dropUntil a ha_q₀ = .nil :=
      (Graph.Walk.isPath_iff_nil.mp (hq₀.dropUntil ha_q₀)).eq_nil
    rw [hnil, Graph.Walk.support_nil, List.tail_cons] at hb_tail
    simp at hb_tail
  obtain ⟨b', hb'W, hb'a, q₂, hq₂, hq₂_first, hq₂_sub_drop, hq₂_edges⟩ :
      ∃ b' : α, b' ∈ S₀ ∧ b' ≠ a ∧ ∃ q₂ : Sg.graph.Walk v₀ b',
        q₂.IsPath ∧ (∀ w ∈ q₂.support, w ≠ b' → w ∉ S₀) ∧
          q₂.support ⊆ (q₀.dropUntil a ha_q₀).support ∧
          q₂.edges ⊆ (q₀.dropUntil a ha_q₀).edges := by
    by_cases hv₀W : v₀ ∈ S₀
    · refine ⟨v₀, hv₀W, ha_v₀.symm, .nil, by simp, by simp, ?_, by simp⟩
      intro w hw
      simp only [Graph.Walk.support_nil, List.mem_singleton] at hw
      exact hw ▸ (q₀.dropUntil a ha_q₀).end_mem_support
    · let q₀_rev : Sg.graph.Walk v₀ a := (q₀.dropUntil a ha_q₀).reverse
      have hq₀_rev : q₀_rev.IsPath := (Graph.Walk.isPath_reverse _).mpr (hq₀.dropUntil ha_q₀)
      have hb_rev : b ∈ q₀_rev.support := by simpa [q₀_rev] using hb_drop
      obtain ⟨b', hb'_rev, hb'W, hb'_first⟩ :=
        exists_takeUntil_first_mem q₀_rev ⟨b, hb_rev, hbW⟩
      let q₂ : Sg.graph.Walk v₀ b' := q₀_rev.takeUntil b' hb'_rev
      have hb'a : b' ≠ a := by
        rintro rfl
        have hnil : q₀_rev.dropUntil b' hb'_rev = .nil :=
          (Graph.Walk.isPath_iff_nil.mp (hq₀_rev.dropUntil hb'_rev)).eq_nil
        have hq₂_eq : q₀_rev.takeUntil b' hb'_rev = q₀_rev := by
          have h := q₀_rev.takeUntil_append_dropUntil hb'_rev
          rw [hnil, Graph.Walk.append_nil] at h
          exact h
        have hb_mem_take : b ∈ (q₀_rev.takeUntil b' hb'_rev).support := by rwa [hq₂_eq]
        exact hb'_first b hb_mem_take hba hbW
      refine ⟨b', hb'W, hb'a, q₂, hq₀_rev.takeUntil hb'_rev, hb'_first, ?_, ?_⟩
      · intro w hw
        have hw' := q₀_rev.support_takeUntil_subset_support hb'_rev hw
        simpa [q₀_rev] using hw'
      · intro f hf
        have hf' := q₀_rev.edges_takeUntil_subset_edges hb'_rev hf
        simpa [q₀_rev] using hf'
  have ha_not_q₂ : a ∉ q₂.support := fun haq₂ ↦ hq₂_first a haq₂ hb'a.symm haW
  have hcons_path : (Graph.Walk.cons e hl q₂).IsPath := by
    rw [Graph.Walk.isPath_cons]
    refine ⟨hq₂, fun hu₀q₂ ↦ ?_⟩
    have hu₀_drop : u₀ ∈ (q₀.dropUntil a ha_q₀).support := hq₂_sub_drop hu₀q₂
    rw [Graph.Walk.mem_support_iff] at hu₀_drop
    exact hq_disj q₁.start_mem_support (hu₀_drop.resolve_left hu₀a)
  let r : Sg.graph.Walk a b' := q₁.reverse.append (Graph.Walk.cons e hl q₂)
  have hr_sup : r.support = q₁.reverse.support ++ q₂.support := by
    simp [r, Graph.Walk.support_append]
  have hr : r.IsPath := by
    rw [Graph.Walk.isPath_def, hr_sup]
    refine List.Nodup.append ((Graph.Walk.isPath_reverse q₁).mpr hq₁).support_nodup
      hq₂.support_nodup ?_
    rw [List.disjoint_iff_ne]
    rintro x hx₁ y hy₂ rfl
    have hx_q₁ : x ∈ q₁.support := by simpa using hx₁
    have hx_drop : x ∈ (q₀.dropUntil a ha_q₀).support := hq₂_sub_drop hy₂
    have hxa : x ≠ a := fun h ↦ ha_not_q₂ (h ▸ hy₂)
    rw [Graph.Walk.mem_support_iff] at hx_drop
    exact hq_disj hx_q₁ (hx_drop.resolve_left hxa)
  have hinter : ∀ w ∈ r.support, w ≠ a → w ≠ b' → w ∉ S₀ := by
    intro w hw hwa hwb'
    rw [hr_sup, List.mem_append] at hw
    rcases hw with hw₁ | hw₂
    · exact ha_first w (by simpa using hw₁) hwa
    · exact hq₂_first w hw₂ hwb'
  have hr_len : 2 ≤ r.length := by
    simp only [r, Graph.Walk.length_append, Graph.Walk.length_reverse, Graph.Walk.length_cons]
    omega
  have hr_disj : Disjoint {f | f ∈ r.edges} W :=
    hr.disjoint_edges_of_two_le_length hr_len hinter
  have hr_pos : ∀ f ∈ r.edges, Sg.sign f = .pos := by
    intro f hf
    have hfC : f ∈ C := by
      simp only [r, Graph.Walk.edges_append, Graph.Walk.edges_reverse, Graph.Walk.edges_cons,
        List.mem_append, List.mem_reverse, List.mem_cons] at hf
      have hq₀C : ∀ g ∈ q₀.edges, g ∈ C := fun g hg ↦
        ((Set.ext_iff.mp hq₀_edges g).mp hg).1
      rcases hf with hf₁ | rfl | hf₂
      · exact hq₀C f (q₀.edges_takeUntil_subset_edges ha_q₀ hf₁)
      · exact heC
      · exact hq₀C f (q₀.edges_dropUntil_subset_edges ha_q₀ (hq₂_edges hf₂))
    exact hCpos.2 f hfC
  exact false_of_pos_chord_of_disjoint_weaklyNegCircle hW hdisj haW hb'W hb'a.symm hr
    hinter hr_disj hr_pos

/-- If a weakly negative circle `W` in a loopless signed multigraph is edge-disjoint from every
other weakly negative circle, then `W` shares at most one vertex with every all-positive circle and
every other weakly negative circle. -/
theorem inter_circleVertexSet_subsingleton_of_disjoint_weaklyNegCircle
    [Sg.graph.Loopless] {W C : Set β} (hW : Sg.IsWeaklyNegCircle W)
    (hdisj : ∀ C', Sg.IsWeaklyNegCircle C' → C' ≠ W → Disjoint W C')
    (hC : Sg.IsAllPosCircle C ∨ (Sg.IsWeaklyNegCircle C ∧ C ≠ W)) :
    (Sg.graph.circleVertexSet W ∩ Sg.graph.circleVertexSet C).Subsingleton := by
  classical
  intro u ⟨huW, huC⟩ v ⟨hvW, hvC⟩
  by_contra huv
  rcases hC with hCpos | ⟨hCwn, hCne⟩
  · have hCne : C ≠ W := fun heq ↦ hW.not_isAllPosCircle (heq ▸ hCpos)
    have hnotSub : ¬ C ⊆ W := fun hsub ↦ hCne (hCpos.1.eq_of_subset hW.1 hsub)
    obtain ⟨e, heC, heW⟩ : ∃ e ∈ C, e ∉ W := by
      by_contra! hall
      exact hnotSub hall
    obtain ⟨u₀, v₀, hu₀v₀⟩ := Graph.exists_isLink_of_mem_edgeSet (hCpos.1.subset_edgeSet heC)
    by_cases hboth : u₀ ∈ Sg.graph.circleVertexSet W ∧ v₀ ∈ Sg.graph.circleVertexSet W
    · let r : Sg.graph.Walk u₀ v₀ := hu₀v₀.toWalk
      have hinter : ∀ w ∈ r.support, w ≠ u₀ → w ≠ v₀ → w ∉ Sg.graph.circleVertexSet W := by
        intro w hw hwu hwv
        simp only [r, Graph.IsLink.support_toWalk, List.mem_cons, List.not_mem_nil,
          or_false] at hw
        rcases hw with rfl | rfl
        · exact (hwu rfl).elim
        · exact (hwv rfl).elim
      have hr_disj : Disjoint {f | f ∈ r.edges} W := disjoint_left.mpr fun f hf hfW ↦
        heW ((by simpa [r] using hf : f = e) ▸ hfW)
      have hr_pos : ∀ f ∈ r.edges, Sg.sign f = .pos := fun f hf ↦
        (by simpa [r] using hf : f = e) ▸ hCpos.2 e heC
      exact false_of_pos_chord_of_disjoint_weaklyNegCircle hW hdisj hboth.1 hboth.2 hu₀v₀.ne
        (hu₀v₀.isPath_toWalk_iff.mpr hu₀v₀.ne) hinter hr_disj hr_pos
    · rw [not_and_or] at hboth
      rcases hboth with hu₀W | hv₀W
      · exact false_of_allPos_edge_start_notMem hW hdisj hCpos heC hu₀v₀ hu₀W
          huW huC hvW hvC huv
      · exact false_of_allPos_edge_start_notMem hW hdisj hCpos heC hu₀v₀.symm hv₀W
          huW huC hvW hvC huv
  · have hWC : Disjoint W C := hdisj C hCwn hCne
    obtain ⟨p₁, p₂, hp₁, hp₂, hdisjp, hunionp, -, -⟩ :=
      hCwn.1.exists_two_isPath_split huC hvC huv
    obtain ⟨eC, -, hCuniq⟩ := hCwn.2
    obtain ⟨p, hp, heC_not, hp_sub⟩ :
        ∃ p : Sg.graph.Walk u v, p.IsPath ∧ eC ∉ p.edges ∧ {f | f ∈ p.edges} ⊆ C := by
      by_cases he₁ : eC ∈ p₁.edges
      · exact ⟨p₂, hp₂, fun he₂ ↦ disjoint_left.mp hdisjp he₁ he₂, hunionp ▸ subset_union_right⟩
      · exact ⟨p₁, hp₁, he₁, hunionp ▸ subset_union_left⟩
    have hp_pos_disj : ∀ f ∈ p.edges, Sg.sign f = .pos ∧ f ∉ W := fun f hf ↦ by
      have hfC : f ∈ C := hp_sub hf
      have hfne : f ≠ eC := fun h ↦ heC_not (h ▸ hf)
      have hfpos : Sg.sign f = .pos :=
        Graph.Sign.eq_pos_iff_ne_neg.mpr fun hfneg ↦ hfne (hCuniq f ⟨hfC, hfneg⟩)
      exact ⟨hfpos, fun hfW ↦ disjoint_left.mp hWC hfW hfC⟩
    cases p with
    | nil => exact huv rfl
    | @cons _ y _ e₀ h₀ p' =>
      have hp' := (Graph.Walk.isPath_cons e₀ h₀ p').mp hp
      by_cases hyW : y ∈ Sg.graph.circleVertexSet W
      · let r : Sg.graph.Walk u y := h₀.toWalk
        have hinter : ∀ w ∈ r.support, w ≠ u → w ≠ y → w ∉ Sg.graph.circleVertexSet W := by
          intro w hw hwu hwy
          simp only [r, Graph.IsLink.support_toWalk, List.mem_cons, List.not_mem_nil,
            or_false] at hw
          rcases hw with rfl | rfl
          · exact (hwu rfl).elim
          · exact (hwy rfl).elim
        have hr_sub : ∀ f ∈ r.edges, f ∈ (Graph.Walk.cons e₀ h₀ p').edges := fun f hf ↦ by
          simp only [r, Graph.IsLink.edges_toWalk, List.mem_singleton] at hf
          simp [hf]
        exact false_of_pos_chord_of_disjoint_weaklyNegCircle hW hdisj huW hyW h₀.ne
          (h₀.isPath_toWalk_iff.mpr h₀.ne) hinter
          (disjoint_left.mpr fun f hf ↦ (hp_pos_disj f (hr_sub f hf)).2)
          fun f hf ↦ (hp_pos_disj f (hr_sub f hf)).1
      · obtain ⟨z, q', hq', hzW, hq'_int, hq'_sup, hq'_edg⟩ :=
          hp'.1.exists_initialSegment_to_set hvW
        let r : Sg.graph.Walk u z := Graph.Walk.cons e₀ h₀ q'
        have huz : u ≠ z := fun h ↦ hp'.2 (hq'_sup (h ▸ q'.end_mem_support))
        have hr : r.IsPath := (Graph.Walk.isPath_cons e₀ h₀ q').mpr
          ⟨hq', fun hm ↦ hp'.2 (hq'_sup hm)⟩
        have hinter : ∀ w ∈ r.support, w ≠ u → w ≠ z → w ∉ Sg.graph.circleVertexSet W := by
          intro w hw hwu hwz
          simp only [r, Graph.Walk.support_cons, List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact (hwu rfl).elim
          · by_cases hwy : w = y
            · exact hwy ▸ hyW
            · exact hq'_int w hw hwy hwz
        have hr_sub : ∀ f ∈ r.edges, f ∈ (Graph.Walk.cons e₀ h₀ p').edges := fun f hf ↦ by
          simp only [r, Graph.Walk.edges_cons, List.mem_cons] at hf ⊢
          exact hf.elim Or.inl fun hf' ↦ Or.inr (hq'_edg hf')
        exact false_of_pos_chord_of_disjoint_weaklyNegCircle hW hdisj huW hzW huz hr hinter
          (disjoint_left.mpr fun f hf ↦ (hp_pos_disj f (hr_sub f hf)).2)
          fun f hf ↦ (hp_pos_disj f (hr_sub f hf)).1

/-- Cardinality form of `inter_circleVertexSet_subsingleton_of_disjoint_weaklyNegCircle`:
if `W` is a weakly negative circle edge-disjoint from every other weakly negative circle in a
loopless signed multigraph, then `W` shares at most one vertex with every all-positive circle and
every other weakly negative circle. -/
theorem ncard_inter_circleVertexSet_le_one_of_disjoint_weaklyNegCircle
    [Sg.graph.Loopless] {W C : Set β} (hW : Sg.IsWeaklyNegCircle W)
    (hdisj : ∀ C', Sg.IsWeaklyNegCircle C' → C' ≠ W → Disjoint W C')
    (hC : Sg.IsAllPosCircle C ∨ (Sg.IsWeaklyNegCircle C ∧ C ≠ W)) :
    (Sg.graph.circleVertexSet W ∩ Sg.graph.circleVertexSet C).ncard ≤ 1 := by
  have hsub := inter_circleVertexSet_subsingleton_of_disjoint_weaklyNegCircle hW hdisj hC
  exact (Set.ncard_le_one hsub.finite).mpr hsub

end VertexIntersection

end SignedGraph

end Papers.«arxiv_2405_03114»
