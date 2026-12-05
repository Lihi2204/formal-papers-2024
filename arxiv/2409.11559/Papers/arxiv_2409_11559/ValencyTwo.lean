module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierrette Cassou-Noguès, Daniel Daigle,
   "Decorated trees", arXiv:2409.11559v1, https://arxiv.org/abs/2409.11559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2409_11559.Basic
public import Papers.arxiv_2409_11559.Defs
public import Papers.arxiv_2409_11559.Simplifications

import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-!
# Decorated Trees: Valency-Two Deletion and Determinant-Zero Characterization

This module formalizes the deletion of a vertex of valency $2$ in a decorated tree, proves the
invariance of cell multiplicities $N_w$, global multiplicity $M(\mathcal{T})$, and $F(\mathcal{T})$
under valency-two deletion, and characterizes determinant-zero edges between vertices under
standard Lean axioms, following Cassou-Noguès and Daigle (`arXiv:2409.11559v1`).

## Main declarations

* `Papers.arxiv_2409_11559.DecoratedTree.exists_neighbors_of_valency_eq_two`: existence of two
  distinct neighbors of any vertex of valency $2$.
* `Papers.arxiv_2409_11559.DecoratedTree.deleteValencyTwo`: deleting a vertex of valency $2$ and
  replacing its two incident edges by a single edge inheriting the outer endpoint decorations.
* `Papers.arxiv_2409_11559.DecoratedTree.mult_deleteValencyTwo`,
  `Papers.arxiv_2409_11559.DecoratedTree.M_deleteValencyTwo`,
  `Papers.arxiv_2409_11559.DecoratedTree.F_deleteValencyTwo`: invariance of $N_w$, $M$, and $F$
  under deleting a vertex of valency $2$.
* `Papers.arxiv_2409_11559.DecoratedTree.adjDet_eq_zero_iff`: characterization
  $\det(e) = 0 \iff (q_1, q_2) = (Q_2, Q_1) \lor (q_1, q_2) = (-Q_2, -Q_1)$ for vertex-vertex edges.

## Source correspondence

* Deleting a vertex of valency $2$ and invariance of $M$ and $F$ —
  `DecoratedTree.deleteValencyTwo`, `DecoratedTree.mult_deleteValencyTwo`,
  `DecoratedTree.M_deleteValencyTwo`, `DecoratedTree.F_deleteValencyTwo`
* Determinant-zero characterization on vertex-vertex edges — `DecoratedTree.adjDet_eq_zero_iff`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_11559

universe u

namespace DecoratedTree

private theorem sym2_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro a b h
  induction a with | h a₁ a₂ =>
  induction b with | h b₁ b₂ =>
  simp only [Sym2.map_mk, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hf h1, hf h2]
  · rw [hf h1, hf h2, Sym2.eq_swap]

/-! ### Deleting a vertex of valency `2` -/

section ValencyTwoDeletion

private theorem mem_support_append_iff {X : Type*} {G : SimpleGraph X} {a b c : X}
    (p : G.Walk a b) (q : G.Walk b c) (u : X) :
    u ∈ (p.append q).support ↔ u ∈ p.support ∨ u ∈ q.support := by
  rw [SimpleGraph.Walk.support_append, List.mem_append]
  refine ⟨fun h ↦ h.elim Or.inl (fun ht ↦ Or.inr (List.mem_of_mem_tail ht)), ?_⟩
  rintro (hp | hq)
  · exact Or.inl hp
  · cases q with
    | nil =>
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq
      exact Or.inl (hq ▸ p.end_mem_support)
    | cons _ r =>
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hq
      exact hq.elim (fun hb ↦ Or.inl (hb ▸ p.end_mem_support)) Or.inr

variable {V A : Type u} [Fintype V] [Fintype A]

private theorem not_adj_of_adj_common (T : DecoratedTree V A) {a b c : V ⊕ A}
    (hab : T.graph.Adj a b) (hbc : T.graph.Adj b c) (hac_ne : a ≠ c) :
    ¬T.graph.Adj a c := by
  intro hac
  have hp₁ : (SimpleGraph.Walk.cons hab (.cons hbc .nil)).IsPath := by
    rw [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.cons_isPath_iff]
    exact ⟨⟨.nil, by simp [hbc.ne]⟩, by simp [hab.ne, hac_ne]⟩
  have hp₂ : (SimpleGraph.Walk.cons hac .nil).IsPath :=
    (SimpleGraph.Walk.cons_isPath_iff hac .nil).mpr ⟨.nil, by simp [hac.ne]⟩
  have hlen := congrArg SimpleGraph.Walk.length
    ((T.uniquePath_eq_of_isPath hp₁).symm.trans (T.uniquePath_eq_of_isPath hp₂))
  simp at hlen

/-- Every vertex of valency `2` has two distinct neighbors in `T`. -/
theorem exists_neighbors_of_valency_eq_two (T : DecoratedTree V A) {v : V}
    (hv : T.valency (.inl v) = 2) :
    ∃ u₁ u₂ : V ⊕ A, T.graph.Adj u₁ (.inl v) ∧ T.graph.Adj (.inl v) u₂ ∧ u₁ ≠ u₂ := by
  rw [T.valency_eq_ncard_neighborSet, Set.ncard_eq_two] at hv
  obtain ⟨u₁, u₂, hne, heq⟩ := hv
  have h₁ : u₁ ∈ T.graph.neighborSet (.inl v) := by simp [heq]
  have h₂ : u₂ ∈ T.graph.neighborSet (.inl v) := by simp [heq]
  exact ⟨u₁, u₂, h₁.symm, h₂, hne⟩

private theorem adj_of_valency_eq_two (T : DecoratedTree V A) {v : V} {u₁ u₂ : V ⊕ A}
    (hv : T.valency (.inl v) = 2) (h₁ : T.graph.Adj u₁ (.inl v))
    (h₂ : T.graph.Adj (.inl v) u₂) (hne : u₁ ≠ u₂) (z : V ⊕ A) :
    T.graph.Adj (.inl v) z ↔ z = u₁ ∨ z = u₂ := by
  have heq : T.graph.neighborSet (.inl v) = {u₁, u₂} := by
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro w (rfl | rfl) <;> [exact h₁.symm; exact h₂]
    · rw [Set.ncard_pair hne, ← T.valency_eq_ncard_neighborSet, hv]
  change z ∈ T.graph.neighborSet (.inl v) ↔ _
  rw [heq]; simp

private def valencyTwoGraph (T : DecoratedTree V A) (v : V) (u₁ u₂ : V ⊕ A) (hne : u₁ ≠ u₂) :
    SimpleGraph ({ w : V // w ≠ v } ⊕ A) where
  Adj x y :=
    T.graph.Adj (Sum.map Subtype.val id x) (Sum.map Subtype.val id y) ∨
      (Sum.map Subtype.val id x = u₁ ∧ Sum.map Subtype.val id y = u₂) ∨
      (Sum.map Subtype.val id x = u₂ ∧ Sum.map Subtype.val id y = u₁)
  symm := ⟨fun _ _ h ↦ by
    rcases h with hT | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl hT.symm
    · exact Or.inr (Or.inr ⟨hy, hx⟩)
    · exact Or.inr (Or.inl ⟨hy, hx⟩)⟩
  loopless := ⟨fun x h ↦ by
    rcases h with hT | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact hT.ne rfl
    · exact hne (hx.symm.trans hy)
    · exact hne (hy.symm.trans hx)⟩

private noncomputable def valencyTwoDec (T : DecoratedTree V A) {v : V} {u₁ u₂ : V ⊕ A}
    (h₁ : T.graph.Adj u₁ (.inl v)) (h₂ : T.graph.Adj (.inl v) u₂) (hne : u₁ ≠ u₂)
    (x y : { w : V // w ≠ v } ⊕ A) (h : (T.valencyTwoGraph v u₁ u₂ hne).Adj x y) : ℤ := by
  classical
  exact if hnew₁ : Sum.map Subtype.val id x = u₁ ∧ Sum.map Subtype.val id y = u₂ then
    T.adjDec h₁
  else if hnew₂ : Sum.map Subtype.val id x = u₂ ∧ Sum.map Subtype.val id y = u₁ then
    T.adjDec h₂.symm
  else
    T.adjDec (h.elim id fun h0 ↦
      h0.elim (fun h1' ↦ (hnew₁ h1').elim) (fun h2' ↦ (hnew₂ h2').elim))

private theorem valencyTwoDec_old (T : DecoratedTree V A) {v : V} {u₁ u₂ : V ⊕ A}
    (h₁ : T.graph.Adj u₁ (.inl v)) (h₂ : T.graph.Adj (.inl v) u₂) (hne : u₁ ≠ u₂)
    {x y : { w : V // w ≠ v } ⊕ A} (h : (T.valencyTwoGraph v u₁ u₂ hne).Adj x y)
    (hT : T.graph.Adj (Sum.map Subtype.val id x) (Sum.map Subtype.val id y)) :
    T.valencyTwoDec h₁ h₂ hne x y h = T.adjDec hT := by
  have hn1 : ¬(Sum.map Subtype.val id x = u₁ ∧ Sum.map Subtype.val id y = u₂) :=
    fun ⟨hx, hy⟩ ↦ not_adj_of_adj_common T h₁ h₂ hne (hx ▸ hy ▸ hT)
  have hn2 : ¬(Sum.map Subtype.val id x = u₂ ∧ Sum.map Subtype.val id y = u₁) :=
    fun ⟨hx, hy⟩ ↦ not_adj_of_adj_common T h₂.symm h₁.symm hne.symm (hx ▸ hy ▸ hT)
  simp only [valencyTwoDec, hn1, hn2, ↓reduceDIte]

private theorem valencyTwoDec_new_left (T : DecoratedTree V A) {v : V} {u₁ u₂ : V ⊕ A}
    (h₁ : T.graph.Adj u₁ (.inl v)) (h₂ : T.graph.Adj (.inl v) u₂) (hne : u₁ ≠ u₂)
    {x y : { w : V // w ≠ v } ⊕ A} (h : (T.valencyTwoGraph v u₁ u₂ hne).Adj x y)
    (hx : Sum.map Subtype.val id x = u₁) (hy : Sum.map Subtype.val id y = u₂) :
    T.valencyTwoDec h₁ h₂ hne x y h = T.adjDec h₁ := by
  simp [valencyTwoDec, hx, hy]

private theorem valencyTwoDec_new_right (T : DecoratedTree V A) {v : V} {u₁ u₂ : V ⊕ A}
    (h₁ : T.graph.Adj u₁ (.inl v)) (h₂ : T.graph.Adj (.inl v) u₂) (hne : u₁ ≠ u₂)
    {x y : { w : V // w ≠ v } ⊕ A} (h : (T.valencyTwoGraph v u₁ u₂ hne).Adj x y)
    (hx : Sum.map Subtype.val id x = u₂) (hy : Sum.map Subtype.val id y = u₁) :
    T.valencyTwoDec h₁ h₂ hne x y h = T.adjDec h₂.symm := by
  have hn1 : ¬(u₂ = u₁) := hne.symm
  simp [valencyTwoDec, hx, hy, hn1]

private noncomputable def valencyTwoNbEquiv (T : DecoratedTree V A) {v : V} {u₁ u₂ : V ⊕ A}
    (hv : T.valency (.inl v) = 2) (h₁ : T.graph.Adj u₁ (.inl v))
    (h₂ : T.graph.Adj (.inl v) u₂) (hne : u₁ ≠ u₂) (x : { w : V // w ≠ v } ⊕ A) :
    { y : { w : V // w ≠ v } ⊕ A // (T.valencyTwoGraph v u₁ u₂ hne).Adj x y } ≃
      { z : V ⊕ A // T.graph.Adj (Sum.map Subtype.val id x) z } := by
  classical
  let ι : { w : V // w ≠ v } ⊕ A → V ⊕ A := Sum.map Subtype.val id
  have hι : Function.Injective ι := Subtype.val_injective.sumMap Function.injective_id
  refine
    { toFun := fun y ↦
        if hT : T.graph.Adj (Sum.map Subtype.val id x) (Sum.map Subtype.val id y.1) then
          ⟨Sum.map Subtype.val id y.1, hT⟩
        else ⟨.inl v, y.2.elim (fun hT' ↦ (hT hT').elim)
          (fun h0 ↦ h0.elim (fun ⟨hx, _⟩ ↦ hx ▸ h₁) (fun ⟨hx, _⟩ ↦ hx ▸ h₂.symm))⟩
      invFun := fun z ↦
        if hz : z.1 ≠ .inl v then
          ⟨liftNeVert z.1 hz, Or.inl (by rw [liftNeVert_spec]; exact z.2)⟩
        else if hx₁ : Sum.map Subtype.val id x = u₁ then
          ⟨liftNeVert u₂ h₂.ne.symm, Or.inr (Or.inl ⟨hx₁, liftNeVert_spec _ _⟩)⟩
        else
          ⟨liftNeVert u₁ h₁.ne, Or.inr (Or.inr ⟨by
            have hadj_v : T.graph.Adj (.inl v) (Sum.map Subtype.val id x) :=
              ((not_ne_iff.mp hz) ▸ z.2).symm
            exact ((T.adj_of_valency_eq_two hv h₁ h₂ hne _).mp hadj_v).elim
              (fun h_eq ↦ (hx₁ h_eq).elim) id, liftNeVert_spec _ _⟩)⟩
      left_inv := fun y ↦ ?_
      right_inv := fun z ↦ ?_ }
  · apply Subtype.ext; apply hι
    dsimp only [ι]
    by_cases hT : T.graph.Adj (Sum.map Subtype.val id x) (Sum.map Subtype.val id y.1)
    · have hne_v : Sum.map Subtype.val id y.1 ≠ .inl v := pendingVert_ne y.1
      simp [hT, hne_v, liftNeVert_spec]
    · simp only [hT, ↓reduceDIte, ne_eq, not_true_eq_false]
      rcases y.2 with hT' | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact (hT hT').elim
      · simp [hx, liftNeVert_spec, hy]
      · have hn1 : ¬(u₂ = u₁) := hne.symm
        simp [hx, hn1, liftNeVert_spec, hy]
  · apply Subtype.ext
    by_cases hz : z.1 ≠ .inl v
    · simp [hz, liftNeVert_spec, z.2]
    · have hz_eq : z.1 = .inl v := not_ne_iff.mp hz
      by_cases hx₁ : Sum.map Subtype.val id x = u₁
      · simp [hz_eq, hx₁, liftNeVert_spec, not_adj_of_adj_common T h₁ h₂ hne]
      · have hx₂ : Sum.map Subtype.val id x = u₂ :=
          ((T.adj_of_valency_eq_two hv h₁ h₂ hne _).mp ((hz_eq ▸ z.2).symm)).elim
            (fun h_eq ↦ (hx₁ h_eq).elim) id
        have hnT : ¬T.graph.Adj (Sum.map Subtype.val id x) u₁ :=
          hx₂ ▸ not_adj_of_adj_common T h₂.symm h₁.symm hne.symm
        simp [hz_eq, hx₁, liftNeVert_spec, hnT]

private theorem valencyTwoDec_nbEquiv (T : DecoratedTree V A) {v : V} {u₁ u₂ : V ⊕ A}
    (hv : T.valency (.inl v) = 2) (h₁ : T.graph.Adj u₁ (.inl v))
    (h₂ : T.graph.Adj (.inl v) u₂) (hne : u₁ ≠ u₂) (x : { w : V // w ≠ v } ⊕ A)
    (y : { y : { w : V // w ≠ v } ⊕ A // (T.valencyTwoGraph v u₁ u₂ hne).Adj x y }) :
    T.valencyTwoDec h₁ h₂ hne x y.1 y.2 =
      T.adjDec (T.valencyTwoNbEquiv hv h₁ h₂ hne x y).2 := by
  by_cases hT : T.graph.Adj (Sum.map Subtype.val id x) (Sum.map Subtype.val id y.1)
  · rw [T.valencyTwoDec_old h₁ h₂ hne y.2 hT]
    exact adjDec_congr T rfl (by simp [valencyTwoNbEquiv, hT]) hT _
  · rcases y.2 with hT' | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact (hT hT').elim
    · rw [T.valencyTwoDec_new_left h₁ h₂ hne y.2 hx hy]
      exact adjDec_congr T hx.symm (by simp [valencyTwoNbEquiv, hT]) h₁ _
    · rw [T.valencyTwoDec_new_right h₁ h₂ hne y.2 hx hy]
      exact adjDec_congr T hx.symm (by simp [valencyTwoNbEquiv, hT]) h₂.symm _

private noncomputable def valencyTwoExpandStep (T : DecoratedTree V A) {v : V} {u₁ u₂ : V ⊕ A}
    (h₁ : T.graph.Adj u₁ (.inl v)) (h₂ : T.graph.Adj (.inl v) u₂) (hne : u₁ ≠ u₂)
    {x y : { w : V // w ≠ v } ⊕ A} (h : (T.valencyTwoGraph v u₁ u₂ hne).Adj x y) :
    T.graph.Walk (Sum.map Subtype.val id x) (Sum.map Subtype.val id y) := by
  classical
  exact if hT : T.graph.Adj (Sum.map Subtype.val id x) (Sum.map Subtype.val id y) then
    .cons hT .nil
  else if hnew₁ : Sum.map Subtype.val id x = u₁ ∧ Sum.map Subtype.val id y = u₂ then
    .cons (hnew₁.1 ▸ h₁) (.cons (hnew₁.2 ▸ h₂) .nil)
  else
    have hnew₂ : Sum.map Subtype.val id x = u₂ ∧ Sum.map Subtype.val id y = u₁ :=
      h.elim (fun hT' ↦ (hT hT').elim) (fun h0 ↦ h0.elim (fun h1' ↦ (hnew₁ h1').elim) id)
    .cons (hnew₂.1 ▸ h₂.symm) (.cons (hnew₂.2 ▸ h₁.symm) .nil)

private theorem valencyTwoExpandStep_old (T : DecoratedTree V A) {v : V} {u₁ u₂ : V ⊕ A}
    (h₁ : T.graph.Adj u₁ (.inl v)) (h₂ : T.graph.Adj (.inl v) u₂) (hne : u₁ ≠ u₂)
    {x y : { w : V // w ≠ v } ⊕ A} (h : (T.valencyTwoGraph v u₁ u₂ hne).Adj x y)
    (hT : T.graph.Adj (Sum.map Subtype.val id x) (Sum.map Subtype.val id y)) :
    (T.valencyTwoExpandStep h₁ h₂ hne h).edges =
      [s(Sum.map Subtype.val id x, Sum.map Subtype.val id y)] ∧
      (T.valencyTwoExpandStep h₁ h₂ hne h).support =
        [Sum.map Subtype.val id x, Sum.map Subtype.val id y] := by
  simp [valencyTwoExpandStep, hT]

private theorem valencyTwoExpandStep_new_left (T : DecoratedTree V A) {v : V} {u₁ u₂ : V ⊕ A}
    (h₁ : T.graph.Adj u₁ (.inl v)) (h₂ : T.graph.Adj (.inl v) u₂) (hne : u₁ ≠ u₂)
    {x y : { w : V // w ≠ v } ⊕ A} (h : (T.valencyTwoGraph v u₁ u₂ hne).Adj x y)
    (hx : Sum.map Subtype.val id x = u₁) (hy : Sum.map Subtype.val id y = u₂) :
    (T.valencyTwoExpandStep h₁ h₂ hne h).edges = [s(u₁, .inl v), s(.inl v, u₂)] ∧
      (T.valencyTwoExpandStep h₁ h₂ hne h).support = [u₁, .inl v, u₂] := by
  have hnT : ¬T.graph.Adj (Sum.map Subtype.val id x) (Sum.map Subtype.val id y) := by
    rw [hx, hy]; exact not_adj_of_adj_common T h₁ h₂ hne
  dsimp only [valencyTwoExpandStep]
  cases hx; cases hy
  simp [hnT]

private theorem valencyTwoExpandStep_new_right (T : DecoratedTree V A) {v : V} {u₁ u₂ : V ⊕ A}
    (h₁ : T.graph.Adj u₁ (.inl v)) (h₂ : T.graph.Adj (.inl v) u₂) (hne : u₁ ≠ u₂)
    {x y : { w : V // w ≠ v } ⊕ A} (h : (T.valencyTwoGraph v u₁ u₂ hne).Adj x y)
    (hx : Sum.map Subtype.val id x = u₂) (hy : Sum.map Subtype.val id y = u₁) :
    (T.valencyTwoExpandStep h₁ h₂ hne h).edges = [s(u₂, .inl v), s(.inl v, u₁)] ∧
      (T.valencyTwoExpandStep h₁ h₂ hne h).support = [u₂, .inl v, u₁] := by
  have hnT : ¬T.graph.Adj (Sum.map Subtype.val id x) (Sum.map Subtype.val id y) := by
    rw [hx, hy]; exact not_adj_of_adj_common T h₂.symm h₁.symm hne.symm
  have hn1 : ¬(u₂ = u₁) := hne.symm
  dsimp only [valencyTwoExpandStep]
  cases hx; cases hy
  simp [hnT, hn1]

private noncomputable def valencyTwoExpandWalk (T : DecoratedTree V A) {v : V} {u₁ u₂ : V ⊕ A}
    (h₁ : T.graph.Adj u₁ (.inl v)) (h₂ : T.graph.Adj (.inl v) u₂) (hne : u₁ ≠ u₂) :
    ∀ {x y : { w : V // w ≠ v } ⊕ A},
      (T.valencyTwoGraph v u₁ u₂ hne).Walk x y →
        T.graph.Walk (Sum.map Subtype.val id x) (Sum.map Subtype.val id y)
  | _, _, .nil => .nil
  | _, _, .cons h q =>
      (T.valencyTwoExpandStep h₁ h₂ hne h).append (T.valencyTwoExpandWalk h₁ h₂ hne q)

private theorem valencyTwoExpandWalk_isPath_of_isTrail (T : DecoratedTree V A) {v : V}
    {u₁ u₂ : V ⊕ A} (h₁ : T.graph.Adj u₁ (.inl v)) (h₂ : T.graph.Adj (.inl v) u₂)
    (hne : u₁ ≠ u₂) {x y : { w : V // w ≠ v } ⊕ A}
    {p : (T.valencyTwoGraph v u₁ u₂ hne).Walk x y} (hp : p.IsTrail) :
    (T.valencyTwoExpandWalk h₁ h₂ hne p).IsPath := by
  rw [← isTrail_iff_isPath_of_isAcyclic T.isAcyclic, SimpleGraph.Walk.isTrail_def]
  let ι : { w : V // w ≠ v } ⊕ A → V ⊕ A := Sum.map Subtype.val id
  have hι : Function.Injective ι := Subtype.val_injective.sumMap Function.injective_id
  let e_new := s(liftNeVert u₁ h₁.ne, liftNeVert u₂ h₂.ne.symm)
  have hmem_step : ∀ {a b : { w : V // w ≠ v } ⊕ A}
      (hadj : (T.valencyTwoGraph v u₁ u₂ hne).Adj a b) (e : Sym2 (V ⊕ A)),
      e ∈ (T.valencyTwoExpandStep h₁ h₂ hne hadj).edges →
        (e = Sym2.map ι s(a, b) ∧ Sum.inl v ∉ e ∧ s(a, b) ≠ e_new) ∨
        (s(a, b) = e_new ∧ Sum.inl v ∈ e) := by
    intro a b hadj e he
    have hadj₀ := hadj
    rcases hadj₀ with hT | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [(T.valencyTwoExpandStep_old h₁ h₂ hne hadj hT).1, List.mem_singleton] at he
      refine Or.inl ⟨he, ?_, fun heq_e ↦ ?_⟩
      · rw [he, Sym2.mem_iff]
        rintro (h0 | h0) <;> [exact pendingVert_ne a h0.symm; exact pendingVert_ne b h0.symm]
      · have hmap := congrArg (Sym2.map ι) heq_e
        simp only [ι, e_new, Sym2.map_mk, liftNeVert_spec, Sym2.eq_iff] at hmap
        rcases hmap with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact not_adj_of_adj_common T h₁ h₂ hne (ha ▸ hb ▸ hT)
        · exact not_adj_of_adj_common T h₂.symm h₁.symm hne.symm (ha ▸ hb ▸ hT)
    · rw [(T.valencyTwoExpandStep_new_left h₁ h₂ hne hadj ha hb).1] at he
      refine Or.inr ⟨sym2_map_injective hι (by simp [ι, e_new, liftNeVert_spec, ha, hb]), ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp
    · rw [(T.valencyTwoExpandStep_new_right h₁ h₂ hne hadj ha hb).1] at he
      refine Or.inr ⟨sym2_map_injective hι
        (by simp [ι, e_new, liftNeVert_spec, ha, hb, Sym2.eq_swap]), ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp
  have hstep_nodup : ∀ {a b : { w : V // w ≠ v } ⊕ A}
      (hadj : (T.valencyTwoGraph v u₁ u₂ hne).Adj a b),
      (T.valencyTwoExpandStep h₁ h₂ hne hadj).edges.Nodup := by
    intro a b hadj
    have he₁₂ : (s(u₁, .inl v) : Sym2 (V ⊕ A)) ≠ s(.inl v, u₂) := fun heq ↦
      (Sym2.eq_iff.mp heq).elim (fun ⟨h0, _⟩ ↦ h₁.ne h0) (fun ⟨h0, _⟩ ↦ hne h0)
    have he₂₁ : (s(u₂, .inl v) : Sym2 (V ⊕ A)) ≠ s(.inl v, u₁) := fun heq ↦
      (Sym2.eq_iff.mp heq).elim (fun ⟨h0, _⟩ ↦ h₂.symm.ne h0) (fun ⟨h0, _⟩ ↦ hne.symm h0)
    have hadj₀ := hadj
    rcases hadj₀ with hT | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [(T.valencyTwoExpandStep_old h₁ h₂ hne hadj hT).1]; simp
    · rw [(T.valencyTwoExpandStep_new_left h₁ h₂ hne hadj ha hb).1]; simp [he₁₂]
    · rw [(T.valencyTwoExpandStep_new_right h₁ h₂ hne hadj ha hb).1]; simp [he₂₁]
  induction p with
  | nil => simp [valencyTwoExpandWalk]
  | @cons a b c hadj q ih =>
    have hnd := hp.edges_nodup
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
    rw [valencyTwoExpandWalk, SimpleGraph.Walk.edges_append, List.nodup_append]
    refine ⟨hstep_nodup hadj, ih ⟨hnd.2⟩, fun e he₁ _ he₂ heq ↦ ?_⟩
    subst heq
    have hmem_q : ∀ {w z : { w : V // w ≠ v } ⊕ A}
        (r : (T.valencyTwoGraph v u₁ u₂ hne).Walk w z),
        e ∈ (T.valencyTwoExpandWalk h₁ h₂ hne r).edges →
          ∃ d ∈ r.edges, (e = Sym2.map ι d ∧ Sum.inl v ∉ e ∧ d ≠ e_new) ∨
            (d = e_new ∧ Sum.inl v ∈ e) := by
      intro w z r
      induction r with
      | nil => simp [valencyTwoExpandWalk]
      | @cons w₁ w₂ w₃ hr r' ihr =>
        rw [valencyTwoExpandWalk, SimpleGraph.Walk.edges_append, List.mem_append]
        exact fun h0 ↦ h0.elim (fun h_hd ↦ ⟨s(w₁, w₂), List.mem_cons_self, hmem_step hr e h_hd⟩)
          (fun h_tl ↦ let ⟨d, hd_mem, hd_prop⟩ := ihr h_tl
            ⟨d, List.mem_cons_of_mem _ hd_mem, hd_prop⟩)
    obtain ⟨d, hd_mem, hd_prop⟩ := hmem_q q he₂
    rcases hmem_step hadj e he₁ with ⟨he_eq, hv_not, _⟩ | ⟨hs_eq, hv_in⟩ <;>
      rcases hd_prop with ⟨hd_eq, hv_not', _⟩ | ⟨hd_eq, hv_in'⟩
    · exact hnd.1 ((sym2_map_injective hι (he_eq.symm.trans hd_eq)) ▸ hd_mem)
    · exact hv_not hv_in'
    · exact hv_not' hv_in
    · exact hnd.1 (hs_eq.trans hd_eq.symm ▸ hd_mem)

private theorem valencyTwoGraph_is_tree (T : DecoratedTree V A) {v : V} {u₁ u₂ : V ⊕ A}
    (hv : T.valency (.inl v) = 2) (h₁ : T.graph.Adj u₁ (.inl v))
    (h₂ : T.graph.Adj (.inl v) u₂) (hne : u₁ ≠ u₂) :
    ∀ x y : { w : V // w ≠ v } ⊕ A,
      ∃! p : (T.valencyTwoGraph v u₁ u₂ hne).Walk x y, p.IsPath := by
  let ι : { w : V // w ≠ v } ⊕ A → V ⊕ A := Sum.map Subtype.val id
  have hι : Function.Injective ι := Subtype.val_injective.sumMap Function.injective_id
  rw [existsUnique_isPath_iff_preconnected_and_isAcyclic]
  refine ⟨?_, fun x c hc ↦ ?_⟩
  · have hreach : ∀ (n : ℕ) (a b : V ⊕ A) (p : T.graph.Walk a b), p.IsPath → p.length ≤ n →
        ∀ (x y : { w : V // w ≠ v } ⊕ A), ι x = a → ι y = b →
          (T.valencyTwoGraph v u₁ u₂ hne).Reachable x y := by
      intro n
      induction n with
      | zero =>
        intro a b p _ hlen x y hx hy
        have hnil : p.Nil := SimpleGraph.Walk.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
        exact hι (hx.trans (hnil.eq.trans hy.symm)) ▸ SimpleGraph.Reachable.refl x
      | succ n ih =>
        intro a b p hp hlen x y hx hy
        cases p with
        | nil => exact hι (hx.trans hy.symm) ▸ SimpleGraph.Reachable.refl x
        | @cons _ w _ hadj₁ q =>
          rw [SimpleGraph.Walk.cons_isPath_iff] at hp
          by_cases hw : w ≠ .inl v
          · let w' := liftNeVert w hw
            have hadj' : (T.valencyTwoGraph v u₁ u₂ hne).Adj x w' := Or.inl (by
              change T.graph.Adj (ι x) (Sum.map Subtype.val id w')
              rw [hx, liftNeVert_spec]; exact hadj₁)
            exact hadj'.reachable.trans (ih w b q hp.1 (by
              rw [SimpleGraph.Walk.length_cons] at hlen; omega) w' y (liftNeVert_spec w hw) hy)
          · have hw_eq : w = .inl v := not_ne_iff.mp hw
            subst hw_eq
            cases q with
            | nil => exact (pendingVert_ne y hy).elim
            | @cons _ z _ hadj₂ r =>
              have hxr := hp.2
              rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hxr
              rw [SimpleGraph.Walk.cons_isPath_iff] at hp
              have hx_nb := (T.adj_of_valency_eq_two hv h₁ h₂ hne _).mp (hx ▸ hadj₁.symm)
              have hz_nb := (T.adj_of_valency_eq_two hv h₁ h₂ hne _).mp hadj₂
              have hxz_ne : ι x ≠ z := fun heq ↦ hxr.2 ((hx.symm.trans heq) ▸ r.start_mem_support)
              have hz_ne_v : z ≠ .inl v := hadj₂.ne.symm
              let z' := liftNeVert z hz_ne_v
              have hadj' : (T.valencyTwoGraph v u₁ u₂ hne).Adj x z' := by
                rcases hx_nb with hx_eq | hx_eq <;> rcases hz_nb with hz_eq | hz_eq
                · exact (hxz_ne (hx_eq.trans hz_eq.symm)).elim
                · exact Or.inr (Or.inl ⟨hx_eq, (liftNeVert_spec z hz_ne_v).trans hz_eq⟩)
                · exact Or.inr (Or.inr ⟨hx_eq, (liftNeVert_spec z hz_ne_v).trans hz_eq⟩)
                · exact (hxz_ne (hx_eq.trans hz_eq.symm)).elim
              exact hadj'.reachable.trans (ih z b r hp.1.1 (by
                simp only [SimpleGraph.Walk.length_cons] at hlen; omega)
                z' y (liftNeVert_spec z hz_ne_v) hy)
    exact fun x y ↦ hreach _ _ _ (T.uniquePath _ _) (T.uniquePath_isPath _ _) le_rfl x y rfl rfl
  · have hexp_path := T.valencyTwoExpandWalk_isPath_of_isTrail h₁ h₂ hne hc.isTrail
    have heq_nil : T.valencyTwoExpandWalk h₁ h₂ hne c = .nil :=
      (T.uniquePath_eq_of_isPath hexp_path).symm.trans (T.uniquePath_self _)
    cases c with
    | nil => exact hc.ne_nil rfl
    | cons hadj' q =>
      have hpos : 0 < (T.valencyTwoExpandStep h₁ h₂ hne hadj').length := by
        rw [← SimpleGraph.Walk.length_edges]
        have hadj₀ := hadj'
        rcases hadj₀ with hT | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [(T.valencyTwoExpandStep_old h₁ h₂ hne hadj' hT).1]; simp
        · rw [(T.valencyTwoExpandStep_new_left h₁ h₂ hne hadj' ha hb).1]; simp
        · rw [(T.valencyTwoExpandStep_new_right h₁ h₂ hne hadj' ha hb).1]; simp
      have hlen_tot := congrArg SimpleGraph.Walk.length heq_nil
      simp only [valencyTwoExpandWalk, SimpleGraph.Walk.length_append,
        SimpleGraph.Walk.length_nil] at hlen_tot
      omega

/-- Deleting a vertex `v` of valency `2` with incident edges `{u₁, v}` and `{v, u₂}`, adding the
edge `{u₁, u₂}` with decorations $q(\{u_1, v\}, u_1)$ and $q(\{v, u_2\}, u_2)$. -/
noncomputable def deleteValencyTwo [DecidableEq V] (T : DecoratedTree V A) {v : V}
    {u₁ u₂ : V ⊕ A} (hv : T.valency (.inl v) = 2)
    (h₁ : T.graph.Adj u₁ (.inl v)) (h₂ : T.graph.Adj (.inl v) u₂) (hne : u₁ ≠ u₂) :
    DecoratedTree { w : V // w ≠ v } A :=
  DecoratedTree.ofAdjDec (T.valencyTwoGraph v u₁ u₂ hne)
    (T.valencyTwoGraph_is_tree hv h₁ h₂ hne)
    (fun α ↦ by
      classical
      rw [Set.ncard_congr'
        ((T.valencyTwoGraph v u₁ u₂ hne).incidenceSetEquivNeighborSet (.inr α))]
      have heq_card : Set.ncard ((T.valencyTwoGraph v u₁ u₂ hne).neighborSet (.inr α)) =
          Set.ncard (T.graph.neighborSet (.inr α)) :=
        Set.ncard_congr' (T.valencyTwoNbEquiv hv h₁ h₂ hne (.inr α))
      rw [heq_card, ← T.valency_eq_ncard_neighborSet, T.valency_inr])
    T.f (T.valencyTwoDec h₁ h₂ hne)
    (fun α y h ↦ by
      rw [T.valencyTwoDec_nbEquiv hv h₁ h₂ hne (.inr α) ⟨y, h⟩]; exact T.adjDec_inr _)
    (fun w' y z hy hz hyz ↦ by
      rw [T.valencyTwoDec_nbEquiv hv h₁ h₂ hne (.inl w') ⟨y, hy⟩,
        T.valencyTwoDec_nbEquiv hv h₁ h₂ hne (.inl w') ⟨z, hz⟩]
      exact T.gcd_adjDec_eq_one _ _ fun heq ↦ hyz (congrArg Subtype.val
        ((T.valencyTwoNbEquiv hv h₁ h₂ hne (.inl w')).injective (Subtype.ext heq))))

@[simp, grind =]
theorem deleteValencyTwo_adj_iff [DecidableEq V] (T : DecoratedTree V A) {v : V}
    {u₁ u₂ : V ⊕ A} (hv : T.valency (.inl v) = 2)
    (h₁ : T.graph.Adj u₁ (.inl v)) (h₂ : T.graph.Adj (.inl v) u₂) (hne : u₁ ≠ u₂)
    (x y : { w : V // w ≠ v } ⊕ A) :
    (T.deleteValencyTwo hv h₁ h₂ hne).graph.Adj x y ↔
      T.graph.Adj (Sum.map Subtype.val id x) (Sum.map Subtype.val id y) ∨
        (Sum.map Subtype.val id x = u₁ ∧ Sum.map Subtype.val id y = u₂) ∨
        (Sum.map Subtype.val id x = u₂ ∧ Sum.map Subtype.val id y = u₁) := by rfl

@[simp, grind =]
theorem deleteValencyTwo_f_apply [DecidableEq V] (T : DecoratedTree V A) {v : V}
    {u₁ u₂ : V ⊕ A} (hv : T.valency (.inl v) = 2)
    (h₁ : T.graph.Adj u₁ (.inl v)) (h₂ : T.graph.Adj (.inl v) u₂) (hne : u₁ ≠ u₂) (α : A) :
    (T.deleteValencyTwo hv h₁ h₂ hne).f α = T.f α := by rfl

theorem deleteValencyTwo_adjDec_old [DecidableEq V] (T : DecoratedTree V A) {v : V}
    {u₁ u₂ : V ⊕ A} (hv : T.valency (.inl v) = 2)
    (h₁ : T.graph.Adj u₁ (.inl v)) (h₂ : T.graph.Adj (.inl v) u₂) (hne : u₁ ≠ u₂)
    {x y : { w : V // w ≠ v } ⊕ A} (h : (T.deleteValencyTwo hv h₁ h₂ hne).graph.Adj x y)
    (hT : T.graph.Adj (Sum.map Subtype.val id x) (Sum.map Subtype.val id y)) :
    (T.deleteValencyTwo hv h₁ h₂ hne).adjDec h = T.adjDec hT :=
  (ofAdjDec_adjDec _ _ _ _ _ _ _ h).trans (T.valencyTwoDec_old h₁ h₂ hne h hT)

theorem deleteValencyTwo_adjDec_new_left [DecidableEq V] (T : DecoratedTree V A) {v : V}
    {u₁ u₂ : V ⊕ A} (hv : T.valency (.inl v) = 2)
    (h₁ : T.graph.Adj u₁ (.inl v)) (h₂ : T.graph.Adj (.inl v) u₂) (hne : u₁ ≠ u₂)
    {x y : { w : V // w ≠ v } ⊕ A} (h : (T.deleteValencyTwo hv h₁ h₂ hne).graph.Adj x y)
    (hx : Sum.map Subtype.val id x = u₁) (hy : Sum.map Subtype.val id y = u₂) :
    (T.deleteValencyTwo hv h₁ h₂ hne).adjDec h = T.adjDec h₁ :=
  (ofAdjDec_adjDec _ _ _ _ _ _ _ h).trans (T.valencyTwoDec_new_left h₁ h₂ hne h hx hy)

theorem deleteValencyTwo_adjDec_new_right [DecidableEq V] (T : DecoratedTree V A) {v : V}
    {u₁ u₂ : V ⊕ A} (hv : T.valency (.inl v) = 2)
    (h₁ : T.graph.Adj u₁ (.inl v)) (h₂ : T.graph.Adj (.inl v) u₂) (hne : u₁ ≠ u₂)
    {x y : { w : V // w ≠ v } ⊕ A} (h : (T.deleteValencyTwo hv h₁ h₂ hne).graph.Adj x y)
    (hx : Sum.map Subtype.val id x = u₂) (hy : Sum.map Subtype.val id y = u₁) :
    (T.deleteValencyTwo hv h₁ h₂ hne).adjDec h = T.adjDec h₂.symm :=
  (ofAdjDec_adjDec _ _ _ _ _ _ _ h).trans (T.valencyTwoDec_new_right h₁ h₂ hne h hx hy)

/-- Deleting a vertex of valency `2` preserves valencies of all remaining `0`-cells. -/
theorem valency_deleteValencyTwo [DecidableEq V] (T : DecoratedTree V A) {v : V}
    {u₁ u₂ : V ⊕ A} (hv : T.valency (.inl v) = 2)
    (h₁ : T.graph.Adj u₁ (.inl v)) (h₂ : T.graph.Adj (.inl v) u₂) (hne : u₁ ≠ u₂)
    (x : { w : V // w ≠ v } ⊕ A) :
    (T.deleteValencyTwo hv h₁ h₂ hne).valency x = T.valency (Sum.map Subtype.val id x) := by
  rw [(T.deleteValencyTwo hv h₁ h₂ hne).valency_eq_ncard_neighborSet,
    T.valency_eq_ncard_neighborSet]
  exact Set.ncard_congr' (T.valencyTwoNbEquiv hv h₁ h₂ hne x)

private theorem deleteValencyTwo_invariance [DecidableEq V] (T : DecoratedTree V A) {v : V}
    {u₁ u₂ : V ⊕ A} (hv : T.valency (.inl v) = 2)
    (h₁ : T.graph.Adj u₁ (.inl v)) (h₂ : T.graph.Adj (.inl v) u₂) (hne : u₁ ≠ u₂) :
    (∀ x : { w : V // w ≠ v } ⊕ A,
      (T.deleteValencyTwo hv h₁ h₂ hne).mult x = T.mult (Sum.map Subtype.val id x)) ∧
      (T.deleteValencyTwo hv h₁ h₂ hne).M = T.M ∧
      (T.deleteValencyTwo hv h₁ h₂ hne).F = T.F := by
  classical
  let T' := T.deleteValencyTwo hv h₁ h₂ hne
  let ι : { w : V // w ≠ v } ⊕ A → V ⊕ A := Sum.map Subtype.val id
  have hι : Function.Injective ι := Subtype.val_injective.sumMap Function.injective_id
  have hpath_eq : ∀ x' y' : { w : V // w ≠ v } ⊕ A,
      T.uniquePath (ι x') (ι y') = T.valencyTwoExpandWalk h₁ h₂ hne (T'.uniquePath x' y') :=
    fun x' y' ↦ T.uniquePath_eq_of_isPath
      (T.valencyTwoExpandWalk_isPath_of_isTrail h₁ h₂ hne (T'.uniquePath_isPath x' y').isTrail)
  have hedge_walk : ∀ {a' b' : { w : V // w ≠ v } ⊕ A}
      (r : (T.valencyTwoGraph v u₁ u₂ hne).Walk a' b') (u' : { w : V // w ≠ v } ⊕ A)
      (z' : { z // (T.valencyTwoGraph v u₁ u₂ hne).Adj u' z }),
      s(ι u', (T.valencyTwoNbEquiv hv h₁ h₂ hne u' z').1) ∈
        (T.valencyTwoExpandWalk h₁ h₂ hne r).edges ↔ s(u', z'.1) ∈ r.edges := by
    intro a' b' r u' z'
    induction r with
    | nil => simp [valencyTwoExpandWalk]
    | @cons w₁ w₂ w₃ hadj q ih =>
      rw [valencyTwoExpandWalk, SimpleGraph.Walk.edges_append, List.mem_append,
        SimpleGraph.Walk.edges_cons, List.mem_cons, ih]
      refine or_congr_left ?_
      by_cases hTu : T.graph.Adj (ι u') (ι z'.1)
      · have hnb : (T.valencyTwoNbEquiv hv h₁ h₂ hne u' z').1 = ι z'.1 := by
          simp [valencyTwoNbEquiv, ι, hTu]
        have hnot_new : ∀ a b : { w : V // w ≠ v } ⊕ A,
            ((ι a = u₁ ∧ ι b = u₂) ∨ (ι a = u₂ ∧ ι b = u₁)) → s(u', z'.1) ≠ s(a, b) := by
          intro a b hab heq
          have hmap := congrArg (Sym2.map ι) heq
          simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
          rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hmap with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact not_adj_of_adj_common T h₁ h₂ hne ((h1'.trans ha) ▸ (h2'.trans hb) ▸ hTu)
          · exact not_adj_of_adj_common T h₂.symm h₁.symm hne.symm
              ((h1'.trans hb) ▸ (h2'.trans ha) ▸ hTu)
          · exact not_adj_of_adj_common T h₂.symm h₁.symm hne.symm
              ((h1'.trans ha) ▸ (h2'.trans hb) ▸ hTu)
          · exact not_adj_of_adj_common T h₁ h₂ hne ((h1'.trans hb) ▸ (h2'.trans ha) ▸ hTu)
        have hv_not_uz : Sum.inl v ∉ (s(ι u', ι z'.1) : Sym2 (V ⊕ A)) := fun hv_in ↦
          (Sym2.mem_iff.mp hv_in).elim (fun h0 ↦ pendingVert_ne u' h0.symm)
            (fun h0 ↦ pendingVert_ne z'.1 h0.symm)
        rw [hnb]
        have hadj₀ := hadj
        rcases hadj₀ with hTab | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [(T.valencyTwoExpandStep_old h₁ h₂ hne hadj hTab).1, List.mem_singleton]
          exact ⟨fun h0 ↦ sym2_map_injective hι h0, fun h0 ↦ congrArg (Sym2.map ι) h0⟩
        · rw [(T.valencyTwoExpandStep_new_left h₁ h₂ hne hadj ha hb).1]
          exact ⟨fun hm ↦ (hv_not_uz (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with h0 | h0 <;> simp [h0])).elim,
            fun heq ↦ (hnot_new w₁ w₂ (Or.inl ⟨ha, hb⟩) heq).elim⟩
        · rw [(T.valencyTwoExpandStep_new_right h₁ h₂ hne hadj ha hb).1]
          exact ⟨fun hm ↦ (hv_not_uz (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with h0 | h0 <;> simp [h0])).elim,
            fun heq ↦ (hnot_new w₁ w₂ (Or.inr ⟨ha, hb⟩) heq).elim⟩
      · have hnb : (T.valencyTwoNbEquiv hv h₁ h₂ hne u' z').1 = .inl v := by
          simp [valencyTwoNbEquiv, ι, hTu]
        have huz : (ι u' = u₁ ∧ ι z'.1 = u₂) ∨ (ι u' = u₂ ∧ ι z'.1 = u₁) :=
          z'.2.elim (fun h0 ↦ (hTu h0).elim) id
        rw [hnb]
        have hadj₀ := hadj
        rcases hadj₀ with hTab | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [(T.valencyTwoExpandStep_old h₁ h₂ hne hadj hTab).1, List.mem_singleton]
          refine ⟨fun h0 ↦ ?_, fun heq ↦ ?_⟩
          · have hv_in : Sum.inl v ∈ (s(ι w₁, ι w₂) : Sym2 (V ⊕ A)) :=
              h0 ▸ Sym2.mem_mk_right (ι u') (.inl v)
            exact (Sym2.mem_iff.mp hv_in).elim (fun hv1 ↦ (pendingVert_ne w₁ hv1.symm).elim)
              (fun hv2 ↦ (pendingVert_ne w₂ hv2.symm).elim)
          · have hmap := congrArg (Sym2.map ι) heq
            simp only [ι, Sym2.map_mk, Sym2.eq_iff] at hmap huz
            rcases huz with ⟨hu, hz⟩ | ⟨hu, hz⟩ <;> rcases hmap with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact (not_adj_of_adj_common T h₁ h₂ hne
                ((h1'.symm.trans hu) ▸ (h2'.symm.trans hz) ▸ hTab)).elim
            · exact (not_adj_of_adj_common T h₂.symm h₁.symm hne.symm
                ((h2'.symm.trans hz) ▸ (h1'.symm.trans hu) ▸ hTab)).elim
            · exact (not_adj_of_adj_common T h₂.symm h₁.symm hne.symm
                ((h1'.symm.trans hu) ▸ (h2'.symm.trans hz) ▸ hTab)).elim
            · exact (not_adj_of_adj_common T h₁ h₂ hne
                ((h2'.symm.trans hz) ▸ (h1'.symm.trans hu) ▸ hTab)).elim
        · rw [(T.valencyTwoExpandStep_new_left h₁ h₂ hne hadj ha hb).1]
          refine ⟨fun _ ↦ sym2_map_injective hι ?_, fun _ ↦ ?_⟩
          · rcases huz with ⟨hu, hz⟩ | ⟨hu, hz⟩ <;>
              simp [ι, Sym2.map_mk, hu, hz, ha, hb, Sym2.eq_swap]
          · rcases huz with ⟨hu, _⟩ | ⟨hu, _⟩ <;> simp [hu, Sym2.eq_swap]
        · rw [(T.valencyTwoExpandStep_new_right h₁ h₂ hne hadj ha hb).1]
          refine ⟨fun _ ↦ sym2_map_injective hι ?_, fun _ ↦ ?_⟩
          · rcases huz with ⟨hu, hz⟩ | ⟨hu, hz⟩ <;>
              simp [ι, Sym2.map_mk, hu, hz, ha, hb, Sym2.eq_swap]
          · rcases huz with ⟨hu, _⟩ | ⟨hu, _⟩ <;> simp [hu, Sym2.eq_swap]
  have hpathBigQ_eq : ∀ (x' y' u' : { w : V // w ≠ v } ⊕ A),
      T'.pathBigQ (T'.uniquePath x' y') u' =
        T.pathBigQ (T.uniquePath (ι x') (ι y')) (ι u') := by
    intro x' y' u'
    rw [T'.pathBigQ_eq_prod_neighbors, T.pathBigQ_eq_prod_neighbors]
    let eqv := T.valencyTwoNbEquiv hv h₁ h₂ hne u'
    refine Finset.prod_bij (fun z' _ ↦ eqv z')
      (fun z' hz' ↦ by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz' ⊢
        change s(ι u', (eqv z').1) ∉ (T.uniquePath (ι x') (ι y')).edges
        rw [hpath_eq x' y']
        exact mt (hedge_walk (T'.uniquePath x' y') u' z').mp hz')
      (fun _ _ _ _ heq ↦ eqv.injective heq)
      (fun z hz ↦ by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz
        let z' : { y // T'.graph.Adj u' y } := eqv.symm z
        refine ⟨z', ?_, eqv.apply_symm_apply z⟩
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        intro hm
        apply hz
        rw [hpath_eq x' y', ← eqv.apply_symm_apply z]
        exact (hedge_walk (T'.uniquePath x' y') u' z').mpr hm)
      (fun z' _ ↦ (ofAdjDec_adjDec _ _ _ _ _ _ _ z'.2).trans
        (T.valencyTwoDec_nbEquiv hv h₁ h₂ hne u' z'))
  have hsupp_walk : ∀ {a' b' : { w : V // w ≠ v } ⊕ A}
      (r : (T.valencyTwoGraph v u₁ u₂ hne).Walk a' b'),
      (∀ u' ∈ r.support, ι u' ∈ (T.valencyTwoExpandWalk h₁ h₂ hne r).support) ∧
      (∀ u ∈ (T.valencyTwoExpandWalk h₁ h₂ hne r).support,
        u = .inl v ∨ ∃ u' ∈ r.support, ι u' = u) ∧
      (Sum.inl v ∈ (T.valencyTwoExpandWalk h₁ h₂ hne r).support →
        s(u₁, .inl v) ∈ (T.valencyTwoExpandWalk h₁ h₂ hne r).edges ∧
          s(.inl v, u₂) ∈ (T.valencyTwoExpandWalk h₁ h₂ hne r).edges) := by
    intro a' b' r
    induction r with
    | @nil u₀ =>
      refine ⟨by simp [valencyTwoExpandWalk, ι], fun u hu ↦ ?_, fun hv_in ↦ ?_⟩
      · simp only [valencyTwoExpandWalk, SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
        exact Or.inr ⟨u₀, by simp, hu.symm⟩
      · simp only [valencyTwoExpandWalk, SimpleGraph.Walk.support_nil,
          List.mem_singleton] at hv_in
        exact (pendingVert_ne u₀ hv_in.symm).elim
    | @cons w₁ w₂ w₃ hadj q ih =>
      have hstep : (ι w₁ ∈ (T.valencyTwoExpandStep h₁ h₂ hne hadj).support) ∧
          (∀ u ∈ (T.valencyTwoExpandStep h₁ h₂ hne hadj).support,
            u = .inl v ∨ u = ι w₁ ∨ u = ι w₂) ∧
          (Sum.inl v ∈ (T.valencyTwoExpandStep h₁ h₂ hne hadj).support →
            s(u₁, .inl v) ∈ (T.valencyTwoExpandStep h₁ h₂ hne hadj).edges ∧
              s(.inl v, u₂) ∈ (T.valencyTwoExpandStep h₁ h₂ hne hadj).edges) := by
        have hadj₀ := hadj
        rcases hadj₀ with hT | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · obtain ⟨_, hs⟩ := T.valencyTwoExpandStep_old h₁ h₂ hne hadj hT
          refine ⟨(T.valencyTwoExpandStep h₁ h₂ hne hadj).start_mem_support, fun u hu ↦ ?_,
            fun hv_in ↦ ?_⟩
          · rw [hs] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            exact Or.inr hu
          · rw [hs] at hv_in; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_in
            exact hv_in.elim (fun h0 ↦ (pendingVert_ne w₁ h0.symm).elim)
              (fun h0 ↦ (pendingVert_ne w₂ h0.symm).elim)
        · obtain ⟨he, hs⟩ := T.valencyTwoExpandStep_new_left h₁ h₂ hne hadj ha hb
          refine ⟨(T.valencyTwoExpandStep h₁ h₂ hne hadj).start_mem_support, fun u hu ↦ ?_,
            fun _ ↦ by rw [he]; simp⟩
          rw [hs] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl
          · exact Or.inr (Or.inl ha.symm)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hb.symm)
        · obtain ⟨he, hs⟩ := T.valencyTwoExpandStep_new_right h₁ h₂ hne hadj ha hb
          refine ⟨(T.valencyTwoExpandStep h₁ h₂ hne hadj).start_mem_support, fun u hu ↦ ?_,
            fun _ ↦ by rw [he]; simp [Sym2.eq_swap]⟩
          rw [hs] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl
          · exact Or.inr (Or.inl ha.symm)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hb.symm)
      refine ⟨fun u' hu' ↦ ?_, fun u hu ↦ ?_, fun hv_in ↦ ?_⟩
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hu'
        rw [valencyTwoExpandWalk, mem_support_append_iff]
        exact hu'.elim (fun h0 ↦ Or.inl (h0 ▸ hstep.1)) (fun hq ↦ Or.inr (ih.1 u' hq))
      · rw [valencyTwoExpandWalk, mem_support_append_iff] at hu
        rcases hu with hs | hq
        · rcases hstep.2.1 u hs with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr ⟨w₁, List.mem_cons_self, rfl⟩
          · exact Or.inr ⟨w₂, List.mem_cons_of_mem _ q.start_mem_support, rfl⟩
        · exact (ih.2.1 u hq).imp id
            (fun ⟨u', hu', heq⟩ ↦ ⟨u', List.mem_cons_of_mem _ hu', heq⟩)
      · rw [valencyTwoExpandWalk, mem_support_append_iff] at hv_in
        rw [valencyTwoExpandWalk, SimpleGraph.Walk.edges_append]
        rcases hv_in with hs | hq
        · exact ⟨List.mem_append_left _ (hstep.2.2 hs).1,
            List.mem_append_left _ (hstep.2.2 hs).2⟩
        · exact ⟨List.mem_append_right _ (ih.2.2 hq).1,
            List.mem_append_right _ (ih.2.2 hq).2⟩
  have hBigQ_v : ∀ (x' y' : { w : V // w ≠ v } ⊕ A),
      Sum.inl v ∈ (T.uniquePath (ι x') (ι y')).support →
        T.pathBigQ (T.uniquePath (ι x') (ι y')) (.inl v) = 1 := by
    intro x' y' hv_supp
    rw [hpath_eq x' y'] at hv_supp
    have hv_edges := (hsupp_walk (T'.uniquePath x' y')).2.2 hv_supp
    rw [T.pathBigQ_eq_prod_neighbors]
    apply Finset.prod_eq_one
    intro z hz
    exfalso
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz
    change s(.inl v, z.1) ∉ (T.uniquePath (ι x') (ι y')).edges at hz
    rw [hpath_eq x' y'] at hz
    rcases (T.adj_of_valency_eq_two hv h₁ h₂ hne z.1).mp z.2 with rfl | rfl
    · exact hz (Sym2.eq_swap ▸ hv_edges.1)
    · exact hz hv_edges.2
  have hxVal_eq : ∀ (x' : { w : V // w ≠ v } ⊕ A) (α : A)
      (h' : x' ≠ .inr α) (h : ι x' ≠ .inr α),
      T'.xVal x' α h' = T.xVal (ι x') α h := by
    intro x' α h' h
    rw [T'.xVal_eq_f_mul_prod_support, T.xVal_eq_f_mul_prod_support, T.deleteValencyTwo_f_apply]
    congr 1
    let S' := (Set.toFinite { u' : { w : V // w ≠ v } ⊕ A |
      u' ∈ (T'.uniquePath x' (.inr α)).support }).toFinset
    let S := (Set.toFinite { u : V ⊕ A |
      u ∈ (T.uniquePath (ι x') (.inr α)).support }).toFinset
    have hsub : S'.image ι ⊆ S := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hu' ⊢
      change ι u' ∈ (T.uniquePath (ι x') (ι (.inr α))).support
      rw [hpath_eq]; exact (hsupp_walk _).1 u' hu'
    calc ∏ u' ∈ S', T'.pathBigQ (T'.uniquePath x' (.inr α)) u'
      _ = ∏ u' ∈ S', T.pathBigQ (T.uniquePath (ι x') (.inr α)) (ι u') :=
        Finset.prod_congr rfl fun u' _ ↦ hpathBigQ_eq x' (.inr α) u'
      _ = ∏ u ∈ S'.image ι, T.pathBigQ (T.uniquePath (ι x') (.inr α)) u :=
        (Finset.prod_image (fun _ _ _ _ heq ↦ hι heq)).symm
      _ = ∏ u ∈ S, T.pathBigQ (T.uniquePath (ι x') (.inr α)) u := by
        refine Finset.prod_subset hsub fun u hu hnot ↦ ?_
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hu
        have hu_exp : u ∈
            (T.valencyTwoExpandWalk h₁ h₂ hne (T'.uniquePath x' (.inr α))).support :=
          hpath_eq x' (.inr α) ▸ hu
        rcases (hsupp_walk _).2.1 u hu_exp with rfl | ⟨u', hu', rfl⟩
        · exact hBigQ_v x' (.inr α) hu
        · exact (hnot (Finset.mem_image.mpr ⟨u', by
            rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact hu', rfl⟩)).elim
  have hmult_eq : ∀ x' : { w : V // w ≠ v } ⊕ A, T'.mult x' = T.mult (ι x') := fun x' ↦
    mult_eq_of_xVal_eq T' T id Function.injective_id (fun _ ↦ rfl) (fun α _ ↦ ⟨α, rfl⟩)
      x' (ι x') (fun α ↦ ⟨fun h' heq ↦ h' (hι heq), fun h heq ↦ h (congrArg ι heq)⟩)
      (hxVal_eq x')
  refine ⟨hmult_eq, ?_, F_eq_of_bij T' T id Function.injective_id (fun _ ↦ rfl)
    (fun α _ ↦ ⟨α, rfl⟩) (fun α β h' h ↦ hxVal_eq (.inr α) β h' h)⟩
  rw [T'.M_def, T.M_def]
  congr 1
  have hv_mem : (.inl v : V ⊕ A) ∈ T.zeroCells := T.mem_zeroCells.mpr (T.isZeroCell_inl v)
  rw [← Finset.add_sum_erase _ _ hv_mem, hv, show ((2 : ℕ) : ℤ) - 2 = 0 by norm_num, mul_zero,
    zero_add]
  refine Finset.sum_bij (fun x' _ ↦ ι x')
    (fun x' hx' ↦ by
      rw [T'.mem_zeroCells] at hx'
      rw [Finset.mem_erase, T.mem_zeroCells]
      refine ⟨pendingVert_ne x', ?_⟩
      rcases x' with w' | α
      · exact T.isZeroCell_inl _
      · exact T.isZeroCell_inr.mpr (T.mem_zeroArrows.mpr
          (T'.mem_zeroArrows.mp (T'.isZeroCell_inr.mp hx'))))
    (fun _ _ _ _ heq ↦ hι heq)
    (fun x hx ↦ by
      rw [Finset.mem_erase, T.mem_zeroCells] at hx
      refine ⟨liftNeVert x hx.1, ?_, liftNeVert_spec x hx.1⟩
      rw [T'.mem_zeroCells]
      rcases x with w | α
      · exact T'.isZeroCell_inl _
      · exact T'.isZeroCell_inr.mpr (T'.mem_zeroArrows.mpr
          (T.mem_zeroArrows.mp (T.isZeroCell_inr.mp hx.2))))
    (fun x' _ ↦ by rw [hmult_eq x', T.valency_deleteValencyTwo hv h₁ h₂ hne x'])

/-- Deleting a vertex of valency `2` preserves cell multiplicities $N_w$. -/
theorem mult_deleteValencyTwo [DecidableEq V] (T : DecoratedTree V A) {v : V}
    {u₁ u₂ : V ⊕ A} (hv : T.valency (.inl v) = 2)
    (h₁ : T.graph.Adj u₁ (.inl v)) (h₂ : T.graph.Adj (.inl v) u₂) (hne : u₁ ≠ u₂)
    (x : { w : V // w ≠ v } ⊕ A) :
    (T.deleteValencyTwo hv h₁ h₂ hne).mult x = T.mult (Sum.map Subtype.val id x) :=
  (T.deleteValencyTwo_invariance hv h₁ h₂ hne).1 x

/-- Deleting a vertex of valency `2` preserves $M(\mathcal{T})$. -/
theorem M_deleteValencyTwo [DecidableEq V] (T : DecoratedTree V A) {v : V}
    {u₁ u₂ : V ⊕ A} (hv : T.valency (.inl v) = 2)
    (h₁ : T.graph.Adj u₁ (.inl v)) (h₂ : T.graph.Adj (.inl v) u₂) (hne : u₁ ≠ u₂) :
    (T.deleteValencyTwo hv h₁ h₂ hne).M = T.M :=
  (T.deleteValencyTwo_invariance hv h₁ h₂ hne).2.1

/-- Deleting a vertex of valency `2` preserves $F(\mathcal{T})$. -/
theorem F_deleteValencyTwo [DecidableEq V] (T : DecoratedTree V A) {v : V}
    {u₁ u₂ : V ⊕ A} (hv : T.valency (.inl v) = 2)
    (h₁ : T.graph.Adj u₁ (.inl v)) (h₂ : T.graph.Adj (.inl v) u₂) (hne : u₁ ≠ u₂) :
    (T.deleteValencyTwo hv h₁ h₂ hne).F = T.F :=
  (T.deleteValencyTwo_invariance hv h₁ h₂ hne).2.2

end ValencyTwoDeletion

/-! ### Determinant-zero edge characterization -/

section ZeroDetCharacterization

variable {V A : Type u} [Fintype V] [Fintype A]

/-- For an edge $e = \{v_1, v_2\}$ joining two vertices $v_1, v_2 \in \mathcal{V}$,
$\det(e) = 0$ if and only if $(q_1, q_2) = (Q_2, Q_1)$ or $(q_1, q_2) = (-Q_2, -Q_1)$, where
$q_i = q(e, v_i)$ and $Q_i = Q(e, v_i)$. -/
theorem adjDet_eq_zero_iff (T : DecoratedTree V A) {v₁ v₂ : V}
    (h : T.graph.Adj (.inl v₁) (.inl v₂)) :
    T.adjDet h = 0 ↔
      (T.adjDec h = T.adjBigQ h.symm ∧ T.adjDec h.symm = T.adjBigQ h) ∨
      (T.adjDec h = -T.adjBigQ h.symm ∧ T.adjDec h.symm = -T.adjBigQ h) := by
  constructor
  · intro hdet
    let q₁ := T.adjDec h
    let q₂ := T.adjDec h.symm
    let Q₁ := T.adjBigQ h
    let Q₂ := T.adjBigQ h.symm
    have hmul : q₁ * q₂ = Q₁ * Q₂ := sub_eq_zero.mp (T.adjDet_def h ▸ hdet)
    have hcop₁ : IsCoprime q₁ Q₁ := Int.isCoprime_iff_gcd_eq_one.mpr (T.gcd_adjDec_adjBigQ h)
    have hcop₂ : IsCoprime q₂ Q₂ := Int.isCoprime_iff_gcd_eq_one.mpr (T.gcd_adjDec_adjBigQ h.symm)
    have hdvd₁ : q₁ ∣ Q₂ := hcop₁.dvd_of_dvd_mul_left ⟨q₂, hmul.symm⟩
    have hdvd₂ : Q₂ ∣ q₁ := hcop₂.symm.dvd_of_dvd_mul_right ⟨Q₁, by rw [hmul, mul_comm]⟩
    have hnat : q₁.natAbs = Q₂.natAbs :=
      Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr hdvd₁) (Int.natAbs_dvd_natAbs.mpr hdvd₂)
    by_cases hq₁0 : q₁ = 0
    · have hQ₂0 : Q₂ = 0 := by omega
      have hQ₁1 : Q₁.natAbs = 1 := by
        have hg := T.gcd_adjDec_adjBigQ h
        change Int.gcd q₁ Q₁ = 1 at hg
        simpa [hq₁0] using hg
      have hq₂1 : q₂.natAbs = 1 := by
        have hg := T.gcd_adjDec_adjBigQ h.symm
        change Int.gcd q₂ Q₂ = 1 at hg
        simpa [hQ₂0] using hg
      change (q₁ = Q₂ ∧ q₂ = Q₁) ∨ (q₁ = -Q₂ ∧ q₂ = -Q₁)
      omega
    · have hsign : q₁ = Q₂ ∨ q₁ = -Q₂ := by omega
      rcases hsign with heq | heq
      · left
        refine ⟨heq, mul_left_cancel₀ hq₁0 ?_⟩
        calc
          q₁ * q₂ = Q₁ * Q₂ := hmul
          _ = q₁ * Q₁ := by rw [← heq, mul_comm]
      · right
        refine ⟨heq, mul_left_cancel₀ hq₁0 ?_⟩
        calc
          q₁ * q₂ = Q₁ * Q₂ := hmul
          _ = q₁ * (-Q₁) := by
            have : Q₂ = -q₁ := by omega
            rw [this]; ring
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> [rw [T.adjDet_def, h1, h2]; rw [T.adjDet_def, h1, h2]] <;>
      ring

end ZeroDetCharacterization

end DecoratedTree

end Papers.arxiv_2409_11559
