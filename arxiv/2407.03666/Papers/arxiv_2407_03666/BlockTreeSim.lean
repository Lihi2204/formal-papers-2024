module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Pareek, "Greedy BST on Permutation
   Initial Tree", arXiv:2407.03666, https://arxiv.org/abs/2407.03666. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03666.FingerSplitTree
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Push

/-!
# Recursive Equal-Timestamp Block Trees for Online BST Simulation

This module implements the Demaine–Harmon–Iacono–Pătraşcu (SODA 2009, Lemma 2.3) recursive
block-tree data structure used in our unconditional proof of **Lemma 1** (`lem:bsttogeometry`,
`main.tex:795–798`).

A `BlockTree` partitions all keys in an open interval `(lo, hi)` by last-touch timestamp `τ`:
the maximum-timestamp keys in `(lo, hi)` are stored in a finger-encoded 2-3-4 tree (`SizedTree`),
and each open gap `(a, b)` of that top block recursively holds a `BlockTree` of strictly smaller
timestamps. Given any row `X` satisfying the arboral ancestor-bracket property `IsArboralRow τ X`,
`BlockTree.step_spec` extracts `X` to the top of the BST, rebuilds `X` as a new top block at
timestamp `tNew`, and bounds the reconfiguration cost plus potential change by `2424 * X.card`.

## Main definitions

- `OptLt`: strict well-formedness of an open interval `(lo, hi)`.
- `IsArboralRow`: the ancestor-bracket property induced by an arborally satisfied row `X`.
- `BlockTree`: recursive tree of equal-timestamp finger-encoded 2-3-4 blocks.
- `BlockTree.toBT`, `BlockTree.potential`, `BlockTree.Valid`: BST assembly, pure-`ℕ` potential,
  and timestamp-stratified invariant of a `BlockTree`.
- `initBlockTree`: initial `BlockTree` containing all `n` keys at timestamp `0`.

## Main results

- `BlockTree.toBT_spec`: every valid `BlockTree` assembles to an `Ordered` BST containing all
  keys in `(lo, hi)`.
- `BlockTree.step_spec`: single-step amortized transition bound
  `U.card + bt'.potential none none ≤ bt.potential none none + 2424 * X.card`.
- `initBlockTree_valid`, `initBlockTree_potential_le`: initial validity and potential bound
  `≤ 2424 * n`.
-/

public section

namespace Papers.arxiv_2407_03666

open Cslib.DataStructure.SearchTree
open Tree234

section GapHelpers

variable {α : Type*}

/-- Associativity of `plugGaps` over nested gap plugging. -/
public theorem plugGaps_plugGaps (ch rem : Option α → Option α → BinaryTree α)
    (lo hi : Option α) (t : BinaryTree α) :
    plugGaps ch lo hi (plugGaps rem lo hi t) =
      plugGaps (fun a b => plugGaps ch a b (rem a b)) lo hi t := by
  induction t generalizing lo hi with
  | nil => rfl
  | node a l r ihl ihr => simp only [plugGaps_node, ihl, ihr]

/-- `leafIntervals` of `plugGaps rem lo hi t` is the `flatMap` of gap leaf intervals. -/
public theorem leafIntervals_plugGaps (rem : Option α → Option α → BinaryTree α)
    (lo hi : Option α) (t : BinaryTree α) :
    leafIntervals lo hi (plugGaps rem lo hi t) =
      (leafIntervals lo hi t).flatMap (fun g => leafIntervals g.1 g.2 (rem g.1 g.2)) := by
  induction t generalizing lo hi with
  | nil => simp
  | node a l r ihl ihr => simp only [plugGaps_node,
    leafIntervals_node, List.flatMap_append, ihl, ihr]

variable [LinearOrder α]

/-- Strict open-interval well-formedness: if both endpoints are finite, `u < v`. -/
@[expose]
public def OptLt (lo hi : Option α) : Prop :=
  ∀ u v, lo = some u → hi = some v → u < v

private theorem optLt_of_leafIntervals {lo hi : Option α} {t : BinaryTree α}
    (hord : Ordered t) (hlt : OptLt lo hi) (hbounds : ∀ x ∈ elements t, InOpenInterval lo hi x) :
    ∀ g ∈ leafIntervals lo hi t, OptLt g.1 g.2 := by
  induction t generalizing lo hi with
  | nil =>
    intro g hg; simp only [leafIntervals_nil,
      List.mem_singleton] at hg; subst hg; exact hlt
  | node a l r ihl ihr =>
    have ha := hbounds a (mem_elements_node.mpr (Or.inl rfl))
    intro g hg
    rcases List.mem_append.mp hg with hL | hR
    · exact ihl hord.1 (fun u v hu hv => by cases hv; exact ha.1 u hu)
        (fun x hx => ⟨(hbounds x (mem_elements_node.mpr (Or.inr (Or.inl hx)))).1,
          fun v hv => by cases hv; exact hord.2.2.1 x hx⟩) g hL
    · exact ihr hord.2.1 (fun u v hu hv => by cases hu; exact ha.2 v hv)
        (fun x hx => ⟨fun u hu => by cases hu; exact hord.2.2.2 x hx,
          (hbounds x (mem_elements_node.mpr (Or.inr (Or.inr hx)))).2⟩) g hR

private theorem inOpenInterval_sub_of_leafIntervals {lo hi : Option α} {t : BinaryTree α}
    (hord : Ordered t) (hbounds : ∀ x ∈ elements t, InOpenInterval lo hi x) :
    ∀ g ∈ leafIntervals lo hi t, ∀ y, InOpenInterval g.1 g.2 y → InOpenInterval lo hi y := by
  induction t generalizing lo hi with
  | nil =>
    intro g hg y hy; simp only [leafIntervals_nil,
      List.mem_singleton] at hg; subst hg; exact hy
  | node a l r ihl ihr =>
    have ha := hbounds a (mem_elements_node.mpr (Or.inl rfl))
    intro g hg y hy
    rcases List.mem_append.mp hg with hL | hR
    · have hy' := ihl hord.1
        (fun x hx => ⟨(hbounds x (mem_elements_node.mpr (Or.inr (Or.inl hx)))).1,
          fun v hv => by cases hv; exact hord.2.2.1 x hx⟩) g hL y hy
      exact ⟨hy'.1, fun v hv => lt_trans (hy'.2 a rfl) (ha.2 v hv)⟩
    · have hy' := ihr hord.2.1
        (fun x hx => ⟨fun u hu => by cases hu; exact hord.2.2.2 x hx,
          (hbounds x (mem_elements_node.mpr (Or.inr (Or.inr hx)))).2⟩) g hR y hy
      exact ⟨fun u hu => lt_trans (ha.1 u hu) (hy'.1 a rfl), hy'.2⟩

private theorem lt_of_mem_leafIntervals_hi {lo : Option α} {a : α} {t : BinaryTree α}
    (hord : Ordered t) (hlt : ∀ x ∈ elements t, x < a)
    {g : Option α × Option α} (hg : g ∈ leafIntervals lo (some a) t)
    {y : α} (hy : InOpenInterval g.1 g.2 y) : y < a := by
  induction t generalizing lo a with
  | nil =>
    simp only [leafIntervals_nil, List.mem_singleton] at hg
    subst hg
    exact hy.2 a rfl
  | node b l r ihl ihr =>
    have hba : b < a := hlt b (mem_elements_node.mpr (Or.inl rfl))
    rcases List.mem_append.mp hg with hL | hR
    · exact lt_trans (ihl hord.1 hord.2.2.1 hL) hba
    · exact ihr hord.2.1 (fun x hx => hlt x (mem_elements_node.mpr (Or.inr (Or.inr hx)))) hR

private theorem gt_of_mem_leafIntervals_lo {hi : Option α} {a : α} {t : BinaryTree α}
    (hord : Ordered t) (hgt : ∀ x ∈ elements t, a < x)
    {g : Option α × Option α} (hg : g ∈ leafIntervals (some a) hi t)
    {y : α} (hy : InOpenInterval g.1 g.2 y) : a < y := by
  induction t generalizing hi a with
  | nil =>
    simp only [leafIntervals_nil, List.mem_singleton] at hg
    subst hg
    exact hy.1 a rfl
  | node b l r ihl ihr =>
    have hab : a < b := hgt b (mem_elements_node.mpr (Or.inl rfl))
    rcases List.mem_append.mp hg with hL | hR
    · exact ihl hord.1 (fun x hx => hgt x (mem_elements_node.mpr (Or.inr (Or.inl hx)))) hL
    · exact lt_trans hab (ihr hord.2.1 hord.2.2.2 hR)

private theorem not_mem_elements_of_mem_leafIntervals {lo hi : Option α} {t : BinaryTree α}
    (hord : Ordered t) {g : Option α × Option α} (hg : g ∈ leafIntervals lo hi t)
    {y : α} (hy : InOpenInterval g.1 g.2 y) : y ∉ elements t := by
  induction t generalizing lo hi with
  | nil => simp [elements]
  | node a l r ihl ihr =>
    simp only [leafIntervals_node, List.mem_append] at hg
    intro hmem
    rcases hg with hL | hR
    · have hya : y < a := lt_of_mem_leafIntervals_hi hord.1 hord.2.2.1 hL hy
      rcases mem_elements_node.mp hmem with rfl | hl | hr
      · exact lt_irrefl _ hya
      · exact ihl hord.1 hL hl
      · exact lt_irrefl _ (lt_trans hya (hord.2.2.2 y hr))
    · have hay : a < y := gt_of_mem_leafIntervals_lo hord.2.1 hord.2.2.2 hR hy
      rcases mem_elements_node.mp hmem with rfl | hl | hr
      · exact lt_irrefl _ hay
      · exact lt_irrefl _ (lt_trans (hord.2.2.1 y hl) hay)
      · exact ihr hord.2.1 hR hr

private theorem exists_mem_leafIntervals_of_not_mem {lo hi : Option α} {t : BinaryTree α}
    {x : α} (hx : InOpenInterval lo hi x) (hnot : x ∉ elements t) :
    ∃ g ∈ leafIntervals lo hi t, InOpenInterval g.1 g.2 x := by
  induction t generalizing lo hi with
  | nil => exact ⟨(lo, hi), List.mem_singleton_self _, hx⟩
  | node a l r ihl ihr =>
    have hxa : x ≠ a := fun h => hnot (mem_elements_node.mpr (Or.inl h))
    have hnotL : x ∉ elements l := fun h => hnot (mem_elements_node.mpr (Or.inr (Or.inl h)))
    have hnotR : x ∉ elements r := fun h => hnot (mem_elements_node.mpr (Or.inr (Or.inr h)))
    rcases lt_or_gt_of_ne hxa with hlt | hgt
    · obtain ⟨g, hg, hgx⟩ :=
        ihl (lo := lo) (hi := some a) ⟨hx.1, fun v hv => by cases hv; exact hlt⟩ hnotL
      exact ⟨g, List.mem_append_left _ hg, hgx⟩
    · obtain ⟨g, hg, hgx⟩ :=
        ihr (lo := some a) (hi := hi) ⟨fun u hu => by cases hu; exact hgt, hx.2⟩ hnotR
      exact ⟨g, List.mem_append_right _ hg, hgx⟩

private theorem leafIntervals_endpoints_mem {lo hi : Option α} {t : BinaryTree α} :
    ∀ g ∈ leafIntervals lo hi t,
      (g.1 = lo ∨ ∃ u, g.1 = some u ∧ u ∈ elements t) ∧
      (g.2 = hi ∨ ∃ v, g.2 = some v ∧ v ∈ elements t) := by
  induction t generalizing lo hi with
  | nil =>
    intro g hg; simp only [leafIntervals_nil,
      List.mem_singleton] at hg; subst hg
    exact ⟨Or.inl rfl, Or.inl rfl⟩
  | node a l r ihl ihr =>
    intro g hg
    rcases List.mem_append.mp hg with hL | hR
    · obtain ⟨h1, h2⟩ := ihl g hL
      refine ⟨?_, ?_⟩
      · rcases h1 with h | ⟨u, hu, hm⟩
        · exact Or.inl h
        · exact Or.inr ⟨u, hu, mem_elements_node.mpr (Or.inr (Or.inl hm))⟩
      · rcases h2 with h | ⟨v, hv, hm⟩
        · exact Or.inr ⟨a, h, mem_elements_node.mpr (Or.inl rfl)⟩
        · exact Or.inr ⟨v, hv, mem_elements_node.mpr (Or.inr (Or.inl hm))⟩
    · obtain ⟨h1, h2⟩ := ihr g hR
      refine ⟨?_, ?_⟩
      · rcases h1 with h | ⟨u, hu, hm⟩
        · exact Or.inr ⟨a, h, mem_elements_node.mpr (Or.inl rfl)⟩
        · exact Or.inr ⟨u, hu, mem_elements_node.mpr (Or.inr (Or.inr hm))⟩
      · rcases h2 with h | ⟨v, hv, hm⟩
        · exact Or.inl h
        · exact Or.inr ⟨v, hv, mem_elements_node.mpr (Or.inr (Or.inr hm))⟩

private theorem mem_elements_plugGaps_iff' (gap : Option α → Option α → BinaryTree α)
    (lo hi : Option α) (t : BinaryTree α) (x : α) :
    x ∈ elements (plugGaps gap lo hi t) ↔
      x ∈ elements t ∨ ∃ p ∈ leafIntervals lo hi t, x ∈ elements (gap p.1 p.2) := by
  induction t generalizing lo hi with
  | nil => simp [elements]
  | node a l r ihl ihr =>
    simp only [plugGaps_node, mem_elements_node,
      leafIntervals_node, List.mem_append, ihl, ihr]
    constructor
    · rintro (rfl | (h | ⟨p, hp, hxp⟩) | (h | ⟨p, hp, hxp⟩))
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr ⟨p, Or.inl hp, hxp⟩
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr ⟨p, Or.inr hp, hxp⟩
    · rintro ((rfl | h | h) | ⟨p, hp | hp, hxp⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl (Or.inr ⟨p, hp, hxp⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨p, hp, hxp⟩))

private theorem leafIntervals_eq_of_same_elements {lo hi : Option α} {t₁ t₂ : BinaryTree α}
    (h₁ : Ordered t₁) (h₂ : Ordered t₂) (hel : elements t₁ = elements t₂) :
    leafIntervals lo hi t₁ = leafIntervals lo hi t₂ := by
  have hcons : ∀ (lo hi : Option α) (t : BinaryTree α),
      leafIntervals lo hi t = consecutiveIntervals lo hi (inorderList t) := by
    intro lo hi t
    induction t generalizing lo hi with
    | nil => rfl
    | node a l r ihl ihr =>
      have happ : ∀ (lo hi : Option α) (L₁ L₂ : List α) (a : α),
          consecutiveIntervals lo hi (L₁ ++ a :: L₂) =
            consecutiveIntervals lo (some a) L₁ ++ consecutiveIntervals (some a) hi L₂ := by
        intro lo hi L₁ L₂ a; induction L₁ generalizing lo with
        | nil => rfl
        | cons b bs ih => simp [ih (some b)]
      rw [leafIntervals_node, inorderList_node, happ, ihl, ihr]
  have heq_in : inorderList t₁ = inorderList t₂ := by
    have hgen : ∀ (L₁ L₂ : List α), L₁.Pairwise (· < ·) → L₂.Pairwise (· < ·) →
        (∀ x, x ∈ L₁ ↔ x ∈ L₂) → L₁ = L₂ := by
      intro L₁; induction L₁ with
      | nil =>
        intro L₂ _ _ hm; cases L₂ with
        | nil => rfl
        | cons b _ => exact absurd ((hm b).mpr List.mem_cons_self) (by simp)
      | cons a as ih =>
        intro L₂ hL₁ hL₂ hm; cases L₂ with
        | nil => exact absurd ((hm a).mp List.mem_cons_self) (by simp)
        | cons b bs =>
          obtain ⟨ha, has⟩ := List.pairwise_cons.mp hL₁
          obtain ⟨hb, hbs⟩ := List.pairwise_cons.mp hL₂
          have hab : a = b := by
            rcases List.mem_cons.mp ((hm a).mp List.mem_cons_self) with h | h
            · exact h
            · rcases List.mem_cons.mp ((hm b).mpr List.mem_cons_self) with h' | h'
              · exact h'.symm
              · exact absurd (lt_trans (ha b h') (hb a h)) (lt_irrefl _)
          subst hab; congr 1
          refine ih bs has hbs fun x => ⟨fun hx => ?_, fun hx => ?_⟩
          · rcases List.mem_cons.mp ((hm x).mp (List.mem_cons_of_mem _ hx)) with rfl | hx'
            · exact absurd (ha x hx) (lt_irrefl _)
            · exact hx'
          · rcases List.mem_cons.mp ((hm x).mpr (List.mem_cons_of_mem _ hx)) with rfl | hx'
            · exact absurd (hb x hx) (lt_irrefl _)
            · exact hx'
    exact hgen _ _ (pairwise_lt_inorderList h₁) (pairwise_lt_inorderList h₂)
      (fun x => by rw [mem_inorderList_iff, mem_inorderList_iff, hel])
  rw [hcons, hcons, heq_in]

/-- Lift per-gap `BSTReconfig`s simultaneously across every gap of an ordered upper tree `t`. -/
private theorem bstReconfig_plugGaps_gaps {lo hi : Option α} {t : BinaryTree α}
    (g₁ g₂ : Option α → Option α → BinaryTree α)
    (Ug : Option α → Option α → Finset α)
    (ht : Ordered t) (ht_int : ∀ x ∈ elements t, InOpenInterval lo hi x)
    (hgap : ∀ p ∈ leafIntervals lo hi t,
      BSTReconfig (g₁ p.1 p.2) (g₂ p.1 p.2) (Ug p.1 p.2) ∧
      ∀ x ∈ elements (g₁ p.1 p.2), InOpenInterval p.1 p.2 x) :
    BSTReconfig (plugGaps g₁ lo hi t) (plugGaps g₂ lo hi t)
      (elements t ∪ (leafIntervals lo hi t).foldr (fun p acc => Ug p.1 p.2 ∪ acc) ∅) := by
  induction t generalizing lo hi with
  | nil =>
    have h1 := (hgap (lo, hi) (List.mem_singleton_self _)).1
    simpa [elements] using h1
  | node a l r ihl ihr =>
    have hL := ihl ht.1
      (fun x hx => ⟨(ht_int x (mem_elements_node.mpr (Or.inr (Or.inl hx)))).1,
        fun v hv => by cases hv; exact ht.2.2.1 x hx⟩)
      (fun p hp => hgap p (List.mem_append_left _ hp))
    have hR := ihr ht.2.1
      (fun x hx => ⟨fun u hu => by cases hu; exact ht.2.2.2 x hx,
        (ht_int x (mem_elements_node.mpr (Or.inr (Or.inr hx)))).2⟩)
      (fun p hp => hgap p (List.mem_append_right _ hp))
    have hlt : ∀ x ∈ elements (plugGaps g₁ lo (some a) l), x < a := by
      intro x hx
      rw [mem_elements_plugGaps_iff'] at hx
      rcases hx with hxl | ⟨p, hp, hxp⟩
      · exact ht.2.2.1 x hxl
      · have hint := (hgap p (List.mem_append_left _ hp)).2 x hxp
        exact (inOpenInterval_sub_of_leafIntervals ht.1
          (fun y hy => ⟨(ht_int y (mem_elements_node.mpr (Or.inr (Or.inl hy)))).1,
            fun v hv => by cases hv; exact ht.2.2.1 y hy⟩) p hp x hint).2 a rfl
    have hgt : ∀ x ∈ elements (plugGaps g₁ (some a) hi r), a < x := by
      intro x hx
      rw [mem_elements_plugGaps_iff'] at hx
      rcases hx with hxr | ⟨p, hp, hxp⟩
      · exact ht.2.2.2 x hxr
      · have hint := (hgap p (List.mem_append_right _ hp)).2 x hxp
        exact (inOpenInterval_sub_of_leafIntervals ht.2.1
          (fun y hy => ⟨fun u hu => by cases hu; exact ht.2.2.2 y hy,
            (ht_int y (mem_elements_node.mpr (Or.inr (Or.inr hy)))).2⟩) p hp x hint).1 a rfl
    have hnode := BSTReconfig.node hL hR hlt hgt
    have hfold : ∀ (L₁ L₂ : List (Option α × Option α)),
        (L₁ ++ L₂).foldr (fun p acc => Ug p.1 p.2 ∪ acc) ∅ =
          L₁.foldr (fun p acc => Ug p.1 p.2 ∪ acc) ∅ ∪
          L₂.foldr (fun p acc => Ug p.1 p.2 ∪ acc) ∅ := by
      intro L₁ L₂; induction L₁ with
      | nil => simp
      | cons p ps ih => simp [ih, Finset.union_assoc]
    have hUeq : insert a
        ((elements l ∪ (leafIntervals lo (some a) l).foldr (fun p acc => Ug p.1 p.2 ∪ acc) ∅) ∪
         (elements r ∪ (leafIntervals (some a) hi r).foldr (fun p acc => Ug p.1 p.2 ∪ acc) ∅)) =
        elements (.node a l r) ∪
          (leafIntervals lo hi (.node a l r)).foldr (fun p acc => Ug p.1 p.2 ∪ acc) ∅ := by
      simp only [leafIntervals_node, hfold]
      ext x
      simp only [Finset.mem_insert, Finset.mem_union, mem_elements_node]
      constructor
      · rintro (rfl | ((h | h) | (h | h)))
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr h)
      · rintro ((rfl | h | h) | (h | h))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl (Or.inr h))
        · exact Or.inr (Or.inr (Or.inr h))
    rw [hUeq] at hnode
    exact hnode

private theorem card_foldr_union_le (L : List (Option α × Option α))
    (Ug : Option α → Option α → Finset α) :
    (L.foldr (fun p acc => Ug p.1 p.2 ∪ acc) ∅).card ≤
      (L.map fun p => (Ug p.1 p.2).card).sum := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    exact (Finset.card_union_le _ _).trans (by omega)

/-- Two distinct intervals in `leafIntervals lo hi t` of an ordered tree cannot share any
well-formed (`OptLt`) sub-interval. -/
private theorem leafIntervals_subinterval_unique {lo hi : Option α} {t : BinaryTree α}
    (ht : Ordered t) (hlt : OptLt lo hi) (hbounds : ∀ x ∈ elements t, InOpenInterval lo hi x)
    (subT : Option α → Option α → BinaryTree α)
    (hsub : ∀ g ∈ leafIntervals lo hi t,
      Ordered (subT g.1 g.2) ∧ ∀ x ∈ elements (subT g.1 g.2), InOpenInterval g.1 g.2 x)
    {g₁ g₂ g : Option α × Option α}
    (hg₁ : g₁ ∈ leafIntervals lo hi t) (hg₂ : g₂ ∈ leafIntervals lo hi t)
    (h1 : g ∈ leafIntervals g₁.1 g₁.2 (subT g₁.1 g₁.2))
    (h2 : g ∈ leafIntervals g₂.1 g₂.2 (subT g₂.1 g₂.2)) : g₁ = g₂ := by
  have hsub_hi_le : ∀ {lo' : Option α} {x : α} {u : BinaryTree α},
      Ordered u → (∀ y ∈ elements u, y < x) →
      ∀ q ∈ leafIntervals lo' (some x) u, ∃ v, q.2 = some v ∧ v ≤ x := by
    intro lo' x u hu hux
    induction u generalizing lo' x with
    | nil =>
      intro q hq; simp only [leafIntervals_nil,
        List.mem_singleton] at hq; subst hq
      exact ⟨x, rfl, le_rfl⟩
    | node a l r ihl ihr =>
      have hax : a < x := hux a (mem_elements_node.mpr (Or.inl rfl))
      intro q hq
      rcases List.mem_append.mp hq with hL | hR
      · obtain ⟨v, hv, hva⟩ := ihl hu.1 hu.2.2.1 q hL
        exact ⟨v, hv, le_trans hva (le_of_lt hax)⟩
      · exact ihr hu.2.1 (fun y hy => hux y (mem_elements_node.mpr (Or.inr (Or.inr hy)))) q hR
  have hsub_lo_ge : ∀ {hi' : Option α} {x : α} {u : BinaryTree α},
      Ordered u → (∀ y ∈ elements u, x < y) →
      ∀ q ∈ leafIntervals (some x) hi' u, ∃ v, q.1 = some v ∧ x ≤ v := by
    intro hi' x u hu hxu
    induction u generalizing hi' x with
    | nil =>
      intro q hq; simp only [leafIntervals_nil,
        List.mem_singleton] at hq; subst hq
      exact ⟨x, rfl, le_rfl⟩
    | node a l r ihl ihr =>
      have hxa : x < a := hxu a (mem_elements_node.mpr (Or.inl rfl))
      intro q hq
      rcases List.mem_append.mp hq with hL | hR
      · exact ihl hu.1 (fun y hy => hxu y (mem_elements_node.mpr (Or.inr (Or.inl hy)))) q hL
      · obtain ⟨v, hv, hav⟩ := ihr hu.2.1 hu.2.2.2 q hR
        exact ⟨v, hv, le_trans (le_of_lt hxa) hav⟩
  have hOpt : OptLt g.1 g.2 :=
    optLt_of_leafIntervals (hsub g₁ hg₁).1 (optLt_of_leafIntervals ht hlt hbounds g₁ hg₁)
      (hsub g₁ hg₁).2 g h1
  induction t generalizing lo hi with
  | nil =>
    simp only [leafIntervals_nil, List.mem_singleton] at hg₁ hg₂
    exact hg₁.trans hg₂.symm
  | node a l r ihl ihr =>
    have ha := hbounds a (mem_elements_node.mpr (Or.inl rfl))
    have hboundsL : ∀ x ∈ elements l, InOpenInterval lo (some a) x :=
      fun x hx => ⟨(hbounds x (mem_elements_node.mpr (Or.inr (Or.inl hx)))).1,
        fun v hv => by cases hv; exact ht.2.2.1 x hx⟩
    have hboundsR : ∀ x ∈ elements r, InOpenInterval (some a) hi x :=
      fun x hx => ⟨fun u hu => by cases hu; exact ht.2.2.2 x hx,
        (hbounds x (mem_elements_node.mpr (Or.inr (Or.inr hx)))).2⟩
    have hltL : OptLt lo (some a) := fun u v hu hv => by cases hv; exact ha.1 u hu
    have hltR : OptLt (some a) hi := fun u v hu hv => by cases hu; exact ha.2 v hv
    have hcontra : ∀ {pL pR : Option α × Option α},
        pL ∈ leafIntervals lo (some a) l → pR ∈ leafIntervals (some a) hi r →
        g ∈ leafIntervals pL.1 pL.2 (subT pL.1 pL.2) →
        g ∈ leafIntervals pR.1 pR.2 (subT pR.1 pR.2) → False := by
      intro pL pR hpL hpR hgL hgR
      obtain ⟨v₁, hv₁, hv₁a⟩ := hsub_hi_le ht.1 ht.2.2.1 pL hpL
      have hpL_ord := (hsub pL (List.mem_append_left _ hpL)).1
      have hpL_sub := (hsub pL (List.mem_append_left _ hpL)).2
      generalize subT pL.1 pL.2 = tL at hpL_ord hpL_sub hgL
      rw [hv₁] at hgL
      obtain ⟨v₂, hv₂, hv₂v₁⟩ := hsub_hi_le hpL_ord (fun y hy => (hpL_sub y hy).2 v₁ hv₁) g hgL
      obtain ⟨u₁, hu₁, hau₁⟩ := hsub_lo_ge ht.2.1 ht.2.2.2 pR hpR
      have hpR_ord := (hsub pR (List.mem_append_right _ hpR)).1
      have hpR_sub := (hsub pR (List.mem_append_right _ hpR)).2
      generalize subT pR.1 pR.2 = tR at hpR_ord hpR_sub hgR
      rw [hu₁] at hgR
      obtain ⟨u₂, hu₂, hu₁u₂⟩ := hsub_lo_ge hpR_ord (fun y hy => (hpR_sub y hy).1 u₁ hu₁) g hgR
      exact lt_irrefl _ (lt_of_lt_of_le (hOpt u₂ v₂ hu₂ hv₂)
        (le_trans (le_trans hv₂v₁ hv₁a) (le_trans hau₁ hu₁u₂)))
    simp only [leafIntervals_node, List.mem_append] at hg₁ hg₂
    rcases hg₁ with hL1 | hR1 <;> rcases hg₂ with hL2 | hR2
    · exact ihl ht.1 hltL hboundsL (fun p hp => hsub p (List.mem_append_left _ hp)) hL1 hL2
    · exact absurd (hcontra hL1 hR2 h1 h2) id
    · exact absurd (hcontra hL2 hR1 h2 h1) id
    · exact ihr ht.2.1 hltR hboundsR (fun p hp => hsub p (List.mem_append_right _ hp)) hR1 hR2

end GapHelpers

section BlockTreeSim

variable {n : ℕ}

/-- Arboral ancestor-bracket property of a geometric row `X` with respect to last-touch timestamps
`τ : Fin n → ℕ`. -/
@[expose]
public def IsArboralRow (τ : Fin n → ℕ) (X : Finset (Fin n)) : Prop :=
  (∀ k (hi : Option (Fin n)), 1 ≤ τ k →
    (∃ v ∈ X, InOpenInterval (some k) hi v) →
    (∀ w, InOpenInterval (some k) hi w → τ w < τ k) →
    k ∈ X) ∧
  (∀ (lo : Option (Fin n)) k, 1 ≤ τ k →
    (∃ v ∈ X, InOpenInterval lo (some k) v) →
    (∀ w, InOpenInterval lo (some k) w → τ w < τ k) →
    k ∈ X)

/-- Recursive tree of equal-timestamp finger-encoded 2-3-4 blocks. -/
public inductive BlockTree (α : Type*)
  | empty : BlockTree α
  | block (ts : ℕ) (tree : SizedTree α) (children : Option α → Option α → BlockTree α) :
      BlockTree α

/-- Assemble a `BlockTree` on open interval `(lo, hi)` into a `BinaryTree`. -/
@[expose]
public def BlockTree.toBT {α : Type*} (lo hi : Option α) : BlockTree α → BinaryTree α
  | .empty => .nil
  | .block _ T ch => plugGaps (fun a b => (ch a b).toBT a b) lo hi T.tree.toFingerBT

/-- Total pure-`ℕ` potential of a `BlockTree` on `(lo, hi)`. -/
@[expose]
public def BlockTree.potential {α : Type*} (lo hi : Option α) : BlockTree α → ℕ
  | .empty => 0
  | .block _ T ch =>
      T.tree.potential +
        ((leafIntervals lo hi T.tree.toFingerBT).map fun g => (ch g.1 g.2).potential g.1 g.2).sum

/-- Validity invariant of a `BlockTree` on `(lo, hi)` with respect to timestamp map `τ`. -/
@[expose]
public def BlockTree.Valid (lo hi : Option (Fin n)) (τ : Fin n → ℕ) : BlockTree (Fin n) → Prop
  | .empty => ∀ x : Fin n, ¬ InOpenInterval lo hi x
  | .block ts T ch =>
      Is234 T.height T.tree ∧
      Ordered T.tree.toBT ∧
      (elements T.tree.toBT).Nonempty ∧
      (∀ x : Fin n, InOpenInterval lo hi x → τ x ≤ ts) ∧
      (∀ x : Fin n, x ∈ elements T.tree.toBT ↔ InOpenInterval lo hi x ∧ τ x = ts) ∧
      (∀ g ∈ leafIntervals lo hi T.tree.toFingerBT, (ch g.1 g.2).Valid g.1 g.2 τ)

/-- Every valid `BlockTree` assembles into an ordered BST containing all keys in `(lo, hi)`. -/
public theorem BlockTree.toBT_spec {lo hi : Option (Fin n)} {τ : Fin n → ℕ}
    {bt : BlockTree (Fin n)} (hv : bt.Valid lo hi τ) :
    Ordered (bt.toBT lo hi) ∧ ∀ x : Fin n, x ∈ elements (bt.toBT lo hi) ↔
      InOpenInterval lo hi x := by
  induction bt generalizing lo hi with
  | empty =>
    exact ⟨trivial, fun x => ⟨fun hx => by simp [BlockTree.toBT, elements] at hx,
      fun hx => absurd hx (hv x)⟩⟩
  | block ts T ch ih =>
    obtain ⟨hT234, hTord, _, _, hTmem, hch⟩ := hv
    obtain ⟨hFord, hFel⟩ := ordered_and_elements_toFingerBT hT234 hTord
    let gapSafe : Option (Fin n) → Option (Fin n) → BinaryTree (Fin n) := fun a b =>
      if (a, b) ∈ leafIntervals lo hi T.tree.toFingerBT then (ch a b).toBT a b else .nil
    have hplug_eq : (BlockTree.block ts T ch).toBT lo hi =
        plugGaps gapSafe lo hi T.tree.toFingerBT :=
      plugGaps_congr fun g hg => by simp [gapSafe, hg]
    have hgap_ord : ∀ a b, Ordered (gapSafe a b) := by
      intro a b
      by_cases hg : (a, b) ∈ leafIntervals lo hi T.tree.toFingerBT
      · simp only [gapSafe, hg, ↓reduceIte]; exact (ih a b (hch (a, b) hg)).1
      · simp [gapSafe, hg, Ordered]
    have hgap_int : ∀ a b x, x ∈ elements (gapSafe a b) → InOpenInterval a b x := by
      intro a b x hx
      by_cases hg : (a, b) ∈ leafIntervals lo hi T.tree.toFingerBT
      · simp only [gapSafe, hg, ↓reduceIte] at hx
        exact ((ih a b (hch (a, b) hg)).2 x).mp hx
      · simp [gapSafe, hg, elements] at hx
    have hT_int : ∀ x ∈ elements T.tree.toFingerBT, InOpenInterval lo hi x := by
      intro x hx; rw [hFel, hTmem] at hx; exact hx.1
    rw [hplug_eq]
    refine ⟨(ordered_and_inOpenInterval_plugGaps hgap_ord hgap_int hFord hT_int).1, fun x => ?_⟩
    rw [mem_elements_plugGaps_iff']
    constructor
    · rintro (hxT | ⟨p, hp, hxp⟩)
      · exact hT_int x hxT
      · exact inOpenInterval_sub_of_leafIntervals hFord hT_int p hp x (hgap_int p.1 p.2 x hxp)
    · intro hxI
      by_cases hxT : x ∈ elements T.tree.toFingerBT
      · exact Or.inl hxT
      · obtain ⟨g, hg, hgx⟩ := exists_mem_leafIntervals_of_not_mem hxI hxT
        refine Or.inr ⟨g, hg, ?_⟩
        simp only [gapSafe, hg, ↓reduceIte]
        exact ((ih g.1 g.2 (hch g hg)).2 x).mpr hgx

/-- Updating timestamps outside `(lo, hi)` (i.e., on keys disjoint from `(lo, hi)`) preserves
`BlockTree.Valid`. -/
private theorem BlockTree.valid_update_disjoint {lo hi : Option (Fin n)} {τ : Fin n → ℕ}
    {X : Finset (Fin n)} {tNew : ℕ} {bt : BlockTree (Fin n)}
    (hv : bt.Valid lo hi τ) (hdisj : ∀ x ∈ X, ¬ InOpenInterval lo hi x) :
    bt.Valid lo hi (fun x => if x ∈ X then tNew else τ x) := by
  induction bt generalizing lo hi with
  | empty => exact hv
  | block ts T ch ih =>
    obtain ⟨hT234, hTord, hTne, hTle, hTmem, hch⟩ := hv
    obtain ⟨hFord, hFel⟩ := ordered_and_elements_toFingerBT hT234 hTord
    have hT_int : ∀ x ∈ elements T.tree.toFingerBT, InOpenInterval lo hi x := by
      intro x hx; rw [hFel, hTmem] at hx; exact hx.1
    refine ⟨hT234, hTord, hTne, ?_, ?_, ?_⟩
    · intro x hx
      have hxX : x ∉ X := fun h => hdisj x h hx
      simp only [hxX, ↓reduceIte]; exact hTle x hx
    · intro x
      rw [hTmem]
      constructor
      · rintro ⟨hxI, hts⟩
        have hxX : x ∉ X := fun h => hdisj x h hxI
        simp only [hxX, ↓reduceIte]; exact ⟨hxI, hts⟩
      · rintro ⟨hxI, hts⟩
        have hxX : x ∉ X := fun h => hdisj x h hxI
        simp only [hxX, ↓reduceIte] at hts; exact ⟨hxI, hts⟩
    · intro g hg
      exact ih g.1 g.2 (hch g hg) (fun x hxX hxI =>
        hdisj x hxX (inOpenInterval_sub_of_leafIntervals hFord hT_int g hg x hxI))

private theorem sum_map_flatMap {β γ : Type*} (L : List β) (f : β → List γ) (w : γ → ℕ) :
    ((L.flatMap f).map w).sum = (L.map fun a => ((f a).map w).sum).sum := by
  induction L with
  | nil => rfl
  | cons a as ihL => simp [List.flatMap_cons, List.map_append, List.sum_append, ihL]

/-- Core recursive extraction: given a valid `BlockTree` on `(lo, hi)` and an arboral row `X`,
extract all keys of `X ∩ (lo, hi)` into a root-connected top tree `top` with untouched valid
remaining `BlockTree`s in its gaps, paying the touched-key cost entirely out of `potential`. -/
private theorem BlockTree.extract {lo hi : Option (Fin n)} {τ : Fin n → ℕ}
    {bt : BlockTree (Fin n)} (hv : bt.Valid lo hi τ) (hlt : OptLt lo hi)
    (X : Finset (Fin n)) (hArb : IsArboralRow τ X) :
    ∃ (top : BinaryTree (Fin n)) (rem : Option (Fin n) → Option (Fin n) → BlockTree (Fin n))
      (U : Finset (Fin n)),
      Ordered top ∧
      (∀ x, x ∈ elements top ↔ x ∈ X ∧ InOpenInterval lo hi x) ∧
      elements top ⊆ U ∧
      (∀ g ∈ leafIntervals lo hi top,
        (rem g.1 g.2).Valid g.1 g.2 τ ∧ ∀ x ∈ X, ¬ InOpenInterval g.1 g.2 x) ∧
      BSTReconfig (bt.toBT lo hi) (plugGaps (fun a b => (rem a b).toBT a b) lo hi top) U ∧
      U.card + ((leafIntervals lo hi top).map fun g => (rem g.1 g.2).potential g.1 g.2).sum ≤
        bt.potential lo hi := by
  classical
  induction bt generalizing lo hi with
  | empty =>
    refine ⟨.nil, fun _ _ => .empty, ∅, trivial, ?_, Finset.empty_subset _, ?_,
      bstReconfig_empty trivial, by simp [BlockTree.potential]⟩
    · intro x; simp [elements, hv x]
    · intro g hg; simp only [leafIntervals_nil,
      List.mem_singleton] at hg; subst hg
      exact ⟨hv, fun x _ => hv x⟩
  | block ts T ch ih =>
    obtain ⟨hT234, hTord, hTne, hTle, hTmem, hch⟩ := hv
    obtain ⟨hFord, hFel⟩ := ordered_and_elements_toFingerBT hT234 hTord
    have hT_int : ∀ x ∈ elements T.tree.toBT, InOpenInterval lo hi x :=
      fun x hx => ((hTmem x).mp hx).1
    have hTF_int : ∀ x ∈ elements T.tree.toFingerBT, InOpenInterval lo hi x :=
      fun x hx => hT_int x (hFel ▸ hx)
    let S := (elements T.tree.toBT).filter (· ∈ X)
    obtain ⟨topT, remT, UT, htopT_ord, hel_topT, hS_UT, hremT, hrecT, hpotT⟩ :=
      fingerSplitBatch_spec T S lo hi hT234 hTord (Finset.filter_subset _ _) hT_int
    have htopT_int : ∀ x ∈ elements topT, InOpenInterval lo hi x := by
      intro x hx; rw [hel_topT] at hx; exact hT_int x (Finset.mem_filter.mp hx).1
    let chBT : Option (Fin n) → Option (Fin n) → BinaryTree (Fin n) := fun a b =>
      if (a, b) ∈ leafIntervals lo hi T.tree.toFingerBT then (ch a b).toBT a b else .nil
    have hchBT_ord : ∀ a b, Ordered (chBT a b) := by
      intro a b
      by_cases hg : (a, b) ∈ leafIntervals lo hi T.tree.toFingerBT
      · simp only [chBT, hg, ↓reduceIte]; exact (BlockTree.toBT_spec (hch (a, b) hg)).1
      · simp [chBT, hg, Ordered]
    have hchBT_int : ∀ a b x, x ∈ elements (chBT a b) → InOpenInterval a b x := by
      intro a b x hx
      by_cases hg : (a, b) ∈ leafIntervals lo hi T.tree.toFingerBT
      · simp only [chBT, hg, ↓reduceIte] at hx
        exact ((BlockTree.toBT_spec (hch (a, b) hg)).2 x).mp hx
      · simp [chBT, hg, elements] at hx
    have hchBT_disj : ∀ a b, Disjoint (elements (chBT a b)) UT := by
      intro a b
      rw [Finset.disjoint_left]
      intro y hy hyUT
      by_cases hg : (a, b) ∈ leafIntervals lo hi T.tree.toFingerBT
      · have hyI : InOpenInterval a b y := hchBT_int a b y hy
        exact not_mem_elements_of_mem_leafIntervals hFord hg hyI (hrecT.rootConnected_src.1 hyUT)
      · simp [chBT, hg, elements] at hy
    have hrec_lift : BSTReconfig ((BlockTree.block ts T ch).toBT lo hi)
        (plugGaps (fun a' b' => plugGaps chBT a' b' (remT a' b').tree.toFingerBT) lo hi topT)
        UT := by
      have h1 := hrecT.liftPlugGaps hchBT_ord hchBT_int hTF_int hchBT_disj
      have hsrc : (BlockTree.block ts T ch).toBT lo hi =
          plugGaps chBT lo hi T.tree.toFingerBT :=
        plugGaps_congr fun g hg => by simp [chBT, hg]
      rw [← hsrc, plugGaps_plugGaps] at h1
      exact h1
    have hleaf_eq :
        (leafIntervals lo hi topT).flatMap
          (fun g => leafIntervals g.1 g.2 (remT g.1 g.2).tree.toFingerBT) =
        leafIntervals lo hi T.tree.toFingerBT := by
      rw [← leafIntervals_plugGaps (fun a b => (remT a b).tree.toFingerBT) lo hi topT]
      exact (leafIntervals_eq_of_same_elements hrecT.ordered_src hrecT.ordered_dst
        hrecT.elements_eq).symm
    have hno_X_of_nonempty : ∀ g' ∈ leafIntervals lo hi topT,
        (elements (remT g'.1 g'.2).tree.toBT).Nonempty →
        ∀ x ∈ X, ¬ InOpenInterval g'.1 g'.2 x := by
      intro g' hg' hne x hxX hxg'
      have hx_lo_hi : InOpenInterval lo hi x :=
        inOpenInterval_sub_of_leafIntervals htopT_ord htopT_int g' hg' x hxg'
      have hx_notT : x ∉ elements T.tree.toBT := by
        intro hxT
        have hxS : x ∈ elements topT := by rw [hel_topT]; exact Finset.mem_filter.mpr ⟨hxT, hxX⟩
        exact not_mem_elements_of_mem_leafIntervals htopT_ord hg' hxg' hxS
      have hx_notTF : x ∉ elements T.tree.toFingerBT := by rwa [hFel]
      obtain ⟨g, hg, hgx⟩ := exists_mem_leafIntervals_of_not_mem hx_lo_hi hx_notTF
      have hts_pos : 1 ≤ ts := by
        have hlt_ts : τ x < ts := by
          have hle := hTle x hx_lo_hi
          have hne_ts : τ x ≠ ts := fun heq => hx_notT ((hTmem x).mpr ⟨hx_lo_hi, heq⟩)
          omega
        omega
      have hgap_lt : ∀ w, InOpenInterval g.1 g.2 w → τ w < ts := by
        intro w hgw
        have hw_lh := inOpenInterval_sub_of_leafIntervals hFord hTF_int g hg w hgw
        have hw_notT : w ∉ elements T.tree.toBT := by
          rw [← hFel]; exact not_mem_elements_of_mem_leafIntervals hFord hg hgw
        have hle := hTle w hw_lh
        have hne_ts : τ w ≠ ts := fun heq => hw_notT ((hTmem w).mpr ⟨hw_lh, heq⟩)
        omega
      obtain ⟨hend1, hend2⟩ := leafIntervals_endpoints_mem g hg
      have hleft_in_topT : ∀ k, g.1 = some k → k ∈ elements T.tree.toFingerBT →
          k ∈ elements topT := by
        intro k hk1 hkT
        have hkT' : k ∈ elements T.tree.toBT := hFel ▸ hkT
        have htk : τ k = ts := ((hTmem k).mp hkT').2
        have hkX : k ∈ X := hArb.1 k g.2 (htk.symm ▸ hts_pos)
          ⟨x, hxX, hk1 ▸ hgx⟩ (fun w hw => htk.symm ▸ hgap_lt w (hk1 ▸ hw))
        rw [hel_topT]; exact Finset.mem_filter.mpr ⟨hkT', hkX⟩
      have hright_in_topT : ∀ k, g.2 = some k → k ∈ elements T.tree.toFingerBT →
          k ∈ elements topT := by
        intro k hk2 hkT
        have hkT' : k ∈ elements T.tree.toBT := hFel ▸ hkT
        have htk : τ k = ts := ((hTmem k).mp hkT').2
        have hkX : k ∈ X := hArb.2 g.1 k (htk.symm ▸ hts_pos)
          ⟨x, hxX, hk2 ▸ hgx⟩ (fun w hw => htk.symm ▸ hgap_lt w (hk2 ▸ hw))
        rw [hel_topT]; exact Finset.mem_filter.mpr ⟨hkT', hkX⟩
      obtain ⟨y, hy⟩ := hne
      have ⟨hyT, hyg'⟩ := ((hremT g' hg').2.2 y).mp hy
      have hy_not_g : ¬ InOpenInterval g.1 g.2 y := fun h =>
        not_mem_elements_of_mem_leafIntervals hFord hg h (hFel.symm ▸ hyT)
      by_cases h1 : ∀ u, g.1 = some u → u < y
      · have h2 : ∃ v, g.2 = some v ∧ v ≤ y := by
          by_contra hno
          push Not at hno
          exact hy_not_g ⟨h1, hno⟩
        obtain ⟨v, hv, hvy⟩ := h2
        rcases hend2 with hEqHi | ⟨v', hv', hv'T⟩
        · have hvhi : hi = some v := hEqHi.symm.trans hv
          exact lt_irrefl _ (lt_of_lt_of_le ((hT_int y hyT).2 v hvhi) hvy)
        · have hv_eq : v' = v := Option.some.inj (hv'.symm.trans hv)
          rcases hv_eq with rfl
          have hv_topT : v' ∈ elements topT := hright_in_topT v' hv hv'T
          have hxv : x < v' := hgx.2 v' hv
          have hvg' : InOpenInterval g'.1 g'.2 v' :=
            ⟨fun u hu => lt_trans (hxg'.1 u hu) hxv,
             fun w hw => lt_of_le_of_lt hvy (hyg'.2 w hw)⟩
          exact not_mem_elements_of_mem_leafIntervals htopT_ord hg' hvg' hv_topT
      · push Not at h1
        obtain ⟨u, hu, hyu⟩ := h1
        rcases hend1 with hEqLo | ⟨u', hu', hu'T⟩
        · have hulo : lo = some u := hEqLo.symm.trans hu
          exact lt_irrefl _ (lt_of_le_of_lt hyu ((hT_int y hyT).1 u hulo))
        · have hu_eq : u' = u := Option.some.inj (hu'.symm.trans hu)
          rcases hu_eq with rfl
          have hu_topT : u' ∈ elements topT := hleft_in_topT u' hu hu'T
          have hux : u' < x := hgx.1 u' hu
          have hug' : InOpenInterval g'.1 g'.2 u' :=
            ⟨fun w hw => lt_of_lt_of_le (hyg'.1 w hw) hyu,
             fun w hw => lt_trans hux (hxg'.2 w hw)⟩
          exact not_mem_elements_of_mem_leafIntervals htopT_ord hg' hug' hu_topT
    have hper_gap : ∀ g' ∈ leafIntervals lo hi topT,
        ∃ (top_g : BinaryTree (Fin n))
          (rem_g : Option (Fin n) → Option (Fin n) → BlockTree (Fin n))
          (U_g : Finset (Fin n)),
          Ordered top_g ∧
          (∀ x, x ∈ elements top_g ↔ x ∈ X ∧ InOpenInterval g'.1 g'.2 x) ∧
          elements top_g ⊆ U_g ∧
          (∀ g'' ∈ leafIntervals g'.1 g'.2 top_g,
            (rem_g g''.1 g''.2).Valid g''.1 g''.2 τ ∧ ∀ x ∈ X, ¬ InOpenInterval g''.1 g''.2 x) ∧
          BSTReconfig (plugGaps chBT g'.1 g'.2 (remT g'.1 g'.2).tree.toFingerBT)
            (plugGaps (fun a b => (rem_g a b).toBT a b) g'.1 g'.2 top_g) U_g ∧
          U_g.card +
              ((leafIntervals g'.1 g'.2 top_g).map fun g'' =>
                (rem_g g''.1 g''.2).potential g''.1 g''.2).sum ≤
            (remT g'.1 g'.2).tree.potential +
              ((leafIntervals g'.1 g'.2 (remT g'.1 g'.2).tree.toFingerBT).map fun g =>
                (ch g.1 g.2).potential g.1 g.2).sum := by
      intro g' hg'
      obtain ⟨hR234, hRord, hRmem⟩ := hremT g' hg'
      have hsub_leaf : ∀ g ∈ leafIntervals g'.1 g'.2 (remT g'.1 g'.2).tree.toFingerBT,
          g ∈ leafIntervals lo hi T.tree.toFingerBT := by
        intro g hg
        rw [← hleaf_eq, List.mem_flatMap]
        exact ⟨g', hg', hg⟩
      by_cases hne : (elements (remT g'.1 g'.2).tree.toBT).Nonempty
      · have hnoX := hno_X_of_nonempty g' hg' hne
        let B : BlockTree (Fin n) := .block ts (remT g'.1 g'.2) ch
        have hB_valid : B.Valid g'.1 g'.2 τ := by
          refine ⟨hR234, hRord, hne, ?_, ?_, fun g hg => hch g (hsub_leaf g hg)⟩
          · intro x hx
            exact hTle x (inOpenInterval_sub_of_leafIntervals htopT_ord htopT_int g' hg' x hx)
          · intro x
            rw [hRmem x, hTmem x]
            exact ⟨fun ⟨⟨_, hts⟩, hxg'⟩ => ⟨hxg', hts⟩, fun ⟨hxg', hts⟩ =>
              ⟨⟨inOpenInterval_sub_of_leafIntervals htopT_ord htopT_int g' hg' x hxg', hts⟩,
                hxg'⟩⟩
        have hB_eq : plugGaps chBT g'.1 g'.2 (remT g'.1 g'.2).tree.toFingerBT =
            B.toBT g'.1 g'.2 :=
          plugGaps_congr fun g hg => by simp [chBT, hsub_leaf g hg]
        refine ⟨.nil, fun _ _ => B, ∅, trivial, ?_, Finset.empty_subset _, ?_, ?_, ?_⟩
        · intro x; simp only [elements, Finset.notMem_empty, false_iff, not_and]
          exact fun hxX => hnoX x hxX
        · intro g'' hg''
          simp only [leafIntervals_nil, List.mem_singleton] at hg''; subst hg''
          exact ⟨hB_valid, hnoX⟩
        · rw [hB_eq]
          exact bstReconfig_empty (BlockTree.toBT_spec hB_valid).1
        · simp [B, BlockTree.potential]
      · have hemp : elements (remT g'.1 g'.2).tree.toBT = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hne
        have hsz0 : (remT g'.1 g'.2).tree.size = 0 := by
          rw [← card_elements_toBT hRord, hemp, Finset.card_empty]
        have hleaf : (remT g'.1 g'.2).tree = .leaf := size_eq_zero_iff.mp hsz0
        have hg'_in_T : g' ∈ leafIntervals lo hi T.tree.toFingerBT :=
          hsub_leaf g' (by rw [hleaf]; simp [toFingerBT])
        have hg'_lt : OptLt g'.1 g'.2 := optLt_of_leafIntervals htopT_ord hlt htopT_int g' hg'
        obtain ⟨top_g, rem_g, U_g, hord_g, hel_g, hsub_g, hrem_g, hrec_g, hpot_g⟩ :=
          ih g'.1 g'.2 (hch g' hg'_in_T) hg'_lt
        refine ⟨top_g, rem_g, U_g, hord_g, hel_g, hsub_g, hrem_g, ?_, ?_⟩
        · rw [hleaf]
          change BSTReconfig (chBT g'.1 g'.2) _ U_g
          simp only [chBT, hg'_in_T, ↓reduceIte]
          exact hrec_g
        · rw [hleaf]
          simpa [toFingerBT, potential_leaf] using hpot_g
    let topG : Option (Fin n) → Option (Fin n) → BinaryTree (Fin n) := fun a b =>
      if h : (a, b) ∈ leafIntervals lo hi topT then (hper_gap (a, b) h).choose else .nil
    let remG : Option (Fin n) → Option (Fin n) → Option (Fin n) → Option (Fin n) →
        BlockTree (Fin n) := fun a b =>
      if h : (a, b) ∈ leafIntervals lo hi topT then
        (hper_gap (a, b) h).choose_spec.choose
      else fun _ _ => .empty
    let UG : Option (Fin n) → Option (Fin n) → Finset (Fin n) := fun a b =>
      if h : (a, b) ∈ leafIntervals lo hi topT then
        (hper_gap (a, b) h).choose_spec.choose_spec.choose
      else ∅
    have hgap_spec : ∀ g' ∈ leafIntervals lo hi topT,
        Ordered (topG g'.1 g'.2) ∧
        (∀ x, x ∈ elements (topG g'.1 g'.2) ↔ x ∈ X ∧ InOpenInterval g'.1 g'.2 x) ∧
        elements (topG g'.1 g'.2) ⊆ UG g'.1 g'.2 ∧
        (∀ g'' ∈ leafIntervals g'.1 g'.2 (topG g'.1 g'.2),
          (remG g'.1 g'.2 g''.1 g''.2).Valid g''.1 g''.2 τ ∧
          ∀ x ∈ X, ¬ InOpenInterval g''.1 g''.2 x) ∧
        BSTReconfig (plugGaps chBT g'.1 g'.2 (remT g'.1 g'.2).tree.toFingerBT)
          (plugGaps (fun a b => (remG g'.1 g'.2 a b).toBT a b) g'.1 g'.2 (topG g'.1 g'.2))
          (UG g'.1 g'.2) ∧
        (UG g'.1 g'.2).card +
            ((leafIntervals g'.1 g'.2 (topG g'.1 g'.2)).map fun g'' =>
              (remG g'.1 g'.2 g''.1 g''.2).potential g''.1 g''.2).sum ≤
          (remT g'.1 g'.2).tree.potential +
            ((leafIntervals g'.1 g'.2 (remT g'.1 g'.2).tree.toFingerBT).map fun g =>
              (ch g.1 g.2).potential g.1 g.2).sum := by
      intro g' hg'
      have hspec := (hper_gap g' hg').choose_spec.choose_spec.choose_spec
      simpa only [topG, remG, UG, hg', ↓reduceDIte] using hspec
    let topAll := plugGaps topG lo hi topT
    let remAll : Option (Fin n) → Option (Fin n) → BlockTree (Fin n) := fun a b =>
      match (leafIntervals lo hi topT).find? (fun g' =>
        decide ((a, b) ∈ leafIntervals g'.1 g'.2 (topG g'.1 g'.2))) with
      | some g' => remG g'.1 g'.2 a b
      | none => .empty
    have hremAll_eq : ∀ g' ∈ leafIntervals lo hi topT,
        ∀ g'' ∈ leafIntervals g'.1 g'.2 (topG g'.1 g'.2),
        remAll g''.1 g''.2 = remG g'.1 g'.2 g''.1 g''.2 := by
      intro g' hg' g'' hg''
      let pred : Option (Fin n) × Option (Fin n) → Bool :=
        fun x => decide (g'' ∈ leafIntervals x.1 x.2 (topG x.1 x.2))
      have hex : ∃ p ∈ leafIntervals lo hi topT, pred p = true :=
        ⟨g', hg', decide_eq_true hg''⟩
      obtain ⟨p, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
      have hp_mem := List.mem_of_find?_eq_some hfind
      have hp_bool : pred p = true := List.find?_some hfind
      have hp_pred : g'' ∈ leafIntervals p.1 p.2 (topG p.1 p.2) := of_decide_eq_true hp_bool
      have hpeq : p = g' := leafIntervals_subinterval_unique htopT_ord hlt htopT_int topG
        (fun q hq => ⟨(hgap_spec q hq).1, fun x hx => ((hgap_spec q hq).2.1 x).mp hx |>.2⟩)
        hp_mem hg' hp_pred hg''
      subst hpeq
      have hfind' : (leafIntervals lo hi topT).find? (fun g' =>
          decide ((g''.1, g''.2) ∈ leafIntervals g'.1 g'.2 (topG g'.1 g'.2))) = some p := by
        simpa [pred] using hfind
      simp only [remAll, hfind']
    have hrec_gaps := bstReconfig_plugGaps_gaps
      (fun a b => plugGaps chBT a b (remT a b).tree.toFingerBT)
      (fun a b => plugGaps (fun u v => (remG a b u v).toBT u v) a b (topG a b))
      UG htopT_ord htopT_int (fun g' hg' => by
        refine ⟨(hgap_spec g' hg').2.2.2.2.1, fun y hy => ?_⟩
        obtain ⟨hR234, hRord, hRmem⟩ := hremT g' hg'
        obtain ⟨hRFord, hRFel⟩ := ordered_and_elements_toFingerBT hR234 hRord
        rw [mem_elements_plugGaps_iff'] at hy
        rcases hy with hyR | ⟨p, hp, hyp⟩
        · exact ((hRmem y).mp (hRFel ▸ hyR)).2
        · exact inOpenInterval_sub_of_leafIntervals hRFord
            (fun z hz => ((hRmem z).mp (hRFel ▸ hz)).2) p hp y (hchBT_int p.1 p.2 y hyp))
    have hdst_eq :
        plugGaps (fun a b => plugGaps (fun u v => (remG a b u v).toBT u v) a b (topG a b))
          lo hi topT =
        plugGaps (fun a b => (remAll a b).toBT a b) lo hi topAll := by
      rw [show topAll = plugGaps topG lo hi topT from rfl, plugGaps_plugGaps]
      exact plugGaps_congr fun g' hg' =>
        plugGaps_congr fun g'' hg'' => by rw [hremAll_eq g' hg' g'' hg'']
    rw [hdst_eq] at hrec_gaps
    let UAll := UT ∪ (elements topT ∪
      (leafIntervals lo hi topT).foldr (fun p acc => UG p.1 p.2 ∪ acc) ∅)
    have hrecAll : BSTReconfig ((BlockTree.block ts T ch).toBT lo hi)
        (plugGaps (fun a b => (remAll a b).toBT a b) lo hi topAll) UAll :=
      hrec_lift.trans hrec_gaps
    have htopG_ord : ∀ a b, Ordered (topG a b) := by
      intro a b
      by_cases hg : (a, b) ∈ leafIntervals lo hi topT
      · exact (hgap_spec (a, b) hg).1
      · simp [topG, hg, Ordered]
    have htopG_int : ∀ a b x, x ∈ elements (topG a b) → InOpenInterval a b x := by
      intro a b x hx
      by_cases hg : (a, b) ∈ leafIntervals lo hi topT
      · exact ((hgap_spec (a, b) hg).2.1 x).mp hx |>.2
      · simp [topG, hg, elements] at hx
    have htopAll_ord : Ordered topAll :=
      (ordered_and_inOpenInterval_plugGaps htopG_ord htopG_int htopT_ord htopT_int).1
    have htopAll_el : ∀ x, x ∈ elements topAll ↔ x ∈ X ∧ InOpenInterval lo hi x := by
      intro x
      simp only [topAll, mem_elements_plugGaps_iff']
      constructor
      · rintro (hxS | ⟨g', hg', hxg'⟩)
        · rw [hel_topT] at hxS
          exact ⟨(Finset.mem_filter.mp hxS).2, hT_int x (Finset.mem_filter.mp hxS).1⟩
        · obtain ⟨hxX, hxg'I⟩ := ((hgap_spec g' hg').2.1 x).mp hxg'
          exact ⟨hxX, inOpenInterval_sub_of_leafIntervals htopT_ord htopT_int g' hg' x hxg'I⟩
      · rintro ⟨hxX, hxI⟩
        by_cases hxS : x ∈ elements topT
        · exact Or.inl hxS
        · obtain ⟨g', hg', hxg'⟩ := exists_mem_leafIntervals_of_not_mem hxI hxS
          exact Or.inr ⟨g', hg', ((hgap_spec g' hg').2.1 x).mpr ⟨hxX, hxg'⟩⟩
    have htopAll_sub : elements topAll ⊆ UAll := by
      intro x hx
      simp only [topAll, mem_elements_plugGaps_iff'] at hx
      rcases hx with hxS | ⟨g', hg', hxg'⟩
      · exact Finset.mem_union_left _ (hS_UT (hel_topT ▸ hxS))
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
        have hfold_mem : ∀ (L : List (Option (Fin n) × Option (Fin n))),
            g' ∈ L → x ∈ UG g'.1 g'.2 →
            x ∈ L.foldr (fun p acc => UG p.1 p.2 ∪ acc) ∅ := by
          intro L; induction L with
          | nil => intro h; simp at h
          | cons p ps ihL =>
            intro hmem hxU
            rcases List.mem_cons.mp hmem with rfl | htl
            · exact Finset.mem_union_left _ hxU
            · exact Finset.mem_union_right _ (ihL htl hxU)
        exact hfold_mem _ hg' ((hgap_spec g' hg').2.2.1 hxg')
    have hUAll_eq : UAll = UT ∪
        (leafIntervals lo hi topT).foldr (fun p acc => UG p.1 p.2 ∪ acc) ∅ := by
      ext y; simp only [UAll, Finset.mem_union]
      constructor
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inl (hS_UT (hel_topT ▸ h))
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    have hUAll_card : UAll.card ≤
        UT.card + ((leafIntervals lo hi topT).map fun p => (UG p.1 p.2).card).sum := by
      rw [hUAll_eq]
      exact (Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (card_foldr_union_le _ UG) _)
    have hsum_pot :
        ((leafIntervals lo hi topAll).map fun g => (remAll g.1 g.2).potential g.1 g.2).sum =
        ((leafIntervals lo hi topT).map fun g' =>
          ((leafIntervals g'.1 g'.2 (topG g'.1 g'.2)).map fun g'' =>
            (remG g'.1 g'.2 g''.1 g''.2).potential g''.1 g''.2).sum).sum := by
      rw [show topAll = plugGaps topG lo hi topT from rfl, leafIntervals_plugGaps, sum_map_flatMap]
      congr 1
      exact List.map_congr_left fun g' hg' => by
        congr 1
        exact List.map_congr_left fun g'' hg'' => by rw [hremAll_eq g' hg' g'' hg'']
    have hsum_ch :
        ((leafIntervals lo hi topT).map fun g' =>
          ((leafIntervals g'.1 g'.2 (remT g'.1 g'.2).tree.toFingerBT).map fun g =>
            (ch g.1 g.2).potential g.1 g.2).sum).sum =
        ((leafIntervals lo hi T.tree.toFingerBT).map fun g =>
          (ch g.1 g.2).potential g.1 g.2).sum := by
      rw [← hleaf_eq, sum_map_flatMap]
    have hsum_le :
        ∀ (L : List (Option (Fin n) × Option (Fin n)))
          (f₁ f₂ f₃ f₄ : Option (Fin n) × Option (Fin n) → ℕ),
          (∀ p ∈ L, f₁ p + f₂ p ≤ f₃ p + f₄ p) →
          (L.map f₁).sum + (L.map f₂).sum ≤ (L.map f₃).sum + (L.map f₄).sum := by
      intro L f₁ f₂ f₃ f₄ hle
      induction L with
      | nil => simp
      | cons p ps ihL =>
        have h1 := hle p List.mem_cons_self
        have h2 := ihL (fun q hq => hle q (List.mem_cons_of_mem _ hq))
        simp only [List.map_cons, List.sum_cons]; omega
    have hsum_gaps := hsum_le (leafIntervals lo hi topT)
      (fun g' => (UG g'.1 g'.2).card)
      (fun g' => ((leafIntervals g'.1 g'.2 (topG g'.1 g'.2)).map fun g'' =>
        (remG g'.1 g'.2 g''.1 g''.2).potential g''.1 g''.2).sum)
      (fun g' => (remT g'.1 g'.2).tree.potential)
      (fun g' => ((leafIntervals g'.1 g'.2 (remT g'.1 g'.2).tree.toFingerBT).map fun g =>
        (ch g.1 g.2).potential g.1 g.2).sum)
      (fun g' hg' => (hgap_spec g' hg').2.2.2.2.2)
    refine ⟨topAll, remAll, UAll, htopAll_ord, htopAll_el, htopAll_sub, ?_, hrecAll, ?_⟩
    · intro g'' hg''
      rw [show topAll = plugGaps topG lo hi topT from rfl, leafIntervals_plugGaps,
        List.mem_flatMap] at hg''
      obtain ⟨g', hg', hg''_in⟩ := hg''
      rw [hremAll_eq g' hg' g'' hg''_in]
      exact (hgap_spec g' hg').2.2.2.1 g'' hg''_in
    · simp only [BlockTree.potential]
      rw [hsum_pot]
      rw [hsum_ch] at hsum_gaps
      omega

/-- Single-step block-tree transition on receiving a nonempty arboral row `X` at timestamp
`tNew`: returns the updated `BlockTree` `bt'` and touched set `U` with `X ⊆ U`,
`BSTReconfig (bt.toBT none none) (bt'.toBT none none) U`, and
`U.card + bt'.potential none none ≤ bt.potential none none + 2424 * X.card`. -/
public theorem BlockTree.step_spec {τ : Fin n → ℕ} {bt : BlockTree (Fin n)}
    (hv : bt.Valid none none τ) (X : Finset (Fin n)) (hXne : X.Nonempty) (tNew : ℕ)
    (hArb : IsArboralRow τ X) (htNew : ∀ x : Fin n, τ x < tNew) :
    ∃ (bt' : BlockTree (Fin n)) (U : Finset (Fin n)),
      bt'.Valid none none (fun x => if x ∈ X then tNew else τ x) ∧
      X ⊆ U ∧
      BSTReconfig (bt.toBT none none) (bt'.toBT none none) U ∧
      U.card + bt'.potential none none ≤ bt.potential none none + 2424 * X.card := by
  obtain ⟨top, rem, U, htop_ord, htop_el, htop_U, hrem, hrec1, hpot1⟩ :=
    BlockTree.extract hv (fun _ _ h => by cases h) X hArb
  have htop_eq : elements top = X := by
    ext x; rw [htop_el]; simp
  have hX_U : X ⊆ U := htop_eq ▸ htop_U
  let Tnew := ofFinset X
  obtain ⟨hTn234, hTnOrd, hTnEl⟩ := ofFinset_spec X
  obtain ⟨hTnFord, hTnFel⟩ := ordered_and_elements_toFingerBT hTn234 hTnOrd
  have hel_eq : elements top = elements Tnew.tree.toFingerBT := by
    rw [htop_eq, hTnFel, hTnEl]
  have hrec_top : BSTReconfig top Tnew.tree.toFingerBT X := by
    rw [← htop_eq]
    exact BSTReconfig.of_all_touched htop_ord hTnFord hel_eq
  let remBT : Option (Fin n) → Option (Fin n) → BinaryTree (Fin n) := fun a b =>
    if (a, b) ∈ leafIntervals none none top then (rem a b).toBT a b else .nil
  have hremBT_ord : ∀ a b, Ordered (remBT a b) := by
    intro a b
    by_cases hg : (a, b) ∈ leafIntervals none none top
    · simp only [remBT, hg, ↓reduceIte]; exact (BlockTree.toBT_spec (hrem (a, b) hg).1).1
    · simp [remBT, hg, Ordered]
  have hremBT_int : ∀ a b x, x ∈ elements (remBT a b) → InOpenInterval a b x := by
    intro a b x hx
    by_cases hg : (a, b) ∈ leafIntervals none none top
    · simp only [remBT, hg, ↓reduceIte] at hx
      exact ((BlockTree.toBT_spec (hrem (a, b) hg).1).2 x).mp hx
    · simp [remBT, hg, elements] at hx
  have hremBT_disj : ∀ a b, Disjoint (elements (remBT a b)) X := by
    intro a b
    rw [Finset.disjoint_left]; intro y hy hyX
    by_cases hg : (a, b) ∈ leafIntervals none none top
    · exact (hrem (a, b) hg).2 y hyX (hremBT_int a b y hy)
    · simp [remBT, hg, elements] at hy
  have htop_int : ∀ x ∈ elements top, InOpenInterval none none x :=
    fun _ _ => ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  have hrec2 := hrec_top.liftPlugGaps (lo := none) (hi := none)
    hremBT_ord hremBT_int htop_int hremBT_disj
  have hleaf_eq : leafIntervals none none top = leafIntervals none none Tnew.tree.toFingerBT :=
    leafIntervals_eq_of_same_elements htop_ord hTnFord hel_eq
  have hplug1 : plugGaps (fun a b => (rem a b).toBT a b) none none top =
      plugGaps remBT none none top :=
    plugGaps_congr fun g hg => by simp [remBT, hg]
  have hplug2 : plugGaps remBT none none Tnew.tree.toFingerBT =
      plugGaps (fun a b => (rem a b).toBT a b) none none Tnew.tree.toFingerBT :=
    plugGaps_congr fun g hg => by simp [remBT, hleaf_eq, hg]
  rw [← hplug1, hplug2] at hrec2
  let bt' : BlockTree (Fin n) := .block tNew Tnew rem
  have hrec_all : BSTReconfig (bt.toBT none none) (bt'.toBT none none) U := by
    have h1 := hrec1.trans hrec2
    have hUX : U ∪ X = U := Finset.union_eq_left.mpr hX_U
    rwa [hUX] at h1
  have hbt'_valid : bt'.Valid none none (fun x => if x ∈ X then tNew else τ x) := by
    refine ⟨hTn234, hTnOrd, hTnEl.symm ▸ hXne, ?_, ?_, ?_⟩
    · intro x _
      by_cases hx : x ∈ X
      · simp [hx]
      · simp only [hx, ↓reduceIte]; exact le_of_lt (htNew x)
    · intro x
      rw [hTnEl]
      by_cases hx : x ∈ X
      · simp [hx]
      · have hlt := htNew x
        simp only [hx, ↓reduceIte, false_iff, not_and]
        intro _; omega
    · intro g hg
      rw [← hleaf_eq] at hg
      exact BlockTree.valid_update_disjoint (hrem g hg).1 (hrem g hg).2
  have hpot_Tnew : Tnew.tree.potential ≤ 2424 * X.card := by
    have h1 := potential_le Tnew.tree
    rw [← card_elements_toBT hTnOrd, hTnEl] at h1
    exact h1
  refine ⟨bt', U, hbt'_valid, hX_U, hrec_all, ?_⟩
  simp only [bt', BlockTree.potential, ← hleaf_eq]
  omega

/-- Initial `BlockTree` containing all `n` keys at timestamp `0`. -/
public def initBlockTree (n : ℕ) : BlockTree (Fin n) :=
  if n = 0 then .empty
  else .block 0 (ofFinset Finset.univ) (fun _ _ => .empty)

/-- The initial `BlockTree` is valid for the all-zero timestamp map. -/
public theorem initBlockTree_valid (n : ℕ) :
    (initBlockTree n).Valid none none (fun _ => 0) := by
  by_cases hn : n = 0
  · subst hn; simp only [initBlockTree, ↓reduceIte, BlockTree.Valid]
    intro x; exact Fin.elim0 x
  · simp only [initBlockTree, hn, ↓reduceIte, BlockTree.Valid]
    obtain ⟨h234, hord, hel⟩ := ofFinset_spec (Finset.univ : Finset (Fin n))
    obtain ⟨hFord, hFel⟩ := ordered_and_elements_toFingerBT h234 hord
    refine ⟨h234, hord, ?_, fun _ _ => le_rfl, fun x => by simp [hel], ?_⟩
    · rw [hel]; exact ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    · intro g hg x hx
      have hxmem : x ∈ elements (ofFinset (Finset.univ : Finset (Fin n))).tree.toFingerBT := by
        rw [hFel, hel]; exact Finset.mem_univ x
      exact not_mem_elements_of_mem_leafIntervals hFord hg hx hxmem

/-- The potential of `initBlockTree n` is at most `2424 * n`. -/
public theorem initBlockTree_potential_le (n : ℕ) :
    (initBlockTree n).potential none none ≤ 2424 * n := by
  by_cases hn : n = 0
  · subst hn; simp [initBlockTree, BlockTree.potential]
  · simp only [initBlockTree, hn, ↓reduceIte, BlockTree.potential]
    obtain ⟨_, hord, hel⟩ := ofFinset_spec (Finset.univ : Finset (Fin n))
    have hsum0 :
        ((leafIntervals none none
            (ofFinset (Finset.univ : Finset (Fin n))).tree.toFingerBT).map
          fun _ => (0 : ℕ)).sum = 0 := by simp
    have hpot := potential_le (ofFinset (Finset.univ : Finset (Fin n))).tree
    rw [← card_elements_toBT hord, hel, Finset.card_univ, Fintype.card_fin] at hpot
    rw [hsum0]
    omega

end BlockTreeSim

end Papers.arxiv_2407_03666
