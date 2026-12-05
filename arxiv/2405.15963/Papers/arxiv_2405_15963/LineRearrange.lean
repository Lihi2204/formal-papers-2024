module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Dallot, Maciej Pacut, Marcin
   Bienkowski, Darya Melnyk, Stefan Schmid, "Learning Minimum Linear Arrangement of Cliques and
   Lines", arXiv:2405.15963, https://arxiv.org/abs/2405.15963. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15963.BlockMove

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Path Orientations and Block Rearrangement Primitives for Line Graphs

This module provides the deterministic path-orientation and block-rearrangement operations used by
Algorithm 2 (`alg:lines`, Section 4) of Julien Dallot, Maciej Pacut, Marcin Bienkowski, Darya
Melnyk, and Stefan Schmid, *Learning Minimum Linear Arrangement of Cliques and Lines*
(`arXiv:2405.15963`).

## Main definitions

* `Papers.arxiv_2405_15963.orientedAlong`: predicate stating that a permutation places a list
  in strictly increasing order.
* `Papers.arxiv_2405_15963.pathPairs`: set `L_{\vec{X}}` of ordered vertex pairs following a
  path ordering `L`.
* `Papers.arxiv_2405_15963.rearrangeBlock`: reorders a contiguous block `L.toFinset` into the
  exact order of `L` without moving any vertex outside `L.toFinset`.
* `Papers.arxiv_2405_15963.mergedPathOrder`: canonical path ordering of `X ∪ Z` after a valid
  line merge step `r = (x, z)`.

## Main results

* `card_pathPairs`, `pathPairs_append`: pair-count and union decompositions for `pathPairs`.
* `moveBlockTo_isMinLA_line_pre`, `moveBlockTo_orientedAlong_iff`: moving a component preserves
  `IsMinLA` and all component orientations before rearranging.
* `rearrangeBlock_isMinLA_line`, `kendallDist_rearrangeBlock`: rearranging a contiguous merged
  block yields a valid MinLA with exact Kendall's tau distance `|pathPairs L.reverse ∩ L_π|`.
-/

public section

namespace Papers.arxiv_2405_15963

/-! ### Path orientations and `pathPairs` -/

/-- A permutation `π` is oriented along a list `L` if elements of `L` appear in strictly increasing
position order under `π`. -/
abbrev orientedAlong {n : ℕ} (π : Equiv.Perm (Fin n)) (L : List (Fin n)) : Prop :=
  ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j → π (L[i]'hi) < π (L[j]'hj)

/-- The set `L_{\vec{L}}` of ordered pairs `(u, v)` of elements of `L` such that `u` precedes `v`
in `L`. -/
def pathPairs {n : ℕ} (L : List (Fin n)) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦
    p.1 ∈ L ∧ p.2 ∈ L ∧ L.idxOf p.1 < L.idxOf p.2

/-- Membership characterization of `pathPairs`. -/
theorem mem_pathPairs {n : ℕ} {L : List (Fin n)} {p : Fin n × Fin n} :
    p ∈ pathPairs L ↔ p.1 ∈ L ∧ p.2 ∈ L ∧ L.idxOf p.1 < L.idxOf p.2 := by
  simp [pathPairs]

/-- Index characterization of `pathPairs` for duplicate-free lists. -/
theorem mem_pathPairs_iff_getElem {n : ℕ} {L : List (Fin n)} (hnd : L.Nodup)
    {u v : Fin n} :
    (u, v) ∈ pathPairs L ↔
      ∃ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
        i < j ∧ L[i]'hi = u ∧ L[j]'hj = v := by
  rw [mem_pathPairs]
  constructor
  · rintro ⟨hu, hv, hlt⟩
    exact ⟨L.idxOf u, L.idxOf v, List.idxOf_lt_length_of_mem hu,
      List.idxOf_lt_length_of_mem hv, hlt, List.getElem_idxOf _, List.getElem_idxOf _⟩
  · rintro ⟨i, j, hi, hj, hlt, rfl, rfl⟩
    refine ⟨List.getElem_mem hi, List.getElem_mem hj, ?_⟩
    rw [List.Nodup.idxOf_getElem hnd i hi, List.Nodup.idxOf_getElem hnd j hj]
    exact hlt

/-- For a duplicate-free list `L`, `pathPairs L.reverse` consists of the reversed pairs of
`pathPairs L`. -/
theorem mem_pathPairs_reverse {n : ℕ} {L : List (Fin n)} (hnd : L.Nodup) {u v : Fin n} :
    (u, v) ∈ pathPairs L.reverse ↔ (v, u) ∈ pathPairs L := by
  rw [mem_pathPairs_iff_getElem (List.nodup_reverse.mpr hnd), mem_pathPairs_iff_getElem hnd]
  constructor
  · rintro ⟨i, j, hi, hj, hlt, hu, hv⟩
    rw [List.length_reverse] at hi hj
    rw [List.getElem_reverse] at hu hv
    exact ⟨L.length - 1 - j, L.length - 1 - i, by omega, by omega, by omega, hv, hu⟩
  · rintro ⟨i, j, hi, hj, hlt, hv, hu⟩
    refine ⟨L.length - 1 - j, L.length - 1 - i, by rw [List.length_reverse]; omega,
      by rw [List.length_reverse]; omega, by omega, ?_, ?_⟩
    · rw [List.getElem_reverse]; convert hu using 2; omega
    · rw [List.getElem_reverse]; convert hv using 2; omega

/-- `pathPairs L` and `pathPairs L.reverse` are disjoint. -/
theorem disjoint_pathPairs_reverse {n : ℕ} {L : List (Fin n)} (hnd : L.Nodup) :
    Disjoint (pathPairs L) (pathPairs L.reverse) := by
  rw [Finset.disjoint_left]
  rintro ⟨u, v⟩ h1 h2
  rw [mem_pathPairs_reverse hnd] at h2
  rw [mem_pathPairs] at h1 h2
  dsimp only at h1 h2
  omega

/-- Every pair in `pathPairs L` has distinct coordinates. -/
theorem ne_of_mem_pathPairs {n : ℕ} {L : List (Fin n)} {u v : Fin n}
    (h : (u, v) ∈ pathPairs L) : u ≠ v := by
  rw [mem_pathPairs] at h
  intro heq; subst heq; exact lt_irrefl _ h.2.2

/-- Union of `pathPairs L` and `pathPairs L.reverse` equals all distinct ordered pairs from `C`. -/
theorem pathPairs_union_reverse {n : ℕ} {L : List (Fin n)} {C : Finset (Fin n)}
    (hnd : L.Nodup) (hmem : ∀ x, x ∈ L ↔ x ∈ C) :
    pathPairs L ∪ pathPairs L.reverse = (C ×ˢ C).filter fun p ↦ p.1 ≠ p.2 := by
  ext ⟨u, v⟩
  simp only [Finset.mem_union, mem_pathPairs_reverse hnd, mem_pathPairs, Finset.mem_filter,
    Finset.mem_product, hmem]
  constructor
  · rintro (⟨hu, hv, hlt⟩ | ⟨hv, hu, hlt⟩)
    · exact ⟨⟨hu, hv⟩, fun heq ↦ by subst heq; exact lt_irrefl _ hlt⟩
    · exact ⟨⟨hu, hv⟩, fun heq ↦ by subst heq; exact lt_irrefl _ hlt⟩
  · rintro ⟨⟨hu, hv⟩, hne⟩
    have hidx_ne : L.idxOf u ≠ L.idxOf v := by
      intro heq
      have huL : u ∈ L := (hmem u).mpr hu
      have hvL : v ∈ L := (hmem v).mpr hv
      have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem huL)
      have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hvL)
      have h3 : L[L.idxOf u]'(List.idxOf_lt_length_of_mem huL) =
          L[L.idxOf v]'(List.idxOf_lt_length_of_mem hvL) := by congr 1
      exact hne (h1.symm.trans (h3.trans h2))
    rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
    · exact Or.inl ⟨hu, hv, hlt⟩
    · exact Or.inr ⟨hv, hu, hgt⟩

/-- The cardinality of `pathPairs L` is `|C|.choose 2`. -/
theorem card_pathPairs {n : ℕ} {L : List (Fin n)} {C : Finset (Fin n)}
    (hnd : L.Nodup) (hmem : ∀ x, x ∈ L ↔ x ∈ C) :
    (pathPairs L).card = C.card.choose 2 := by
  have hrev_card : (pathPairs L.reverse).card = (pathPairs L).card := by
    have hbij : pathPairs L.reverse = (pathPairs L).image Prod.swap := by
      ext ⟨u, v⟩
      simp only [mem_pathPairs_reverse hnd, Finset.mem_image, Prod.exists, Prod.swap_prod_mk,
        Prod.mk.injEq]
      exact ⟨fun h ↦ ⟨v, u, h, rfl, rfl⟩, fun ⟨a, b, h, ha, hb⟩ ↦ by subst ha hb; exact h⟩
    rw [hbij, Finset.card_image_of_injective _ Prod.swap_injective]
  have hunion := pathPairs_union_reverse hnd hmem
  have hcard_u : (pathPairs L ∪ pathPairs L.reverse).card = 2 * (pathPairs L).card := by
    rw [Finset.card_union_of_disjoint (disjoint_pathPairs_reverse hnd), hrev_card, two_mul]
  have hcard_off : ((C ×ˢ C).filter fun p ↦ p.1 ≠ p.2).card = C.card * (C.card - 1) := by
    have hcomp : (C ×ˢ C).filter (fun p ↦ p.1 ≠ p.2) = (C ×ˢ C) \ C.image (fun x ↦ (x, x)) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hu, hv⟩, hne⟩
        exact ⟨⟨hu, hv⟩, fun ⟨x, _, h1, h2⟩ ↦ hne (h1.symm.trans h2)⟩
      · rintro ⟨⟨hu, hv⟩, hnot⟩
        exact ⟨⟨hu, hv⟩, fun heq ↦ hnot ⟨u, hu, rfl, heq⟩⟩
    have hsub : C.image (fun x ↦ (x, x)) ⊆ C ×ˢ C := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨hx, hx⟩
    rw [hcomp, Finset.card_sdiff_of_subset hsub, Finset.card_product,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
    cases hc : C.card with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.succ_mul, Nat.add_sub_cancel, mul_comm]
  have h2 : 2 * C.card.choose 2 = C.card * (C.card - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self C.card).two_dvd]
  rw [hunion, hcard_off] at hcard_u
  omega

/-- Decomposition of `pathPairs (L₁ ++ L₂)` for disjoint duplicate-free lists. -/
theorem pathPairs_append {n : ℕ} {L₁ L₂ : List (Fin n)} {X Z : Finset (Fin n)}
    (hnd₁ : L₁.Nodup) (hnd₂ : L₂.Nodup) (hmem₁ : ∀ x, x ∈ L₁ ↔ x ∈ X)
    (hmem₂ : ∀ x, x ∈ L₂ ↔ x ∈ Z) (hXZ : Disjoint X Z) :
    pathPairs (L₁ ++ L₂) = pathPairs L₁ ∪ (X ×ˢ Z) ∪ pathPairs L₂ := by
  have hnd : (L₁ ++ L₂).Nodup := List.nodup_append.mpr ⟨hnd₁, hnd₂, fun a ha b hb heq ↦
    Finset.disjoint_left.mp hXZ ((hmem₁ a).mp ha) ((hmem₂ a).mp (heq ▸ hb))⟩
  ext ⟨u, v⟩
  simp only [mem_pathPairs_iff_getElem hnd, Finset.mem_union, mem_pathPairs_iff_getElem hnd₁,
    mem_pathPairs_iff_getElem hnd₂, Finset.mem_product, ← hmem₁, ← hmem₂]
  constructor
  · rintro ⟨i, j, hi, hj, hlt, hu, hv⟩
    rw [List.length_append] at hi hj
    by_cases hi1 : i < L₁.length
    · rw [List.getElem_append_left hi1] at hu
      by_cases hj1 : j < L₁.length
      · rw [List.getElem_append_left hj1] at hv
        exact Or.inl (Or.inl ⟨i, j, hi1, hj1, hlt, hu, hv⟩)
      · rw [List.getElem_append_right (by omega)] at hv
        exact Or.inl (Or.inr ⟨hu ▸ List.getElem_mem hi1, hv ▸ List.getElem_mem (by omega)⟩)
    · rw [List.getElem_append_right (by omega)] at hu
      rw [List.getElem_append_right (by omega)] at hv
      exact Or.inr ⟨i - L₁.length, j - L₁.length, by omega, by omega, by omega, hu, hv⟩
  · rintro ((⟨i, j, hi, hj, hlt, hu, hv⟩ | ⟨hu, hv⟩) | ⟨i, j, hi, hj, hlt, hu, hv⟩)
    · refine ⟨i, j, by rw [List.length_append]; omega, by rw [List.length_append]; omega, hlt,
        ?_, ?_⟩
      · rwa [List.getElem_append_left hi]
      · rwa [List.getElem_append_left hj]
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
      refine ⟨i, L₁.length + j, by rw [List.length_append]; omega,
        by rw [List.length_append]; omega, by omega, ?_, ?_⟩
      · rw [List.getElem_append_left hi]
      · rw [List.getElem_append_right (by omega)]; simp
    · refine ⟨L₁.length + i, L₁.length + j, by rw [List.length_append]; omega,
        by rw [List.length_append]; omega, by omega, ?_, ?_⟩
      · rw [List.getElem_append_right (by omega)]; simpa using hu
      · rw [List.getElem_append_right (by omega)]; simpa using hv

/-- Any MinLA of a line graph orients every path component either forward or backward. -/
theorem orientedAlong_or_reverse {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsLineGraph G)
    {π : Equiv.Perm (Fin n)} (hπ : IsMinLA G π) {C : Finset (Fin n)} {L : List (Fin n)}
    (hL : IsPathOrder G C L) :
    orientedAlong π L ∨ orientedAlong π L.reverse := by
  rcases isMinLA_lineGraph_path_positions hG hπ hL with hinc | hdec
  · left
    intro i j hi hj hij
    have hi' := hinc i hi
    have hj' := hinc j hj
    exact Fin.lt_def.mpr (by omega)
  · right
    intro i j hi hj hij
    rw [List.length_reverse] at hi hj
    rw [List.getElem_reverse, List.getElem_reverse]
    have hi' := hdec (L.length - 1 - i) (by omega)
    have hj' := hdec (L.length - 1 - j) (by omega)
    exact Fin.lt_def.mpr (by omega)

/-- On a path component of size at least `2`, reverse orientation is the negation of forward
orientation. -/
theorem orientedAlong_reverse_iff {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsLineGraph G)
    {π : Equiv.Perm (Fin n)} (hπ : IsMinLA G π) {C : Finset (Fin n)} {L : List (Fin n)}
    (hL : IsPathOrder G C L) (hcard : 2 ≤ L.length) :
    orientedAlong π L.reverse ↔ ¬ orientedAlong π L := by
  constructor
  · intro hrev hfwd
    have h1 : π (L[0]'(by omega)) < π (L[1]'(by omega)) := hfwd 0 1 (by omega) (by omega) (by omega)
    have h2 : π (L.reverse[L.length - 2]'(by rw [List.length_reverse]; omega)) <
        π (L.reverse[L.length - 1]'(by rw [List.length_reverse]; omega)) :=
      hrev (L.length - 2) (L.length - 1) (by rw [List.length_reverse]; omega)
        (by rw [List.length_reverse]; omega) (by omega)
    rw [List.getElem_reverse, List.getElem_reverse] at h2
    have e1 : L[L.length - 1 - (L.length - 2)]'(by omega) = L[1]'(by omega) := by congr 1; omega
    have e2 : L[L.length - 1 - (L.length - 1)]'(by omega) = L[0]'(by omega) := by congr 1; omega
    rw [e1, e2] at h2
    exact lt_irrefl _ (lt_trans h1 h2)
  · intro hnfwd
    rcases orientedAlong_or_reverse hG hπ hL with h | h
    · exact absurd h hnfwd
    · exact h

/-- Pairs in `pathPairs L` are ordered forward (resp. backward) under `π` when `π` is oriented
along `L` (resp. `L.reverse`). -/
theorem lt_of_mem_pathPairs {n : ℕ} {L : List (Fin n)} (hnd : L.Nodup) {π : Equiv.Perm (Fin n)}
    {u v : Fin n} (huv : (u, v) ∈ pathPairs L) :
    (orientedAlong π L → π u < π v) ∧ (orientedAlong π L.reverse → π v < π u) := by
  obtain ⟨i, j, hi, hj, hlt, rfl, rfl⟩ := (mem_pathPairs_iff_getElem hnd).mp huv
  refine ⟨fun hf ↦ hf i j hi hj hlt, fun hr ↦ ?_⟩
  have h1 := hr (L.length - 1 - j) (L.length - 1 - i) (by rw [List.length_reverse]; omega)
    (by rw [List.length_reverse]; omega) (by omega)
  rw [List.getElem_reverse, List.getElem_reverse] at h1
  have e1 : L[L.length - 1 - (L.length - 1 - j)]'(by omega) = L[j]'hj := by congr 1; omega
  have e2 : L[L.length - 1 - (L.length - 1 - i)]'(by omega) = L[i]'hi := by congr 1; omega
  rwa [e1, e2] at h1

/-! ### `moveBlockTo` preserves `IsMinLA` and orientations for line graphs -/

/-- For any permutation `σ` and contiguous set `C` in `σ`, elements of `C` occupy the interval
`[minPos σ C, minPos σ C + C.card - 1]`. -/
private theorem perm_val_eq_card_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) (u : Fin n) :
    (σ u).val = (Finset.univ.filter fun w : Fin n ↦ σ w < σ u).card := by
  have himg : (Finset.univ.filter fun w : Fin n ↦ σ w < σ u).image σ = Finset.Iio (σ u) := by
    ext p
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact ⟨fun ⟨w, hw, heq⟩ ↦ heq ▸ hw,
      fun hp ↦ ⟨σ.symm p, by simpa using hp, σ.apply_symm_apply p⟩⟩
  rw [← Finset.card_image_of_injective _ σ.injective, himg, Fin.card_Iio]

/-- `moveBlockTo π X Z` keeps `X` itself contiguous. -/
theorem moveBlockTo_isContiguous_self {n : ℕ} {π : Equiv.Perm (Fin n)} {X Z : Finset (Fin n)}
    (hX : IsContiguous π X) (hZ : IsContiguous π Z) (hXZ : Disjoint X Z)
    (hneX : X.Nonempty) (hneZ : Z.Nonempty) :
    IsContiguous (moveBlockTo π X Z) X := by
  rw [isContiguous_iff]
  intro x₁ hx₁ x₂ hx₂ w h1 h2
  by_contra hwX
  have h1' : w ∈ X ∪ Z :=
    (isContiguous_iff.mp (moveBlockTo_isContiguous_union hX hZ hXZ hneX hneZ))
      x₁ (Finset.mem_union_left Z hx₁) x₂ (Finset.mem_union_left Z hx₂) w h1 h2
  have hwZ : w ∈ Z := by
    rcases Finset.mem_union.mp h1' with h | h
    · exact absurd h hwX
    · exact h
  rcases block_left_or_right hX hZ hXZ with hL | hR
  · have h2' : moveBlockTo π X Z x₂ < moveBlockTo π X Z w :=
      (moveBlockTo_rel_XZ hX hZ hXZ hneX hneZ hx₂ hwZ).mpr (hL x₂ hx₂ w hwZ)
    exact lt_irrefl _ (lt_trans h2 h2')
  · have h1'' : moveBlockTo π X Z w < moveBlockTo π X Z x₁ := by
      have hnot : ¬ moveBlockTo π X Z x₁ < moveBlockTo π X Z w := fun h ↦
        lt_irrefl _ (lt_trans ((moveBlockTo_rel_XZ hX hZ hXZ hneX hneZ hx₁ hwZ).mp h)
          (hR w hwZ x₁ hx₁))
      have hne : w ≠ x₁ := fun heq ↦ hwX (heq ▸ hx₁)
      exact lt_of_le_of_ne (not_lt.mp hnot) (fun heq ↦ hne ((moveBlockTo π X Z).injective heq))
    exact lt_irrefl _ (lt_trans h1 h1'')

/-- `moveBlockTo π X Z` keeps `Z` itself contiguous. -/
theorem moveBlockTo_isContiguous_target {n : ℕ} {π : Equiv.Perm (Fin n)} {X Z : Finset (Fin n)}
    (hX : IsContiguous π X) (hZ : IsContiguous π Z) (hXZ : Disjoint X Z)
    (hneX : X.Nonempty) (hneZ : Z.Nonempty) :
    IsContiguous (moveBlockTo π X Z) Z := by
  rw [isContiguous_iff]
  intro z₁ hz₁ z₂ hz₂ w h1 h2
  by_contra hwZ
  have h1' : w ∈ X ∪ Z :=
    (isContiguous_iff.mp (moveBlockTo_isContiguous_union hX hZ hXZ hneX hneZ))
      z₁ (Finset.mem_union_right X hz₁) z₂ (Finset.mem_union_right X hz₂) w h1 h2
  have hwX : w ∈ X := by
    rcases Finset.mem_union.mp h1' with h | h
    · exact h
    · exact absurd h hwZ
  rcases block_left_or_right hX hZ hXZ with hL | hR
  · have h1'' : moveBlockTo π X Z w < moveBlockTo π X Z z₁ :=
      (moveBlockTo_rel_XZ hX hZ hXZ hneX hneZ hwX hz₁).mpr (hL w hwX z₁ hz₁)
    exact lt_irrefl _ (lt_trans h1 h1'')
  · have h2' : moveBlockTo π X Z z₂ < moveBlockTo π X Z w := by
      have hnot : ¬ moveBlockTo π X Z w < moveBlockTo π X Z z₂ := fun h ↦
        lt_irrefl _ (lt_trans ((moveBlockTo_rel_XZ hX hZ hXZ hneX hneZ hwX hz₂).mp h)
          (hR z₂ hz₂ w hwX))
      have hne : z₂ ≠ w := fun heq ↦ hwZ (heq ▸ hz₂)
      exact lt_of_le_of_ne (not_lt.mp hnot) (fun heq ↦ hne ((moveBlockTo π X Z).injective heq))
    exact lt_irrefl _ (lt_trans h2 h2')

/-- Any permutation `π'` that preserves contiguity and internal order of a block `C` preserves
exact edge stretches inside `C`. -/
private theorem edgeStretch_eq_of_contiguous_order {n : ℕ} {π π' : Equiv.Perm (Fin n)}
    {C : Finset (Fin n)} (hC : IsContiguous π C) (hC' : IsContiguous π' C)
    (hord : ∀ a ∈ C, ∀ b ∈ C, π' a < π' b ↔ π a < π b)
    {u v : Fin n} (hu : u ∈ C) (hv : v ∈ C) (hne : u ≠ v) :
    edgeStretch π' u v = edgeStretch π u v := by
  have hdiff : ∀ a ∈ C, ∀ b ∈ C, π a < π b →
      (π' b).val - (π' a).val = (π b).val - (π a).val := by
    intro a ha b hb hab
    have hab' : π' a < π' b := (hord a ha b hb).mpr hab
    have hcard_eq : (Finset.univ.filter fun w : Fin n ↦ π' a < π' w ∧ π' w < π' b).card =
        (Finset.univ.filter fun w : Fin n ↦ π a < π w ∧ π w < π b).card := by
      congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hw
        have hwC : w ∈ C := (isContiguous_iff.mp hC') a ha b hb w hw.1 hw.2
        exact ⟨(hord a ha w hwC).mp hw.1, (hord w hwC b hb).mp hw.2⟩
      · intro hw
        have hwC : w ∈ C := (isContiguous_iff.mp hC) a ha b hb w hw.1 hw.2
        exact ⟨(hord a ha w hwC).mpr hw.1, (hord w hwC b hb).mpr hw.2⟩
    have hbetween : ∀ (σ : Equiv.Perm (Fin n)) (x y : Fin n), σ x < σ y →
        (Finset.univ.filter fun w : Fin n ↦ σ x < σ w ∧ σ w < σ y).card + 1 =
          (σ y).val - (σ x).val := by
      intro σ x y hxy
      have himg : (Finset.univ.filter fun w : Fin n ↦ σ x < σ w ∧ σ w < σ y).image σ =
          Finset.Ioo (σ x) (σ y) := by
        ext p
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioo]
        exact ⟨fun ⟨w, hw, heq⟩ ↦ heq ▸ hw,
          fun hp ↦ ⟨σ.symm p, by simpa using hp, σ.apply_symm_apply p⟩⟩
      rw [← Finset.card_image_of_injective _ σ.injective, himg, Fin.card_Ioo]
      have hlt : (σ x).val < (σ y).val := hxy
      omega
    have h1 := hbetween π' a b hab'
    have h2 := hbetween π a b hab
    omega
  rcases lt_trichotomy (π u) (π v) with hlt | heq | hgt
  · have hlt' : π' u < π' v := (hord u hu v hv).mpr hlt
    rw [edgeStretch_eq_sub_of_lt π' hlt', edgeStretch_eq_sub_of_lt π hlt]
    exact hdiff u hu v hv hlt
  · exact absurd (π.injective heq) hne
  · have hgt' : π' v < π' u := (hord v hv u hu).mpr hgt
    rw [edgeStretch_comm π', edgeStretch_comm π, edgeStretch_eq_sub_of_lt π' hgt',
      edgeStretch_eq_sub_of_lt π hgt]
    exact hdiff v hv u hu hgt

/-- Moving component `X` next to `Z` preserves `IsMinLA G` for a line graph `G` (before the new
edge is added). -/
theorem moveBlockTo_isMinLA_line_pre {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsLineGraph G)
    {π : Equiv.Perm (Fin n)} (hπ : IsMinLA G π) {X Z : Finset (Fin n)}
    (hX_mem : X ∈ components G) (hZ_mem : Z ∈ components G) (hXZ_ne : X ≠ Z) :
    IsMinLA G (moveBlockTo π X Z) := by
  have hXZ : Disjoint X Z := disjoint_of_mem_components hX_mem hZ_mem hXZ_ne
  have hneX : X.Nonempty := nonempty_of_mem_components hX_mem
  have hneZ : Z.Nonempty := nonempty_of_mem_components hZ_mem
  have hX := isMinLA_lineGraph_contiguous hG hπ hX_mem
  have hZ := isMinLA_lineGraph_contiguous hG hπ hZ_mem
  rw [isMinLA_lineGraph_iff hG]
  intro u v huv
  set C := compFinset G u
  have hC_mem : C ∈ components G := compFinset_mem_components G u
  have huC : u ∈ C := self_mem_compFinset G u
  have hvC : v ∈ C := mem_compFinset.mpr huv.reachable
  have hC : IsContiguous π C := isMinLA_lineGraph_contiguous hG hπ hC_mem
  have hstretch1 : edgeStretch π u v = 1 := (isMinLA_lineGraph_iff hG π).mp hπ u v huv
  rw [← hstretch1]
  by_cases hCX : C = X
  · subst hCX
    exact edgeStretch_eq_of_contiguous_order hX
      (moveBlockTo_isContiguous_self hX hZ hXZ hneX hneZ)
      (fun a ha b hb ↦ moveBlockTo_lt_within_left hX hZ hXZ hneX hneZ ha hb) huC hvC huv.ne
  · have hCX_disj : Disjoint C X := disjoint_of_mem_components hC_mem hX_mem hCX
    have hC' : IsContiguous (moveBlockTo π X Z) C := by
      by_cases hCZ : C = Z
      · subst hCZ; exact moveBlockTo_isContiguous_target hX hZ hXZ hneX hneZ
      · exact moveBlockTo_isContiguous_other hX hZ hC hXZ hCX_disj
          (disjoint_of_mem_components hC_mem hZ_mem hCZ) hneX hneZ
    exact edgeStretch_eq_of_contiguous_order hC hC'
      (fun a ha b hb ↦ moveBlockTo_lt_outside hX hZ hXZ hneX hneZ
        (Finset.disjoint_left.mp hCX_disj ha) (Finset.disjoint_left.mp hCX_disj hb))
      huC hvC huv.ne

/-- `moveBlockTo π X Z` preserves the orientation of every component `C ∈ components G`. -/
theorem moveBlockTo_orientedAlong_iff {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsLineGraph G)
    {π : Equiv.Perm (Fin n)} (hπ : IsMinLA G π) {X Z C : Finset (Fin n)}
    (hX_mem : X ∈ components G) (hZ_mem : Z ∈ components G) (hXZ_ne : X ≠ Z)
    (hC_mem : C ∈ components G) {L : List (Fin n)} (hL : IsPathOrder G C L) :
    orientedAlong (moveBlockTo π X Z) L ↔ orientedAlong π L := by
  have hXZ : Disjoint X Z := disjoint_of_mem_components hX_mem hZ_mem hXZ_ne
  have hneX : X.Nonempty := nonempty_of_mem_components hX_mem
  have hneZ : Z.Nonempty := nonempty_of_mem_components hZ_mem
  have hX := isMinLA_lineGraph_contiguous hG hπ hX_mem
  have hZ := isMinLA_lineGraph_contiguous hG hπ hZ_mem
  have hord : ∀ a ∈ C, ∀ b ∈ C, moveBlockTo π X Z a < moveBlockTo π X Z b ↔ π a < π b := by
    intro a ha b hb
    by_cases hCX : C = X
    · subst hCX; exact moveBlockTo_lt_within_left hX hZ hXZ hneX hneZ ha hb
    · have hCX_disj : Disjoint C X := disjoint_of_mem_components hC_mem hX_mem hCX
      exact moveBlockTo_lt_outside hX hZ hXZ hneX hneZ
        (Finset.disjoint_left.mp hCX_disj ha) (Finset.disjoint_left.mp hCX_disj hb)
  have hL_mem := (isPathOrder_iff.mp hL).2.1
  constructor <;> intro h i j hi hj hij
  · exact (hord _ ((hL_mem _).mp (List.getElem_mem hi))
      _ ((hL_mem _).mp (List.getElem_mem hj))).mp (h i j hi hj hij)
  · exact (hord _ ((hL_mem _).mp (List.getElem_mem hi))
      _ ((hL_mem _).mp (List.getElem_mem hj))).mpr (h i j hi hj hij)

/-! ### Block rearrangement `rearrangeBlock` -/

private def minPos {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (hS : S.Nonempty) : ℕ :=
  (S.image fun w : Fin n ↦ (π w).val).min' (hS.image _)

private theorem minPos_le {n : ℕ} (π : Equiv.Perm (Fin n)) {S : Finset (Fin n)} (hS : S.Nonempty)
    {x : Fin n} (hx : x ∈ S) : minPos π S hS ≤ (π x).val :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)

private theorem exists_eq_minPos {n : ℕ} (π : Equiv.Perm (Fin n)) {S : Finset (Fin n)}
    (hS : S.Nonempty) : ∃ x ∈ S, (π x).val = minPos π S hS :=
  Finset.mem_image.mp (Finset.min'_mem _ (hS.image _))

/-- Key function placing `L.toFinset` in the exact order of `L` at its contiguous slot while
keeping all external elements in their original relative order. -/
private def rearrangeKey {n : ℕ} (π : Equiv.Perm (Fin n)) (L : List (Fin n))
    (hS : L.toFinset.Nonempty) (w : Fin n) : ℕ :=
  if w ∈ L.toFinset then 2 * minPos π L.toFinset hS * n + L.idxOf w
  else 2 * (π w).val * n

private theorem rearrangeKey_injective {n : ℕ} {π : Equiv.Perm (Fin n)} {L : List (Fin n)}
    (hnd : L.Nodup) (hS : L.toFinset.Nonempty) :
    Function.Injective (rearrangeKey π L hS) := by
  have ⟨s₀, hs₀⟩ := hS
  have hn : 0 < n := Fin.pos s₀
  have hlen : L.length ≤ n := by
    have h1 : L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    exact h1 ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  set mS := minPos π L.toFinset hS
  intro u v huv
  unfold rearrangeKey at huv
  change (if u ∈ L.toFinset then 2 * mS * n + L.idxOf u else 2 * (π u).val * n) =
    (if v ∈ L.toFinset then 2 * mS * n + L.idxOf v else 2 * (π v).val * n) at huv
  split_ifs at huv with hu hv hv
  · have huL : u ∈ L := List.mem_toFinset.mp hu
    have hvL : v ∈ L := List.mem_toFinset.mp hv
    have hidx : L.idxOf u = L.idxOf v := by omega
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem huL)
    have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hvL)
    exact h1.symm.trans ((by congr 1 : L[L.idxOf u]'(List.idxOf_lt_length_of_mem huL) =
      L[L.idxOf v]'(List.idxOf_lt_length_of_mem hvL)).trans h2)
  · exfalso
    have hidx_lt : L.idxOf u < n :=
      (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hu)).trans_le hlen
    obtain ⟨x₀, hx₀, hx₀_eq⟩ := exists_eq_minPos π hS
    have hne : (π v).val ≠ mS :=
      fun h ↦ hv ((π.injective (Fin.ext (h.trans hx₀_eq.symm))).symm ▸ hx₀)
    by_cases hvlt : (π v).val < mS
    · have h1 : 2 * (π v).val * n + 2 * n ≤ 2 * mS * n := by
        calc 2 * (π v).val * n + 2 * n = (2 * (π v).val + 2) * n := by ring
          _ ≤ 2 * mS * n := Nat.mul_le_mul_right n (by omega)
      omega
    · have h1 : 2 * mS * n + 2 * n ≤ 2 * (π v).val * n := by
        calc 2 * mS * n + 2 * n = (2 * mS + 2) * n := by ring
          _ ≤ 2 * (π v).val * n := Nat.mul_le_mul_right n (by omega)
      omega
  · exfalso
    have hidx_lt : L.idxOf v < n :=
      (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hv)).trans_le hlen
    obtain ⟨x₀, hx₀, hx₀_eq⟩ := exists_eq_minPos π hS
    have hne : (π u).val ≠ mS :=
      fun h ↦ hu ((π.injective (Fin.ext (h.trans hx₀_eq.symm))).symm ▸ hx₀)
    by_cases hult : (π u).val < mS
    · have h1 : 2 * (π u).val * n + 2 * n ≤ 2 * mS * n := by
        calc 2 * (π u).val * n + 2 * n = (2 * (π u).val + 2) * n := by ring
          _ ≤ 2 * mS * n := Nat.mul_le_mul_right n (by omega)
      omega
    · have h1 : 2 * mS * n + 2 * n ≤ 2 * (π u).val * n := by
        calc 2 * mS * n + 2 * n = (2 * mS + 2) * n := by ring
          _ ≤ 2 * (π u).val * n := Nat.mul_le_mul_right n (by omega)
      omega
  · have h2n : 0 < 2 * n := by omega
    have hmul : (π u).val * (2 * n) = (π v).val * (2 * n) := by linarith
    exact π.injective (Fin.ext (Nat.eq_of_mul_eq_mul_right h2n hmul))

/-- Rearrange the elements of `L.toFinset` into the exact order of `L` inside their contiguous
slot, leaving all vertices outside `L.toFinset` fixed. -/
noncomputable def rearrangeBlock {n : ℕ} (π : Equiv.Perm (Fin n)) (L : List (Fin n)) :
    Equiv.Perm (Fin n) :=
  if h : L.Nodup ∧ L.toFinset.Nonempty then
    rankPerm (rearrangeKey π L h.2) (rearrangeKey_injective h.1 h.2)
  else
    π

private theorem rearrangeBlock_lt_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {L : List (Fin n)}
    (hnd : L.Nodup) (hS : L.toFinset.Nonempty) (u v : Fin n) :
    rearrangeBlock π L u < rearrangeBlock π L v ↔
      rearrangeKey π L hS u < rearrangeKey π L hS v := by
  have heq : rearrangeBlock π L =
      rankPerm (rearrangeKey π L hS) (rearrangeKey_injective hnd hS) := by
    unfold rearrangeBlock
    rw [dite_eq_left_of_eq_true (eq_true ⟨hnd, hS⟩)]
  rw [heq, rankPerm_lt_iff]

/-- Inside `L`, `rearrangeBlock π L` orders vertices strictly by `L.idxOf`. -/
theorem rearrangeBlock_lt_within {n : ℕ} {π : Equiv.Perm (Fin n)} {L : List (Fin n)}
    (hnd : L.Nodup) (hS : L.toFinset.Nonempty) {u v : Fin n} (hu : u ∈ L) (hv : v ∈ L) :
    rearrangeBlock π L u < rearrangeBlock π L v ↔ L.idxOf u < L.idxOf v := by
  rw [rearrangeBlock_lt_iff hnd hS]
  simp only [rearrangeKey, List.mem_toFinset.mpr hu, List.mem_toFinset.mpr hv, ↓reduceIte,
    Nat.add_lt_add_iff_left]

/-- `rearrangeBlock π L` is oriented along `L`. -/
theorem rearrangeBlock_orientedAlong {n : ℕ} {π : Equiv.Perm (Fin n)} {L : List (Fin n)}
    (hnd : L.Nodup) (hS : L.toFinset.Nonempty) :
    orientedAlong (rearrangeBlock π L) L := by
  intro i j hi hj hij
  rw [rearrangeBlock_lt_within hnd hS (List.getElem_mem hi) (List.getElem_mem hj),
    List.Nodup.idxOf_getElem hnd i hi, List.Nodup.idxOf_getElem hnd j hj]
  exact hij

/-- Outside `L`, `rearrangeBlock π L` preserves all relative orders of `π`. -/
theorem rearrangeBlock_lt_outside {n : ℕ} {π : Equiv.Perm (Fin n)} {L : List (Fin n)}
    (hnd : L.Nodup) (hS : L.toFinset.Nonempty) {w₁ w₂ : Fin n}
    (hw₁ : w₁ ∉ L) (hw₂ : w₂ ∉ L) :
    rearrangeBlock π L w₁ < rearrangeBlock π L w₂ ↔ π w₁ < π w₂ := by
  have ⟨s₀, _⟩ := hS
  have h2n : 0 < 2 * n := by have := Fin.pos s₀; omega
  rw [rearrangeBlock_lt_iff hnd hS]
  simp only [rearrangeKey, List.mem_toFinset, hw₁, hw₂, ↓reduceIte]
  have h1 : 2 * (π w₁).val * n = (π w₁).val * (2 * n) := by ring
  have h2 : 2 * (π w₂).val * n = (π w₂).val * (2 * n) := by ring
  rw [h1, h2, Nat.mul_lt_mul_right h2n]
  rfl

/-- When `L.toFinset` is contiguous in `π`, `rearrangeBlock π L` preserves every cross-order
between `L` and its complement. -/
theorem rearrangeBlock_lt_cross {n : ℕ} {π : Equiv.Perm (Fin n)} {L : List (Fin n)}
    (hnd : L.Nodup) (hS : L.toFinset.Nonempty) (hcontig : IsContiguous π L.toFinset)
    {x w : Fin n} (hx : x ∈ L) (hw : w ∉ L) :
    (rearrangeBlock π L x < rearrangeBlock π L w ↔ π x < π w) ∧
    (rearrangeBlock π L w < rearrangeBlock π L x ↔ π w < π x) := by
  have ⟨s₀, _⟩ := hS
  have hn : 0 < n := Fin.pos s₀
  have hlen : L.length ≤ n := by
    have h1 : L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    exact h1 ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hidx_lt : L.idxOf x < n := (List.idxOf_lt_length_of_mem hx).trans_le hlen
  set mS := minPos π L.toFinset hS
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := exists_eq_minPos π hS
  have hw_notS : w ∉ L.toFinset := by simpa using hw
  have hne : (π w).val ≠ mS :=
    fun h ↦ hw_notS ((π.injective (Fin.ext (h.trans hx₀_eq.symm))).symm ▸ hx₀)
  have hcross_min : (π x < π w ↔ mS < (π w).val) ∧ (π w < π x ↔ (π w).val < mS) := by
    have hdisj : Disjoint L.toFinset {w} := Finset.disjoint_singleton_right.mpr hw_notS
    rcases block_left_or_right hcontig (isContiguous_singleton π w) hdisj with hL | hR
    · have h1 : π x < π w := hL x (List.mem_toFinset.mpr hx) w (Finset.mem_singleton_self w)
      have h2 : (π x₀).val < (π w).val := hL x₀ hx₀ w (Finset.mem_singleton_self w)
      exact ⟨⟨fun _ ↦ by omega, fun _ ↦ h1⟩,
        ⟨fun h ↦ absurd (lt_trans h1 h) (lt_irrefl _), fun h ↦ by omega⟩⟩
    · have h1 : π w < π x := hR w (Finset.mem_singleton_self w) x (List.mem_toFinset.mpr hx)
      have h2 : (π w).val < (π x₀).val := hR w (Finset.mem_singleton_self w) x₀ hx₀
      exact ⟨⟨fun h ↦ absurd (lt_trans h1 h) (lt_irrefl _), fun h ↦ by omega⟩,
        ⟨fun _ ↦ by omega, fun _ ↦ h1⟩⟩
  have hkey_x : rearrangeKey π L hS x = 2 * mS * n + L.idxOf x := by
    simp [rearrangeKey, hx, mS]
  have hkey_w : rearrangeKey π L hS w = 2 * (π w).val * n := by
    simp [rearrangeKey, hw]
  have hlow : (π w).val < mS → 2 * (π w).val * n < 2 * mS * n + L.idxOf x := by
    intro hlt
    have h1 : 2 * (π w).val * n + 2 * n ≤ 2 * mS * n := by
      calc 2 * (π w).val * n + 2 * n = (2 * (π w).val + 2) * n := by ring
        _ ≤ 2 * mS * n := Nat.mul_le_mul_right n (by omega)
    omega
  have hhigh : mS < (π w).val → 2 * mS * n + L.idxOf x < 2 * (π w).val * n := by
    intro hlt
    have h1 : 2 * mS * n + 2 * n ≤ 2 * (π w).val * n := by
      calc 2 * mS * n + 2 * n = (2 * mS + 2) * n := by ring
        _ ≤ 2 * (π w).val * n := Nat.mul_le_mul_right n (by omega)
    omega
  rw [rearrangeBlock_lt_iff hnd hS, rearrangeBlock_lt_iff hnd hS, hkey_x, hkey_w,
    hcross_min.1, hcross_min.2]
  constructor
  · exact ⟨fun h ↦ by by_contra hle; exact absurd (lt_trans h (hlow (by omega))) (lt_irrefl _),
      hhigh⟩
  · exact ⟨fun h ↦ by by_contra hge; exact absurd (lt_trans h (hhigh (by omega))) (lt_irrefl _),
      hlow⟩

/-- `rearrangeBlock π L` leaves every vertex outside `L` at its exact original position `π w`. -/
theorem rearrangeBlock_apply_outside {n : ℕ} {π : Equiv.Perm (Fin n)} {L : List (Fin n)}
    (hnd : L.Nodup) (hS : L.toFinset.Nonempty) (hcontig : IsContiguous π L.toFinset)
    {w : Fin n} (hw : w ∉ L) :
    rearrangeBlock π L w = π w := by
  apply Fin.ext
  rw [perm_val_eq_card_lt, perm_val_eq_card_lt]
  congr 1; ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hu : u ∈ L
  · exact (rearrangeBlock_lt_cross hnd hS hcontig hu hw).1
  · exact rearrangeBlock_lt_outside hnd hS hu hw

/-- `rearrangeBlock π L` maps `L[i]` to position `minPos π L.toFinset + i`. -/
private theorem rearrangeBlock_apply_getElem_aux {n : ℕ} {π : Equiv.Perm (Fin n)} {L : List (Fin n)}
    (hnd : L.Nodup) (hS : L.toFinset.Nonempty) (hcontig : IsContiguous π L.toFinset)
    (i : ℕ) (hi : i < L.length) :
    (rearrangeBlock π L (L[i]'hi)).val = minPos π L.toFinset hS + i := by
  rw [perm_val_eq_card_lt]
  set x := L[i]'hi
  have hx : x ∈ L := List.getElem_mem hi
  set S_out := Finset.univ.filter fun u : Fin n ↦ u ∉ L ∧ (π u).val < minPos π L.toFinset hS
  set S_in := Finset.univ.filter fun u : Fin n ↦ u ∈ L ∧ L.idxOf u < i
  have hsplit : (Finset.univ.filter fun u : Fin n ↦
      rearrangeBlock π L u < rearrangeBlock π L x) = S_out ∪ S_in := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S_out, S_in]
    by_cases hu : u ∈ L
    · rw [rearrangeBlock_lt_within hnd hS hu hx, List.Nodup.idxOf_getElem hnd i hi]
      simp [hu]
    · rw [(rearrangeBlock_lt_cross hnd hS hcontig hx hu).2]
      obtain ⟨x₀, hx₀, hx₀_eq⟩ := exists_eq_minPos π hS
      have hdisj : Disjoint L.toFinset {u} :=
        Finset.disjoint_singleton_right.mpr (by simpa using hu)
      have hiff : π u < π x ↔ (π u).val < minPos π L.toFinset hS := by
        rcases block_left_or_right hcontig (isContiguous_singleton π u) hdisj with hL | hR
        · have h1 : π x < π u := hL x (List.mem_toFinset.mpr hx) u (Finset.mem_singleton_self u)
          have h2 : (π x₀).val < (π u).val := hL x₀ hx₀ u (Finset.mem_singleton_self u)
          exact ⟨fun h ↦ absurd (lt_trans h1 h) (lt_irrefl _), fun h ↦ by omega⟩
        · have h1 : π u < π x := hR u (Finset.mem_singleton_self u) x (List.mem_toFinset.mpr hx)
          have h2 : (π u).val < (π x₀).val := hR u (Finset.mem_singleton_self u) x₀ hx₀
          exact ⟨fun _ ↦ by omega, fun _ ↦ h1⟩
      simp [hu, hiff]
  have hdisj : Disjoint S_out S_in := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [S_out, S_in, Finset.mem_filter] at h1 h2; exact h1.2.1 h2.2.1
  have hcard_out : S_out.card = minPos π L.toFinset hS := by
    obtain ⟨x₀, hx₀, hx₀_eq⟩ := exists_eq_minPos π hS
    have heq : S_out = Finset.univ.filter fun u : Fin n ↦ π u < π x₀ := by
      ext u
      simp only [S_out, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact Fin.lt_def.mpr (by omega)
      · intro h
        refine ⟨fun huL ↦ ?_, by have : (π u).val < (π x₀).val := h; omega⟩
        have hle := minPos_le π hS (List.mem_toFinset.mpr huL)
        have : (π u).val < (π x₀).val := h
        omega
    rw [heq, ← perm_val_eq_card_lt, hx₀_eq]
  have hcard_in : S_in.card = i := by
    have himg : S_in = (Finset.range i).attach.image fun ⟨j, hj⟩ ↦
        L[j]'(by rw [Finset.mem_range] at hj; omega) := by
      ext u
      simp only [S_in, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · rintro ⟨huL, hlt⟩
        exact ⟨L.idxOf u, hlt, List.getElem_idxOf _⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨List.getElem_mem (by omega), by rwa [List.Nodup.idxOf_getElem hnd j (by omega)]⟩
    rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ by
      have hinj : (⟨a.1, by have := Finset.mem_range.mp a.2; omega⟩ : Fin L.length) =
          ⟨b.1, by have := Finset.mem_range.mp b.2; omega⟩ :=
        List.nodup_iff_injective_getElem.mp hnd h
      exact Subtype.ext (congr_arg Fin.val hinj)), Finset.card_attach, Finset.card_range]
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hcard_out, hcard_in]

/-- `rearrangeBlock π L` places `L[i]` at offset `i` from `L[0]`. -/
theorem rearrangeBlock_apply_getElem {n : ℕ} {π : Equiv.Perm (Fin n)} {L : List (Fin n)}
    (hnd : L.Nodup) (hS : L.toFinset.Nonempty) (hcontig : IsContiguous π L.toFinset)
    (i : ℕ) (hi : i < L.length) :
    (rearrangeBlock π L (L[i]'hi)).val = (rearrangeBlock π L (L[0]'(by omega))).val + i := by
  rw [rearrangeBlock_apply_getElem_aux hnd hS hcontig i hi,
    rearrangeBlock_apply_getElem_aux hnd hS hcontig 0 (by omega), add_zero]

/-- `rearrangeBlock π L` preserves `blockLeft` between any two blocks whenever each block is either
`L.toFinset` or disjoint from `L.toFinset`. -/
theorem rearrangeBlock_blockLeft_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {L : List (Fin n)}
    (hnd : L.Nodup) (hS : L.toFinset.Nonempty) (hcontig : IsContiguous π L.toFinset)
    {A B : Finset (Fin n)}
    (hA : A = L.toFinset ∨ Disjoint A L.toFinset) (hB : B = L.toFinset ∨ Disjoint B L.toFinset)
    (hAB : Disjoint A B) :
    blockLeft (rearrangeBlock π L) A B ↔ blockLeft π A B := by
  have hrel : ∀ a ∈ A, ∀ b ∈ B, rearrangeBlock π L a < rearrangeBlock π L b ↔ π a < π b := by
    intro a ha b hb
    rcases hA with rfl | hAd <;> rcases hB with rfl | hBd
    · exact absurd ha (Finset.disjoint_left.mp hAB ha)
    · exact (rearrangeBlock_lt_cross hnd hS hcontig (List.mem_toFinset.mp ha)
        (fun h ↦ Finset.disjoint_left.mp hBd hb (List.mem_toFinset.mpr h))).1
    · exact (rearrangeBlock_lt_cross hnd hS hcontig (List.mem_toFinset.mp hb)
        (fun h ↦ Finset.disjoint_left.mp hAd ha (List.mem_toFinset.mpr h))).2
    · exact rearrangeBlock_lt_outside hnd hS
        (fun h ↦ Finset.disjoint_left.mp hAd ha (List.mem_toFinset.mpr h))
        (fun h ↦ Finset.disjoint_left.mp hBd hb (List.mem_toFinset.mpr h))
  exact ⟨fun h a ha b hb ↦ (hrel a ha b hb).mp (h a ha b hb),
    fun h a ha b hb ↦ (hrel a ha b hb).mpr (h a ha b hb)⟩

/-- Exact Kendall's tau distance of `rearrangeBlock π L`, equal to
`|pathPairs L.reverse ∩ leftOfSet π|`. -/
theorem kendallDist_rearrangeBlock {n : ℕ} {π : Equiv.Perm (Fin n)} {L : List (Fin n)}
    (hnd : L.Nodup) (hS : L.toFinset.Nonempty) (hcontig : IsContiguous π L.toFinset) :
    kendallDist π (rearrangeBlock π L) = (pathPairs L.reverse ∩ leftOfSet π).card := by
  rw [kendallDist_eq_card_sdiff]
  congr 1; ext ⟨u, v⟩
  simp only [mem_leftOfSet_sdiff, Finset.mem_inter, mem_pathPairs_reverse hnd, mem_pathPairs,
    mem_leftOfSet]
  by_cases hu : u ∈ L <;> by_cases hv : v ∈ L
  · rw [rearrangeBlock_lt_within hnd hS hv hu]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨hv, hu, h2⟩, h1⟩, fun ⟨⟨_, _, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩
  · rw [(rearrangeBlock_lt_cross hnd hS hcontig hu hv).2]
    exact ⟨fun ⟨h1, h2⟩ ↦ absurd (lt_trans h1 h2) (lt_irrefl _), fun ⟨⟨h, _, _⟩, _⟩ ↦ absurd h hv⟩
  · rw [(rearrangeBlock_lt_cross hnd hS hcontig hv hu).1]
    exact ⟨fun ⟨h1, h2⟩ ↦ absurd (lt_trans h1 h2) (lt_irrefl _), fun ⟨⟨_, h, _⟩, _⟩ ↦ absurd h hu⟩
  · rw [rearrangeBlock_lt_outside hnd hS hv hu]
    exact ⟨fun ⟨h1, h2⟩ ↦ absurd (lt_trans h1 h2) (lt_irrefl _), fun ⟨⟨h, _, _⟩, _⟩ ↦ absurd h hv⟩

/-- Sum of Kendall distances to forward and reverse rearrangements of `L` equals
`|L.toFinset|.choose 2`. -/
theorem kendallDist_rearrangeBlock_add_reverse {n : ℕ} {π : Equiv.Perm (Fin n)} {L : List (Fin n)}
    (hnd : L.Nodup) (hS : L.toFinset.Nonempty) (hcontig : IsContiguous π L.toFinset) :
    kendallDist π (rearrangeBlock π L) + kendallDist π (rearrangeBlock π L.reverse) =
      L.toFinset.card.choose 2 := by
  have hndR : L.reverse.Nodup := List.nodup_reverse.mpr hnd
  have hSR : L.reverse.toFinset = L.toFinset := by ext x; simp
  have hS' : L.reverse.toFinset.Nonempty := hSR ▸ hS
  have hcontig' : IsContiguous π L.reverse.toFinset := hSR ▸ hcontig
  rw [kendallDist_rearrangeBlock hnd hS hcontig,
    kendallDist_rearrangeBlock hndR hS' hcontig', List.reverse_reverse]
  have hdisj : Disjoint (pathPairs L.reverse ∩ leftOfSet π) (pathPairs L ∩ leftOfSet π) :=
    (disjoint_pathPairs_reverse hnd).symm.mono Finset.inter_subset_left Finset.inter_subset_left
  rw [← Finset.card_union_of_disjoint hdisj, ← Finset.union_inter_distrib_right,
    Finset.union_comm (pathPairs L.reverse),
    pathPairs_union_reverse hnd (fun x ↦ (List.mem_toFinset).symm)]
  have hbij : (((L.toFinset ×ˢ L.toFinset).filter fun p ↦ p.1 ≠ p.2) ∩ leftOfSet π).card =
      (pathPairs L).card := by
    have h2 : 2 * (((L.toFinset ×ˢ L.toFinset).filter fun p ↦ p.1 ≠ p.2) ∩ leftOfSet π).card =
        ((L.toFinset ×ˢ L.toFinset).filter fun p ↦ p.1 ≠ p.2).card := by
      set A := ((L.toFinset ×ˢ L.toFinset).filter fun p ↦ p.1 ≠ p.2) ∩ leftOfSet π
      have hdisjA : Disjoint A (A.image Prod.swap) := by
        rw [Finset.disjoint_left]
        rintro ⟨u, v⟩ h1 h2
        rw [Finset.mem_image] at h2
        obtain ⟨⟨a, b⟩, hab, heq⟩ := h2
        rw [Prod.swap_prod_mk, Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact lt_irrefl _ (lt_trans (mem_leftOfSet.mp (Finset.mem_inter.mp h1).2)
          (mem_leftOfSet.mp (Finset.mem_inter.mp hab).2))
      have hunionA :
          A ∪ A.image Prod.swap = (L.toFinset ×ˢ L.toFinset).filter fun p ↦ p.1 ≠ p.2 := by
        ext ⟨u, v⟩
        simp only [A, Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_product,
          mem_leftOfSet, Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
        constructor
        · rintro (⟨h, _⟩ | ⟨a, b, ⟨⟨⟨ha, hb⟩, hne⟩, _⟩, rfl, rfl⟩)
          · exact h
          · exact ⟨⟨hb, ha⟩, hne.symm⟩
        · rintro ⟨⟨hu, hv⟩, hne⟩
          rcases lt_or_gt_of_ne (fun h ↦ hne (π.injective h)) with hlt | hgt
          · exact Or.inl ⟨⟨⟨hu, hv⟩, hne⟩, hlt⟩
          · exact Or.inr ⟨v, u, ⟨⟨⟨hv, hu⟩, hne.symm⟩, hgt⟩, rfl, rfl⟩
      rw [← hunionA, Finset.card_union_of_disjoint hdisjA,
        Finset.card_image_of_injective _ Prod.swap_injective, two_mul]
    have h3 :
        2 * (pathPairs L).card = ((L.toFinset ×ˢ L.toFinset).filter fun p ↦ p.1 ≠ p.2).card := by
      rw [← pathPairs_union_reverse hnd (fun x ↦ (List.mem_toFinset).symm),
        Finset.card_union_of_disjoint (disjoint_pathPairs_reverse hnd)]
      have hrev : (pathPairs L.reverse).card = (pathPairs L).card := by
        have h1 : pathPairs L.reverse = (pathPairs L).image Prod.swap := by
          ext ⟨u, v⟩
          simp only [mem_pathPairs_reverse hnd, Finset.mem_image, Prod.exists, Prod.swap_prod_mk,
            Prod.mk.injEq]
          exact ⟨fun h ↦ ⟨v, u, h, rfl, rfl⟩, fun ⟨a, b, h, ha, hb⟩ ↦ by subst ha hb; exact h⟩
        rw [h1, Finset.card_image_of_injective _ Prod.swap_injective]
      omega
    omega
  rw [hbij, card_pathPairs hnd (fun x ↦ (List.mem_toFinset).symm)]

/-! ### Canonical merged path ordering and `IsMinLA` after rearranging -/

/-- Choose a path ordering of component `compFinset G x`, oriented to end at `x` when `x` is an
endpoint (`vertexDegree G x ≤ 1`). -/
noncomputable def pathOrderEndingAt {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsLineGraph G)
    (x : Fin n) : List (Fin n) :=
  let L := (exists_path_order_of_component hG (compFinset_mem_components G x)).choose
  if h : ∃ hpos : 0 < L.length, L[L.length - 1]'(by omega) = x then L else L.reverse

/-- `pathOrderEndingAt hG x` is a valid path ordering ending at `x` whenever
`vertexDegree G x ≤ 1`. -/
theorem pathOrderEndingAt_spec {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsLineGraph G)
    {x : Fin n} (hdeg : vertexDegree G x ≤ 1) :
    let L := pathOrderEndingAt hG x
    IsPathOrder G (compFinset G x) L ∧
      ∃ hpos : 0 < L.length, L[L.length - 1]'(by omega) = x := by
  dsimp only [pathOrderEndingAt]
  set L₀ := (exists_path_order_of_component hG (compFinset_mem_components G x)).choose
  have hL₀ : IsPathOrder G (compFinset G x) L₀ :=
    (exists_path_order_of_component hG (compFinset_mem_components G x)).choose_spec
  obtain ⟨i, hi, hix, hfl⟩ := endpoint_is_first_or_last hL₀ (self_mem_compFinset G x) hdeg
  have hlen_pos : 0 < L₀.length := by omega
  split_ifs with h
  · exact ⟨hL₀, h⟩
  · refine ⟨hL₀.reverse, by rw [List.length_reverse]; exact hlen_pos, ?_⟩
    have hi0 : i = 0 := by
      rcases hfl with rfl | hlast
      · rfl
      · exfalso
        have heq : L₀[L₀.length - 1]'(by omega) = x := by
          convert hix using 2; omega
        exact h ⟨hlen_pos, heq⟩
    subst hi0
    rw [List.getElem_reverse]
    convert hix using 2
    rw [List.length_reverse]; omega

/-- Choose a path ordering of component `compFinset G z`, oriented to start at `z` when `z` is an
endpoint (`vertexDegree G z ≤ 1`). -/
noncomputable def pathOrderStartingAt {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsLineGraph G)
    (z : Fin n) : List (Fin n) :=
  (pathOrderEndingAt hG z).reverse

/-- `pathOrderStartingAt hG z` is a valid path ordering starting at `z` whenever
`vertexDegree G z ≤ 1`. -/
theorem pathOrderStartingAt_spec {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsLineGraph G)
    {z : Fin n} (hdeg : vertexDegree G z ≤ 1) :
    let L := pathOrderStartingAt hG z
    IsPathOrder G (compFinset G z) L ∧ ∃ hpos : 0 < L.length, L[0]'hpos = z := by
  obtain ⟨hP, hpos, hlast⟩ := pathOrderEndingAt_spec hG hdeg
  dsimp only [pathOrderStartingAt]
  refine ⟨hP.reverse, by rw [List.length_reverse]; exact hpos, ?_⟩
  rw [List.getElem_reverse]
  simpa using hlast

/-- Canonical path ordering `L_X ++ L_Z` of the merged component `X ∪ Z` after a valid line merge
`r = (x, z)`. -/
noncomputable def mergedPathOrder {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsLineGraph G)
    (r : Fin n × Fin n) : List (Fin n) :=
  pathOrderEndingAt hG r.1 ++ pathOrderStartingAt hG r.2

/-- Unfolding identity for `mergedPathOrder`. -/
theorem mergedPathOrder_eq {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsLineGraph G)
    (r : Fin n × Fin n) :
    mergedPathOrder hG r = pathOrderEndingAt hG r.1 ++ pathOrderStartingAt hG r.2 := by
  unfold mergedPathOrder; rfl

/-- `mergedPathOrder hG r` is a valid `IsPathOrder` of `X ∪ Z` in `lineMergeStep G r`. -/
theorem mergedPathOrder_isPathOrder {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsLineGraph G)
    {r : Fin n × Fin n} (hval : IsValidLineMerge G r) :
    IsPathOrder (lineMergeStep G r) (compFinset G r.1 ∪ compFinset G r.2)
      (mergedPathOrder hG r) := by
  obtain ⟨hnr, hdeg1, hdeg2⟩ := isValidLineMerge_iff.mp hval
  obtain ⟨hLX, hLX_pos, hLX_last⟩ := pathOrderEndingAt_spec hG hdeg1
  obtain ⟨hLZ, hLZ_pos, hLZ_first⟩ := pathOrderStartingAt_spec hG hdeg2
  obtain ⟨hLX_nd, hLX_mem, hLX_adj, hLX_only⟩ := isPathOrder_iff.mp hLX
  obtain ⟨hLZ_nd, hLZ_mem, hLZ_adj, hLZ_only⟩ := isPathOrder_iff.mp hLZ
  set X := compFinset G r.1
  set Z := compFinset G r.2
  set LX := pathOrderEndingAt hG r.1
  set LZ := pathOrderStartingAt hG r.2
  have hXZ_ne : X ≠ Z := fun heq ↦ hnr (compFinset_eq_iff.mp heq)
  have hXZ : Disjoint X Z :=
    disjoint_of_mem_components (compFinset_mem_components G r.1)
      (compFinset_mem_components G r.2) hXZ_ne
  have hnd : (LX ++ LZ).Nodup := List.nodup_append.mpr ⟨hLX_nd, hLZ_nd, fun a ha b hb heq ↦
    Finset.disjoint_left.mp hXZ ((hLX_mem a).mp ha) ((hLZ_mem a).mp (heq ▸ hb))⟩
  change IsPathOrder (lineMergeStep G r) (X ∪ Z) (LX ++ LZ)
  rw [isPathOrder_iff]
  refine ⟨hnd, fun x ↦ by simp [hLX_mem, hLZ_mem], ?_, ?_⟩
  · intro i hi
    rw [List.length_append] at hi
    by_cases h1 : i + 1 < LX.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
      exact le_lineMergeStep G r (hLX_adj i h1)
    · by_cases h2 : i + 1 = LX.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have ha : LX[i]'(by omega) = r.1 := by
          have hi_eq : i = LX.length - 1 := by omega
          subst hi_eq
          exact hLX_last
        have hb : LZ[i + 1 - LX.length]'(by omega) = r.2 := by convert hLZ_first using 2; omega
        rw [ha, hb, adj_lineMergeStep_iff hval]
        exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hstep := hLZ_adj (i - LX.length) (by omega)
        have hb : LZ[i - LX.length + 1]'(by omega) = LZ[i + 1 - LX.length]'(by omega) := by
          congr 1; omega
        rw [← hb]
        exact le_lineMergeStep G r hstep
  · intro u hu v hv huv
    rw [adj_lineMergeStep_iff hval] at huv
    rcases huv with hGuv | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases Finset.mem_union.mp hu with huX | huZ
      · have hvX : v ∈ X := mem_compFinset.mpr ((mem_compFinset.mp huX).trans hGuv.reachable)
        obtain ⟨i, hi, hpair⟩ := hLX_only u huX v hvX hGuv
        refine ⟨i, by rw [List.length_append]; omega, ?_⟩
        rw [List.getElem_append_left (by omega), List.getElem_append_left hi]
        exact hpair
      · have hvZ : v ∈ Z := mem_compFinset.mpr ((mem_compFinset.mp huZ).trans hGuv.reachable)
        obtain ⟨i, hi, hpair⟩ := hLZ_only u huZ v hvZ hGuv
        refine ⟨LX.length + i, by rw [List.length_append]; omega, ?_⟩
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simpa [Nat.add_assoc] using hpair
    · refine ⟨LX.length - 1, by rw [List.length_append]; omega, Or.inl ⟨?_, ?_⟩⟩
      · rw [List.getElem_append_left (by omega)]; exact hLX_last
      · rw [List.getElem_append_right (by omega)]
        convert hLZ_first using 2; omega
    · refine ⟨LX.length - 1, by rw [List.length_append]; omega, Or.inr ⟨?_, ?_⟩⟩
      · rw [List.getElem_append_left (by omega)]; exact hLX_last
      · rw [List.getElem_append_right (by omega)]
        convert hLZ_first using 2; omega

/-- Rearranging a contiguous merged block `X ∪ Z` along `mergedPathOrder` (or its reverse) yields
a MinLA of `lineMergeStep G r`. -/
theorem rearrangeBlock_isMinLA_line {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsLineGraph G)
    {r : Fin n × Fin n} (hval : IsValidLineMerge G r) {π : Equiv.Perm (Fin n)}
    (hπ : IsMinLA G π) (hcontig : IsContiguous π (compFinset G r.1 ∪ compFinset G r.2)) :
    let L := mergedPathOrder hG r
    IsMinLA (lineMergeStep G r) (rearrangeBlock π L) ∧
    IsMinLA (lineMergeStep G r) (rearrangeBlock π L.reverse) := by
  dsimp only
  set L := mergedPathOrder hG r
  have hL : IsPathOrder (lineMergeStep G r) (compFinset G r.1 ∪ compFinset G r.2) L :=
    mergedPathOrder_isPathOrder hG hval
  have hG' : IsLineGraph (lineMergeStep G r) := isLineGraph_lineMergeStep hG r
  have haux : ∀ (M : List (Fin n)),
      IsPathOrder (lineMergeStep G r) (compFinset G r.1 ∪ compFinset G r.2) M →
      IsMinLA (lineMergeStep G r) (rearrangeBlock π M) := by
    intro M hM
    obtain ⟨hM_nd, hM_mem, _, hM_only⟩ := isPathOrder_iff.mp hM
    have hM_fin : M.toFinset = compFinset G r.1 ∪ compFinset G r.2 := by
      ext x; simp [hM_mem]
    have hM_ne : M.toFinset.Nonempty :=
      hM_fin ▸ ⟨r.1, Finset.mem_union_left _ (self_mem_compFinset G r.1)⟩
    have hM_contig : IsContiguous π M.toFinset := hM_fin ▸ hcontig
    rw [isMinLA_lineGraph_iff hG']
    intro u v huv
    by_cases hu : u ∈ M
    · have huU : u ∈ compFinset G r.1 ∪ compFinset G r.2 := (hM_mem u).mp hu
      have hvU : v ∈ compFinset G r.1 ∪ compFinset G r.2 := by
        have hcomp_eq : compFinset (lineMergeStep G r) r.1 =
            compFinset G r.1 ∪ compFinset G r.2 :=
          compFinset_lineMergeStep_of_mem hval (Or.inl (SimpleGraph.Reachable.refl r.1))
        have hr1u : (lineMergeStep G r).Reachable r.1 u := by
          rw [← mem_compFinset, hcomp_eq]; exact huU
        rw [← hcomp_eq, mem_compFinset]
        exact hr1u.trans huv.reachable
      obtain ⟨i, hi, hpair⟩ := hM_only u huU v hvU huv
      rw [edgeStretch_eq_one_iff]
      have hp1 := rearrangeBlock_apply_getElem hM_nd hM_ne hM_contig i (by omega)
      have hp2 := rearrangeBlock_apply_getElem hM_nd hM_ne hM_contig (i + 1) hi
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · have hv : v ∉ M := by
        intro hvM
        have hvU : v ∈ compFinset G r.1 ∪ compFinset G r.2 := (hM_mem v).mp hvM
        have hcomp_eq : compFinset (lineMergeStep G r) r.1 =
            compFinset G r.1 ∪ compFinset G r.2 :=
          compFinset_lineMergeStep_of_mem hval (Or.inl (SimpleGraph.Reachable.refl r.1))
        have hr1v : (lineMergeStep G r).Reachable r.1 v := by
          rw [← mem_compFinset, hcomp_eq]; exact hvU
        have huU : u ∈ compFinset G r.1 ∪ compFinset G r.2 := by
          rw [← hcomp_eq, mem_compFinset]; exact hr1v.trans huv.symm.reachable
        exact hu ((hM_mem u).mpr huU)
      have hGuv : G.Adj u v := by
        rw [adj_lineMergeStep_iff hval] at huv
        rcases huv with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h
        · exact absurd ((hM_mem r.1).mpr (Finset.mem_union_left _ (self_mem_compFinset G r.1))) hu
        · exact absurd ((hM_mem r.2).mpr (Finset.mem_union_right _ (self_mem_compFinset G r.2))) hu
      have hst : edgeStretch π u v = 1 := (isMinLA_lineGraph_iff hG π).mp hπ u v hGuv
      rw [edgeStretch_eq_one_iff] at hst ⊢
      rw [rearrangeBlock_apply_outside hM_nd hM_ne hM_contig hu,
        rearrangeBlock_apply_outside hM_nd hM_ne hM_contig hv]
      exact hst
  exact ⟨haux L hL, haux L.reverse hL.reverse⟩

end Papers.arxiv_2405_15963
