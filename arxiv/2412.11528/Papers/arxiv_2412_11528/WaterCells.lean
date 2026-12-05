module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, Aram Tangboonduangjit,
   "Water Cells in Compositions of 1s and 2s", arXiv:2412.11528,
   https://arxiv.org/abs/2412.11528, DOI: https://doi.org/10.1080/00150517.2025.2513335.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Composition
public import PaperLib.Combinatorics.Enumerative.DominanceComposition.Basic
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Tactic.FinCases

/-!
# Water Cells in Compositions of 1s and 2s: Foundations and Normal Forms

This module formalizes the foundational objects of Section 1 and Section 2 (introductory array
definitions) of Hopkins and Tangboonduangjit (`arXiv:2412.11528`): integer compositions
`Composition n`, MacMahon's cut-join conjugate (`cᶜ`), compositions `C₁₂(n)` with parts in `{1, 2}`
modeled by `Combinatorics.BoundedComposition n 2`, bargraph water cells `waterCells`, the array
`WSet n k` and counts `w n k`, and row-sum Fibonacci identities.

## Main declarations

- `Papers.arxiv_2412_11528.waterCellsList`, `Papers.arxiv_2412_11528.waterCells`:
  water-cell capacity of a bargraph / integer composition (`Composition n`).
- `Papers.arxiv_2412_11528.boundedTwoEquiv`, `Papers.arxiv_2412_11528.card_boundedTwo`:
  identification of `Combinatorics.BoundedComposition n 2` with `C₁₂(n)` and proof that
  `c₁₂(n) = Nat.fib (n + 1)`.
- `Papers.arxiv_2412_11528.WSet`, `Papers.arxiv_2412_11528.w`,
  `Papers.arxiv_2412_11528.sum_w_row`: the `(n, k)` water-cell sets, counts `w(n, k)`, and
  Fibonacci row sums.
- Concrete figure checks (`fig0`, `fig1`, `fig2`, `C(4)`, `C₁₂(4)`).

## Source correspondence

- `HopTang25.tex`, Section 1 (`lines 84–203`) and Section 2 intro
  (`lines 222–255`).

## Formalization Notes

None for the definitions and identities in this module.
-/

public section

namespace Papers.arxiv_2412_11528

open Combinatorics

/-! ### 1. Bargraph Water Cells on Lists and Compositions -/

/-- The water-cell capacity of a bargraph with column heights `l : List ℕ`, defined as the sum
over columns `i` of `min (prefixMax i) (suffixMax i) - l[i]`. -/
@[expose] def waterCellsList (l : List ℕ) : ℕ :=
  ∑ i : Fin l.length,
    (min ((l.take (i.1 + 1)).foldl max 0) ((l.drop i.1).foldl max 0) - l[i])

/-- Unfolding formula for `waterCellsList`. -/
theorem waterCellsList_def (l : List ℕ) :
    waterCellsList l =
      ∑ i : Fin l.length,
        (min ((l.take (i.1 + 1)).foldl max 0) ((l.drop i.1).foldl max 0) - l[i]) :=
  rfl

/-- The number of water cells in the bargraph of an integer composition `c : Composition n`. -/
@[expose] def waterCells {n : ℕ} (c : Composition n) : ℕ :=
  waterCellsList c.blocks

/-- Unfolding formula for `waterCells`. -/
theorem waterCells_def {n : ℕ} (c : Composition n) :
    waterCells c = waterCellsList c.blocks :=
  rfl

private lemma foldl_max_init (a : ℕ) (l : List ℕ) :
    l.foldl max a = max a (l.foldl max 0) := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih (max a x), ih (max 0 x)]
    have h0 : max 0 x = x := Nat.zero_max x
    rw [h0, max_assoc]

private lemma le_foldl_max_of_mem {x : ℕ} {l : List ℕ} (hx : x ∈ l) :
    x ≤ l.foldl max 0 := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.foldl_cons, foldl_max_init, Nat.zero_max]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

private lemma foldl_max_le_of_forall {l : List ℕ} {M : ℕ} (h : ∀ x ∈ l, x ≤ M) :
    l.foldl max 0 ≤ M := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, foldl_max_init, Nat.zero_max]
    exact max_le (h y (by simp)) (ih fun x hx ↦ h x (by simp [hx]))

private lemma exists_mem_eq_foldl_max {l : List ℕ} (hl : l ≠ []) :
    ∃ x ∈ l, x = l.foldl max 0 := by
  induction l with
  | nil => contradiction
  | cons y ys ih =>
    cases ys with
    | nil => exact ⟨y, by simp, by simp⟩
    | cons z zs =>
      obtain ⟨w, hw_mem, hw_eq⟩ := ih (by simp)
      rw [List.foldl_cons, foldl_max_init, Nat.zero_max]
      by_cases h : y ≤ (z :: zs).foldl max 0
      · refine ⟨w, List.mem_cons_of_mem y hw_mem, ?_⟩
        rw [max_eq_right h, hw_eq]
      · refine ⟨y, List.mem_cons_self, ?_⟩
        rw [max_eq_left (Nat.le_of_not_ge h)]

private lemma foldl_max_eq_two_iff {l : List ℕ} (hl : ∀ x ∈ l, x ≤ 2) :
    l.foldl max 0 = 2 ↔ 2 ∈ l := by
  constructor
  · intro h
    have hne : l ≠ [] := by
      rintro rfl
      simp at h
    obtain ⟨x, hx_mem, hx_eq⟩ := exists_mem_eq_foldl_max hne
    rw [← h, ← hx_eq]
    exact hx_mem
  · intro h2
    exact le_antisymm (foldl_max_le_of_forall hl) (le_foldl_max_of_mem h2)

/-- The empty list has `0` water cells. -/
@[simp]
theorem waterCellsList_nil : waterCellsList [] = 0 := by
  simp [waterCellsList_def]

/-- Any single-column bargraph has `0` water cells. -/
@[simp]
theorem waterCellsList_singleton (a : ℕ) : waterCellsList [a] = 0 := by
  simp [waterCellsList_def]

/-- Bargraph reversal preserves the number of water cells. -/
theorem waterCellsList_reverse (l : List ℕ) :
    waterCellsList l.reverse = waterCellsList l := by
  simp only [waterCellsList_def]
  refine Fintype.sum_equiv (Fin.revPerm.trans (finCongr List.length_reverse))
    (fun j : Fin l.reverse.length ↦
      min ((l.reverse.take (j.1 + 1)).foldl max 0) ((l.reverse.drop j.1).foldl max 0) -
        l.reverse[j])
    (fun i : Fin l.length ↦
      min ((l.take (i.1 + 1)).foldl max 0) ((l.drop i.1).foldl max 0) - l[i]) ?_
  intro j
  let i : Fin l.length := (Fin.revPerm.trans (finCongr List.length_reverse)) j
  have hi : i.1 = l.length - 1 - j.1 := by
    change (Fin.rev j).1 = l.length - 1 - j.1
    rw [Fin.val_rev]
    simp only [List.length_reverse]
    omega
  change min ((l.reverse.take (j.1 + 1)).foldl max 0) ((l.reverse.drop j.1).foldl max 0) -
      l.reverse[j] =
    min ((l.take (i.1 + 1)).foldl max 0) ((l.drop i.1).foldl max 0) - l[i]
  let jj : ℕ := j.1
  have hj_lt : jj < l.length := by simpa [jj, List.length_reverse] using j.isLt
  have htake : l.reverse.take (jj + 1) = (l.drop i.1).reverse := by
    rw [List.take_reverse]
    congr 2
    omega
  have hdrop : l.reverse.drop jj = (l.take (i.1 + 1)).reverse := by
    rw [List.drop_reverse]
    congr 2
    omega
  have hget : l.reverse[j] = l[i] := by
    simp only [Fin.getElem_fin]
    rw [List.getElem_reverse]
    congr 1
    omega
  have hfold_rev : ∀ s : List ℕ, s.reverse.foldl max 0 = s.foldl max 0 := by
    intro s
    induction s with
    | nil => simp
    | cons a s ih =>
      conv_lhs => rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      conv_rhs => rw [List.foldl_cons, foldl_max_init, Nat.zero_max]
      exact max_comm _ _
  change min ((l.reverse.take (jj + 1)).foldl max 0) ((l.reverse.drop jj).foldl max 0) -
      l.reverse[j] =
    min ((l.take (i.1 + 1)).foldl max 0) ((l.drop i.1).foldl max 0) - l[i]
  rw [htake, hdrop, hget, hfold_rev, hfold_rev, min_comm]

/-- Reversing the blocks of a composition preserves its water cells. -/
@[simp]
theorem waterCells_reverse {n : ℕ} (c : Composition n) :
    waterCells c.reverse = waterCells c := by
  rw [waterCells_def, Composition.reverse_blocks, waterCellsList_reverse, waterCells_def]

/-- For a bargraph with all column heights in `{1, 2}`, each column contributes `1` water cell
if and only if its height is `1` and there is a column of height `2` both strictly to its left
and strictly to its right. -/
theorem waterCellsList_of_mem_one_two {l : List ℕ} (hl : ∀ x ∈ l, x = 1 ∨ x = 2) :
    waterCellsList l =
      ∑ i : Fin l.length,
        if l[i] = 1 ∧ 2 ∈ l.take i.1 ∧ 2 ∈ l.drop (i.1 + 1) then 1 else 0 := by
  have hl2 : ∀ x ∈ l, x ≤ 2 := fun x hx ↦ (hl x hx).elim (fun h ↦ h ▸ by omega) (fun h ↦ h ▸ le_rfl)
  rw [waterCellsList_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmem : l[i] ∈ l := List.getElem_mem i.2
  have htake_sub : ∀ x ∈ l.take (i.1 + 1), x ≤ 2 := fun x hx ↦ hl2 x (List.mem_of_mem_take hx)
  have hdrop_sub : ∀ x ∈ l.drop i.1, x ≤ 2 := fun x hx ↦ hl2 x (List.mem_of_mem_drop hx)
  have htake_split : l.take (i.1 + 1) = l.take i.1 ++ [l[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem i.2, Option.toList_some]; rfl
  have hdrop_split : l.drop i.1 = l[i] :: l.drop (i.1 + 1) := List.drop_eq_getElem_cons i.2
  have hmem_take : l[i] ∈ l.take (i.1 + 1) := by
    rw [htake_split]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have hmem_drop : l[i] ∈ l.drop i.1 := by
    rw [hdrop_split]
    exact List.mem_cons_self
  rcases hl l[i] hmem with h1 | h2
  · have hleft : (l.take (i.1 + 1)).foldl max 0 = 2 ↔ 2 ∈ l.take i.1 := by
      rw [foldl_max_eq_two_iff htake_sub, htake_split, List.mem_append, List.mem_singleton]
      simp [h1]
    have hright : (l.drop i.1).foldl max 0 = 2 ↔ 2 ∈ l.drop (i.1 + 1) := by
      rw [foldl_max_eq_two_iff hdrop_sub, hdrop_split, List.mem_cons]
      simp [h1]
    have hle_left : (l.take (i.1 + 1)).foldl max 0 ≤ 2 := foldl_max_le_of_forall htake_sub
    have hle_right : (l.drop i.1).foldl max 0 ≤ 2 := foldl_max_le_of_forall hdrop_sub
    have hge_left : 1 ≤ (l.take (i.1 + 1)).foldl max 0 := by
      conv_lhs => rw [← h1]
      exact le_foldl_max_of_mem hmem_take
    have hge_right : 1 ≤ (l.drop i.1).foldl max 0 := by
      conv_lhs => rw [← h1]
      exact le_foldl_max_of_mem hmem_drop
    by_cases hcond : 2 ∈ l.take i.1 ∧ 2 ∈ l.drop (i.1 + 1)
    · have hl2' : (l.take (i.1 + 1)).foldl max 0 = 2 := hleft.mpr hcond.1
      have hr2' : (l.drop i.1).foldl max 0 = 2 := hright.mpr hcond.2
      simp [h1, hcond, hl2', hr2']
    · have hmin_le : min ((l.take (i.1 + 1)).foldl max 0) ((l.drop i.1).foldl max 0) ≤ 1 := by
        rw [not_and_or] at hcond
        rcases hcond with hnl | hnr
        · have : (l.take (i.1 + 1)).foldl max 0 ≠ 2 := fun h ↦ hnl (hleft.mp h)
          exact min_le_of_left_le (by omega)
        · have : (l.drop i.1).foldl max 0 ≠ 2 := fun h ↦ hnr (hright.mp h)
          exact min_le_of_right_le (by omega)
      have hmin_eq : min ((l.take (i.1 + 1)).foldl max 0) ((l.drop i.1).foldl max 0) = 1 :=
        le_antisymm hmin_le (le_min hge_left hge_right)
      simp only [h1, hmin_eq, Nat.sub_self, true_and]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hcond).symm
  · have hge_left : 2 ≤ (l.take (i.1 + 1)).foldl max 0 := by
      conv_lhs => rw [← h2]
      exact le_foldl_max_of_mem hmem_take
    have hge_right : 2 ≤ (l.drop i.1).foldl max 0 := by
      conv_lhs => rw [← h2]
      exact le_foldl_max_of_mem hmem_drop
    have hmin_ge : 2 ≤ min ((l.take (i.1 + 1)).foldl max 0) ((l.drop i.1).foldl max 0) :=
      le_min hge_left hge_right
    have hmin_le : min ((l.take (i.1 + 1)).foldl max 0) ((l.drop i.1).foldl max 0) ≤ 2 :=
      min_le_of_left_le (foldl_max_le_of_forall htake_sub)
    have hmin_eq : min ((l.take (i.1 + 1)).foldl max 0) ((l.drop i.1).foldl max 0) = 2 :=
      le_antisymm hmin_le hmin_ge
    simp [h2, hmin_eq]

private lemma sum_range_getElem_count_one (l : List ℕ) :
    (∑ j ∈ Finset.range l.length, if h : j < l.length then if l[j] = 1 then 1 else 0 else 0) =
      l.count 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, Finset.sum_range_succ', Nat.zero_lt_succ, ↓reduceDIte,
      List.getElem_cons_zero, Nat.add_lt_add_iff_right, List.getElem_cons_succ, List.count_cons]
    rw [ih]
    by_cases hx : x = 1
    · subst hx; simp [add_comm]
    · simp [hx]

/-- Any bargraph of all `1`s has `0` water cells. -/
theorem waterCellsList_replicate_one (k : ℕ) :
    waterCellsList (List.replicate k 1) = 0 := by
  rw [waterCellsList_of_mem_one_two (fun x hx ↦ Or.inl (List.mem_replicate.mp hx).2)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hnot2 : ¬ 2 ∈ (List.replicate k 1).take i.1 := by
    intro h
    have := (List.mem_replicate.mp (List.mem_of_mem_take h)).2
    omega
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hnot2 h.2.1)

/-- In any `{1, 2}`-bargraph, prepending and appending runs of `1`s outside a `2 ... 2` bracket
leaves the water-cell count equal to the number of `1`s strictly between the outer `2`s. -/
theorem waterCellsList_bracket_two {a t : ℕ} {mid : List ℕ}
    (hmid : ∀ x ∈ mid, x = 1 ∨ x = 2) :
    waterCellsList (List.replicate a 1 ++ [2] ++ mid ++ [2] ++ List.replicate t 1) =
      mid.count 1 := by
  let L := List.replicate a 1 ++ [2] ++ mid ++ [2] ++ List.replicate t 1
  have hL : ∀ x ∈ L, x = 1 ∨ x = 2 := by
    intro x hx
    simp only [L, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    rcases hx with (((⟨_, rfl⟩ | rfl) | hx) | rfl) | ⟨_, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact hmid x hx
    · exact Or.inr rfl
    · exact Or.inl rfl
  change waterCellsList L = mid.count 1
  rw [waterCellsList_of_mem_one_two hL]
  have hsum_rng :
      (∑ i : Fin L.length, if L[i] = 1 ∧ 2 ∈ L.take i.1 ∧ 2 ∈ L.drop (i.1 + 1) then 1 else 0) =
        ∑ i ∈ Finset.range L.length, if h : i < L.length then
          if L[i] = 1 ∧ 2 ∈ L.take i ∧ 2 ∈ L.drop (i + 1) then 1 else 0 else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [i.isLt]
  rw [hsum_rng]
  have hlen : L.length = (a + 1) + (mid.length + (1 + t)) := by
    simp [L]; omega
  have hL_assoc : L = (List.replicate a 1 ++ [2]) ++ (mid ++ ([2] ++ List.replicate t 1)) := by
    simp [L, List.append_assoc]
  have hsum_split :
      (∑ i ∈ Finset.range L.length, if h : i < L.length then
        if L[i] = 1 ∧ 2 ∈ L.take i ∧ 2 ∈ L.drop (i + 1) then 1 else 0 else 0) =
        ∑ i ∈ Finset.range ((a + 1) + (mid.length + (1 + t))), if h : i < L.length then
          if L[i] = 1 ∧ 2 ∈ L.take i ∧ 2 ∈ L.drop (i + 1) then 1 else 0 else 0 :=
    Finset.sum_congr (congrArg Finset.range hlen) fun _ _ ↦ rfl
  rw [hsum_split, Finset.sum_range_add]
  have hz1 : (∑ i ∈ Finset.range (a + 1), if h : i < L.length then
      if L[i] = 1 ∧ 2 ∈ L.take i ∧ 2 ∈ L.drop (i + 1) then 1 else 0 else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hiL : i < L.length := by rw [hlen]; omega
    simp only [hiL, ↓reduceDIte]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
    · have hnot2 : ¬ 2 ∈ L.take i := by
        rw [hL_assoc, List.take_append_of_le_length (by simp; omega),
          List.take_append_of_le_length (by simp; omega)]
        intro h
        have := (List.mem_replicate.mp (List.mem_of_mem_take h)).2
        omega
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hnot2 h.2.1)
    · have hget2 : L[i]'hiL = 2 := by
        revert hiL
        rw [hL_assoc]
        intro hiL
        rw [List.getElem_append_left (by simp [heq]),
          List.getElem_append_right (by simp [heq])]
        simp [heq]
      exact ite_eq_right_iff.mpr fun h ↦ by omega
  have hz2 : (∑ i ∈ Finset.range (1 + t),
      if h : (a + 1 + mid.length + i) < L.length then
        if L[a + 1 + mid.length + i] = 1 ∧
          2 ∈ L.take (a + 1 + mid.length + i) ∧
          2 ∈ L.drop (a + 1 + mid.length + i + 1) then 1 else 0 else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hiL : a + 1 + mid.length + i < L.length := by rw [hlen]; omega
    simp only [hiL, ↓reduceDIte]
    rcases i with _ | j
    · have hget2 : L[a + 1 + mid.length + 0]'hiL = 2 := by
        revert hiL
        rw [hL_assoc]
        intro hiL
        rw [List.getElem_append_right (by simp)]
        have hidx : a + 1 + mid.length + 0 - (List.replicate a 1 ++ [2]).length = mid.length := by
          simp
        simp only [hidx]
        simp only [List.getElem_append_right le_rfl, Nat.sub_self]
        rfl
      exact ite_eq_right_iff.mpr fun h ↦ by omega
    · have hnot2 : ¬ 2 ∈ L.drop (a + 1 + mid.length + (j + 1) + 1) := by
        rw [hL_assoc, List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
        simp only [List.length_append, List.length_replicate, List.length_singleton]
        rw [show a + 1 + mid.length + (j + 1) + 1 - (a + 1) = mid.length + (j + 2) by omega,
          List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
          Nat.add_sub_cancel_left]
        rw [List.drop_append, List.drop_eq_nil_of_le (by simp), List.nil_append,
          List.length_singleton]
        intro h
        have := (List.mem_replicate.mp (List.mem_of_mem_drop h)).2
        omega
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hnot2 h.2.2)
  have hmid_sum : (∑ i ∈ Finset.range mid.length,
      if h : (a + 1 + i) < L.length then
        if L[a + 1 + i] = 1 ∧ 2 ∈ L.take (a + 1 + i) ∧
          2 ∈ L.drop (a + 1 + i + 1) then 1 else 0 else 0) =
      ∑ j ∈ Finset.range mid.length, if h : j < mid.length then
        if mid[j] = 1 then 1 else 0 else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hjL : a + 1 + j < L.length := by rw [hlen]; omega
    simp only [hjL, hj, ↓reduceDIte]
    have hgetm : L[a + 1 + j]'hjL = mid[j] := by
      revert hjL
      rw [hL_assoc]
      intro hjL
      rw [List.getElem_append_right (by simp)]
      have hidx : a + 1 + j - (List.replicate a 1 ++ [2]).length = j := by simp
      simp only [hidx]
      exact List.getElem_append_left hj
    have h2l : 2 ∈ L.take (a + 1 + j) := by
      rw [hL_assoc, List.take_append, List.take_of_length_le (by simp)]
      simp
    have h2r : 2 ∈ L.drop (a + 1 + j + 1) := by
      rw [hL_assoc, List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
      simp only [List.length_append, List.length_replicate, List.length_singleton]
      rw [show a + 1 + j + 1 - (a + 1) = j + 1 by omega, List.drop_append]
      refine List.mem_append_right _ ?_
      have hj1 : j + 1 - mid.length = 0 := by omega
      simp [hj1]
    simp [hgetm, h2l, h2r]
  rw [hz1, zero_add, Finset.sum_range_add, hmid_sum]
  have hz2' : (∑ x ∈ Finset.range (1 + t),
      if h : a + 1 + (mid.length + x) < L.length then
        if L[a + 1 + (mid.length + x)] = 1 ∧ 2 ∈ L.take (a + 1 + (mid.length + x)) ∧
          2 ∈ L.drop (a + 1 + (mid.length + x) + 1) then 1 else 0 else 0) = 0 := by
    simpa [add_assoc] using hz2
  rw [hz2', add_zero, sum_range_getElem_count_one]

/-- A `{1, 2}`-bargraph with at most one `2` has `0` water cells. -/
theorem waterCellsList_single_two (a t : ℕ) :
    waterCellsList (List.replicate a 1 ++ [2] ++ List.replicate t 1) = 0 := by
  let L := List.replicate a 1 ++ [2] ++ List.replicate t 1
  have hL : ∀ x ∈ L, x = 1 ∨ x = 2 := by
    intro x hx
    simp only [L, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    rcases hx with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  change waterCellsList L = 0
  rw [waterCellsList_of_mem_one_two hL]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hL_assoc : L = List.replicate a 1 ++ ([2] ++ List.replicate t 1) := by
    simp [L, List.append_assoc]
  rcases lt_trichotomy i.1 a with hlt | heq | hgt
  · have hnot2 : ¬ 2 ∈ L.take i.1 := by
      let k : ℕ := i.1
      change ¬ 2 ∈ L.take k
      have htake : L.take k = (List.replicate a 1).take k := by
        rw [hL_assoc, List.take_append_of_le_length (by simp; omega)]
      rw [htake]
      intro h
      have := (List.mem_replicate.mp (List.mem_of_mem_take h)).2
      omega
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hnot2 h.2.1)
  · have hget2 : L[i] = 2 := by
      rw [Fin.getElem_fin]
      simp only [hL_assoc]
      rw [List.getElem_append_right (by simp; omega)]
      simp [heq]
    exact ite_eq_right_iff.mpr fun h ↦ by omega
  · have hnot2 : ¬ 2 ∈ L.drop (i.1 + 1) := by
      let k : ℕ := i.1
      have hdrop : L.drop (k + 1) = (List.replicate t 1).drop (k - a) := by
        have hk_ge : a ≤ k + 1 := by simp only [k]; omega
        have h1 : (List.replicate a 1).drop (k + 1) = [] :=
          List.drop_eq_nil_of_le (by rw [List.length_replicate]; exact hk_ge)
        have hk_ge2 : 1 ≤ k + 1 - a := by simp only [k]; omega
        have h2 : ([2] : List ℕ).drop (k + 1 - a) = [] :=
          List.drop_eq_nil_of_le (by rw [List.length_singleton]; exact hk_ge2)
        have hsub : k + 1 - a - 1 = k - a := by simp only [k]; omega
        rw [hL_assoc, List.drop_append, h1, List.nil_append, List.length_replicate,
          List.drop_append, h2, List.nil_append, List.length_singleton, hsub]
      change ¬ 2 ∈ L.drop (k + 1)
      rw [hdrop]
      intro h
      have := (List.mem_replicate.mp (List.mem_of_mem_drop h)).2
      omega
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hnot2 h.2.2)

/-! ### 2. Compositions, MacMahon's Conjugate, and $C_{12}(n)$ -/

/-- The count `c(n) = |C(n)|` of integer compositions of `n`. -/
@[expose] def compCount (n : ℕ) : ℕ :=
  Fintype.card (Composition n)

/-- Unfolding formula for `compCount`. -/
theorem compCount_def (n : ℕ) : compCount n = Fintype.card (Composition n) :=
  rfl

/-- MacMahon's composition count formula: `c(n) = 2 ^ (n - 1)` for `n ≥ 1`, and `c(0) = 1`. -/
theorem compCount_eq (n : ℕ) : compCount n = 2 ^ (n - 1) :=
  composition_card n

/-- Base convention `c(0) = 1`. -/
theorem compCount_zero : compCount 0 = 1 := by
  simp [compCount_eq]

/-- Example `c(4) = 8` from Section 1. -/
theorem compCount_four : compCount 4 = 8 := by
  simp [compCount_eq]

/-- MacMahon's cut-join conjugate `cᶜ` on `Composition n` (from the Boolean algebra structure on
`Composition n`) maps `(3, 1)` to `(1, 1, 2)` as in Figure 0. -/
theorem conjugate_three_one_eq_one_one_two :
    let c31 : Composition 4 := ⟨[3, 1], by decide, by decide⟩
    let c112 : Composition 4 := ⟨[1, 1, 2], by decide, by decide⟩
    c31ᶜ = c112 := by
  intro c31 c112
  rw [← Composition.boundaries_inj, Composition.boundaries_compl]
  ext x
  fin_cases x <;> decide

/-- Equivalence between `Combinatorics.BoundedComposition n 2` and compositions of `n` whose
parts belong to `{1, 2}` (`C₁₂(n)`). -/
@[expose] def boundedTwoEquiv (n : ℕ) :
    BoundedComposition n 2 ≃ {c : Composition n // ∀ b ∈ c.blocks, b = 1 ∨ b = 2} where
  toFun c := ⟨c.toComposition, fun b hb ↦ by
    have h1 := c.toComposition.one_le_blocks hb
    have h2 := c.blocks_le hb
    omega⟩
  invFun c := ⟨c.1, fun hb ↦ by
    rcases c.2 _ hb with rfl | rfl <;> omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward application of `boundedTwoEquiv`. -/
@[simp]
theorem boundedTwoEquiv_apply (n : ℕ) (c : BoundedComposition n 2) :
    (boundedTwoEquiv n c).1 = c.toComposition :=
  rfl

/-- Inverse application of `boundedTwoEquiv`. -/
@[simp]
theorem boundedTwoEquiv_symm_apply (n : ℕ)
    (c : {c : Composition n // ∀ b ∈ c.blocks, b = 1 ∨ b = 2}) :
    ((boundedTwoEquiv n).symm c).toComposition = c.1 :=
  rfl

private theorem generalizedFib_two_eq (n : ℕ) :
    generalizedFib 2 n = Nat.fib (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [generalizedFib_succ]
      have hmin : min 2 (n + 2) = 2 := min_eq_left (by omega)
      rw [hmin]
      have hsum : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
      rw [hsum, Finset.sum_pair (by decide)]
      have h1 : n + 1 + 1 - 1 = n + 1 := by omega
      have h2 : n + 1 + 1 - 2 = n := by omega
      rw [h1, h2, ih (n + 1) (by omega), ih n (by omega)]
      rw [add_comm]
      exact (Nat.fib_add_two (n := n + 1)).symm

/-- Classical Fibonacci enumeration of `C₁₂(n)`: `c₁₂(n) = F_{n+1}` for all `n ≥ 0`. -/
theorem card_boundedTwo (n : ℕ) :
    Fintype.card (BoundedComposition n 2) = Nat.fib (n + 1) := by
  rw [card_boundedComposition, generalizedFib_two_eq]

/-- Small example `c₁₂(4) = 5` from Section 1. -/
theorem card_boundedTwo_four : Fintype.card (BoundedComposition 4 2) = 5 := by
  rw [card_boundedTwo]
  decide

/-! ### 3. The Water-Cell Array $W(n, k)$ and $w(n, k)$ -/

/-- The set `W(n, k)` of compositions in `C₁₂(n)` having exactly `k` water cells. -/
@[expose] def WSet (n k : ℕ) : Type :=
  {c : BoundedComposition n 2 // waterCells c.toComposition = k}

/-- Decidable equality instance on `WSet n k`. -/
instance instDecidableEqWSet (n k : ℕ) : DecidableEq (WSet n k) :=
  inferInstanceAs (DecidableEq {c : BoundedComposition n 2 // waterCells c.toComposition = k})

/-- Finite type instance on `WSet n k`. -/
instance instFintypeWSet (n k : ℕ) : Fintype (WSet n k) :=
  inferInstanceAs (Fintype {c : BoundedComposition n 2 // waterCells c.toComposition = k})

/-- The count `w(n, k) = |W(n, k)|` of compositions in `C₁₂(n)` with `k` water cells. -/
@[expose] def w (n k : ℕ) : ℕ :=
  Fintype.card (WSet n k)

/-- Unfolding formula for `w`. -/
theorem w_def (n k : ℕ) : w n k = Fintype.card (WSet n k) :=
  rfl

/-- Helper to construct an element of `BoundedComposition n 2` from a list of `1`s and `2`s. -/
@[expose] def mkBoundedTwo {n : ℕ} (l : List ℕ) (hl : ∀ b ∈ l, b = 1 ∨ b = 2) (hsum : l.sum = n) :
    BoundedComposition n 2 :=
  BoundedComposition.ofList n 2 l
    (fun b hb ↦ (hl b hb).elim (fun h ↦ h ▸ by omega) (fun h ↦ h ▸ by omega))
    (fun b hb ↦ (hl b hb).elim (fun h ↦ h ▸ by omega) (fun h ↦ h ▸ by omega))
    hsum

/-- Block list of a bounded composition constructed via `mkBoundedTwo`. -/
@[simp]
theorem blocks_mkBoundedTwo {n : ℕ} (l : List ℕ) (hl : ∀ b ∈ l, b = 1 ∨ b = 2)
    (hsum : l.sum = n) :
    (mkBoundedTwo l hl hsum).toComposition.blocks = l :=
  rfl

/-- Concrete Figure 1 example: `(1, 2, 1, 4, 2, 4, 1, 2, 1, 3) ∈ C(21)` has `8` water cells. -/
theorem waterCells_fig1 :
    waterCells (⟨[1, 2, 1, 4, 2, 4, 1, 2, 1, 3], by decide, by decide⟩ : Composition 21) = 8 := by
  decide

/-- Concrete Figure 2(a) example: `(2, 1, 2) ∈ C₁₂(5)` has `1` water cell. -/
theorem waterCells_fig2a :
    waterCells (mkBoundedTwo (n := 5) [2, 1, 2] (by decide) (by decide)).toComposition = 1 := by
  decide

/-- Concrete Figure 2(b) example: `(2, 1, 1, 2) ∈ C₁₂(6)` has `2` water cells. -/
theorem waterCells_fig2b :
    waterCells
      (mkBoundedTwo (n := 6) [2, 1, 1, 2] (by decide) (by decide)).toComposition = 2 := by
  decide

/-- Concrete Figure 2(c) example: `(2, 1, 2, 1, 2) ∈ C₁₂(8)` has `2` water cells. -/
theorem waterCells_fig2c :
    waterCells
      (mkBoundedTwo (n := 8) [2, 1, 2, 1, 2] (by decide) (by decide)).toComposition = 2 := by
  decide

/-- Every part of a `BoundedComposition n 2` is `1` or `2`. -/
theorem boundedTwo_mem_one_or_two {n : ℕ} (c : BoundedComposition n 2) {b : ℕ}
    (hb : b ∈ c.toComposition.blocks) : b = 1 ∨ b = 2 := by
  have h1 := c.toComposition.one_le_blocks hb
  have h2 := c.blocks_le hb
  omega

/-- Every composition in `C₁₂(n)` has at most `n` water cells. -/
theorem waterCells_le_sum {n : ℕ} (c : BoundedComposition n 2) :
    waterCells c.toComposition ≤ n := by
  rw [waterCells_def, waterCellsList_of_mem_one_two (fun _ h ↦ boundedTwo_mem_one_or_two c h)]
  calc
    (∑ i : Fin c.toComposition.blocks.length,
        if c.toComposition.blocks[i] = 1 ∧ 2 ∈ c.toComposition.blocks.take i.1 ∧
          2 ∈ c.toComposition.blocks.drop (i.1 + 1) then 1 else 0)
      ≤ ∑ _i : Fin c.toComposition.blocks.length, 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs <;> omega
    _ = c.toComposition.length := by simp [Composition.length]
    _ ≤ n := c.toComposition.length_le

/-- Row sums of the `w(n, k)` triangle equal the Fibonacci numbers `F_{n+1}`. -/
theorem sum_w_row (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), w n k = Nat.fib (n + 1) := by
  rw [← card_boundedTwo n]
  simp only [w_def]
  let e : BoundedComposition n 2 ≃ (k : Fin (n + 1)) × WSet n k.1 :=
    { toFun := fun c ↦
        ⟨⟨waterCells c.toComposition, Nat.lt_succ_of_le (waterCells_le_sum c)⟩, ⟨c, rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨k, hk⟩, ⟨c, hc⟩⟩ ↦ by dsimp at hc ⊢; subst hc; rfl }
  have hcard := Fintype.card_congr e
  rw [hcard, Fintype.card_sigma, Fin.sum_univ_eq_sum_range (fun k ↦ Fintype.card (WSet n k))]

end Papers.arxiv_2412_11528
