module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Hetman, "Steiner systems
   S(2,6,121/126), S(2,7,169) based on difference families", arXiv:2401.08274,
   https://arxiv.org/abs/2401.08274. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Tree.Basic
public import PaperLib.Combinatorics.DifferenceFamily.Defs

/-!
# Concrete Difference Families, Short-Orbit Blocks, and Mirroring Helpers

This module defines the `List ℕ`-to-`ZMod v` family conversion helper, the block and family
mirroring transformations, the concrete cyclic difference families and relative difference families
for `(15, 3, 1)`, `(13, 3, 1)`, `(121, 6, 1)`, `(126, 6, 1)`, and `(169, 7, 1)`, the corresponding
short-orbit subgroup blocks, the literal-formula discrepancy sets from Section 2, and their
well-formedness and difference-preservation APIs for Ivan Hetman, *"Steiner systems
S(2,6,121/126), S(2,7,169) based on difference families"* (`arXiv:2401.08274`, source dated
2025-04-09).

## Main declarations

- **Indexed family conversion, sorting, and mirroring helpers**:
  `listFamilyToZMod`, `listFamilyToZMod_eq_getElem`,
  `isDifferenceFamily_listFamilyToZMod_of_mergeSort_eq`,
  `isRelativeDifferenceFamily_listFamilyToZMod_of_mergeSort_eq`,
  `listInsSort`, `mergeSort_nat_eq_listInsSort`, `mergeSort_le_eq_of_perm`,
  `pairwise_range'_le`, `listLexLe`,
  `mirrorNatBlock`, `mirrorNatBlock_length`, `mirrorNatBlock_lt`,
  `mirrorNatBlock_nodup`, `mirrorNatBlock_mirrorNatBlock`,
  `listBlockToZMod_mirrorNatBlock`, `addDiffCount_listBlockToZMod_mirrorNatBlock`,
  `mirrorNatFamily`, `card_listFamilyToZMod_mirrorNatFamily`,
  `addDiffCount_listFamilyToZMod_mirrorNatFamily`,
  `isDifferenceFamily_mirrorNatFamily_iff`,
  `isRelativeDifferenceFamily_mirrorNatFamily_iff`.
- **Algorithm walkthrough families for `v = 15` and `v = 13`**:
  `hetman15Lists`, `hetman15Blocks`, `hetman15ShortBlock`,
  `hetman15ShortBlock_eq`, `hetman15WrongShortBlock`,
  `card_hetman15WrongShortBlock`, `hetman15MirroredLists`,
  `hetman15MirroredBlocks`, `hetman15ReducedLists`, `hetman15ReducedMirrors`,
  `hetman15LiteralBadBlock`, `hetman13BaseLists`, `hetman13MirroredLists`,
  `hetman13CanonicalLists`, `hetman13Blocks`, `hetman13MirroredBlocks`,
  `hetman13CanonicalBlocks`.
- **Concrete `(121, 6, 1)` difference families and 48 mirrorings**:
  `ex1BaseLists`, `ex1MirrorLists`, `ex1Base`, `ex1Mirroring`,
  `ex1Base_eq_mirroring_zero`, `ex1BaseLists_wf`, `ex1MirrorLists_wf`.
- **Concrete `(126, 6, 1)` relative difference families, short block, and 64 mirrorings**:
  `ex2BaseLists`, `ex2MirrorLists`, `ex2Base`, `ex2Mirroring`,
  `ex2ShortBlock`, `ex2ShortBlock_eq`, `ex2WrongShortBlock`,
  `card_ex2WrongShortBlock`, `ex2Base_eq_mirroring_zero`,
  `ex2BaseLists_wf`, `ex2MirrorLists_wf`.
- **Concrete `(169, 7, 1)` difference families**:
  `ex3Lists`, `ex3Family`, `ex3Lists_wf`, `ex3Lists_getD_wf`.
- **Search tree helpers**:
  `NatTree`, `NatTree.mem`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2401.08274`, source dated
2025-04-09):

- Section 2 ("Algorithm description", `main.tex` lines 28–32): short-orbit block when `k ∣ v`,
  block mirroring involution `mirrorNatBlock` and family bitmask mirroring `mirrorNatFamily`,
  worked `(15, 3, 1)` relative difference family (`hetman15Blocks`, `hetman15ShortBlock`,
  `hetman15MirroredBlocks`, `hetman15ReducedMirrors`), and worked `(13, 3, 1)` difference families
  (`hetman13Blocks`, `hetman13MirroredBlocks`, `hetman13CanonicalBlocks`).
- Section 3 ("Results", `main.tex` lines 39–67):
  - First example (`main.tex` lines 39–48): 6 base `(121, 6, 1)` difference families
    (`ex1BaseLists`, `ex1Base`) and their `6 × 8 = 48` mirrorings (`ex1MirrorLists`,
    `ex1Mirroring`).
  - Second example (`main.tex` lines 49–60): 8 base `(126, 6, 6, 1)` relative difference families
    (`ex2BaseLists`, `ex2Base`), omitted short block `{0, 21, 42, 63, 84, 105}` (`ex2ShortBlock`),
    and their `8 × 8 = 64` mirrorings (`ex2MirrorLists`, `ex2Mirroring`).
  - Third example (`main.tex` lines 62–67): 4 `(169, 7, 1)` difference families (`ex3Lists`,
    `ex3Family`).

## Formalization Notes

Two formula discrepancies in Section 2 (`main.tex`, source dated
2025-04-09) have concrete sets formalized here:

1. **Short-orbit subgroup formula (`main.tex` line 28)**: When `k ∣ v`, the prose writes the last
   block as `(0, k, 2k, ..., (v - k))`, which has `v / k` elements rather than `k` elements
   whenever `v ≠ k^2` (`hetman15WrongShortBlock` has cardinality `5` for `v = 15, k = 3`,
   and `ex2WrongShortBlock` has cardinality `21` for `v = 126, k = 6`). The intended subgroup of
   order `k` used explicitly on `main.tex` lines 32 (`(0, 5, 10)`) and 49
   (`{0, 21, 42, 63, 84, 105}`) is `(0, v/k, 2(v/k), ..., v - v/k)` (`ZMod.zmodOrderFinset v k`,
   specialized in `hetman15ShortBlock` and `ex2ShortBlock`).
2. **Block mirroring formula (`main.tex` line 32)**: Fixing `b₁ = 0` and `b₂`, the prose writes
   `bᵢ ↦ b₁ + (v - bᵢ)`, which maps `(0, 7, 9)` mod `15` to `{0, 7, 6}`
   (`hetman15LiteralBadBlock`). The intended involution illustrated immediately on line 32
   (`(0, 7, 9) ↦ (0, 7, 13)` and `(0, 11, 12) ↦ (0, 11, 14)`) and in the `(169, 7, 1)` table on
   lines 63–66 is `bᵢ ↦ (b₂ + v - bᵢ) mod v` (`mirrorNatBlock`).
-/

public section

namespace Papers.arxiv_2401_08274

open ZMod
open scoped Finset

section FamilyHelpers

/-- Converts a list of natural-number blocks `blocks : List (List ℕ)` into a `Fin t`-indexed
family of finite subsets of `ZMod v`, defaulting out-of-range indices to `∅`. -/
@[expose]
def listFamilyToZMod (v t : ℕ) (blocks : List (List ℕ)) (i : Fin t) : Finset (ZMod v) :=
  listBlockToZMod v (blocks.getD i.1 [])

lemma listFamilyToZMod_def (v t : ℕ) (blocks : List (List ℕ)) (i : Fin t) :
    listFamilyToZMod v t blocks i = listBlockToZMod v (blocks.getD i.1 []) := rfl

@[simp, grind =]
lemma listFamilyToZMod_apply_of_lt {v t : ℕ} (blocks : List (List ℕ)) (i : Fin t)
    (hi : i.1 < blocks.length) :
    listFamilyToZMod v t blocks i = listBlockToZMod v blocks[i.1] := by
  rw [listFamilyToZMod_def, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some]

/-- When `blocks.length = t`, `listFamilyToZMod v t blocks` agrees with indexing `blocks`
directly by `i.1`. -/
theorem listFamilyToZMod_eq_getElem {v t : ℕ} {blocks : List (List ℕ)} (hlen : blocks.length = t) :
    listFamilyToZMod v t blocks = fun i : Fin t ↦ listBlockToZMod v blocks[i.1] := by
  ext i x
  rw [listFamilyToZMod_apply_of_lt blocks i (hlen ▸ i.2)]

/-- Every block of `listFamilyToZMod v t blocks` has cardinality `k` when `blocks` has length
`t` and duplicate-free blocks of length `k` with entries `< v`. -/
theorem card_listFamilyToZMod {v t k : ℕ} {blocks : List (List ℕ)} (hlen : blocks.length = t)
    (hblocks : ∀ B ∈ blocks, B.length = k ∧ B.Nodup ∧ ∀ x ∈ B, x < v) (i : Fin t) :
    #(listFamilyToZMod v t blocks i) = k := by
  have hi : i.1 < blocks.length := hlen ▸ i.2
  have hB := hblocks blocks[i.1] (List.getElem_mem hi)
  rw [listFamilyToZMod_apply_of_lt blocks i hi, card_listBlockToZMod_eq_length hB.2.1 hB.2.2, hB.1]

/-- Computable `mergeSort` verification certificate directly for `listFamilyToZMod`. -/
theorem isDifferenceFamily_listFamilyToZMod_of_mergeSort_eq {v k t : ℕ} [NeZero v]
    {blocks : List (List ℕ)} (hlen : blocks.length = t)
    (hblocks : ∀ B ∈ blocks, B.length = k ∧ B.Nodup ∧ ∀ x ∈ B, x < v)
    (hsort : (listFamilyDiffs v blocks).mergeSort (· ≤ ·) = List.range' 1 (v - 1)) :
    Finset.IsDifferenceFamily v k 1 (listFamilyToZMod v t blocks) := by
  rw [listFamilyToZMod_eq_getElem hlen]
  exact isDifferenceFamily_of_mergeSort_eq hlen hblocks hsort

/-- Computable `mergeSort` verification certificate for `(v, k, k, 1)`-relative difference families
directly on `listFamilyToZMod`. -/
theorem isRelativeDifferenceFamily_listFamilyToZMod_of_mergeSort_eq {v k t : ℕ} [NeZero v]
    {blocks : List (List ℕ)} (hk0 : 0 < k) (hk : k ∣ v) (hlen : blocks.length = t)
    (hblocks : ∀ B ∈ blocks, B.length = k ∧ B.Nodup ∧ ∀ x ∈ B, x < v)
    (hsort : ((listFamilyDiffs v blocks) ++
      (List.range' 1 (k - 1)).map (· * (v / k))).mergeSort (· ≤ ·) = List.range' 1 (v - 1)) :
    Finset.IsRelativeDifferenceFamily v k k 1 (zmodOrderSubgroup v k)
      (listFamilyToZMod v t blocks) := by
  rw [listFamilyToZMod_eq_getElem hlen]
  exact isRelativeDifferenceFamily_of_mergeSort_eq hk0 hk hlen hblocks hsort

end FamilyHelpers

section SortingHelpers

/-- Structural insertion helper for sorting a list under comparator `le`. -/
@[expose]
def listInsInsert {α : Type*} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: listInsInsert le x ys

/-- Structural insertion sort under comparator `le`, reducible in kernel `decide` proofs. -/
@[expose]
def listInsSort {α : Type*} (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => listInsInsert le x (listInsSort le xs)

private lemma listInsInsert_perm {α : Type*} (le : α → α → Bool) (x : α) :
    ∀ ys : List α, (listInsInsert le x ys).Perm (x :: ys)
  | [] => List.Perm.refl _
  | y :: ys => by
    rw [listInsInsert]
    cases h : le x y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ((listInsInsert_perm le x ys).cons y).trans (List.Perm.swap x y ys)
    · simp only [↓reduceIte]
      exact List.Perm.refl _

/-- `listInsSort le xs` is a permutation of `xs`. -/
theorem listInsSort_perm {α : Type*} (le : α → α → Bool) :
    ∀ xs : List α, (listInsSort le xs).Perm xs
  | [] => List.Perm.refl _
  | x :: xs => (listInsInsert_perm le x _).trans ((listInsSort_perm le xs).cons x)

private lemma listInsInsert_pairwise {α : Type*} (le : α → α → Bool)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, (le a b || le b a) = true) (x : α) :
    ∀ {ys : List α}, ys.Pairwise (fun a b ↦ le a b = true) →
      (listInsInsert le x ys).Pairwise (fun a b ↦ le a b = true)
  | [], _ => by simp [listInsInsert]
  | y :: ys, hy => by
    rw [List.pairwise_cons] at hy
    rw [listInsInsert]
    cases h : le x y
    · have hyx : le y x = true := by
        have ht := htotal x y
        simp only [h, Bool.false_or] at ht
        exact ht
      simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
      refine ⟨fun z hz ↦ ?_, listInsInsert_pairwise le htrans htotal x hy.2⟩
      rw [(listInsInsert_perm le x ys).mem_iff, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hyx
      · exact hy.1 z hz
    · simp only [↓reduceIte, List.pairwise_cons]
      refine ⟨fun z hz ↦ ?_, hy.1, hy.2⟩
      rw [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact h
      · exact htrans x y z h (hy.1 z hz)

/-- `listInsSort le xs` is pairwise ordered under any transitive total comparator `le`. -/
theorem listInsSort_pairwise {α : Type*} (le : α → α → Bool)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, (le a b || le b a) = true) :
    ∀ xs : List α, (listInsSort le xs).Pairwise (fun a b ↦ le a b = true)
  | [] => by simp [listInsSort]
  | x :: xs => listInsInsert_pairwise le htrans htotal x
      (listInsSort_pairwise le htrans htotal xs)

private lemma mergeSort_eq_listInsSort {α : Type*} (le : α → α → Bool)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, (le a b || le b a) = true)
    (hantisymm : ∀ a b, le a b = true → le b a = true → a = b) (xs : List α) :
    xs.mergeSort le = listInsSort le xs :=
  List.Perm.eq_of_pairwise (fun a b _ _ hab hba ↦ hantisymm a b hab hba)
    (List.pairwise_mergeSort htrans htotal xs) (listInsSort_pairwise le htrans htotal xs)
    ((List.mergeSort_perm xs le).trans (listInsSort_perm le xs).symm)

/-- Equivalence between `List.mergeSort (· ≤ ·)` and `listInsSort` on `List ℕ`. -/
theorem mergeSort_nat_eq_listInsSort (xs : List ℕ) :
    xs.mergeSort (· ≤ ·) = listInsSort (fun a b : ℕ ↦ decide (a ≤ b)) xs :=
  mergeSort_eq_listInsSort (fun a b : ℕ ↦ decide (a ≤ b))
    (fun _ _ _ hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a b)
    (fun _ _ hab hba ↦ by simp only [decide_eq_true_eq] at hab hba; exact le_antisymm hab hba) xs

/-- If `xs : List ℕ` is a permutation of a sorted list `ys`, then `xs.mergeSort (· ≤ ·) = ys`. -/
theorem mergeSort_le_eq_of_perm {xs ys : List ℕ} (hperm : xs.Perm ys)
    (hsorted : ys.Pairwise (· ≤ ·)) : xs.mergeSort (· ≤ ·) = ys := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ le_antisymm hab hba) ?_ hsorted
    ((List.mergeSort_perm xs _).trans hperm)
  refine (List.pairwise_mergeSort (le := fun a b : ℕ ↦ decide (a ≤ b))
    (fun a b c hab hbc ↦ ?_) (fun a b ↦ ?_) xs).imp (fun h ↦ by simpa using h)
  · simp only [decide_eq_true_eq] at hab hbc ⊢
    exact le_trans hab hbc
  · simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact le_total a b

/-- Every `List.range' s n` is sorted under `(· ≤ ·)`. -/
theorem pairwise_range'_le (s n : ℕ) : (List.range' s n).Pairwise (· ≤ ·) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.pairwise_cons]
    exact ⟨fun b hb ↦ by have := (List.mem_range'_1.mp hb).1; omega, ih (s + 1)⟩

/-- Decidable lexicographic order `≤` on `List ℕ`. -/
@[expose]
def listLexLe : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then listLexLe as bs else decide (a ≤ b)

/-- Antisymmetry of `listLexLe`. -/
theorem listLexLe_antisymm :
    ∀ a b : List ℕ, listLexLe a b = true → listLexLe b a = true → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [listLexLe] at h
  | _ :: _, [], h, _ => by simp [listLexLe] at h
  | a :: as, b :: bs, hab, hba => by
    simp only [listLexLe] at hab hba
    by_cases h : a = b
    · subst h; simp only [↓reduceIte] at hab hba
      exact congrArg (a :: ·) (listLexLe_antisymm as bs hab hba)
    · have hne : b ≠ a := Ne.symm h
      simp only [h, hne, ↓reduceIte, decide_eq_true_eq] at hab hba
      exact absurd (le_antisymm hab hba) h

/-- Transitivity of `listLexLe`. -/
theorem listLexLe_trans :
    ∀ a b c : List ℕ, listLexLe a b = true → listLexLe b c = true → listLexLe a c = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [listLexLe] at h
  | _ :: _, _ :: _, [], _, h => by simp [listLexLe] at h
  | a :: as, b :: bs, c :: cs, hab, hbc => by
    simp only [listLexLe] at hab hbc ⊢
    by_cases h₁ : a = b <;> by_cases h₂ : b = c
    · subst h₁ h₂; simp only [↓reduceIte] at hab hbc ⊢; exact listLexLe_trans as bs cs hab hbc
    · subst h₁; simp only [↓reduceIte, h₂, decide_eq_true_eq] at hab hbc ⊢; exact hbc
    · subst h₂; simp only [h₁, ↓reduceIte, decide_eq_true_eq] at hab hbc ⊢; exact hab
    · simp only [h₁, h₂, ↓reduceIte, decide_eq_true_eq] at hab hbc ⊢
      by_cases h₃ : a = c
      · subst h₃; omega
      · simp only [h₃, ↓reduceIte, decide_eq_true_eq]; exact le_trans hab hbc

/-- Totality of `listLexLe`. -/
theorem listLexLe_total : ∀ a b : List ℕ, (listLexLe a b || listLexLe b a) = true
  | [], _ => rfl
  | _ :: _, [] => by simp [listLexLe]
  | a :: as, b :: bs => by
    simp only [listLexLe]
    by_cases h : a = b
    · subst h; simp only [↓reduceIte]; exact listLexLe_total as bs
    · have hne : b ≠ a := Ne.symm h
      simp only [h, hne, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]; exact le_total a b

end SortingHelpers

section MirroringHelpers

/-- Mirrors a natural-number block modulo `v`: fixes the first two entries `b₁, b₂` and replaces
each subsequent entry `x` by `(b₂ + v - x) % v`, leaving lists of length `< 2` unchanged. When
`b₁ = 0`, this realizes the reflection-translation `z ↦ b₂ - z` in `ZMod v`. -/
@[expose]
def mirrorNatBlock (v : ℕ) : List ℕ → List ℕ
  | b₁ :: b₂ :: rest => b₁ :: b₂ :: rest.map fun x ↦ (b₂ + v - x) % v
  | xs => xs

lemma mirrorNatBlock_def (v : ℕ) (xs : List ℕ) :
    mirrorNatBlock v xs = match xs with
      | b₁ :: b₂ :: rest => b₁ :: b₂ :: rest.map fun x ↦ (b₂ + v - x) % v
      | xs => xs := rfl

@[simp, grind =]
lemma mirrorNatBlock_nil (v : ℕ) : mirrorNatBlock v [] = [] := rfl

@[simp, grind =]
lemma mirrorNatBlock_singleton (v a : ℕ) : mirrorNatBlock v [a] = [a] := rfl

@[simp, grind =]
lemma mirrorNatBlock_cons_cons (v b₁ b₂ : ℕ) (rest : List ℕ) :
    mirrorNatBlock v (b₁ :: b₂ :: rest) = b₁ :: b₂ :: rest.map fun x ↦ (b₂ + v - x) % v := rfl

/-- `mirrorNatBlock` preserves list length. -/
@[simp]
theorem mirrorNatBlock_length (v : ℕ) (xs : List ℕ) :
    (mirrorNatBlock v xs).length = xs.length := by
  cases xs with
  | nil => rfl
  | cons b₁ tl =>
    cases tl with
    | nil => rfl
    | cons b₂ rest => simp [mirrorNatBlock]

/-- `mirrorNatBlock v` preserves the upper bound `< v` on all entries. -/
theorem mirrorNatBlock_lt {v : ℕ} {xs : List ℕ} (hlt : ∀ x ∈ xs, x < v) :
    ∀ x ∈ mirrorNatBlock v xs, x < v := by
  cases xs with
  | nil => exact hlt
  | cons b₁ tl =>
    cases tl with
    | nil => exact hlt
    | cons b₂ rest =>
      have hb₁ : b₁ < v := hlt b₁ List.mem_cons_self
      have hb₂ : b₂ < v := hlt b₂ (List.mem_cons_of_mem b₁ List.mem_cons_self)
      have hv : 0 < v := Nat.lt_of_le_of_lt (Nat.zero_le b₁) hb₁
      intro y hy
      simp only [mirrorNatBlock_cons_cons, List.mem_cons, List.mem_map] at hy
      rcases hy with rfl | rfl | ⟨x, _, rfl⟩
      · exact hb₁
      · exact hb₂
      · exact Nat.mod_lt _ hv

private lemma mirror_entry_involutive {v b₂ x : ℕ} (hb₂ : b₂ < v) (hx : x < v) :
    (b₂ + v - (b₂ + v - x) % v) % v = x := by
  by_cases hle : x ≤ b₂
  · have h1 : b₂ + v - x = (b₂ - x) + v := by omega
    have hlt1 : b₂ - x < v := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
    have h2 : b₂ + v - (b₂ - x) = x + v := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  · have hlt1 : b₂ + v - x < v := by omega
    rw [Nat.mod_eq_of_lt hlt1]
    have h2 : b₂ + v - (b₂ + v - x) = x := by omega
    rw [h2, Nat.mod_eq_of_lt hx]

/-- `mirrorNatBlock v` is an involution on every block whose entries satisfy `< v`. -/
theorem mirrorNatBlock_mirrorNatBlock {v : ℕ} {xs : List ℕ} (hlt : ∀ x ∈ xs, x < v) :
    mirrorNatBlock v (mirrorNatBlock v xs) = xs := by
  cases xs with
  | nil => rfl
  | cons b₁ tl =>
    cases tl with
    | nil => rfl
    | cons b₂ rest =>
      have hb₂ : b₂ < v := hlt b₂ (List.mem_cons_of_mem b₁ List.mem_cons_self)
      simp only [mirrorNatBlock_cons_cons, List.map_map]
      congr 2
      simpa [Function.comp_def] using List.map_congr_left (g := id) fun x hx ↦
        mirror_entry_involutive hb₂
          (hlt x (List.mem_cons_of_mem b₁ (List.mem_cons_of_mem b₂ hx)))

/-- On a duplicate-free block starting with `0` whose entries satisfy `< v`, `mirrorNatBlock v`
preserves `List.Nodup`. -/
theorem mirrorNatBlock_nodup {v b₂ : ℕ} {rest : List ℕ} (hnd : (0 :: b₂ :: rest).Nodup)
    (hlt : ∀ x ∈ (0 :: b₂ :: rest), x < v) :
    (mirrorNatBlock v (0 :: b₂ :: rest)).Nodup := by
  have hb₂ : b₂ < v := hlt b₂ (List.mem_cons_of_mem 0 List.mem_cons_self)
  have h0_nd := List.nodup_cons.mp hnd
  have hb₂_nd := List.nodup_cons.mp h0_nd.2
  have h0_ne_b₂ : 0 ≠ b₂ := fun h ↦ h0_nd.1 (h ▸ List.mem_cons_self)
  have h0_notMem : 0 ∉ rest := fun h ↦ h0_nd.1 (List.mem_cons_of_mem b₂ h)
  have hb₂_notMem : b₂ ∉ rest := hb₂_nd.1
  rw [mirrorNatBlock_cons_cons, List.nodup_cons, List.nodup_cons]
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.mem_map, not_or]
    refine ⟨h0_ne_b₂, ?_⟩
    rintro ⟨x, hx, hmod⟩
    have hxlt : x < v := hlt x (List.mem_cons_of_mem 0 (List.mem_cons_of_mem b₂ hx))
    have hinv := mirror_entry_involutive hb₂ hxlt
    rw [hmod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hb₂] at hinv
    exact hb₂_notMem (hinv ▸ hx)
  · simp only [List.mem_map]
    rintro ⟨x, hx, hmod⟩
    have hxlt : x < v := hlt x (List.mem_cons_of_mem 0 (List.mem_cons_of_mem b₂ hx))
    have hinv := mirror_entry_involutive hb₂ hxlt
    have hv : 0 < v := hlt 0 List.mem_cons_self
    rw [hmod, show b₂ + v - b₂ = v by omega, Nat.mod_self] at hinv
    exact h0_notMem (hinv ▸ hx)
  · refine hb₂_nd.2.map_on fun x hx y hy heq ↦ ?_
    have hxlt : x < v := hlt x (List.mem_cons_of_mem 0 (List.mem_cons_of_mem b₂ hx))
    have hylt : y < v := hlt y (List.mem_cons_of_mem 0 (List.mem_cons_of_mem b₂ hy))
    calc
      x = (b₂ + v - (b₂ + v - x) % v) % v := (mirror_entry_involutive hb₂ hxlt).symm
      _ = (b₂ + v - (b₂ + v - y) % v) % v := by rw [heq]
      _ = y := mirror_entry_involutive hb₂ hylt

/-- For a block `0 :: b₂ :: rest` with entries `< v`, `mirrorNatBlock v` induces the image of
`ZMod.listBlockToZMod v (0 :: b₂ :: rest)` under `z ↦ (b₂ : ZMod v) - z`. -/
theorem listBlockToZMod_mirrorNatBlock {v b₂ : ℕ} {rest : List ℕ}
    (hlt : ∀ x ∈ (0 :: b₂ :: rest), x < v) :
    listBlockToZMod v (mirrorNatBlock v (0 :: b₂ :: rest)) =
      (listBlockToZMod v (0 :: b₂ :: rest)).image fun z ↦ (b₂ : ZMod v) - z := by
  have hv : 0 < v := hlt 0 List.mem_cons_self
  have : NeZero v := ⟨hv.ne'⟩
  ext z
  simp only [mirrorNatBlock_cons_cons, mem_listBlockToZMod_iff, Finset.mem_image, List.mem_cons,
    List.mem_map]
  constructor
  · rintro ⟨n, rfl | rfl | ⟨x, hx, rfl⟩, rfl⟩
    · exact ⟨(b₂ : ZMod v), ⟨b₂, Or.inr (Or.inl rfl), rfl⟩, by simp⟩
    · exact ⟨0, ⟨0, Or.inl rfl, by simp⟩, by simp⟩
    · refine ⟨(x : ZMod v), ⟨x, Or.inr (Or.inr hx), rfl⟩, ?_⟩
      have hxlt : x < v := hlt x (List.mem_cons_of_mem 0 (List.mem_cons_of_mem b₂ hx))
      rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
  · rintro ⟨w, ⟨n, rfl | rfl | hn, rfl⟩, rfl⟩
    · exact ⟨b₂, Or.inr (Or.inl rfl), by simp⟩
    · exact ⟨0, Or.inl rfl, by simp⟩
    · refine ⟨(b₂ + v - n) % v, Or.inr (Or.inr ⟨n, hn, rfl⟩), ?_⟩
      have hnlt : n < v := hlt n (List.mem_cons_of_mem 0 (List.mem_cons_of_mem b₂ hn))
      rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]

private lemma addDiffCount_image_sub_const {H : Type*} [AddCommGroup H] [DecidableEq H]
    (A : Finset H) (c g : H) :
    Finset.addDiffCount (A.image fun z ↦ c - z) (A.image fun z ↦ c - z) g =
      Finset.addDiffCount A A g := by
  have himg : (A.image fun z ↦ c - z) =
      (A.map (AddEquiv.neg H).toEmbedding).image (· + c) := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨-a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, (sub_eq_neg_add c a).symm⟩
    · rintro ⟨y, hy, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨a, ha, rfl⟩
      exact ⟨a, ha, sub_eq_neg_add c a⟩
  rw [himg, Finset.addDiffCount_image_add_right,
    ← Finset.addDiffCount_neg (A.map (AddEquiv.neg H).toEmbedding) g]
  exact Finset.addDiffCount_map_addEquiv (AddEquiv.neg H) A A g

/-- `mirrorNatBlock v` preserves self-difference multiplicities in `ZMod v` for every block
starting with `0` whose entries satisfy `< v`. -/
theorem addDiffCount_listBlockToZMod_mirrorNatBlock {v b₂ : ℕ} {rest : List ℕ}
    (hlt : ∀ x ∈ (0 :: b₂ :: rest), x < v) (g : ZMod v) :
    Finset.addDiffCount (listBlockToZMod v (mirrorNatBlock v (0 :: b₂ :: rest)))
        (listBlockToZMod v (mirrorNatBlock v (0 :: b₂ :: rest))) g =
      Finset.addDiffCount (listBlockToZMod v (0 :: b₂ :: rest))
        (listBlockToZMod v (0 :: b₂ :: rest)) g := by
  rw [listBlockToZMod_mirrorNatBlock hlt, addDiffCount_image_sub_const]

/-- Mirrors selected blocks of `blocks : List (List ℕ)` according to the binary bits of `mask`:
block `j` is replaced by `mirrorNatBlock v B` if `mask.testBit j = true` and kept unchanged
otherwise. Passing `2 * m` keeps block `0` unmirrored and mirrors block `j + 1` according to bit
`j` of `m`. -/
@[expose]
def mirrorNatFamily (v mask : ℕ) (blocks : List (List ℕ)) : List (List ℕ) :=
  blocks.mapIdx fun j B ↦ if mask.testBit j then mirrorNatBlock v B else B

lemma mirrorNatFamily_def (v mask : ℕ) (blocks : List (List ℕ)) :
    mirrorNatFamily v mask blocks =
      blocks.mapIdx fun j B ↦ if mask.testBit j then mirrorNatBlock v B else B := rfl

/-- `mirrorNatFamily` preserves the number of blocks. -/
@[simp]
theorem mirrorNatFamily_length (v mask : ℕ) (blocks : List (List ℕ)) :
    (mirrorNatFamily v mask blocks).length = blocks.length := by
  simp [mirrorNatFamily]

/-- With `mask = 0`, `mirrorNatFamily` leaves every block unchanged. -/
@[simp, grind =]
theorem mirrorNatFamily_zero (v : ℕ) (blocks : List (List ℕ)) :
    mirrorNatFamily v 0 blocks = blocks := by
  refine List.ext_getElem (by simp [mirrorNatFamily]) fun j _ _ ↦ ?_
  simp [mirrorNatFamily]

/-- Indexing into `mirrorNatFamily v mask blocks` applies `mirrorNatBlock v` iff
`mask.testBit j`. -/
theorem mirrorNatFamily_getElem {v mask : ℕ} (blocks : List (List ℕ)) (j : ℕ)
    (hj : j < blocks.length) :
    (mirrorNatFamily v mask blocks)[j]'(by simpa using hj) =
      if mask.testBit j then mirrorNatBlock v blocks[j] else blocks[j] := by
  simp [mirrorNatFamily]

private lemma exists_zero_cons_cons_of_head?_eq_zero {B : List ℕ}
    (hhd : B.head? = some 0) (hlen : 2 ≤ B.length) :
    ∃ b₂ rest, B = 0 :: b₂ :: rest := by
  rcases B with _ | ⟨b₁, _ | ⟨b₂, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · simp only [List.head?_cons, Option.some.injEq] at hhd
    exact ⟨b₂, rest, by subst hhd; rfl⟩

/-- Well-formedness of blocks (length `k`, `Nodup`, entries `< v`) is preserved by
`mirrorNatFamily` whenever each base block begins with `0` and has length `≥ 2`. -/
theorem mirrorNatFamily_wf {v k mask : ℕ} {blocks : List (List ℕ)}
    (h0 : ∀ B ∈ blocks, B.head? = some 0 ∧ 2 ≤ B.length)
    (hwf : ∀ B ∈ blocks, B.length = k ∧ B.Nodup ∧ ∀ x ∈ B, x < v) :
    ∀ B ∈ mirrorNatFamily v mask blocks, B.length = k ∧ B.Nodup ∧ ∀ x ∈ B, x < v := by
  intro B' hB'
  rw [List.mem_iff_getElem] at hB'
  rcases hB' with ⟨j, hj, rfl⟩
  have hj0 : j < blocks.length := by simpa using hj
  rw [mirrorNatFamily_getElem blocks j hj0]
  have hmem : blocks[j] ∈ blocks := List.getElem_mem hj0
  have hBj := hwf blocks[j] hmem
  split_ifs
  · have hB0 := h0 blocks[j] hmem
    rcases exists_zero_cons_cons_of_head?_eq_zero hB0.1 hB0.2 with ⟨b₂, rest, hEq⟩
    rw [hEq] at hBj ⊢
    exact ⟨(mirrorNatBlock_length v _).trans hBj.1, mirrorNatBlock_nodup hBj.2.1 hBj.2.2,
      mirrorNatBlock_lt hBj.2.2⟩
  · exact hBj

/-- Per-block cardinality in `ZMod v` is preserved by `mirrorNatFamily` whenever every base
block starts with `0`, has length `≥ 2`, and has entries `< v`. -/
theorem card_listFamilyToZMod_mirrorNatFamily {v t mask : ℕ} {blocks : List (List ℕ)}
    (hlen : blocks.length = t) (h0 : ∀ B ∈ blocks, B.head? = some 0 ∧ 2 ≤ B.length)
    (hlt : ∀ B ∈ blocks, ∀ x ∈ B, x < v) (i : Fin t) :
    #(listFamilyToZMod v t (mirrorNatFamily v mask blocks) i) =
      #(listFamilyToZMod v t blocks i) := by
  have hi : i.1 < blocks.length := by rw [hlen]; exact i.2
  have hi' : i.1 < (mirrorNatFamily v mask blocks).length := by simpa using hi
  rw [listFamilyToZMod_apply_of_lt _ i hi', listFamilyToZMod_apply_of_lt _ i hi,
    mirrorNatFamily_getElem blocks i.1 hi]
  split_ifs
  · have hmem : blocks[i.1] ∈ blocks := List.getElem_mem hi
    have hB0 := h0 blocks[i.1] hmem
    rcases exists_zero_cons_cons_of_head?_eq_zero hB0.1 hB0.2 with ⟨b₂, rest, hEq⟩
    have hBlt := hlt blocks[i.1] hmem
    rw [hEq] at hBlt ⊢
    rw [listBlockToZMod_mirrorNatBlock hBlt]
    exact Finset.card_image_of_injective _ fun _ _ h ↦ sub_right_injective h
  · rfl

/-- Per-block self-difference multiplicities in `ZMod v` are preserved by `mirrorNatFamily`
whenever every base block starts with `0`, has length `≥ 2`, and has entries `< v`. -/
theorem addDiffCount_listFamilyToZMod_mirrorNatFamily {v t mask : ℕ} {blocks : List (List ℕ)}
    (hlen : blocks.length = t) (h0 : ∀ B ∈ blocks, B.head? = some 0 ∧ 2 ≤ B.length)
    (hlt : ∀ B ∈ blocks, ∀ x ∈ B, x < v) (i : Fin t) (g : ZMod v) :
    Finset.addDiffCount (listFamilyToZMod v t (mirrorNatFamily v mask blocks) i)
        (listFamilyToZMod v t (mirrorNatFamily v mask blocks) i) g =
      Finset.addDiffCount (listFamilyToZMod v t blocks i)
        (listFamilyToZMod v t blocks i) g := by
  have hi : i.1 < blocks.length := by rw [hlen]; exact i.2
  have hi' : i.1 < (mirrorNatFamily v mask blocks).length := by simpa using hi
  rw [listFamilyToZMod_apply_of_lt _ i hi', listFamilyToZMod_apply_of_lt _ i hi,
    mirrorNatFamily_getElem blocks i.1 hi]
  split_ifs
  · have hmem : blocks[i.1] ∈ blocks := List.getElem_mem hi
    have hB0 := h0 blocks[i.1] hmem
    rcases exists_zero_cons_cons_of_head?_eq_zero hB0.1 hB0.2 with ⟨b₂, rest, hEq⟩
    have hBlt := hlt blocks[i.1] hmem
    rw [hEq] at hBlt ⊢
    exact addDiffCount_listBlockToZMod_mirrorNatBlock hBlt g
  · rfl

/-- Mirroring any subset of blocks via `mirrorNatFamily` preserves and reflects
`Finset.IsDifferenceFamily` whenever every base block starts with `0`, has length `≥ 2`, and has
entries `< v`. -/
theorem isDifferenceFamily_mirrorNatFamily_iff {v k l t mask : ℕ} [NeZero v]
    {blocks : List (List ℕ)} (hlen : blocks.length = t)
    (h0 : ∀ B ∈ blocks, B.head? = some 0 ∧ 2 ≤ B.length)
    (hlt : ∀ B ∈ blocks, ∀ x ∈ B, x < v) :
    Finset.IsDifferenceFamily v k l (listFamilyToZMod v t (mirrorNatFamily v mask blocks)) ↔
      Finset.IsDifferenceFamily v k l (listFamilyToZMod v t blocks) := by
  simp only [Finset.isDifferenceFamily_iff,
    card_listFamilyToZMod_mirrorNatFamily hlen h0 hlt,
    addDiffCount_listFamilyToZMod_mirrorNatFamily hlen h0 hlt]

/-- Mirroring any subset of blocks via `mirrorNatFamily` preserves and reflects
`Finset.IsRelativeDifferenceFamily` whenever every base block starts with `0`, has length `≥ 2`,
and has entries `< v`. -/
theorem isRelativeDifferenceFamily_mirrorNatFamily_iff {v u k l t mask : ℕ} [NeZero v]
    {U : AddSubgroup (ZMod v)} {blocks : List (List ℕ)} (hlen : blocks.length = t)
    (h0 : ∀ B ∈ blocks, B.head? = some 0 ∧ 2 ≤ B.length)
    (hlt : ∀ B ∈ blocks, ∀ x ∈ B, x < v) :
    Finset.IsRelativeDifferenceFamily v u k l U
        (listFamilyToZMod v t (mirrorNatFamily v mask blocks)) ↔
      Finset.IsRelativeDifferenceFamily v u k l U (listFamilyToZMod v t blocks) := by
  simp only [Finset.isRelativeDifferenceFamily_iff,
    card_listFamilyToZMod_mirrorNatFamily hlen h0 hlt,
    addDiffCount_listFamilyToZMod_mirrorNatFamily hlen h0 hlt]

end MirroringHelpers

section Section2Families

/-- Base block lists `[[0, 7, 9], [0, 11, 12]]` for the worked `v = 15, k = 3` relative difference
family in Section 2 (`main.tex` line 32). -/
@[expose]
def hetman15Lists : List (List ℕ) :=
  [[0, 7, 9], [0, 11, 12]]

lemma hetman15Lists_def : hetman15Lists = [[0, 7, 9], [0, 11, 12]] := rfl

/-- The two full-orbit base blocks `{0, 7, 9}` and `{0, 11, 12}` in `ZMod 15` (`main.tex`
line 32). -/
@[expose]
def hetman15Blocks : Fin 2 → Finset (ZMod 15) :=
  listFamilyToZMod 15 2 hetman15Lists

lemma hetman15Blocks_def : hetman15Blocks = listFamilyToZMod 15 2 hetman15Lists := rfl

@[simp]
lemma hetman15Blocks_zero : hetman15Blocks 0 = {0, 7, 9} := by
  ext x
  simp [hetman15Blocks_def, hetman15Lists_def, eq_comm]

@[simp]
lemma hetman15Blocks_one : hetman15Blocks 1 = {0, 11, 12} := by
  ext x
  simp [hetman15Blocks_def, hetman15Lists_def, eq_comm]

/-- The intended short-orbit subgroup block `{0, 5, 10}` of order `3` in `ZMod 15` (`main.tex`
line 32). -/
@[expose]
def hetman15ShortBlock : Finset (ZMod 15) :=
  zmodOrderFinset 15 3

lemma hetman15ShortBlock_def : hetman15ShortBlock = zmodOrderFinset 15 3 := rfl

/-- `hetman15ShortBlock` equals `{0, 5, 10}` in `ZMod 15`. -/
theorem hetman15ShortBlock_eq : hetman15ShortBlock = {0, 5, 10} := by
  rw [hetman15ShortBlock_def, zmodOrderFinset_def]
  decide

/-- `hetman15ShortBlock` has cardinality `3`. -/
@[simp]
theorem card_hetman15ShortBlock : #hetman15ShortBlock = 3 := by
  rw [hetman15ShortBlock_def]
  exact card_zmodOrderFinset (by decide) (by decide) (by decide)

/-- The literal tuple `{0, 3, 6, 9, 12}` produced by the Section 2 prose formula
`(0, k, 2k, ..., v - k)` at `v = 15, k = 3` (`main.tex` line 28), which has cardinality `5`
rather than `3`. -/
@[expose]
def hetman15WrongShortBlock : Finset (ZMod 15) :=
  {0, 3, 6, 9, 12}

lemma hetman15WrongShortBlock_def : hetman15WrongShortBlock = {0, 3, 6, 9, 12} := rfl

/-- `hetman15WrongShortBlock` coincides with `{j * 3 | j < 5}` in `ZMod 15`. -/
theorem hetman15WrongShortBlock_eq_image :
    hetman15WrongShortBlock = (Finset.range 5).image fun j ↦ ((j * 3 : ℕ) : ZMod 15) := by
  rw [hetman15WrongShortBlock_def]
  decide

/-- `hetman15WrongShortBlock` has cardinality `5` (rather than `k = 3`). -/
@[simp]
theorem card_hetman15WrongShortBlock : #hetman15WrongShortBlock = 5 := by
  rw [hetman15WrongShortBlock_def]
  decide

/-- Simultaneously mirrored block lists `[[0, 7, 13], [0, 11, 14]]` for `v = 15, k = 3`
(`main.tex` line 32). -/
@[expose]
def hetman15MirroredLists : List (List ℕ) :=
  [[0, 7, 13], [0, 11, 14]]

lemma hetman15MirroredLists_def : hetman15MirroredLists = [[0, 7, 13], [0, 11, 14]] := rfl

/-- `hetman15MirroredLists` is obtained by mirroring both blocks of `hetman15Lists`. -/
theorem hetman15MirroredLists_eq_mirrorNatFamily :
    hetman15MirroredLists = mirrorNatFamily 15 3 hetman15Lists := by
  decide

/-- Simultaneously mirrored blocks `{0, 7, 13}` and `{0, 11, 14}` in `ZMod 15` (`main.tex`
line 32). -/
@[expose]
def hetman15MirroredBlocks : Fin 2 → Finset (ZMod 15) :=
  listFamilyToZMod 15 2 hetman15MirroredLists

lemma hetman15MirroredBlocks_def :
    hetman15MirroredBlocks = listFamilyToZMod 15 2 hetman15MirroredLists := rfl

@[simp]
lemma hetman15MirroredBlocks_zero : hetman15MirroredBlocks 0 = {0, 7, 13} := by
  ext x
  simp [hetman15MirroredBlocks_def, hetman15MirroredLists_def, eq_comm]

@[simp]
lemma hetman15MirroredBlocks_one : hetman15MirroredBlocks 1 = {0, 11, 14} := by
  ext x
  simp [hetman15MirroredBlocks_def, hetman15MirroredLists_def, eq_comm]

/-- The `2^(2 - 1) = 2` reduced mirroring representatives for `v = 15, k = 3` fixing the first
block `[0, 7, 9]` (`main.tex` line 32). -/
@[expose]
def hetman15ReducedLists : Fin 2 → List (List ℕ)
  | ⟨0, _⟩ => [[0, 7, 9], [0, 11, 12]]
  | ⟨1, _⟩ => [[0, 7, 9], [0, 11, 14]]

lemma hetman15ReducedLists_def (m : Fin 2) :
    hetman15ReducedLists m = match m with
      | ⟨0, _⟩ => [[0, 7, 9], [0, 11, 12]]
      | ⟨1, _⟩ => [[0, 7, 9], [0, 11, 14]] := rfl

/-- `hetman15ReducedLists m` equals `mirrorNatFamily 15 (2 * m.1) hetman15Lists`. -/
theorem hetman15ReducedLists_eq_mirrorNatFamily (m : Fin 2) :
    hetman15ReducedLists m = mirrorNatFamily 15 (2 * m.1) hetman15Lists := by
  fin_cases m <;> decide

/-- The two non-isomorphic `(15, 3, 3, 1)`-relative difference family representatives in `ZMod 15`
obtained by reduced mirroring (`main.tex` line 32). -/
@[expose]
def hetman15ReducedMirrors (m : Fin 2) : Fin 2 → Finset (ZMod 15) :=
  listFamilyToZMod 15 2 (hetman15ReducedLists m)

lemma hetman15ReducedMirrors_def (m : Fin 2) :
    hetman15ReducedMirrors m = listFamilyToZMod 15 2 (hetman15ReducedLists m) := rfl

@[simp]
lemma hetman15ReducedMirrors_zero : hetman15ReducedMirrors 0 = hetman15Blocks := rfl

/-- The literal subset `{0, 7, 6}` of `ZMod 15` resulting from applying the Section 2 prose formula
`bᵢ ↦ b₁ + (v - bᵢ)` (`b₁ = 0, v = 15`) to `(0, 7, 9)` (`main.tex` line 32), rather than the
intended `{0, 7, 13}`. -/
@[expose]
def hetman15LiteralBadBlock : Finset (ZMod 15) :=
  {0, 7, 6}

lemma hetman15LiteralBadBlock_def : hetman15LiteralBadBlock = {0, 7, 6} := rfl

/-- Well-formedness of `hetman15Lists` and `hetman15ReducedLists`. -/
theorem hetman15ReducedLists_wf (m : Fin 2) :
    (hetman15ReducedLists m).length = 2 ∧
      ∀ B ∈ hetman15ReducedLists m, B.length = 3 ∧ B.Nodup ∧ ∀ x ∈ B, x < 15 := by
  fin_cases m <;> decide

/-- Base block lists `[[0, 9, 10], [0, 6, 8]]` for `v = 13, k = 3` following Hetman's maximal
adjacent-gap convention (`main.tex` lines 28, 32). -/
@[expose]
def hetman13BaseLists : List (List ℕ) :=
  [[0, 9, 10], [0, 6, 8]]

lemma hetman13BaseLists_def : hetman13BaseLists = [[0, 9, 10], [0, 6, 8]] := rfl

/-- Reduced-mirrored block lists `[[0, 9, 10], [0, 6, 11]]` for `v = 13, k = 3`, which is
multiplier-isomorphic to `hetman13BaseLists` (`main.tex` line 32). -/
@[expose]
def hetman13MirroredLists : List (List ℕ) :=
  [[0, 9, 10], [0, 6, 11]]

lemma hetman13MirroredLists_def : hetman13MirroredLists = [[0, 9, 10], [0, 6, 11]] := rfl

/-- `hetman13MirroredLists` is obtained from `hetman13BaseLists` by mirroring the second
block. -/
theorem hetman13MirroredLists_eq_mirrorNatFamily :
    hetman13MirroredLists = mirrorNatFamily 13 2 hetman13BaseLists := by
  decide

/-- Canonical translated `(13, 3, 1)` block lists `[[0, 1, 4], [0, 2, 7]]`. -/
@[expose]
def hetman13CanonicalLists : List (List ℕ) :=
  [[0, 1, 4], [0, 2, 7]]

lemma hetman13CanonicalLists_def : hetman13CanonicalLists = [[0, 1, 4], [0, 2, 7]] := rfl

/-- Base `(13, 3, 1)` difference family `{0, 9, 10}, {0, 6, 8}` in `ZMod 13`. -/
@[expose]
def hetman13Blocks : Fin 2 → Finset (ZMod 13) :=
  listFamilyToZMod 13 2 hetman13BaseLists

lemma hetman13Blocks_def : hetman13Blocks = listFamilyToZMod 13 2 hetman13BaseLists := rfl

@[simp]
lemma hetman13Blocks_zero : hetman13Blocks 0 = {0, 9, 10} := by
  ext x
  simp [hetman13Blocks_def, hetman13BaseLists_def, eq_comm]

@[simp]
lemma hetman13Blocks_one : hetman13Blocks 1 = {0, 6, 8} := by
  ext x
  simp [hetman13Blocks_def, hetman13BaseLists_def, eq_comm]

/-- Mirrored `(13, 3, 1)` difference family `{0, 9, 10}, {0, 6, 11}` in `ZMod 13`. -/
@[expose]
def hetman13MirroredBlocks : Fin 2 → Finset (ZMod 13) :=
  listFamilyToZMod 13 2 hetman13MirroredLists

lemma hetman13MirroredBlocks_def :
    hetman13MirroredBlocks = listFamilyToZMod 13 2 hetman13MirroredLists := rfl

@[simp]
lemma hetman13MirroredBlocks_zero : hetman13MirroredBlocks 0 = {0, 9, 10} := by
  ext x
  simp [hetman13MirroredBlocks_def, hetman13MirroredLists_def, eq_comm]

@[simp]
lemma hetman13MirroredBlocks_one : hetman13MirroredBlocks 1 = {0, 6, 11} := by
  ext x
  simp [hetman13MirroredBlocks_def, hetman13MirroredLists_def, eq_comm]

/-- Canonical `(13, 3, 1)` difference family `{0, 1, 4}, {0, 2, 7}` in `ZMod 13`. -/
@[expose]
def hetman13CanonicalBlocks : Fin 2 → Finset (ZMod 13) :=
  listFamilyToZMod 13 2 hetman13CanonicalLists

lemma hetman13CanonicalBlocks_def :
    hetman13CanonicalBlocks = listFamilyToZMod 13 2 hetman13CanonicalLists := rfl

@[simp]
lemma hetman13CanonicalBlocks_zero : hetman13CanonicalBlocks 0 = {0, 1, 4} := by
  ext x
  simp [hetman13CanonicalBlocks_def, hetman13CanonicalLists_def, eq_comm]

@[simp]
lemma hetman13CanonicalBlocks_one : hetman13CanonicalBlocks 1 = {0, 2, 7} := by
  ext x
  simp [hetman13CanonicalBlocks_def, hetman13CanonicalLists_def, eq_comm]

/-- Well-formedness of `hetman13BaseLists`, `hetman13MirroredLists`, and
`hetman13CanonicalLists`. -/
theorem hetman13Lists_wf :
    (hetman13BaseLists.length = 2 ∧
      ∀ B ∈ hetman13BaseLists, B.length = 3 ∧ B.Nodup ∧ ∀ x ∈ B, x < 13) ∧
    (hetman13MirroredLists.length = 2 ∧
      ∀ B ∈ hetman13MirroredLists, B.length = 3 ∧ B.Nodup ∧ ∀ x ∈ B, x < 13) ∧
    (hetman13CanonicalLists.length = 2 ∧
      ∀ B ∈ hetman13CanonicalLists, B.length = 3 ∧ B.Nodup ∧ ∀ x ∈ B, x < 13) := by
  decide

end Section2Families

section Example1Families

/-- The 6 base `(121, 6, 1)` difference families of 4 blocks of size 6 from Section 3 (`main.tex`
lines 41–46). -/
@[expose]
def ex1BaseLists : List (List (List ℕ)) :=
  [ [[0, 25, 37, 55, 76, 99], [0, 52, 57, 72, 110, 113],
     [0, 54, 71, 81, 90, 97], [0, 73, 75, 79, 107, 108]],
    [[0, 25, 45, 66, 79, 97], [0, 39, 46, 51, 83, 99],
     [0, 62, 63, 65, 71, 98], [0, 64, 74, 78, 93, 104]],
    [[0, 26, 35, 54, 72, 97], [0, 40, 47, 52, 91, 113],
     [0, 42, 53, 57, 63, 80], [0, 56, 76, 89, 90, 92]],
    [[0, 26, 41, 53, 73, 96], [0, 50, 52, 87, 111, 117],
     [0, 63, 72, 77, 105, 108], [0, 64, 75, 82, 83, 104]],
    [[0, 29, 31, 56, 80, 93], [0, 40, 46, 50, 66, 98],
     [0, 45, 60, 67, 78, 79], [0, 47, 68, 77, 82, 85]],
    [[0, 38, 39, 56, 61, 85], [0, 45, 51, 58, 66, 78],
     [0, 49, 53, 79, 90, 93], [0, 52, 54, 86, 102, 111]] ]

lemma ex1BaseLists_def :
    ex1BaseLists =
      [ [[0, 25, 37, 55, 76, 99], [0, 52, 57, 72, 110, 113],
         [0, 54, 71, 81, 90, 97], [0, 73, 75, 79, 107, 108]],
        [[0, 25, 45, 66, 79, 97], [0, 39, 46, 51, 83, 99],
         [0, 62, 63, 65, 71, 98], [0, 64, 74, 78, 93, 104]],
        [[0, 26, 35, 54, 72, 97], [0, 40, 47, 52, 91, 113],
         [0, 42, 53, 57, 63, 80], [0, 56, 76, 89, 90, 92]],
        [[0, 26, 41, 53, 73, 96], [0, 50, 52, 87, 111, 117],
         [0, 63, 72, 77, 105, 108], [0, 64, 75, 82, 83, 104]],
        [[0, 29, 31, 56, 80, 93], [0, 40, 46, 50, 66, 98],
         [0, 45, 60, 67, 78, 79], [0, 47, 68, 77, 82, 85]],
        [[0, 38, 39, 56, 61, 85], [0, 45, 51, 58, 66, 78],
         [0, 49, 53, 79, 90, 93], [0, 52, 54, 86, 102, 111]] ] := rfl

/-- The `6 × 8 = 48` mirrored `(121, 6, 1)` block lists obtained from `ex1BaseLists` by
keeping block `0` unmirrored and mirroring blocks `1, 2, 3` according to bits `0, 1, 2` of
`mask.1` (`main.tex` lines 39–46). -/
@[expose]
def ex1MirrorLists (idx : Fin 6) (mask : Fin 8) : List (List ℕ) :=
  mirrorNatFamily 121 (2 * mask.1) (ex1BaseLists.getD idx.1 [])

lemma ex1MirrorLists_def (idx : Fin 6) (mask : Fin 8) :
    ex1MirrorLists idx mask = mirrorNatFamily 121 (2 * mask.1) (ex1BaseLists.getD idx.1 []) := rfl

@[simp, grind =]
lemma ex1MirrorLists_zero (idx : Fin 6) :
    ex1MirrorLists idx 0 = ex1BaseLists.getD idx.1 [] := by
  simp [ex1MirrorLists_def]

/-- The 6 base `(121, 6, 1)` difference families in `ZMod 121` (`main.tex` lines 41–46). -/
@[expose]
def ex1Base (idx : Fin 6) : Fin 4 → Finset (ZMod 121) :=
  listFamilyToZMod 121 4 (ex1BaseLists.getD idx.1 [])

lemma ex1Base_def (idx : Fin 6) :
    ex1Base idx = listFamilyToZMod 121 4 (ex1BaseLists.getD idx.1 []) := rfl

/-- The `6 × 8 = 48` `(121, 6, 1)` difference families in `ZMod 121` generated by mirroring each
base family of `ex1Base` (`main.tex` lines 39–46). -/
@[expose]
def ex1Mirroring (idx : Fin 6) (mask : Fin 8) : Fin 4 → Finset (ZMod 121) :=
  listFamilyToZMod 121 4 (ex1MirrorLists idx mask)

lemma ex1Mirroring_def (idx : Fin 6) (mask : Fin 8) :
    ex1Mirroring idx mask = listFamilyToZMod 121 4 (ex1MirrorLists idx mask) := rfl

/-- Each base family `ex1Base idx` coincides with the unmirrored (`mask = 0`) member of
`ex1Mirroring`. -/
@[simp]
theorem ex1Base_eq_mirroring_zero (idx : Fin 6) : ex1Base idx = ex1Mirroring idx 0 := by
  rw [ex1Mirroring_def, ex1MirrorLists_zero, ex1Base_def]

/-- Well-formedness of all 6 base families in `ex1BaseLists`. -/
theorem ex1BaseLists_wf :
    ex1BaseLists.length = 6 ∧
      ∀ F ∈ ex1BaseLists, F.length = 4 ∧
        ∀ B ∈ F, (B.head? = some 0 ∧ 2 ≤ B.length) ∧
          B.length = 6 ∧ B.Nodup ∧ ∀ x ∈ B, x < 121 := by
  decide

/-- Every mirrored `(121, 6, 1)` family `ex1MirrorLists idx mask` consists of 4 duplicate-free
blocks of length 6 with entries `< 121`. -/
theorem ex1MirrorLists_wf :
    ∀ (idx : Fin 6) (mask : Fin 8),
      (ex1MirrorLists idx mask).length = 4 ∧
        ∀ B ∈ ex1MirrorLists idx mask, B.length = 6 ∧ B.Nodup ∧ ∀ x ∈ B, x < 121 := by
  intro idx mask
  have hbase := ex1BaseLists_wf
  have hi : idx.1 < ex1BaseLists.length := by rw [hbase.1]; exact idx.2
  have hget : ex1BaseLists.getD idx.1 [] = ex1BaseLists[idx.1] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hF := hbase.2 ex1BaseLists[idx.1] (List.getElem_mem hi)
  rw [ex1MirrorLists_def, hget]
  exact ⟨(mirrorNatFamily_length _ _ _).trans hF.1,
    mirrorNatFamily_wf (fun B hB ↦ (hF.2 B hB).1) (fun B hB ↦ (hF.2 B hB).2)⟩

end Example1Families

section Example2Families

/-- The 8 base `(126, 6, 6, 1)` relative difference families of 4 full-orbit blocks of size 6 from
Section 3 (`main.tex` lines 51–58). -/
@[expose]
def ex2BaseLists : List (List (List ℕ)) :=
  [ [[0, 26, 38, 56, 81, 103], [0, 40, 48, 68, 99, 102],
     [0, 41, 57, 93, 94, 107], [0, 80, 82, 87, 91, 97]],
    [[0, 28, 46, 68, 85, 101], [0, 45, 52, 65, 95, 99],
     [0, 49, 59, 64, 78, 115], [0, 82, 88, 90, 91, 114]],
    [[0, 30, 50, 69, 95, 123], [0, 34, 59, 77, 82, 94],
     [0, 64, 68, 79, 119, 120], [0, 80, 88, 90, 104, 117]],
    [[0, 35, 36, 64, 89, 103], [0, 44, 60, 70, 77, 92],
     [0, 55, 57, 61, 102, 107], [0, 75, 83, 86, 95, 113]],
    [[0, 36, 37, 47, 77, 108], [0, 38, 52, 64, 91, 97],
     [0, 46, 50, 66, 69, 94], [0, 68, 70, 75, 83, 92]],
    [[0, 36, 37, 64, 93, 115], [0, 45, 52, 83, 106, 118],
     [0, 67, 71, 77, 101, 117], [0, 68, 82, 85, 87, 100]],
    [[0, 36, 38, 48, 75, 95], [0, 52, 68, 81, 82, 86],
     [0, 53, 62, 70, 77, 103], [0, 55, 61, 80, 83, 115]],
    [[0, 47, 48, 67, 91, 123], [0, 49, 66, 74, 111, 120],
     [0, 57, 61, 68, 90, 95], [0, 73, 85, 87, 103, 113]] ]

lemma ex2BaseLists_def :
    ex2BaseLists =
      [ [[0, 26, 38, 56, 81, 103], [0, 40, 48, 68, 99, 102],
         [0, 41, 57, 93, 94, 107], [0, 80, 82, 87, 91, 97]],
        [[0, 28, 46, 68, 85, 101], [0, 45, 52, 65, 95, 99],
         [0, 49, 59, 64, 78, 115], [0, 82, 88, 90, 91, 114]],
        [[0, 30, 50, 69, 95, 123], [0, 34, 59, 77, 82, 94],
         [0, 64, 68, 79, 119, 120], [0, 80, 88, 90, 104, 117]],
        [[0, 35, 36, 64, 89, 103], [0, 44, 60, 70, 77, 92],
         [0, 55, 57, 61, 102, 107], [0, 75, 83, 86, 95, 113]],
        [[0, 36, 37, 47, 77, 108], [0, 38, 52, 64, 91, 97],
         [0, 46, 50, 66, 69, 94], [0, 68, 70, 75, 83, 92]],
        [[0, 36, 37, 64, 93, 115], [0, 45, 52, 83, 106, 118],
         [0, 67, 71, 77, 101, 117], [0, 68, 82, 85, 87, 100]],
        [[0, 36, 38, 48, 75, 95], [0, 52, 68, 81, 82, 86],
         [0, 53, 62, 70, 77, 103], [0, 55, 61, 80, 83, 115]],
        [[0, 47, 48, 67, 91, 123], [0, 49, 66, 74, 111, 120],
         [0, 57, 61, 68, 90, 95], [0, 73, 85, 87, 103, 113]] ] := rfl

/-- The `8 × 8 = 64` mirrored `(126, 6, 6, 1)` block lists obtained from `ex2BaseLists` by
keeping block `0` unmirrored and mirroring blocks `1, 2, 3` according to bits `0, 1, 2` of
`mask.1` (`main.tex` lines 49–58). -/
@[expose]
def ex2MirrorLists (idx : Fin 8) (mask : Fin 8) : List (List ℕ) :=
  mirrorNatFamily 126 (2 * mask.1) (ex2BaseLists.getD idx.1 [])

lemma ex2MirrorLists_def (idx : Fin 8) (mask : Fin 8) :
    ex2MirrorLists idx mask = mirrorNatFamily 126 (2 * mask.1) (ex2BaseLists.getD idx.1 []) := rfl

@[simp, grind =]
lemma ex2MirrorLists_zero (idx : Fin 8) :
    ex2MirrorLists idx 0 = ex2BaseLists.getD idx.1 [] := by
  simp [ex2MirrorLists_def]

/-- The 8 base `(126, 6, 6, 1)` relative difference families in `ZMod 126` (`main.tex`
lines 51–58). -/
@[expose]
def ex2Base (idx : Fin 8) : Fin 4 → Finset (ZMod 126) :=
  listFamilyToZMod 126 4 (ex2BaseLists.getD idx.1 [])

lemma ex2Base_def (idx : Fin 8) :
    ex2Base idx = listFamilyToZMod 126 4 (ex2BaseLists.getD idx.1 []) := rfl

/-- The `8 × 8 = 64` `(126, 6, 6, 1)` relative difference families in `ZMod 126` generated by
mirroring each base family of `ex2Base` (`main.tex` lines 49–58). -/
@[expose]
def ex2Mirroring (idx : Fin 8) (mask : Fin 8) : Fin 4 → Finset (ZMod 126) :=
  listFamilyToZMod 126 4 (ex2MirrorLists idx mask)

lemma ex2Mirroring_def (idx : Fin 8) (mask : Fin 8) :
    ex2Mirroring idx mask = listFamilyToZMod 126 4 (ex2MirrorLists idx mask) := rfl

/-- The omitted short-orbit subgroup block `{0, 21, 42, 63, 84, 105}` of order `6` in `ZMod 126`
(`main.tex` line 49). -/
@[expose]
def ex2ShortBlock : Finset (ZMod 126) :=
  zmodOrderFinset 126 6

lemma ex2ShortBlock_def : ex2ShortBlock = zmodOrderFinset 126 6 := rfl

/-- `ex2ShortBlock` equals `{0, 21, 42, 63, 84, 105}` in `ZMod 126`. -/
theorem ex2ShortBlock_eq : ex2ShortBlock = {0, 21, 42, 63, 84, 105} := by
  rw [ex2ShortBlock_def, zmodOrderFinset_def]
  decide

/-- `ex2ShortBlock` has cardinality `6`. -/
@[simp]
theorem card_ex2ShortBlock : #ex2ShortBlock = 6 := by
  rw [ex2ShortBlock_def]
  exact card_zmodOrderFinset (by decide) (by decide) (by decide)

/-- The literal subset `{0, 6, 12, ..., 120}` in `ZMod 126` produced by the Section 2 prose
formula `(0, k, 2k, ..., v - k)` at `v = 126, k = 6` (`main.tex` line 28), which has cardinality
`21` rather than `6`. -/
@[expose]
def ex2WrongShortBlock : Finset (ZMod 126) :=
  (Finset.range 21).image fun j ↦ ((j * 6 : ℕ) : ZMod 126)

lemma ex2WrongShortBlock_def :
    ex2WrongShortBlock = (Finset.range 21).image fun j ↦ ((j * 6 : ℕ) : ZMod 126) := rfl

/-- `ex2WrongShortBlock` has cardinality `21` (rather than `k = 6`). -/
@[simp]
theorem card_ex2WrongShortBlock : #ex2WrongShortBlock = 21 := by
  rw [ex2WrongShortBlock_def]
  decide

/-- Each base family `ex2Base idx` coincides with the unmirrored (`mask = 0`) member of
`ex2Mirroring`. -/
@[simp]
theorem ex2Base_eq_mirroring_zero (idx : Fin 8) : ex2Base idx = ex2Mirroring idx 0 := by
  rw [ex2Mirroring_def, ex2MirrorLists_zero, ex2Base_def]

/-- Well-formedness of all 8 base families in `ex2BaseLists`. -/
theorem ex2BaseLists_wf :
    ex2BaseLists.length = 8 ∧
      ∀ F ∈ ex2BaseLists, F.length = 4 ∧
        ∀ B ∈ F, (B.head? = some 0 ∧ 2 ≤ B.length) ∧
          B.length = 6 ∧ B.Nodup ∧ ∀ x ∈ B, x < 126 := by
  decide

/-- Every mirrored `(126, 6, 6, 1)` family `ex2MirrorLists idx mask` consists of 4
duplicate-free blocks of length 6 with entries `< 126`. -/
theorem ex2MirrorLists_wf :
    ∀ (idx : Fin 8) (mask : Fin 8),
      (ex2MirrorLists idx mask).length = 4 ∧
        ∀ B ∈ ex2MirrorLists idx mask, B.length = 6 ∧ B.Nodup ∧ ∀ x ∈ B, x < 126 := by
  intro idx mask
  have hbase := ex2BaseLists_wf
  have hi : idx.1 < ex2BaseLists.length := by rw [hbase.1]; exact idx.2
  have hget : ex2BaseLists.getD idx.1 [] = ex2BaseLists[idx.1] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hF := hbase.2 ex2BaseLists[idx.1] (List.getElem_mem hi)
  rw [ex2MirrorLists_def, hget]
  exact ⟨(mirrorNatFamily_length _ _ _).trans hF.1,
    mirrorNatFamily_wf (fun B hB ↦ (hF.2 B hB).1) (fun B hB ↦ (hF.2 B hB).2)⟩

end Example2Families

section Example3Families

/-- The 4 `(169, 7, 1)` difference families of 4 blocks of size 7 from Section 3 (`main.tex`
lines 63–66). -/
@[expose]
def ex3Lists : List (List (List ℕ)) :=
  [ [[0, 1, 3, 11, 48, 65, 83], [0, 4, 13, 29, 43, 81, 141],
     [0, 5, 12, 36, 56, 78, 111], [0, 6, 21, 40, 67, 90, 116]],
    [[0, 1, 3, 11, 48, 65, 83], [0, 4, 13, 29, 43, 81, 141],
     [0, 5, 12, 36, 56, 78, 111], [0, 6, 59, 85, 108, 135, 154]],
    [[0, 1, 3, 11, 48, 65, 83], [0, 4, 13, 29, 43, 81, 141],
     [0, 5, 63, 96, 118, 138, 162], [0, 6, 21, 40, 67, 90, 116]],
    [[0, 1, 3, 11, 48, 65, 83], [0, 4, 32, 92, 130, 144, 160],
     [0, 5, 63, 96, 118, 138, 162], [0, 6, 21, 40, 67, 90, 116]] ]

lemma ex3Lists_def :
    ex3Lists =
      [ [[0, 1, 3, 11, 48, 65, 83], [0, 4, 13, 29, 43, 81, 141],
         [0, 5, 12, 36, 56, 78, 111], [0, 6, 21, 40, 67, 90, 116]],
        [[0, 1, 3, 11, 48, 65, 83], [0, 4, 13, 29, 43, 81, 141],
         [0, 5, 12, 36, 56, 78, 111], [0, 6, 59, 85, 108, 135, 154]],
        [[0, 1, 3, 11, 48, 65, 83], [0, 4, 13, 29, 43, 81, 141],
         [0, 5, 63, 96, 118, 138, 162], [0, 6, 21, 40, 67, 90, 116]],
        [[0, 1, 3, 11, 48, 65, 83], [0, 4, 32, 92, 130, 144, 160],
         [0, 5, 63, 96, 118, 138, 162], [0, 6, 21, 40, 67, 90, 116]] ] := rfl

/-- The 4 `(169, 7, 1)` difference families in `ZMod 169` (`main.tex` lines 63–66). -/
@[expose]
def ex3Family (idx : Fin 4) : Fin 4 → Finset (ZMod 169) :=
  listFamilyToZMod 169 4 (ex3Lists.getD idx.1 [])

lemma ex3Family_def (idx : Fin 4) :
    ex3Family idx = listFamilyToZMod 169 4 (ex3Lists.getD idx.1 []) := rfl

/-- Well-formedness of all 4 families in `ex3Lists`. -/
theorem ex3Lists_wf :
    ex3Lists.length = 4 ∧
      ∀ F ∈ ex3Lists, F.length = 4 ∧ ∀ B ∈ F, B.length = 7 ∧ B.Nodup ∧ ∀ x ∈ B, x < 169 := by
  decide

/-- Indexed well-formedness of `ex3Lists.getD idx.1 []` for each `idx : Fin 4`. -/
theorem ex3Lists_getD_wf (idx : Fin 4) :
    (ex3Lists.getD idx.1 []).length = 4 ∧
      ∀ B ∈ ex3Lists.getD idx.1 [], B.length = 7 ∧ B.Nodup ∧ ∀ x ∈ B, x < 169 := by
  fin_cases idx <;> decide

/-- All 4 `(169, 7, 1)` families in `ex3Family` arise from the first base family
`ex3Lists.getD 0 []` via `mirrorNatFamily` with masks `0, 8, 4, 6` (`main.tex`
line 62). -/
theorem ex3Family_eq_mirrorNatFamily :
    ex3Family 0 = listFamilyToZMod 169 4 (mirrorNatFamily 169 0 (ex3Lists.getD 0 [])) ∧
    ex3Family 1 = listFamilyToZMod 169 4 (mirrorNatFamily 169 8 (ex3Lists.getD 0 [])) ∧
    ex3Family 2 = listFamilyToZMod 169 4 (mirrorNatFamily 169 4 (ex3Lists.getD 0 [])) ∧
    ex3Family 3 = listFamilyToZMod 169 4 (mirrorNatFamily 169 6 (ex3Lists.getD 0 [])) := by
  refine ⟨by simp [ex3Family_def], ?_, ?_, ?_⟩
  · exact funext fun i ↦ by fin_cases i <;> decide
  · exact funext fun i ↦ by fin_cases i <;> decide
  · exact funext fun i ↦ by fin_cases i <;> decide

end Example3Families

section SearchTreeHelpers

/-- Binary search tree over natural numbers for fast kernel-reducible membership checks. -/
@[expose]
def NatTree : Type := BinaryTree ℕ

/-- Empty `NatTree` leaf. -/
abbrev NatTree.N : NatTree := BinaryTree.nil

/-- Binary node of `NatTree`. -/
abbrev NatTree.B (v : ℕ) (l r : NatTree) : NatTree := BinaryTree.node v l r

/-- Kernel-reducible binary search tree membership test for `NatTree`. -/
@[expose]
def NatTree.mem (x : ℕ) : NatTree → Bool
  | BinaryTree.nil => false
  | BinaryTree.node v l r =>
    if x == v then true else if x < v then NatTree.mem x l else NatTree.mem x r

end SearchTreeHelpers

end Papers.arxiv_2401_08274
