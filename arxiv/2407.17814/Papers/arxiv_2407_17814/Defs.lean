module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masaru Kikuchi, Shunsuke Inenaga,
   "All-Pairs Suffix-Prefix on Fully Dynamic Set of Strings", arXiv:2407.17814,
   https://arxiv.org/abs/2407.17814. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.AhoCorasick.Basic
public import CslibFrontier.DataStructure.StateTransition
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.List.Infix
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Range

/-!
# Preliminaries for All-Pairs Suffix-Prefix on Dynamic Sets of Strings

Core mathematical definitions and combinatorial foundations for
Masaru Kikuchi and Shunsuke Inenaga,
*All-Pairs Suffix-Prefix on Fully Dynamic Set of Strings* (`arXiv:2407.17814`,
Sections 2 and 3.1–3.2, `main.tex`).

## Main definitions

* `totalLen`: total length `‖𝒮‖ = ∑_{S ∈ 𝒮} |S|` of a list of strings (`main.tex:269`).
* `lspo`: longest suffix-prefix overlap of two strings (`main.tex:283–286`), reusing
  `Cslib.Algorithms.Lean.AhoCorasick.longestNodeSuffix`.
* `staticAPSP`, `staticAPSPLengthBounded`, `forwardSet`, `backwardSet`,
  `forwardSetBounded`, `backwardSetBounded`: Problems 1–4 (`main.tex:291–341`).
* `ActiveSet`, `dynamicAPSPSpec`, `fullyDynamicAPSPSpec`: indexed dynamic string collections
  (`ind(𝒮)`) and `Cslib.DataStructure.StateTransitionSpec` specifications for Problems 3–6
  (`main.tex:318–373`).
* `trieNodes`, `IsTrieBranching`, `IsComTrieNode`, `comTrieNodes`, `des`: trie `Trie(𝒮)`,
  compacted trie `ComTrie(𝒮)`, and shallowest compact-trie descendant `des(v)`
  (`main.tex:380–417`).
* `flinkChain`: failure-link chain to the root via `Cslib.Algorithms.Lean.AhoCorasick.failure`
  (`main.tex:432–446`).

## Main results

* `lspo_reverse`, `length_lspo_reverse`: suffix-prefix reversal duality (`main.tex:841–844`).
* `staticAPSP_eq_biUnion_forward_backward`, `staticAPSPLengthBounded_eq_biUnion`:
  dynamic-to-static union identities (`main.tex:327, 340`).
* `card_trieNodes_le`: `|Trie(𝒮)| ≤ ‖𝒮‖ + 1` (`main.tex:443`).
* `card_comTrieNodes_le`: `|ComTrie(𝒮)| ≤ 2 |𝒮| + 1` (and `≤ 2 |𝒮|` for nonempty `𝒮`;
  `main.tex:417`).
* `des_prefix_of_comTrie`, `prefix_mem_iff_des_prefix`, `des_eq_of_prefix_of_length_lt`:
  universal subtree characterization and monotonicity of `des`.
* `mem_flinkChain_iff`, `pairwise_length_gt_flinkChain`, `length_flinkChain_le`:
  exact decreasing-length enumeration of `Suffix(v) ∩ Prefix(𝒮)` in at most `|v| + 1` steps.
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.Algorithms.Lean.AhoCorasick
open Cslib.DataStructure

/-! ## Section 2.1: Strings and Longest Suffix-Prefix Overlap -/

section Strings

variable {α : Type*}

/-- Total length `‖𝒮‖ = ∑_{S ∈ 𝒮} |S|` of a collection of strings (`main.tex:269`). -/
def totalLen (S : List (List α)) : ℕ :=
  (S.map List.length).sum

@[simp]
theorem totalLen_nil : totalLen ([] : List (List α)) = 0 := by
  simp [totalLen]

@[simp]
theorem totalLen_cons (s : List α) (S : List (List α)) :
    totalLen (s :: S) = s.length + totalLen S := by
  simp [totalLen]

theorem totalLen_append (S₁ S₂ : List (List α)) :
    totalLen (S₁ ++ S₂) = totalLen S₁ + totalLen S₂ := by
  simp [totalLen]

theorem sum_fin_length_eq_totalLen (S : List (List α)) :
    ∑ i : Fin S.length, S[i].length = totalLen S := by
  induction S with
  | nil => simp
  | cons s S _ => simp [Fin.sum_univ_succ, totalLen]

/-- A valid static set of `k` distinct non-empty strings (`main.tex:280–281`). -/
@[expose] def IsValidStringSet (S : List (List α)) : Prop :=
  S.Nodup ∧ ∀ s ∈ S, s ≠ []

theorem length_le_totalLen_of_mem {S : List (List α)} {s : List α} (hs : s ∈ S) :
    s.length ≤ totalLen S := by
  induction S with
  | nil => simp at hs
  | cons a L ih =>
    rcases List.mem_cons.mp hs with rfl | hsL
    · simp [totalLen_cons]
    · have := ih hsL; simp [totalLen_cons]; omega

theorem length_le_totalLen_of_nonempty {S : List (List α)} (h : ∀ s ∈ S, s ≠ []) :
    S.length ≤ totalLen S := by
  induction S with
  | nil => simp
  | cons s S ih =>
    have hs : 1 ≤ s.length := List.length_pos_iff.mpr (h s List.mem_cons_self)
    have hS := ih fun t ht => h t (List.mem_cons_of_mem s ht)
    simp only [List.length_cons, totalLen_cons]
    omega

private theorem isNode_singleton_iff (t u : List α) : IsNode [t] u ↔ u <+: t := by
  simp only [IsNode, List.mem_singleton, exists_eq_left]
  exact ⟨fun h => h.elim (fun hu => hu ▸ List.nil_prefix) id, Or.inr⟩

variable [DecidableEq α]

/-- The longest suffix-prefix overlap `lspo(s, t)`: the longest string in `Suffix(s) ∩ Prefix(t)`
(`main.tex:283–286`). Defined directly via `Cslib.Algorithms.Lean.AhoCorasick.longestNodeSuffix`. -/
def lspo (s t : List α) : List α :=
  longestNodeSuffix [t] s

/-- `lspo s t` is a suffix of `s`. -/
theorem lspo_suffix (s t : List α) : lspo s t <:+ s :=
  longestNodeSuffix_suffix [t] s

/-- `lspo s t` is a prefix of `t`. -/
theorem lspo_prefix (s t : List α) : lspo s t <+: t :=
  (isNode_singleton_iff t _).mp (isNode_longestNodeSuffix [t] s)

/-- Any string that is both a suffix of `s` and a prefix of `t` has length at most `|lspo s t|`. -/
theorem length_le_lspo {w s t : List α} (hs : w <:+ s) (ht : w <+: t) :
    w.length ≤ (lspo s t).length :=
  length_le_longestNodeSuffix ((isNode_singleton_iff t w).mpr ht) hs

/-- Uniqueness characterization of `lspo s t`. -/
theorem eq_lspo {w s t : List α} (hs : w <:+ s) (ht : w <+: t)
    (hmax : ∀ u, u <:+ s → u <+: t → u.length ≤ w.length) :
    w = lspo s t :=
  eq_longestNodeSuffix hs ((isNode_singleton_iff t w).mpr ht) fun x hx hxn =>
    hmax x hx ((isNode_singleton_iff t x).mp hxn)

@[simp]
theorem lspo_nil_left (t : List α) : lspo [] t = [] :=
  longestNodeSuffix_nil [t]

@[simp]
theorem lspo_nil_right (s : List α) : lspo s [] = [] := by
  have hp := lspo_prefix s []
  exact List.prefix_nil.mp hp

@[simp]
theorem lspo_self (s : List α) : lspo s s = s :=
  (eq_lspo List.suffix_rfl List.prefix_rfl fun _ hu _ => hu.length_le).symm

/-- Reversal duality (`main.tex:841–844`):
`lspo(s, t) = (lspo(t^R, s^R))^R`, swapping the roles of suffixes and prefixes. -/
theorem lspo_reverse (s t : List α) :
    lspo s t = (lspo t.reverse s.reverse).reverse := by
  refine (eq_lspo ?_ ?_ ?_).symm
  · exact List.reverse_prefix.mp (by simpa using lspo_prefix t.reverse s.reverse)
  · exact List.reverse_suffix.mp (by simpa using lspo_suffix t.reverse s.reverse)
  · intro u hus hut
    rw [List.length_reverse]
    have h1 : u.reverse <:+ t.reverse := List.reverse_suffix.mpr (by simpa using hut)
    have h2 : u.reverse <+: s.reverse := List.reverse_prefix.mpr (by simpa using hus)
    simpa [List.length_reverse] using length_le_lspo h1 h2

/-- Length symmetry under string reversal (`main.tex:841–844`). -/
theorem length_lspo_reverse (s t : List α) :
    (lspo s t).length = (lspo t.reverse s.reverse).length := by
  rw [lspo_reverse, List.length_reverse]

/-- Length of `lspo s t` is bounded by `min |s| |t|`. -/
theorem length_lspo_le_left (s t : List α) : (lspo s t).length ≤ s.length :=
  (lspo_suffix s t).length_le

/-- Length of `lspo s t` is bounded by `|t|`. -/
theorem length_lspo_le_right (s t : List α) : (lspo s t).length ≤ t.length :=
  (lspo_prefix s t).length_le

end Strings

/-! ## Section 2.2: Static and Dynamic APSP Specifications (Problems 1–6) -/

section APSPSpecs

variable {α : Type*}

/-- Helper retrieving the `i`-th string from `S` (defaulting to `[]` out of bounds). -/
def strAt (S : List (List α)) (i : ℕ) : List α :=
  S.getD i []

theorem strAt_eq_getElem {S : List (List α)} {i : ℕ} (hi : i < S.length) :
    strAt S i = S[i] := by
  simp [strAt, hi]

variable [DecidableEq α]

/-- Problem 1 (`prob:static`, `main.tex:291–297`):
the set `ℒ_𝒮 = {(i, j, |lspo(S_i, S_j)|) | 0 ≤ i, j < |𝒮|}` encoding all pairs of
longest suffix-prefix overlaps (0-indexed). -/
def staticAPSP (S : List (List α)) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range S.length) ×ˢ (Finset.range S.length)).image
    fun p => (p.1, p.2, (lspo (strAt S p.1) (strAt S p.2)).length)

/-- Problem 2 (`prob:static_length`, `main.tex:302–309`):
the length-bounded output `ℒ_𝒮^{≥ ℓ} = {(i, j, |lspo(S_i, S_j)|) ∈ ℒ_𝒮 | |lspo(S_i, S_j)| ≥ ℓ}`. -/
def staticAPSPLengthBounded (S : List (List α)) (ℓ : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (staticAPSP S).filter fun e => ℓ ≤ e.2.2

theorem mem_staticAPSP_iff {S : List (List α)} {i j len : ℕ} :
    (i, j, len) ∈ staticAPSP S ↔
      i < S.length ∧ j < S.length ∧ len = (lspo (strAt S i) (strAt S j)).length := by
  simp only [staticAPSP, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl, rfl, rfl⟩
    exact ⟨ha, hb, rfl⟩
  · rintro ⟨hi, hj, rfl⟩
    exact ⟨i, j, ⟨hi, hj⟩, rfl, rfl, rfl⟩

theorem mem_staticAPSPLengthBounded_iff {S : List (List α)} {ℓ i j len : ℕ} :
    (i, j, len) ∈ staticAPSPLengthBounded S ℓ ↔
      i < S.length ∧ j < S.length ∧ len = (lspo (strAt S i) (strAt S j)).length ∧ ℓ ≤ len := by
  simp only [staticAPSPLengthBounded, Finset.mem_filter, mem_staticAPSP_iff]
  tauto

@[simp]
theorem staticAPSPLengthBounded_zero (S : List (List α)) :
    staticAPSPLengthBounded S 0 = staticAPSP S := by
  ext ⟨i, j, len⟩
  simp [mem_staticAPSPLengthBounded_iff, mem_staticAPSP_iff]

theorem card_staticAPSP (S : List (List α)) :
    (staticAPSP S).card = S.length * S.length := by
  rw [staticAPSP, Finset.card_image_of_injOn]
  · simp [Finset.card_product]
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1

/-- Forward overlap set `ℱ_i = {(i, j, |lspo(S_i, S_j)|) | 0 ≤ j ≤ i}` upon inserting `S_i`
into `{S_0, …, S_{i-1}}` (Problem 3, `main.tex:323`). -/
def forwardSet (S : List (List α)) (i : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (i + 1)).image fun j => (i, j, (lspo (strAt S i) (strAt S j)).length)

/-- Backward overlap set `ℬ_i = {(j, i, |lspo(S_j, S_i)|) | 0 ≤ j ≤ i}` upon inserting `S_i`
into `{S_0, …, S_{i-1}}` (Problem 3, `main.tex:324`). -/
def backwardSet (S : List (List α)) (i : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (i + 1)).image fun j => (j, i, (lspo (strAt S j) (strAt S i)).length)

/-- Length-bounded forward overlap set `ℱ_i^{≥ ℓ}` (Problem 4, `main.tex:336`). -/
def forwardSetBounded (S : List (List α)) (i ℓ : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (forwardSet S i).filter fun e => ℓ ≤ e.2.2

/-- Length-bounded backward overlap set `ℬ_i^{≥ ℓ}` (Problem 4, `main.tex:337`). -/
def backwardSetBounded (S : List (List α)) (i ℓ : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (backwardSet S i).filter fun e => ℓ ≤ e.2.2

/-- Remark after Problem 3 (`main.tex:327`):
`ℒ_𝒮 = ⋃_{i=0}^{k-1} (ℱ_i ∪ ℬ_i)`. -/
theorem staticAPSP_eq_biUnion_forward_backward (S : List (List α)) :
    staticAPSP S = (Finset.range S.length).biUnion fun i => forwardSet S i ∪ backwardSet S i := by
  ext ⟨a, b, len⟩
  simp only [mem_staticAPSP_iff, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union,
    forwardSet, backwardSet, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hb, rfl⟩
    by_cases hab : b ≤ a
    · exact ⟨a, ha, Or.inl ⟨b, by omega, rfl, rfl, rfl⟩⟩
    · exact ⟨b, hb, Or.inr ⟨a, by omega, rfl, rfl, rfl⟩⟩
  · rintro ⟨i, hi, ⟨j, hj, rfl, rfl, rfl⟩ | ⟨j, hj, rfl, rfl, rfl⟩⟩
    · exact ⟨hi, by omega, rfl⟩
    · exact ⟨by omega, hi, rfl⟩

/-- Remark after Problem 4 (`main.tex:340`):
`ℒ_𝒮^{≥ ℓ} = ⋃_{i=0}^{k-1} (ℱ_i^{≥ ℓ} ∪ ℬ_i^{≥ ℓ})`. -/
theorem staticAPSPLengthBounded_eq_biUnion (S : List (List α)) (ℓ : ℕ) :
    staticAPSPLengthBounded S ℓ =
      (Finset.range S.length).biUnion fun i =>
        forwardSetBounded S i ℓ ∪ backwardSetBounded S i ℓ := by
  ext e
  simp only [staticAPSPLengthBounded, forwardSetBounded, backwardSetBounded,
    staticAPSP_eq_biUnion_forward_backward, Finset.mem_filter, Finset.mem_biUnion,
    Finset.mem_union]
  constructor
  · rintro ⟨⟨i, hi, h⟩, hℓ⟩
    exact ⟨i, hi, h.imp (fun hf => ⟨hf, hℓ⟩) (fun hb => ⟨hb, hℓ⟩)⟩
  · rintro ⟨i, hi, ⟨hf, hℓ⟩ | ⟨hb, hℓ⟩⟩
    · exact ⟨⟨i, hi, Or.inl hf⟩, hℓ⟩
    · exact ⟨⟨i, hi, Or.inr hb⟩, hℓ⟩

end APSPSpecs

/-! ## Dynamic and Fully Dynamic Indexed String Sets and State-Transition Specs -/

section DynamicSpecs

/-- An active indexed set of distinct non-empty strings (`main.tex:347–358`), where `ids` is
`ind(𝒮)` and `strOf i` is `S_i` for `i ∈ ids` (and `[]` outside `ids`). -/
@[ext]
structure ActiveSet (α : Type*) where
  /-- The set `ind(𝒮)` of active string identifiers. -/
  ids : Finset ℕ
  /-- Mapping from identifier `i` to string `S_i` (`[]` for inactive identifiers). -/
  strOf : ℕ → List α
  /-- Every active string is non-empty (`S_i ∈ Σ^+`). -/
  nonempty : ∀ i ∈ ids, strOf i ≠ []
  /-- Active strings are pairwise distinct (`𝒮` is a set of strings). -/
  injOn : Set.InjOn strOf ids
  /-- Canonical value `[]` outside `ids`. -/
  outside : ∀ i, i ∉ ids → strOf i = []

namespace ActiveSet

variable {α : Type*}

/-- The empty active set `∅`. -/
@[expose] def empty : ActiveSet α where
  ids := ∅
  strOf _ := []
  nonempty _ h := absurd h (Finset.notMem_empty _)
  injOn _ h := absurd h (Finset.notMem_empty _)
  outside _ _ := rfl

@[simp]
theorem empty_ids : (empty (α := α)).ids = ∅ := rfl

@[simp]
theorem empty_strOf (j : ℕ) : (empty (α := α)).strOf j = [] := rfl

/-- Total length `‖𝒮‖ = ∑_{h ∈ ind(𝒮)} |S_h|`. -/
@[expose] def totalLen (S : ActiveSet α) : ℕ :=
  ∑ h ∈ S.ids, (S.strOf h).length

theorem totalLen_eq_sum (S : ActiveSet α) :
    S.totalLen = ∑ h ∈ S.ids, (S.strOf h).length := rfl

@[simp]
theorem empty_totalLen : (empty (α := α)).totalLen = 0 := by
  simp [totalLen, empty]

/-- Number of active strings `k = |𝒮| = |ind(𝒮)|`. -/
@[expose] def card (S : ActiveSet α) : ℕ :=
  S.ids.card

theorem card_eq_ids_card (S : ActiveSet α) : S.card = S.ids.card := rfl

@[simp]
theorem empty_card : (empty (α := α)).card = 0 := by
  simp [card, empty]

theorem card_le_totalLen (S : ActiveSet α) : S.card ≤ S.totalLen := by
  calc
    S.card = ∑ _h ∈ S.ids, 1 := by simp [card]
    _ ≤ ∑ h ∈ S.ids, (S.strOf h).length := by
      refine Finset.sum_le_sum fun h hh => ?_
      exact List.length_pos_iff.mpr (S.nonempty h hh)

/-- The set of active strings `{S_h | h ∈ ind(𝒮)}`. -/
@[expose] def strings [DecidableEq α] (S : ActiveSet α) : Finset (List α) :=
  S.ids.image S.strOf

/-- Reversed active set `𝒮^R = {S_h^R | h ∈ ind(𝒮)}` preserving string identifiers. -/
@[expose] def reverse (S : ActiveSet α) : ActiveSet α where
  ids := S.ids
  strOf h := (S.strOf h).reverse
  nonempty h hh := by
    intro heq
    exact S.nonempty h hh (List.reverse_eq_nil_iff.mp heq)
  injOn h₁ hh₁ h₂ hh₂ heq := S.injOn hh₁ hh₂ (List.reverse_injective heq)
  outside h hh := by simp [S.outside h hh]

@[simp]
theorem reverse_ids (S : ActiveSet α) : S.reverse.ids = S.ids := by
  simp [reverse]

@[simp]
theorem reverse_strOf (S : ActiveSet α) (h : ℕ) : S.reverse.strOf h = (S.strOf h).reverse := by
  simp [reverse]

@[simp]
theorem reverse_totalLen (S : ActiveSet α) : S.reverse.totalLen = S.totalLen := by
  simp [totalLen, reverse]

@[simp]
theorem reverse_card (S : ActiveSet α) : S.reverse.card = S.card := by
  simp [card, reverse]

@[simp]
theorem empty_reverse : (empty (α := α)).reverse = empty := by
  ext j <;> simp [empty, reverse]

/-- Precondition for inserting string `s` with identifier `i` into `S`: `s ≠ []`, `i ∉ ind(S)`,
and `s` is not already present in `S`. -/
@[expose] def CanInsert (S : ActiveSet α) (i : ℕ) (s : List α) : Prop :=
  s ≠ [] ∧ i ∉ S.ids ∧ ∀ j ∈ S.ids, S.strOf j ≠ s

instance instDecidableCanInsert [DecidableEq α] (S : ActiveSet α) (i : ℕ) (s : List α) :
    Decidable (S.CanInsert i s) :=
  inferInstanceAs (Decidable (s ≠ [] ∧ i ∉ S.ids ∧ ∀ j ∈ S.ids, S.strOf j ≠ s))

/-- Insert string `s` with fresh identifier `i` into `S`. -/
@[expose] def insert (S : ActiveSet α) (i : ℕ) (s : List α) (h : S.CanInsert i s) :
    ActiveSet α where
  ids := Insert.insert i S.ids
  strOf j := if j = i then s else S.strOf j
  nonempty j hj := by
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · simpa using h.1
    · have hne : j ≠ i := fun heq => h.2.1 (heq ▸ hj')
      simpa [hne] using S.nonempty j hj'
  injOn j₁ hj₁ j₂ hj₂ heq := by
    rcases Finset.mem_insert.mp hj₁ with hj1 | hj₁' <;>
    rcases Finset.mem_insert.mp hj₂ with hj2 | hj₂'
    · exact hj1.trans hj2.symm
    · have hne : j₂ ≠ i := fun h' => h.2.1 (h' ▸ hj₂')
      simp only [hj1, ↓reduceIte, hne] at heq
      exact absurd heq.symm (h.2.2 j₂ hj₂')
    · have hne : j₁ ≠ i := fun h' => h.2.1 (h' ▸ hj₁')
      simp only [hj2, ↓reduceIte, hne] at heq
      exact absurd heq (h.2.2 j₁ hj₁')
    · have hne₁ : j₁ ≠ i := fun h' => h.2.1 (h' ▸ hj₁')
      have hne₂ : j₂ ≠ i := fun h' => h.2.1 (h' ▸ hj₂')
      simp only [hne₁, hne₂, ↓reduceIte] at heq
      exact S.injOn hj₁' hj₂' heq
  outside j hj := by
    have hne : j ≠ i := fun h' => hj (h' ▸ Finset.mem_insert_self i S.ids)
    have hnot : j ∉ S.ids := fun h' => hj (Finset.mem_insert_of_mem h')
    simp [hne, S.outside j hnot]

@[simp]
theorem insert_ids (S : ActiveSet α) (i : ℕ) (s : List α) (h : S.CanInsert i s) :
    (S.insert i s h).ids = Insert.insert i S.ids := rfl

theorem insert_strOf (S : ActiveSet α) (i : ℕ) (s : List α) (h : S.CanInsert i s) (j : ℕ) :
    (S.insert i s h).strOf j = if j = i then s else S.strOf j := rfl

@[simp]
theorem insert_strOf_self (S : ActiveSet α) (i : ℕ) (s : List α) (h : S.CanInsert i s) :
    (S.insert i s h).strOf i = s := by
  simp [insert]

@[simp]
theorem insert_strOf_ne (S : ActiveSet α) (i : ℕ) (s : List α) (h : S.CanInsert i s)
    {j : ℕ} (hne : j ≠ i) : (S.insert i s h).strOf j = S.strOf j := by
  simp [insert, hne]

theorem totalLen_insert (S : ActiveSet α) (i : ℕ) (s : List α) (h : S.CanInsert i s) :
    (S.insert i s h).totalLen = S.totalLen + s.length := by
  simp only [totalLen, insert, Finset.sum_insert h.2.1, ↓reduceIte]
  rw [Nat.add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : j ≠ i := fun h' => h.2.1 (h' ▸ hj)
  simp [hne]

theorem card_insert (S : ActiveSet α) (i : ℕ) (s : List α) (h : S.CanInsert i s) :
    (S.insert i s h).card = S.card + 1 := by
  simp [card, insert, Finset.card_insert_of_notMem h.2.1]

/-- Erase identifier `i` from `S`. -/
@[expose] def erase (S : ActiveSet α) (i : ℕ) : ActiveSet α where
  ids := S.ids.erase i
  strOf j := if j = i then [] else S.strOf j
  nonempty j hj := by
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    simpa [hne] using S.nonempty j (Finset.mem_erase.mp hj).2
  injOn j₁ hj₁ j₂ hj₂ heq := by
    have h1 := Finset.mem_erase.mp hj₁
    have h2 := Finset.mem_erase.mp hj₂
    simp only [h1.1, h2.1, ↓reduceIte] at heq
    exact S.injOn h1.2 h2.2 heq
  outside j hj := by
    by_cases hji : j = i
    · simp [hji]
    · have hnot : j ∉ S.ids := fun h' => hj (Finset.mem_erase.mpr ⟨hji, h'⟩)
      simp [hji, S.outside j hnot]

@[simp]
theorem erase_ids (S : ActiveSet α) (i : ℕ) : (S.erase i).ids = S.ids.erase i := rfl

theorem erase_strOf (S : ActiveSet α) (i j : ℕ) :
    (S.erase i).strOf j = if j = i then [] else S.strOf j := rfl

@[simp]
theorem erase_strOf_self (S : ActiveSet α) (i : ℕ) : (S.erase i).strOf i = [] := by
  simp [erase]

@[simp]
theorem erase_strOf_ne (S : ActiveSet α) (i : ℕ) {j : ℕ} (hne : j ≠ i) :
    (S.erase i).strOf j = S.strOf j := by
  simp [erase, hne]

theorem totalLen_erase (S : ActiveSet α) {i : ℕ} (hi : i ∈ S.ids) :
    (S.erase i).totalLen + (S.strOf i).length = S.totalLen := by
  have hsum : (S.erase i).totalLen = ∑ j ∈ S.ids.erase i, (S.strOf j).length := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [erase, (Finset.mem_erase.mp hj).1]
  rw [hsum, totalLen, Finset.sum_erase_add _ _ hi]

theorem card_erase (S : ActiveSet α) {i : ℕ} (hi : i ∈ S.ids) :
    (S.erase i).card + 1 = S.card := by
  simp only [card, erase, Finset.card_erase_of_mem hi]
  have hpos : 0 < S.ids.card := Finset.card_pos.mpr ⟨i, hi⟩
  omega

theorem reverse_erase (S : ActiveSet α) (i : ℕ) :
    S.reverse.erase i = (S.erase i).reverse := by
  ext j
  · simp [erase, reverse]
  · simp only [erase_strOf, reverse_strOf]
    split_ifs <;> rfl

theorem reverse_insert (S : ActiveSet α) (i : ℕ) (s : List α)
    (h : S.CanInsert i s) (hr : S.reverse.CanInsert i s.reverse) :
    S.reverse.insert i s.reverse hr = (S.insert i s h).reverse := by
  ext j
  · simp [insert, reverse]
  · simp only [insert_strOf, reverse_strOf]
    split_ifs <;> rfl

variable [DecidableEq α]

/-- Forward overlaps `ℱ_i = {(i, j, |lspo(S_i, S_j)|) | j ∈ ind(𝒮)}` for active `i`
(`main.tex:351`). -/
@[expose] def forwardOverlaps (S : ActiveSet α) (i : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  S.ids.image fun j => (i, j, (lspo (S.strOf i) (S.strOf j)).length)

/-- Backward overlaps `ℬ_i = {(j, i, |lspo(S_j, S_i)|) | j ∈ ind(𝒮)}` for active `i`
(`main.tex:352`). -/
@[expose] def backwardOverlaps (S : ActiveSet α) (i : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  S.ids.image fun j => (j, i, (lspo (S.strOf j) (S.strOf i)).length)

/-- Full overlap set `ℒ_𝒮 = {(i, j, |lspo(S_i, S_j)|) | i, j ∈ ind(𝒮)}` (`main.tex:354`). -/
@[expose] def allOverlaps (S : ActiveSet α) : Finset (ℕ × ℕ × ℕ) :=
  (S.ids ×ˢ S.ids).image fun p => (p.1, p.2, (lspo (S.strOf p.1) (S.strOf p.2)).length)

/-- Length-bounded forward overlaps `ℱ_i^{≥ ℓ}` (`main.tex:366`). -/
@[expose] def forwardOverlapsBounded (S : ActiveSet α) (i ℓ : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (S.forwardOverlaps i).filter fun e => ℓ ≤ e.2.2

/-- Length-bounded backward overlaps `ℬ_i^{≥ ℓ}` (`main.tex:367`). -/
@[expose] def backwardOverlapsBounded (S : ActiveSet α) (i ℓ : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (S.backwardOverlaps i).filter fun e => ℓ ≤ e.2.2

/-- Length-bounded full overlap set `ℒ_𝒮^{≥ ℓ}` (`main.tex:369`). -/
@[expose] def allOverlapsBounded (S : ActiveSet α) (ℓ : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (S.allOverlaps).filter fun e => ℓ ≤ e.2.2

theorem forwardOverlaps_eq_image (S : ActiveSet α) (i : ℕ) :
    S.forwardOverlaps i =
      S.ids.image fun j => (i, j, (lspo (S.strOf i) (S.strOf j)).length) := rfl

theorem backwardOverlaps_eq_image (S : ActiveSet α) (i : ℕ) :
    S.backwardOverlaps i =
      S.ids.image fun j => (j, i, (lspo (S.strOf j) (S.strOf i)).length) := rfl

theorem forwardOverlapsBounded_eq_filter (S : ActiveSet α) (i ℓ : ℕ) :
    S.forwardOverlapsBounded i ℓ = (S.forwardOverlaps i).filter fun e => ℓ ≤ e.2.2 := rfl

theorem backwardOverlapsBounded_eq_filter (S : ActiveSet α) (i ℓ : ℕ) :
    S.backwardOverlapsBounded i ℓ = (S.backwardOverlaps i).filter fun e => ℓ ≤ e.2.2 := rfl

theorem mem_forwardOverlapsBounded_iff (S : ActiveSet α) (i ℓ : ℕ) (e : ℕ × ℕ × ℕ) :
    e ∈ S.forwardOverlapsBounded i ℓ ↔
      (∃ j ∈ S.ids, (i, j, (lspo (S.strOf i) (S.strOf j)).length) = e) ∧ ℓ ≤ e.2.2 := by
  simp [forwardOverlapsBounded, forwardOverlaps]

theorem mem_backwardOverlapsBounded_iff (S : ActiveSet α) (i ℓ : ℕ) (e : ℕ × ℕ × ℕ) :
    e ∈ S.backwardOverlapsBounded i ℓ ↔
      (∃ j ∈ S.ids, (j, i, (lspo (S.strOf j) (S.strOf i)).length) = e) ∧ ℓ ≤ e.2.2 := by
  simp [backwardOverlapsBounded, backwardOverlaps]

theorem mem_allOverlapsBounded_iff (S : ActiveSet α) (ℓ : ℕ) (e : ℕ × ℕ × ℕ) :
    e ∈ S.allOverlapsBounded ℓ ↔
      (∃ a ∈ S.ids, ∃ b ∈ S.ids, (a, b, (lspo (S.strOf a) (S.strOf b)).length) = e) ∧
      ℓ ≤ e.2.2 := by
  simp only [allOverlapsBounded, allOverlaps, Finset.mem_filter, Finset.mem_image,
    Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨⟨a, b, ⟨ha, hb⟩, he⟩, hℓ⟩ => ⟨⟨a, ha, b, hb, he⟩, hℓ⟩,
    fun ⟨⟨a, ha, b, hb, he⟩, hℓ⟩ => ⟨⟨a, b, ⟨ha, hb⟩, he⟩, hℓ⟩⟩

@[simp]
theorem empty_allOverlapsBounded (ℓ : ℕ) :
    (empty (α := α)).allOverlapsBounded ℓ = ∅ := by
  ext e; simp [mem_allOverlapsBounded_iff]

/-- Updating `ℒ_𝒮` on insertion adds `ℱ_i ∪ ℬ_i` (`main.tex:354`). -/
theorem allOverlaps_insert (S : ActiveSet α) (i : ℕ) (s : List α) (h : S.CanInsert i s) :
    (S.insert i s h).allOverlaps =
      S.allOverlaps ∪ (S.insert i s h).forwardOverlaps i ∪ (S.insert i s h).backwardOverlaps i := by
  ext ⟨a, b, len⟩
  simp only [allOverlaps, forwardOverlaps, backwardOverlaps, insert, Finset.mem_union,
    Finset.mem_image, Finset.mem_product, Finset.mem_insert, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨x, y, ⟨hx, hy⟩, rfl, rfl, rfl⟩
    rcases hx with rfl | hx'
    · exact Or.inl (Or.inr ⟨y, hy, rfl, rfl, by simp⟩)
    · rcases hy with rfl | hy'
      · exact Or.inr ⟨x, Or.inr hx', rfl, rfl, by simp⟩
      · have hnx : x ≠ i := fun heq => h.2.1 (heq ▸ hx')
        have hny : y ≠ i := fun heq => h.2.1 (heq ▸ hy')
        exact Or.inl (Or.inl ⟨x, y, ⟨hx', hy'⟩, rfl, rfl, by simp [hnx, hny]⟩)
  · rintro ((⟨x, y, ⟨hx', hy'⟩, rfl, rfl, rfl⟩ | ⟨y, hy, rfl, rfl, rfl⟩) | ⟨x, hx, rfl, rfl, rfl⟩)
    · have hnx : x ≠ i := fun heq => h.2.1 (heq ▸ hx')
      have hny : y ≠ i := fun heq => h.2.1 (heq ▸ hy')
      exact ⟨x, y, ⟨Or.inr hx', Or.inr hy'⟩, rfl, rfl, by simp [hnx, hny]⟩
    · exact ⟨i, y, ⟨Or.inl rfl, hy⟩, rfl, rfl, by simp⟩
    · exact ⟨x, i, ⟨hx, Or.inl rfl⟩, rfl, rfl, by simp⟩

/-- Updating `ℒ_𝒮` on deletion removes `ℱ_i ∪ ℬ_i` (`main.tex:357`). -/
theorem allOverlaps_erase (S : ActiveSet α) (i : ℕ) :
    (S.erase i).allOverlaps =
      S.allOverlaps \ (S.forwardOverlaps i ∪ S.backwardOverlaps i) := by
  ext ⟨a, b, len⟩
  simp only [allOverlaps, forwardOverlaps, backwardOverlaps, erase, Finset.mem_sdiff,
    Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_erase, Prod.exists,
    Prod.mk.injEq, not_or, not_exists, not_and]
  constructor
  · rintro ⟨x, y, ⟨⟨hxi, hx⟩, ⟨hyi, hy⟩⟩, rfl, rfl, rfl⟩
    refine ⟨⟨x, y, ⟨hx, hy⟩, rfl, rfl, by simp [hxi, hyi]⟩, ?_, ?_⟩
    · intro j _ h1 _ _; exact hxi h1.symm
    · intro j _ _ h2 _; exact hyi h2.symm
  · rintro ⟨⟨x, y, ⟨hx, hy⟩, rfl, rfl, rfl⟩, hnf, hnb⟩
    have hxi : x ≠ i := fun heq => by subst heq; exact hnf y hy rfl rfl rfl
    have hyi : y ≠ i := fun heq => by subst heq; exact hnb x hx rfl rfl rfl
    exact ⟨x, y, ⟨⟨hxi, hx⟩, ⟨hyi, hy⟩⟩, rfl, rfl, by simp [hxi, hyi]⟩

/-- Reversal symmetry for `ActiveSet`: backward overlaps equal forward overlaps on `S.reverse`. -/
theorem backwardOverlaps_eq_image_reverse (S : ActiveSet α) (i : ℕ) :
    S.backwardOverlaps i =
      (S.reverse.forwardOverlaps i).image fun e => (e.2.1, e.1, e.2.2) := by
  ext ⟨a, b, len⟩
  simp only [backwardOverlaps, forwardOverlaps, reverse, Finset.mem_image, Prod.exists,
    Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl, rfl⟩
    exact ⟨i, j, (lspo (S.strOf i).reverse (S.strOf j).reverse).length,
      ⟨j, hj, rfl, rfl, rfl⟩, rfl, rfl, (length_lspo_reverse _ _).symm⟩
  · rintro ⟨_, j, _, ⟨j', hj', rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    exact ⟨j', hj', rfl, rfl, length_lspo_reverse _ _⟩

/-- Length-bounded reversal symmetry: `ℬ_i^{≥ ℓ}` on `S` equals flipped `ℱ_i^{≥ ℓ}` on
`S.reverse`. -/
theorem backwardOverlapsBounded_eq_image_reverse (S : ActiveSet α) (i ℓ : ℕ) :
    S.backwardOverlapsBounded i ℓ =
      (S.reverse.forwardOverlapsBounded i ℓ).image fun e => (e.2.1, e.1, e.2.2) := by
  ext ⟨a, b, len⟩
  simp only [backwardOverlapsBounded, forwardOverlapsBounded, backwardOverlaps_eq_image_reverse,
    Finset.mem_filter, Finset.mem_image, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x, y, z, hmem, rfl, rfl, rfl⟩, hℓ⟩
    exact ⟨x, y, z, ⟨hmem, hℓ⟩, rfl, rfl, rfl⟩
  · rintro ⟨x, y, z, ⟨hmem, hℓ⟩, rfl, rfl, rfl⟩
    exact ⟨⟨x, y, z, hmem, rfl, rfl, rfl⟩, hℓ⟩

/-- Updating `ℒ_𝒮^{≥ ℓ}` on insertion adds `ℱ_i^{≥ ℓ} ∪ ℬ_i^{≥ ℓ}` (`main.tex:369`). -/
theorem allOverlapsBounded_insert (S : ActiveSet α) (i : ℕ) (s : List α)
    (h : S.CanInsert i s) (ℓ : ℕ) :
    (S.insert i s h).allOverlapsBounded ℓ =
      S.allOverlapsBounded ℓ ∪ (S.insert i s h).forwardOverlapsBounded i ℓ ∪
        (S.insert i s h).backwardOverlapsBounded i ℓ := by
  simp only [allOverlapsBounded, forwardOverlapsBounded, backwardOverlapsBounded,
    allOverlaps_insert, Finset.filter_union]

/-- Updating `ℒ_𝒮^{≥ ℓ}` on deletion removes `ℱ_i^{≥ ℓ} ∪ ℬ_i^{≥ ℓ}` (`main.tex:370`). -/
theorem allOverlapsBounded_erase (S : ActiveSet α) (i ℓ : ℕ) :
    (S.erase i).allOverlapsBounded ℓ =
      S.allOverlapsBounded ℓ \ (S.forwardOverlapsBounded i ℓ ∪ S.backwardOverlapsBounded i ℓ) := by
  ext e
  simp only [allOverlapsBounded, forwardOverlapsBounded, backwardOverlapsBounded,
    allOverlaps_erase, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]
  tauto

end ActiveSet

/-- Operations for insert-only dynamic APSP (Problems 3–4, `main.tex:318–339`):
inserting a new non-empty string `S_i` (with next sequential identifier `i = S.card`). -/
inductive DynamicAPSP.Op (α : Type*) where
  /-- Insert a new non-empty string into the current set. -/
  | insert (s : List α)

/-- Output type for insert-only dynamic APSP: `(ℱ_i, ℬ_i)` (or `(ℱ_i^{≥ ℓ}, ℬ_i^{≥ ℓ})`). -/
abbrev DynamicAPSP.Result {α : Type*} : DynamicAPSP.Op α → Type
  | .insert _ => Finset (ℕ × ℕ × ℕ) × Finset (ℕ × ℕ × ℕ)

/-- Next sequential insertion into an `ActiveSet α` with identifier `S.card`. -/
@[expose] def DynamicAPSP.stepFn {α : Type*} [DecidableEq α] (ℓ : ℕ) (S : ActiveSet α) :
    (o : DynamicAPSP.Op α) → ActiveSet α × DynamicAPSP.Result o
  | .insert s =>
    if h : S.CanInsert S.card s then
      let S' := S.insert S.card s h
      (S', (S'.forwardOverlapsBounded S.card ℓ, S'.backwardOverlapsBounded S.card ℓ))
    else
      (S, (∅, ∅))

theorem DynamicAPSP.stepFn_insert_of_can {α : Type*} [DecidableEq α] (ℓ : ℕ)
    (S : ActiveSet α) {s : List α} (h : S.CanInsert S.card s) :
    DynamicAPSP.stepFn ℓ S (.insert s) =
      let S' := S.insert S.card s h
      (S', (S'.forwardOverlapsBounded S.card ℓ, S'.backwardOverlapsBounded S.card ℓ)) := by
  simp [DynamicAPSP.stepFn, h]

/-- `Cslib.DataStructure.StateTransitionSpec` for insert-only dynamic APSP with length threshold
`ℓ` (Problem 3 when `ℓ = 0`, Problem 4 when `ℓ > 0`, `main.tex:318–339`). -/
@[expose] def dynamicAPSPSpec (α : Type*) [DecidableEq α] (ℓ : ℕ) : StateTransitionSpec where
  State := ActiveSet α
  Op := DynamicAPSP.Op α
  Result := DynamicAPSP.Result
  valid S o := match o with
    | .insert s => S.CanInsert S.card s
  step S o S' res := (S', res) = DynamicAPSP.stepFn ℓ S o

/-- Operations for fully dynamic APSP (Problems 5–6, `main.tex:347–373`):
insert a new string with a fresh identifier `i`, or delete an active string `i`. -/
inductive FullyDynamicAPSP.Op (α : Type*) where
  /-- Insert a new non-empty string with fresh identifier `i`. -/
  | insert (i : ℕ) (s : List α)
  /-- Delete the active string with identifier `i`. -/
  | delete (i : ℕ)

/-- Output type for fully dynamic APSP: updated overlap table `ℒ_𝒮` (or `ℒ_𝒮^{≥ ℓ}`). -/
abbrev FullyDynamicAPSP.Result {α : Type*} : FullyDynamicAPSP.Op α → Type
  | .insert _ _ => Finset (ℕ × ℕ × ℕ)
  | .delete _ => Finset (ℕ × ℕ × ℕ)

/-- Deterministic state transition for fully dynamic APSP with length threshold `ℓ`. -/
@[expose] def FullyDynamicAPSP.stepFn {α : Type*} [DecidableEq α] (ℓ : ℕ) (S : ActiveSet α) :
    (o : FullyDynamicAPSP.Op α) → ActiveSet α × FullyDynamicAPSP.Result o
  | .insert i s =>
    if h : S.CanInsert i s then
      let S' := S.insert i s h
      (S', S'.allOverlapsBounded ℓ)
    else
      (S, S.allOverlapsBounded ℓ)
  | .delete i =>
    let S' := S.erase i
    (S', S'.allOverlapsBounded ℓ)

theorem FullyDynamicAPSP.stepFn_insert_of_can {α : Type*} [DecidableEq α] (ℓ : ℕ)
    (S : ActiveSet α) {i : ℕ} {s : List α} (h : S.CanInsert i s) :
    FullyDynamicAPSP.stepFn ℓ S (.insert i s) =
      let S' := S.insert i s h
      (S', S'.allOverlapsBounded ℓ) := by
  simp [FullyDynamicAPSP.stepFn, h]

theorem FullyDynamicAPSP.stepFn_delete {α : Type*} [DecidableEq α] (ℓ : ℕ)
    (S : ActiveSet α) (i : ℕ) :
    FullyDynamicAPSP.stepFn ℓ S (.delete i) =
      (S.erase i, (S.erase i).allOverlapsBounded ℓ) := rfl

/-- `Cslib.DataStructure.StateTransitionSpec` for fully dynamic APSP with length threshold `ℓ`
(Problem 5 when `ℓ = 0`, Problem 6 when `ℓ > 0`, `main.tex:347–373`). -/
@[expose] def fullyDynamicAPSPSpec (α : Type*) [DecidableEq α] (ℓ : ℕ) :
    StateTransitionSpec where
  State := ActiveSet α
  Op := FullyDynamicAPSP.Op α
  Result := FullyDynamicAPSP.Result
  valid S o := match o with
    | .insert i s => S.CanInsert i s
    | .delete i => i ∈ S.ids
  step S o S' res := (S', res) = FullyDynamicAPSP.stepFn ℓ S o

end DynamicSpecs

/-! ## Section 3.1: Tries, Compact Tries (`ComTrie`), and `des` -/

section Tries

variable {α : Type*} [DecidableEq α]

/-- All prefixes of a single string `s`, as a `Finset`. -/
def prefixesFinset (s : List α) : Finset (List α) :=
  (Finset.range (s.length + 1)).image fun k => s.take k

theorem mem_prefixesFinset_iff {s u : List α} : u ∈ prefixesFinset s ↔ u <+: s := by
  simp only [prefixesFinset, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨k, _, rfl⟩
    exact List.take_prefix k s
  · intro h
    refine ⟨u.length, h.length_le, ?_⟩
    obtain ⟨t, rfl⟩ := h
    simp

theorem card_prefixesFinset (s : List α) : (prefixesFinset s).card = s.length + 1 := by
  rw [prefixesFinset, Finset.card_image_of_injOn]
  · simp
  · intro a ha b hb h
    simp only [Finset.coe_range, Set.mem_Iio, Nat.lt_succ_iff] at ha hb
    have hlen := congrArg List.length h
    simp only [List.length_take, Nat.min_eq_left ha, Nat.min_eq_left hb] at hlen
    exact hlen

/-- The finite set of all nodes of `Trie(𝒮)` (`main.tex:398–401`). -/
def trieNodes (S : List (List α)) : Finset (List α) :=
  Insert.insert [] (S.foldr (fun s acc => prefixesFinset s ∪ acc) ∅)

theorem mem_trieNodes_iff {S : List (List α)} {u : List α} :
    u ∈ trieNodes S ↔ IsNode S u := by
  simp only [trieNodes, Finset.mem_insert, IsNode]
  suffices h : ∀ L : List (List α),
      u ∈ L.foldr (fun s acc => prefixesFinset s ∪ acc) ∅ ↔ ∃ s ∈ L, u <+: s by
    rw [h S]
  intro L
  induction L with
  | nil => simp
  | cons s L ih =>
    simp [Finset.mem_union, mem_prefixesFinset_iff, ih]

/-- Size bound for `Trie(𝒮)` (`main.tex:443`): `|Trie(𝒮)| ≤ ‖𝒮‖ + 1`. -/
theorem card_trieNodes_le (S : List (List α)) : (trieNodes S).card ≤ totalLen S + 1 := by
  induction S with
  | nil => simp [trieNodes, totalLen]
  | cons s S ih =>
    have hsub : trieNodes (s :: S) ⊆
        trieNodes S ∪ (prefixesFinset s).erase [] := by
      intro u hu
      rw [mem_trieNodes_iff] at hu
      rw [Finset.mem_union, mem_trieNodes_iff, Finset.mem_erase, mem_prefixesFinset_iff]
      rcases hu with rfl | ⟨p, hp, hup⟩
      · exact Or.inl (isNode_nil S)
      · rcases List.mem_cons.mp hp with rfl | hpS
        · by_cases hu0 : u = []
          · exact Or.inl (hu0 ▸ isNode_nil S)
          · exact Or.inr ⟨hu0, hup⟩
        · exact Or.inl (Or.inr ⟨p, hpS, hup⟩)
    have hnil : [] ∈ prefixesFinset s := mem_prefixesFinset_iff.mpr (List.nil_prefix)
    have herase : ((prefixesFinset s).erase []).card = s.length := by
      rw [Finset.card_erase_of_mem hnil, card_prefixesFinset]
      omega
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [herase] at hcard
    simp only [totalLen_cons]
    omega

/-- The finite set of characters extending `u` in `Trie(𝒮)`. -/
def trieChildrenChars (S : List (List α)) (u : List α) : Finset α :=
  (trieNodes S).biUnion fun w =>
    if h : w.length = u.length + 1 ∧ u <+: w then {w[u.length]'(by omega)} else ∅

theorem mem_trieChildrenChars_iff {S : List (List α)} {u : List α} {a : α} :
    a ∈ trieChildrenChars S u ↔ IsNode S (u ++ [a]) := by
  simp only [trieChildrenChars, Finset.mem_biUnion, mem_trieNodes_iff]
  constructor
  · rintro ⟨w, hw, ha⟩
    split_ifs at ha with h
    · rw [Finset.mem_singleton] at ha
      subst ha
      obtain ⟨t, rfl⟩ := h.2
      have ht : t.length = 1 := by simp only [List.length_append] at h; omega
      obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp ht
      simpa [List.getElem_append_right] using hw
    · simp at ha
  · intro h
    refine ⟨u ++ [a], h, ?_⟩
    have hcond : (u ++ [a]).length = u.length + 1 ∧ u <+: u ++ [a] :=
      ⟨by simp, List.prefix_append u [a]⟩
    simp [hcond]

/-- `u` is a branching node of `Trie(𝒮)` if it has at least two distinct outgoing edges
(`main.tex:408`). -/
def IsTrieBranching (S : List (List α)) (u : List α) : Prop :=
  ∃ c₁ c₂ : α, c₁ ≠ c₂ ∧ IsNode S (u ++ [c₁]) ∧ IsNode S (u ++ [c₂])

omit [DecidableEq α] in
theorem isTrieBranching_iff {S : List (List α)} {u : List α} :
    IsTrieBranching S u ↔ ∃ c₁ c₂ : α, c₁ ≠ c₂ ∧ IsNode S (u ++ [c₁]) ∧ IsNode S (u ++ [c₂]) :=
  Iff.rfl

theorem isTrieBranching_iff_two_le_card (S : List (List α)) (u : List α) :
    IsTrieBranching S u ↔ 2 ≤ (trieChildrenChars S u).card := by
  rw [show (2 : ℕ) ≤ (trieChildrenChars S u).card ↔ 1 < (trieChildrenChars S u).card by omega,
    Finset.one_lt_card_iff]
  constructor
  · rintro ⟨c₁, c₂, hne, h1, h2⟩
    exact ⟨c₁, c₂, mem_trieChildrenChars_iff.mpr h1, mem_trieChildrenChars_iff.mpr h2, hne⟩
  · rintro ⟨c₁, c₂, h1, h2, hne⟩
    exact ⟨c₁, c₂, hne, mem_trieChildrenChars_iff.mp h1, mem_trieChildrenChars_iff.mp h2⟩

instance instDecidableIsTrieBranching (S : List (List α)) (u : List α) :
    Decidable (IsTrieBranching S u) :=
  decidable_of_iff (2 ≤ (trieChildrenChars S u).card) (isTrieBranching_iff_two_le_card S u).symm

/-- Membership predicate for `ComTrie(𝒮)` (`main.tex:403–409`):
the root `[]`, all nodes representing strings in `𝒮`, and all branching nodes of `Trie(𝒮)`. -/
@[expose] def IsComTrieNode (S : List (List α)) (u : List α) : Prop :=
  u = [] ∨ u ∈ S ∨ IsTrieBranching S u

omit [DecidableEq α] in
theorem isComTrieNode_iff {S : List (List α)} {u : List α} :
    IsComTrieNode S u ↔ u = [] ∨ u ∈ S ∨ IsTrieBranching S u := Iff.rfl

instance instDecidableIsComTrieNode (S : List (List α)) (u : List α) :
    Decidable (IsComTrieNode S u) :=
  inferInstanceAs (Decidable (u = [] ∨ u ∈ S ∨ IsTrieBranching S u))

omit [DecidableEq α] in
theorem IsComTrieNode.isNode {S : List (List α)} {u : List α} (h : IsComTrieNode S u) :
    IsNode S u := by
  rcases h with rfl | hm | ⟨c₁, _, _, h1, _⟩
  · exact isNode_nil S
  · exact isNode_of_mem hm
  · exact h1.of_prefix (List.prefix_append u [c₁])

/-- The finite node set of `ComTrie(𝒮)`. -/
def comTrieNodes (S : List (List α)) : Finset (List α) :=
  (trieNodes S).filter (IsComTrieNode S)

theorem mem_comTrieNodes_iff {S : List (List α)} {u : List α} :
    u ∈ comTrieNodes S ↔ IsComTrieNode S u := by
  simp only [comTrieNodes, Finset.mem_filter, mem_trieNodes_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.isNode, h⟩⟩

/-- Longest common prefix of two lists. -/
def lcp : List α → List α → List α
  | [], _ => []
  | _, [] => []
  | a :: xs, b :: ys => if a = b then a :: lcp xs ys else []

theorem lcp_prefix_left (u v : List α) : lcp u v <+: u := by
  induction u generalizing v with
  | nil => simp [lcp]
  | cons a xs ih =>
    cases v with
    | nil => simp [lcp]
    | cons b ys =>
      unfold lcp
      split_ifs with h
      · subst h; exact List.cons_prefix_cons.mpr ⟨rfl, ih ys⟩
      · exact List.nil_prefix

theorem lcp_prefix_right (u v : List α) : lcp u v <+: v := by
  induction u generalizing v with
  | nil => simp [lcp]
  | cons a xs ih =>
    cases v with
    | nil => simp [lcp]
    | cons b ys =>
      unfold lcp
      split_ifs with h
      · subst h; exact List.cons_prefix_cons.mpr ⟨rfl, ih ys⟩
      · exact List.nil_prefix

theorem prefix_lcp {w u v : List α} (hu : w <+: u) (hv : w <+: v) : w <+: lcp u v := by
  induction w generalizing u v with
  | nil => exact List.nil_prefix
  | cons a ws ih =>
    obtain ⟨u', rfl⟩ := hu
    obtain ⟨v', rfl⟩ := hv
    simpa [lcp] using ih (List.prefix_append ws u') (List.prefix_append ws v')

/-- If neither `u` nor `v` is a prefix of the other, their `lcp` is strictly shorter than both
and extends by distinct characters into `u` and `v`. -/
theorem lcp_branching_chars {u v : List α} (huv : ¬ u <+: v) (hvu : ¬ v <+: u) :
    ∃ c₁ c₂ : α, c₁ ≠ c₂ ∧ lcp u v ++ [c₁] <+: u ∧ lcp u v ++ [c₂] <+: v := by
  obtain ⟨r₁, hr₁⟩ := lcp_prefix_left u v
  obtain ⟨r₂, hr₂⟩ := lcp_prefix_right u v
  cases r₁ with
  | nil =>
    simp only [List.append_nil] at hr₁
    exact absurd (hr₁ ▸ lcp_prefix_right u v) huv
  | cons c₁ t₁ =>
    cases r₂ with
    | nil =>
      simp only [List.append_nil] at hr₂
      exact absurd (hr₂ ▸ lcp_prefix_left u v) hvu
    | cons c₂ t₂ =>
      have h1 : lcp u v ++ [c₁] <+: u := ⟨t₁, by simpa [List.append_assoc] using hr₁⟩
      have h2 : lcp u v ++ [c₂] <+: v := ⟨t₂, by simpa [List.append_assoc] using hr₂⟩
      refine ⟨c₁, c₂, ?_, h1, h2⟩
      intro hceq
      subst hceq
      have hpref : lcp u v ++ [c₁] <+: lcp u v := prefix_lcp h1 h2
      have hlen := hpref.length_le
      simp only [List.length_append, List.length_singleton] at hlen
      omega

omit [DecidableEq α] in
/-- Every branching node of `Trie(s :: S)` that was not already branching in `Trie(S)` is a
prefix of `s`, and in fact there is at most one such newly-branching node (the longest prefix
of `s` that already belongs to `Trie(S)`). -/
private theorem branching_cons_unique {s : List α} {S : List (List α)} {u₁ u₂ : List α}
    (h1 : IsTrieBranching (s :: S) u₁) (h1' : ¬ IsTrieBranching S u₁)
    (h2 : IsTrieBranching (s :: S) u₂) (h2' : ¬ IsTrieBranching S u₂) :
    u₁ = u₂ := by
  -- Helper: any newly branching node is a prefix of `s` and has a sibling child in `Trie(S)`.
  have hchar : ∀ u, IsTrieBranching (s :: S) u → ¬ IsTrieBranching S u →
      u <+: s ∧ ∃ c₁ c₂, c₁ ≠ c₂ ∧ u ++ [c₁] <+: s ∧ IsNode S (u ++ [c₂]) := by
    intro u hb hnb
    obtain ⟨c₁, c₂, hne, hc1, hc2⟩ := hb
    have hsplit : ∀ c, IsNode (s :: S) (u ++ [c]) → u ++ [c] <+: s ∨ IsNode S (u ++ [c]) := by
      intro c hc
      rcases hc with heq | ⟨p, hp, hup⟩
      · simp at heq
      · rcases List.mem_cons.mp hp with rfl | hpS
        · exact Or.inl hup
        · exact Or.inr (Or.inr ⟨p, hpS, hup⟩)
    rcases hsplit c₁ hc1 with h1s | h1S <;> rcases hsplit c₂ hc2 with h2s | h2S
    · -- Both `u ++ [c₁]` and `u ++ [c₂]` are prefixes of `s`, contradicting `c₁ ≠ c₂`.
      exfalso
      obtain ⟨t₁, ht₁⟩ := h1s
      obtain ⟨t₂, ht₂⟩ := h2s
      have hlen : (u ++ [c₁] ++ t₁)[u.length]? = (u ++ [c₂] ++ t₂)[u.length]? := by
        rw [ht₁, ht₂]
      have hce : c₁ = c₂ := by simpa [List.append_assoc] using hlen
      exact hne hce
    · exact ⟨(List.prefix_append u [c₁]).trans h1s, c₁, c₂, hne, h1s, h2S⟩
    · exact ⟨(List.prefix_append u [c₂]).trans h2s, c₂, c₁, hne.symm, h2s, h1S⟩
    · exact absurd ⟨c₁, c₂, hne, h1S, h2S⟩ hnb
  obtain ⟨hu1s, a₁, b₁, hab1, ha1s, hb1S⟩ := hchar u₁ h1 h1'
  obtain ⟨hu2s, a₂, b₂, hab2, ha2s, hb2S⟩ := hchar u₂ h2 h2'
  -- Both `u₁` and `u₂` are prefixes of `s`, so one is a prefix of the other.
  by_contra hne
  have hlt : u₁.length < u₂.length ∨ u₂.length < u₁.length := by
    by_contra hle
    have hlen : u₁.length = u₂.length := by omega
    have h12 : u₁ <+: u₂ := List.prefix_of_prefix_length_le hu1s hu2s (by omega)
    exact hne (h12.eq_of_length hlen)
  rcases hlt with hlt | hlt
  · -- `u₁` is a proper prefix of `u₂`, so `u₁ ++ [a₁] <+: u₂ <+: u₂ ++ [b₂]`, hence in `Trie(S)`.
    have h12 : u₁ ++ [a₁] <+: u₂ := by
      refine List.prefix_of_prefix_length_le ha1s hu2s ?_
      simp; omega
    have ha1S : IsNode S (u₁ ++ [a₁]) :=
      hb2S.of_prefix (h12.trans (List.prefix_append u₂ [b₂]))
    exact h1' ⟨a₁, b₁, hab1, ha1S, hb1S⟩
  · have h21 : u₂ ++ [a₂] <+: u₁ := by
      refine List.prefix_of_prefix_length_le ha2s hu1s ?_
      simp; omega
    have ha2S : IsNode S (u₂ ++ [a₂]) :=
      hb1S.of_prefix (h21.trans (List.prefix_append u₁ [b₁]))
    exact h2' ⟨a₂, b₂, hab2, ha2S, hb2S⟩

/-- Exact linear size bound for `ComTrie(𝒮)` (`main.tex:417`):
`|ComTrie(𝒮)| ≤ 2 |𝒮| + 1`. -/
theorem card_comTrieNodes_le (S : List (List α)) :
    (comTrieNodes S).card ≤ 2 * S.length + 1 := by
  induction S with
  | nil =>
    have heq : comTrieNodes ([] : List (List α)) = {[]} := by
      ext u
      simp only [mem_comTrieNodes_iff, Finset.mem_singleton, IsComTrieNode, List.not_mem_nil,
        false_or]
      constructor
      · rintro (rfl | ⟨c₁, _, _, h1, _⟩)
        · rfl
        · rcases h1 with heq | ⟨_, hp, _⟩
          · simp at heq
          · simp at hp
      · rintro rfl; exact Or.inl rfl
    rw [heq]; simp
  | cons s S ih =>
    -- At most 2 new nodes enter `comTrieNodes (s :: S) \ comTrieNodes S`: `s` and at most one
    -- newly-branching prefix of `s`.
    let Bnew := (comTrieNodes (s :: S)).filter fun u =>
      IsTrieBranching (s :: S) u ∧ ¬ IsTrieBranching S u
    have hBnew : Bnew.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro u₁ hu₁ u₂ hu₂
      exact branching_cons_unique
        (Finset.mem_filter.mp hu₁).2.1 (Finset.mem_filter.mp hu₁).2.2
        (Finset.mem_filter.mp hu₂).2.1 (Finset.mem_filter.mp hu₂).2.2
    have hsub : comTrieNodes (s :: S) ⊆ comTrieNodes S ∪ ({s} ∪ Bnew) := by
      intro u hu
      rw [mem_comTrieNodes_iff] at hu
      rw [Finset.mem_union, mem_comTrieNodes_iff, Finset.mem_union, Finset.mem_singleton]
      rcases hu with rfl | hm | hb
      · exact Or.inl (Or.inl rfl)
      · rcases List.mem_cons.mp hm with rfl | hmS
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inl hmS))
      · by_cases hbS : IsTrieBranching S u
        · exact Or.inl (Or.inr (Or.inr hbS))
        · exact Or.inr (Or.inr (Finset.mem_filter.mpr
            ⟨mem_comTrieNodes_iff.mpr (Or.inr (Or.inr hb)), hb, hbS⟩))
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcard2 := Finset.card_union_le ({s} : Finset (List α)) Bnew
    simp only [Finset.card_singleton] at hcard2
    simp only [List.length_cons]
    omega

/-- Improved bound `|ComTrie(𝒮)| ≤ 2 |𝒮|` for a nonempty collection `𝒮` (when `𝒮 = [s]`,
`ComTrie([s]) = {[], s}` has size `≤ 2`, and each subsequent string adds at most 2 nodes). -/
theorem card_comTrieNodes_le_two_mul {S : List (List α)} (hS : S ≠ []) :
    (comTrieNodes S).card ≤ 2 * S.length := by
  obtain ⟨s, S', rfl⟩ := List.exists_cons_of_ne_nil hS
  clear hS
  induction S' generalizing s with
  | nil =>
    have hsub : comTrieNodes [s] ⊆ {[], s} := by
      intro u hu
      rw [mem_comTrieNodes_iff] at hu
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hu with rfl | hm | ⟨c₁, c₂, hne, h1, h2⟩
      · exact Or.inl rfl
      · exact Or.inr (List.mem_singleton.mp hm)
      · exfalso
        have hp1 : u ++ [c₁] <+: s := by
          rcases h1 with heq | ⟨p, hp, hup⟩
          · simp at heq
          · exact (List.mem_singleton.mp hp) ▸ hup
        have hp2 : u ++ [c₂] <+: s := by
          rcases h2 with heq | ⟨p, hp, hup⟩
          · simp at heq
          · exact (List.mem_singleton.mp hp) ▸ hup
        obtain ⟨t₁, ht₁⟩ := hp1
        obtain ⟨t₂, ht₂⟩ := hp2
        have hlen : (u ++ [c₁] ++ t₁)[u.length]? = (u ++ [c₂] ++ t₂)[u.length]? := by
          rw [ht₁, ht₂]
        have hce : c₁ = c₂ := by simpa [List.append_assoc] using hlen
        exact hne hce
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le [] {s})
    simpa using hcard
  | cons s' S'' ih =>
    -- Add `s` on top of `s' :: S''` using the same ≤ 2 increment.
    let Bnew := (comTrieNodes (s :: s' :: S'')).filter fun u =>
      IsTrieBranching (s :: s' :: S'') u ∧ ¬ IsTrieBranching (s' :: S'') u
    have hBnew : Bnew.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro u₁ hu₁ u₂ hu₂
      exact branching_cons_unique
        (Finset.mem_filter.mp hu₁).2.1 (Finset.mem_filter.mp hu₁).2.2
        (Finset.mem_filter.mp hu₂).2.1 (Finset.mem_filter.mp hu₂).2.2
    have hsub : comTrieNodes (s :: s' :: S'') ⊆ comTrieNodes (s' :: S'') ∪ ({s} ∪ Bnew) := by
      intro u hu
      rw [mem_comTrieNodes_iff] at hu
      rw [Finset.mem_union, mem_comTrieNodes_iff, Finset.mem_union, Finset.mem_singleton]
      rcases hu with rfl | hm | hb
      · exact Or.inl (Or.inl rfl)
      · rcases List.mem_cons.mp hm with rfl | hmS
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inl hmS))
      · by_cases hbS : IsTrieBranching (s' :: S'') u
        · exact Or.inl (Or.inr (Or.inr hbS))
        · exact Or.inr (Or.inr (Finset.mem_filter.mpr
            ⟨mem_comTrieNodes_iff.mpr (Or.inr (Or.inr hb)), hb, hbS⟩))
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcard2 := Finset.card_union_le ({s} : Finset (List α)) Bnew
    simp only [Finset.card_singleton] at hcard2
    have hih := ih s'
    simp only [List.length_cons] at hih ⊢
    omega

/-- The set of `ComTrie(𝒮)` descendants of `v`. -/
def comTrieDescendants (S : List (List α)) (v : List α) : Finset (List α) :=
  (comTrieNodes S).filter fun w => v <+: w

/-- For any trie node `v`, the set `comTrieDescendants S v` is nonempty (either `v = []` or
`v` is a prefix of some `s ∈ S ⊆ comTrieNodes S`). -/
theorem comTrieDescendants_nonempty {S : List (List α)} {v : List α} (hv : IsNode S v) :
    (comTrieDescendants S v).Nonempty := by
  rcases hv with rfl | ⟨s, hs, hvs⟩
  · exact ⟨[], Finset.mem_filter.mpr ⟨mem_comTrieNodes_iff.mpr (Or.inl rfl), List.nil_prefix⟩⟩
  · exact ⟨s, Finset.mem_filter.mpr ⟨mem_comTrieNodes_iff.mpr (Or.inr (Or.inl hs)), hvs⟩⟩

/-- Any two `ComTrie(𝒮)` descendants of `v` share a common `ComTrie(𝒮)` ancestor descending
from `v` (their `lcp`), so `comTrieDescendants S v` has a unique minimum-length element. -/
theorem lcp_mem_comTrieDescendants {S : List (List α)} {v w₁ w₂ : List α}
    (h1 : w₁ ∈ comTrieDescendants S v) (h2 : w₂ ∈ comTrieDescendants S v) :
    lcp w₁ w₂ ∈ comTrieDescendants S v := by
  have hw1 := Finset.mem_filter.mp h1
  have hw2 := Finset.mem_filter.mp h2
  have hv_lcp : v <+: lcp w₁ w₂ := prefix_lcp hw1.2 hw2.2
  by_cases h12 : w₁ <+: w₂
  · have heq : lcp w₁ w₂ = w₁ :=
      (lcp_prefix_left w₁ w₂).eq_of_length (Nat.le_antisymm (lcp_prefix_left w₁ w₂).length_le
        (prefix_lcp List.prefix_rfl h12).length_le)
    rwa [heq]
  · by_cases h21 : w₂ <+: w₁
    · have heq : lcp w₁ w₂ = w₂ :=
        (lcp_prefix_right w₁ w₂).eq_of_length (Nat.le_antisymm (lcp_prefix_right w₁ w₂).length_le
          (prefix_lcp h21 List.prefix_rfl).length_le)
      rwa [heq]
    · obtain ⟨c₁, c₂, hne, hc1, hc2⟩ := lcp_branching_chars h12 h21
      have hbr : IsTrieBranching S (lcp w₁ w₂) :=
        ⟨c₁, c₂, hne,
          (mem_comTrieNodes_iff.mp hw1.1).isNode.of_prefix hc1,
          (mem_comTrieNodes_iff.mp hw2.1).isNode.of_prefix hc2⟩
      exact Finset.mem_filter.mpr ⟨mem_comTrieNodes_iff.mpr (Or.inr (Or.inr hbr)), hv_lcp⟩

/-- The shallowest descendant `des(v)` of `v` in `ComTrie(𝒮)` (`main.tex:414–416`).
Defined cleanly by folding `lcp` over `comTrieDescendants S v` (defaulting to `v` if empty). -/
noncomputable def des (S : List (List α)) (v : List α) : List α :=
  if h : (comTrieDescendants S v).Nonempty then
    Classical.choose (Finset.exists_min_image (comTrieDescendants S v) List.length h)
  else
    v

/-- `des S v` is a node of `ComTrie(𝒮)` whenever `v` is a node of `Trie(𝒮)`. -/
theorem des_mem_comTrieNodes {S : List (List α)} {v : List α} (hv : IsNode S v) :
    IsComTrieNode S (des S v) := by
  have hne := comTrieDescendants_nonempty hv
  rw [des, dite_eq_left hne]
  have hspec := Classical.choose_spec
    (Finset.exists_min_image (comTrieDescendants S v) List.length hne)
  exact mem_comTrieNodes_iff.mp (Finset.mem_filter.mp hspec.1).1

/-- `v` is a prefix of `des S v`. -/
theorem prefix_des {S : List (List α)} {v : List α} (hv : IsNode S v) :
    v <+: des S v := by
  have hne := comTrieDescendants_nonempty hv
  rw [des, dite_eq_left hne]
  have hspec := Classical.choose_spec
    (Finset.exists_min_image (comTrieDescendants S v) List.length hne)
  exact (Finset.mem_filter.mp hspec.1).2

/-- Universal property of `des(v)`: `des S v` is a prefix of EVERY `ComTrie(𝒮)` descendant `w`
of `v` (`main.tex:414–416`). -/
theorem des_prefix_of_comTrie {S : List (List α)} {v w : List α}
    (hw : IsComTrieNode S w) (hvw : v <+: w) :
    des S v <+: w := by
  have hv : IsNode S v := hw.isNode.of_prefix hvw
  have hne := comTrieDescendants_nonempty hv
  rw [des, dite_eq_left hne]
  set u := Classical.choose (Finset.exists_min_image (comTrieDescendants S v) List.length hne)
  have hspec := Classical.choose_spec
    (Finset.exists_min_image (comTrieDescendants S v) List.length hne)
  have hwmem : w ∈ comTrieDescendants S v :=
    Finset.mem_filter.mpr ⟨mem_comTrieNodes_iff.mpr hw, hvw⟩
  have hlcp_mem := lcp_mem_comTrieDescendants hspec.1 hwmem
  have hlen_le : u.length ≤ (lcp u w).length := hspec.2 _ hlcp_mem
  have heq : lcp u w = u :=
    (lcp_prefix_left u w).eq_of_length (Nat.le_antisymm (lcp_prefix_left u w).length_le hlen_le)
  exact heq ▸ lcp_prefix_right u w

/-- Uniqueness of `des S v`. -/
theorem eq_des {S : List (List α)} {v u : List α}
    (hu : IsComTrieNode S u) (hvu : v <+: u)
    (hmin : ∀ w, IsComTrieNode S w → v <+: w → u.length ≤ w.length) :
    u = des S v := by
  have hv : IsNode S v := hu.isNode.of_prefix hvu
  have hd_le := des_prefix_of_comTrie hu hvu
  have hu_le := hmin (des S v) (des_mem_comTrieNodes hv) (prefix_des hv)
  exact (hd_le.eq_of_length (Nat.le_antisymm hd_le.length_le hu_le)).symm

/-- `des S u = u` for every node `u` already in `ComTrie(𝒮)`. -/
theorem des_of_isComTrieNode {S : List (List α)} {u : List α} (hu : IsComTrieNode S u) :
    des S u = u :=
  (eq_des hu List.prefix_rfl fun _ _ huw => huw.length_le).symm

@[simp]
theorem des_nil (S : List (List α)) : des S [] = [] :=
  des_of_isComTrieNode (Or.inl rfl)

/-- Key subtree equivalence: a trie node `v` is a prefix of `s ∈ S` iff `des S v` is a prefix
of `s`. -/
theorem prefix_mem_iff_des_prefix {S : List (List α)} {v s : List α}
    (hv : IsNode S v) (hs : s ∈ S) :
    v <+: s ↔ des S v <+: s :=
  ⟨fun hvs => des_prefix_of_comTrie (Or.inr (Or.inl hs)) hvs,
   fun hds => (prefix_des hv).trans hds⟩

/-- Monotonicity along decreasing-length chains: if `|v₂| < |v₁|` and `des S v₁ <+: des S v₂`,
then in fact `des S v₁ = des S v₂` (so `des S v₂` can never be a strict descendant of `des S v₁`,
the core invariant underlying Theorem 4, `main.tex:681–688`). -/
theorem des_eq_of_prefix_of_length_lt {S : List (List α)} {v₁ v₂ : List α}
    (hv₁ : IsNode S v₁) (hv₂ : IsNode S v₂)
    (hlt : v₂.length < v₁.length) (hpref : des S v₁ <+: des S v₂) :
    des S v₁ = des S v₂ := by
  have hv2_d1 : v₂ <+: des S v₁ := by
    refine List.prefix_of_prefix_length_le (prefix_des hv₂) hpref ?_
    have := (prefix_des hv₁).length_le
    omega
  have hd2_d1 : des S v₂ <+: des S v₁ :=
    des_prefix_of_comTrie (des_mem_comTrieNodes hv₁) hv2_d1
  exact hpref.eq_of_length (Nat.le_antisymm hpref.length_le hd2_d1.length_le)

/-! ## Section 3.2: Failure-Link Chains (`FLTree`) -/

/-- The failure-link chain `[v, flink(v), flink²(v), …, []]` in `AC(𝒮)` (`main.tex:679`). -/
def flinkChain (S : List (List α)) (v : List α) : List (List α) :=
  if _h : v = [] then
    [[]]
  else
    v :: flinkChain S (failure S v)
termination_by v.length
decreasing_by exact length_failure_lt S ‹_›

@[simp]
theorem flinkChain_nil (S : List (List α)) : flinkChain S [] = [[]] := by
  rw [flinkChain]; simp

theorem flinkChain_of_ne_nil (S : List (List α)) {v : List α} (hv : v ≠ []) :
    flinkChain S v = v :: flinkChain S (failure S v) := by
  rw [flinkChain, dite_eq_right hv]

/-- Every node on `flinkChain S v` is a suffix of `v` and a node of `Trie(𝒮)`
(when `IsNode S v`), and conversely every `w ∈ Suffix(v) ∩ Trie(𝒮)` appears on `flinkChain S v`. -/
theorem mem_flinkChain_iff {S : List (List α)} {v w : List α} (hv : IsNode S v) :
    w ∈ flinkChain S v ↔ w <:+ v ∧ IsNode S w := by
  fun_induction flinkChain S v with
  | case1 =>
    simp only [List.mem_singleton, List.suffix_nil]
    exact ⟨fun h => ⟨h, h ▸ isNode_nil S⟩, fun h => h.1⟩
  | case2 v hne ih =>
    rw [List.mem_cons, ih (isNode_failure S v)]
    constructor
    · rintro (rfl | ⟨hwf, hwn⟩)
      · exact ⟨List.suffix_rfl, hv⟩
      · exact ⟨hwf.trans (failure_suffix S v), hwn⟩
    · rintro ⟨hwv, hwn⟩
      by_cases heq : w = v
      · exact Or.inl heq
      · right
        have hlt : w.length < v.length :=
          lt_of_le_of_ne hwv.length_le fun hlen => heq (hwv.eq_of_length hlen)
        have hfspec := (eq_failure_iff (P := S) (v := failure S v) hne).mp rfl
        have hle : w.length ≤ (failure S v).length := hfspec.2.2.2 w hwv hlt hwn
        exact ⟨List.suffix_of_suffix_length_le hwv (failure_suffix S v) hle, hwn⟩

/-- Lengths strictly decrease along `flinkChain S v`. -/
theorem pairwise_length_gt_flinkChain (S : List (List α)) (v : List α) :
    (flinkChain S v).Pairwise fun x y => y.length < x.length := by
  fun_induction flinkChain S v with
  | case1 => exact List.pairwise_singleton _ _
  | case2 v hne ih =>
    refine List.Pairwise.cons (fun y hy => ?_) ih
    have hy_suf : y <:+ failure S v := by
      have := (mem_flinkChain_iff (isNode_failure S v)).mp hy
      exact this.1
    exact lt_of_le_of_lt hy_suf.length_le (length_failure_lt S hne)

/-- `flinkChain S v` has no duplicate nodes. -/
theorem nodup_flinkChain (S : List (List α)) (v : List α) :
    (flinkChain S v).Nodup :=
  (pairwise_length_gt_flinkChain S v).imp fun h heq => by rw [heq] at h; omega

/-- Length bound (`main.tex:679`): `|flinkChain S v| ≤ |v| + 1`. -/
theorem length_flinkChain_le (S : List (List α)) (v : List α) :
    (flinkChain S v).length ≤ v.length + 1 := by
  fun_induction flinkChain S v with
  | case1 => simp
  | case2 v hne ih =>
    have hlt := length_failure_lt S hne
    simp only [List.length_cons]
    omega

/-- The root `[]` is always in `flinkChain S v`. -/
theorem nil_mem_flinkChain (S : List (List α)) (v : List α) :
    [] ∈ flinkChain S v := by
  fun_induction flinkChain S v with
  | case1 => simp
  | case2 v hne ih => exact List.mem_cons_of_mem v ih

end Tries

end Papers.arxiv_2407_17814
