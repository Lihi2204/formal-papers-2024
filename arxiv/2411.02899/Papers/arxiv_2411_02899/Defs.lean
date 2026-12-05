module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidija Stanovnik, "Codes with restricted
   overlaps: expandability, constructions, and bounds", arXiv:2411.02899 (v1),
   https://arxiv.org/abs/2411.02899, DOI: https://doi.org/10.1007/s12190-025-02441-z. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.Combinatorics.Words.NonOverlapping

/-!
# Core Definitions: Overlap-Free Codes, Word-Set Operations, and Partition Families

This module formalizes the core definitions and basic structural API from Sections 1 and 2 of
Lidija Stanovnik, *"Codes with restricted overlaps: expandability, constructions, and bounds"*
(`arXiv:2411.02899v1`), under standard Lean axioms, and connects block non-overlapping codes to
the canonical `List.IsNonOverlappingSet` carrier in
`PaperLib.Combinatorics.Words.NonOverlapping`.

## Main declarations

- `HasDirectedOverlap`, `HasTOverlap`, `IsOverlapFreeCode`, `IsNonOverlappingCode`,
  `isNonOverlappingCode_iff_isNonOverlappingSet`, `IsWeaklyMutuallyUncorrelated`,
  `IsSimultaneousOverlapFreeCode`, `IsMaximalOverlapFreeCode`, `IsExpandableOverlapFreeCode`:
  overlap predicates, block code classes, and canonical carrier bridge.
- `overlapFreeCodes`, `maxOverlapFreeSize` ($S_{t_1}^{t_2}(q, n)$),
  `simultaneousOverlapFreeCodes`, `maxSimultaneousOverlapFreeSize`: code families and maximum code
  sizes over `q`-letter alphabets.
- `wordSetMul` ($LR$), `wordSetPow` ($L^m$), `wordListProd`, `IsPrefixIn`, `IsSuffixIn`,
  `IsProperPrefixIn`, `IsProperSuffixIn`: word-set concatenation operations and prefix/suffix
  predicates.
- `LRFamily`, `LRFamily.length_of_mem_union`, `LRFamily.length_of_mem_L`,
  `LRFamily.length_of_mem_R`, `LRFamily.union_nonempty`: Fimmel--Stanovnik partition families
  $(L_i, R_i)_{1 \le i \le k}$ and length/nonemptiness properties.

## Source correspondence

- Section 1 (lines 50--60): `HasDirectedOverlap`, `HasTOverlap`, `IsOverlapFreeCode`,
  `IsNonOverlappingCode`, `IsWeaklyMutuallyUncorrelated`, `IsSimultaneousOverlapFreeCode`,
  `IsMaximalOverlapFreeCode`, `IsExpandableOverlapFreeCode`, `maxOverlapFreeSize`.
- Section 2 (lines 81--105): `wordSetMul`, `wordSetPow`, `wordListProd`, `IsPrefixIn`,
  `IsSuffixIn`, `IsProperPrefixIn`, `IsProperSuffixIn`, `LRFamily`.
-/

public section

namespace Papers.arxiv_2411_02899

/-! ### 1. Overlaps and `(t₁, t₂)`-overlap-free block codes -/

section Overlaps
variable {α β : Type*}

/-- Word `u` has a directed `t`-overlap with word `v` if `1 ≤ t ≤ min |u| |v|` and the length-`t`
prefix of `u` equals the length-`t` suffix of `v`. -/
@[expose] def HasDirectedOverlap (t : ℕ) (u v : List α) : Prop :=
  1 ≤ t ∧ t ≤ u.length ∧ t ≤ v.length ∧ u.take t = v.drop (v.length - t)
lemma hasDirectedOverlap_def (t : ℕ) (u v : List α) :
    HasDirectedOverlap t u v =
      (1 ≤ t ∧ t ≤ u.length ∧ t ≤ v.length ∧ u.take t = v.drop (v.length - t)) := rfl
@[simp, grind =] lemma hasDirectedOverlap_iff {t : ℕ} {u v : List α} :
    HasDirectedOverlap t u v ↔
      1 ≤ t ∧ t ≤ u.length ∧ t ≤ v.length ∧ u.take t = v.drop (v.length - t) := Iff.rfl
instance instDecidableHasDirectedOverlap [DecidableEq α] (t : ℕ) (u v : List α) :
    Decidable (HasDirectedOverlap t u v) :=
  inferInstanceAs
    (Decidable (1 ≤ t ∧ t ≤ u.length ∧ t ≤ v.length ∧ u.take t = v.drop (v.length - t)))

/-- Directed `t`-overlap characterized via an explicit shared factor `p` of length `t` with
`u = p ++ s₁` and `v = s₂ ++ p`. -/
lemma hasDirectedOverlap_iff_exists_append {t : ℕ} {u v : List α} :
    HasDirectedOverlap t u v ↔
      1 ≤ t ∧ ∃ p s₁ s₂ : List α, p.length = t ∧ u = p ++ s₁ ∧ v = s₂ ++ p := by
  rw [hasDirectedOverlap_iff]
  refine ⟨fun ⟨ht, hu, _, heq⟩ ↦ ⟨ht, u.take t, u.drop t, v.take (v.length - t),
    List.length_take_of_le hu, (List.take_append_drop t u).symm,
    heq ▸ (List.take_append_drop (v.length - t) v).symm⟩, ?_⟩
  rintro ⟨ht, p, s₁, s₂, rfl, rfl, rfl⟩
  have hsub : (s₂ ++ p).length - p.length = s₂.length := by simp
  exact ⟨ht, by simp, by simp, by rw [List.take_left, hsub, List.drop_left]⟩

/-- For `1 ≤ t`, `HasDirectedOverlap t u v` is equivalent to `∃ p s₁ s₂, p.length = t ∧
u = p ++ s₁ ∧ v = s₂ ++ p`. -/
lemma hasDirectedOverlap_iff_exists_append_of_one_le {t : ℕ} (ht : 1 ≤ t) {u v : List α} :
    HasDirectedOverlap t u v ↔
      ∃ p s₁ s₂ : List α, p.length = t ∧ u = p ++ s₁ ∧ v = s₂ ++ p := by
  rw [hasDirectedOverlap_iff_exists_append, and_iff_right ht]

/-- Two words `u` and `v` have a `t`-overlap if the length-`t` prefix of `u` occurs as a suffix of
`v`, or vice versa. -/
@[expose] def HasTOverlap (t : ℕ) (u v : List α) : Prop :=
  HasDirectedOverlap t u v ∨ HasDirectedOverlap t v u
lemma hasTOverlap_def (t : ℕ) (u v : List α) :
    HasTOverlap t u v = (HasDirectedOverlap t u v ∨ HasDirectedOverlap t v u) := rfl
@[simp, grind =] lemma hasTOverlap_iff {t : ℕ} {u v : List α} :
    HasTOverlap t u v ↔ HasDirectedOverlap t u v ∨ HasDirectedOverlap t v u := Iff.rfl
instance instDecidableHasTOverlap [DecidableEq α] (t : ℕ) (u v : List α) :
    Decidable (HasTOverlap t u v) :=
  inferInstanceAs (Decidable (HasDirectedOverlap t u v ∨ HasDirectedOverlap t v u))

/-- Symmetry of `HasTOverlap`. -/
lemma HasTOverlap.symm {t : ℕ} {u v : List α} (h : HasTOverlap t u v) :
    HasTOverlap t v u := Or.symm h
lemma hasTOverlap_comm {t : ℕ} {u v : List α} :
    HasTOverlap t u v ↔ HasTOverlap t v u := or_comm

/-- Directed overlaps are preserved and reflected by injective alphabet maps. -/
lemma hasDirectedOverlap_map_iff {f : α → β} (hf : Function.Injective f) {t : ℕ} {u v : List α} :
    HasDirectedOverlap t (u.map f) (v.map f) ↔ HasDirectedOverlap t u v := by
  simp only [hasDirectedOverlap_iff, List.length_map, ← List.map_take, ← List.map_drop,
    (List.map_injective_iff.mpr hf).eq_iff]

/-- Undirected `t`-overlaps are preserved and reflected by injective alphabet maps. -/
lemma hasTOverlap_map_iff {f : α → β} (hf : Function.Injective f) {t : ℕ} {u v : List α} :
    HasTOverlap t (u.map f) (v.map f) ↔ HasTOverlap t u v := by
  simp only [hasTOverlap_iff, hasDirectedOverlap_map_iff hf]

/-- A finite set of words `C` is a `(t₁, t₂)`-overlap-free block code of length `n` if every
codeword in `C` has length `n` and no two (not necessarily distinct) codewords in `C` have a
`t`-overlap for any `t₁ ≤ t ≤ t₂`. -/
@[expose] def IsOverlapFreeCode (n t₁ t₂ : ℕ) (C : Finset (List α)) : Prop :=
  (∀ w ∈ C, w.length = n) ∧ ∀ t, t₁ ≤ t → t ≤ t₂ → ∀ u ∈ C, ∀ v ∈ C, ¬ HasTOverlap t u v
lemma isOverlapFreeCode_def (n t₁ t₂ : ℕ) (C : Finset (List α)) :
    IsOverlapFreeCode n t₁ t₂ C = ((∀ w ∈ C, w.length = n) ∧
      ∀ t, t₁ ≤ t → t ≤ t₂ → ∀ u ∈ C, ∀ v ∈ C, ¬ HasTOverlap t u v) := rfl
@[simp, grind =] lemma isOverlapFreeCode_iff {n t₁ t₂ : ℕ} {C : Finset (List α)} :
    IsOverlapFreeCode n t₁ t₂ C ↔ (∀ w ∈ C, w.length = n) ∧
      ∀ t, t₁ ≤ t → t ≤ t₂ → ∀ u ∈ C, ∀ v ∈ C, ¬ HasTOverlap t u v := Iff.rfl
lemma isOverlapFreeCode_iff_Icc {n t₁ t₂ : ℕ} {C : Finset (List α)} :
    IsOverlapFreeCode n t₁ t₂ C ↔ (∀ w ∈ C, w.length = n) ∧
      ∀ t ∈ Finset.Icc t₁ t₂, ∀ u ∈ C, ∀ v ∈ C, ¬ HasTOverlap t u v := by
  simp only [isOverlapFreeCode_iff, Finset.mem_Icc, and_imp]
instance instDecidableIsOverlapFreeCode [DecidableEq α] (n t₁ t₂ : ℕ)
    (C : Finset (List α)) : Decidable (IsOverlapFreeCode n t₁ t₂ C) :=
  decidable_of_iff _ isOverlapFreeCode_iff_Icc.symm

/-- Because quantification over `u, v ∈ C` is symmetric, forbidding `HasTOverlap t u v` for all
`u, v ∈ C` is equivalent to forbidding `HasDirectedOverlap t u v` for all `u, v ∈ C`. -/
lemma isOverlapFreeCode_iff_not_hasDirectedOverlap {n t₁ t₂ : ℕ} {C : Finset (List α)} :
    IsOverlapFreeCode n t₁ t₂ C ↔ (∀ w ∈ C, w.length = n) ∧
      ∀ t, t₁ ≤ t → t ≤ t₂ → ∀ u ∈ C, ∀ v ∈ C, ¬ HasDirectedOverlap t u v := by
  simp only [isOverlapFreeCode_iff, hasTOverlap_iff, not_or]
  refine and_congr_right' ⟨fun h t ht₁ ht₂ u hu v hv ↦ (h t ht₁ ht₂ u hu v hv).1,
    fun h t ht₁ ht₂ u hu v hv ↦ ⟨h t ht₁ ht₂ u hu v hv, h t ht₁ ht₂ v hv u hu⟩⟩

/-- The empty set of words is vacuously a `(t₁, t₂)`-overlap-free block code of length `n`. -/
lemma isOverlapFreeCode_empty (n t₁ t₂ : ℕ) :
    IsOverlapFreeCode n t₁ t₂ (∅ : Finset (List α)) := by simp [IsOverlapFreeCode]

/-- Any subcode `C' ⊆ C` of a `(t₁, t₂)`-overlap-free code `C` is `(t₁, t₂)`-overlap-free. -/
lemma IsOverlapFreeCode.mono_subset {n t₁ t₂ : ℕ} {C C' : Finset (List α)}
    (hC : IsOverlapFreeCode n t₁ t₂ C) (hsub : C' ⊆ C) : IsOverlapFreeCode n t₁ t₂ C' :=
  ⟨fun w hw ↦ hC.1 w (hsub hw),
    fun t ht₁ ht₂ u hu v hv ↦ hC.2 t ht₁ ht₂ u (hsub hu) v (hsub hv)⟩

/-- Narrowing the forbidden overlap interval `[t₁', t₂'] ⊆ [t₁, t₂]` preserves the overlap-free
property. -/
lemma IsOverlapFreeCode.mono_interval {n t₁ t₂ t₁' t₂' : ℕ} {C : Finset (List α)}
    (hC : IsOverlapFreeCode n t₁ t₂ C) (h₁ : t₁ ≤ t₁') (h₂ : t₂' ≤ t₂) :
    IsOverlapFreeCode n t₁' t₂' C :=
  ⟨hC.1, fun t ht₁ ht₂ ↦ hC.2 t (h₁.trans ht₁) (ht₂.trans h₂)⟩

/-- Embedding an alphabet via `f : α ↪ β` induced on words `List.map f`. -/
def listMapEmbedding (f : α ↪ β) : List α ↪ List β :=
  ⟨List.map f, List.map_injective_iff.mpr f.injective⟩
@[simp, grind =] lemma listMapEmbedding_apply (f : α ↪ β) (w : List α) :
    listMapEmbedding f w = w.map f := by rfl

/-- Mapping a code along an alphabet embedding preserves the `(t₁, t₂)`-overlap-free property. -/
lemma isOverlapFreeCode_map_embedding_iff (f : α ↪ β) {n t₁ t₂ : ℕ}
    {C : Finset (List α)} :
    IsOverlapFreeCode n t₁ t₂ (C.map (listMapEmbedding f)) ↔ IsOverlapFreeCode n t₁ t₂ C := by
  simp only [isOverlapFreeCode_iff, Finset.mem_map, listMapEmbedding_apply,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, List.length_map,
    hasTOverlap_map_iff f.injective]

/-- Transport of `IsOverlapFreeCode` along an alphabet equivalence `e : α ≃ β`. -/
lemma isOverlapFreeCode_map_equiv (e : α ≃ β) {n t₁ t₂ : ℕ} {C : Finset (List α)} :
    IsOverlapFreeCode n t₁ t₂ (C.map (listMapEmbedding e.toEmbedding)) ↔
      IsOverlapFreeCode n t₁ t₂ C :=
  isOverlapFreeCode_map_embedding_iff e.toEmbedding

/-- A block code `C ⊆ Σ^n` is non-overlapping if it is `(1, n - 1)`-overlap-free. -/
def IsNonOverlappingCode (n : ℕ) (C : Finset (List α)) : Prop := IsOverlapFreeCode n 1 (n - 1) C
lemma isNonOverlappingCode_def (n : ℕ) (C : Finset (List α)) :
    IsNonOverlappingCode n C = IsOverlapFreeCode n 1 (n - 1) C := by rfl
@[simp, grind =] lemma isNonOverlappingCode_iff {n : ℕ} {C : Finset (List α)} :
    IsNonOverlappingCode n C ↔ IsOverlapFreeCode n 1 (n - 1) C := by exact Iff.rfl
/-- Decidability of `IsNonOverlappingCode`. -/
instance instDecidableIsNonOverlappingCode [DecidableEq α] (n : ℕ) (C : Finset (List α)) :
    Decidable (IsNonOverlappingCode n C) :=
  inferInstanceAs (Decidable (IsOverlapFreeCode n 1 (n - 1) C))

/-- Canonical-carrier bridge: a finite uniform-length code `C : Finset (List α)` is non-overlapping
in the paper's sense (`IsNonOverlappingCode n C`) if and only if every word in `C` has length `n`
and `(C : Set (List α))` is a `List.IsNonOverlappingSet` in the sense of
`PaperLib.Combinatorics.Words.NonOverlapping`. -/
theorem isNonOverlappingCode_iff_isNonOverlappingSet {n : ℕ} {C : Finset (List α)} :
    IsNonOverlappingCode n C ↔
      (∀ w ∈ C, w.length = n) ∧ List.IsNonOverlappingSet (C : Set (List α)) := by
  rw [isNonOverlappingCode_iff, isOverlapFreeCode_iff,
    List.isNonOverlappingSet_iff_bifixFree_and_crossBifixFree]
  refine and_congr_right fun hlen ↦ ?_
  constructor
  · intro hno
    have hcross : ∀ u ∈ (C : Set (List α)), ∀ v ∈ (C : Set (List α)),
        List.IsCrossBifixFree u v := by
      intro u hu v hv
      rw [Finset.mem_coe] at hu hv
      rw [List.isCrossBifixFree_iff_take_ne_drop, hlen u hu, hlen v hv, min_self]
      intro t ht
      rw [Finset.mem_Ico] at ht
      have hno_t := hno t ht.1 (by omega) u hu v hv
      rw [hasTOverlap_iff, hasDirectedOverlap_iff, hasDirectedOverlap_iff, hlen u hu, hlen v hv]
        at hno_t
      rw [not_or] at hno_t
      exact ⟨fun heq ↦ hno_t.1 ⟨ht.1, ht.2.le, ht.2.le, heq⟩,
        fun heq ↦ hno_t.2 ⟨ht.1, ht.2.le, ht.2.le, heq⟩⟩
    exact ⟨fun u hu ↦ List.isCrossBifixFree_self_iff_isBifixFree.mp (hcross u hu u hu), hcross⟩
  · rintro ⟨_, hcross⟩ t ht₁ ht₂ u hu v hv
    have hno := hcross u (Finset.mem_coe.mpr hu) v (Finset.mem_coe.mpr hv)
    rw [List.isCrossBifixFree_iff_take_ne_drop, hlen u hu, hlen v hv, min_self] at hno
    rw [hasTOverlap_iff, hasDirectedOverlap_iff, hasDirectedOverlap_iff, hlen u hu, hlen v hv]
    rcases eq_or_ne n 0 with rfl | hn
    · rintro (⟨_, _, _⟩ | ⟨_, _, _⟩) <;> omega
    · have hne := hno t (Finset.mem_Ico.mpr ⟨ht₁, by omega⟩)
      rintro (⟨_, _, _, heq⟩ | ⟨_, _, _, heq⟩)
      · exact hne.1 heq
      · exact hne.2 heq

/-- A block code `C ⊆ Σ^n` is `κ`-weakly mutually uncorrelated if it is
`(κ, n - 1)`-overlap-free. -/
def IsWeaklyMutuallyUncorrelated (n κ : ℕ) (C : Finset (List α)) : Prop :=
  IsOverlapFreeCode n κ (n - 1) C
lemma isWeaklyMutuallyUncorrelated_def (n κ : ℕ) (C : Finset (List α)) :
    IsWeaklyMutuallyUncorrelated n κ C = IsOverlapFreeCode n κ (n - 1) C := by rfl
@[simp, grind =] lemma isWeaklyMutuallyUncorrelated_iff {n κ : ℕ} {C : Finset (List α)} :
    IsWeaklyMutuallyUncorrelated n κ C ↔ IsOverlapFreeCode n κ (n - 1) C := by exact Iff.rfl
/-- Decidability of `IsWeaklyMutuallyUncorrelated`. -/
instance instDecidableIsWeaklyMutuallyUncorrelated [DecidableEq α] (n κ : ℕ)
    (C : Finset (List α)) : Decidable (IsWeaklyMutuallyUncorrelated n κ C) :=
  inferInstanceAs (Decidable (IsOverlapFreeCode n κ (n - 1) C))

/-- A block code `C ⊆ Σ^n` is simultaneously `(1, k)`- and `(n - k, n - 1)`-overlap-free. -/
def IsSimultaneousOverlapFreeCode (n k : ℕ) (C : Finset (List α)) : Prop :=
  IsOverlapFreeCode n 1 k C ∧ IsOverlapFreeCode n (n - k) (n - 1) C
lemma isSimultaneousOverlapFreeCode_def (n k : ℕ) (C : Finset (List α)) :
    IsSimultaneousOverlapFreeCode n k C =
      (IsOverlapFreeCode n 1 k C ∧ IsOverlapFreeCode n (n - k) (n - 1) C) := by rfl
@[simp, grind =] lemma isSimultaneousOverlapFreeCode_iff {n k : ℕ} {C : Finset (List α)} :
    IsSimultaneousOverlapFreeCode n k C ↔
      IsOverlapFreeCode n 1 k C ∧ IsOverlapFreeCode n (n - k) (n - 1) C := by exact Iff.rfl
/-- Decidability of `IsSimultaneousOverlapFreeCode`. -/
instance instDecidableIsSimultaneousOverlapFreeCode [DecidableEq α] (n k : ℕ)
    (C : Finset (List α)) : Decidable (IsSimultaneousOverlapFreeCode n k C) :=
  inferInstanceAs
    (Decidable (IsOverlapFreeCode n 1 k C ∧ IsOverlapFreeCode n (n - k) (n - 1) C))
/-- The empty code is simultaneously `(1, k)`- and `(n - k, n - 1)`-overlap-free. -/
lemma isSimultaneousOverlapFreeCode_empty (n k : ℕ) :
    IsSimultaneousOverlapFreeCode n k (∅ : Finset (List α)) :=
  ⟨isOverlapFreeCode_empty n 1 k, isOverlapFreeCode_empty n (n - k) (n - 1)⟩
/-- Transport of `IsSimultaneousOverlapFreeCode` along an alphabet equivalence `e : α ≃ β`. -/
lemma isSimultaneousOverlapFreeCode_map_equiv (e : α ≃ β) {n k : ℕ}
    {C : Finset (List α)} :
    IsSimultaneousOverlapFreeCode n k (C.map (listMapEmbedding e.toEmbedding)) ↔
      IsSimultaneousOverlapFreeCode n k C := by
  simp only [isSimultaneousOverlapFreeCode_iff, isOverlapFreeCode_map_equiv]

/-- A `(t₁, t₂)`-overlap-free block code `C ⊆ Σ^n` is maximal if inserting any new word `w ∈ Σ^n`
violates the `(t₁, t₂)`-overlap-free property. -/
@[expose] def IsMaximalOverlapFreeCode [Fintype α] [DecidableEq α] (n t₁ t₂ : ℕ)
    (C : Finset (List α)) : Prop :=
  IsOverlapFreeCode n t₁ t₂ C ∧
    ∀ w ∈ List.wordsOfLength α n, w ∉ C → ¬ IsOverlapFreeCode n t₁ t₂ (insert w C)
lemma isMaximalOverlapFreeCode_def [Fintype α] [DecidableEq α] (n t₁ t₂ : ℕ)
    (C : Finset (List α)) :
    IsMaximalOverlapFreeCode n t₁ t₂ C = (IsOverlapFreeCode n t₁ t₂ C ∧
      ∀ w ∈ List.wordsOfLength α n, w ∉ C → ¬ IsOverlapFreeCode n t₁ t₂ (insert w C)) := rfl
@[simp, grind =] lemma isMaximalOverlapFreeCode_iff [Fintype α] [DecidableEq α]
    {n t₁ t₂ : ℕ} {C : Finset (List α)} :
    IsMaximalOverlapFreeCode n t₁ t₂ C ↔ IsOverlapFreeCode n t₁ t₂ C ∧
      ∀ w ∈ List.wordsOfLength α n, w ∉ C → ¬ IsOverlapFreeCode n t₁ t₂ (insert w C) :=
  Iff.rfl

/-- A `(t₁, t₂)`-overlap-free block code `C ⊆ Σ^n` is expandable if there exists a word
`w ∈ Σ^n \ C` such that `insert w C` remains `(t₁, t₂)`-overlap-free. -/
@[expose] def IsExpandableOverlapFreeCode [Fintype α] [DecidableEq α] (n t₁ t₂ : ℕ)
    (C : Finset (List α)) : Prop :=
  IsOverlapFreeCode n t₁ t₂ C ∧
    ∃ w ∈ List.wordsOfLength α n, w ∉ C ∧ IsOverlapFreeCode n t₁ t₂ (insert w C)
lemma isExpandableOverlapFreeCode_def [Fintype α] [DecidableEq α] (n t₁ t₂ : ℕ)
    (C : Finset (List α)) :
    IsExpandableOverlapFreeCode n t₁ t₂ C = (IsOverlapFreeCode n t₁ t₂ C ∧
      ∃ w ∈ List.wordsOfLength α n, w ∉ C ∧ IsOverlapFreeCode n t₁ t₂ (insert w C)) := rfl
@[simp, grind =] lemma isExpandableOverlapFreeCode_iff [Fintype α] [DecidableEq α]
    {n t₁ t₂ : ℕ} {C : Finset (List α)} :
    IsExpandableOverlapFreeCode n t₁ t₂ C ↔ IsOverlapFreeCode n t₁ t₂ C ∧
      ∃ w ∈ List.wordsOfLength α n, w ∉ C ∧ IsOverlapFreeCode n t₁ t₂ (insert w C) :=
  Iff.rfl

/-- A `(t₁, t₂)`-overlap-free code `C` is non-expandable if and only if it is maximal. -/
lemma not_isExpandableOverlapFreeCode_iff_isMaximalOverlapFreeCode [Fintype α] [DecidableEq α]
    {n t₁ t₂ : ℕ} {C : Finset (List α)} (hC : IsOverlapFreeCode n t₁ t₂ C) :
    ¬ IsExpandableOverlapFreeCode n t₁ t₂ C ↔ IsMaximalOverlapFreeCode n t₁ t₂ C := by
  simp only [isExpandableOverlapFreeCode_iff, isMaximalOverlapFreeCode_iff, hC, true_and,
    not_exists, not_and]

end Overlaps

/-! ### 2. Maximum code sizes `S_{t₁}^{t₂}(q, n)` and simultaneous maximum size -/

section MaxOverlapFreeSize
variable {α : Type*}

/-- The finite family of all `(t₁, t₂)`-overlap-free codes of block length `n` over `α`. -/
def overlapFreeCodes (α : Type*) [Fintype α] [DecidableEq α] (n t₁ t₂ : ℕ) :
    Finset (Finset (List α)) :=
  (List.wordsOfLength α n).powerset.filter (IsOverlapFreeCode n t₁ t₂)
lemma overlapFreeCodes_def (α : Type*) [Fintype α] [DecidableEq α] (n t₁ t₂ : ℕ) :
    overlapFreeCodes α n t₁ t₂ =
      (List.wordsOfLength α n).powerset.filter (IsOverlapFreeCode n t₁ t₂) := by rfl
@[simp, grind =] lemma mem_overlapFreeCodes [Fintype α] [DecidableEq α] {n t₁ t₂ : ℕ}
    {C : Finset (List α)} :
    C ∈ overlapFreeCodes α n t₁ t₂ ↔ IsOverlapFreeCode n t₁ t₂ C := by
  rw [overlapFreeCodes_def, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  intro hC w hw; exact List.mem_wordsOfLength.mpr (hC.1 w hw)
/-- The empty code belongs to `overlapFreeCodes α n t₁ t₂`. -/
lemma empty_mem_overlapFreeCodes (α : Type*) [Fintype α] [DecidableEq α] (n t₁ t₂ : ℕ) :
    ∅ ∈ overlapFreeCodes α n t₁ t₂ := mem_overlapFreeCodes.mpr (isOverlapFreeCode_empty n t₁ t₂)
/-- The family `overlapFreeCodes α n t₁ t₂` is always nonempty. -/
lemma overlapFreeCodes_nonempty (α : Type*) [Fintype α] [DecidableEq α] (n t₁ t₂ : ℕ) :
    (overlapFreeCodes α n t₁ t₂).Nonempty := ⟨∅, empty_mem_overlapFreeCodes α n t₁ t₂⟩

/-- The maximum size $S_{t_1}^{t_2}(q, n)$ of a `(t₁, t₂)`-overlap-free code of length `n` over an
alphabet of size `q`. -/
def maxOverlapFreeSize (t₁ t₂ q n : ℕ) : ℕ :=
  ((overlapFreeCodes (Fin q) n t₁ t₂).image Finset.card).max'
    ((overlapFreeCodes_nonempty (Fin q) n t₁ t₂).image Finset.card)
lemma maxOverlapFreeSize_def (t₁ t₂ q n : ℕ) :
    maxOverlapFreeSize t₁ t₂ q n =
      ((overlapFreeCodes (Fin q) n t₁ t₂).image Finset.card).max'
        ((overlapFreeCodes_nonempty (Fin q) n t₁ t₂).image Finset.card) := by rfl

/-- Every `(t₁, t₂)`-overlap-free code `C` of length `n` over a `q`-letter alphabet `α` has
cardinality at most `maxOverlapFreeSize t₁ t₂ q n`. -/
lemma card_le_maxOverlapFreeSize [Fintype α] {n t₁ t₂ q : ℕ} (hq : Fintype.card α = q)
    {C : Finset (List α)} (hC : IsOverlapFreeCode n t₁ t₂ C) :
    C.card ≤ maxOverlapFreeSize t₁ t₂ q n := by
  let e : α ≃ Fin q := Fintype.equivFinOfCardEq hq
  have hC' : C.map (listMapEmbedding e.toEmbedding) ∈ overlapFreeCodes (Fin q) n t₁ t₂ :=
    mem_overlapFreeCodes.mpr ((isOverlapFreeCode_map_equiv e).mpr hC)
  rw [← Finset.card_map (listMapEmbedding e.toEmbedding), maxOverlapFreeSize_def]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem Finset.card hC')

/-- Over any `q`-letter alphabet `α`, there exists a `(t₁, t₂)`-overlap-free code `C` of length `n`
attaining `C.card = maxOverlapFreeSize t₁ t₂ q n`. -/
lemma exists_isOverlapFreeCode_card_eq_maxOverlapFreeSize [Fintype α] (n t₁ t₂ : ℕ) {q : ℕ}
    (hq : Fintype.card α = q) :
    ∃ C : Finset (List α),
      IsOverlapFreeCode n t₁ t₂ C ∧ C.card = maxOverlapFreeSize t₁ t₂ q n := by
  let e : Fin q ≃ α := (Fintype.equivFinOfCardEq hq).symm
  have hmem := Finset.max'_mem ((overlapFreeCodes (Fin q) n t₁ t₂).image Finset.card)
    ((overlapFreeCodes_nonempty (Fin q) n t₁ t₂).image Finset.card)
  rcases Finset.mem_image.mp hmem with ⟨C₀, hC₀, hcard₀⟩; rw [mem_overlapFreeCodes] at hC₀
  refine ⟨C₀.map (listMapEmbedding e.toEmbedding), (isOverlapFreeCode_map_equiv e).mpr hC₀, ?_⟩
  rw [Finset.card_map, hcard₀, maxOverlapFreeSize_def]

/-- Every `(t₁, t₂)`-overlap-free code `C` of length `n` over `α` attaining the maximum size
`maxOverlapFreeSize t₁ t₂ (Fintype.card α) n` is maximal (non-expandable). -/
lemma isMaximalOverlapFreeCode_of_card_eq_maxOverlapFreeSize [Fintype α] [DecidableEq α]
    {n t₁ t₂ : ℕ} {C : Finset (List α)} (hC : IsOverlapFreeCode n t₁ t₂ C)
    (hcard : C.card = maxOverlapFreeSize t₁ t₂ (Fintype.card α) n) :
    IsMaximalOverlapFreeCode n t₁ t₂ C := by
  refine ⟨hC, fun w _ hw hins ↦ ?_⟩
  have hle := card_le_maxOverlapFreeSize (α := α) rfl hins
  rw [Finset.card_insert_of_notMem hw, ← hcard] at hle; omega

/-- Narrowing the forbidden overlap interval `[t₁', t₂'] ⊆ [t₁, t₂]` can only increase or preserve
`maxOverlapFreeSize`. -/
lemma maxOverlapFreeSize_anti_interval {t₁ t₂ t₁' t₂' : ℕ} (h₁ : t₁ ≤ t₁') (h₂ : t₂' ≤ t₂)
    (q n : ℕ) : maxOverlapFreeSize t₁ t₂ q n ≤ maxOverlapFreeSize t₁' t₂' q n := by
  obtain ⟨C, hC, hcard⟩ :=
    exists_isOverlapFreeCode_card_eq_maxOverlapFreeSize (α := Fin q) n t₁ t₂ (Fintype.card_fin q)
  rw [← hcard]; exact card_le_maxOverlapFreeSize (Fintype.card_fin q) (hC.mono_interval h₁ h₂)

/-- Every `(t₁, t₂)`-overlap-free code of length `n` over a `q`-letter alphabet has size at most
`q ^ n`, so `maxOverlapFreeSize t₁ t₂ q n ≤ q ^ n`. -/
lemma maxOverlapFreeSize_le_pow (t₁ t₂ q n : ℕ) : maxOverlapFreeSize t₁ t₂ q n ≤ q ^ n := by
  obtain ⟨C, hC, hcard⟩ :=
    exists_isOverlapFreeCode_card_eq_maxOverlapFreeSize (α := Fin q) n t₁ t₂ (Fintype.card_fin q)
  rw [← hcard]
  have hsub : C ⊆ List.wordsOfLength (Fin q) n :=
    fun w hw ↦ List.mem_wordsOfLength.mpr (hC.1 w hw)
  exact (Finset.card_le_card hsub).trans (by simp [List.card_wordsOfLength])

/-- The finite family of all codes of length `n` over `α` that are simultaneously `(1, k)`- and
`(n - k, n - 1)`-overlap-free. -/
def simultaneousOverlapFreeCodes (α : Type*) [Fintype α] [DecidableEq α] (n k : ℕ) :
    Finset (Finset (List α)) :=
  (List.wordsOfLength α n).powerset.filter (IsSimultaneousOverlapFreeCode n k)
lemma simultaneousOverlapFreeCodes_def (α : Type*) [Fintype α] [DecidableEq α] (n k : ℕ) :
    simultaneousOverlapFreeCodes α n k =
      (List.wordsOfLength α n).powerset.filter (IsSimultaneousOverlapFreeCode n k) := by rfl
@[simp, grind =] lemma mem_simultaneousOverlapFreeCodes [Fintype α] [DecidableEq α] {n k : ℕ}
    {C : Finset (List α)} :
    C ∈ simultaneousOverlapFreeCodes α n k ↔ IsSimultaneousOverlapFreeCode n k C := by
  rw [simultaneousOverlapFreeCodes_def, Finset.mem_filter, Finset.mem_powerset,
    and_iff_right_iff_imp]
  intro hC w hw; exact List.mem_wordsOfLength.mpr (hC.1.1 w hw)
/-- The empty code belongs to `simultaneousOverlapFreeCodes α n k`. -/
lemma empty_mem_simultaneousOverlapFreeCodes (α : Type*) [Fintype α] [DecidableEq α]
    (n k : ℕ) : ∅ ∈ simultaneousOverlapFreeCodes α n k :=
  mem_simultaneousOverlapFreeCodes.mpr (isSimultaneousOverlapFreeCode_empty n k)
/-- The family `simultaneousOverlapFreeCodes α n k` is always nonempty. -/
lemma simultaneousOverlapFreeCodes_nonempty (α : Type*) [Fintype α] [DecidableEq α] (n k : ℕ) :
    (simultaneousOverlapFreeCodes α n k).Nonempty :=
  ⟨∅, empty_mem_simultaneousOverlapFreeCodes α n k⟩

/-- The maximum size of a code of length `n` over a `q`-letter alphabet that is simultaneously
`(1, k)`- and `(n - k, n - 1)`-overlap-free. -/
def maxSimultaneousOverlapFreeSize (k q n : ℕ) : ℕ :=
  ((simultaneousOverlapFreeCodes (Fin q) n k).image Finset.card).max'
    ((simultaneousOverlapFreeCodes_nonempty (Fin q) n k).image Finset.card)
lemma maxSimultaneousOverlapFreeSize_def (k q n : ℕ) :
    maxSimultaneousOverlapFreeSize k q n =
      ((simultaneousOverlapFreeCodes (Fin q) n k).image Finset.card).max'
        ((simultaneousOverlapFreeCodes_nonempty (Fin q) n k).image Finset.card) := by rfl

/-- Every simultaneously `(1, k)`- and `(n - k, n - 1)`-overlap-free code `C` of length `n` over a
`q`-letter alphabet `α` has cardinality at most `maxSimultaneousOverlapFreeSize k q n`. -/
lemma card_le_maxSimultaneousOverlapFreeSize [Fintype α] {n k q : ℕ} (hq : Fintype.card α = q)
    {C : Finset (List α)} (hC : IsSimultaneousOverlapFreeCode n k C) :
    C.card ≤ maxSimultaneousOverlapFreeSize k q n := by
  let e : α ≃ Fin q := Fintype.equivFinOfCardEq hq
  have hC' : C.map (listMapEmbedding e.toEmbedding) ∈ simultaneousOverlapFreeCodes (Fin q) n k :=
    mem_simultaneousOverlapFreeCodes.mpr ((isSimultaneousOverlapFreeCode_map_equiv e).mpr hC)
  rw [← Finset.card_map (listMapEmbedding e.toEmbedding), maxSimultaneousOverlapFreeSize_def]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem Finset.card hC')

/-- Over any `q`-letter alphabet `α`, there exists a simultaneously `(1, k)`- and
`(n - k, n - 1)`-overlap-free code `C` of length `n` attaining
`C.card = maxSimultaneousOverlapFreeSize k q n`. -/
lemma exists_isSimultaneousOverlapFreeCode_card_eq [Fintype α] (n k : ℕ) {q : ℕ}
    (hq : Fintype.card α = q) :
    ∃ C : Finset (List α),
      IsSimultaneousOverlapFreeCode n k C ∧
        C.card = maxSimultaneousOverlapFreeSize k q n := by
  let e : Fin q ≃ α := (Fintype.equivFinOfCardEq hq).symm
  have hmem := Finset.max'_mem ((simultaneousOverlapFreeCodes (Fin q) n k).image Finset.card)
    ((simultaneousOverlapFreeCodes_nonempty (Fin q) n k).image Finset.card)
  rcases Finset.mem_image.mp hmem with ⟨C₀, hC₀, hcard₀⟩
  rw [mem_simultaneousOverlapFreeCodes] at hC₀
  refine ⟨C₀.map (listMapEmbedding e.toEmbedding),
    (isSimultaneousOverlapFreeCode_map_equiv e).mpr hC₀, ?_⟩
  rw [Finset.card_map, hcard₀, maxSimultaneousOverlapFreeSize_def]

end MaxOverlapFreeSize

/-! ### 3. Word-set concatenation, powers, prefixes, and suffixes -/

section WordSetOperations
variable {α : Type*}

section Concatenation
variable [DecidableEq α]

/-- Concatenation $LR = \{u ++ v \mid u \in L,\; v \in R\}$ of two finite sets of words. -/
@[expose] def wordSetMul (L R : Finset (List α)) : Finset (List α) :=
  (L ×ˢ R).image (fun p ↦ p.1 ++ p.2)
lemma wordSetMul_def (L R : Finset (List α)) :
    wordSetMul L R = (L ×ˢ R).image (fun p ↦ p.1 ++ p.2) := by rfl
@[simp, grind =] lemma mem_wordSetMul {L R : Finset (List α)} {w : List α} :
    w ∈ wordSetMul L R ↔ ∃ u ∈ L, ∃ v ∈ R, u ++ v = w := by
  simp only [wordSetMul_def, Finset.mem_image, Finset.mem_product, Prod.exists]; aesop
@[simp] lemma wordSetMul_empty (L : Finset (List α)) : wordSetMul L ∅ = ∅ := by
  simp [wordSetMul_def]
@[simp] lemma empty_wordSetMul (R : Finset (List α)) : wordSetMul ∅ R = ∅ := by
  simp [wordSetMul_def]
@[simp] lemma wordSetMul_singleton_nil (L : Finset (List α)) : wordSetMul L {[]} = L := by
  ext w; simp
@[simp] lemma singleton_nil_wordSetMul (R : Finset (List α)) : wordSetMul {[]} R = R := by
  ext w; simp
lemma wordSetMul_nonempty {L R : Finset (List α)} (hL : L.Nonempty) (hR : R.Nonempty) :
    (wordSetMul L R).Nonempty := by
  rcases hL with ⟨u, hu⟩; rcases hR with ⟨v, hv⟩
  exact ⟨u ++ v, mem_wordSetMul.mpr ⟨u, hu, v, hv, rfl⟩⟩

/-- Associativity of finite word-set concatenation: `(LM)R = L(MR)`. -/
lemma wordSetMul_assoc (L M R : Finset (List α)) :
    wordSetMul (wordSetMul L M) R = wordSetMul L (wordSetMul M R) := by
  ext w; simp only [mem_wordSetMul]; constructor
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, z, hz, rfl⟩
    exact ⟨u, hu, v ++ z, ⟨v, hv, z, hz, rfl⟩, (List.append_assoc u v z).symm⟩
  · rintro ⟨u, hu, _, ⟨v, hv, z, hz, rfl⟩, rfl⟩
    exact ⟨u ++ v, ⟨u, hu, v, hv, rfl⟩, z, hz, List.append_assoc u v z⟩

lemma wordSetMul_subset {L₁ L₂ R₁ R₂ : Finset (List α)} (hL : L₁ ⊆ L₂) (hR : R₁ ⊆ R₂) :
    wordSetMul L₁ R₁ ⊆ wordSetMul L₂ R₂ := by
  intro w hw; rcases mem_wordSetMul.mp hw with ⟨u, hu, v, hv, rfl⟩
  exact mem_wordSetMul.mpr ⟨u, hL hu, v, hR hv, rfl⟩
lemma wordSetMul_union_left (L₁ L₂ R : Finset (List α)) :
    wordSetMul (L₁ ∪ L₂) R = wordSetMul L₁ R ∪ wordSetMul L₂ R := by
  ext w; simp only [mem_wordSetMul, Finset.mem_union]; aesop
lemma wordSetMul_union_right (L R₁ R₂ : Finset (List α)) :
    wordSetMul L (R₁ ∪ R₂) = wordSetMul L R₁ ∪ wordSetMul L R₂ := by
  ext w; simp only [mem_wordSetMul, Finset.mem_union]; aesop
lemma wordSetMul_biUnion_left {ι : Type*} (s : Finset ι)
    (f : ι → Finset (List α)) (R : Finset (List α)) :
    wordSetMul (s.biUnion f) R = s.biUnion (fun i ↦ wordSetMul (f i) R) := by
  ext w; simp only [mem_wordSetMul, Finset.mem_biUnion]; aesop
lemma wordSetMul_biUnion_right {ι : Type*} (L : Finset (List α))
    (s : Finset ι) (f : ι → Finset (List α)) :
    wordSetMul L (s.biUnion f) = s.biUnion (fun i ↦ wordSetMul L (f i)) := by
  ext w; simp only [mem_wordSetMul, Finset.mem_biUnion]; aesop
lemma card_wordSetMul_le (L R : Finset (List α)) :
    (wordSetMul L R).card ≤ L.card * R.card := by
  rw [wordSetMul_def, ← Finset.card_product]; exact Finset.card_image_le

/-- If word concatenation `(u, v) ↦ u ++ v` is injective on `L ×ˢ R`, then
`(wordSetMul L R).card = L.card * R.card`. -/
lemma card_wordSetMul_of_unique {L R : Finset (List α)}
    (hinj : Set.InjOn (fun p : List α × List α ↦ p.1 ++ p.2) (L ×ˢ R : Finset _)) :
    (wordSetMul L R).card = L.card * R.card := by
  rw [wordSetMul_def, Finset.card_image_of_injOn hinj, Finset.card_product]

/-- Every word in `wordSetMul L R` has length `a + b` when all words in `L` have length `a` and all
words in `R` have length `b`. -/
lemma length_of_mem_wordSetMul {L R : Finset (List α)} {a b : ℕ}
    (hL : ∀ u ∈ L, u.length = a) (hR : ∀ v ∈ R, v.length = b)
    {w : List α} (hw : w ∈ wordSetMul L R) : w.length = a + b := by
  rcases mem_wordSetMul.mp hw with ⟨u, hu, v, hv, rfl⟩
  rw [List.length_append, hL u hu, hR v hv]

/-- Fixed-length concatenation is uniquely factorizable: if all words in `L` have length `a`, then
`(wordSetMul L R).card = L.card * R.card`. -/
lemma card_wordSetMul_of_length {L R : Finset (List α)} {a : ℕ}
    (hL : ∀ u ∈ L, u.length = a) : (wordSetMul L R).card = L.card * R.card := by
  refine card_wordSetMul_of_unique ?_
  intro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq; dsimp only at heq
  rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
  have h₁ : (u₁ ++ v₁).take a = u₁ := by rw [← hL u₁ hp₁.1, List.take_left]
  have h₂ : (u₂ ++ v₂).take a = u₂ := by rw [← hL u₂ hp₂.1, List.take_left]
  have hu : u₁ = u₂ := h₁.symm.trans ((congrArg (List.take a) heq).trans h₂)
  subst hu; exact Prod.ext rfl (List.append_cancel_left heq)

/-- Iterated concatenation $L^m$ of a finite word set `L` with itself `m` times. -/
def wordSetPow (L : Finset (List α)) : ℕ → Finset (List α)
  | 0 => {[]}
  | m + 1 => wordSetMul (wordSetPow L m) L
@[simp, grind =] lemma wordSetPow_zero (L : Finset (List α)) : wordSetPow L 0 = {[]} := by rfl
@[simp, grind =] lemma wordSetPow_succ (L : Finset (List α)) (m : ℕ) :
    wordSetPow L (m + 1) = wordSetMul (wordSetPow L m) L := by rfl
/-- The first concatenation power `L^1` equals `L`. -/
lemma wordSetPow_one (L : Finset (List α)) : wordSetPow L 1 = L :=
  singleton_nil_wordSetMul L

/-- If all words in `L` have length `a`, every word in `wordSetPow L m` has length `m * a`. -/
lemma length_of_mem_wordSetPow {L : Finset (List α)} {a : ℕ}
    (hL : ∀ u ∈ L, u.length = a) (m : ℕ) {w : List α} (hw : w ∈ wordSetPow L m) :
    w.length = m * a := by
  induction m generalizing w with
  | zero => rw [wordSetPow_zero, Finset.mem_singleton] at hw; simp [hw]
  | succ m ih =>
    rw [wordSetPow_succ] at hw
    rw [length_of_mem_wordSetMul (fun u hu ↦ ih hu) hL hw, Nat.succ_mul]

/-- If all words in `L` have length `a`, `(wordSetPow L m).card = L.card ^ m`. -/
lemma card_wordSetPow_of_length {L : Finset (List α)} {a : ℕ}
    (hL : ∀ u ∈ L, u.length = a) (m : ℕ) : (wordSetPow L m).card = L.card ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [wordSetPow_succ,
      card_wordSetMul_of_length (fun u hu ↦ length_of_mem_wordSetPow hL m hu), ih, pow_succ]

/-- The `m`-th concatenation power of the alphabet `Σ^1` equals `Σ^m`. -/
lemma wordSetPow_wordsOfLength_one [Fintype α] (m : ℕ) :
    wordSetPow (List.wordsOfLength α 1) m = List.wordsOfLength α m := by
  induction m with
  | zero => ext w; simp [List.mem_wordsOfLength]
  | succ m ih =>
    ext w; rw [wordSetPow_succ, ih, mem_wordSetMul, List.mem_wordsOfLength]
    refine ⟨fun ⟨u, hu, v, hv, h⟩ ↦ ?_, fun hw ↦ ⟨w.take m, ?_, w.drop m, ?_,
      List.take_append_drop m w⟩⟩
    · subst h; rw [List.mem_wordsOfLength] at hu hv; rw [List.length_append, hu, hv]
    · rw [List.mem_wordsOfLength, List.length_take_of_le (by omega)]
    · rw [List.mem_wordsOfLength, List.length_drop, hw, Nat.add_sub_cancel_left]

/-- Ordered concatenation product $S_1 S_2 \cdots S_r$ of a list of finite word sets. -/
def wordListProd (sets : List (Finset (List α))) : Finset (List α) :=
  sets.foldr wordSetMul {[]}
lemma wordListProd_def (sets : List (Finset (List α))) :
    wordListProd sets = sets.foldr wordSetMul {[]} := by rfl
@[simp, grind =] lemma wordListProd_nil :
    wordListProd ([] : List (Finset (List α))) = {[]} := by rfl
@[simp, grind =] lemma wordListProd_cons (S : Finset (List α))
    (sets : List (Finset (List α))) :
    wordListProd (S :: sets) = wordSetMul S (wordListProd sets) := by rfl
/-- The ordered product of a singleton list `[S]` equals `S`. -/
lemma wordListProd_singleton (S : Finset (List α)) :
    wordListProd [S] = S := wordSetMul_singleton_nil S
/-- Ordered concatenation product distributes over list append. -/
lemma wordListProd_append (s₁ s₂ : List (Finset (List α))) :
    wordListProd (s₁ ++ s₂) = wordSetMul (wordListProd s₁) (wordListProd s₂) := by
  induction s₁ with
  | nil => simp
  | cons S s₁ ih => simp only [List.cons_append, wordListProd_cons, ih, wordSetMul_assoc]
lemma length_of_mem_wordListProd {sets : List (Finset (List α))} {lengths : List ℕ}
    (h : List.Forall₂ (fun S a ↦ ∀ u ∈ S, u.length = a) sets lengths)
    {w : List α} (hw : w ∈ wordListProd sets) : w.length = lengths.sum := by
  induction h generalizing w with
  | nil => rw [wordListProd_nil, Finset.mem_singleton] at hw; simp [hw]
  | @cons S a sets lengths hS _ ih =>
    rw [wordListProd_cons] at hw
    rw [List.sum_cons, length_of_mem_wordSetMul hS (fun u hu ↦ ih hu) hw]
lemma card_wordListProd_of_lengths {sets : List (Finset (List α))} {lengths : List ℕ}
    (h : List.Forall₂ (fun S a ↦ ∀ u ∈ S, u.length = a) sets lengths) :
    (wordListProd sets).card = (sets.map Finset.card).prod := by
  induction h with
  | nil => simp
  | @cons S a sets lengths hS _ ih =>
    rw [wordListProd_cons, List.map_cons, List.prod_cons, card_wordSetMul_of_length hS, ih]
end Concatenation

/-- Word `x` occurs as a prefix of some word in `X`. -/
@[expose] def IsPrefixIn (x : List α) (X : Finset (List α)) : Prop := ∃ w ∈ X, x <+: w
lemma isPrefixIn_def (x : List α) (X : Finset (List α)) :
    IsPrefixIn x X = (∃ w ∈ X, x <+: w) := rfl
@[simp, grind =] lemma isPrefixIn_iff {x : List α} {X : Finset (List α)} :
    IsPrefixIn x X ↔ ∃ w ∈ X, x <+: w := Iff.rfl

/-- Word `x` occurs as a suffix of some word in `X`. -/
@[expose] def IsSuffixIn (x : List α) (X : Finset (List α)) : Prop := ∃ w ∈ X, x <:+ w
lemma isSuffixIn_def (x : List α) (X : Finset (List α)) :
    IsSuffixIn x X = (∃ w ∈ X, x <:+ w) := rfl
@[simp, grind =] lemma isSuffixIn_iff {x : List α} {X : Finset (List α)} :
    IsSuffixIn x X ↔ ∃ w ∈ X, x <:+ w := Iff.rfl

/-- Word `x` occurs as a nonempty proper prefix of some word in `X`. -/
@[expose] def IsProperPrefixIn (x : List α) (X : Finset (List α)) : Prop :=
  x ≠ [] ∧ ∃ w ∈ X, x <+: w ∧ x ≠ w
lemma isProperPrefixIn_def (x : List α) (X : Finset (List α)) :
    IsProperPrefixIn x X = (x ≠ [] ∧ ∃ w ∈ X, x <+: w ∧ x ≠ w) := rfl
@[simp, grind =] lemma isProperPrefixIn_iff {x : List α} {X : Finset (List α)} :
    IsProperPrefixIn x X ↔ x ≠ [] ∧ ∃ w ∈ X, x <+: w ∧ x ≠ w := Iff.rfl

/-- Word `x` occurs as a nonempty proper suffix of some word in `X`. -/
@[expose] def IsProperSuffixIn (x : List α) (X : Finset (List α)) : Prop :=
  x ≠ [] ∧ ∃ w ∈ X, x <:+ w ∧ x ≠ w
lemma isProperSuffixIn_def (x : List α) (X : Finset (List α)) :
    IsProperSuffixIn x X = (x ≠ [] ∧ ∃ w ∈ X, x <:+ w ∧ x ≠ w) := rfl
@[simp, grind =] lemma isProperSuffixIn_iff {x : List α} {X : Finset (List α)} :
    IsProperSuffixIn x X ↔ x ≠ [] ∧ ∃ w ∈ X, x <:+ w ∧ x ≠ w := Iff.rfl
lemma IsProperPrefixIn.mono {x : List α} {X Y : Finset (List α)}
    (h : IsProperPrefixIn x X) (hXY : X ⊆ Y) : IsProperPrefixIn x Y :=
  ⟨h.1, let ⟨w, hw, hpre, hne⟩ := h.2; ⟨w, hXY hw, hpre, hne⟩⟩
lemma IsProperSuffixIn.mono {x : List α} {X Y : Finset (List α)}
    (h : IsProperSuffixIn x X) (hXY : X ⊆ Y) : IsProperSuffixIn x Y :=
  ⟨h.1, let ⟨w, hw, hsuf, hne⟩ := h.2; ⟨w, hXY hw, hsuf, hne⟩⟩
end WordSetOperations

/-! ### 4. Fimmel--Stanovnik partition families `(L_i, R_i)` -/

section LRFamily

/-- A Fimmel--Stanovnik partition family `(L_i, R_i)_{1 ≤ i ≤ k}` over a finite alphabet `α`:
- `L 1` and `R 1` are disjoint nonempty sets partitioning `Σ^1 = List.wordsOfLength α 1`;
- for each `2 ≤ i ≤ k`, `L i` and `R i` are disjoint sets partitioning
  `⋃_{1 ≤ j ≤ i - 1} L_j R_{i - j}`. -/
structure LRFamily (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) where
  /-- Left sets `L_i` of the family. -/
  L : ℕ → Finset (List α)
  /-- Right sets `R_i` of the family. -/
  R : ℕ → Finset (List α)
  /-- `L_1` is nonempty whenever `1 ≤ k`. -/
  L_one_nonempty : 1 ≤ k → (L 1).Nonempty
  /-- `R_1` is nonempty whenever `1 ≤ k`. -/
  R_one_nonempty : 1 ≤ k → (R 1).Nonempty
  /-- `L_1 ∪ R_1 = Σ^1` whenever `1 ≤ k`. -/
  union_one : 1 ≤ k → L 1 ∪ R 1 = List.wordsOfLength α 1
  /-- `L_i` and `R_i` are disjoint for all `1 ≤ i ≤ k`. -/
  disjoint_L_R : ∀ i, 1 ≤ i → i ≤ k → Disjoint (L i) (R i)
  /-- For `2 ≤ i ≤ k`, `L_i ∪ R_i = ⋃_{1 ≤ j ≤ i - 1} L_j R_{i - j}`. -/
  union_succ : ∀ i, 2 ≤ i → i ≤ k →
    L i ∪ R i = (Finset.Icc 1 (i - 1)).biUnion (fun j ↦ wordSetMul (L j) (R (i - j)))

variable {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}

/-- Every word in `F.L i ∪ F.R i` (`1 ≤ i ≤ k`) has length `i`. -/
lemma LRFamily.length_of_mem_union (F : LRFamily α k) {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ k)
    {w : List α} (hw : w ∈ F.L i ∪ F.R i) : w.length = i := by
  induction i using Nat.strongRecOn generalizing w with
  | ind i ih =>
    rcases eq_or_lt_of_le hi₁ with rfl | hgt
    · rw [F.union_one hi₂, List.mem_wordsOfLength] at hw; exact hw
    · rw [F.union_succ i hgt hi₂, Finset.mem_biUnion] at hw
      rcases hw with ⟨j, hj, hw⟩; rw [Finset.mem_Icc] at hj
      rcases mem_wordSetMul.mp hw with ⟨u, hu, v, hv, rfl⟩
      have hu_len := ih j (by omega) hj.1 (by omega) (Finset.mem_union_left _ hu)
      have hv_len := ih (i - j) (by omega) (by omega) (by omega) (Finset.mem_union_right _ hv)
      rw [List.length_append, hu_len, hv_len, Nat.add_sub_of_le (by omega)]

/-- Every word in `F.L i` (`1 ≤ i ≤ k`) has length `i`. -/
lemma LRFamily.length_of_mem_L (F : LRFamily α k) {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ k)
    {w : List α} (hw : w ∈ F.L i) : w.length = i :=
  F.length_of_mem_union hi₁ hi₂ (Finset.mem_union_left _ hw)
/-- Every word in `F.R i` (`1 ≤ i ≤ k`) has length `i`. -/
lemma LRFamily.length_of_mem_R (F : LRFamily α k) {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ k)
    {w : List α} (hw : w ∈ F.R i) : w.length = i :=
  F.length_of_mem_union hi₁ hi₂ (Finset.mem_union_right _ hw)

/-- For every `1 ≤ i ≤ k`, `F.L i ∪ F.R i` is nonempty. -/
lemma LRFamily.union_nonempty (F : LRFamily α k) {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ k) :
    (F.L i ∪ F.R i).Nonempty := by
  induction i with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hi₁ with h1 | hgt
    · obtain rfl : m = 0 := by omega
      exact (F.L_one_nonempty hi₂).mono Finset.subset_union_left
    · have hm₁ : 1 ≤ m := by omega
      rcases ih hm₁ (by omega) with ⟨u, hu⟩; rw [F.union_succ (m + 1) hgt hi₂]
      rcases Finset.mem_union.mp hu with huL | huR
      · rcases F.R_one_nonempty (by omega) with ⟨v, hv⟩
        refine ⟨u ++ v, Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm₁, by omega⟩, ?_⟩⟩
        rw [Nat.add_sub_cancel_left]; exact mem_wordSetMul.mpr ⟨u, huL, v, hv, rfl⟩
      · rcases F.L_one_nonempty (by omega) with ⟨v, hv⟩
        refine ⟨v ++ u, Finset.mem_biUnion.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm₁⟩, ?_⟩⟩
        rw [Nat.add_sub_cancel_right]; exact mem_wordSetMul.mpr ⟨v, hv, u, huR, rfl⟩

end LRFamily

end Papers.arxiv_2411_02899
