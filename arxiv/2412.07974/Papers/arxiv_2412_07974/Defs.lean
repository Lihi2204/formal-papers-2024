module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kupavskii, "Structure of non-trivial
   intersecting families", arXiv:2412.07974, https://arxiv.org/abs/2412.07974, DOI:
   https://doi.org/10.1090/proc/17238. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.KupavskiiZakharov
public import PaperLib.Combinatorics.SetFamily.MaximalIntersecting
public import PaperLib.Combinatorics.SetFamily.Shifting

/-!
# Core Definitions for Kupavskii's Structure Theorem for Non-Trivial Intersecting Families

This module defines the fundamental set-family operations used in Andrey Kupavskii,
*Structure of non-trivial intersecting families* (`arXiv:2412.07974`), on the canonical carrier
`Finset (Finset (Fin n))`, using `0 : Fin n` for `1 ∈ [n]` and 1-indexed intervals `finIcc n a b`
representing `[a, b] ∩ [n]`, together with complete API lemmas so downstream files never unfold
definitions.

## Main declarations

- `finIcc`: 1-indexed integer interval `[a, b]` inside `Fin n`.
- `avoid`, `link`: the standard families `ℱ(\bar x)` and `ℱ(x)`.
- `commonInter`, `IsMinimalCommonInter`: common intersection `⋂_{M ∈ ℳ} M` and minimality w.r.t.
  common intersection.
- `maxIntersectingWithAvoid`: the unique inclusion-maximal `k`-uniform intersecting family `ℱ'`
  with `ℱ'(\bar 1) = ℳ`.
- `IsSubfamilyUpToIso`: inclusion up to ground-set isomorphism.
- `slice`: the shifted-slice family `ℱ(S, [j])`.
- `familyT2`, `maxCrossIntersecting`, `familyF2`: the pair `(𝒯_2^s, ℱ_2^s)` of Lemma 2.2.
-/

namespace Papers.arxiv_2412_07974

open Finset

@[expose] public section

/-! ### 1-indexed intervals inside `Fin n` -/

/-- The 1-indexed interval `[a, b] ∩ [n]` inside `Fin n`, where `x : Fin n` corresponds to
`x.val + 1 ∈ [n]`. When `b < a`, this is `∅`, matching the paper's convention `[a, b] = ∅`. -/
def finIcc (n a b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ a ≤ x.val + 1 ∧ x.val + 1 ≤ b

lemma finIcc_def (n a b : ℕ) :
    finIcc n a b = Finset.univ.filter fun x : Fin n ↦ a ≤ x.val + 1 ∧ x.val + 1 ≤ b := by
  rw [finIcc]

@[simp]
lemma mem_finIcc {n a b : ℕ} {x : Fin n} :
    x ∈ finIcc n a b ↔ a ≤ x.val + 1 ∧ x.val + 1 ≤ b := by
  simp [finIcc]

lemma finIcc_eq_empty_of_gt {n a b : ℕ} (h : b < a) : finIcc n a b = ∅ := by
  ext x; simp; omega

lemma card_finIcc {n a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b + 1) (hbn : b ≤ n) :
    #(finIcc n a b) = b + 1 - a := by
  have heq : finIcc n a b = (Finset.Ico (a - 1) b).attach.map
      ⟨fun x ↦ ⟨x.1, by have := (Finset.mem_Ico.mp x.2).2; omega⟩,
        fun x y h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
    ext x
    simp only [mem_finIcc, mem_map, mem_attach, true_and, Subtype.exists, mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨x.val, ⟨by omega, by omega⟩, Fin.ext rfl⟩
    · rintro ⟨m, ⟨hm1, hm2⟩, hmx⟩
      have hv : m = x.val := congrArg Fin.val hmx
      omega
  rw [heq, card_map, card_attach, Nat.card_Ico]
  omega

lemma finIcc_subset_finIcc {n a₁ b₁ a₂ b₂ : ℕ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    finIcc n a₁ b₁ ⊆ finIcc n a₂ b₂ := by
  intro x hx; rw [mem_finIcc] at hx ⊢; omega

lemma disjoint_finIcc_of_lt {n a₁ b₁ a₂ b₂ : ℕ} (h : b₁ < a₂) :
    Disjoint (finIcc n a₁ b₁) (finIcc n a₂ b₂) := by
  rw [Finset.disjoint_left]; intro x hx1 hx2
  rw [mem_finIcc] at hx1 hx2; omega

lemma finIcc_union_finIcc {n a b c : ℕ} (hab : a ≤ b + 1) (hbc : b ≤ c) :
    finIcc n a b ∪ finIcc n (b + 1) c = finIcc n a c := by
  ext x; simp only [mem_union, mem_finIcc]; omega

lemma finIcc_sdiff_finIcc_left {n a b c : ℕ} (hab : a ≤ b + 1) :
    finIcc n a c \ finIcc n a b = finIcc n (b + 1) c := by
  ext x; simp only [mem_sdiff, mem_finIcc]; omega

lemma finIcc_inter_finIcc {n a₁ b₁ a₂ b₂ : ℕ} :
    finIcc n a₁ b₁ ∩ finIcc n a₂ b₂ = finIcc n (max a₁ a₂) (min b₁ b₂) := by
  ext x; simp only [mem_inter, mem_finIcc, max_le_iff, le_min_iff]; tauto

lemma finIcc_insert_succ {n a b : ℕ} (hab : a ≤ b + 1) (hbn : b + 1 ≤ n) :
    insert (⟨b, by omega⟩ : Fin n) (finIcc n a b) = finIcc n a (b + 1) := by
  ext x; simp only [mem_insert, mem_finIcc, Fin.ext_iff]; omega

lemma zero_notMem_finIcc {n a b : ℕ} (ha : 2 ≤ a) (hn : 0 < n) :
    (⟨0, hn⟩ : Fin n) ∉ finIcc n a b := by
  simp only [mem_finIcc]; omega

lemma finIcc_one_n (n : ℕ) : finIcc n 1 n = Finset.univ := by
  ext x; simp only [mem_finIcc, mem_univ, iff_true]; exact ⟨by omega, x.isLt⟩

lemma finIcc_two_n {n : ℕ} (hn : 0 < n) : finIcc n 2 n = Finset.univ.erase ⟨0, hn⟩ := by
  ext x
  simp only [mem_finIcc, mem_erase, mem_univ, and_true, ne_eq, Fin.ext_iff]
  have := x.isLt
  change (2 ≤ x.val + 1 ∧ x.val + 1 ≤ n) ↔ ¬ x.val = 0
  omega

/-! ### Standard `ℱ(\bar x)` and `ℱ(x)` sections -/

/-- The family `ℱ(\bar x) = {F ∈ ℱ | x ∉ F}` of sets in `ℱ` avoiding `x`. -/
def avoid {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  ℱ.filter (x ∉ ·)

/-- The link family `ℱ(x) = {F \ {x} | F ∈ ℱ, x ∈ F}`. -/
def link {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  (ℱ.filter (x ∈ ·)).image (·.erase x)

lemma avoid_def {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) (x : α) :
    avoid ℱ x = ℱ.filter (x ∉ ·) := by
  rw [avoid]

lemma link_def {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) (x : α) :
    link ℱ x = (ℱ.filter (x ∈ ·)).image (·.erase x) := by
  rw [link]

@[simp]
lemma mem_avoid {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)} {x : α} {A : Finset α} :
    A ∈ avoid ℱ x ↔ A ∈ ℱ ∧ x ∉ A := by
  simp [avoid]

@[simp]
lemma mem_link {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)} {x : α} {A : Finset α} :
    A ∈ link ℱ x ↔ x ∉ A ∧ insert x A ∈ ℱ := by
  simp only [link, mem_image, mem_filter]
  constructor
  · rintro ⟨F, ⟨hF, hxF⟩, rfl⟩
    exact ⟨notMem_erase x F, by rwa [insert_erase hxF]⟩
  · rintro ⟨hxA, hF⟩
    exact ⟨insert x A, ⟨hF, mem_insert_self x A⟩, erase_insert hxA⟩

lemma card_link {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) (x : α) :
    #(link ℱ x) = #{A ∈ ℱ | x ∈ A} := by
  rw [link, card_image_of_injOn]
  intro A₁ hA₁ A₂ hA₂ hEq
  dsimp only at hEq
  rw [← insert_erase (mem_filter.mp (mem_coe.mp hA₁)).2,
    ← insert_erase (mem_filter.mp (mem_coe.mp hA₂)).2, hEq]

lemma card_avoid_add_card_link {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) (x : α) :
    #(avoid ℱ x) + #(link ℱ x) = #ℱ := by
  rw [avoid, card_link, add_comm]
  exact card_filter_add_card_filter_not (s := ℱ) (x ∈ ·)

lemma sized_avoid {α : Type*} [DecidableEq α] {k : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized k) (x : α) :
    (avoid ℱ x : Set (Finset α)).Sized k := by
  intro A hA; exact hℱ (mem_avoid.mp hA).1

lemma sized_link {α : Type*} [DecidableEq α] {k : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized k) (x : α) :
    (link ℱ x : Set (Finset α)).Sized (k - 1) := by
  intro A hA
  obtain ⟨hxA, hF⟩ := mem_link.mp hA
  have hcard := hℱ hF
  rw [card_insert_of_notMem hxA] at hcard
  omega

lemma crossIntersecting_link_avoid {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}
    (hint : (ℱ : Set (Finset α)).Intersecting) (x : α) :
    Set.CrossIntersecting (link ℱ x : Set (Finset α)) (avoid ℱ x : Set (Finset α)) := by
  intro A hA B hB hdisj
  obtain ⟨_, hAF⟩ := mem_link.mp hA
  obtain ⟨hBF, hxB⟩ := mem_avoid.mp hB
  exact hint hAF hBF (disjoint_insert_left.mpr ⟨hxB, hdisj⟩)

lemma intersecting_avoid {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}
    (hint : (ℱ : Set (Finset α)).Intersecting) (x : α) :
    (avoid ℱ x : Set (Finset α)).Intersecting :=
  fun _ hA _ hB ↦ hint (mem_avoid.mp hA).1 (mem_avoid.mp hB).1

lemma avoid_subset_powersetCard_erase {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized k) (x : α) :
    avoid ℱ x ⊆ (Finset.univ.erase x).powersetCard k := by
  intro A hA
  obtain ⟨hAF, hxA⟩ := mem_avoid.mp hA
  exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨subset_univ A, hxA⟩, hℱ hAF⟩

lemma link_subset_powersetCard_erase {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized k) (x : α) :
    link ℱ x ⊆ (Finset.univ.erase x).powersetCard (k - 1) := by
  intro A hA
  obtain ⟨hxA, hAF⟩ := mem_link.mp hA
  have hcard := hℱ hAF
  rw [card_insert_of_notMem hxA] at hcard
  exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨subset_univ A, hxA⟩, by omega⟩

lemma avoid_coordShift_of_ne {α : Type*} [DecidableEq α] {i j x : α} (hxi : x ≠ i) (hxj : x ≠ j)
    (ℱ : Finset (Finset α)) :
    avoid (Finset.coordShift i j ℱ) x = Finset.coordShift i j (avoid ℱ x) := by
  ext A
  simp only [mem_avoid, Finset.mem_coordShift]
  constructor
  · rintro ⟨(⟨hA, h1⟩ | ⟨hAn, hi, hj, h2⟩), hxA⟩
    · left
      refine ⟨⟨hA, hxA⟩, fun hiA hjA ↦ ⟨h1 hiA hjA, ?_⟩⟩
      simp [mem_insert, mem_erase, hxi, hxA]
    · right
      refine ⟨fun h ↦ hAn h.1, hi, hj, ⟨h2, ?_⟩⟩
      simp [mem_insert, mem_erase, hxj, hxA]
  · rintro (⟨⟨hA, hxA⟩, h1⟩ | ⟨hAn, hi, hj, ⟨h2, hx2⟩⟩)
    · refine ⟨Or.inl ⟨hA, fun hiA hjA ↦ (h1 hiA hjA).1⟩, hxA⟩
    · have hxA : x ∉ A := by
        intro hxA; exact hx2 (mem_insert_of_mem (mem_erase.mpr ⟨hxi, hxA⟩))
      refine ⟨Or.inr ⟨fun hA ↦ hAn ⟨hA, hxA⟩, hi, hj, h2⟩, hxA⟩

lemma card_avoid_coordShift_of_ne {α : Type*} [DecidableEq α] {i j x : α}
    (hxi : x ≠ i) (hxj : x ≠ j) (ℱ : Finset (Finset α)) :
    #(avoid (Finset.coordShift i j ℱ) x) = #(avoid ℱ x) := by
  rw [avoid_coordShift_of_ne hxi hxj, Finset.card_coordShift]

lemma diversity_le_card_avoid {α : Type*} [Fintype α] [DecidableEq α]
    (ℱ : Finset (Finset α)) (x : α) :
    ℱ.diversity ≤ #(avoid ℱ x) :=
  Finset.diversity_le_card_filter_notMem ℱ x

lemma exists_card_avoid_eq_diversity {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (ℱ : Finset (Finset α)) :
    ∃ x : α, #(avoid ℱ x) = ℱ.diversity :=
  Finset.exists_card_filter_notMem_eq_diversity ℱ

lemma familyIsomorphic_diversity_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {ℱ₁ : Finset (Finset α)} {ℱ₂ : Finset (Finset β)}
    (h : Finset.FamilyIsomorphic ℱ₁ ℱ₂) :
    ℱ₁.diversity = ℱ₂.diversity := by
  rw [Finset.diversity_def, Finset.diversity_def, h.card_eq, h.maxDegreeAt_one_eq]

/-! ### Common intersection and minimality w.r.t. common intersection -/

/-- The common intersection `⋂_{M ∈ ℳ} M` inside `Fin n` (equals `Finset.univ` when `ℳ = ∅`). -/
def commonInter (n : ℕ) (ℳ : Finset (Finset (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ ∀ M ∈ ℳ, x ∈ M

lemma commonInter_def (n : ℕ) (ℳ : Finset (Finset (Fin n))) :
    commonInter n ℳ = Finset.univ.filter fun x : Fin n ↦ ∀ M ∈ ℳ, x ∈ M := by
  rw [commonInter]

@[simp]
lemma mem_commonInter {n : ℕ} {ℳ : Finset (Finset (Fin n))} {x : Fin n} :
    x ∈ commonInter n ℳ ↔ ∀ M ∈ ℳ, x ∈ M := by
  simp [commonInter]

lemma commonInter_empty (n : ℕ) : commonInter n ∅ = Finset.univ := by
  ext x; simp

lemma commonInter_singleton {n : ℕ} (M : Finset (Fin n)) : commonInter n {M} = M := by
  ext x; simp

lemma commonInter_subset_of_mem {n : ℕ} {ℳ : Finset (Finset (Fin n))} {M : Finset (Fin n)}
    (hM : M ∈ ℳ) : commonInter n ℳ ⊆ M :=
  fun _ hx ↦ mem_commonInter.mp hx M hM

lemma commonInter_anti {n : ℕ} {ℳ₁ ℳ₂ : Finset (Finset (Fin n))} (h : ℳ₁ ⊆ ℳ₂) :
    commonInter n ℳ₂ ⊆ commonInter n ℳ₁ :=
  fun _ hx ↦ mem_commonInter.mpr fun M hM ↦ mem_commonInter.mp hx M (h hM)

lemma commonInter_map_equiv {n : ℕ} (e : Fin n ≃ Fin n) (ℳ : Finset (Finset (Fin n))) :
    commonInter n (ℳ.map e.finsetCongr.toEmbedding) = (commonInter n ℳ).map e.toEmbedding := by
  ext y
  simp only [mem_commonInter, mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
  constructor
  · intro h
    refine ⟨e.symm y, fun M hM ↦ ?_, e.apply_symm_apply y⟩
    have hy := h (M.map e.toEmbedding) ⟨M, hM, rfl⟩
    simpa [mem_map] using hy
  · rintro ⟨x, hx, rfl⟩ N ⟨M, hM, rfl⟩
    exact mem_map.mpr ⟨x, hx M hM, rfl⟩

/-- A family `ℳ` is *minimal w.r.t. common intersection* if removing any member strictly enlarges
the common intersection (paper Section 1, p. 3). -/
def IsMinimalCommonInter (n : ℕ) (ℳ : Finset (Finset (Fin n))) : Prop :=
  ∀ M' ∈ ℳ, #(commonInter n ℳ) < #(commonInter n (ℳ.erase M'))

lemma isMinimalCommonInter_def (n : ℕ) (ℳ : Finset (Finset (Fin n))) :
    IsMinimalCommonInter n ℳ =
      ∀ M' ∈ ℳ, #(commonInter n ℳ) < #(commonInter n (ℳ.erase M')) := by
  rw [IsMinimalCommonInter]

@[simp]
lemma isMinimalCommonInter_iff {n : ℕ} {ℳ : Finset (Finset (Fin n))} :
    IsMinimalCommonInter n ℳ ↔
      ∀ M' ∈ ℳ, #(commonInter n ℳ) < #(commonInter n (ℳ.erase M')) := by
  rw [IsMinimalCommonInter]

lemma exists_subset_isMinimalCommonInter (n : ℕ) (ℳ : Finset (Finset (Fin n))) :
    ∃ ℳ' ⊆ ℳ, commonInter n ℳ' = commonInter n ℳ ∧ IsMinimalCommonInter n ℳ' := by
  induction hcard : #ℳ using Nat.strong_induction_on generalizing ℳ with
  | ind m ih =>
    by_cases hmin : IsMinimalCommonInter n ℳ
    · exact ⟨ℳ, Subset.rfl, rfl, hmin⟩
    · rw [isMinimalCommonInter_iff] at hmin; push Not at hmin
      obtain ⟨M', hM', hle⟩ := hmin
      have hsub_ci : commonInter n ℳ ⊆ commonInter n (ℳ.erase M') :=
        commonInter_anti (erase_subset M' ℳ)
      have hci_eq : commonInter n (ℳ.erase M') = commonInter n ℳ :=
        (eq_of_subset_of_card_le hsub_ci hle).symm
      have hlt : #(ℳ.erase M') < m := by rw [← hcard]; exact card_erase_lt_of_mem hM'
      obtain ⟨ℳ', hℳ'sub, hℳ'ci, hℳ'min⟩ := ih _ hlt (ℳ.erase M') rfl
      exact ⟨ℳ', hℳ'sub.trans (erase_subset M' ℳ), hℳ'ci.trans hci_eq, hℳ'min⟩

lemma isMinimalCommonInter_map_equiv {n : ℕ} (e : Fin n ≃ Fin n)
    {ℳ : Finset (Finset (Fin n))} (hmin : IsMinimalCommonInter n ℳ) :
    IsMinimalCommonInter n (ℳ.map e.finsetCongr.toEmbedding) := by
  intro N hN
  obtain ⟨M, hM, rfl⟩ := mem_map.mp hN
  have herase : (ℳ.map e.finsetCongr.toEmbedding).erase (e.finsetCongr.toEmbedding M) =
      (ℳ.erase M).map e.finsetCongr.toEmbedding := by
    ext X; simp only [mem_erase, mem_map, ne_eq]
    constructor
    · rintro ⟨hne, A, hA, rfl⟩
      exact ⟨A, ⟨fun h ↦ hne (congrArg _ h), hA⟩, rfl⟩
    · rintro ⟨A, ⟨hne, hA⟩, rfl⟩
      exact ⟨fun h ↦ hne (e.finsetCongr.toEmbedding.injective h), A, hA, rfl⟩
  rw [herase, commonInter_map_equiv, commonInter_map_equiv, card_map, card_map]
  exact hmin M hM

/-! ### Unique inclusion-maximal `k`-uniform intersecting extension `ℱ'` -/

/-- The unique inclusion-maximal `k`-uniform intersecting family `ℱ'` on `Fin n` with
`ℱ'(\bar 1) = ℳ` (for an intersecting `k`-uniform family `ℳ` avoiding `0 : Fin n`). -/
def maxIntersectingWithAvoid (n k : ℕ) (ℳ : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  ℳ ∪ ((Finset.univ : Finset (Fin n)).powersetCard k).filter
    fun F ↦ (∃ x ∈ F, x.val = 0) ∧ ∀ M ∈ ℳ, ¬ Disjoint F M

lemma maxIntersectingWithAvoid_def (n k : ℕ) (ℳ : Finset (Finset (Fin n))) :
    maxIntersectingWithAvoid n k ℳ =
      ℳ ∪ ((Finset.univ : Finset (Fin n)).powersetCard k).filter
        fun F ↦ (∃ x ∈ F, x.val = 0) ∧ ∀ M ∈ ℳ, ¬ Disjoint F M := by
  rw [maxIntersectingWithAvoid]

lemma mem_maxIntersectingWithAvoid {n k : ℕ} (hn : 0 < n) {ℳ : Finset (Finset (Fin n))}
    {F : Finset (Fin n)} :
    F ∈ maxIntersectingWithAvoid n k ℳ ↔
      F ∈ ℳ ∨ (#F = k ∧ (⟨0, hn⟩ : Fin n) ∈ F ∧ ∀ M ∈ ℳ, ¬ Disjoint F M) := by
  simp only [maxIntersectingWithAvoid, mem_union, mem_filter, mem_powersetCard, subset_univ,
    true_and]
  have h0 : (∃ x ∈ F, x.val = 0) ↔ (⟨0, hn⟩ : Fin n) ∈ F := by
    constructor
    · rintro ⟨x, hx, hxv⟩
      have : x = ⟨0, hn⟩ := Fin.ext hxv
      rwa [← this]
    · intro h; exact ⟨⟨0, hn⟩, h, rfl⟩
  rw [h0]

lemma avoid_maxIntersectingWithAvoid {n k : ℕ} (hn : 0 < n) {ℳ : Finset (Finset (Fin n))}
    (hℳ_av : ∀ M ∈ ℳ, (⟨0, hn⟩ : Fin n) ∉ M) :
    avoid (maxIntersectingWithAvoid n k ℳ) ⟨0, hn⟩ = ℳ := by
  ext F
  simp only [mem_avoid, mem_maxIntersectingWithAvoid hn]
  constructor
  · rintro ⟨hM | ⟨_, h0, _⟩, h0n⟩
    · exact hM
    · exact (h0n h0).elim
  · intro hM; exact ⟨Or.inl hM, hℳ_av F hM⟩

lemma link_maxIntersectingWithAvoid {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    {ℳ : Finset (Finset (Fin n))} (hℳ_av : ∀ M ∈ ℳ, (⟨0, hn⟩ : Fin n) ∉ M) :
    link (maxIntersectingWithAvoid n k ℳ) ⟨0, hn⟩ =
      ((Finset.univ.erase (⟨0, hn⟩ : Fin n)).powersetCard (k - 1)).filter
        fun A ↦ ∀ M ∈ ℳ, ¬ Disjoint A M := by
  ext A
  simp only [mem_link, mem_maxIntersectingWithAvoid hn, mem_filter, mem_powersetCard, subset_erase,
    subset_univ, true_and]
  constructor
  · rintro ⟨h0A, hM | ⟨hcard, _, hhit⟩⟩
    · exact (hℳ_av _ hM (mem_insert_self _ _)).elim
    · rw [card_insert_of_notMem h0A] at hcard
      refine ⟨⟨h0A, by omega⟩, fun M hM hdisj ↦ hhit M hM ?_⟩
      exact disjoint_insert_left.mpr ⟨hℳ_av M hM, hdisj⟩
  · rintro ⟨⟨h0A, hcard⟩, hhit⟩
    refine ⟨h0A, Or.inr ⟨by rw [card_insert_of_notMem h0A]; omega, mem_insert_self _ _, ?_⟩⟩
    intro M hM hdisj
    exact hhit M hM (disjoint_insert_left.mp hdisj).2

lemma sized_maxIntersectingWithAvoid {n k : ℕ} (hn : 0 < n) {ℳ : Finset (Finset (Fin n))}
    (hℳ : (ℳ : Set (Finset (Fin n))).Sized k) :
    (maxIntersectingWithAvoid n k ℳ : Set (Finset (Fin n))).Sized k := by
  intro F hF
  rcases (mem_maxIntersectingWithAvoid hn).mp hF with hM | ⟨hc, _, _⟩
  · exact hℳ hM
  · exact hc

lemma intersecting_maxIntersectingWithAvoid {n k : ℕ} (hn : 0 < n) {ℳ : Finset (Finset (Fin n))}
    (hℳ : (ℳ : Set (Finset (Fin n))).Intersecting) :
    (maxIntersectingWithAvoid n k ℳ : Set (Finset (Fin n))).Intersecting := by
  intro A hA B hB hdisj
  rcases (mem_maxIntersectingWithAvoid hn).mp hA with hAM | ⟨_, hA0, hAhit⟩ <;>
    rcases (mem_maxIntersectingWithAvoid hn).mp hB with hBM | ⟨_, hB0, hBhit⟩
  · exact hℳ hAM hBM hdisj
  · exact hBhit A hAM hdisj.symm
  · exact hAhit B hBM hdisj
  · exact Finset.disjoint_left.mp hdisj hA0 hB0

lemma subset_maxIntersectingWithAvoid {n k : ℕ} (hn : 0 < n) {ℱ ℳ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hav : avoid ℱ ⟨0, hn⟩ = ℳ) :
    ℱ ⊆ maxIntersectingWithAvoid n k ℳ := by
  intro F hF
  rw [mem_maxIntersectingWithAvoid hn]
  by_cases h0 : (⟨0, hn⟩ : Fin n) ∈ F
  · right
    refine ⟨hsz hF, h0, fun M hM ↦ ?_⟩
    rw [← hav, mem_avoid] at hM
    exact hint hF hM.1
  · left; rw [← hav]; exact mem_avoid.mpr ⟨hF, h0⟩

lemma maxIntersectingWithAvoid_map_equiv {n k : ℕ} (hn : 0 < n) (e : Fin n ≃ Fin n)
    (he0 : e ⟨0, hn⟩ = ⟨0, hn⟩) (ℳ : Finset (Finset (Fin n))) :
    maxIntersectingWithAvoid n k (ℳ.map e.finsetCongr.toEmbedding) =
      (maxIntersectingWithAvoid n k ℳ).map e.finsetCongr.toEmbedding := by
  ext F
  simp only [mem_maxIntersectingWithAvoid hn, mem_map, Equiv.coe_toEmbedding,
    Equiv.finsetCongr_apply]
  constructor
  · rintro (⟨M, hM, rfl⟩ | ⟨hcard, h0F, hhit⟩)
    · exact ⟨M, Or.inl hM, rfl⟩
    · refine ⟨F.map e.symm.toEmbedding, Or.inr ⟨by rw [card_map]; exact hcard, ?_, ?_⟩, ?_⟩
      · rw [mem_map]; refine ⟨⟨0, hn⟩, h0F, ?_⟩; simpa using e.symm_apply_eq.mpr he0.symm
      · intro M hM hdisj
        apply hhit (M.map e.toEmbedding) ⟨M, hM, rfl⟩
        rw [Finset.disjoint_left] at hdisj ⊢
        intro y hyF hyM
        obtain ⟨x, hxM, rfl⟩ := mem_map.mp hyM
        exact hdisj (mem_map.mpr ⟨e x, hyF, e.symm_apply_apply x⟩) hxM
      · ext y; simp
  · rintro ⟨A, hAM | ⟨hcard, h0A, hhit⟩, rfl⟩
    · exact Or.inl ⟨A, hAM, rfl⟩
    · right
      refine ⟨by rw [card_map]; exact hcard, ?_, ?_⟩
      · rw [← he0]; exact mem_map_of_mem _ h0A
      · rintro _ ⟨M, hM, rfl⟩ hdisj
        exact hhit M hM (by simpa [disjoint_map] using hdisj)

/-! ### Subfamily up to isomorphism, slices, and `(𝒯_2^s, ℱ_2^s)` -/

/-- `ℱ` is isomorphic to a subfamily of `𝒢`. -/
def IsSubfamilyUpToIso {α : Type*} (ℱ 𝒢 : Finset (Finset α)) : Prop :=
  ∃ ℱ' : Finset (Finset α), Finset.FamilyIsomorphic ℱ ℱ' ∧ ℱ' ⊆ 𝒢

lemma isSubfamilyUpToIso_def {α : Type*} (ℱ 𝒢 : Finset (Finset α)) :
    IsSubfamilyUpToIso ℱ 𝒢 =
      ∃ ℱ' : Finset (Finset α), Finset.FamilyIsomorphic ℱ ℱ' ∧ ℱ' ⊆ 𝒢 := by
  rw [IsSubfamilyUpToIso]

@[simp]
lemma isSubfamilyUpToIso_iff {α : Type*} {ℱ 𝒢 : Finset (Finset α)} :
    IsSubfamilyUpToIso ℱ 𝒢 ↔
      ∃ ℱ' : Finset (Finset α), Finset.FamilyIsomorphic ℱ ℱ' ∧ ℱ' ⊆ 𝒢 := by
  rw [IsSubfamilyUpToIso]

lemma isSubfamilyUpToIso_iff_exists_iso_superset {α : Type*} {ℱ 𝒢 : Finset (Finset α)} :
    IsSubfamilyUpToIso ℱ 𝒢 ↔
      ∃ 𝒢' : Finset (Finset α), Finset.FamilyIsomorphic 𝒢 𝒢' ∧ ℱ ⊆ 𝒢' := by
  constructor
  · rintro ⟨ℱ', hIso, hsub⟩
    obtain ⟨e, rfl⟩ := Finset.familyIsomorphic_iff.mp hIso
    refine ⟨𝒢.map e.symm.finsetCongr.toEmbedding,
      Finset.familyIsomorphic_iff.mpr ⟨e.symm, rfl⟩, fun A hA ↦ ?_⟩
    rw [mem_map]
    refine ⟨A.map e.toEmbedding, hsub (mem_map_of_mem _ hA), ?_⟩
    ext x; simp [Equiv.finsetCongr_apply]
  · rintro ⟨𝒢', hIso, hsub⟩
    obtain ⟨e, rfl⟩ := Finset.familyIsomorphic_iff.mp hIso
    refine ⟨ℱ.map e.symm.finsetCongr.toEmbedding,
      Finset.familyIsomorphic_iff.mpr ⟨e.symm, rfl⟩, fun A hA ↦ ?_⟩
    obtain ⟨B, hB, rfl⟩ := mem_map.mp hA
    obtain ⟨C, hC, hCB⟩ := mem_map.mp (hsub hB)
    have : e.symm.finsetCongr.toEmbedding B = C := by
      rw [← hCB]; ext x; simp [Equiv.finsetCongr_apply]
    rwa [this]

/-- The slice `ℱ(S, [j]) = {F ⊆ [j + 1, n] | F ∪ S ∈ ℱ}` from Section 2.2 (p. 6). -/
def slice (n : ℕ) (ℱ : Finset (Finset (Fin n))) (S : Finset (Fin n)) (j : ℕ) :
    Finset (Finset (Fin n)) :=
  (finIcc n (j + 1) n).powerset.filter fun F ↦ F ∪ S ∈ ℱ

lemma slice_def (n : ℕ) (ℱ : Finset (Finset (Fin n))) (S : Finset (Fin n)) (j : ℕ) :
    slice n ℱ S j = (finIcc n (j + 1) n).powerset.filter fun F ↦ F ∪ S ∈ ℱ := by
  rw [slice]

@[simp]
lemma mem_slice {n : ℕ} {ℱ : Finset (Finset (Fin n))} {S F : Finset (Fin n)} {j : ℕ} :
    F ∈ slice n ℱ S j ↔ F ⊆ finIcc n (j + 1) n ∧ F ∪ S ∈ ℱ := by
  simp [slice]

/-- The pair of disjoint `s`-intervals `𝒯_2^s = {[s], [s + 1, 2s]}` inside `Fin m` (Lemma 2.2). -/
def familyT2 (m s : ℕ) : Finset (Finset (Fin m)) :=
  {finIcc m 1 s, finIcc m (s + 1) (2 * s)}

lemma familyT2_def (m s : ℕ) :
    familyT2 m s = {finIcc m 1 s, finIcc m (s + 1) (2 * s)} := by
  rw [familyT2]

/-- The largest `r`-uniform family on `Fin m` that is cross-intersecting with `ℋ`. -/
def maxCrossIntersecting (m r : ℕ) (ℋ : Finset (Finset (Fin m))) : Finset (Finset (Fin m)) :=
  ((Finset.univ : Finset (Fin m)).powersetCard r).filter fun F ↦ ∀ H ∈ ℋ, ¬ Disjoint F H

lemma maxCrossIntersecting_def (m r : ℕ) (ℋ : Finset (Finset (Fin m))) :
    maxCrossIntersecting m r ℋ =
      ((Finset.univ : Finset (Fin m)).powersetCard r).filter
        fun F ↦ ∀ H ∈ ℋ, ¬ Disjoint F H := by
  rw [maxCrossIntersecting]

@[simp]
lemma mem_maxCrossIntersecting {m r : ℕ} {ℋ : Finset (Finset (Fin m))} {F : Finset (Fin m)} :
    F ∈ maxCrossIntersecting m r ℋ ↔ #F = r ∧ ∀ H ∈ ℋ, ¬ Disjoint F H := by
  simp [maxCrossIntersecting]

/-- The family `ℱ_2^s ⊆ ([m] choose (k - 1))` of Lemma 2.2: the largest `(k - 1)`-uniform family
cross-intersecting with `𝒯_2^s`. -/
def familyF2 (m k s : ℕ) : Finset (Finset (Fin m)) :=
  maxCrossIntersecting m (k - 1) (familyT2 m s)

lemma familyF2_def (m k s : ℕ) :
    familyF2 m k s = maxCrossIntersecting m (k - 1) (familyT2 m s) := by
  rw [familyF2]

end

end Papers.arxiv_2412_07974
