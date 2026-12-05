module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Guo, Hongliang Lu, "A Stability
   Result for Almost Perfect Matchings", arXiv:2404.09720, https://arxiv.org/abs/2404.09720,
   DOI: https://doi.org/10.1002/jgt.70007. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_09720/README.md.
-/

public import PaperLib.Combinatorics.SetFamily.ErdosMatching
public import PaperLib.Combinatorics.SetFamily.MatchingSaturation
public import PaperLib.Combinatorics.SetFamily.UpwardShift

import Mathlib.Data.Nat.Choose.Basic

/-!
# Extremal Families and Permutation Subfamilies for Guo–Lu (*arXiv:2404.09720*)

This module defines the extremal `k`-graphs `ℰ₀(n, k, s)` (`extremalFamilyE0`) and
`ℰ₁(n, k, s)` (`extremalFamilyE1`), proves their exact cardinalities, monotonicity in `n`,
non-triviality (`HasNoIsolatedVertex`), and matching-number bounds (`setMatchingNum ≤ s`),
and defines up-to-permutation subgraph containment (`IsPermSubfamily`) with its core API.
-/

public section

open Finset

namespace Papers.arxiv_2404_09720

/-! ### 1. Extremal families `ℰ₀(n, k, s)`, `ℰ₁(n, k, s)`, and permutation subfamilies -/

section ExtremalFamilies

private lemma card_filter_val_ge_lt {n a b : ℕ} (hbn : b ≤ n) :
    #(univ.filter fun x : Fin n ↦ a ≤ x.val ∧ x.val < b) = b - a := by
  have him : (univ.filter fun x : Fin n ↦ a ≤ x.val ∧ x.val < b).image Fin.val =
      Finset.Ico a b := by
    ext m
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_Ico]
    exact ⟨fun ⟨x, hx, hxm⟩ ↦ hxm ▸ hx, fun hm ↦ ⟨⟨m, by omega⟩, hm, rfl⟩⟩
  rw [← card_image_of_injective _ Fin.val_injective, him, Nat.card_Ico]

private lemma card_filter_val_ge {n a : ℕ} :
    #(univ.filter fun x : Fin n ↦ a ≤ x.val) = n - a := by
  have hEq : (univ.filter fun x : Fin n ↦ a ≤ x.val) =
      univ.filter fun x : Fin n ↦ a ≤ x.val ∧ x.val < n := by
    ext x; simp
  rw [hEq, card_filter_val_ge_lt (n := n) (a := a) (b := n) le_rfl]

private lemma two_le_mul {k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) : 2 ≤ k * s := by
  calc 2 = 2 * 1 := (Nat.mul_one 2).symm
    _ ≤ k * s := Nat.mul_le_mul hk hs

/-- Extremal non-trivial `k`-graph `ℰ₀(n, k, s)` of Guo–Lu (2026) / Frankl (2020) on `Fin n`:
`k`-subsets inside `{0, ..., ks + k - 3}`, together with `k`-subsets of `{0, ..., ks + k - 2}`
containing `ks + k - 2` and meeting `{0, ..., k - 2}`, and `{0, ..., k - 2} ∪ {x}` for
`ks + k - 1 ≤ x`. -/
def extremalFamilyE0 (n k s : ℕ) : Finset (Finset (Fin n)) :=
  ((univ : Finset (Fin n)).powersetCard k).filter fun A ↦
    (∀ x ∈ A, x.val < k * s + k - 2) ∨
      ((∀ x ∈ A, x.val ≤ k * s + k - 2) ∧ (∃ x ∈ A, x.val = k * s + k - 2) ∧
        (∃ y ∈ A, y.val < k - 1)) ∨
      (∃ x : Fin n, k * s + k - 1 ≤ x.val ∧ A = insert x (finInitialSegment n (k - 1)))

/-- Definitional unfolding of `extremalFamilyE0`. -/
theorem extremalFamilyE0_def (n k s : ℕ) :
    extremalFamilyE0 n k s =
      ((univ : Finset (Fin n)).powersetCard k).filter fun A ↦
        (∀ x ∈ A, x.val < k * s + k - 2) ∨
          ((∀ x ∈ A, x.val ≤ k * s + k - 2) ∧ (∃ x ∈ A, x.val = k * s + k - 2) ∧
            (∃ y ∈ A, y.val < k - 1)) ∨
          (∃ x : Fin n, k * s + k - 1 ≤ x.val ∧ A = insert x (finInitialSegment n (k - 1))) := by
  unfold extremalFamilyE0; rfl

/-- Membership characterization for `extremalFamilyE0`. -/
@[simp, grind =]
theorem mem_extremalFamilyE0 {n k s : ℕ} {A : Finset (Fin n)} :
    A ∈ extremalFamilyE0 n k s ↔
      #A = k ∧
        ((∀ x ∈ A, x.val < k * s + k - 2) ∨
          ((∀ x ∈ A, x.val ≤ k * s + k - 2) ∧ (∃ x ∈ A, x.val = k * s + k - 2) ∧
            (∃ y ∈ A, y.val < k - 1)) ∨
          (∃ x : Fin n, k * s + k - 1 ≤ x.val ∧ A = insert x (finInitialSegment n (k - 1)))) := by
  simp [extremalFamilyE0_def]

/-- Every member of `extremalFamilyE0 n k s` has cardinality `k`. -/
theorem sized_extremalFamilyE0 (n k s : ℕ) :
    (extremalFamilyE0 n k s : Set (Finset (Fin n))).Sized k :=
  fun _ hA ↦ (mem_extremalFamilyE0.mp hA).1

/-- Exact cardinality of `extremalFamilyE0 n k s` for `2 ≤ k`, `1 ≤ s`, and `k * s + k ≤ n`. -/
theorem card_extremalFamilyE0 {n k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) (hn : k * s + k ≤ n) :
    #(extremalFamilyE0 n k s) =
      (k * s + k - 2).choose k + (k * s + k - 2).choose (k - 1) -
        (k * s - 1).choose (k - 1) + (n - (k * s + k - 1)) := by
  have hks_ge : 2 ≤ k * s := two_le_mul hk hs
  let m : ℕ := k * s + k - 2
  have hm_eq : m + 1 = k * s + k - 1 := by omega
  have hm_lt : m < n := by omega
  let P1 : Finset (Finset (Fin n)) :=
    ((univ : Finset (Fin n)).powersetCard k).filter fun A ↦ ∀ x ∈ A, x.val < m
  let P2 : Finset (Finset (Fin n)) :=
    ((univ : Finset (Fin n)).powersetCard k).filter fun A ↦
      (∀ x ∈ A, x.val ≤ m) ∧ (∃ x ∈ A, x.val = m) ∧ (∃ y ∈ A, y.val < k - 1)
  let P3 : Finset (Finset (Fin n)) :=
    ((univ : Finset (Fin n)).powersetCard k).filter fun A ↦
      ∃ x : Fin n, m + 1 ≤ x.val ∧ A = insert x (finInitialSegment n (k - 1))
  have hsplit : extremalFamilyE0 n k s = P1 ∪ P2 ∪ P3 := by
    ext A
    simp only [mem_extremalFamilyE0, mem_union, mem_filter, mem_powersetCard, subset_univ,
      true_and, P1, P2, P3, m, hm_eq]
    constructor
    · rintro ⟨hAk, h1 | h2 | h3⟩
      · exact Or.inl (Or.inl ⟨hAk, h1⟩)
      · exact Or.inl (Or.inr ⟨hAk, h2⟩)
      · exact Or.inr ⟨hAk, h3⟩
    · rintro ((⟨hAk, h1⟩ | ⟨hAk, h2⟩) | ⟨hAk, h3⟩)
      · exact ⟨hAk, Or.inl h1⟩
      · exact ⟨hAk, Or.inr (Or.inl h2)⟩
      · exact ⟨hAk, Or.inr (Or.inr h3)⟩
  have hdisj12 : Disjoint P1 P2 := disjoint_left.mpr fun A h1 h2 ↦ by
    obtain ⟨_, hlt⟩ := mem_filter.mp h1
    obtain ⟨_, _, ⟨x, hxA, hxm⟩, _⟩ := mem_filter.mp h2
    have := hlt x hxA; omega
  have hdisj13 : Disjoint P1 P3 := disjoint_left.mpr fun A h1 h3 ↦ by
    obtain ⟨_, hlt⟩ := mem_filter.mp h1
    obtain ⟨_, x, hxm, rfl⟩ := mem_filter.mp h3
    have := hlt x (mem_insert_self _ _); omega
  have hdisj23 : Disjoint P2 P3 := disjoint_left.mpr fun A h2 h3 ↦ by
    obtain ⟨_, hle, _, _⟩ := mem_filter.mp h2
    obtain ⟨_, x, hxm, rfl⟩ := mem_filter.mp h3
    have := hle x (mem_insert_self _ _); omega
  have hP1 : #P1 = m.choose k := by
    have hEq : P1 = (finInitialSegment n m).powersetCard k := by
      ext A; simp only [P1, mem_filter, mem_powersetCard, subset_iff, mem_univ, implies_true,
        true_and, mem_finInitialSegment]
      exact ⟨fun ⟨hAk, hlt⟩ ↦ ⟨hlt, hAk⟩, fun ⟨hsub, hAk⟩ ↦ ⟨hAk, hsub⟩⟩
    rw [hEq, card_powersetCard, card_finInitialSegment_of_le (by omega)]
  let x₀ : Fin n := ⟨m, hm_lt⟩
  let S : Finset (Fin n) := finInitialSegment n m
  let T : Finset (Fin n) := S.filter fun y : Fin n ↦ k - 1 ≤ y.val
  let ℬ : Finset (Finset (Fin n)) :=
    (S.powersetCard (k - 1)).filter fun B ↦ ∃ y ∈ B, y.val < k - 1
  have hP2_eq : P2 = ℬ.image (insert x₀) := by
    ext A; simp only [P2, ℬ, mem_filter, mem_powersetCard, mem_image, subset_iff, mem_univ,
      implies_true, true_and, mem_finInitialSegment, S]
    constructor
    · rintro ⟨hAk, hle, ⟨x, hxA, hxm⟩, y, hyA, hyk⟩
      have hxx₀ : x = x₀ := Fin.ext hxm; subst hxx₀
      refine ⟨A.erase x₀, ⟨⟨fun z hz ↦ ?_, by rw [card_erase_of_mem hxA, hAk]⟩,
        y, mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; simp [x₀] at this; omega, hyA⟩,
        hyk⟩, insert_erase hxA⟩
      obtain ⟨hzne, hzA⟩ := mem_erase.mp hz
      have := hle z hzA; have hne : z.val ≠ m := fun h ↦ hzne (Fin.ext h); omega
    · rintro ⟨B, ⟨⟨hBS, hBk⟩, y, hyB, hyk⟩, rfl⟩
      have hx₀B : x₀ ∉ B := fun h ↦ by have := hBS h; simp [x₀] at this
      refine ⟨by rw [card_insert_of_notMem hx₀B, hBk]; omega, fun z hz ↦
        (mem_insert.mp hz).elim (· ▸ le_rfl) fun hzB ↦ (hBS hzB).le,
        ⟨x₀, mem_insert_self _ _, rfl⟩, ⟨y, mem_insert_of_mem hyB, hyk⟩⟩
  have hinj₂ : Set.InjOn (insert x₀) (ℬ : Set (Finset (Fin n))) := by
    intro B₁ hB₁ B₂ hB₂ hEq
    have hnot : ∀ B ∈ ℬ, x₀ ∉ B := fun B hB h ↦ by
      have := mem_finInitialSegment.mp ((mem_powersetCard.mp (mem_filter.mp hB).1).1 h)
      simp [x₀] at this
    have := congrArg (fun C ↦ C.erase x₀) hEq
    rwa [erase_insert (hnot B₁ hB₁), erase_insert (hnot B₂ hB₂)] at this
  have hℬ_compl : (S.powersetCard (k - 1)).filter (fun B ↦ ¬ ∃ y ∈ B, y.val < k - 1) =
      T.powersetCard (k - 1) := by
    ext B; simp only [mem_filter, mem_powersetCard, T, subset_iff, mem_finInitialSegment, S]
    refine ⟨fun ⟨⟨hBS, hBk⟩, hno⟩ ↦ ⟨fun y hy ↦ ⟨hBS hy, not_lt.mp fun hlt ↦ hno ⟨y, hy, hlt⟩⟩,
      hBk⟩, fun ⟨hBT, hBk⟩ ↦ ⟨⟨fun y hy ↦ (hBT hy).1, hBk⟩,
      fun ⟨y, hy, hlt⟩ ↦ by have := (hBT hy).2; omega⟩⟩
  have hT_card : #T = k * s - 1 := by
    have hT_eq : T = univ.filter fun y : Fin n ↦ k - 1 ≤ y.val ∧ y.val < m := by
      ext y; simp [T, S, mem_finInitialSegment, and_comm]
    rw [hT_eq, card_filter_val_ge_lt (by omega : m ≤ n)]; omega
  have hP2 : #P2 = m.choose (k - 1) - (k * s - 1).choose (k - 1) := by
    rw [hP2_eq, card_image_of_injOn hinj₂]
    have hpart := card_filter_add_card_filter_not
      (s := S.powersetCard (k - 1)) (fun B ↦ ∃ y ∈ B, y.val < k - 1)
    rw [hℬ_compl, card_powersetCard, card_powersetCard, hT_card,
      card_finInitialSegment_of_le (by omega : m ≤ n)] at hpart
    change #ℬ + (k * s - 1).choose (k - 1) = m.choose (k - 1) at hpart; omega
  let R : Finset (Fin n) := univ.filter fun x : Fin n ↦ m + 1 ≤ x.val
  let I₀ : Finset (Fin n) := finInitialSegment n (k - 1)
  have hI₀_card : #I₀ = k - 1 := card_finInitialSegment_of_le (by omega)
  have hP3_eq : P3 = R.image fun x ↦ insert x I₀ := by
    ext A; simp only [P3, R, mem_filter, mem_powersetCard, subset_univ, true_and, mem_image,
      mem_univ]
    constructor
    · rintro ⟨_, x, hxm, rfl⟩; exact ⟨x, hxm, rfl⟩
    · rintro ⟨x, hxm, rfl⟩
      have hxI₀ : x ∉ I₀ := fun h ↦ by have := mem_finInitialSegment.mp h; omega
      exact ⟨by rw [card_insert_of_notMem hxI₀, hI₀_card]; omega, x, hxm, rfl⟩
  have hinj₃ : Set.InjOn (fun x : Fin n ↦ insert x I₀) (R : Set (Fin n)) := by
    intro x₁ hx₁ x₂ _ hEq
    have hx₁m : m + 1 ≤ x₁.val := (mem_filter.mp hx₁).2
    have hx₁I₀ : x₁ ∉ I₀ := fun h ↦ by have := mem_finInitialSegment.mp h; omega
    have hx₁in : x₁ ∈ insert x₂ I₀ := by
      change x₁ ∈ (fun x ↦ insert x I₀) x₂; rw [← hEq]; exact mem_insert_self x₁ I₀
    exact (mem_insert.mp hx₁in).resolve_right hx₁I₀
  have hP3 : #P3 = n - (k * s + k - 1) := by
    rw [hP3_eq, card_image_of_injOn hinj₃, card_filter_val_ge, hm_eq]
  have hle_choose : (k * s - 1).choose (k - 1) ≤ m.choose (k - 1) :=
    Nat.choose_le_choose (k - 1) (by omega)
  rw [hsplit, card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
    card_union_of_disjoint hdisj12, hP1, hP2, hP3]
  have hm_eq' : m = k * s + k - 2 := rfl
  rw [hm_eq'] at hle_choose ⊢; omega

/-- Monotonicity of `#(extremalFamilyE0 n k s)` in `n`. -/
theorem card_extremalFamilyE0_mono {n₁ n₂ k s : ℕ} (h : n₁ ≤ n₂) :
    #(extremalFamilyE0 n₁ k s) ≤ #(extremalFamilyE0 n₂ k s) := by
  let f : Fin n₁ ↪ Fin n₂ := Fin.castLEEmb h
  have hsub : (extremalFamilyE0 n₁ k s).image (Finset.map f) ⊆ extremalFamilyE0 n₂ k s := by
    intro B hB; obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
    rw [mem_extremalFamilyE0] at hA ⊢
    refine ⟨by rw [card_map, hA.1], ?_⟩
    rcases hA.2 with hlt | ⟨hle, ⟨x, hx, hxm⟩, ⟨y, hy, hyk⟩⟩ | ⟨x, hxm, rfl⟩
    · exact Or.inl fun z hz ↦ by obtain ⟨x, hx, rfl⟩ := mem_map.mp hz; exact hlt x hx
    · refine Or.inr (Or.inl ⟨fun z hz ↦ ?_, ⟨f x, mem_map_of_mem f hx, hxm⟩,
        ⟨f y, mem_map_of_mem f hy, hyk⟩⟩)
      obtain ⟨w, hw, rfl⟩ := mem_map.mp hz; exact hle w hw
    · refine Or.inr (Or.inr ⟨f x, hxm, ?_⟩)
      rw [map_insert]; congr 1; ext z
      simp only [mem_map, mem_finInitialSegment]
      refine ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ hw, fun hzk ↦ ?_⟩
      exact ⟨⟨z.val, lt_of_lt_of_le hzk (by have := x.isLt; omega)⟩, hzk, Fin.ext rfl⟩
  calc #(extremalFamilyE0 n₁ k s)
      = #((extremalFamilyE0 n₁ k s).image (Finset.map f)) :=
          (card_image_of_injective _ (Finset.map_injective f)).symm
    _ ≤ #(extremalFamilyE0 n₂ k s) := card_le_card hsub

/-- For `2 ≤ k`, `1 ≤ s`, and `k * s + k ≤ n`, `extremalFamilyE0 n k s` has no isolated vertex. -/
theorem hasNoIsolatedVertex_extremalFamilyE0 {n k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s)
    (hn : k * s + k ≤ n) : HasNoIsolatedVertex (extremalFamilyE0 n k s) := by
  rw [hasNoIsolatedVertex_iff]; intro v
  have hks_ge : 2 ≤ k * s := two_le_mul hk hs
  let m : ℕ := k * s + k - 2
  by_cases hv : v.val < m
  · let S : Finset (Fin n) := finInitialSegment n m
    have hS_er : k - 1 ≤ #(S.erase v) := by
      rw [card_erase_of_mem (mem_finInitialSegment.mpr hv),
        card_finInitialSegment_of_le (by omega)]
      omega
    obtain ⟨B, hBsub, hBcard⟩ := exists_subset_card_eq hS_er
    have hvB : v ∉ B := fun h ↦ notMem_erase v S (hBsub h)
    refine ⟨insert v B, mem_extremalFamilyE0.mpr
      ⟨by rw [card_insert_of_notMem hvB, hBcard]; omega, Or.inl fun x hx ↦
        (mem_insert.mp hx).elim (· ▸ hv)
          (fun h ↦ mem_finInitialSegment.mp (erase_subset v S (hBsub h)))⟩, mem_insert_self v B⟩
  · push Not at hv
    let I₀ : Finset (Fin n) := finInitialSegment n (k - 1)
    have hvI₀ : v ∉ I₀ := fun h ↦ by have := mem_finInitialSegment.mp h; omega
    have hcardA : #(insert v I₀) = k := by
      rw [card_insert_of_notMem hvI₀, card_finInitialSegment_of_le (by omega)]; omega
    rcases eq_or_lt_of_le hv with hvm | hvm
    · refine ⟨insert v I₀, mem_extremalFamilyE0.mpr ⟨hcardA, Or.inr (Or.inl ⟨fun x hx ↦
        (mem_insert.mp hx).elim (· ▸ hvm.symm.le)
          (fun h ↦ by have := mem_finInitialSegment.mp h; omega),
        ⟨v, mem_insert_self v I₀, hvm.symm⟩, ⟨⟨0, by omega⟩,
          mem_insert_of_mem (mem_finInitialSegment.mpr (by dsimp; omega)), by dsimp; omega⟩⟩)⟩,
        mem_insert_self v I₀⟩
    · refine ⟨insert v I₀, mem_extremalFamilyE0.mpr ⟨hcardA,
        Or.inr (Or.inr ⟨v, by omega, rfl⟩)⟩, mem_insert_self v I₀⟩

/-- For `2 ≤ k` and `1 ≤ s`, `setMatchingNum (extremalFamilyE0 n k s) ≤ s`. -/
theorem setMatchingNum_extremalFamilyE0_le {n k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) :
    setMatchingNum (extremalFamilyE0 n k s) ≤ s := by
  rw [setMatchingNum_le_iff]; intro M hM
  have hks_ge : 2 ≤ k * s := two_le_mul hk hs
  by_cases hex : ∃ A₀ ∈ M, ∃ x : Fin n,
      k * s + k - 1 ≤ x.val ∧ A₀ = insert x (finInitialSegment n (k - 1))
  · obtain ⟨A₀, hA₀M, _, _, hA₀eq⟩ := hex
    have hk_n : k ≤ n := by
      have := (mem_extremalFamilyE0.mp (hM.1 hA₀M)).1
      calc k = #A₀ := this.symm
        _ ≤ n := by simpa using A₀.card_le_univ
    let T : Finset (Fin n) := univ.filter fun y : Fin n ↦ k - 1 ≤ y.val ∧ y.val < k * s + k - 2
    have hsub_T : ∀ A ∈ M.erase A₀, A ⊆ T := fun A hA ↦ by
      obtain ⟨hAne, hAM⟩ := mem_erase.mp hA
      have hdisj := hM.2 hAM hA₀M hAne
      have hno_small : ∀ y ∈ A, k - 1 ≤ y.val := fun y hyA ↦ by
        by_contra hlt
        exact Finset.disjoint_left.mp hdisj hyA
          (hA₀eq ▸ mem_insert_of_mem (mem_finInitialSegment.mpr (by omega)))
      rcases (mem_extremalFamilyE0.mp (hM.1 hAM)).2 with hlt | ⟨_, _, y, hyA, _⟩ | ⟨_, _, hAeq⟩
      · exact fun z hzA ↦ mem_filter.mpr ⟨mem_univ z, hno_small z hzA, hlt z hzA⟩
      · exact absurd (hno_small y hyA) (by omega)
      · have h0 : (⟨0, by omega⟩ : Fin n) ∈ finInitialSegment n (k - 1) :=
          mem_finInitialSegment.mpr (by dsimp; omega)
        exact absurd (Finset.disjoint_left.mp hdisj
          (hAeq ▸ mem_insert_of_mem h0) (hA₀eq ▸ mem_insert_of_mem h0)) False.elim
    have hsum : #(M.erase A₀) * k = #((M.erase A₀).biUnion id) := by
      rw [card_biUnion fun A hA B hB hAB ↦
        hM.2 (mem_of_mem_erase hA) (mem_of_mem_erase hB) hAB]
      calc #(M.erase A₀) * k = ∑ _A ∈ M.erase A₀, k := by simp
        _ = ∑ A ∈ M.erase A₀, #A := sum_congr rfl fun A hA ↦
            ((mem_extremalFamilyE0.mp (hM.1 (mem_of_mem_erase hA))).1).symm
    have hT_le : #T ≤ k * s - 1 := by
      by_cases hmn : k * s + k - 2 ≤ n
      · rw [card_filter_val_ge_lt hmn]; omega
      · have hsub_u : T ⊆ univ.filter fun y : Fin n ↦ k - 1 ≤ y.val := fun y hy ↦
          mem_filter.mpr ⟨mem_univ y, (mem_filter.mp hy).2.1⟩
        calc #T ≤ #(univ.filter fun y : Fin n ↦ k - 1 ≤ y.val) := card_le_card hsub_u
          _ = n - (k - 1) := card_filter_val_ge
          _ ≤ k * s - 1 := by omega
    have hcard_er : #(M.erase A₀) * k ≤ k * s - 1 := calc
      #(M.erase A₀) * k = #((M.erase A₀).biUnion id) := hsum
      _ ≤ #T := card_le_card (biUnion_subset.mpr hsub_T)
      _ ≤ k * s - 1 := hT_le
    have hlt_mul : #(M.erase A₀) * k < s * k := by rw [Nat.mul_comm s k]; omega
    have her_lt : #(M.erase A₀) < s := Nat.lt_of_mul_lt_mul_right hlt_mul
    rw [← card_erase_add_one hA₀M]; omega
  · let T : Finset (Fin n) := finInitialSegment n (k * s + k - 1)
    have hsub_T : ∀ A ∈ M, A ⊆ T := fun A hA ↦ by
      rcases (mem_extremalFamilyE0.mp (hM.1 hA)).2 with hlt | ⟨hle, _, _⟩ | h3
      · exact fun z hzA ↦ mem_finInitialSegment.mpr (by have := hlt z hzA; omega)
      · exact fun z hzA ↦ mem_finInitialSegment.mpr (by have := hle z hzA; omega)
      · exact absurd ⟨A, hA, h3⟩ hex
    have hsum : #M * k = #(M.biUnion id) := by
      rw [card_biUnion hM.2]
      calc #M * k = ∑ _A ∈ M, k := by simp
        _ = ∑ A ∈ M, #A := sum_congr rfl fun A hA ↦ ((mem_extremalFamilyE0.mp (hM.1 hA)).1).symm
    have hcard_M : #M * k ≤ k * s + k - 1 := calc
      #M * k = #(M.biUnion id) := hsum
      _ ≤ #T := card_le_card (biUnion_subset.mpr hsub_T)
      _ ≤ k * s + k - 1 := by rw [card_finInitialSegment]; exact Nat.min_le_right _ _
    have hlt_mul : #M * k < (s + 1) * k := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm s k]; omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt_mul)

/-- Extremal non-trivial `k`-graph `ℰ₁(n, k, s)` of Guo–Lu (2026) on `Fin n`: `k`-subsets inside
`{0, ..., ks + k - 3}`, together with `k`-subsets containing `0` and having exactly one element
`x ≥ ks + k - 2`. -/
def extremalFamilyE1 (n k s : ℕ) : Finset (Finset (Fin n)) :=
  ((univ : Finset (Fin n)).powersetCard k).filter fun A ↦
    (∀ x ∈ A, x.val < k * s + k - 2) ∨
      (∃ x : Fin n, k * s + k - 2 ≤ x.val ∧ x ∈ A ∧
        (∀ y ∈ A, y ≠ x → y.val < k * s + k - 2) ∧ (∃ z ∈ A, z.val = 0))

/-- Definitional unfolding of `extremalFamilyE1`. -/
theorem extremalFamilyE1_def (n k s : ℕ) :
    extremalFamilyE1 n k s =
      ((univ : Finset (Fin n)).powersetCard k).filter fun A ↦
        (∀ x ∈ A, x.val < k * s + k - 2) ∨
          (∃ x : Fin n, k * s + k - 2 ≤ x.val ∧ x ∈ A ∧
            (∀ y ∈ A, y ≠ x → y.val < k * s + k - 2) ∧ (∃ z ∈ A, z.val = 0)) := by
  unfold extremalFamilyE1; rfl

/-- Membership characterization for `extremalFamilyE1`. -/
@[simp, grind =]
theorem mem_extremalFamilyE1 {n k s : ℕ} {A : Finset (Fin n)} :
    A ∈ extremalFamilyE1 n k s ↔
      #A = k ∧
        ((∀ x ∈ A, x.val < k * s + k - 2) ∨
          (∃ x : Fin n, k * s + k - 2 ≤ x.val ∧ x ∈ A ∧
            (∀ y ∈ A, y ≠ x → y.val < k * s + k - 2) ∧ (∃ z ∈ A, z.val = 0))) := by
  simp [extremalFamilyE1_def]

/-- Every member of `extremalFamilyE1 n k s` has cardinality `k`. -/
theorem sized_extremalFamilyE1 (n k s : ℕ) :
    (extremalFamilyE1 n k s : Set (Finset (Fin n))).Sized k :=
  fun _ hA ↦ (mem_extremalFamilyE1.mp hA).1

/-- Exact cardinality of `extremalFamilyE1 n k s` for `2 ≤ k`, `1 ≤ s`, and `k * s + k ≤ n`. -/
theorem card_extremalFamilyE1 {n k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) (hn : k * s + k ≤ n) :
    #(extremalFamilyE1 n k s) =
      (k * s + k - 2).choose k + (n - (k * s + k - 2)) * (k * s + k - 3).choose (k - 2) := by
  have hks_ge : 2 ≤ k * s := two_le_mul hk hs
  let m : ℕ := k * s + k - 2
  have hm_pos : 0 < m := by omega
  have hm_le : m ≤ n := by omega
  let P1 : Finset (Finset (Fin n)) :=
    ((univ : Finset (Fin n)).powersetCard k).filter fun A ↦ ∀ x ∈ A, x.val < m
  let P2 : Finset (Finset (Fin n)) :=
    ((univ : Finset (Fin n)).powersetCard k).filter fun A ↦
      ∃ x : Fin n, m ≤ x.val ∧ x ∈ A ∧ (∀ y ∈ A, y ≠ x → y.val < m) ∧ (∃ z ∈ A, z.val = 0)
  have hsplit : extremalFamilyE1 n k s = P1 ∪ P2 := by
    ext A; simp only [mem_extremalFamilyE1, mem_union, mem_filter, mem_powersetCard, subset_univ,
      true_and, P1, P2, m]
    exact ⟨fun ⟨hAk, h⟩ ↦ h.elim (fun h1 ↦ Or.inl ⟨hAk, h1⟩) (fun h2 ↦ Or.inr ⟨hAk, h2⟩),
      fun h ↦ h.elim (fun ⟨hAk, h1⟩ ↦ ⟨hAk, Or.inl h1⟩) (fun ⟨hAk, h2⟩ ↦ ⟨hAk, Or.inr h2⟩)⟩
  have hdisj : Disjoint P1 P2 := disjoint_left.mpr fun A h1 h2 ↦ by
    obtain ⟨_, hlt⟩ := mem_filter.mp h1; obtain ⟨_, x, hxm, hxA, _, _⟩ := mem_filter.mp h2
    have := hlt x hxA; omega
  have hP1 : #P1 = m.choose k := by
    have hEq : P1 = (finInitialSegment n m).powersetCard k := by
      ext A; simp only [P1, mem_filter, mem_powersetCard, subset_iff, mem_univ, implies_true,
        true_and, mem_finInitialSegment]
      exact ⟨fun ⟨hAk, hlt⟩ ↦ ⟨hlt, hAk⟩, fun ⟨hsub, hAk⟩ ↦ ⟨hAk, hsub⟩⟩
    rw [hEq, card_powersetCard, card_finInitialSegment_of_le hm_le]
  let z₀ : Fin n := ⟨0, by omega⟩
  let R : Finset (Fin n) := univ.filter fun x : Fin n ↦ m ≤ x.val
  let S' : Finset (Fin n) := (finInitialSegment n m).erase z₀
  let ℬ : Finset (Finset (Fin n)) := S'.powersetCard (k - 2)
  have hS'_card : #S' = k * s + k - 3 := by
    rw [card_erase_of_mem (mem_finInitialSegment.mpr hm_pos), card_finInitialSegment_of_le hm_le]
    omega
  have hR_card : #R = n - m := card_filter_val_ge
  have hP2_eq : P2 = (R ×ˢ ℬ).image fun p ↦ insert p.1 (insert z₀ p.2) := by
    ext A; simp only [P2, R, ℬ, mem_filter, mem_powersetCard, subset_univ, true_and, mem_image,
      mem_product, mem_univ, Prod.exists]
    constructor
    · rintro ⟨hAk, x, hxm, hxA, hlt, z, hzA, hz0⟩
      have hzz₀ : z = z₀ := Fin.ext hz0; subst hzz₀
      have hxz₀ : x ≠ z₀ := fun h ↦ by have := congrArg Fin.val h; simp [z₀] at this; omega
      have hz₀er : z₀ ∈ A.erase x := mem_erase.mpr ⟨hxz₀.symm, hzA⟩
      refine ⟨x, (A.erase x).erase z₀, ⟨hxm, fun y hy ↦ ?_,
        by rw [card_erase_of_mem hz₀er, card_erase_of_mem hxA, hAk]; omega⟩,
        by rw [insert_erase hz₀er, insert_erase hxA]⟩
      obtain ⟨hyz₀, hyex⟩ := mem_erase.mp hy; obtain ⟨hyx, hyA⟩ := mem_erase.mp hyex
      exact mem_erase.mpr ⟨hyz₀, mem_finInitialSegment.mpr (hlt y hyA hyx)⟩
    · rintro ⟨x, B, ⟨hxm, hBS', hBk⟩, rfl⟩
      have hz₀B : z₀ ∉ B := fun h ↦ notMem_erase z₀ _ (hBS' h)
      have hx_inB : x ∉ insert z₀ B := fun h ↦
        (mem_insert.mp h).elim (fun h' ↦ by simp [z₀, h'] at hxm; omega)
          fun hxB ↦ by have := mem_finInitialSegment.mp (erase_subset z₀ _ (hBS' hxB)); omega
      refine ⟨by rw [card_insert_of_notMem hx_inB, card_insert_of_notMem hz₀B, hBk]; omega,
        x, hxm, mem_insert_self _ _, fun y hy hyx ↦ ?_,
        ⟨z₀, mem_insert_of_mem (mem_insert_self _ _), rfl⟩⟩
      rcases mem_insert.mp ((mem_insert.mp hy).resolve_left hyx) with rfl | hyB
      · exact hm_pos
      · exact mem_finInitialSegment.mp (erase_subset z₀ _ (hBS' hyB))
  have hinj : Set.InjOn (fun p : Fin n × Finset (Fin n) ↦ insert p.1 (insert z₀ p.2))
      ((R ×ˢ ℬ : Finset (Fin n × Finset (Fin n))) : Set (Fin n × Finset (Fin n))) := by
    rintro ⟨x₁, B₁⟩ h₁ ⟨x₂, B₂⟩ h₂ hEq
    obtain ⟨hx₁R, hB₁⟩ := mem_product.mp h₁; obtain ⟨_, hB₂⟩ := mem_product.mp h₂
    have hx₁m : m ≤ x₁.val := (mem_filter.mp hx₁R).2
    have hnot_in : ∀ (x : Fin n) (B : Finset (Fin n)), m ≤ x.val → B ∈ ℬ → x ∉ insert z₀ B :=
      fun x B hxm hB h ↦ (mem_insert.mp h).elim
        (fun h' ↦ by simp [z₀, h'] at hxm; omega)
        fun hxB ↦ by
          have := mem_finInitialSegment.mp (erase_subset z₀ _ ((mem_powersetCard.mp hB).1 hxB))
          omega
    have hx₁₂ : x₁ = x₂ := by
      have hx₁in : x₁ ∈ insert x₂ (insert z₀ B₂) := by
        change x₁ ∈ (fun p : Fin n × Finset (Fin n) ↦ insert p.1 (insert z₀ p.2)) (x₂, B₂)
        rw [← hEq]; exact mem_insert_self _ _
      exact (mem_insert.mp hx₁in).resolve_right (hnot_in x₁ B₂ hx₁m hB₂)
    subst hx₁₂
    have hinsEq : insert z₀ B₁ = insert z₀ B₂ := by
      have := congrArg (fun C ↦ C.erase x₁) hEq
      rwa [erase_insert (hnot_in x₁ B₁ hx₁m hB₁), erase_insert (hnot_in x₁ B₂ hx₁m hB₂)] at this
    have hz₀₁ : z₀ ∉ B₁ := fun h ↦ notMem_erase z₀ _ ((mem_powersetCard.mp hB₁).1 h)
    have hz₀₂ : z₀ ∉ B₂ := fun h ↦ notMem_erase z₀ _ ((mem_powersetCard.mp hB₂).1 h)
    have hBEq : B₁ = B₂ := by
      have := congrArg (fun C ↦ C.erase z₀) hinsEq
      rwa [erase_insert hz₀₁, erase_insert hz₀₂] at this
    exact Prod.ext rfl hBEq
  have hP2 : #P2 = (n - m) * (k * s + k - 3).choose (k - 2) := by
    rw [hP2_eq, card_image_of_injOn hinj, card_product, hR_card, card_powersetCard, hS'_card]
  rw [hsplit, card_union_of_disjoint hdisj, hP1, hP2]

/-- Monotonicity of `#(extremalFamilyE1 n k s)` in `n`. -/
theorem card_extremalFamilyE1_mono {n₁ n₂ k s : ℕ} (h : n₁ ≤ n₂) :
    #(extremalFamilyE1 n₁ k s) ≤ #(extremalFamilyE1 n₂ k s) := by
  let f : Fin n₁ ↪ Fin n₂ := Fin.castLEEmb h
  have hsub : (extremalFamilyE1 n₁ k s).image (Finset.map f) ⊆ extremalFamilyE1 n₂ k s := by
    intro B hB; obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
    rw [mem_extremalFamilyE1] at hA ⊢
    refine ⟨by rw [card_map, hA.1], ?_⟩
    rcases hA.2 with hlt | ⟨x, hxm, hxA, hlt, z, hzA, hz0⟩
    · exact Or.inl fun w hw ↦ by obtain ⟨u, hu, rfl⟩ := mem_map.mp hw; exact hlt u hu
    · refine Or.inr ⟨f x, hxm, mem_map_of_mem f hxA, fun w hw hwx ↦ ?_,
        ⟨f z, mem_map_of_mem f hzA, hz0⟩⟩
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hw; exact hlt u hu fun hux ↦ hwx (congrArg f hux)
  calc #(extremalFamilyE1 n₁ k s)
      = #((extremalFamilyE1 n₁ k s).image (Finset.map f)) :=
          (card_image_of_injective _ (Finset.map_injective f)).symm
    _ ≤ #(extremalFamilyE1 n₂ k s) := card_le_card hsub

/-- For `2 ≤ k`, `1 ≤ s`, and `k * s + k ≤ n`, `extremalFamilyE1 n k s` has no isolated vertex. -/
theorem hasNoIsolatedVertex_extremalFamilyE1 {n k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s)
    (hn : k * s + k ≤ n) : HasNoIsolatedVertex (extremalFamilyE1 n k s) := by
  rw [hasNoIsolatedVertex_iff]; intro v
  have hks_ge : 2 ≤ k * s := two_le_mul hk hs
  let m : ℕ := k * s + k - 2
  by_cases hv : v.val < m
  · let S : Finset (Fin n) := finInitialSegment n m
    have hS_er : k - 1 ≤ #(S.erase v) := by
      rw [card_erase_of_mem (mem_finInitialSegment.mpr hv),
        card_finInitialSegment_of_le (by omega)]
      omega
    obtain ⟨B, hBsub, hBcard⟩ := exists_subset_card_eq hS_er
    have hvB : v ∉ B := fun h ↦ notMem_erase v S (hBsub h)
    refine ⟨insert v B, mem_extremalFamilyE1.mpr
      ⟨by rw [card_insert_of_notMem hvB, hBcard]; omega, Or.inl fun x hx ↦
        (mem_insert.mp hx).elim (· ▸ hv)
          (fun h ↦ mem_finInitialSegment.mp (erase_subset v S (hBsub h)))⟩, mem_insert_self v B⟩
  · push Not at hv
    let z₀ : Fin n := ⟨0, by omega⟩
    let S' : Finset (Fin n) := (finInitialSegment n m).erase z₀
    have hS'card : k - 2 ≤ #S' := by
      rw [card_erase_of_mem (mem_finInitialSegment.mpr (by dsimp [z₀]; omega)),
        card_finInitialSegment_of_le (by omega : m ≤ n)]
      omega
    obtain ⟨B, hBsub, hBcard⟩ := exists_subset_card_eq hS'card
    have hz₀B : z₀ ∉ B := fun h ↦ notMem_erase z₀ _ (hBsub h)
    have hv_inB : v ∉ insert z₀ B := fun h ↦ (mem_insert.mp h).elim
      (fun hEq ↦ by have := congrArg Fin.val hEq; simp [z₀] at this; omega)
      fun hvB ↦ by have := mem_finInitialSegment.mp (erase_subset z₀ _ (hBsub hvB)); omega
    refine ⟨insert v (insert z₀ B), mem_extremalFamilyE1.mpr
      ⟨by rw [card_insert_of_notMem hv_inB, card_insert_of_notMem hz₀B, hBcard]; omega,
        Or.inr ⟨v, hv, mem_insert_self _ _, fun y hy hyv ↦ ?_,
          ⟨z₀, mem_insert_of_mem (mem_insert_self _ _), rfl⟩⟩⟩, mem_insert_self _ _⟩
    rcases mem_insert.mp ((mem_insert.mp hy).resolve_left hyv) with rfl | hyB
    · simp [z₀]; omega
    · exact mem_finInitialSegment.mp (erase_subset z₀ _ (hBsub hyB))

/-- For `1 ≤ k` and `1 ≤ s`, `setMatchingNum (extremalFamilyE1 n k s) ≤ s`. -/
theorem setMatchingNum_extremalFamilyE1_le {n k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) :
    setMatchingNum (extremalFamilyE1 n k s) ≤ s := by
  rw [setMatchingNum_le_iff]; intro M hM
  let T : Finset (Fin n) := finInitialSegment n (k * s + k - 2)
  have hks_ge : 1 ≤ k * s := Nat.mul_pos hk hs
  by_cases hex : ∃ A₀ ∈ M, ∃ x : Fin n, k * s + k - 2 ≤ x.val ∧ x ∈ A₀ ∧
      (∀ y ∈ A₀, y ≠ x → y.val < k * s + k - 2) ∧ (∃ z ∈ A₀, z.val = 0)
  · obtain ⟨A₀, hA₀M, x₀, _, hx₀A₀, hlt₀, z₀, hz₀A₀, hz₀val⟩ := hex
    have hsub_er : ∀ A ∈ M.erase A₀, A ⊆ T := fun A hA ↦ by
      obtain ⟨hAne, hAM⟩ := mem_erase.mp hA
      rcases (mem_extremalFamilyE1.mp (hM.1 hAM)).2 with hlt | ⟨x, _, _, _, z, hzA, hzval⟩
      · exact fun y hyA ↦ mem_finInitialSegment.mpr (hlt y hyA)
      · exact absurd (Finset.disjoint_left.mp (hM.2 hAM hA₀M hAne) hzA
          ((Fin.ext (hzval.trans hz₀val.symm) : z = z₀) ▸ hz₀A₀)) False.elim
    have hA₀_inter : k - 1 ≤ #(A₀ ∩ T) := by
      have hsub : A₀.erase x₀ ⊆ A₀ ∩ T := fun y hy ↦ by
        obtain ⟨hyx₀, hyA₀⟩ := mem_erase.mp hy
        exact mem_inter.mpr ⟨hyA₀, mem_finInitialSegment.mpr (hlt₀ y hyA₀ hyx₀)⟩
      calc k - 1 = #(A₀.erase x₀) := by
            rw [card_erase_of_mem hx₀A₀, (mem_extremalFamilyE1.mp (hM.1 hA₀M)).1]
        _ ≤ #(A₀ ∩ T) := card_le_card hsub
    have h_er_disj_A₀ : Disjoint ((M.erase A₀).biUnion id) (A₀ ∩ T) :=
      disjoint_left.mpr fun y hy₁ hy₂ ↦ by
        obtain ⟨A, hA, hyA⟩ := mem_biUnion.mp hy₁
        exact Finset.disjoint_left.mp (hM.2 (mem_of_mem_erase hA) hA₀M (mem_erase.mp hA).1)
          hyA (mem_inter.mp hy₂).1
    have hsum_er : #(M.erase A₀) * k = #((M.erase A₀).biUnion id) := by
      rw [card_biUnion fun A hA B hB hAB ↦
        hM.2 (mem_of_mem_erase hA) (mem_of_mem_erase hB) hAB]
      calc #(M.erase A₀) * k = ∑ _A ∈ M.erase A₀, k := by simp
        _ = ∑ A ∈ M.erase A₀, #A := sum_congr rfl fun A hA ↦
            ((mem_extremalFamilyE1.mp (hM.1 (mem_of_mem_erase hA))).1).symm
    have hcard_le : #(M.erase A₀) * k + (k - 1) ≤ k * s + k - 2 := calc
      #(M.erase A₀) * k + (k - 1) ≤ #((M.erase A₀).biUnion id) + #(A₀ ∩ T) :=
          Nat.add_le_add hsum_er.le hA₀_inter
      _ = #((M.erase A₀).biUnion id ∪ (A₀ ∩ T)) := (card_union_of_disjoint h_er_disj_A₀).symm
      _ ≤ #T := card_le_card (union_subset (biUnion_subset.mpr hsub_er) inter_subset_right)
      _ ≤ k * s + k - 2 := by rw [card_finInitialSegment]; exact Nat.min_le_right _ _
    have hlt_mul : #(M.erase A₀) * k < s * k := by rw [Nat.mul_comm s k]; omega
    have her_lt : #(M.erase A₀) < s := Nat.lt_of_mul_lt_mul_right hlt_mul
    rw [← card_erase_add_one hA₀M]; omega
  · have hsub_T : ∀ A ∈ M, A ⊆ T := fun A hA ↦ by
      rcases (mem_extremalFamilyE1.mp (hM.1 hA)).2 with hlt | h2
      · exact fun y hyA ↦ mem_finInitialSegment.mpr (hlt y hyA)
      · exact absurd ⟨A, hA, h2⟩ hex
    have hsum : #M * k = #(M.biUnion id) := by
      rw [card_biUnion hM.2]
      calc #M * k = ∑ _A ∈ M, k := by simp
        _ = ∑ A ∈ M, #A := sum_congr rfl fun A hA ↦ ((mem_extremalFamilyE1.mp (hM.1 hA)).1).symm
    have hle : #M * k ≤ k * s + k - 2 := calc
      #M * k = #(M.biUnion id) := hsum
      _ ≤ #T := card_le_card (biUnion_subset.mpr hsub_T)
      _ ≤ k * s + k - 2 := by rw [card_finInitialSegment]; exact Nat.min_le_right _ _
    have hlt_mul : #M * k < (s + 1) * k := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm s k]; omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt_mul)

/-- Up-to-permutation subgraph containment on `Fin n`: `ℱ` embeds into `𝒢` under some vertex
permutation `σ : Equiv.Perm (Fin n)`. -/
def IsPermSubfamily {n : ℕ} (ℱ 𝒢 : Finset (Finset (Fin n))) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ℱ.image (Finset.map σ.toEmbedding) ⊆ 𝒢

/-- Definitional unfolding of `IsPermSubfamily`. -/
theorem isPermSubfamily_def {n : ℕ} (ℱ 𝒢 : Finset (Finset (Fin n))) :
    IsPermSubfamily ℱ 𝒢 =
      (∃ σ : Equiv.Perm (Fin n), ℱ.image (Finset.map σ.toEmbedding) ⊆ 𝒢) := by
  unfold IsPermSubfamily; rfl

/-- Characterization of `IsPermSubfamily`. -/
@[simp, grind =]
theorem isPermSubfamily_iff {n : ℕ} {ℱ 𝒢 : Finset (Finset (Fin n))} :
    IsPermSubfamily ℱ 𝒢 ↔ ∃ σ : Equiv.Perm (Fin n), ℱ.image (Finset.map σ.toEmbedding) ⊆ 𝒢 := by
  rw [isPermSubfamily_def]

/-- Reflexivity of `IsPermSubfamily`. -/
theorem isPermSubfamily_refl {n : ℕ} (ℱ : Finset (Finset (Fin n))) : IsPermSubfamily ℱ ℱ :=
  ⟨Equiv.refl _, fun _ hA ↦ by obtain ⟨A, hAℱ, rfl⟩ := mem_image.mp hA; simpa using hAℱ⟩

/-- Subset inclusion implies `IsPermSubfamily`. -/
theorem IsPermSubfamily.of_subset {n : ℕ} {ℱ 𝒢 : Finset (Finset (Fin n))} (h : ℱ ⊆ 𝒢) :
    IsPermSubfamily ℱ 𝒢 :=
  ⟨Equiv.refl _, fun _ hA ↦ by obtain ⟨A, hAℱ, rfl⟩ := mem_image.mp hA; simpa using h hAℱ⟩

/-- Constructing `IsPermSubfamily` from an explicit permutation witness. -/
theorem IsPermSubfamily.subset_of_perm {n : ℕ} {ℱ 𝒢 : Finset (Finset (Fin n))}
    (σ : Equiv.Perm (Fin n)) (h : ℱ.image (Finset.map σ.toEmbedding) ⊆ 𝒢) :
    IsPermSubfamily ℱ 𝒢 :=
  ⟨σ, h⟩

/-- Transitivity of `IsPermSubfamily`. -/
theorem IsPermSubfamily.trans {n : ℕ} {ℱ 𝒢 ℋ : Finset (Finset (Fin n))}
    (h₁ : IsPermSubfamily ℱ 𝒢) (h₂ : IsPermSubfamily 𝒢 ℋ) : IsPermSubfamily ℱ ℋ := by
  obtain ⟨σ₁, hσ₁⟩ := h₁; obtain ⟨σ₂, hσ₂⟩ := h₂
  refine ⟨σ₁.trans σ₂, fun C hC ↦ ?_⟩
  obtain ⟨A, hAℱ, rfl⟩ := mem_image.mp hC
  have h2 := hσ₂ (mem_image_of_mem _ (hσ₁ (mem_image_of_mem _ hAℱ)))
  rwa [map_map] at h2

/-- Left monotonicity of `IsPermSubfamily`. -/
theorem IsPermSubfamily.mono_left {n : ℕ} {ℱ' ℱ 𝒢 : Finset (Finset (Fin n))}
    (hsub : ℱ' ⊆ ℱ) (h : IsPermSubfamily ℱ 𝒢) : IsPermSubfamily ℱ' 𝒢 :=
  (IsPermSubfamily.of_subset hsub).trans h

/-- Right monotonicity of `IsPermSubfamily`. -/
theorem IsPermSubfamily.mono_right {n : ℕ} {ℱ 𝒢 𝒢' : Finset (Finset (Fin n))}
    (h : IsPermSubfamily ℱ 𝒢) (hsub : 𝒢 ⊆ 𝒢') : IsPermSubfamily ℱ 𝒢' :=
  h.trans (IsPermSubfamily.of_subset hsub)

/-- `IsPermSubfamily ℱ 𝒢` implies `#ℱ ≤ #𝒢`. -/
theorem IsPermSubfamily.card_le {n : ℕ} {ℱ 𝒢 : Finset (Finset (Fin n))}
    (h : IsPermSubfamily ℱ 𝒢) : #ℱ ≤ #𝒢 := by
  obtain ⟨σ, hσ⟩ := h
  calc #ℱ = #(ℱ.image (Finset.map σ.toEmbedding)) :=
        (card_image_of_injective _ (Finset.map_injective σ.toEmbedding)).symm
    _ ≤ #𝒢 := card_le_card hσ

/-- `IsPermSubfamily` pulls back `Set.Sized`. -/
theorem IsPermSubfamily.sized {n k : ℕ} {ℱ 𝒢 : Finset (Finset (Fin n))}
    (hsz : (𝒢 : Set (Finset (Fin n))).Sized k) (h : IsPermSubfamily ℱ 𝒢) :
    (ℱ : Set (Finset (Fin n))).Sized k := fun A hA ↦ by
  obtain ⟨σ, hσ⟩ := h; simpa only [card_map] using hsz (hσ (mem_image_of_mem _ hA))

/-- `IsPermSubfamily` preserves the matching bound `setMatchingNum ℱ ≤ setMatchingNum 𝒢`. -/
theorem IsPermSubfamily.setMatchingNum_le {n : ℕ} {ℱ 𝒢 : Finset (Finset (Fin n))}
    (h : IsPermSubfamily ℱ 𝒢) : setMatchingNum ℱ ≤ setMatchingNum 𝒢 := by
  obtain ⟨σ, hσ⟩ := h
  calc setMatchingNum ℱ
      = setMatchingNum (ℱ.image (Finset.map σ.toEmbedding)) :=
          (setMatchingNum_image_equiv σ ℱ).symm
    _ ≤ setMatchingNum 𝒢 := setMatchingNum_mono hσ

end ExtremalFamilies

end Papers.arxiv_2404_09720
