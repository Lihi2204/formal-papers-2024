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

public import Papers.arxiv_2412_07974.Switching
public import Papers.arxiv_2412_07974.CaseFourEquality

/-!
# Structural Classification of Large Non-Trivial Intersecting Families

This module proves the main structural theorem (`\label{thmclass2}`, Parts 1 and 2) of Andrey
Kupavskii, *Structure of non-trivial intersecting families* (`arXiv:2412.07974`), together with the
supporting structural identities for `𝒥_1` and `ℰ_l`, under standard Lean axioms.

## Main declarations

- `familyJ_one_eq_familyH`: identification of `𝒥_1` with the Hilton–Milner family `ℋ_k`.
- `link_familyE_eq_top`: equality `ℰ_l(1) = ℰ_{n - k}(1)` for `k ≤ l ≤ n - k`.
- `thmclass2_part1`: first part of the main structural classification, proving `#ℱ ≤ #ℱ'` with
  uniqueness for `k ≥ 5`, the sharp three-family
  characterization `(ℰ_{n - 4}, 𝒥_2, ℋ_2)` for `k = 4, t = 3`, and the low-diversity
  `(ℰ_{n - 4}, 𝒥_2)` characterization under `ℱ.diversity ≤ n - 4`.
- `thmclass2_part2`: second part of the main structural classification, proving `#ℱ ≤ #(𝒥_{k - t
  + 1})` and characterizing equality for both
  `n ≥ 3k - t` and `2k + 1 ≤ n < 3k - t`.

## Source correspondence

- `\label{thmclass2}`, `\label{eqclass2}`: `thmclass2_part1`,
  `thmclass2_part2`.

## Formalization Notes

In `\label{thmclass2}` (`main.tex:107`), for `k = 4` and `t = 3`, the source states that equality
`#ℱ = #ℱ'` holds if and only if `ℱ` is isomorphic to `ℰ_{n - 4}` or `𝒥_2`. As witnessed by
`thm1_4_k4_erratum_counterexample` (in `Papers.arxiv_2412_07974.CaseFourEquality`), `ℋ_2`
(`n ≥ 9`) also satisfies all hypotheses and attains `#ℋ_2 = #ℱ'` while having diversity
`(n - 3).choose 2`, so it is isomorphic to neither `ℰ_{n - 4}` nor `𝒥_2`. `thmclass2_part1`
establishes both the unconditional three-family characterization (`ℰ_{n - 4}`, `𝒥_2`, `ℋ_2`) and
the two-family characterization under `ℱ.diversity ≤ n - 4`.
-/

namespace Papers.arxiv_2412_07974

open Finset

/-! ### Private Helpers: Permutations, Subtype Reduction, and Pair Classification -/

private lemma map_equiv_trans {n : ℕ} (e₁ e₂ : Fin n ≃ Fin n) (S : Finset (Fin n)) :
    S.map (e₁.trans e₂).toEmbedding = (S.map e₁.toEmbedding).map e₂.toEmbedding := by
  ext y
  simp only [mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨e₁ a, ⟨a, ha, rfl⟩, h⟩, fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, h⟩⟩

private lemma map_equiv_fix_eq {n : ℕ} {S : Finset (Fin n)} (e : Fin n ≃ Fin n)
    (hfix : ∀ x ∈ S, e x = x) :
    S.map e.toEmbedding = S := by
  ext y
  simp only [mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, hx, h⟩
    rw [← h, hfix x hx]
    exact hx
  · intro hy
    exact ⟨y, hy, hfix y hy⟩

private lemma exists_equiv_fix_subset {n : ℕ} {P S₁ S₂ : Finset (Fin n)}
    (h1 : Disjoint P S₁) (h2 : Disjoint P S₂) (hcard : #S₁ = #S₂) :
    ∃ e : Fin n ≃ Fin n, (∀ x ∈ P, e x = x) ∧ S₁.map e.toEmbedding = S₂ := by
  let φ : {x : Fin n // x ∈ S₁} ≃ {y : Fin n // y ∈ S₂} :=
    Fintype.equivOfCardEq (by simp [hcard])
  let ψ : {x : Fin n // x ∈ P ∪ S₁} ≃ {y : Fin n // y ∈ P ∪ S₂} :=
    { toFun := fun ⟨x, hx⟩ ↦ if hP : x ∈ P then ⟨x, mem_union_left _ hP⟩
        else ⟨(φ ⟨x, (mem_union.mp hx).resolve_left hP⟩).1, mem_union_right _ (φ _).2⟩
      invFun := fun ⟨y, hy⟩ ↦ if hP : y ∈ P then ⟨y, mem_union_left _ hP⟩
        else ⟨(φ.symm ⟨y, (mem_union.mp hy).resolve_left hP⟩).1, mem_union_right _ (φ.symm _).2⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        by_cases hP : x ∈ P
        · simp [hP]
        · simp [hP, Finset.disjoint_right.mp h2]
      right_inv := fun ⟨y, hy⟩ ↦ by
        by_cases hP : y ∈ P
        · simp [hP]
        · simp [hP, Finset.disjoint_right.mp h1] }
  have hS : ∀ x (hx : x ∈ S₁), ψ.extendSubtype x = (φ ⟨x, hx⟩).1 := fun x hx ↦ by
    simp [Equiv.extendSubtype_apply_of_mem, hx, Finset.disjoint_right.mp h1 hx, ψ]
  refine ⟨ψ.extendSubtype, fun x hx ↦ by simp [Equiv.extendSubtype_apply_of_mem, hx, ψ], ?_⟩
  ext y
  simp only [mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, hx, h⟩
    rw [← h, hS x hx]
    exact (φ ⟨x, hx⟩).2
  · intro hy
    exact ⟨(φ.symm ⟨y, hy⟩).1, (φ.symm ⟨y, hy⟩).2, by simp [hS]⟩

private lemma exists_equiv_fix_three_subsets {n : ℕ} {P S₁ S₂ S₃ T₁ T₂ T₃ : Finset (Fin n)}
    (hPS₁ : Disjoint P S₁) (hPS₂ : Disjoint P S₂) (hPS₃ : Disjoint P S₃)
    (hS₁₂ : Disjoint S₁ S₂) (hS₁₃ : Disjoint S₁ S₃) (hS₂₃ : Disjoint S₂ S₃)
    (hPT₁ : Disjoint P T₁) (hPT₂ : Disjoint P T₂) (hPT₃ : Disjoint P T₃)
    (hT₁₂ : Disjoint T₁ T₂) (hT₁₃ : Disjoint T₁ T₃) (hT₂₃ : Disjoint T₂ T₃)
    (hc₁ : #S₁ = #T₁) (hc₂ : #S₂ = #T₂) (hc₃ : #S₃ = #T₃) :
    ∃ e : Fin n ≃ Fin n, (∀ x ∈ P, e x = x) ∧ S₁.map e.toEmbedding = T₁ ∧
      S₂.map e.toEmbedding = T₂ ∧ S₃.map e.toEmbedding = T₃ := by
  obtain ⟨e₁, hfix₁, hm₁⟩ := exists_equiv_fix_subset hPS₁ hPT₁ hc₁
  have hPmap₁ : P.map e₁.toEmbedding = P := map_equiv_fix_eq e₁ hfix₁
  have hdisj₂ : Disjoint (P ∪ T₁) (S₂.map e₁.toEmbedding) := by
    rw [← hPmap₁, ← hm₁, ← map_union, disjoint_map]
    exact disjoint_union_left.mpr ⟨hPS₂, hS₁₂⟩
  obtain ⟨e₂, hfix₂, hm₂⟩ := exists_equiv_fix_subset hdisj₂
    (disjoint_union_left.mpr ⟨hPT₂, hT₁₂⟩) (by rw [card_map, hc₂])
  let e₁₂ := e₁.trans e₂
  have hfix₁₂ : ∀ x ∈ P, e₁₂ x = x := fun x hx ↦ by
    simp only [e₁₂, Equiv.trans_apply]
    rw [hfix₁ x hx]
    exact hfix₂ x (mem_union_left _ hx)
  have hm₁' : S₁.map e₁₂.toEmbedding = T₁ := by
    rw [map_equiv_trans, hm₁]
    exact map_equiv_fix_eq e₂ (fun x hx ↦ hfix₂ x (mem_union_right _ hx))
  have hm₂' : S₂.map e₁₂.toEmbedding = T₂ := by
    rw [map_equiv_trans, hm₂]
  have hPmap₁₂ : P.map e₁₂.toEmbedding = P := map_equiv_fix_eq e₁₂ hfix₁₂
  have hdisj₃ : Disjoint (P ∪ T₁ ∪ T₂) (S₃.map e₁₂.toEmbedding) := by
    rw [← hPmap₁₂, ← hm₁', ← hm₂', ← map_union, ← map_union, disjoint_map]
    exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hPS₃, hS₁₃⟩, hS₂₃⟩
  obtain ⟨e₃, hfix₃, hm₃⟩ := exists_equiv_fix_subset hdisj₃
    (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hPT₃, hT₁₃⟩, hT₂₃⟩)
    (by rw [card_map, hc₃])
  refine ⟨e₁₂.trans e₃, fun x hx ↦ ?_, ?_, ?_, ?_⟩
  · simp only [Equiv.trans_apply]
    rw [hfix₁₂ x hx]
    exact hfix₃ x (mem_union_left _ (mem_union_left _ hx))
  · rw [map_equiv_trans, hm₁']
    exact map_equiv_fix_eq e₃ (fun x hx ↦ hfix₃ x (mem_union_left _ (mem_union_right _ hx)))
  · rw [map_equiv_trans, hm₂']
    exact map_equiv_fix_eq e₃ (fun x hx ↦ hfix₃ x (mem_union_right _ hx))
  · rw [map_equiv_trans, hm₃]

private lemma isMinimalCommonInter_familyJ_pair {n k i : ℕ} (hi2 : 2 ≤ i) (hik : i ≤ k)
    (hki : k + i ≤ n) :
    IsMinimalCommonInter n {intervalI n k 1, intervalI n k i} := by
  have hci_pair : commonInter n {intervalI n k 1, intervalI n k i} = finIcc n (i + 1) (k + 1) := by
    ext x
    simp only [mem_commonInter, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq,
      intervalI_def, mem_finIcc]
    have hx := x.isLt
    omega
  have hne := intervalI_one_ne_of_ge_two (by omega) hi2 hki
  rw [isMinimalCommonInter_iff]
  intro M hM
  rw [hci_pair, card_finIcc (by omega) (by omega) (by omega)]
  rcases mem_insert.mp hM with rfl | hM2
  · have her : ({intervalI n k 1, intervalI n k i} : Finset _).erase (intervalI n k 1) =
        {intervalI n k i} := by
      ext X
      simp only [mem_erase, mem_insert, mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_left h1, fun h ↦ ⟨h ▸ hne.symm, Or.inr h⟩⟩
    rw [her, commonInter_singleton, card_intervalI hki]
    omega
  · rw [mem_singleton.mp hM2]
    have her : ({intervalI n k 1, intervalI n k i} : Finset _).erase (intervalI n k i) =
        {intervalI n k 1} := by
      ext X
      simp only [mem_erase, mem_insert, mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_right h1, fun h ↦ ⟨h ▸ hne, Or.inl h⟩⟩
    rw [her, commonInter_singleton, card_intervalI (by omega)]
    omega

private lemma maxIntersectingWithAvoid_four_three_iso_familyJ {n : ℕ} (hn : 8 < n)
    {ℳ : Finset (Finset (Fin n))} (hℳ_sz : (ℳ : Set (Finset (Fin n))).Sized 4)
    (hℳ_av : ∀ M ∈ ℳ, (⟨0, by omega⟩ : Fin n) ∉ M)
    (hℳ_min : IsMinimalCommonInter n ℳ) (hℳ_ci : #(commonInter n ℳ) = 3) :
    Finset.FamilyIsomorphic (maxIntersectingWithAvoid n 4 ℳ) (familyJ n 4 2) := by
  have hn0 : 0 < n := by omega
  have hℳ_le : #ℳ ≤ 2 := by
    have h := card_le_sub_add_one_of_isMinimalCommonInter hℳ_sz hℳ_min (by omega)
    omega
  have hℳ_ge : 2 ≤ #ℳ := by
    by_contra hlt
    interval_cases hz : #ℳ
    · rw [card_eq_zero.mp hz, commonInter_empty, card_univ, Fintype.card_fin] at hℳ_ci
      omega
    · obtain ⟨M, hMeq⟩ := card_eq_one.mp hz
      have hc : #M = 4 := hℳ_sz (hMeq ▸ mem_singleton_self M)
      rw [hMeq, commonInter_singleton, hc] at hℳ_ci
      omega
  have hℳ_card : #ℳ = 2 := by omega
  obtain ⟨M₁, M₂, hMne, rfl⟩ := card_eq_two.mp hℳ_card
  set C := commonInter n {M₁, M₂}
  have h0C : (⟨0, hn0⟩ : Fin n) ∉ C :=
    fun h0 ↦ hℳ_av M₁ (mem_insert_self _ _) (commonInter_subset_of_mem (mem_insert_self _ _) h0)
  have hsub₁ : C ⊆ M₁ := commonInter_subset_of_mem (mem_insert_self _ _)
  have hsub₂ : C ⊆ M₂ := commonInter_subset_of_mem (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨x₁, hx₁⟩ := card_eq_one.mp (show #(M₁ \ C) = 1 by
    rw [card_sdiff_of_subset hsub₁, hℳ_sz (mem_insert_self _ _), hℳ_ci])
  obtain ⟨x₂, hx₂⟩ := card_eq_one.mp (show #(M₂ \ C) = 1 by
    rw [card_sdiff_of_subset hsub₂, hℳ_sz (mem_insert_of_mem (mem_singleton_self _)), hℳ_ci])
  have hM₁_eq : M₁ = insert x₁ C := by
    rw [← union_sdiff_of_subset hsub₁, hx₁, union_comm, singleton_union]
  have hM₂_eq : M₂ = insert x₂ C := by
    rw [← union_sdiff_of_subset hsub₂, hx₂, union_comm, singleton_union]
  have hxne : x₁ ≠ x₂ := fun h ↦ hMne (by rw [hM₁_eq, hM₂_eq, h])
  have hx₁_in : x₁ ∈ M₁ \ C := hx₁ ▸ mem_singleton_self x₁
  have hx₂_in : x₂ ∈ M₂ \ C := hx₂ ▸ mem_singleton_self x₂
  have hx₁0 : x₁ ≠ ⟨0, hn0⟩ :=
    fun h ↦ hℳ_av M₁ (mem_insert_self _ _) (h ▸ (mem_sdiff.mp hx₁_in).1)
  have hx₂0 : x₂ ≠ ⟨0, hn0⟩ :=
    fun h ↦ hℳ_av M₂ (mem_insert_of_mem (mem_singleton_self _)) (h ▸ (mem_sdiff.mp hx₂_in).1)
  have hdisjC12 : Disjoint C ({x₁, x₂} : Finset (Fin n)) := by
    rw [Finset.disjoint_right]
    intro x hx hxC
    rcases mem_insert.mp hx with rfl | hx'
    · exact (mem_sdiff.mp hx₁_in).2 hxC
    · rw [mem_singleton.mp hx'] at hxC
      exact (mem_sdiff.mp hx₂_in).2 hxC
  obtain ⟨e, hfix0, hmC, hm12, _⟩ := exists_equiv_fix_three_subsets
    (P := {⟨0, hn0⟩}) (S₁ := C) (S₂ := {x₁, x₂}) (S₃ := ∅)
    (T₁ := finIcc n 2 4) (T₂ := finIcc n 5 6) (T₃ := ∅)
    (disjoint_singleton_left.mpr h0C)
    (disjoint_singleton_left.mpr (by simp [hx₁0.symm, hx₂0.symm]))
    (disjoint_empty_right _)
    hdisjC12 (disjoint_empty_right _) (disjoint_empty_right _)
    (disjoint_singleton_left.mpr (zero_notMem_finIcc (by omega) hn0))
    (disjoint_singleton_left.mpr (zero_notMem_finIcc (by omega) hn0))
    (disjoint_empty_right _)
    (disjoint_finIcc_of_lt (by omega)) (disjoint_empty_right _) (disjoint_empty_right _)
    (by rw [hℳ_ci, card_finIcc (by omega) (by omega) (by omega)])
    (by rw [card_pair hxne, card_finIcc (by omega) (by omega) (by omega)])
    rfl
  have he0 : e ⟨0, hn0⟩ = ⟨0, hn0⟩ := hfix0 ⟨0, hn0⟩ (mem_singleton_self _)
  have hℳ_map : ({M₁, M₂} : Finset (Finset (Fin n))).map e.finsetCongr.toEmbedding =
      familyEAvoid n 4 2 := by
    rw [familyEAvoid_def]
    ext A
    simp only [mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply, mem_insert,
      mem_singleton, mem_image]
    constructor
    · rintro ⟨B, rfl | rfl, rfl⟩
      · refine ⟨e x₁, hm12 ▸ mem_map_of_mem _ (mem_insert_self _ _), ?_⟩
        rw [hM₁_eq, map_insert, hmC]
        rfl
      · refine ⟨e x₂, hm12 ▸ mem_map_of_mem _ (mem_insert_of_mem (mem_singleton_self _)), ?_⟩
        rw [hM₂_eq, map_insert, hmC]
        rfl
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := mem_map.mp (hm12 ▸ hy)
      rcases mem_insert.mp hx with rfl | hx'
      · refine ⟨M₁, Or.inl rfl, ?_⟩
        rw [hM₁_eq, map_insert, hmC]
      · refine ⟨M₂, Or.inr rfl, ?_⟩
        rw [mem_singleton.mp hx', hM₂_eq, map_insert, hmC]
  refine (Finset.familyIsomorphic_iff.mpr ⟨e, ?_⟩).trans
    (familyE_two_iso_familyJ_two (by omega) (by omega))
  rw [← maxIntersectingWithAvoid_map_equiv hn0 e he0, hℳ_map, familyE_def]

private lemma subtype_card_eq_of_subset {α : Type*} [DecidableEq α] {Y S : Finset α}
    (hS : S ⊆ Y) : #(S.subtype (· ∈ Y)) = #S := by
  rw [← card_map (Function.Embedding.subtype (· ∈ Y))]
  congr 1
  ext x
  simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨_, _, hyS, hyx⟩ ↦ hyx ▸ hyS, fun hxS ↦ ⟨x, hS hxS, hxS, rfl⟩⟩

private lemma subtype_injOn_subsets {α : Type*} [DecidableEq α] {Y : Finset α}
    {𝒮 : Finset (Finset α)} (hS : ∀ S ∈ 𝒮, S ⊆ Y) :
    Set.InjOn (Finset.subtype (· ∈ Y)) 𝒮 := by
  intro S₁ h₁ S₂ h₂ hEq
  ext x
  by_cases hx : x ∈ Y
  · simpa [mem_subtype] using Finset.ext_iff.mp hEq ⟨x, hx⟩
  · exact ⟨fun h ↦ (hx (hS S₁ (mem_coe.mp h₁) h)).elim,
      fun h ↦ (hx (hS S₂ (mem_coe.mp h₂) h)).elim⟩

private lemma transversalNum_subtype_eq {α : Type*} [DecidableEq α] {Y : Finset α}
    {𝒜 : Finset (Finset α)} (h𝒜 : ∀ A ∈ 𝒜, A ⊆ Y) :
    (𝒜.image (Finset.subtype (· ∈ Y))).transversalNum = 𝒜.transversalNum := by
  apply le_antisymm
  · rw [Finset.le_transversalNum_iff]
    intro T hT
    have htr : (𝒜.image (Finset.subtype (· ∈ Y))).IsTransversal (T.subtype (· ∈ Y)) := by
      intro E' hE'
      obtain ⟨E, hE, rfl⟩ := mem_image.mp hE'
      obtain ⟨x, hx⟩ := hT E hE
      obtain ⟨hxT, hxE⟩ := mem_inter.mp hx
      exact ⟨⟨x, h𝒜 E hE hxE⟩, mem_inter.mpr ⟨mem_subtype.mpr hxT, mem_subtype.mpr hxE⟩⟩
    refine htr.transversalNum_le.trans ?_
    have hle : #(T.subtype (· ∈ Y)) ≤ #T := by
      rw [← card_map (Function.Embedding.subtype (· ∈ Y))]
      refine card_le_card fun x hx ↦ ?_
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      exact mem_subtype.mp hy
    exact_mod_cast hle
  · rw [Finset.le_transversalNum_iff]
    intro T' hT'
    let T : Finset α := T'.map (Function.Embedding.subtype (· ∈ Y))
    have htr : 𝒜.IsTransversal T := by
      intro E hE
      obtain ⟨y, hy⟩ := hT' (E.subtype (· ∈ Y)) (mem_image_of_mem _ hE)
      obtain ⟨hyT', hyE⟩ := mem_inter.mp hy
      exact ⟨y.1, mem_inter.mpr ⟨mem_map_of_mem _ hyT', mem_subtype.mp hyE⟩⟩
    simpa [T, card_map] using htr.transversalNum_le

private lemma isMinimalTransversalFamily_subtype {α : Type*} [DecidableEq α] {Y : Finset α}
    {𝒜 : Finset (Finset α)} (h𝒜 : ∀ A ∈ 𝒜, A ⊆ Y) {r : ℕ}
    (hmin : 𝒜.IsMinimalTransversalFamily r) :
    (𝒜.image (Finset.subtype (· ∈ Y))).IsMinimalTransversalFamily r := by
  have hsub_map : ∀ T : Finset {x : α // x ∈ Y},
      (T.map (Function.Embedding.subtype (· ∈ Y))).subtype (· ∈ Y) = T := by
    intro T
    ext ⟨x, hx⟩
    simp only [mem_subtype, mem_map, Function.Embedding.coe_subtype, Subtype.exists]
    exact ⟨fun ⟨y, hy, hyT, hEq⟩ ↦
      (Subtype.ext hEq : (⟨y, hy⟩ : {z : α // z ∈ Y}) = ⟨x, hx⟩) ▸ hyT,
      fun hxT ↦ ⟨x, hx, hxT, rfl⟩⟩
  rw [Finset.isMinimalTransversalFamily_iff] at hmin ⊢
  refine ⟨?_, fun ℬ' hℬ' ↦ ?_⟩
  · rw [transversalNum_subtype_eq h𝒜]
    exact hmin.1
  · let ℬ : Finset (Finset α) := ℬ'.image (fun S ↦ S.map (Function.Embedding.subtype (· ∈ Y)))
    have hℬ_sub : ℬ ⊆ 𝒜 := by
      intro B hB
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hB
      obtain ⟨A, hA, rfl⟩ := mem_image.mp (hℬ'.1 hS)
      have hAS : (A.subtype (· ∈ Y)).map (Function.Embedding.subtype (· ∈ Y)) = A := by
        ext x
        simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists]
        exact ⟨fun ⟨_, _, hxA, hEq⟩ ↦ hEq ▸ hxA, fun hxA ↦ ⟨x, h𝒜 A hA hxA, hxA, rfl⟩⟩
      rwa [hAS]
    have hℬ_img : ℬ.image (Finset.subtype (· ∈ Y)) = ℬ' := by
      ext S
      simp only [ℬ, mem_image]
      constructor
      · rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩
        rwa [hsub_map T]
      · intro hS
        exact ⟨S.map (Function.Embedding.subtype (· ∈ Y)), ⟨S, hS, rfl⟩, hsub_map S⟩
    have hℬ_ssub : ℬ ⊂ 𝒜 := Finset.ssubset_iff_subset_ne.mpr
      ⟨hℬ_sub, fun hEq ↦ hℬ'.2 (by rw [← hℬ_img, hEq])⟩
    rw [← hℬ_img, transversalNum_subtype_eq (fun B hB ↦ h𝒜 B (hℬ_sub hB))]
    exact hmin.2 ℬ hℬ_ssub

private lemma card_maxIntersectingWithAvoid_decomp {n k t : ℕ} (hk : 4 ≤ k) (h2k : 2 * k < n)
    (_ht3 : 3 ≤ t) (htk : t ≤ k - 1) {ℳ : Finset (Finset (Fin n))}
    (hℳ_sz : (ℳ : Set (Finset (Fin n))).Sized k)
    (hℳ_av : ∀ M ∈ ℳ, (⟨0, by omega⟩ : Fin n) ∉ M)
    (hℳ_min : IsMinimalCommonInter n ℳ) (hℳ_ci : #(commonInter n ℳ) = t) :
    ∃ ℋ : Finset (Finset (Fin (n - 1 - t))),
      (ℋ : Set (Finset (Fin (n - 1 - t)))).Sized (k - t) ∧
      ℋ.IsMinimalTransversalFamily 2 ∧
      #ℋ = #ℳ ∧
      #(maxIntersectingWithAvoid n k ℳ) =
        ((n - 1).choose (k - 1) - (n - 1 - t).choose (k - 1)) +
          (#(maxCrossIntersecting (n - 1 - t) (k - 1) ℋ) + #ℋ) := by
  have hn0 : 0 < n := by omega
  set C := commonInter n ℳ
  have hℳ_ne : ℳ.Nonempty :=
    nonempty_of_card_commonInter_lt (k := k) (by omega) (by
      rw [hℳ_ci]
      omega)
  obtain ⟨M₀, hM₀⟩ := hℳ_ne
  have h0C : (⟨0, hn0⟩ : Fin n) ∉ C :=
    fun h0 ↦ hℳ_av M₀ hM₀ (commonInter_subset_of_mem hM₀ h0)
  set U := Finset.univ.erase (⟨0, hn0⟩ : Fin n)
  have hCU : C ⊆ U := fun x hx ↦ mem_erase.mpr ⟨fun h ↦ h0C (h ▸ hx), mem_univ x⟩
  set Y := U \ C
  have hUcard : #U = n - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hYcard : #Y = n - 1 - t := by rw [card_sdiff_of_subset hCU, hUcard, hℳ_ci]
  let m := n - 1 - t
  let φ : {x : Fin n // x ∈ Y} ≃ Fin m :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe]
      exact hYcard)
  set 𝒜₀ := ℳ.image (· \ C)
  have h𝒜₀_sub : ∀ A ∈ 𝒜₀, A ⊆ Y := by
    intro A hA
    obtain ⟨M, hM, rfl⟩ := mem_image.mp hA
    intro x hx
    obtain ⟨hxM, hxC⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h ↦ hℳ_av M hM (h ▸ hxM), mem_univ x⟩, hxC⟩
  have h𝒜₀_min : 𝒜₀.IsMinimalTransversalFamily 2 :=
    isMinimalTransversalFamily_two_sdiff_commonInter ⟨M₀, hM₀⟩ hℳ_sz hℳ_min (by
      rw [hℳ_ci]
      omega)
  have h𝒜₀_sz : (𝒜₀ : Set (Finset (Fin n))).Sized (k - t) := by
    have h1 := sized_image_sdiff_commonInter hℳ_sz
    rwa [hℳ_ci] at h1
  let 𝒜_sub := 𝒜₀.image (Finset.subtype (· ∈ Y))
  let ℋ := 𝒜_sub.map φ.finsetCongr.toEmbedding
  have hIso : Finset.FamilyIsomorphic 𝒜_sub ℋ := Finset.familyIsomorphic_iff.mpr ⟨φ, rfl⟩
  have h𝒜_sub_sz : (𝒜_sub : Set (Finset {x : Fin n // x ∈ Y})).Sized (k - t) := by
    intro A' hA'
    obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_coe.mp hA')
    rw [subtype_card_eq_of_subset (h𝒜₀_sub A hA), h𝒜₀_sz hA]
  have hℋ_sz : (ℋ : Set (Finset (Fin m))).Sized (k - t) := hIso.sized_iff.mp h𝒜_sub_sz
  have hℋ_min : ℋ.IsMinimalTransversalFamily 2 :=
    hIso.isMinimalTransversalFamily_iff.mp (isMinimalTransversalFamily_subtype h𝒜₀_sub h𝒜₀_min)
  have hℋ_card : #ℋ = #ℳ := by
    rw [← hIso.card_eq, card_image_of_injOn (subtype_injOn_subsets h𝒜₀_sub),
      card_image_sdiff_commonInter]
  refine ⟨ℋ, hℋ_sz, hℋ_min, hℋ_card, ?_⟩
  set ℱ' := maxIntersectingWithAvoid n k ℳ
  have hsum := card_avoid_add_card_link ℱ' ⟨0, hn0⟩
  rw [avoid_maxIntersectingWithAvoid hn0 hℳ_av, link_maxIntersectingWithAvoid hn0 (by omega) hℳ_av]
    at hsum
  set L := (U.powersetCard (k - 1)).filter fun A ↦ ∀ M ∈ ℳ, ¬ Disjoint A M
  set L₁ := (U.powersetCard (k - 1)).filter fun A ↦ ¬ Disjoint A C
  set L₂ := (Y.powersetCard (k - 1)).filter fun A ↦ ∀ B ∈ 𝒜₀, ¬ Disjoint A B
  have hL_disj : Disjoint L₁ L₂ := by
    rw [Finset.disjoint_left]
    intro A hA₁ hA₂
    have hAY : A ⊆ Y := (mem_powersetCard.mp (mem_filter.mp hA₂).1).1
    exact (mem_filter.mp hA₁).2 (disjoint_sdiff_self_left.mono_left hAY)
  have hL_eq : L = L₁ ∪ L₂ := by
    ext A
    simp only [L, L₁, L₂, mem_union, mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨hAU, hAc⟩, hhit⟩
      by_cases hAC : Disjoint A C
      · right
        refine ⟨⟨subset_sdiff.mpr ⟨hAU, hAC⟩, hAc⟩, fun B hB hdAB ↦ ?_⟩
        obtain ⟨M, hM, rfl⟩ := mem_image.mp hB
        apply hhit M hM
        rw [← union_sdiff_of_subset (commonInter_subset_of_mem hM), disjoint_union_right]
        exact ⟨hAC, hdAB⟩
      · exact Or.inl ⟨⟨hAU, hAc⟩, hAC⟩
    · rintro (⟨⟨hAU, hAc⟩, hAC⟩ | ⟨⟨hAY, hAc⟩, hhit⟩)
      · refine ⟨⟨hAU, hAc⟩, fun M hM hdAM ↦ hAC ?_⟩
        exact hdAM.mono_right (commonInter_subset_of_mem hM)
      · have hAU : A ⊆ U := hAY.trans sdiff_subset
        refine ⟨⟨hAU, hAc⟩, fun M hM hdAM ↦ ?_⟩
        exact hhit (M \ C) (mem_image_of_mem _ hM) (hdAM.mono_right sdiff_subset)
  have hL₁_card : #L₁ = (n - 1).choose (k - 1) - (n - 1 - t).choose (k - 1) := by
    have hp := card_filter_add_card_filter_not (s := U.powersetCard (k - 1))
      (fun A ↦ ¬ Disjoint A C)
    have hcomp : (U.powersetCard (k - 1)).filter (fun A ↦ ¬ ¬ Disjoint A C) =
        Y.powersetCard (k - 1) := by
      ext A
      simp only [mem_filter, not_not, mem_powersetCard, Y, subset_sdiff]
      tauto
    change #L₁ + _ = _ at hp
    rw [hcomp, card_powersetCard, card_powersetCard, hUcard, hYcard] at hp
    exact Nat.eq_sub_of_add_eq hp
  have hL₂_card : #L₂ = #(maxCrossIntersecting m (k - 1) ℋ) := by
    let liftY : Finset (Fin n) → Finset (Fin m) :=
      fun A ↦ (A.subtype (· ∈ Y)).map φ.toEmbedding
    refine card_bij (fun A _ ↦ liftY A) ?_ ?_ ?_
    · intro A hA
      obtain ⟨hAp, hAhit⟩ := mem_filter.mp hA
      obtain ⟨hAY, hAc⟩ := mem_powersetCard.mp hAp
      rw [mem_maxCrossIntersecting]
      refine ⟨?_, fun H hH hd ↦ ?_⟩
      · rw [card_map, subtype_card_eq_of_subset hAY, hAc]
      · obtain ⟨S', hS', rfl⟩ := mem_map.mp hH
        obtain ⟨S, hS, rfl⟩ := mem_image.mp hS'
        apply hAhit S hS
        rw [Finset.disjoint_left]
        intro x hxA hxS
        have hxY : x ∈ Y := hAY hxA
        exact Finset.disjoint_left.mp hd
          (mem_map_of_mem φ.toEmbedding (mem_subtype.mpr hxA : (⟨x, hxY⟩ : {z // z ∈ Y}) ∈ _))
          (mem_map_of_mem φ.toEmbedding (mem_subtype.mpr hxS : (⟨x, hxY⟩ : {z // z ∈ Y}) ∈ _))
    · intro A₁ h₁ A₂ h₂ hEq
      have hsub_eq : A₁.subtype (· ∈ Y) = A₂.subtype (· ∈ Y) :=
        Finset.map_injective φ.toEmbedding hEq
      exact subtype_injOn_subsets (𝒮 := Y.powerset)
        (fun _ h ↦ mem_powerset.mp h)
        (mem_coe.mpr (mem_powerset.mpr (mem_powersetCard.mp (mem_filter.mp h₁).1).1))
        (mem_coe.mpr (mem_powerset.mpr (mem_powersetCard.mp (mem_filter.mp h₂).1).1))
        hsub_eq
    · intro G hG
      obtain ⟨hGc, hGhit⟩ := mem_maxCrossIntersecting.mp hG
      let A : Finset (Fin n) :=
        (G.map φ.symm.toEmbedding).map (Function.Embedding.subtype (· ∈ Y))
      have hAY : A ⊆ Y := by
        intro x hx
        obtain ⟨y, _, rfl⟩ := mem_map.mp hx
        exact y.2
      have hAc : #A = k - 1 := by rw [card_map, card_map, hGc]
      have hliftA : liftY A = G := by
        ext z
        simp only [liftY, A, mem_map, mem_subtype, Function.Embedding.coe_subtype,
          Equiv.coe_toEmbedding, Subtype.exists]
        constructor
        · rintro ⟨x, hxY, ⟨w, hwY, ⟨u, huG, huw⟩, hwx⟩, hxz⟩
          have hsub : (⟨x, hxY⟩ : {v // v ∈ Y}) = φ.symm u :=
            Subtype.ext (hwx.symm.trans (congrArg Subtype.val huw).symm)
          have hu_eq : φ ⟨x, hxY⟩ = u := by rw [hsub, φ.apply_symm_apply]
          rwa [← hxz, hu_eq]
        · intro hzG
          exact ⟨(φ.symm z).1, (φ.symm z).2,
            ⟨(φ.symm z).1, (φ.symm z).2, ⟨z, hzG, rfl⟩, rfl⟩,
            by simp⟩
      refine ⟨A, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hAY, hAc⟩, fun B hB hdAB ↦ ?_⟩, hliftA⟩
      have hBH : liftY B ∈ ℋ :=
        mem_map_of_mem φ.finsetCongr.toEmbedding (mem_image_of_mem _ hB)
      apply hGhit (liftY B) hBH
      rw [← hliftA, Finset.disjoint_left]
      intro z hzA hzB
      obtain ⟨x₁, hx₁, rfl⟩ := mem_map.mp hzA
      obtain ⟨x₂, hx₂, hxEq⟩ := mem_map.mp hzB
      have hxeq : x₁ = x₂ := φ.injective hxEq.symm
      subst hxeq
      exact Finset.disjoint_left.mp hdAB (mem_subtype.mp hx₁) (mem_subtype.mp hx₂)
  rw [← hsum]
  change #ℳ + #L = _
  rw [hL_eq, card_union_of_disjoint hL_disj, hL₁_card, hL₂_card, hℋ_card]
  dsimp only [m]
  have hle : (n - 1 - t).choose (k - 1) ≤ (n - 1).choose (k - 1) :=
    Nat.choose_le_choose (k - 1) (by omega)
  omega

private lemma card_maxIntersectingWithAvoid_le_familyJ {n k t : ℕ} (hk : 4 ≤ k) (h2k : 2 * k < n)
    (ht3 : 3 ≤ t) (htk : t ≤ k - 1) {ℳ : Finset (Finset (Fin n))}
    (hℳ_sz : (ℳ : Set (Finset (Fin n))).Sized k)
    (hℳ_av : ∀ M ∈ ℳ, (⟨0, by omega⟩ : Fin n) ∉ M)
    (hℳ_min : IsMinimalCommonInter n ℳ) (hℳ_ci : #(commonInter n ℳ) = t) :
    #(maxIntersectingWithAvoid n k ℳ) ≤ #(familyJ n k (k - t + 1)) ∧
      (#(maxIntersectingWithAvoid n k ℳ) = #(familyJ n k (k - t + 1)) → #ℳ = 2) := by
  set m := n - 1 - t
  set s := k - t
  obtain ⟨ℋ, hℋ_sz, hℋ_min, hℋ_card, hℱ'_eq⟩ :=
    card_maxIntersectingWithAvoid_decomp hk h2k ht3 htk hℳ_sz hℳ_av hℳ_min hℳ_ci
  set ℳ₀ : Finset (Finset (Fin n)) := {intervalI n k 1, intervalI n k (k - t + 1)}
  have hℳ₀_sz : (ℳ₀ : Set (Finset (Fin n))).Sized k := by
    intro M hM
    rcases mem_insert.mp (mem_coe.mp hM) with rfl | hM2
    · exact card_intervalI (by omega)
    · rw [mem_singleton.mp hM2]
      exact card_intervalI (by omega)
  have hℳ₀_av : ∀ M ∈ ℳ₀, (⟨0, by omega⟩ : Fin n) ∉ M := by
    intro M hM
    rcases mem_insert.mp hM with rfl | hM2
    · exact zero_notMem_intervalI (by omega) (by omega)
    · rw [mem_singleton.mp hM2]
      exact zero_notMem_intervalI (by omega) (by omega)
  have hℳ₀_min : IsMinimalCommonInter n ℳ₀ :=
    isMinimalCommonInter_familyJ_pair (by omega) (by omega) (by omega)
  have hℳ₀_ci : #(commonInter n ℳ₀) = t := by
    have hci_pair : commonInter n ℳ₀ = finIcc n (k - t + 2) (k + 1) := by
      ext x
      simp only [ℳ₀, mem_commonInter, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq,
        intervalI_def, mem_finIcc]
      omega
    rw [hci_pair, card_finIcc (by omega) (by omega) (by omega)]
    omega
  have hℳ₀_card : #ℳ₀ = 2 :=
    card_pair (intervalI_one_ne_of_ge_two (by omega) (by omega) (by omega))
  obtain ⟨ℋ₀, hℋ₀_sz, hℋ₀_min, hℋ₀_card, hJ_eq⟩ :=
    card_maxIntersectingWithAvoid_decomp hk h2k ht3 htk hℳ₀_sz hℳ₀_av hℳ₀_min hℳ₀_ci
  rw [← familyJ_def] at hJ_eq
  rw [hℳ₀_card] at hℋ₀_card
  have hlem := lem_minimal_transversal_two (m := m) (k := k) (s := s) hk
    (by omega) (by omega) (by omega) hℋ_sz hℋ_min
  obtain ⟨H₁, H₂, _, hℋ₀_pair⟩ := card_eq_two.mp hℋ₀_card
  have hH₁c : #H₁ = s := hℋ₀_sz (hℋ₀_pair ▸ mem_insert_self _ _)
  have hH₂c : #H₂ = s := hℋ₀_sz (hℋ₀_pair ▸ mem_insert_of_mem (mem_singleton_self _))
  have hHdisj : Disjoint H₁ H₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have htr : ℋ₀.IsTransversal {x} := by
      intro E hE
      rcases mem_insert.mp (hℋ₀_pair ▸ hE) with rfl | hE2
      · exact ⟨x, mem_inter.mpr ⟨mem_singleton_self x, hx1⟩⟩
      · rw [mem_singleton.mp hE2]
        exact ⟨x, mem_inter.mpr ⟨mem_singleton_self x, hx2⟩⟩
    have hle : ℋ₀.transversalNum ≤ 1 := by simpa using htr.transversalNum_le
    rw [(Finset.isMinimalTransversalFamily_iff.mp hℋ₀_min).1] at hle
    exact absurd hle (by decide)
  obtain ⟨eT, _, hm1, hm2, _⟩ := exists_equiv_fix_three_subsets
    (P := ∅) (S₁ := H₁) (S₂ := H₂) (S₃ := ∅)
    (T₁ := finIcc m 1 s) (T₂ := finIcc m (s + 1) (2 * s)) (T₃ := ∅)
    (disjoint_empty_left _) (disjoint_empty_left _) (disjoint_empty_left _)
    hHdisj (disjoint_empty_right _) (disjoint_empty_right _)
    (disjoint_empty_left _) (disjoint_empty_left _) (disjoint_empty_left _)
    (disjoint_finIcc_of_lt (by omega)) (disjoint_empty_right _) (disjoint_empty_right _)
    (by
      rw [hH₁c, card_finIcc (by omega) (by omega) (by omega)]
      omega)
    (by
      rw [hH₂c, card_finIcc (by omega) (by omega) (by omega)]
      omega)
    rfl
  have hmapT : ℋ₀.map eT.finsetCongr.toEmbedding = familyT2 m s := by
    rw [hℋ₀_pair, familyT2_def]
    ext X
    simp only [mem_map, mem_insert, mem_singleton, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
    constructor
    · rintro ⟨Y', rfl | rfl, rfl⟩
      · exact Or.inl hm1
      · exact Or.inr hm2
    · rintro (rfl | rfl)
      · exact ⟨H₁, Or.inl rfl, hm1⟩
      · exact ⟨H₂, Or.inr rfl, hm2⟩
  have hF2_eq : #(maxCrossIntersecting m (k - 1) ℋ₀) = #(familyF2 m k s) := by
    rw [familyF2_def, ← hmapT, maxCrossIntersecting_map_equiv, card_map]
  have hT2_card : #(familyT2 m s) = 2 := card_familyT2 (by omega) (by omega)
  dsimp only [m, s] at hF2_eq hT2_card hlem ⊢
  rw [hF2_eq, hℋ₀_card] at hJ_eq
  rw [hT2_card] at hlem
  have hlem1 := hlem.1
  refine ⟨by omega, fun hEq ↦ ?_⟩
  have hsum_eq : #(maxCrossIntersecting (n - 1 - t) (k - 1) ℋ) + #ℋ =
      #(familyF2 (n - 1 - t) k (k - t)) + 2 := by omega
  have hIsoT := (hlem.2 hsum_eq).1
  rw [← hℋ_card, hIsoT.card_eq, hT2_card]

private lemma pair_avoid_iso_subfamily_familyJ {n k t : ℕ} (_hk : 4 ≤ k) (h2k : 2 * k < n)
    (_htk : t ≤ k - 1) {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hpair : #(avoid ℱ ⟨0, by omega⟩) = 2)
    (hci : #(commonInter n (avoid ℱ ⟨0, by omega⟩)) ≤ t) :
    ∃ i, k - t + 1 ≤ i ∧ i ≤ k ∧ ∃ ℱ' : Finset (Finset (Fin n)),
      Finset.FamilyIsomorphic ℱ ℱ' ∧ ℱ' ⊆ familyJ n k i := by
  have hn0 : 0 < n := by omega
  obtain ⟨A, B, hABne, hav_eq⟩ := card_eq_two.mp hpair
  have hAmem : A ∈ avoid ℱ ⟨0, hn0⟩ := hav_eq ▸ mem_insert_self A {B}
  have hBmem : B ∈ avoid ℱ ⟨0, hn0⟩ := hav_eq ▸ mem_insert_of_mem (mem_singleton_self B)
  have hAc : #A = k := hsz (mem_avoid.mp hAmem).1
  have hBc : #B = k := hsz (mem_avoid.mp hBmem).1
  have h0A : (⟨0, hn0⟩ : Fin n) ∉ A := (mem_avoid.mp hAmem).2
  have h0B : (⟨0, hn0⟩ : Fin n) ∉ B := (mem_avoid.mp hBmem).2
  have hci_eq : commonInter n (avoid ℱ ⟨0, hn0⟩) = A ∩ B := by
    rw [hav_eq]
    ext x
    simp [mem_commonInter]
  have hr_pos : 1 ≤ #(A ∩ B) := card_pos.mpr
    (not_disjoint_iff_nonempty_inter.mp (hint (mem_avoid.mp hAmem).1 (mem_avoid.mp hBmem).1))
  have hr_lt : #(A ∩ B) < k := by
    by_contra hge
    have hEqA : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (by omega)
    exact hABne (eq_of_subset_of_card_le (hEqA ▸ inter_subset_right) (by omega))
  have hr_le_t : #(A ∩ B) ≤ t := by rwa [← hci_eq]
  set i := k - #(A ∩ B) + 1
  have hi_def : i = k - #(A ∩ B) + 1 := rfl
  have hi_lo : k - t + 1 ≤ i := by omega
  have hi_hi : i ≤ k := by omega
  have hAdiff : #(A \ B) = i - 1 := by
    have heq : A \ B = A \ (A ∩ B) := by
      ext x
      simp only [mem_sdiff, mem_inter]
      tauto
    rw [heq, card_sdiff_of_subset inter_subset_left, hAc]
    omega
  have hBdiff : #(B \ A) = i - 1 := by
    have heq : B \ A = B \ (A ∩ B) := by
      ext x
      simp only [mem_sdiff, mem_inter]
      tauto
    rw [heq, card_sdiff_of_subset inter_subset_right, hBc]
    omega
  obtain ⟨e, hfix0, hm1, hm2, hm3⟩ := exists_equiv_fix_three_subsets
    (P := {⟨0, hn0⟩}) (S₁ := A \ B) (S₂ := A ∩ B) (S₃ := B \ A)
    (T₁ := finIcc n 2 i) (T₂ := finIcc n (i + 1) (k + 1)) (T₃ := finIcc n (k + 2) (k + i))
    (disjoint_singleton_left.mpr fun h ↦ h0A (mem_sdiff.mp h).1)
    (disjoint_singleton_left.mpr fun h ↦ h0A (mem_inter.mp h).1)
    (disjoint_singleton_left.mpr fun h ↦ h0B (mem_sdiff.mp h).1)
    (Finset.disjoint_left.mpr fun _ h1 h2 ↦ (mem_sdiff.mp h1).2 (mem_inter.mp h2).2)
    (Finset.disjoint_left.mpr fun _ h1 h3 ↦ (mem_sdiff.mp h3).2 (mem_sdiff.mp h1).1)
    (Finset.disjoint_left.mpr fun _ h2 h3 ↦ (mem_sdiff.mp h3).2 (mem_inter.mp h2).1)
    (disjoint_singleton_left.mpr (zero_notMem_finIcc (by omega) hn0))
    (disjoint_singleton_left.mpr (zero_notMem_finIcc (by omega) hn0))
    (disjoint_singleton_left.mpr (zero_notMem_finIcc (by omega) hn0))
    (disjoint_finIcc_of_lt (by omega))
    (disjoint_finIcc_of_lt (by omega))
    (disjoint_finIcc_of_lt (by omega))
    (by
      rw [hAdiff, card_finIcc (by omega) (by omega) (by omega)]
      omega)
    (by
      rw [card_finIcc (by omega) (by omega) (by omega)]
      omega)
    (by
      rw [hBdiff, card_finIcc (by omega) (by omega) (by omega)]
      omega)
  have he0 : e ⟨0, hn0⟩ = ⟨0, hn0⟩ := hfix0 ⟨0, hn0⟩ (mem_singleton_self _)
  have hAmap : A.map e.toEmbedding = intervalI n k 1 := by
    have hAu : A = (A \ B) ∪ (A ∩ B) := by
      ext x
      simp only [mem_union, mem_sdiff, mem_inter]
      tauto
    rw [hAu, map_union, hm1, hm2, intervalI_def, finIcc_union_finIcc (by omega) (by omega)]
  have hBmap : B.map e.toEmbedding = intervalI n k i := by
    have hBu : B = (A ∩ B) ∪ (B \ A) := by
      ext x
      simp only [mem_union, mem_sdiff, mem_inter]
      tauto
    rw [hBu, map_union, hm2, hm3, intervalI_def, finIcc_union_finIcc (by omega) (by omega)]
  have hpair_map : ({A, B} : Finset (Finset (Fin n))).map e.finsetCongr.toEmbedding =
      {intervalI n k 1, intervalI n k i} := by
    ext X
    simp only [mem_map, mem_insert, mem_singleton, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
    constructor
    · rintro ⟨Y', rfl | rfl, rfl⟩
      · exact Or.inl hAmap
      · exact Or.inr hBmap
    · rintro (rfl | rfl)
      · exact ⟨A, Or.inl rfl, hAmap⟩
      · exact ⟨B, Or.inr rfl, hBmap⟩
  refine ⟨i, hi_lo, hi_hi, ℱ.map e.finsetCongr.toEmbedding,
    Finset.familyIsomorphic_iff.mpr ⟨e, rfl⟩, ?_⟩
  rw [familyJ_def, ← hpair_map, maxIntersectingWithAvoid_map_equiv hn0 e he0]
  exact map_subset_map.mpr (subset_maxIntersectingWithAvoid hn0 hsz hint hav_eq)

private lemma thmclass2_part1_lt_k {n k t : ℕ} (hk : 4 ≤ k) (h2k : 2 * k < n)
    (ht3 : 3 ≤ t) (htk : t ≤ k - 1) {ℱ ℳ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hdiv : ℱ.diversity = #(avoid ℱ ⟨0, by omega⟩))
    (hℳ_sub : ℳ ⊆ avoid ℱ ⟨0, by omega⟩)
    (hℳ_min : IsMinimalCommonInter n ℳ)
    (hℳ_ci : #(commonInter n ℳ) = t) :
    #ℱ ≤ #(maxIntersectingWithAvoid n k ℳ) ∧
      (5 ≤ k →
        (#ℱ = #(maxIntersectingWithAvoid n k ℳ) ↔
          Finset.FamilyIsomorphic ℱ (maxIntersectingWithAvoid n k ℳ))) ∧
      (5 ≤ k → #ℱ = #(maxIntersectingWithAvoid n k ℳ) → ℱ = maxIntersectingWithAvoid n k ℳ) ∧
      (k = 4 → t = 3 →
        (#ℱ = #(maxIntersectingWithAvoid n k ℳ) ↔
          Finset.FamilyIsomorphic ℱ (familyE n 4 (n - 4)) ∨
            Finset.FamilyIsomorphic ℱ (familyJ n 4 2) ∨
            Finset.FamilyIsomorphic ℱ (familyH n 4 2))) ∧
      (k = 4 → t = 3 → ℱ.diversity ≤ n - 4 →
        (#ℱ = #(maxIntersectingWithAvoid n k ℳ) ↔
          Finset.FamilyIsomorphic ℱ (familyE n 4 (n - 4)) ∨
            Finset.FamilyIsomorphic ℱ (familyJ n 4 2))) := by
  have hn0 : 0 < n := by omega
  set ℱ' := maxIntersectingWithAvoid n k ℳ
  have hℳ_sz : (ℳ : Set (Finset (Fin n))).Sized k :=
    fun M hM ↦ hsz (mem_avoid.mp (hℳ_sub hM)).1
  have hℳ_av : ∀ M ∈ ℳ, (⟨0, hn0⟩ : Fin n) ∉ M :=
    fun M hM ↦ (mem_avoid.mp (hℳ_sub hM)).2
  have hℳ_int : (ℳ : Set (Finset (Fin n))).Intersecting :=
    fun _ hA _ hB ↦ intersecting_avoid hint ⟨0, hn0⟩ (hℳ_sub hA) (hℳ_sub hB)
  by_cases hav_le : #(avoid ℱ ⟨0, hn0⟩) ≤ (n - 4).choose (k - 3)
  · have hsw := switching_engine hk h2k ht3 htk hsz hint hav_le hℳ_sub hℳ_min hℳ_ci
    refine ⟨hsw.1,
      fun hk5 ↦ ⟨fun hEq ↦ hsw.2.1 hk5 hEq ▸ Finset.FamilyIsomorphic.refl ℱ',
        fun hIso ↦ hIso.card_eq⟩,
      hsw.2.1,
      fun hk4 ht3' ↦ ?_,
      fun hk4 ht3' _ ↦ ?_⟩
    · subst hk4 ht3'
      have hℱ'_iso := maxIntersectingWithAvoid_four_three_iso_familyJ h2k hℳ_sz hℳ_av hℳ_min hℳ_ci
      have hℱ'_card : #ℱ' = #(familyJ n 4 2) := hℱ'_iso.card_eq
      have hE_card : #(familyE n 4 (n - 4)) = #(familyJ n 4 2) := by
        rw [familyE_top_eq_familyH (by omega) h2k, ← card_familyJ_four_two_eq_familyH_three h2k]
      have hH2_card : #(familyH n 4 2) = #(familyJ n 4 2) := by
        rw [← card_familyH_three_eq_two (by omega) (by omega),
          card_familyJ_four_two_eq_familyH_three h2k]
      constructor
      · intro hEq
        rcases hsw.2.2 rfl rfl hEq with hE | hJ
        · exact Or.inl hE
        · exact Or.inr (Or.inl hJ)
      · rintro (hE | hJ | hH2)
        · rw [hE.card_eq, hE_card, hℱ'_card]
        · rw [hJ.card_eq, hℱ'_card]
        · rw [hH2.card_eq, hH2_card, hℱ'_card]
    · subst hk4 ht3'
      have hℱ'_iso := maxIntersectingWithAvoid_four_three_iso_familyJ h2k hℳ_sz hℳ_av hℳ_min hℳ_ci
      have hℱ'_card : #ℱ' = #(familyJ n 4 2) := hℱ'_iso.card_eq
      have hE_card : #(familyE n 4 (n - 4)) = #(familyJ n 4 2) := by
        rw [familyE_top_eq_familyH (by omega) h2k, ← card_familyJ_four_two_eq_familyH_three h2k]
      exact ⟨hsw.2.2 rfl rfl, fun h ↦ h.elim
        (fun hE ↦ by rw [hE.card_eq, hE_card, hℱ'_card])
        (fun hJ ↦ by rw [hJ.card_eq, hℱ'_card])⟩
  · have hdiv_gt : (n - 4).choose (k - 3) < ℱ.diversity := by omega
    by_cases hk5 : 5 ≤ k
    · have hch_symm : (n - 3 - 1).choose (n - k - 1) = (n - 4).choose (k - 3) := by
        rw [show n - 3 - 1 = n - 4 by omega]
        exact Nat.choose_symm_of_eq_add (by omega : n - 4 = (n - k - 1) + (k - 3))
      have hkz := thm1_kupavskii_zakharov_nat (n := n) (k := k) (u := 3)
        le_rfl (by omega) h2k hsz hint (by
          rw [hch_symm]
          omega)
      rw [hch_symm, show n - 3 - 1 = n - 4 by omega] at hkz
      have hH3_card := card_familyH (n := n) (k := k) (u := 3) (by omega) (by omega) (by omega)
      rw [show n - 3 - 1 = n - 4 by omega] at hH3_card
      have hle_H3 : #ℱ ≤ #(familyH n k 3) := by
        have hch_le : (n - 4).choose (k - 1) ≤ (n - 1).choose (k - 1) :=
          Nat.choose_le_choose (k - 1) (by omega)
        omega
      have hH3_lt : #(familyH n k 3) < #ℱ' :=
        (card_familyH_three_le_maxIntersectingWithAvoid hk h2k ht3 htk
          hℳ_sz hℳ_int hℳ_av hℳ_min hℳ_ci).2 hk5
      have hℱ_lt : #ℱ < #ℱ' := hle_H3.trans_lt hH3_lt
      exact ⟨hℱ_lt.le,
        fun _ ↦ ⟨fun hEq ↦ absurd hEq hℱ_lt.ne, fun hIso ↦ absurd hIso.card_eq hℱ_lt.ne⟩,
        fun _ hEq ↦ absurd hEq hℱ_lt.ne,
        fun hk4 ↦ by omega,
        fun hk4 ↦ by omega⟩
    · have hk4 : k = 4 := by omega
      have ht3' : t = 3 := by omega
      subst hk4 ht3'
      rw [show 4 - 3 = 1 by rfl, Nat.choose_one_right] at hdiv_gt
      have hhigh := card_le_familyH_two_and_eq_iff_iso_of_diversity_gt h2k hsz hint hdiv_gt
      have hℱ'_iso := maxIntersectingWithAvoid_four_three_iso_familyJ h2k hℳ_sz hℳ_av hℳ_min hℳ_ci
      have hℱ'_eq_H2 : #ℱ' = #(familyH n 4 2) := by
        rw [hℱ'_iso.card_eq, card_familyJ_four_two_eq_familyH_three h2k,
          card_familyH_three_eq_two (by omega) (by omega)]
      have hE_eq_H2 : #(familyE n 4 (n - 4)) = #(familyH n 4 2) := by
        rw [familyE_top_eq_familyH (by omega) h2k, card_familyH_three_eq_two (by omega) (by omega)]
      have hJ_eq_H2 : #(familyJ n 4 2) = #(familyH n 4 2) := by
        rw [card_familyJ_four_two_eq_familyH_three h2k,
          card_familyH_three_eq_two (by omega) (by omega)]
      refine ⟨hℱ'_eq_H2 ▸ hhigh.1, fun h5 ↦ by omega, fun h5 ↦ by omega,
        fun _ _ ↦ ?_, fun _ _ hle ↦ by omega⟩
      constructor
      · intro hEq
        exact Or.inr (Or.inr (hhigh.2.mp (hEq.trans hℱ'_eq_H2)))
      · rintro (hE | hJ | hH2)
        · rw [hE.card_eq, hE_eq_H2, hℱ'_eq_H2]
        · rw [hJ.card_eq, hJ_eq_H2, hℱ'_eq_H2]
        · rw [hH2.card_eq, hℱ'_eq_H2]

private lemma thmclass2_part2_lt_k {n k t : ℕ} (hk : 4 ≤ k) (h2k : 2 * k < n)
    (ht3 : 3 ≤ t) (htk : t ≤ k - 1) {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hdiv : ℱ.diversity = #(avoid ℱ ⟨0, by omega⟩))
    (hci : #(commonInter n (avoid ℱ ⟨0, by omega⟩)) ≤ t) :
    #ℱ ≤ #(familyJ n k (k - t + 1)) ∧
      (5 ≤ k → 3 * k - t ≤ n →
        (#ℱ = #(familyJ n k (k - t + 1)) ↔ Finset.FamilyIsomorphic ℱ (familyJ n k (k - t + 1)))) ∧
      (5 ≤ k → n < 3 * k - t →
        (#ℱ = #(familyJ n k (k - t + 1)) ↔
          ∃ i, k - t + 1 ≤ i ∧ i ≤ k ∧ Finset.FamilyIsomorphic ℱ (familyJ n k i))) := by
  have hn0 : 0 < n := by omega
  set i₀ := k - t + 1
  have hi₀_eq : i₀ + t = k + 1 := by omega
  have heq_low : ∀ {i : ℕ}, i₀ ≤ i → i ≤ k → n < 3 * k - t →
      #(familyJ n k i) = #(familyJ n k i₀) := by
    intro i hilo hihi hnlt
    induction hd : i - i₀ generalizing i with
    | zero =>
      have hi_eq : i = i₀ := by omega
      rw [hi_eq]
    | succ d ih =>
      have hlt' : n < 2 * k + (i - 1) - 1 := by omega
      have hstep := card_familyJ_succ_eq (n := n) (k := k) (i := i - 1)
        (by omega) (by omega) h2k hlt'
      rw [show i - 1 + 1 = i by omega] at hstep
      exact hstep.trans (ih (by omega) (by omega) (by omega))
  by_cases hav_le : #(avoid ℱ ⟨0, hn0⟩) ≤ (n - 4).choose (k - 3)
  · obtain ⟨𝒢, h𝒢_card, h𝒢_av, h𝒢_sz, h𝒢_int, ℳ, hℳ_sub, hℳ_min, hℳ_ci⟩ :=
      exists_shifted_with_minimal_commonInter hk h2k ht3 htk hsz hint hci
    have hsw := switching_engine hk h2k ht3 htk h𝒢_sz h𝒢_int (h𝒢_av ▸ hav_le) hℳ_sub hℳ_min hℳ_ci
    have hℳ_sz : (ℳ : Set (Finset (Fin n))).Sized k :=
      fun M hM ↦ h𝒢_sz (mem_avoid.mp (hℳ_sub hM)).1
    have hℳ_av : ∀ M ∈ ℳ, (⟨0, hn0⟩ : Fin n) ∉ M :=
      fun M hM ↦ (mem_avoid.mp (hℳ_sub hM)).2
    have hJbound := card_maxIntersectingWithAvoid_le_familyJ hk h2k ht3 htk
      hℳ_sz hℳ_av hℳ_min hℳ_ci
    have hℱ_le : #ℱ ≤ #(familyJ n k i₀) := by
      calc #ℱ = #𝒢 := h𝒢_card.symm
        _ ≤ #(maxIntersectingWithAvoid n k ℳ) := hsw.1
        _ ≤ #(familyJ n k i₀) := hJbound.1
    have heq_to_pair : 5 ≤ k → #ℱ = #(familyJ n k i₀) →
        ∃ i, i₀ ≤ i ∧ i ≤ k ∧ Finset.FamilyIsomorphic ℱ (familyJ n k i) := by
      intro hk5 hEq
      have h𝒢_eq_𝒢' : #𝒢 = #(maxIntersectingWithAvoid n k ℳ) := by
        have h1 := hsw.1
        have h2 : #(maxIntersectingWithAvoid n k ℳ) ≤ #(familyJ n k i₀) := hJbound.1
        omega
      have h𝒢'_eq_J : #(maxIntersectingWithAvoid n k ℳ) = #(familyJ n k i₀) := by omega
      have h𝒢_id := hsw.2.1 hk5 h𝒢_eq_𝒢'
      have hℳ_two := hJbound.2 h𝒢'_eq_J
      have hav_two : #(avoid ℱ ⟨0, hn0⟩) = 2 := by
        rw [← h𝒢_av, h𝒢_id, avoid_maxIntersectingWithAvoid hn0 hℳ_av, hℳ_two]
      obtain ⟨i, hilo, hihi, ℱ₁, hIso₁, hsub₁⟩ :=
        pair_avoid_iso_subfamily_familyJ hk h2k htk hsz hint hav_two hci
      have hcard_le_i : #ℱ ≤ #(familyJ n k i) := by
        rw [hIso₁.card_eq]
        exact card_le_card hsub₁
      have hcard_i_le : #(familyJ n k i) ≤ #(familyJ n k i₀) :=
        card_familyJ_anti (by omega) hilo hihi hk h2k
      have hℱ₁_eq : ℱ₁ = familyJ n k i :=
        eq_of_subset_of_card_le hsub₁ (by
          rw [← hIso₁.card_eq]
          omega)
      exact ⟨i, hilo, hihi, hℱ₁_eq ▸ hIso₁⟩
    refine ⟨hℱ_le, fun hk5 hnge ↦ ?_, fun hk5 hnlt ↦ ?_⟩
    · constructor
      · intro hEq
        obtain ⟨i, hilo, hihi, hIso⟩ := heq_to_pair hk5 hEq
        rcases eq_or_lt_of_le hilo with rfl | hlt_i
        · exact hIso
        · have hn_ge' : 2 * k + i₀ - 1 ≤ n := by omega
          have hlt_card := card_familyJ_lt_of_lt (n := n) (k := k) (i := i₀) (j := i)
            (by omega) hlt_i hihi hk hn_ge'
          have hEq_card : #(familyJ n k i) = #(familyJ n k i₀) := by
            rw [← hIso.card_eq, hEq]
          omega
      · exact fun hIso ↦ hIso.card_eq
    · constructor
      · exact heq_to_pair hk5
      · rintro ⟨i, hilo, hihi, hIso⟩
        rw [hIso.card_eq, heq_low hilo hihi hnlt]
  · have hch_symm : (n - 3 - 1).choose (n - k - 1) = (n - 4).choose (k - 3) := by
      rw [show n - 3 - 1 = n - 4 by omega]
      exact Nat.choose_symm_of_eq_add (by omega : n - 4 = (n - k - 1) + (k - 3))
    have hkz := thm1_kupavskii_zakharov_nat (n := n) (k := k) (u := 3)
      le_rfl (by omega) h2k hsz hint (by
        rw [hch_symm]
        omega)
    rw [hch_symm, show n - 3 - 1 = n - 4 by omega] at hkz
    have hH3_card := card_familyH (n := n) (k := k) (u := 3) (by omega) (by omega) (by omega)
    rw [show n - 3 - 1 = n - 4 by omega] at hH3_card
    have hle_H3 : #ℱ ≤ #(familyH n k 3) := by
      have hch_le : (n - 4).choose (k - 1) ≤ (n - 1).choose (k - 1) :=
        Nat.choose_le_choose (k - 1) (by omega)
      omega
    set ℳ₀ : Finset (Finset (Fin n)) := {intervalI n k 1, intervalI n k i₀}
    have hℳ₀_sz : (ℳ₀ : Set (Finset (Fin n))).Sized k := by
      intro M hM
      rcases mem_insert.mp (mem_coe.mp hM) with rfl | hM2
      · exact card_intervalI (by omega)
      · rw [mem_singleton.mp hM2]
        exact card_intervalI (by omega)
    have hℳ₀_int : (ℳ₀ : Set (Finset (Fin n))).Intersecting := by
      intro A hA B hB
      have hAJ : A ∈ familyJ n k i₀ := by
        rw [familyJ_def, mem_maxIntersectingWithAvoid hn0]
        exact Or.inl (mem_coe.mp hA)
      have hBJ : B ∈ familyJ n k i₀ := by
        rw [familyJ_def, mem_maxIntersectingWithAvoid hn0]
        exact Or.inl (mem_coe.mp hB)
      exact intersecting_familyJ (n := n) (k := k) (i := i₀)
        (by omega) (by omega) (by omega) hAJ hBJ
    have hℳ₀_av : ∀ M ∈ ℳ₀, (⟨0, hn0⟩ : Fin n) ∉ M := by
      intro M hM
      rcases mem_insert.mp hM with rfl | hM2
      · exact zero_notMem_intervalI (by omega) hn0
      · rw [mem_singleton.mp hM2]
        exact zero_notMem_intervalI (by omega) hn0
    have hℳ₀_min : IsMinimalCommonInter n ℳ₀ :=
      isMinimalCommonInter_familyJ_pair (by omega) (by omega) (by omega)
    have hℳ₀_ci : #(commonInter n ℳ₀) = t := by
      have hci_pair : commonInter n ℳ₀ = finIcc n (i₀ + 1) (k + 1) := by
        ext x
        simp only [ℳ₀, mem_commonInter, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq,
          intervalI_def, mem_finIcc]
        omega
      rw [hci_pair, card_finIcc (by omega) (by omega) (by omega)]
      omega
    have hH3_cmp := card_familyH_three_le_maxIntersectingWithAvoid hk h2k ht3 htk
      hℳ₀_sz hℳ₀_int hℳ₀_av hℳ₀_min hℳ₀_ci
    rw [show maxIntersectingWithAvoid n k ℳ₀ = familyJ n k i₀ from (familyJ_def n k i₀).symm]
      at hH3_cmp
    refine ⟨hle_H3.trans hH3_cmp.1, fun hk5 _ ↦ ?_, fun hk5 hnlt ↦ ?_⟩
    · have hlt := hle_H3.trans_lt (hH3_cmp.2 hk5)
      exact ⟨fun hEq ↦ absurd hEq hlt.ne, fun hIso ↦ absurd hIso.card_eq hlt.ne⟩
    · have hlt := hle_H3.trans_lt (hH3_cmp.2 hk5)
      refine ⟨fun hEq ↦ absurd hEq hlt.ne, ?_⟩
      rintro ⟨i, hilo, hihi, hIso⟩
      have hc := hIso.card_eq.trans (heq_low hilo hihi hnlt)
      exact absurd hc hlt.ne

private lemma singleton_maxIntersectingWithAvoid_iso_familyJ_one {n k : ℕ} (hk : 1 ≤ k)
    (h2k : 2 * k < n) {M₀ : Finset (Fin n)} (hMc : #M₀ = k)
    (h0M : (⟨0, by omega⟩ : Fin n) ∉ M₀) :
    Finset.FamilyIsomorphic (maxIntersectingWithAvoid n k {M₀}) (familyJ n k 1) := by
  have hn0 : 0 < n := by omega
  obtain ⟨e, hfix0, hm⟩ := exists_equiv_fix_subset
    (P := {⟨0, hn0⟩}) (S₁ := M₀) (S₂ := intervalI n k 1)
    (disjoint_singleton_left.mpr h0M)
    (disjoint_singleton_left.mpr (zero_notMem_intervalI le_rfl hn0))
    (by rw [hMc, card_intervalI (by omega)])
  have he0 : e ⟨0, hn0⟩ = ⟨0, hn0⟩ := hfix0 ⟨0, hn0⟩ (mem_singleton_self _)
  refine Finset.familyIsomorphic_iff.mpr ⟨e, ?_⟩
  rw [← maxIntersectingWithAvoid_map_equiv hn0 e he0, familyJ_def]
  congr 1
  ext X
  simp only [mem_map, mem_singleton, mem_insert, or_self, Equiv.coe_toEmbedding,
    Equiv.finsetCongr_apply]
  exact ⟨fun ⟨Y', hY', hEq⟩ ↦ hEq.symm.trans (hY' ▸ hm), fun hX ↦ ⟨M₀, rfl, hm.trans hX.symm⟩⟩

@[expose] public section

/-! ### 1. Structural Properties of `𝒥_1` and `ℰ_l` -/

/-- The family `𝒥_1` coincides with the Hilton–Milner family `ℋ_k` on `Fin n`. -/
lemma familyJ_one_eq_familyH {n k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k < n) :
    familyJ n k 1 = familyH n k k := by
  have hn0 : 0 < n := by omega
  ext F
  rw [mem_familyJ hn0, mem_familyH hn0, or_self, and_self, intervalI_def]
  constructor
  · rintro (rfl | ⟨hFc, h0F, hhit⟩)
    · exact ⟨card_finIcc (by omega) (by omega) (by omega), Or.inl Subset.rfl⟩
    · exact ⟨hFc, Or.inr ⟨h0F, hhit⟩⟩
  · rintro ⟨hFc, hsub | ⟨h0F, hhit⟩⟩
    · left
      exact (eq_of_subset_of_card_le hsub
        (by
          rw [hFc, card_finIcc (by omega) (by omega) (by omega)]
          omega)).symm
    · exact Or.inr ⟨hFc, h0F, hhit⟩

/-- For `k ≤ l ≤ n - k`, `ℰ_l` and `ℰ_{n - k}` have identical link at `1` (`main.tex:90`). -/
lemma link_familyE_eq_top {n k l : ℕ} (hk : 2 ≤ k) (hkl : k ≤ l) (hln : k + l ≤ n) :
    link (familyE n k l) ⟨0, by omega⟩ = link (familyE n k (n - k)) ⟨0, by omega⟩ := by
  have hn0 : 0 < n := by omega
  ext A
  simp only [mem_link]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ familyE_subset_familyE_top hk hkl hln h, fun h ↦ ?_⟩
  rw [familyE_def, mem_maxIntersectingWithAvoid hn0] at h ⊢
  rcases h with hM | ⟨hFc, h0F, hhit⟩
  · obtain ⟨x, hx, hEq⟩ := mem_image.mp hM
    exfalso
    have h0in : (⟨0, hn0⟩ : Fin n) ∈ insert x (finIcc n 2 k) := hEq ▸ mem_insert_self _ _
    rcases mem_insert.mp h0in with hx0 | h0C
    · rw [← hx0, mem_finIcc] at hx
      dsimp at hx
      omega
    · exact zero_notMem_finIcc (by omega) hn0 h0C
  · right
    refine ⟨hFc, h0F, fun M hM hd ↦ hhit M ?_ hd⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hM
    exact mem_image.mpr ⟨x, finIcc_subset_finIcc le_rfl (by omega) hx, rfl⟩

/-! ### 2. Main Structural Classification -/

/-- Theorem 1.4, Part 1: for `n > 2k ≥ 8`, any
`k`-uniform intersecting family `ℱ` on `Fin n` with `ℱ.diversity = #(avoid ℱ 0)`, and any
subfamily `ℳ ⊆ avoid ℱ 0` minimal w.r.t. common intersection with `#(commonInter n ℳ) = t ≥ 3`,
putting `ℱ' = maxIntersectingWithAvoid n k ℳ`:
1. `#ℱ ≤ #ℱ'`;
2. for `k ≥ 5`, `#ℱ = #ℱ'` holds if and only if `ℱ` is isomorphic to `ℱ'`;
3. for `k = 4` and `t = 3`, `#ℱ = #ℱ'` holds if and only if `ℱ` is isomorphic to one of
   `ℰ_{n - 4}`, `𝒥_2`, or `ℋ_2` (and under `ℱ.diversity ≤ n - 4`, if and only if `ℱ` is
   isomorphic to `ℰ_{n - 4}` or `𝒥_2`). -/
theorem thmclass2_part1 {n k t : ℕ} (hk : 4 ≤ k) (h2k : 2 * k < n) (ht3 : 3 ≤ t)
    {ℱ ℳ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hdiv : ℱ.diversity = #(avoid ℱ ⟨0, by omega⟩))
    (hℳ_sub : ℳ ⊆ avoid ℱ ⟨0, by omega⟩)
    (hℳ_min : IsMinimalCommonInter n ℳ)
    (hℳ_ci : #(commonInter n ℳ) = t) :
    #ℱ ≤ #(maxIntersectingWithAvoid n k ℳ) ∧
      (5 ≤ k →
        (#ℱ = #(maxIntersectingWithAvoid n k ℳ) ↔
          Finset.FamilyIsomorphic ℱ (maxIntersectingWithAvoid n k ℳ))) ∧
      (k = 4 → t = 3 →
        (#ℱ = #(maxIntersectingWithAvoid n k ℳ) ↔
          Finset.FamilyIsomorphic ℱ (familyE n 4 (n - 4)) ∨
            Finset.FamilyIsomorphic ℱ (familyJ n 4 2) ∨
            Finset.FamilyIsomorphic ℱ (familyH n 4 2))) ∧
      (k = 4 → t = 3 → ℱ.diversity ≤ n - 4 →
        (#ℱ = #(maxIntersectingWithAvoid n k ℳ) ↔
          Finset.FamilyIsomorphic ℱ (familyE n 4 (n - 4)) ∨
            Finset.FamilyIsomorphic ℱ (familyJ n 4 2))) := by
  have hn0 : 0 < n := by omega
  set ℱ' := maxIntersectingWithAvoid n k ℳ
  by_cases htk : t ≤ k - 1
  · obtain ⟨h1, h2, _, h4, h5⟩ :=
      thmclass2_part1_lt_k hk h2k ht3 htk hsz hint hdiv hℳ_sub hℳ_min hℳ_ci
    exact ⟨h1, h2, h4, h5⟩
  · rcases ℳ.eq_empty_or_nonempty with rfl | ⟨M₀, hM₀⟩
    · have hℱ'_card : #ℱ' = (n - 1).choose (k - 1) := by
        have hsum := card_avoid_add_card_link ℱ' ⟨0, hn0⟩
        rw [avoid_maxIntersectingWithAvoid hn0 (fun _ h ↦ (notMem_empty _ h).elim),
          link_maxIntersectingWithAvoid hn0 (by omega) (fun _ h ↦ (notMem_empty _ h).elim),
          card_empty, zero_add] at hsum
        have hfilt : ((Finset.univ.erase (⟨0, hn0⟩ : Fin n)).powersetCard (k - 1)).filter
            (fun A ↦ ∀ M ∈ (∅ : Finset (Finset (Fin n))), ¬ Disjoint A M) =
            (Finset.univ.erase (⟨0, hn0⟩ : Fin n)).powersetCard (k - 1) := by
          ext A
          simp
        rw [← hsum, hfilt, card_powersetCard, card_erase_of_mem (mem_univ _), card_univ,
          Fintype.card_fin]
      by_cases hav0 : #(avoid ℱ ⟨0, hn0⟩) = 0
      · have hsub := subset_maxIntersectingWithAvoid hn0 hsz hint (card_eq_zero.mp hav0)
        refine ⟨card_le_card hsub,
          fun _ ↦ ⟨fun hEq ↦ eq_of_subset_of_card_le hsub hEq.symm.le ▸
            Finset.FamilyIsomorphic.refl ℱ', fun hIso ↦ hIso.card_eq⟩,
          fun hk4 ht3' ↦ ?_, fun hk4 ht3' _ ↦ ?_⟩
        · rw [commonInter_empty, card_univ, Fintype.card_fin] at hℳ_ci
          omega
        · rw [commonInter_empty, card_univ, Fintype.card_fin] at hℳ_ci
          omega
      · have hdiv_ge1 : (n - k - 1).choose (n - k - 1) ≤ ℱ.diversity := by
          rw [Nat.choose_self]
          omega
        have hkz := thm1_kupavskii_zakharov_nat (n := n) (k := k) (u := k)
          (by omega) le_rfl h2k hsz hint hdiv_ge1
        rw [Nat.choose_self] at hkz
        have hgt1 : 1 < (n - k - 1).choose (k - 1) := by
          calc 1 < k := by omega
            _ = k.choose (k - 1) := by
              rw [Nat.choose_symm_of_eq_add (by omega : k = (k - 1) + 1), Nat.choose_one_right]
            _ ≤ (n - k - 1).choose (k - 1) := Nat.choose_le_choose (k - 1) (by omega)
        have hchoose_le : (n - k - 1).choose (k - 1) ≤ (n - 1).choose (k - 1) :=
          Nat.choose_le_choose (k - 1) (by omega)
        have hlt : #ℱ < #ℱ' := by omega
        exact ⟨hlt.le,
          fun _ ↦ ⟨fun hEq ↦ absurd hEq hlt.ne, fun hIso ↦ absurd hIso.card_eq hlt.ne⟩,
          fun hk4 ht3' ↦ by omega, fun hk4 ht3' _ ↦ by omega⟩
    · have hM₀_c : #M₀ = k := hsz (mem_avoid.mp (hℳ_sub hM₀)).1
      have hci_sub : commonInter n ℳ ⊆ M₀ := commonInter_subset_of_mem hM₀
      have hle_k : t ≤ k := hℳ_ci ▸ hM₀_c ▸ card_le_card hci_sub
      have htk_eq : t = k := by omega
      have hci_eq_M₀ : commonInter n ℳ = M₀ :=
        eq_of_subset_of_card_le hci_sub (by rw [hℳ_ci, hM₀_c, htk_eq])
      have hℳ_sing : ℳ = {M₀} := by
        ext M
        simp only [mem_singleton]
        refine ⟨fun hM ↦ ?_, fun hEq ↦ hEq ▸ hM₀⟩
        have hsub : M₀ ⊆ M := hci_eq_M₀ ▸ commonInter_subset_of_mem hM
        exact (eq_of_subset_of_card_le hsub (by rw [hM₀_c, hsz (mem_avoid.mp (hℳ_sub hM)).1])).symm
      have h0M₀ : (⟨0, hn0⟩ : Fin n) ∉ M₀ := (mem_avoid.mp (hℳ_sub hM₀)).2
      have hℱ'_iso : Finset.FamilyIsomorphic ℱ' (familyJ n k 1) := by
        dsimp only [ℱ']
        rw [hℳ_sing]
        exact singleton_maxIntersectingWithAvoid_iso_familyJ_one (by omega) h2k hM₀_c h0M₀
      have hav_pos : 1 ≤ #(avoid ℱ ⟨0, hn0⟩) := card_pos.mpr ⟨M₀, hℳ_sub hM₀⟩
      by_cases hav1 : #(avoid ℱ ⟨0, hn0⟩) = 1
      · have hℱ_sub : ℱ ⊆ ℱ' := by
          have hav_eq : avoid ℱ ⟨0, hn0⟩ = ℳ :=
            (eq_of_subset_of_card_le hℳ_sub (by rw [hav1, hℳ_sing, card_singleton])).symm
          exact subset_maxIntersectingWithAvoid hn0 hsz hint hav_eq
        exact ⟨card_le_card hℱ_sub,
          fun _ ↦ ⟨fun hEq ↦ eq_of_subset_of_card_le hℱ_sub hEq.ge ▸
            Finset.FamilyIsomorphic.refl ℱ', fun hIso ↦ hIso.card_eq⟩,
          fun hk4 ht3' ↦ by omega, fun hk4 ht3' _ ↦ by omega⟩
      · obtain ⟨A, hA, B, hB, hABne⟩ := one_lt_card.mp (by omega : 1 < #(avoid ℱ ⟨0, hn0⟩))
        have hci_av_lt : #(commonInter n (avoid ℱ ⟨0, hn0⟩)) ≤ k - 1 := by
          have hsubA : commonInter n (avoid ℱ ⟨0, hn0⟩) ⊆ A ∩ B :=
            subset_inter (commonInter_subset_of_mem hA) (commonInter_subset_of_mem hB)
          have hltA : #(A ∩ B) < k := by
            have hAc : #A = k := hsz (mem_avoid.mp hA).1
            have hBc : #B = k := hsz (mem_avoid.mp hB).1
            by_contra hge
            have hEqA := eq_of_subset_of_card_le (inter_subset_left (s₁ := A) (s₂ := B)) (by omega)
            exact hABne (eq_of_subset_of_card_le (hEqA ▸ inter_subset_right) (by omega))
          have hc := card_le_card hsubA
          omega
        have hp2 := (thmclass2_part2_lt_k hk h2k (t := k - 1) (by omega) le_rfl
          hsz hint hdiv hci_av_lt).1
        rw [show k - (k - 1) + 1 = 2 by omega] at hp2
        have hlt_J1 := hp2.trans_lt (card_familyJ_one_gt_two hk h2k)
        rw [← hℱ'_iso.card_eq] at hlt_J1
        exact ⟨hlt_J1.le,
          fun _ ↦ ⟨fun hEq ↦ absurd hEq hlt_J1.ne, fun hIso ↦ absurd hIso.card_eq hlt_J1.ne⟩,
          fun hk4 ht3' ↦ by omega, fun hk4 ht3' _ ↦ by omega⟩

/-- Theorem 1.4, Part 2: for `n > 2k ≥ 8`, `3 ≤ t ≤ k`,
and any `k`-uniform intersecting family `ℱ` on `Fin n` with `ℱ.diversity = #(avoid ℱ 0)` and
`#(commonInter n (avoid ℱ 0)) ≤ t`, we have `#ℱ ≤ #(familyJ n k (k - t + 1))`. Moreover, for
`k ≥ 5`:
- if `n ≥ 3k - t`, equality holds if and only if `ℱ` is isomorphic to `𝒥_{k - t + 1}`;
- if `2k + 1 ≤ n < 3k - t`, equality holds if and only if `ℱ` is isomorphic to `𝒥_i` for some
  `k - t + 1 ≤ i ≤ k`. -/
theorem thmclass2_part2 {n k t : ℕ} (hk : 4 ≤ k) (h2k : 2 * k < n) (ht3 : 3 ≤ t) (htk : t ≤ k)
    {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hdiv : ℱ.diversity = #(avoid ℱ ⟨0, by omega⟩))
    (hci : #(commonInter n (avoid ℱ ⟨0, by omega⟩)) ≤ t) :
    #ℱ ≤ #(familyJ n k (k - t + 1)) ∧
      (5 ≤ k → 3 * k - t ≤ n →
        (#ℱ = #(familyJ n k (k - t + 1)) ↔ Finset.FamilyIsomorphic ℱ (familyJ n k (k - t + 1)))) ∧
      (5 ≤ k → n < 3 * k - t →
        (#ℱ = #(familyJ n k (k - t + 1)) ↔
          ∃ i, k - t + 1 ≤ i ∧ i ≤ k ∧ Finset.FamilyIsomorphic ℱ (familyJ n k i))) := by
  have hn0 : 0 < n := by omega
  rcases eq_or_lt_of_le htk with htk_eq | hlt_k
  · rw [htk_eq, show k - k + 1 = 1 by omega]
    have hav_ne : (avoid ℱ ⟨0, hn0⟩).Nonempty :=
      nonempty_of_card_commonInter_lt (k := k + 1) (by omega) (by omega)
    obtain ⟨M₀, hM₀⟩ := hav_ne
    have hM₀_c : #M₀ = k := hsz (mem_avoid.mp hM₀).1
    have h0M₀ : (⟨0, hn0⟩ : Fin n) ∉ M₀ := (mem_avoid.mp hM₀).2
    have hmin_sing : IsMinimalCommonInter n {M₀} := by
      rw [isMinimalCommonInter_iff]
      intro M hM
      rw [mem_singleton.mp hM, commonInter_singleton, erase_singleton, commonInter_empty,
        card_univ, Fintype.card_fin, hM₀_c]
      omega
    have hci_sing : #(commonInter n {M₀}) = k := by rw [commonInter_singleton, hM₀_c]
    have hp1 := thmclass2_part1 hk h2k (htk_eq ▸ ht3) hsz hint hdiv
      (singleton_subset_iff.mpr hM₀) hmin_sing hci_sing
    have hℱ'_iso := singleton_maxIntersectingWithAvoid_iso_familyJ_one (by omega) h2k hM₀_c h0M₀
    refine ⟨hℱ'_iso.card_eq ▸ hp1.1, fun hk5 _ ↦ ?_, fun _ hnlt ↦ by omega⟩
    constructor
    · intro hEq
      exact ((hp1.2.1 hk5).mp (hEq.trans hℱ'_iso.card_eq.symm)).trans hℱ'_iso
    · exact fun hIso ↦ hIso.card_eq
  · exact thmclass2_part2_lt_k hk h2k ht3 (by omega) hsz hint hdiv hci

end

end Papers.arxiv_2412_07974
