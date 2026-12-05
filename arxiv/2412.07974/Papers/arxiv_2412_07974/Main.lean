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

public import Papers.arxiv_2412_07974.Classification

/-!
# Sharpness, Corollaries, and Classical Deductions (`arXiv:2412.07974`)

This module completes the consequences and sharpness results from Section 1 of Andrey Kupavskii,
*Structure of non-trivial intersecting families* (`arXiv:2412.07974`), under standard Lean axioms.

## Main declarations

- `card_familyJ_pred_lt_familyH_two`: sharpness of `t ≥ 3` in `thmclass2_part2`, showing that for
  `k ≥ 4` and `n > 2k^3`, `#(𝒥_{k - 1}) < #(ℋ_2)` while `ℋ_2` satisfies `t = 2`.
- `cormk_corollary_1_5`: stability above `#(𝒥_3)` and extremal classification at `#(𝒥_3)`.
- `thmhk_han_kohayakawa`: Han–Kohayakawa theorem deduced from
  `thmclass2_part2` at `t = k - 1`.
- `thmko_kostochka_mubayi`: Kostochka–Mubayi theorem deduced from
  `cormk_corollary_1_5`.
- `nonvacuity_k5_main_theorems`: concrete joint non-vacuity witnesses on `Fin 12` and `Fin 11`
  (`k = 5`).

## Source correspondence

- `\label{cormk}`: `cormk_corollary_1_5`.
- `\label{thmhk}`, `\label{eqhk}`: `thmhk_han_kohayakawa`.
- `\label{thmko}`: `thmko_kostochka_mubayi`.

## Formalization Notes

None in this module.
-/

namespace Papers.arxiv_2412_07974

open Finset

/-! ### Private Helpers -/

private lemma avoid_map_equiv_at_zero' {n : ℕ} (hn : 0 < n) (e : Fin n ≃ Fin n)
    (ℱ : Finset (Finset (Fin n))) :
    avoid (ℱ.map e.finsetCongr.toEmbedding) (e ⟨0, hn⟩) =
      (avoid ℱ ⟨0, hn⟩).map e.finsetCongr.toEmbedding := by
  ext A
  simp only [mem_avoid, mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
  constructor
  · rintro ⟨⟨B, hB, rfl⟩, hnot⟩
    exact ⟨B, ⟨hB, fun h0B ↦ hnot (mem_map_of_mem _ h0B)⟩, rfl⟩
  · rintro ⟨B, ⟨hB, h0B⟩, rfl⟩
    refine ⟨⟨B, hB, rfl⟩, fun hmem ↦ ?_⟩
    obtain ⟨x, hxB, hxe⟩ := mem_map.mp hmem
    exact h0B (e.injective hxe ▸ hxB)

private lemma exists_iso_diversity_eq_avoid_zero {n : ℕ} (hn : 0 < n)
    (ℱ : Finset (Finset (Fin n))) :
    ∃ 𝒢 : Finset (Finset (Fin n)), Finset.FamilyIsomorphic ℱ 𝒢 ∧
      𝒢.diversity = #(avoid 𝒢 ⟨0, hn⟩) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨x₀, hx₀⟩ := exists_card_avoid_eq_diversity ℱ
  let e : Fin n ≃ Fin n := Equiv.swap x₀ ⟨0, hn⟩
  let 𝒢 := ℱ.map e.finsetCongr.toEmbedding
  have hIso : Finset.FamilyIsomorphic ℱ 𝒢 := Finset.familyIsomorphic_iff.mpr ⟨e, rfl⟩
  refine ⟨𝒢, hIso, ?_⟩
  have hinv := avoid_map_equiv_at_zero' hn e.symm (ℱ.map e.finsetCongr.toEmbedding)
  have hmap_back : (ℱ.map e.finsetCongr.toEmbedding).map e.symm.finsetCongr.toEmbedding = ℱ := by
    ext A
    simp only [mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
    constructor
    · rintro ⟨B, ⟨C, hC, rfl⟩, rfl⟩
      have hCC : (C.map e.toEmbedding).map e.symm.toEmbedding = C := by
        ext y
        simp
      rwa [hCC]
    · intro hA
      refine ⟨A.map e.toEmbedding, ⟨A, hA, rfl⟩, ?_⟩
      ext y
      simp
  have he_symm : e.symm ⟨0, hn⟩ = x₀ := by simp [e]
  rw [hmap_back, he_symm] at hinv
  have hcard : #(avoid 𝒢 ⟨0, hn⟩) = #(avoid ℱ x₀) := by
    have hc := congrArg Finset.card hinv
    rw [hc, card_map]
  rw [← familyIsomorphic_diversity_eq hIso, hcard, hx₀]

private lemma exists_equiv_fix_subset' {n : ℕ} {P S₁ S₂ : Finset (Fin n)}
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

private lemma exists_equiv_fix_two_subsets' {n : ℕ} {P S₁ S₂ T₁ T₂ : Finset (Fin n)}
    (hPS₁ : Disjoint P S₁) (hPS₂ : Disjoint P S₂) (hS₁₂ : Disjoint S₁ S₂)
    (hPT₁ : Disjoint P T₁) (hPT₂ : Disjoint P T₂) (hT₁₂ : Disjoint T₁ T₂)
    (hc₁ : #S₁ = #T₁) (hc₂ : #S₂ = #T₂) :
    ∃ e : Fin n ≃ Fin n, (∀ x ∈ P, e x = x) ∧
      S₁.map e.toEmbedding = T₁ ∧ S₂.map e.toEmbedding = T₂ := by
  obtain ⟨e₁, hfix₁, hm₁⟩ := exists_equiv_fix_subset' hPS₁ hPT₁ hc₁
  have hfix_map : ∀ {Q : Finset (Fin n)} (f : Fin n ≃ Fin n),
      (∀ x ∈ Q, f x = x) → Q.map f.toEmbedding = Q := fun f hf ↦ by
    ext y
    simp only [mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, h⟩
      rw [← h, hf x hx]
      exact hx
    · intro hy
      exact ⟨y, hy, hf y hy⟩
  have hPmap₁ : P.map e₁.toEmbedding = P := hfix_map e₁ hfix₁
  have hdisj_mid : Disjoint (P ∪ T₁) (S₂.map e₁.toEmbedding) := by
    rw [← hPmap₁, ← hm₁, ← map_union, disjoint_map]
    exact disjoint_union_left.mpr ⟨hPS₂, hS₁₂⟩
  obtain ⟨e₂, hfix₂, hm₂⟩ := exists_equiv_fix_subset' hdisj_mid
    (disjoint_union_left.mpr ⟨hPT₂, hT₁₂⟩) (by rw [card_map, hc₂])
  have htr : ∀ Q : Finset (Fin n),
      Q.map (e₁.trans e₂).toEmbedding = (Q.map e₁.toEmbedding).map e₂.toEmbedding := by
    intro Q
    ext y
    simp only [mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨e₁ a, ⟨a, ha, rfl⟩, h⟩, fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, h⟩⟩
  refine ⟨e₁.trans e₂, fun x hx ↦ ?_, ?_, ?_⟩
  · simp only [Equiv.trans_apply]
    rw [hfix₁ x hx]
    exact hfix₂ x (mem_union_left _ hx)
  · rw [htr, hm₁]
    exact hfix_map e₂ (fun x hx ↦ hfix₂ x (mem_union_right _ hx))
  · rw [htr, hm₂]

private lemma succ_mul_choose (m r : ℕ) :
    (m + 1) * m.choose r = (m + 1).choose (r + 1) * (r + 1) := by
  induction m generalizing r with
  | zero =>
    cases r with
    | zero => decide
    | succ r =>
      rw [Nat.choose_eq_zero_of_lt (by omega : 0 < r + 1),
        Nat.choose_eq_zero_of_lt (by omega : 1 < r + 1 + 1), mul_zero, zero_mul]
  | succ m ih =>
    cases r with
    | zero => simp
    | succ r =>
      have hp1 := Nat.choose_succ_succ (m + 1) (r + 1)
      have hp2 := Nat.choose_succ_succ m r
      have ih1 := ih r
      have ih2 := ih (r + 1)
      rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one] at hp1 hp2
      nlinarith

private lemma exists_familyE_of_commonInter_ge_pred {n k : ℕ} (hk : 2 ≤ k) (h2k : 2 * k < n)
    {𝒢 : Finset (Finset (Fin n))} (hsz : (𝒢 : Set (Finset (Fin n))).Sized k)
    (hint : (𝒢 : Set (Finset (Fin n))).Intersecting)
    (hci : k - 1 ≤ #(commonInter n (avoid 𝒢 ⟨0, by omega⟩))) :
    ∃ l, (l ≤ k - 1 ∨ l = n - k) ∧ IsSubfamilyUpToIso 𝒢 (familyE n k l) := by
  have hn0 : 0 < n := by omega
  rcases (avoid 𝒢 ⟨0, hn0⟩).eq_empty_or_nonempty with hav_emp | ⟨M₀, hM₀⟩
  · refine ⟨0, Or.inl (Nat.zero_le _), ⟨𝒢, Finset.FamilyIsomorphic.refl 𝒢, ?_⟩⟩
    have hempty : familyEAvoid n k 0 = ∅ := by
      rw [familyEAvoid_def, finIcc_eq_empty_of_gt (by omega : k + 0 < k + 1), image_empty]
    rw [familyE_def, hempty]
    exact subset_maxIntersectingWithAvoid hn0 hsz hint hav_emp
  · obtain ⟨K, hK_sub, hKc⟩ := exists_subset_card_eq hci
    have hKM₀ : K ⊆ M₀ := hK_sub.trans (commonInter_subset_of_mem hM₀)
    have h0K : (⟨0, hn0⟩ : Fin n) ∉ K := fun h ↦ (mem_avoid.mp hM₀).2 (hKM₀ h)
    set U := Finset.univ.erase (⟨0, hn0⟩ : Fin n)
    have hKU : K ⊆ U := fun x hx ↦ mem_erase.mpr ⟨fun h ↦ h0K (h ▸ hx), mem_univ x⟩
    set S := (U \ K).filter (fun x ↦ insert x K ∈ avoid 𝒢 ⟨0, hn0⟩)
    set l₀ := #S
    have hl₀_le : l₀ ≤ n - k := by
      have h1 : #S ≤ #(U \ K) := card_filter_le _ _
      rw [card_sdiff_of_subset hKU, card_erase_of_mem (mem_univ _), card_univ,
        Fintype.card_fin, hKc] at h1
      omega
    have hav_eq : avoid 𝒢 ⟨0, hn0⟩ = S.image (fun x ↦ insert x K) := by
      ext M
      simp only [S, mem_image, mem_filter, mem_sdiff]
      constructor
      · intro hM
        have hKM : K ⊆ M := hK_sub.trans (commonInter_subset_of_mem hM)
        obtain ⟨x, hx_eq⟩ := card_eq_one.mp (show #(M \ K) = 1 by
          rw [card_sdiff_of_subset hKM, hsz (mem_avoid.mp hM).1, hKc]
          omega)
        have hxMK : x ∈ M \ K := hx_eq ▸ mem_singleton_self x
        have hMeq : insert x K = M := by
          rw [← singleton_union, ← hx_eq, union_comm, union_sdiff_of_subset hKM]
        exact ⟨x, ⟨⟨mem_erase.mpr ⟨fun h ↦ (mem_avoid.mp hM).2 (h ▸ (mem_sdiff.mp hxMK).1),
          mem_univ x⟩, (mem_sdiff.mp hxMK).2⟩, hMeq ▸ hM⟩, hMeq⟩
      · rintro ⟨x, ⟨_, hins⟩, rfl⟩
        exact hins
    obtain ⟨e, hfix0, hmK, hmS⟩ := exists_equiv_fix_two_subsets'
      (P := {⟨0, hn0⟩}) (S₁ := K) (S₂ := S)
      (T₁ := finIcc n 2 k) (T₂ := finIcc n (k + 1) (k + l₀))
      (disjoint_singleton_left.mpr h0K)
      (disjoint_singleton_left.mpr fun h ↦
        (mem_erase.mp (mem_sdiff.mp (mem_filter.mp h).1).1).1 rfl)
      (Finset.disjoint_right.mpr fun _ hxS hxK ↦ (mem_sdiff.mp (mem_filter.mp hxS).1).2 hxK)
      (disjoint_singleton_left.mpr (zero_notMem_finIcc (by omega) hn0))
      (disjoint_singleton_left.mpr (zero_notMem_finIcc (by omega) hn0))
      (disjoint_finIcc_of_lt (by omega))
      (by
        rw [hKc, card_finIcc (by omega) (by omega) (by omega)]
        omega)
      (by
        rw [card_finIcc (by omega) (by omega) (by omega)]
        omega)
    have he0 : e ⟨0, hn0⟩ = ⟨0, hn0⟩ := hfix0 ⟨0, hn0⟩ (mem_singleton_self _)
    have hav_map : (avoid 𝒢 ⟨0, hn0⟩).map e.finsetCongr.toEmbedding = familyEAvoid n k l₀ := by
      rw [hav_eq, familyEAvoid_def]
      ext A
      simp only [mem_map, mem_image, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
      constructor
      · rintro ⟨B, ⟨x, hxS, rfl⟩, rfl⟩
        refine ⟨e x, hmS ▸ mem_map_of_mem _ hxS, ?_⟩
        simp only [map_insert, hmK, Equiv.coe_toEmbedding]
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨x, hxS, rfl⟩ := mem_map.mp (hmS ▸ hy)
        refine ⟨insert x K, ⟨x, hxS, rfl⟩, ?_⟩
        simp only [map_insert, hmK, Equiv.coe_toEmbedding]
    have hsub_l₀ : 𝒢.map e.finsetCongr.toEmbedding ⊆ familyE n k l₀ := by
      rw [familyE_def, ← hav_map, maxIntersectingWithAvoid_map_equiv hn0 e he0]
      exact map_subset_map.mpr (subset_maxIntersectingWithAvoid hn0 hsz hint rfl)
    have hIso : Finset.FamilyIsomorphic 𝒢 (𝒢.map e.finsetCongr.toEmbedding) :=
      Finset.familyIsomorphic_iff.mpr ⟨e, rfl⟩
    by_cases hlk : l₀ ≤ k - 1
    · exact ⟨l₀, Or.inl hlk, ⟨_, hIso, hsub_l₀⟩⟩
    · refine ⟨n - k, Or.inr rfl, ⟨_, hIso, hsub_l₀.trans ?_⟩⟩
      exact familyE_subset_familyE_top hk (by omega) (by omega)

@[expose] public section

/-! ### 1. Sharpness of `t ≥ 3` (`t = 2` Remark, `main.tex:116-118`) -/

/-- Sharpness of `t ≥ 3` in `thmclass2_part2` (`main.tex:116-118` and Footnote 3): for every
`k ≥ 4` and `n > 2k^3`, the family `ℋ_2 = familyH n k 2` is `k`-uniform, intersecting, satisfies
`(familyH n k 2).diversity = #(avoid (familyH n k 2) 0)` and
`#(commonInter n (avoid (familyH n k 2) 0)) = 2`, yet `#(familyJ n k (k - 1)) < #(familyH n k 2)`.
-/
theorem card_familyJ_pred_lt_familyH_two {n k : ℕ} (hk : 4 ≤ k) (hn : 2 * k ^ 3 < n) :
    (familyH n k 2 : Set (Finset (Fin n))).Sized k ∧
      (familyH n k 2 : Set (Finset (Fin n))).Intersecting ∧
      (familyH n k 2).diversity = #(avoid (familyH n k 2) ⟨0, by omega⟩) ∧
      #(commonInter n (avoid (familyH n k 2) ⟨0, by omega⟩)) = 2 ∧
      #(familyJ n k (k - 1)) < #(familyH n k 2) := by
  have hk3_ge : 64 ≤ k ^ 3 := by
    have hk2 : 16 ≤ k * k := Nat.mul_le_mul hk hk
    calc 64 = 16 * 4 := rfl
      _ ≤ (k * k) * k := Nat.mul_le_mul hk2 hk
      _ = k ^ 3 := by ring
  have hn128 : 128 < n := by omega
  have h2k : 2 * k < n := by
    have h1 : k ≤ k ^ 3 := by
      calc k = k * 1 := (Nat.mul_one k).symm
        _ ≤ k * (k * k) := Nat.mul_le_mul_left k (by nlinarith)
        _ = k ^ 3 := by ring
    omega
  have hk_cube_lt : (k - 2) + (k - 2) * (k - 2) * (k - 2) < n - 3 := by
    have hlt_add : (k - 2) + (k - 2) * (k - 2) * (k - 2) + 3 < n := by
      set m := k - 2
      have hm : k = m + 2 := by omega
      rw [hm] at hn
      nlinarith
    omega
  clear hk3_ge
  have hn0 : 0 < n := by omega
  refine ⟨sized_familyH n k 2, intersecting_familyH (by omega) (by omega),
    diversity_familyH_eq_avoid_zero le_rfl (by omega) h2k, ?_, ?_⟩
  · have hci_eq : commonInter n (avoid (familyH n k 2) ⟨0, hn0⟩) = finIcc n 2 3 := by
      apply Subset.antisymm
      · intro x hx
        by_contra hxnot
        set C := finIcc n 2 3
        have hCc : #C = 2 := by rw [card_finIcc (by omega) (by omega) (by omega)]
        set W₀ := Finset.univ.erase (⟨0, hn0⟩ : Fin n) \ C
        have hCsub : C ⊆ Finset.univ.erase ⟨0, hn0⟩ := fun z hz ↦
          mem_erase.mpr ⟨fun h ↦ zero_notMem_finIcc (by omega) hn0 (h ▸ hz), mem_univ z⟩
        have hW₀c : #W₀ = n - 3 := by
          rw [card_sdiff_of_subset hCsub, card_erase_of_mem (mem_univ _), card_univ,
            Fintype.card_fin, hCc]
          omega
        have hWc : k - 2 ≤ #(W₀.erase x) := by
          by_cases hxW : x ∈ W₀
          · rw [card_erase_of_mem hxW, hW₀c]
            omega
          · rw [erase_eq_of_notMem hxW, hW₀c]
            omega
        obtain ⟨B, hBW, hBc⟩ := exists_subset_card_eq hWc
        have hdCB : Disjoint C B := Finset.disjoint_left.mpr fun z hzC hzB ↦
          (mem_sdiff.mp (mem_of_mem_erase (hBW hzB))).2 hzC
        have hmem_av : C ∪ B ∈ avoid (familyH n k 2) ⟨0, hn0⟩ := by
          rw [avoid_familyH hn0, mem_filter, mem_powersetCard, subset_erase]
          refine ⟨⟨⟨subset_univ _, ?_⟩, ?_⟩, subset_union_left⟩
          · rw [mem_union, not_or]
            exact ⟨zero_notMem_finIcc (by omega) hn0,
              fun h ↦ (mem_erase.mp (mem_sdiff.mp (mem_of_mem_erase (hBW h))).1).1 rfl⟩
          · rw [card_union_of_disjoint hdCB, hCc, hBc]
            omega
        have hxCB : x ∈ C ∪ B := mem_commonInter.mp hx (C ∪ B) hmem_av
        rcases mem_union.mp hxCB with hxC | hxB
        · exact hxnot hxC
        · exact (mem_erase.mp (hBW hxB)).1 rfl
      · intro x hx
        refine mem_commonInter.mpr fun M hM ↦ ?_
        rw [avoid_familyH hn0, mem_filter] at hM
        exact hM.2 hx
    rw [hci_eq, card_finIcc (by omega) (by omega) (by omega)]
  · have hH2_eq : #(familyH n k 2) = (n - 2).choose (k - 2) + 2 * (n - 3).choose (k - 2) := by
      rw [card_familyH (by omega) (by omega) (by omega), show n - 2 - 1 = n - 3 by omega]
      have hp1 : (n - 1).choose (k - 1) = (n - 2).choose (k - 2) + (n - 2).choose (k - 1) := by
        have h := Nat.choose_succ_succ (n - 2) (k - 2)
        rwa [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show n - 2 + 1 = n - 1 by omega,
          show k - 2 + 1 = k - 1 by omega] at h
      have hp2 : (n - 2).choose (k - 1) = (n - 3).choose (k - 2) + (n - 3).choose (k - 1) := by
        have h := Nat.choose_succ_succ (n - 3) (k - 2)
        rwa [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show n - 3 + 1 = n - 2 by omega,
          show k - 2 + 1 = k - 1 by omega] at h
      omega
    have hJ_sum := card_avoid_add_card_link (familyJ n k (k - 1)) ⟨0, hn0⟩
    have havJ := card_avoid_familyJ_ge_two (n := n) (k := k) (i := k - 1)
      (by omega) (by omega) (by omega) h2k
    let p₁ : Fin n := ⟨k - 1, by omega⟩
    let p₂ : Fin n := ⟨k, by omega⟩
    have hp₁₂ : p₁ ≠ p₂ := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp [p₁, p₂] at hv
      omega
    have hp₁0 : p₁ ≠ ⟨0, hn0⟩ := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp [p₁] at hv
      omega
    have hp₂0 : p₂ ≠ ⟨0, hn0⟩ := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp [p₂] at hv
      omega
    set U := Finset.univ.erase (⟨0, hn0⟩ : Fin n)
    set L := link (familyJ n k (k - 1)) ⟨0, hn0⟩
    have hL_sub : L ⊆ U.powersetCard (k - 1) :=
      link_subset_powersetCard_erase (sized_familyJ (by omega) (by omega)) ⟨0, hn0⟩
    set L₁ := L.filter (p₁ ∈ ·)
    set L₂ := (L.filter (p₁ ∉ ·)).filter (p₂ ∈ ·)
    set L₃ := (L.filter (p₁ ∉ ·)).filter (p₂ ∉ ·)
    have hL_split : #L = #L₁ + #L₂ + #L₃ := by
      have s1 : #L₁ + #(L.filter (p₁ ∉ ·)) = #L :=
        card_filter_add_card_filter_not (s := L) (p₁ ∈ ·)
      have s2 : #L₂ + #L₃ = #(L.filter (p₁ ∉ ·)) :=
        card_filter_add_card_filter_not (s := L.filter (p₁ ∉ ·)) (p₂ ∈ ·)
      omega
    have hL₁_le : #L₁ ≤ (n - 2).choose (k - 2) := by
      have h1 : #L₁ ≤ #((U.erase p₁).powersetCard (k - 2)) := by
        refine card_le_card_of_injOn (·.erase p₁) (fun A hA ↦ ?_) (fun A₁ h₁ A₂ h₂ hEq ↦ ?_)
        · obtain ⟨hAL, hp₁A⟩ := mem_filter.mp (mem_coe.mp hA)
          obtain ⟨hAU, hAc⟩ := mem_powersetCard.mp (hL_sub hAL)
          refine mem_coe.mpr (mem_powersetCard.mpr
            ⟨subset_erase.mpr ⟨(erase_subset p₁ A).trans hAU, notMem_erase p₁ A⟩, ?_⟩)
          rw [card_erase_of_mem hp₁A, hAc]
          omega
        · dsimp only at hEq
          rw [← insert_erase (mem_filter.mp (mem_coe.mp h₁)).2,
            ← insert_erase (mem_filter.mp (mem_coe.mp h₂)).2, hEq]
      rw [card_powersetCard, card_erase_of_mem (mem_erase.mpr ⟨hp₁0, mem_univ p₁⟩),
        card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h1
      simpa [show n - 1 - 1 = n - 2 by omega] using h1
    have hL₂_le : #L₂ ≤ (n - 3).choose (k - 2) := by
      have h2 : #L₂ ≤ #(((U.erase p₁).erase p₂).powersetCard (k - 2)) := by
        refine card_le_card_of_injOn (·.erase p₂) (fun A hA ↦ ?_) (fun A₁ h₁ A₂ h₂ hEq ↦ ?_)
        · obtain ⟨hAp₁, hp₂A⟩ := mem_filter.mp (mem_coe.mp hA)
          obtain ⟨hAL, hp₁A⟩ := mem_filter.mp hAp₁
          obtain ⟨hAU, hAc⟩ := mem_powersetCard.mp (hL_sub hAL)
          refine mem_coe.mpr (mem_powersetCard.mpr ⟨subset_erase.mpr ⟨subset_erase.mpr
            ⟨(erase_subset p₂ A).trans hAU, mt mem_of_mem_erase hp₁A⟩, notMem_erase p₂ A⟩, ?_⟩)
          rw [card_erase_of_mem hp₂A, hAc]
          omega
        · dsimp only at hEq
          rw [← insert_erase (mem_filter.mp (mem_coe.mp h₁)).2,
            ← insert_erase (mem_filter.mp (mem_coe.mp h₂)).2, hEq]
      rw [card_powersetCard,
        card_erase_of_mem (mem_erase.mpr ⟨hp₁₂.symm, mem_erase.mpr ⟨hp₂0, mem_univ p₂⟩⟩),
        card_erase_of_mem (mem_erase.mpr ⟨hp₁0, mem_univ p₁⟩),
        card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h2
      simpa [show n - 1 - 1 - 1 = n - 3 by omega] using h2
    set A₁ := finIcc n 2 (k - 1)
    set A₂ := finIcc n (k + 2) (2 * k - 1)
    set W := (U.erase p₁).erase p₂
    have hWc : #W = n - 3 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hp₁₂.symm, mem_erase.mpr ⟨hp₂0, mem_univ p₂⟩⟩),
        card_erase_of_mem (mem_erase.mpr ⟨hp₁0, mem_univ p₁⟩),
        card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
    have hA₁c : #A₁ = k - 2 := by
      rw [card_finIcc (by omega) (by omega) (by omega)]
      omega
    have hA₂c : #A₂ = k - 2 := by
      rw [card_finIcc (by omega) (by omega) (by omega)]
      omega
    have hdisjA : Disjoint A₁ A₂ := disjoint_finIcc_of_lt (by omega)
    have hL₃_sub : L₃ ⊆ (A₁ ×ˢ A₂).biUnion
        (fun xy ↦ ((W.erase xy.1).erase xy.2).powersetCard (k - 3) |>.image
          (fun B ↦ insert xy.1 (insert xy.2 B))) := by
      intro A hA
      obtain ⟨hAp₁, hp₂A⟩ := mem_filter.mp hA
      obtain ⟨hAL, hp₁A⟩ := mem_filter.mp hAp₁
      obtain ⟨hAU, hAc⟩ := mem_powersetCard.mp (hL_sub hAL)
      have hAW : A ⊆ W := subset_erase.mpr ⟨subset_erase.mpr ⟨hAU, hp₁A⟩, hp₂A⟩
      have hJmem := (mem_link.mp hAL).2
      rw [mem_familyJ hn0] at hJmem
      have hhit : ¬ Disjoint (insert ⟨0, hn0⟩ A) (intervalI n k 1) ∧
          ¬ Disjoint (insert ⟨0, hn0⟩ A) (intervalI n k (k - 1)) := by
        rcases hJmem with (hEq | hEq) | ⟨_, _, h1, h2⟩
        · exfalso
          exact zero_notMem_intervalI le_rfl hn0 (hEq ▸ mem_insert_self _ _)
        · exfalso
          exact zero_notMem_intervalI (by omega) hn0 (hEq ▸ mem_insert_self _ _)
        · exact ⟨h1, h2⟩
      have hhit1 : ¬ Disjoint A A₁ := by
        intro hd
        apply hhit.1
        rw [disjoint_insert_left]
        refine ⟨zero_notMem_intervalI le_rfl hn0, Finset.disjoint_left.mpr fun x hxA hxI ↦ ?_⟩
        rw [intervalI_def, mem_finIcc] at hxI
        by_cases hxk1 : x.val + 1 ≤ k - 1
        · exact Finset.disjoint_left.mp hd hxA (by
            rw [mem_finIcc]
            omega)
        · by_cases hxk : x.val + 1 = k
          · exact hp₁A ((show x = p₁ from Fin.ext (by
              dsimp [p₁]
              omega)) ▸ hxA)
          · exact hp₂A ((show x = p₂ from Fin.ext (by
              dsimp [p₂]
              omega)) ▸ hxA)
      have hhit2 : ¬ Disjoint A A₂ := by
        intro hd
        apply hhit.2
        rw [disjoint_insert_left]
        refine ⟨zero_notMem_intervalI (by omega) hn0, Finset.disjoint_left.mpr fun x hxA hxI ↦ ?_⟩
        rw [intervalI_def, show k - 1 + 1 = k by omega,
          show k + (k - 1) = 2 * k - 1 by omega, mem_finIcc] at hxI
        by_cases hxk : x.val + 1 = k
        · exact hp₁A ((show x = p₁ from Fin.ext (by
            dsimp [p₁]
            omega)) ▸ hxA)
        · by_cases hxk1 : x.val + 1 = k + 1
          · exact hp₂A ((show x = p₂ from Fin.ext (by
              dsimp [p₂]
              omega)) ▸ hxA)
          · exact Finset.disjoint_left.mp hd hxA (by
              rw [mem_finIcc]
              omega)
      obtain ⟨x, hx⟩ := not_disjoint_iff_nonempty_inter.mp hhit1
      obtain ⟨y, hy⟩ := not_disjoint_iff_nonempty_inter.mp hhit2
      obtain ⟨hxA, hx1⟩ := mem_inter.mp hx
      obtain ⟨hyA, hy2⟩ := mem_inter.mp hy
      have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.mp hdisjA hx1 (h ▸ hy2)
      refine mem_biUnion.mpr ⟨(x, y), mem_product.mpr ⟨hx1, hy2⟩, ?_⟩
      refine mem_image.mpr ⟨(A.erase x).erase y, mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · intro z hz
        obtain ⟨hzy, hzxA⟩ := mem_erase.mp hz
        obtain ⟨hzx, hzA⟩ := mem_erase.mp hzxA
        exact mem_erase.mpr ⟨hzy, mem_erase.mpr ⟨hzx, hAW hzA⟩⟩
      · rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hyA⟩), card_erase_of_mem hxA, hAc]
        omega
      · dsimp only
        rw [insert_erase (mem_erase.mpr ⟨hxy.symm, hyA⟩), insert_erase hxA]
    have hL₃_le : #L₃ ≤ (k - 2) * (k - 2) * (n - 4).choose (k - 3) := by
      calc #L₃
          ≤ #((A₁ ×ˢ A₂).biUnion (fun xy ↦ ((W.erase xy.1).erase xy.2).powersetCard (k - 3)
              |>.image (fun B ↦ insert xy.1 (insert xy.2 B)))) := card_le_card hL₃_sub
        _ ≤ ∑ xy ∈ A₁ ×ˢ A₂, #(((W.erase xy.1).erase xy.2).powersetCard (k - 3)
              |>.image (fun B ↦ insert xy.1 (insert xy.2 B))) := card_biUnion_le
        _ ≤ ∑ _xy ∈ A₁ ×ˢ A₂, (n - 4).choose (k - 3) := by
            refine Finset.sum_le_sum fun xy hxy ↦ ?_
            refine card_image_le.trans ?_
            rw [card_powersetCard]
            have hxW : xy.1 ∈ W := by
              have hx1 := (mem_product.mp hxy).1
              rw [mem_finIcc] at hx1
              refine mem_erase.mpr ⟨fun h ↦ ?_, mem_erase.mpr ⟨fun h ↦ ?_,
                mem_erase.mpr ⟨fun h ↦ ?_, mem_univ _⟩⟩⟩
              · have hv := congrArg Fin.val h
                dsimp [p₂] at hv
                omega
              · have hv := congrArg Fin.val h
                dsimp [p₁] at hv
                omega
              · have hv := congrArg Fin.val h
                dsimp at hv
                omega
            have hle_er := (card_erase_le (s := W.erase xy.1) (a := xy.2)).trans_eq
              (by rw [card_erase_of_mem hxW, hWc] : #(W.erase xy.1) = n - 3 - 1)
            exact Nat.choose_le_choose (k - 3) (by omega)
        _ = #(A₁ ×ˢ A₂) * (n - 4).choose (k - 3) := by rw [sum_const, smul_eq_mul]
        _ = (k - 2) * (k - 2) * (n - 4).choose (k - 3) := by rw [card_product, hA₁c, hA₂c]
    have habs : (n - 3) * (n - 4).choose (k - 3) = (n - 3).choose (k - 2) * (k - 2) := by
      have h := succ_mul_choose (n - 4) (k - 3)
      rwa [show n - 4 + 1 = n - 3 by omega, show k - 3 + 1 = k - 2 by omega] at h
    have hch_ge2 : 2 ≤ (n - 4).choose (k - 3) := by
      suffices hmon : ∀ a b : ℕ, a ≤ b → a + b ≤ n - 4 →
          (n - 4).choose a ≤ (n - 4).choose b by
        have h1 : 2 ≤ n - 4 := by omega
        have h2 := hmon 1 (k - 3) (by omega) (by omega)
        rw [Nat.choose_one_right] at h2
        exact h1.trans h2
      intro a b hab hsum
      induction hd : b - a generalizing a b with
      | zero =>
        rw [show a = b by omega]
      | succ r ih =>
        have hstep : (n - 4).choose a ≤ (n - 4).choose (a + 1) := by
          have hm := Nat.choose_succ_right_eq (n - 4) a
          have hle' : (n - 4).choose a * (a + 1) ≤ (n - 4).choose (a + 1) * (a + 1) := by
            rw [hm]
            exact Nat.mul_le_mul_left _ (by omega)
          exact Nat.le_of_mul_le_mul_right hle' (by omega)
        rcases eq_or_lt_of_le hsum with heq | hlt
        · rw [show a = (n - 4) - b by omega, Nat.choose_symm (by omega)]
        · exact hstep.trans (ih (a + 1) b (by omega) (by omega) (by omega))
    have hmul_lt : (2 + #L₃) * (k - 2) < (n - 3).choose (k - 2) * (k - 2) := by
      have h1 : 2 * (k - 2) ≤ (k - 2) * (n - 4).choose (k - 3) := by
        rw [Nat.mul_comm 2 (k - 2)]
        exact Nat.mul_le_mul_left (k - 2) hch_ge2
      have h2 : #L₃ * (k - 2) ≤ ((k - 2) * (k - 2) * (k - 2)) * (n - 4).choose (k - 3) := by
        calc
          #L₃ * (k - 2) ≤ ((k - 2) * (k - 2) * (n - 4).choose (k - 3)) * (k - 2) :=
            Nat.mul_le_mul_right (k - 2) hL₃_le
          _ = ((k - 2) * (k - 2) * (k - 2)) * (n - 4).choose (k - 3) := by ring
      calc
        (2 + #L₃) * (k - 2) = 2 * (k - 2) + #L₃ * (k - 2) := Nat.add_mul 2 #L₃ (k - 2)
        _ ≤ (k - 2) * (n - 4).choose (k - 3) +
              ((k - 2) * (k - 2) * (k - 2)) * (n - 4).choose (k - 3) := Nat.add_le_add h1 h2
        _ = ((k - 2) + (k - 2) * (k - 2) * (k - 2)) * (n - 4).choose (k - 3) :=
              (Nat.add_mul _ _ _).symm
        _ < (n - 3) * (n - 4).choose (k - 3) :=
              Nat.mul_lt_mul_of_pos_right hk_cube_lt (by omega)
        _ = (n - 3).choose (k - 2) * (k - 2) := habs
    have h3_lt : 2 + #L₃ < (n - 3).choose (k - 2) :=
      lt_of_mul_lt_mul_right hmul_lt (Nat.zero_le (k - 2))
    have hJ_eq : #(familyJ n k (k - 1)) = 2 + #L := by
      rw [← hJ_sum, havJ]
    omega

/-! ### 2. Stability Above and At `#(𝒥_3)` (Corollary 1.5) -/

/-- Corollary 1.5: for `n > 2k ≥ 10` and any `k`-uniform intersecting family `ℱ`
on `Fin n`:
1. if `#(familyJ n k 3) < #ℱ`, then `ℱ` is isomorphic to a subfamily of `ℰ_l` for some
   `l ∈ {0, ..., k - 1, n - k}`;
2. if `#ℱ = #(familyJ n k 3)` and `ℱ` is not isomorphic to a subfamily of any `ℰ_l`, then `ℱ` is
   isomorphic to `𝒥_3` when `n ≥ 2k + 2`, and to `𝒥_i` for some `3 ≤ i ≤ k` when `n = 2k + 1`. -/
theorem cormk_corollary_1_5 {n k : ℕ} (hk : 5 ≤ k) (h2k : 2 * k < n)
    {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting) :
    (#(familyJ n k 3) < #ℱ →
      ∃ l, (l ≤ k - 1 ∨ l = n - k) ∧ IsSubfamilyUpToIso ℱ (familyE n k l)) ∧
    (#ℱ = #(familyJ n k 3) →
      (∀ l, ¬ IsSubfamilyUpToIso ℱ (familyE n k l)) →
      (2 * k + 2 ≤ n → Finset.FamilyIsomorphic ℱ (familyJ n k 3)) ∧
        (n = 2 * k + 1 → ∃ i, 3 ≤ i ∧ i ≤ k ∧ Finset.FamilyIsomorphic ℱ (familyJ n k i))) := by
  have hn0 : 0 < n := by omega
  obtain ⟨𝒢, hIsoFG, hdivG⟩ := exists_iso_diversity_eq_avoid_zero hn0 ℱ
  have hszG : (𝒢 : Set (Finset (Fin n))).Sized k := hIsoFG.sized_iff.mp hsz
  have hintG : (𝒢 : Set (Finset (Fin n))).Intersecting := hIsoFG.intersecting_iff.mp hint
  have hsub_trans : ∀ {l : ℕ}, IsSubfamilyUpToIso 𝒢 (familyE n k l) →
      IsSubfamilyUpToIso ℱ (familyE n k l) := by
    rintro l ⟨𝒢', hIso', hsub'⟩
    exact ⟨𝒢', hIsoFG.trans hIso', hsub'⟩
  set t₀ := k - 2
  have ht₀_3 : k - t₀ + 1 = 3 := by omega
  have ht₀_3k : 3 * k - t₀ = 2 * k + 2 := by omega
  constructor
  · intro hgt
    by_cases hci : #(commonInter n (avoid 𝒢 ⟨0, hn0⟩)) ≤ t₀
    · have hp2 := (thmclass2_part2 (by omega) h2k (t := t₀) (by omega) (by omega)
        hszG hintG hdivG hci).1
      rw [ht₀_3, ← hIsoFG.card_eq] at hp2
      omega
    · obtain ⟨l, hl, hsubG⟩ := exists_familyE_of_commonInter_ge_pred (by omega) h2k
        hszG hintG (by omega)
      exact ⟨l, hl, hsub_trans hsubG⟩
  · intro hEq hnotE
    have hci : #(commonInter n (avoid 𝒢 ⟨0, hn0⟩)) ≤ t₀ := by
      by_contra hgt
      obtain ⟨l, _, hsubG⟩ := exists_familyE_of_commonInter_ge_pred (by omega) h2k
        hszG hintG (by omega)
      exact hnotE l (hsub_trans hsubG)
    have hp2 := thmclass2_part2 (by omega) h2k (t := t₀) (by omega) (by omega)
      hszG hintG hdivG hci
    have hEqG : #𝒢 = #(familyJ n k (k - t₀ + 1)) := by
      rw [ht₀_3, ← hIsoFG.card_eq]
      exact hEq
    refine ⟨fun hn2 ↦ ?_, fun hn1 ↦ ?_⟩
    · have hn_ge : 3 * k - t₀ ≤ n := by omega
      have hIsoG := (hp2.2.1 hk hn_ge).mp hEqG
      rw [ht₀_3] at hIsoG
      exact hIsoFG.trans hIsoG
    · have hn_lt : n < 3 * k - t₀ := by omega
      obtain ⟨i, hilo, hihi, hIsoG⟩ := (hp2.2.2 hk hn_lt).mp hEqG
      rw [ht₀_3] at hilo
      exact ⟨i, hilo, hihi, hIsoFG.trans hIsoG⟩

/-! ### 3. Deductions of Han–Kohayakawa and Kostochka–Mubayi -/

/-- Theorem 1.2 (`\label{thmhk}`, Han and Kohayakawa): for `k ≥ 4`, `n > 2k`, and
any `k`-uniform intersecting family `ℱ` on `Fin n` with `ℱ.diversity ≥ 2`,
`#ℱ ≤ (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) - (n - k - 2).choose (k - 2) + 2`, and
for `k ≥ 5` equality holds if and only if `ℱ` is isomorphic to `𝒥_2`. -/
theorem thmhk_han_kohayakawa {n k : ℕ} (hk : 4 ≤ k) (h2k : 2 * k < n)
    {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hdiv : 2 ≤ ℱ.diversity) :
    #ℱ ≤ (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) - (n - k - 2).choose (k - 2) + 2 ∧
      (5 ≤ k →
        (#ℱ =
          (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) - (n - k - 2).choose (k - 2) + 2 ↔
          Finset.FamilyIsomorphic ℱ (familyJ n k 2))) := by
  have hn0 : 0 < n := by omega
  have h3k_le : 5 ≤ k → 3 * k - (k - 1) ≤ n := fun hk5 ↦ by omega
  set bound :=
    (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) - (n - k - 2).choose (k - 2) + 2
  obtain ⟨𝒢, hIsoFG, hdivG⟩ := exists_iso_diversity_eq_avoid_zero hn0 ℱ
  have hszG : (𝒢 : Set (Finset (Fin n))).Sized k := hIsoFG.sized_iff.mp hsz
  have hintG : (𝒢 : Set (Finset (Fin n))).Intersecting := hIsoFG.intersecting_iff.mp hint
  have havG_ge2 : 2 ≤ #(avoid 𝒢 ⟨0, hn0⟩) := by
    rw [← hdivG, ← familyIsomorphic_diversity_eq hIsoFG]
    exact hdiv
  obtain ⟨A, hA, B, hB, hABne⟩ := one_lt_card.mp (by omega : 1 < #(avoid 𝒢 ⟨0, hn0⟩))
  set t₁ := k - 1
  have ht₁_2 : k - t₁ + 1 = 2 := by omega
  have hci : #(commonInter n (avoid 𝒢 ⟨0, hn0⟩)) ≤ t₁ := by
    have hsub : commonInter n (avoid 𝒢 ⟨0, hn0⟩) ⊆ A ∩ B :=
      subset_inter (commonInter_subset_of_mem hA) (commonInter_subset_of_mem hB)
    have hlt : #(A ∩ B) < k := by
      have hAc : #A = k := hszG (mem_avoid.mp hA).1
      have hBc : #B = k := hszG (mem_avoid.mp hB).1
      by_contra hge
      have hEqA := eq_of_subset_of_card_le (inter_subset_left (s₁ := A) (s₂ := B)) (by omega)
      exact hABne (eq_of_subset_of_card_le (hEqA ▸ inter_subset_right) (by omega))
    have hc := card_le_card hsub
    omega
  have hp2 := thmclass2_part2 hk h2k (t := t₁) (by omega) (by omega) hszG hintG hdivG hci
  have hJ2_eq : #(familyJ n k (k - t₁ + 1)) = bound := by
    rw [ht₁_2, card_familyJ_two (by omega) h2k]
  refine ⟨?_, fun hk5 ↦ ?_⟩
  · rw [hIsoFG.card_eq, ← hJ2_eq]
    exact hp2.1
  · constructor
    · intro hEq
      have hEqG : #𝒢 = #(familyJ n k (k - t₁ + 1)) := by
        rw [← hIsoFG.card_eq, hJ2_eq]
        exact hEq
      have hn_ge : 3 * k - t₁ ≤ n := h3k_le hk5
      have hIsoG := (hp2.2.1 hk5 hn_ge).mp hEqG
      rw [ht₁_2] at hIsoG
      exact hIsoFG.trans hIsoG
    · intro hIso
      rw [hIso.card_eq, card_familyJ_two (by omega) h2k]

/-- Theorem 1.3 (`\label{thmko}`, Kostochka and Mubayi): for every `k ≥ 5`, there exists `n₀`
(specifically `n₀ = 2k + 1` suffices by `cormk_corollary_1_5`) such that for all `n ≥ n₀` and every
`k`-uniform intersecting family `ℱ` on `Fin n` with `#(familyJ n k 3) < #ℱ`, `ℱ` is isomorphic to a
subfamily of `ℰ_l` for some `l ∈ {0, ..., k - 1, n - k}`. -/
theorem thmko_kostochka_mubayi {k : ℕ} (hk : 5 ≤ k) :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ ⦃ℱ : Finset (Finset (Fin n))⦄,
      (ℱ : Set (Finset (Fin n))).Sized k →
      (ℱ : Set (Finset (Fin n))).Intersecting →
      #(familyJ n k 3) < #ℱ →
      ∃ l, (l ≤ k - 1 ∨ l = n - k) ∧ IsSubfamilyUpToIso ℱ (familyE n k l) :=
  ⟨2 * k + 1, fun _ hn _ hsz hint hgt ↦
    (cormk_corollary_1_5 hk (by omega) hsz hint).1 hgt⟩

/-! ### 4. Concrete Non-Vacuity Witnesses (`k = 5`, `n = 11` and `n = 12`) -/

/-- Joint non-vacuity witness for `k = 5`:
1. On `Fin 12` (`n = 12 ≥ 3k - t = 12` for `t = 3`), `ℱ = familyJ 12 5 3` jointly inhabits all
   hypotheses of `thmclass2_part1`, `thmclass2_part2`, and `thmhk_han_kohayakawa` with strict size
   separation `#(familyJ 12 5 4) < #(familyJ 12 5 3)`.
2. On `Fin 11` (`n = 11 = 2k + 1 < 3k - t = 12` for `t = 3`), `familyJ 11 5 4` and `familyJ 11 5 3`
   both inhabit the equality case `#ℱ = #(familyJ 11 5 3)` while not being isomorphic (since the
   pairwise intersection of their `avoid 0` pairs has size `2` vs `3`). -/
theorem nonvacuity_k5_main_theorems :
    ((familyJ 12 5 3 : Set (Finset (Fin 12))).Sized 5 ∧
      (familyJ 12 5 3 : Set (Finset (Fin 12))).Intersecting ∧
      (familyJ 12 5 3).diversity = #(avoid (familyJ 12 5 3) (0 : Fin 12)) ∧
      2 ≤ (familyJ 12 5 3).diversity ∧
      #(commonInter 12 (avoid (familyJ 12 5 3) (0 : Fin 12))) = 3 ∧
      #(familyJ 12 5 4) < #(familyJ 12 5 3)) ∧
    ((familyJ 11 5 4 : Set (Finset (Fin 11))).Sized 5 ∧
      (familyJ 11 5 4 : Set (Finset (Fin 11))).Intersecting ∧
      (familyJ 11 5 4).diversity = #(avoid (familyJ 11 5 4) (0 : Fin 11)) ∧
      #(commonInter 11 (avoid (familyJ 11 5 4) (0 : Fin 11))) = 2 ∧
      #(familyJ 11 5 4) = #(familyJ 11 5 3) ∧
      ¬ Finset.FamilyIsomorphic (familyJ 11 5 4) (familyJ 11 5 3)) := by
  have hz12 : (0 : Fin 12) = ⟨0, by decide⟩ := rfl
  have hz11 : (0 : Fin 11) = ⟨0, by decide⟩ := rfl
  have hd12 : (familyJ 12 5 3).diversity = 2 :=
    diversity_familyJ (by decide) (by decide) (by decide) (by decide)
  have hav12 : #(avoid (familyJ 12 5 3) (0 : Fin 12)) = 2 :=
    card_avoid_familyJ_ge_two (by decide) (by decide) (by decide) (by decide)
  have hci12 : #(commonInter 12 (avoid (familyJ 12 5 3) (0 : Fin 12))) = 3 := by
    have hci_eq : commonInter 12 {intervalI 12 5 1, intervalI 12 5 3} = finIcc 12 4 6 := by
      ext x
      simp only [mem_commonInter, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq,
        intervalI_def, mem_finIcc]
      omega
    rw [hz12, familyJ_def,
      avoid_maxIntersectingWithAvoid (n := 12) (k := 5) (by decide) (fun M hM ↦ by
        rcases mem_insert.mp hM with rfl | hM2
        · exact zero_notMem_intervalI (n := 12) (k := 5) (i := 1) (by decide) (by decide)
        · rw [mem_singleton.mp hM2]
          exact zero_notMem_intervalI (n := 12) (k := 5) (i := 3) (by decide) (by decide)),
      hci_eq, card_finIcc (by decide) (by decide) (by decide)]
  have hd11 : (familyJ 11 5 4).diversity = 2 :=
    diversity_familyJ (by decide) (by decide) (by decide) (by decide)
  have hav11 : #(avoid (familyJ 11 5 4) (0 : Fin 11)) = 2 :=
    card_avoid_familyJ_ge_two (by decide) (by decide) (by decide) (by decide)
  have hci11_4 : #(commonInter 11 (avoid (familyJ 11 5 4) (0 : Fin 11))) = 2 := by
    have hci_eq : commonInter 11 {intervalI 11 5 1, intervalI 11 5 4} = finIcc 11 5 6 := by
      ext x
      simp only [mem_commonInter, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq,
        intervalI_def, mem_finIcc]
      omega
    rw [hz11, familyJ_def,
      avoid_maxIntersectingWithAvoid (n := 11) (k := 5) (by decide) (fun M hM ↦ by
        rcases mem_insert.mp hM with rfl | hM2
        · exact zero_notMem_intervalI (n := 11) (k := 5) (i := 1) (by decide) (by decide)
        · rw [mem_singleton.mp hM2]
          exact zero_notMem_intervalI (n := 11) (k := 5) (i := 4) (by decide) (by decide)),
      hci_eq, card_finIcc (by decide) (by decide) (by decide)]
  have hnot_iso : ¬ Finset.FamilyIsomorphic (familyJ 11 5 4) (familyJ 11 5 3) := by
    intro hIso
    obtain ⟨e, he⟩ := Finset.familyIsomorphic_iff.mp hIso
    have hav_e0 : #(avoid (familyJ 11 5 3) (e (0 : Fin 11))) = 2 := by
      rw [← he, hz11, avoid_map_equiv_at_zero' (n := 11) (by decide) e (familyJ 11 5 4), card_map]
      exact hav11
    have he0 : e (0 : Fin 11) = (0 : Fin 11) := by
      set y : Fin 11 := e (0 : Fin 11)
      by_contra hne0
      have hne0' : y ≠ (0 : Fin 11) := hne0
      set I₁ := intervalI 11 5 1
      set I₃ := intervalI 11 5 3
      have ha_ex : ∃ a ∈ I₁, a ≠ y := by
        have hc : 4 ≤ #(I₁.erase y) := by
          have h1 : #I₁ = 5 := card_intervalI (n := 11) (k := 5) (i := 1) (by decide)
          by_cases hyI : y ∈ I₁
          · rw [card_erase_of_mem hyI, h1]
          · rw [erase_eq_of_notMem hyI, h1]
            omega
        obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < #(I₁.erase y))
        exact ⟨a, (mem_erase.mp ha).2, (mem_erase.mp ha).1⟩
      obtain ⟨a, ha1, hay⟩ := ha_ex
      have hb_ex : ∃ b ∈ I₃ \ {y, a}, True := by
        have hc : 3 ≤ #(I₃ \ {y, a}) := by
          have h1 : #I₃ = 5 := card_intervalI (n := 11) (k := 5) (i := 3) (by decide)
          have h2 := card_sdiff_add_card_inter I₃ {y, a}
          have h3 : #(I₃ ∩ {y, a}) ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
          omega
        obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < #(I₃ \ {y, a}))
        exact ⟨b, hb, trivial⟩
      obtain ⟨b, hb, _⟩ := hb_ex
      obtain ⟨hb3, hbya⟩ := mem_sdiff.mp hb
      have hby : b ≠ y := fun h ↦ hbya (by simp [h])
      have hba : b ≠ a := fun h ↦ hbya (by simp [h])
      have ha0 : a ≠ (0 : Fin 11) :=
        fun h ↦ zero_notMem_intervalI (by decide) (by decide) (h ▸ ha1)
      have hb0 : b ≠ (0 : Fin 11) :=
        fun h ↦ zero_notMem_intervalI (by decide) (by decide) (h ▸ hb3)
      set W : Finset (Fin 11) := Finset.univ \ {(0 : Fin 11), y, a, b}
      have hWc : 7 ≤ #W := by
        have h4 : #({(0 : Fin 11), y, a, b} : Finset (Fin 11)) ≤ 4 := by
          calc #({(0 : Fin 11), y, a, b} : Finset (Fin 11))
              ≤ #({y, a, b} : Finset (Fin 11)) + 1 := card_insert_le _ _
            _ ≤ #({a, b} : Finset (Fin 11)) + 1 + 1 := by linarith [card_insert_le y {a, b}]
            _ ≤ 4 := by linarith [card_le_two (a := a) (b := b)]
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
        omega
      have hinj : #(W.powersetCard 2) ≤ #(avoid (familyJ 11 5 3) y) := by
        refine card_le_card_of_injOn (fun B ↦ insert (0 : Fin 11) (insert a (insert b B)))
          (fun B hB ↦ ?_) (fun B₁ h₁ B₂ h₂ hEq ↦ ?_)
        · obtain ⟨hBW, hBc⟩ := mem_powersetCard.mp (mem_coe.mp hB)
          have hnot : ∀ z ∈ ({(0 : Fin 11), y, a, b} : Finset (Fin 11)), z ∉ B :=
            fun z hz hB' ↦ (mem_sdiff.mp (hBW hB')).2 hz
          have h0B := hnot 0 (by simp)
          have hyB := hnot y (by simp)
          have haB := hnot a (by simp)
          have hbB := hnot b (by simp)
          have h0_not : (0 : Fin 11) ∉ insert a (insert b B) := by
            simp only [mem_insert, not_or]
            exact ⟨ha0.symm, hb0.symm, h0B⟩
          have ha_not : a ∉ insert b B := by
            simp only [mem_insert, not_or]
            exact ⟨hba.symm, haB⟩
          refine mem_coe.mpr (mem_avoid.mpr
            ⟨(mem_familyJ (by decide)).mpr (Or.inr ⟨?_, mem_insert_self _ _, ?_, ?_⟩), ?_⟩)
          · rw [card_insert_of_notMem h0_not, card_insert_of_notMem ha_not,
              card_insert_of_notMem hbB, hBc]
          · exact fun hd ↦ Finset.disjoint_left.mp hd
              (mem_insert_of_mem (mem_insert_self a _)) ha1
          · exact fun hd ↦ Finset.disjoint_left.mp hd
              (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self b _))) hb3
          · simp only [mem_insert, not_or]
            exact ⟨hne0', hay.symm, hby.symm, hyB⟩
        · dsimp only at hEq
          have hnot1 : ∀ z ∈ ({(0 : Fin 11), y, a, b} : Finset (Fin 11)), z ∉ B₁ :=
            fun z hz hB' ↦ (mem_sdiff.mp ((mem_powersetCard.mp (mem_coe.mp h₁)).1 hB')).2 hz
          have hnot2 : ∀ z ∈ ({(0 : Fin 11), y, a, b} : Finset (Fin 11)), z ∉ B₂ :=
            fun z hz hB' ↦ (mem_sdiff.mp ((mem_powersetCard.mp (mem_coe.mp h₂)).1 hB')).2 hz
          have h01 : (0 : Fin 11) ∉ insert a (insert b B₁) := by
            simp only [mem_insert, not_or]
            exact ⟨ha0.symm, hb0.symm, hnot1 0 (by simp)⟩
          have h02 : (0 : Fin 11) ∉ insert a (insert b B₂) := by
            simp only [mem_insert, not_or]
            exact ⟨ha0.symm, hb0.symm, hnot2 0 (by simp)⟩
          have ha1' : a ∉ insert b B₁ := by
            simp only [mem_insert, not_or]
            exact ⟨hba.symm, hnot1 a (by simp)⟩
          have ha2' : a ∉ insert b B₂ := by
            simp only [mem_insert, not_or]
            exact ⟨hba.symm, hnot2 a (by simp)⟩
          have hb1' := hnot1 b (by simp)
          have hb2' := hnot2 b (by simp)
          have h1' := congrArg (fun S ↦ ((S.erase (0 : Fin 11)).erase a).erase b) hEq
          rwa [erase_insert h01, erase_insert h02, erase_insert ha1', erase_insert ha2',
            erase_insert hb1', erase_insert hb2'] at h1'
      rw [card_powersetCard] at hinj
      have hge21 : 21 ≤ (#W).choose 2 := by
        have h7 : 21 = (7 : ℕ).choose 2 := by decide
        rw [h7]
        exact Nat.choose_le_choose 2 hWc
      omega
    have hav_map : (avoid (familyJ 11 5 4) (0 : Fin 11)).map e.finsetCongr.toEmbedding =
        avoid (familyJ 11 5 3) (0 : Fin 11) := by
      have h1 := avoid_map_equiv_at_zero' (n := 11) (by decide) e (familyJ 11 5 4)
      change avoid _ (e (0 : Fin 11)) = (avoid _ (0 : Fin 11)).map _ at h1
      rw [he, he0] at h1
      exact h1.symm
    have hci_eq : #(commonInter 11 (avoid (familyJ 11 5 3) (0 : Fin 11))) =
        #(commonInter 11 (avoid (familyJ 11 5 4) (0 : Fin 11))) := by
      rw [← hav_map, commonInter_map_equiv, card_map]
    have hci11_3 : #(commonInter 11 (avoid (familyJ 11 5 3) (0 : Fin 11))) = 3 := by
      have hci_p : commonInter 11 {intervalI 11 5 1, intervalI 11 5 3} = finIcc 11 4 6 := by
        ext x
        simp only [mem_commonInter, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq,
          intervalI_def, mem_finIcc]
        omega
      rw [hz11, familyJ_def,
        avoid_maxIntersectingWithAvoid (n := 11) (k := 5) (by decide) (fun M hM ↦ by
          rcases mem_insert.mp hM with rfl | hM2
          · exact zero_notMem_intervalI (n := 11) (k := 5) (i := 1) (by decide) (by decide)
          · rw [mem_singleton.mp hM2]
            exact zero_notMem_intervalI (n := 11) (k := 5) (i := 3) (by decide) (by decide)),
        hci_p, card_finIcc (by decide) (by decide) (by decide)]
    omega
  exact ⟨⟨sized_familyJ (by decide) (by decide),
      intersecting_familyJ (by decide) (by decide) (by decide),
      hd12.trans hav12.symm, by omega, hci12,
      card_familyJ_succ_lt (by decide) (by decide) (by decide) (by decide)⟩,
    ⟨sized_familyJ (by decide) (by decide),
      intersecting_familyJ (by decide) (by decide) (by decide),
      hd11.trans hav11.symm, hci11_4,
      card_familyJ_succ_eq (by decide) (by decide) (by decide) (by decide),
      hnot_iso⟩⟩

end

end Papers.arxiv_2412_07974
