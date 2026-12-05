module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengning Zhang, "On the Elementary Proof
   of the Inverse Erd\H{o}s-Heilbronn Problem", arXiv:2408.13755,
   https://arxiv.org/abs/2408.13755. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13755.Defs

import Papers.arxiv_2408_13755.IntSmall
import Mathlib.Tactic.Ring

/-!
# Inverse Erdős–Heilbronn Theorems over `ℤ`

This module proves the general-cardinality (`5 ≤ #A`) and unified inverse Erdős–Heilbronn
classification for critical pairs of nonempty finite subsets `A, B ⊆ ℤ` from Section 4 of
Shengning Zhang's paper (`arXiv:2408.13755`), building on the `2 ≤ #A ≤ 4` cases from
`Papers.arxiv_2408_13755.IntSmall` and `Finset.restrictedAdd` from
`Papers.arxiv_2408_13755.Defs`, proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_13755.isCriticalPair_of_isStandardPair`: sufficiency showing that every
  standard pair in `ℤ` is a critical pair.
- `Papers.arxiv_2408_13755.max_eq_and_erase_isCriticalPair_of_subset`: deletion of the common
  maximum element preserves criticality when `B ⊆ A` and `5 ≤ #A`.
- `Papers.arxiv_2408_13755.isStandardPair_of_isCriticalPair_of_subset`: inductive proof that
  critical pairs `(A, B)` with `B ⊆ A` and `5 ≤ #A` are standard pairs.
- `Papers.arxiv_2408_13755.card_restrictedAdd_ge_of_ssubset`,
  `Papers.arxiv_2408_13755.card_restrictedAdd_ge_of_ne`: improved lower bound
  `(#A : ℤ) + (#B : ℤ) - 2 ≤ (#(A.restrictedAdd B) : ℤ)` for distinct subsets `A ≠ B` of size
  at least `2`.
- `Papers.arxiv_2408_13755.isCriticalPair_iff_isStandardPair_of_five_le_card`: characterization
  of critical pairs `(A, B)` in `ℤ` when `5 ≤ #A`.
- `Papers.arxiv_2408_13755.card_restrictedAdd_int_eq_iff`: unified inverse Erdős–Heilbronn
  theorem over `ℤ` for arbitrary nonempty `A, B ⊆ ℤ`.
- Concrete benchmark theorems (`example_nonAP_four_isCriticalPair`,
  `example_five_ap_isCriticalPair`, `example_five_nonAP_not_isCriticalPair`,
  `example_unequal_five_card_restrictedAdd`, `example_five_ap_erase_max_and_subset`,
  `example_ssubset_five_card_restrictedAdd`).

## Source correspondence

- Section 4, Lemma 3 (`main.tex`, lines 253–293):
  `max_eq_and_erase_isCriticalPair_of_subset`.
- Section 4, Lemma 4 (`main.tex`, lines 295–323):
  `isStandardPair_of_isCriticalPair_of_subset`.
- Section 4, Lemma 5 (`main.tex`, lines 325–330): `card_restrictedAdd_ge_of_ssubset`.
- Section 4, Lemma 6 (`main.tex`, lines 332–339): `card_restrictedAdd_ge_of_ne`.
- Section 4, Theorem 4 (`main.tex`, lines 225–232, 340–341): `isCriticalPair_of_isStandardPair`
  and `isCriticalPair_iff_isStandardPair_of_five_le_card`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2408_13755

/-! ### Case `5 ≤ #A` and the unified inverse theorem in `ℤ` -/

section GeneralCardinality

/-- Sufficiency of standard pairs in `ℤ`: every standard pair is a critical pair. -/
theorem isCriticalPair_of_isStandardPair {A B : Finset ℤ} (hstd : IsStandardPair A B) :
    IsCriticalPair A B := by
  obtain ⟨hstdA, rfl⟩ := isStandardPair_iff.mp hstd
  obtain ⟨hcard, τ, d, hd, hA_eq⟩ := isStandardSet_int_iff_pos_step.mp hstdA
  let m : ℕ := #A
  have hm : 2 ≤ m := hcard
  have hsum :
      A.restrictedAdd A =
        (Finset.Icc 1 (2 * m - 3)).image (fun k : ℕ ↦ 2 * τ + (k : ℤ) * d) := by
    ext x; simp only [Finset.mem_restrictedAdd, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨a, ha, b, hb, hne, rfl⟩
      rw [hA_eq] at ha hb
      rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hi hj
      have hij : i ≠ j := fun h ↦ hne (by rw [h])
      refine ⟨i + j, ⟨by omega, by omega⟩, ?_⟩; push_cast; ring
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      by_cases hkm : k ≤ m - 1
      · refine ⟨τ + (0 : ℕ) * d, ?_, τ + (k : ℤ) * d, ?_, ?_, by ring⟩
        · rw [hA_eq]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
        · rw [hA_eq]; exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
        · simp only [Nat.cast_zero, zero_mul, add_zero]; intro h
          have hk0 : (k : ℤ) * d = 0 := by omega
          rcases mul_eq_zero.mp hk0 with hk_zero | hd_zero <;> omega
      · refine ⟨τ + ((m - 1 : ℕ) : ℤ) * d, ?_, τ + ((k - (m - 1) : ℕ) : ℤ) * d, ?_, ?_, ?_⟩
        · rw [hA_eq]; exact Finset.mem_image.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), rfl⟩
        · rw [hA_eq]
          exact Finset.mem_image.mpr ⟨k - (m - 1), Finset.mem_range.mpr (by omega), rfl⟩
        · intro h
          have hmul : ((m - 1 : ℕ) : ℤ) * d = ((k - (m - 1) : ℕ) : ℤ) * d := by omega
          have hcast := Nat.cast_injective (mul_right_cancel₀ (ne_of_gt hd) hmul)
          omega
        · have hadd : ((m - 1 : ℕ) : ℤ) + ((k - (m - 1) : ℕ) : ℤ) = (k : ℤ) := by omega
          calc
            τ + ((m - 1 : ℕ) : ℤ) * d + (τ + ((k - (m - 1) : ℕ) : ℤ) * d)
                = 2 * τ + (((m - 1 : ℕ) : ℤ) + ((k - (m - 1) : ℕ) : ℤ)) * d := by ring
            _ = 2 * τ + (k : ℤ) * d := by rw [hadd]
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * τ + (k : ℤ) * d) := fun k₁ k₂ h ↦ by
    dsimp only at h
    have hmul : (k₁ : ℤ) * d = (k₂ : ℤ) * d := by omega
    exact Nat.cast_injective (mul_right_cancel₀ (ne_of_gt hd) hmul)
  have hcard_sum : #(A.restrictedAdd A) = 2 * m - 3 := by
    rw [hsum, Finset.card_image_of_injective _ hinj, Nat.card_Icc]; omega
  rw [isCriticalPair_iff]
  refine ⟨hcard, hcard, ?_⟩
  rw [hcard_sum]; change ((2 * m - 3 : ℕ) : ℤ) = (m : ℤ) + (m : ℤ) - 3; omega

/-- Deleting the common maximum element from a nested critical pair `(A, B)` (`B ⊆ A`, `5 ≤ #A`)
preserves criticality. -/
theorem max_eq_and_erase_isCriticalPair_of_subset {A B : Finset ℤ}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hcrit : IsCriticalPair A B) (hA : 5 ≤ #A) (hBA : B ⊆ A) :
    A.max' hA_ne = B.max' hB_ne ∧
      IsCriticalPair (A.erase (A.max' hA_ne)) (B.erase (B.max' hB_ne)) := by
  have hB5 : 5 ≤ #B := by
    have hB2 : 2 ≤ #B := hcrit.two_le_card_right
    by_contra! hlt
    have hBA_eq : B = A := by
      by_cases h2 : #B = 2
      · exact (isCriticalPair_iff_eq_of_card_eq_two h2).mp hcrit.symm
      · by_cases h3 : #B = 3
        · exact (isCriticalPair_iff_eq_of_card_eq_three h3).mp hcrit.symm
        · exact ((isCriticalPair_iff_of_card_eq_four (by omega)).mp hcrit.symm).1
    rw [hBA_eq] at hlt; omega
  let a_m : ℤ := A.max' hA_ne
  let b_n : ℤ := B.max' hB_ne
  have ha_memB : a_m ∈ B := (critical_pair_cover_max_min hA_ne hB_ne hcrit).2.1
  have hmax_eq : a_m = b_n :=
    le_antisymm (B.le_max' a_m ha_memB) (A.le_max' b_n (hBA (B.max'_mem hB_ne)))
  refine ⟨hmax_eq, ?_⟩
  let X := A.erase a_m; let Y := B.erase b_n
  have hYX : Y ⊆ X := fun y hy ↦ by
    rcases Finset.mem_erase.mp hy with ⟨hy_ne, hyB⟩
    exact Finset.mem_erase.mpr ⟨hmax_eq ▸ hy_ne, hBA hyB⟩
  have hX_card : #X = #A - 1 := Finset.card_erase_of_mem (A.max'_mem hA_ne)
  have hY_card : #Y = #B - 1 := Finset.card_erase_of_mem (B.max'_mem hB_ne)
  have hX_ne : X.Nonempty := Finset.card_pos.mp (by omega)
  have hY_ne : Y.Nonempty := Finset.card_pos.mp (by omega)
  let a_m1 := X.max' hX_ne; let X' := X.erase a_m1
  have hX'_card : #X' = #X - 1 := Finset.card_erase_of_mem (X.max'_mem hX_ne)
  have hX'_ne : X'.Nonempty := Finset.card_pos.mp (by omega)
  let a_m2 := X'.max' hX'_ne
  have ha_m1_lt : a_m1 < a_m := lt_of_le_of_ne
    (A.le_max' a_m1 (Finset.erase_subset _ _ (X.max'_mem hX_ne)))
    (Finset.mem_erase.mp (X.max'_mem hX_ne)).1
  have ha_m2_lt : a_m2 < a_m1 := lt_of_le_of_ne
    (X.le_max' a_m2 (Finset.erase_subset _ _ (X'.max'_mem hX'_ne)))
    (Finset.mem_erase.mp (X'.max'_mem hX'_ne)).1
  let U := X.restrictedAdd Y; let V := Finset.restrictedAdd {a_m} A
  have hUV_eq : U ∪ V = A.restrictedAdd B := by
    ext z; simp only [Finset.mem_union, U, V, Finset.mem_restrictedAdd, Finset.mem_singleton]
    constructor
    · rintro (⟨x, hx, y, hy, hne, rfl⟩ | ⟨u, rfl, a, ha, hne, rfl⟩)
      · exact ⟨x, (Finset.mem_erase.mp hx).2, y, (Finset.mem_erase.mp hy).2, hne, rfl⟩
      · exact ⟨a, ha, b_n, B.max'_mem hB_ne, by omega, by omega⟩
    · rintro ⟨a, haA, b, hbB, hne, rfl⟩
      by_cases ha_eq : a = a_m
      · exact Or.inr ⟨a_m, rfl, b, hBA hbB, by omega, by omega⟩
      · by_cases hb_eq : b = b_n
        · exact Or.inr ⟨a_m, rfl, a, haA, by omega, by omega⟩
        · exact Or.inl ⟨a, Finset.mem_erase.mpr ⟨ha_eq, haA⟩,
            b, Finset.mem_erase.mpr ⟨hb_eq, hbB⟩, hne, rfl⟩
  have hU_le : ∀ z ∈ U, z ≤ a_m2 + a_m1 := fun z hz ↦ by
    rcases Finset.mem_restrictedAdd.mp hz with ⟨x, hx, y, hy, hne, rfl⟩
    have hyX : y ∈ X := hYX hy
    by_cases hx1 : x = a_m1
    · have := X'.le_max' y (Finset.mem_erase.mpr ⟨by omega, hyX⟩); omega
    · have := X'.le_max' x (Finset.mem_erase.mpr ⟨hx1, hx⟩); have := X.le_max' y hyX; omega
  have hnot1 : a_m + a_m1 ∉ U := fun hm ↦ by have := hU_le _ hm; omega
  have hnot2 : a_m + a_m2 ∉ U := fun hm ↦ by have := hU_le _ hm; omega
  have hmem1 : a_m + a_m1 ∈ V := Finset.mem_restrictedAdd.mpr
    ⟨a_m, Finset.mem_singleton_self _, a_m1, Finset.erase_subset _ _ (X.max'_mem hX_ne),
      by omega, rfl⟩
  have hmem2 : a_m + a_m2 ∈ V := Finset.mem_restrictedAdd.mpr
    ⟨a_m, Finset.mem_singleton_self _, a_m2,
      Finset.erase_subset _ _ (Finset.erase_subset _ _ (X'.max'_mem hX'_ne)), by omega, rfl⟩
  have hUV_inter_sub : U ∩ V ⊆ (V.erase (a_m + a_m1)).erase (a_m + a_m2) := fun z hz ↦ by
    rcases Finset.mem_inter.mp hz with ⟨hzU, hzV⟩
    exact Finset.mem_erase.mpr ⟨fun h ↦ hnot2 (h ▸ hzU),
      Finset.mem_erase.mpr ⟨fun h ↦ hnot1 (h ▸ hzU), hzV⟩⟩
  have hV_card : #V = #A - 1 := card_restrictedAdd_singleton_left_of_mem (A.max'_mem hA_ne)
  have hUV_inter_le : #(U ∩ V) ≤ #A - 3 := by
    have hle := Finset.card_le_card hUV_inter_sub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by omega, hmem2⟩),
      Finset.card_erase_of_mem hmem1, hV_card] at hle; exact hle
  have hUV_id := Finset.card_union_add_card_inter U V
  rw [hUV_eq, hV_card] at hUV_id
  have hU_ge : (#X : ℤ) + (#Y : ℤ) - 3 ≤ (#U : ℤ) :=
    card_restrictedAdd_ge_of_nonempty hX_ne hY_ne
  have hcrit_card := hcrit.card_restrictedAdd_eq
  rw [isCriticalPair_iff]; change 2 ≤ #X ∧ 2 ≤ #Y ∧ (#U : ℤ) = (#X : ℤ) + (#Y : ℤ) - 3; omega

private lemma inter_erase_max_singleton_ge {A : Finset ℤ} (hA_ne : A.Nonempty) (hA5 : 5 ≤ #A)
    (hcrit : IsCriticalPair A A)
    (hcrit' : IsCriticalPair (A.erase (A.max' hA_ne)) (A.erase (A.max' hA_ne))) :
    #A - 3 ≤ #((A.erase (A.max' hA_ne)).restrictedAdd (A.erase (A.max' hA_ne)) ∩
      Finset.restrictedAdd {A.max' hA_ne} A) := by
  let a_m := A.max' hA_ne
  let X := A.erase a_m
  let U := X.restrictedAdd X
  let V := Finset.restrictedAdd {a_m} A
  have hX_card : #X = #A - 1 := Finset.card_erase_of_mem (A.max'_mem hA_ne)
  have hU_card : #U = 2 * #A - 5 := by
    have h := hcrit'.card_restrictedAdd_eq
    change (#U : ℤ) = (#X : ℤ) + (#X : ℤ) - 3 at h; omega
  have hV_card : #V = #A - 1 := card_restrictedAdd_singleton_left_of_mem (A.max'_mem hA_ne)
  have hUV_sub : U ∪ V ⊆ A.restrictedAdd A :=
    Finset.union_subset (Finset.restrictedAdd_mono (Finset.erase_subset _ _)
      (Finset.erase_subset _ _)) (Finset.restrictedAdd_mono
      (Finset.singleton_subset_iff.mpr (A.max'_mem hA_ne)) Finset.Subset.rfl)
  have hAA_card : #(A.restrictedAdd A) = 2 * #A - 3 := by
    have h := hcrit.card_restrictedAdd_eq; omega
  have h1 := Finset.card_le_card hUV_sub
  have h2 := Finset.card_union_add_card_inter U V
  change #A - 3 ≤ #(U ∩ V); omega

private lemma isStandardPair_of_isCriticalPair_of_card_eq_five {A B : Finset ℤ}
    (hA5 : #A = 5) (hcrit : IsCriticalPair A B) (hBA : B ⊆ A) : IsStandardPair A B := by
  have hA_ne := hcrit.nonempty_left; have hB_ne := hcrit.nonempty_right
  let a₅ := A.max' hA_ne
  obtain ⟨hmax_eq, hcrit'⟩ :=
    max_eq_and_erase_isCriticalPair_of_subset hA_ne hB_ne hcrit (by omega) hBA
  let X := A.erase a₅
  have hX_card : #X = 4 := by
    change #(A.erase (A.max' hA_ne)) = 4; rw [Finset.card_erase_of_mem (A.max'_mem hA_ne), hA5]
  obtain ⟨hXY, hX_form⟩ := (isCriticalPair_iff_of_card_eq_four hX_card).mp hcrit'
  have hXY' : X = B.erase (B.max' hB_ne) := hXY
  have hAB : A = B := by
    calc A = insert a₅ X := (Finset.insert_erase (A.max'_mem hA_ne)).symm
      _ = insert (B.max' hB_ne) (B.erase (B.max' hB_ne)) := by
        rw [hXY', show a₅ = B.max' hB_ne from hmax_eq]
      _ = B := Finset.insert_erase (B.max'_mem hB_ne)
  subst hAB; rw [← hmax_eq] at hcrit'
  obtain ⟨a₁, a₂, a₃, a₄, h12, h23, h34, hX_eq⟩ := eq_quad_sorted_of_card_eq_four hX_card
  have ha₄_lt : a₄ < a₅ := by
    have hmem : a₄ ∈ X := hX_eq.symm ▸ by simp
    exact lt_of_le_of_ne
      (A.le_max' a₄ (Finset.erase_subset _ _ hmem)) (Finset.mem_erase.mp hmem).1
  have hbal : a₁ + a₄ = a₂ + a₃ :=
    sorted_quad_add_eq_of_four_term_form h12 h23 h34 (hX_eq ▸ hX_form)
  let U := X.restrictedAdd X; let V := Finset.restrictedAdd {a₅} A
  have hUV_inter_ge : 2 ≤ #(U ∩ V) := by
    have h := inter_erase_max_singleton_ge hA_ne (by omega) hcrit hcrit'
    change #A - 3 ≤ #(U ∩ V) at h; omega
  have hU_sub5 : U ⊆ {a₁ + a₂, a₁ + a₃, a₁ + a₄, a₂ + a₄, a₃ + a₄} := fun z hz ↦ by
    rcases Finset.mem_restrictedAdd.mp hz with ⟨u, hu, v, hv, hne, rfl⟩
    rw [hX_eq] at hu hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | omega
  have hU_le : ∀ z ∈ U, z ≤ a₃ + a₄ := fun z hz ↦ by
    rcases (by simpa using hU_sub5 hz :
      z = a₁ + a₂ ∨ z = a₁ + a₃ ∨ z = a₁ + a₄ ∨ z = a₂ + a₄ ∨ z = a₃ + a₄) with
      rfl | rfl | rfl | rfl | rfl <;> omega
  have hUV_inter_sub : U ∩ V ⊆ {a₅ + a₁, a₅ + a₂} := fun z hz ↦ by
    rcases Finset.mem_inter.mp hz with ⟨hzU, hzV⟩
    rcases Finset.mem_restrictedAdd.mp hzV with ⟨u, hu, a, ha, hne, rfl⟩
    rw [Finset.mem_singleton] at hu; subst hu
    have haX : a ∈ X := Finset.mem_erase.mpr ⟨hne.symm, ha⟩
    rw [hX_eq] at haX; have hz_le := hU_le _ hzU
    rcases (by simpa using haX : a = a₁ ∨ a = a₂ ∨ a = a₃ ∨ a = a₄) with
      rfl | rfl | rfl | rfl <;>
      first | exact Finset.mem_insert_self _ _ |
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _) | omega
  have hUV_inter_eq : U ∩ V = {a₅ + a₁, a₅ + a₂} := Finset.eq_of_subset_of_card_le hUV_inter_sub
    (by have := Finset.card_le_two (a := a₅ + a₁) (b := a₅ + a₂); omega)
  have h51_in := hU_sub5 (Finset.mem_inter.mp (by rw [hUV_inter_eq]; simp : a₅ + a₁ ∈ U ∩ V)).1
  have h52_in := hU_sub5 (Finset.mem_inter.mp (by rw [hUV_inter_eq]; simp : a₅ + a₂ ∈ U ∩ V)).1
  simp only [Finset.mem_insert, Finset.mem_singleton] at h51_in h52_in
  have hap : a₅ + a₁ = a₂ + a₄ ∧ a₅ + a₂ = a₃ + a₄ := by
    rcases h51_in with h1 | h1 | h1 | h1 | h1 <;>
      rcases h52_in with h2 | h2 | h2 | h2 | h2 <;> omega
  let d : ℤ := a₂ - a₁; have hd : 0 < d := by omega
  have hA_img : A = (Finset.range #A).image (fun i : ℕ ↦ a₁ + (i : ℤ) * d) := by
    have hA_list : A = {a₅, a₁, a₂, a₃, a₄} := by
      rw [← Finset.insert_erase (A.max'_mem hA_ne)]; change insert a₅ X = _; rw [hX_eq]
    have hrange5 : Finset.range 5 = {0, 1, 2, 3, 4} := by decide
    rw [hA5, hA_list, hrange5]
    simp only [Finset.image_insert, Finset.image_singleton, Nat.cast_ofNat, Nat.cast_zero,
      Nat.cast_one, zero_mul, one_mul, add_zero]
    rw [show a₁ + d = a₂ by omega, show a₁ + 2 * d = a₃ by omega,
      show a₁ + 3 * d = a₄ by omega, show a₁ + 4 * d = a₅ by omega]
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
  rw [isStandardPair_iff]
  exact ⟨isStandardSet_int_iff_pos_step.mpr ⟨by omega, a₁, d, hd, hA_img⟩, rfl⟩

private lemma isStandardPair_of_isCriticalPair_of_subset_of_card_eq :
    ∀ {m : ℕ}, 5 ≤ m → ∀ {A B : Finset ℤ}, #A = m → IsCriticalPair A B → B ⊆ A →
      IsStandardPair A B := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    exact fun hA5 hcrit hBA ↦ isStandardPair_of_isCriticalPair_of_card_eq_five hA5 hcrit hBA
  | succ m hm ih =>
    intro A B hA_succ hcrit hBA
    have hA_ne := hcrit.nonempty_left; have hB_ne := hcrit.nonempty_right
    let a_m := A.max' hA_ne
    obtain ⟨hmax_eq, hcrit'⟩ :=
      max_eq_and_erase_isCriticalPair_of_subset hA_ne hB_ne hcrit (by omega) hBA
    let X := A.erase a_m
    have hX_card : #X = m := by
      change #(A.erase (A.max' hA_ne)) = m
      rw [Finset.card_erase_of_mem (A.max'_mem hA_ne), hA_succ]; omega
    have hYX : B.erase (B.max' hB_ne) ⊆ X := fun y hy ↦ by
      rcases Finset.mem_erase.mp hy with ⟨hy_ne, hyB⟩
      exact Finset.mem_erase.mpr ⟨by change y ≠ A.max' hA_ne; rw [hmax_eq]; exact hy_ne, hBA hyB⟩
    obtain ⟨hstdX, hXY⟩ := isStandardPair_iff.mp (ih hX_card hcrit' hYX)
    have hXY' : X = B.erase (B.max' hB_ne) := hXY
    have hAB : A = B := by
      calc A = insert a_m X := (Finset.insert_erase (A.max'_mem hA_ne)).symm
        _ = insert (B.max' hB_ne) (B.erase (B.max' hB_ne)) := by
          rw [hXY', show a_m = B.max' hB_ne from hmax_eq]
        _ = B := Finset.insert_erase (B.max'_mem hB_ne)
    subst hAB; rw [← hmax_eq] at hcrit'
    obtain ⟨_, τ, d, hd, hX_eq⟩ := isStandardSet_int_iff_pos_step.mp hstdX
    rw [hX_card] at hX_eq
    have ha_m_gt : τ + ((m - 1 : ℕ) : ℤ) * d < a_m := by
      have hmem : τ + ((m - 1 : ℕ) : ℤ) * d ∈ X := by
        rw [hX_eq]; exact Finset.mem_image.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), rfl⟩
      exact lt_of_le_of_ne
        (A.le_max' _ (Finset.erase_subset _ _ hmem)) (Finset.mem_erase.mp hmem).1
    let U := X.restrictedAdd X; let V := Finset.restrictedAdd {a_m} A
    have hUV_inter_ge : m - 2 ≤ #(U ∩ V) := by
      have h := inter_erase_max_singleton_ge hA_ne (by omega) hcrit hcrit'
      change #A - 3 ≤ #(U ∩ V) at h; omega
    have hring : ∀ i j : ℕ,
        (τ + (i : ℤ) * d) + (τ + (j : ℤ) * d) = 2 * τ + ((i : ℤ) + (j : ℤ)) * d :=
      fun i j ↦ by ring
    have hU_le : ∀ z ∈ U, z ≤ 2 * τ + ((2 * m - 3 : ℕ) : ℤ) * d := fun z hz ↦ by
      rcases Finset.mem_restrictedAdd.mp hz with ⟨u, hu, v, hv, hne, rfl⟩
      rw [hX_eq] at hu hv
      rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hi hj; have hij : i ≠ j := fun h ↦ hne (by rw [h])
      have hmul_le := mul_le_mul_of_nonneg_right
        (show ((i : ℤ) + (j : ℤ)) ≤ ((2 * m - 3 : ℕ) : ℤ) by omega) (le_of_lt hd)
      have := hring i j; omega
    let W := (Finset.range (m - 2)).image (fun i : ℕ ↦ a_m + (τ + (i : ℤ) * d))
    have hUV_inter_sub : U ∩ V ⊆ W := fun z hz ↦ by
      rcases Finset.mem_inter.mp hz with ⟨hzU, hzV⟩
      rcases Finset.mem_restrictedAdd.mp hzV with ⟨u, hu, a, ha, hne, rfl⟩
      rw [Finset.mem_singleton] at hu; subst hu
      have haX : a ∈ X := Finset.mem_erase.mpr ⟨hne.symm, ha⟩; rw [hX_eq] at haX
      rcases Finset.mem_image.mp haX with ⟨i, hi, rfl⟩; rw [Finset.mem_range] at hi
      have hz_le := hU_le _ hzU
      have hi_lt : i < m - 2 := by
        by_contra! hi_ge
        have hmul_le := mul_le_mul_of_nonneg_right
          (show ((m - 2 : ℕ) : ℤ) ≤ (i : ℤ) by omega) (le_of_lt hd)
        have hm_eq : ((m - 1 : ℕ) : ℤ) + ((m - 2 : ℕ) : ℤ) = ((2 * m - 3 : ℕ) : ℤ) := by omega
        have hsum_ring := hring (m - 1) (m - 2); rw [hm_eq] at hsum_ring; omega
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi_lt, rfl⟩
    have hW_card : #W ≤ m - 2 := (Finset.card_image_le).trans_eq (Finset.card_range _)
    have hUV_inter_eq : U ∩ V = W := Finset.eq_of_subset_of_card_le hUV_inter_sub (by omega)
    have hmem_m3 : a_m + (τ + ((m - 3 : ℕ) : ℤ) * d) ∈ U := by
      have hmemW : a_m + (τ + ((m - 3 : ℕ) : ℤ) * d) ∈ W :=
        Finset.mem_image.mpr ⟨m - 3, Finset.mem_range.mpr (by omega), rfl⟩
      rw [← hUV_inter_eq] at hmemW; exact (Finset.mem_inter.mp hmemW).1
    rcases Finset.mem_restrictedAdd.mp hmem_m3 with ⟨u, hu, v, hv, hne, heq⟩
    rw [hX_eq] at hu hv
    rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hi hj; have hij : i ≠ j := fun h ↦ hne (by rw [h])
    have hij_le : i + j ≤ 2 * m - 3 := by omega
    have hij_ge : 2 * m - 3 ≤ i + j := by
      by_contra! hij_lt
      have hmul_le := mul_le_mul_of_nonneg_right
        (show (i : ℤ) + (j : ℤ) ≤ ((2 * m - 4 : ℕ) : ℤ) by omega) (le_of_lt hd)
      have hm_eq : ((m - 1 : ℕ) : ℤ) + ((m - 3 : ℕ) : ℤ) = ((2 * m - 4 : ℕ) : ℤ) := by omega
      have h1 := hring (m - 1) (m - 3); rw [hm_eq] at h1; have h2 := hring i j; omega
    have hij_eq : i + j = 2 * m - 3 := le_antisymm hij_le hij_ge
    have ha_m_eq : a_m = τ + (m : ℤ) * d := by
      have hm_sub : ((i : ℤ) + (j : ℤ)) - ((m - 3 : ℕ) : ℤ) = (m : ℤ) := by omega
      have h1 := hring i j
      have h2 : ((i : ℤ) + (j : ℤ)) * d - ((m - 3 : ℕ) : ℤ) * d = (m : ℤ) * d := by
        rw [← sub_mul, hm_sub]
      omega
    have hA_img : A = (Finset.range #A).image (fun i : ℕ ↦ τ + (i : ℤ) * d) := by
      rw [hA_succ, ← Finset.insert_erase (A.max'_mem hA_ne)]
      change insert a_m X = _; rw [hX_eq, ha_m_eq, Finset.range_add_one, Finset.image_insert]
    rw [isStandardPair_iff]
    exact ⟨isStandardSet_int_iff_pos_step.mpr ⟨by omega, τ, d, hd, hA_img⟩, rfl⟩

/-- Inductive characterization for nested critical pairs `(A, B)` with `B ⊆ A` and `5 ≤ #A`:
`(A, B)` must be a standard pair. -/
theorem isStandardPair_of_isCriticalPair_of_subset {A B : Finset ℤ}
    (hcrit : IsCriticalPair A B) (hA : 5 ≤ #A) (hBA : B ⊆ A) : IsStandardPair A B :=
  isStandardPair_of_isCriticalPair_of_subset_of_card_eq hA rfl hcrit hBA

/-- Improved lower bound for a proper subset `B ⊂ A` (`2 ≤ #B`) in `ℤ`:
`(#A : ℤ) + (#B : ℤ) - 2 ≤ (#(A.restrictedAdd B) : ℤ)`. -/
theorem card_restrictedAdd_ge_of_ssubset {A B : Finset ℤ} (hB : 2 ≤ #B) (hBA : B ⊂ A) :
    (#A : ℤ) + (#B : ℤ) - 2 ≤ (#(A.restrictedAdd B) : ℤ) := by
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hlt_card : #B < #A := Finset.card_lt_card hBA
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hbound := card_restrictedAdd_ge_of_nonempty hA_ne hB_ne
  by_contra! hlt
  have hcrit : IsCriticalPair A B :=
    (isCriticalPair_iff_card_eq_of_nonempty hA_ne hB_ne).mpr (by omega)
  have heq : A = B := by
    by_cases hA3 : #A = 3
    · exact (isCriticalPair_iff_eq_of_card_eq_three hA3).mp hcrit
    · by_cases hA4 : #A = 4
      · exact ((isCriticalPair_iff_of_card_eq_four hA4).mp hcrit).1
      · have hA5 : 5 ≤ #A := by omega
        exact (isStandardPair_iff.mp
          (isStandardPair_of_isCriticalPair_of_subset hcrit hA5 hBA.subset)).2
  exact hBA.ne heq.symm

/-- Improved lower bound for distinct subsets `A ≠ B` (`2 ≤ #A`, `2 ≤ #B`) in `ℤ`:
`(#A : ℤ) + (#B : ℤ) - 2 ≤ (#(A.restrictedAdd B) : ℤ)`. -/
theorem card_restrictedAdd_ge_of_ne {A B : Finset ℤ} (hA : 2 ≤ #A) (hB : 2 ≤ #B)
    (hne : A ≠ B) : (#A : ℤ) + (#B : ℤ) - 2 ≤ (#(A.restrictedAdd B) : ℤ) := by
  have hA_ne : A.Nonempty := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) hA)
  have hB_ne : B.Nonempty := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) hB)
  by_cases h0 : #(A ∩ B) = 0
  · have hdisj : Disjoint A B :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
    rw [restrictedAdd_eq_add_of_disjoint hdisj]
    have hadd := card_add_ge_of_nonempty hA_ne hB_ne
    omega
  · by_cases h1 : #(A ∩ B) = 1
    · have hBA_card : #(B \ A) = #B - 1 := by
        have h := Finset.card_sdiff_add_card_inter B A
        rw [Finset.inter_comm] at h; omega
      have hBA_ne : (B \ A).Nonempty := Finset.card_pos.mp (by omega)
      have hdisj : Disjoint A (B \ A) :=
        Finset.disjoint_left.mpr fun _ hx hmem ↦ (Finset.mem_sdiff.mp hmem).2 hx
      have hmono : #(A.restrictedAdd (B \ A)) ≤ #(A.restrictedAdd B) :=
        Finset.card_le_card (Finset.restrictedAdd_mono Finset.Subset.rfl Finset.sdiff_subset)
      rw [restrictedAdd_eq_add_of_disjoint hdisj] at hmono
      have hadd := card_add_ge_of_nonempty hA_ne hBA_ne
      omega
    · have h2 : 2 ≤ #(A ∩ B) := by omega
      have hssub : A ∩ B ⊂ A ∪ B := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.inter_subset_left.trans Finset.subset_union_left, fun heq ↦ hne ?_⟩
        apply Finset.Subset.antisymm
        · exact Finset.subset_union_left.trans (heq.symm.subset.trans Finset.inter_subset_right)
        · exact Finset.subset_union_right.trans (heq.symm.subset.trans Finset.inter_subset_left)
      have hbound := card_restrictedAdd_ge_of_ssubset h2 hssub
      have hcard_id := Finset.card_union_add_card_inter A B
      have hsub : (A ∪ B).restrictedAdd (A ∩ B) ⊆ A.restrictedAdd B := fun z hz ↦ by
        rcases Finset.mem_restrictedAdd.mp hz with ⟨x, hx, y, hy, hxy, rfl⟩
        rcases Finset.mem_inter.mp hy with ⟨hyA, hyB⟩
        rcases Finset.mem_union.mp hx with hxA | hxB
        · exact Finset.mem_restrictedAdd.mpr ⟨x, hxA, y, hyB, hxy, rfl⟩
        · exact Finset.mem_restrictedAdd.mpr ⟨y, hyA, x, hxB, hxy.symm, add_comm y x⟩
      have hmono := Finset.card_le_card hsub
      omega

/-- Critical-pair characterization in `ℤ` when `5 ≤ #A`: `(A, B)` is critical if and only if
`(A, B)` is a standard pair. -/
theorem isCriticalPair_iff_isStandardPair_of_five_le_card {A B : Finset ℤ} (hA : 5 ≤ #A) :
    IsCriticalPair A B ↔ IsStandardPair A B := by
  refine ⟨fun hcrit ↦ ?_, isCriticalPair_of_isStandardPair⟩
  have hAB : A = B := by
    by_contra hne
    have hbound := card_restrictedAdd_ge_of_ne (by omega) hcrit.two_le_card_right hne
    have hcard := hcrit.card_restrictedAdd_eq
    omega
  exact isStandardPair_of_isCriticalPair_of_subset hcrit hA (by rw [hAB])

/-- Unified inverse Erdős–Heilbronn theorem in `ℤ`: for nonempty `A, B ⊆ ℤ`,
`#(A.restrictedAdd B) = #A + #B - 3` if and only if `A = B` and `A` has size `2` or `3`,
size `4` of the form `{a, a + d, c, c + d}`, or size `≥ 5` and is an arithmetic progression. -/
theorem card_restrictedAdd_int_eq_iff {A B : Finset ℤ} (hA : A.Nonempty) (hB : B.Nonempty) :
    (#(A.restrictedAdd B) : ℤ) = (#A : ℤ) + (#B : ℤ) - 3 ↔
      A = B ∧ ((#A = 2 ∨ #A = 3) ∨ (#A = 4 ∧ ∃ a c d : ℤ, A = {a, a + d, c, c + d}) ∨
        (5 ≤ #A ∧ IsStandardSet A)) := by
  constructor
  · intro hcard
    have hcrit : IsCriticalPair A B :=
      (isCriticalPair_iff_card_eq_of_nonempty hA hB).mpr hcard
    have hA2 : 2 ≤ #A := hcrit.two_le_card_left
    by_cases h2 : #A = 2
    · exact ⟨(isCriticalPair_iff_eq_of_card_eq_two h2).mp hcrit, Or.inl (Or.inl h2)⟩
    · by_cases h3 : #A = 3
      · exact ⟨(isCriticalPair_iff_eq_of_card_eq_three h3).mp hcrit, Or.inl (Or.inr h3)⟩
      · by_cases h4 : #A = 4
        · obtain ⟨hAB, hform⟩ := (isCriticalPair_iff_of_card_eq_four h4).mp hcrit
          exact ⟨hAB, Or.inr (Or.inl ⟨h4, exists_four_term_form_comm_iff.mp hform⟩)⟩
        · have h5 : 5 ≤ #A := by omega
          obtain ⟨hstd, hAB⟩ := isStandardPair_iff.mp
            ((isCriticalPair_iff_isStandardPair_of_five_le_card h5).mp hcrit)
          exact ⟨hAB, Or.inr (Or.inr ⟨h5, hstd⟩)⟩
  · rintro ⟨rfl, (h2 | h3) | ⟨h4, hform⟩ | ⟨h5, hstd⟩⟩
    · exact ((isCriticalPair_iff_eq_of_card_eq_two h2).mpr rfl).card_restrictedAdd_eq
    · exact ((isCriticalPair_iff_eq_of_card_eq_three h3).mpr rfl).card_restrictedAdd_eq
    · exact ((isCriticalPair_iff_of_card_eq_four h4).mpr
        ⟨rfl, exists_four_term_form_comm_iff.mpr hform⟩).card_restrictedAdd_eq
    · have hcrit := isCriticalPair_of_isStandardPair (isStandardPair_iff.mpr ⟨hstd, rfl⟩)
      exact hcrit.card_restrictedAdd_eq

end GeneralCardinality

/-! ### Concrete intended-domain non-vacuity and benchmark examples -/

section Benchmarks

private lemma int_ap_params_of_mem_zero {A : Finset ℤ} (hcard : 2 ≤ #A)
    (h0 : (0 : ℤ) ∈ A) (hnonneg : ∀ x ∈ A, 0 ≤ x) {τ d : ℤ} (hd : 0 < d)
    (hA : A = (Finset.range #A).image (fun i : ℕ ↦ τ + (i : ℤ) * d)) :
    τ = 0 ∧ d ∈ A := by
  have hτ_le : τ ≤ 0 := by
    rw [hA] at h0
    rcases Finset.mem_image.mp h0 with ⟨i, _, hi⟩
    have hid : 0 ≤ (i : ℤ) * d := mul_nonneg (Int.natCast_nonneg i) (le_of_lt hd)
    omega
  have hτ_ge : 0 ≤ τ := hnonneg τ (by
    rw [hA]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩)
  have hτ0 : τ = 0 := le_antisymm hτ_le hτ_ge
  refine ⟨hτ0, ?_⟩
  rw [hA]
  exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), by simp [hτ0]⟩

/-- Benchmark witness: `{0, 1, 3, 4} ⊆ ℤ` forms a critical pair with itself that is not a
standard arithmetic progression. -/
theorem example_nonAP_four_isCriticalPair :
    IsCriticalPair ({0, 1, 3, 4} : Finset ℤ) {0, 1, 3, 4} ∧
      ¬ IsStandardSet ({0, 1, 3, 4} : Finset ℤ) := by
  have hcrit : IsCriticalPair ({0, 1, 3, 4} : Finset ℤ) {0, 1, 3, 4} := by
    rw [isCriticalPair_iff_of_card_eq_four (by decide)]
    refine ⟨rfl, 0, 3, 1, by decide⟩
  refine ⟨hcrit, fun hstd ↦ ?_⟩
  obtain ⟨hcard, τ, d, hd, hA_eq⟩ := isStandardSet_int_iff_pos_step.mp hstd
  obtain ⟨rfl, hd_mem⟩ := int_ap_params_of_mem_zero hcard (by decide) (by decide) hd hA_eq
  have h2 : (2 : ℤ) * d ∈ ({0, 1, 3, 4} : Finset ℤ) := by
    rw [hA_eq]; exact Finset.mem_image.mpr ⟨2, Finset.mem_range.mpr (by decide), by simp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem h2
  rcases hd_mem with rfl | rfl | rfl | rfl <;> omega

/-- Benchmark witness: `{2, 5, 8, 11, 14} ⊆ ℤ` is a five-element arithmetic progression forming a
standard critical pair with itself. -/
theorem example_five_ap_isCriticalPair :
    IsCriticalPair ({2, 5, 8, 11, 14} : Finset ℤ) {2, 5, 8, 11, 14} ∧
      IsStandardPair ({2, 5, 8, 11, 14} : Finset ℤ) {2, 5, 8, 11, 14} := by
  have hstdSet : IsStandardSet ({2, 5, 8, 11, 14} : Finset ℤ) := by
    rw [isStandardSet_int_iff_pos_step]
    exact ⟨by decide, 2, 3, by omega, by decide⟩
  have hstdPair : IsStandardPair ({2, 5, 8, 11, 14} : Finset ℤ) {2, 5, 8, 11, 14} :=
    isStandardPair_iff.mpr ⟨hstdSet, rfl⟩
  exact ⟨isCriticalPair_of_isStandardPair hstdPair, hstdPair⟩

/-- Benchmark witness: `{0, 1, 2, 3, 5} ⊆ ℤ` is a five-element non-arithmetic progression
that does not form a critical pair with itself. -/
theorem example_five_nonAP_not_isCriticalPair :
    ¬ IsCriticalPair ({0, 1, 2, 3, 5} : Finset ℤ) {0, 1, 2, 3, 5} := by
  intro hcrit
  have hstd := (isCriticalPair_iff_isStandardPair_of_five_le_card (by decide)).mp hcrit
  obtain ⟨hcard, τ, d, hd, hA_eq⟩ :=
    isStandardSet_int_iff_pos_step.mp (isStandardPair_iff.mp hstd).1
  obtain ⟨rfl, hd_mem⟩ := int_ap_params_of_mem_zero hcard (by decide) (by decide) hd hA_eq
  have h4 : (4 : ℤ) * d ∈ ({0, 1, 2, 3, 5} : Finset ℤ) := by
    rw [hA_eq]; exact Finset.mem_image.mpr ⟨4, Finset.mem_range.mpr (by decide), by simp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem h4
  rcases hd_mem with rfl | rfl | rfl | rfl | rfl <;> omega

/-- Benchmark witness: distinct subsets `{0, 1, 2, 3, 4}` and `{0, 1, 2, 3}` achieve the sharp
lower bound `5 + 4 - 2 = 7` for unequal subsets of `ℤ`. -/
theorem example_unequal_five_card_restrictedAdd :
    ({0, 1, 2, 3, 4} : Finset ℤ) ≠ {0, 1, 2, 3} ∧
      #(Finset.restrictedAdd ({0, 1, 2, 3, 4} : Finset ℤ) {0, 1, 2, 3}) = 7 := by
  refine ⟨by decide, ?_⟩
  have hbound := card_restrictedAdd_ge_of_ne (A := ({0, 1, 2, 3, 4} : Finset ℤ))
    (B := ({0, 1, 2, 3} : Finset ℤ)) (by decide) (by decide) (by decide)
  have hsub :
      Finset.restrictedAdd ({0, 1, 2, 3, 4} : Finset ℤ) {0, 1, 2, 3} ⊆
        {1, 2, 3, 4, 5, 6, 7} := fun z hz ↦ by
    rcases Finset.mem_restrictedAdd.mp hz with ⟨a, ha, b, hb, hne, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> omega
  have hle : #(Finset.restrictedAdd ({0, 1, 2, 3, 4} : Finset ℤ) {0, 1, 2, 3}) ≤ 7 :=
    (Finset.card_le_card hsub).trans (by decide)
  have hcardA : (#({0, 1, 2, 3, 4} : Finset ℤ) : ℤ) = 5 := by decide
  have hcardB : (#({0, 1, 2, 3} : Finset ℤ) : ℤ) = 4 := by decide
  rw [hcardA, hcardB] at hbound
  omega

/-- Benchmark witness for Lemmas 3 and 4: erasing the common maximum `14` from the critical pair
`({2, 5, 8, 11, 14}, {2, 5, 8, 11, 14})` yields a critical pair, and the original pair is a
standard pair. -/
theorem example_five_ap_erase_max_and_subset :
    let A : Finset ℤ := {2, 5, 8, 11, 14}
    ∃ (hA : A.Nonempty),
      A.max' hA = 14 ∧
        IsCriticalPair (A.erase (A.max' hA)) (A.erase (A.max' hA)) ∧
        IsStandardPair A A := by
  let A : Finset ℤ := {2, 5, 8, 11, 14}
  have hA : A.Nonempty := ⟨2, by decide⟩
  have hA5 : 5 ≤ #A := by decide
  have hcrit : IsCriticalPair A A := example_five_ap_isCriticalPair.1
  have hlem3 := max_eq_and_erase_isCriticalPair_of_subset hA hA hcrit hA5 Finset.Subset.rfl
  have hlem4 := isStandardPair_of_isCriticalPair_of_subset hcrit hA5 Finset.Subset.rfl
  have hmax : A.max' hA = 14 := by
    rw [Finset.max'_eq_iff]
    refine ⟨by decide, fun x hx ↦ ?_⟩
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
  exact ⟨hA, hmax, hlem3.2, hlem4⟩

/-- Benchmark witness for Lemma 5: for the proper subset `{0, 1, 2, 3} ⊂ {0, 1, 2, 3, 4}` in
`ℤ`, `card_restrictedAdd_ge_of_ssubset` yields the sharp lower bound `7`. -/
theorem example_ssubset_five_card_restrictedAdd :
    ({0, 1, 2, 3} : Finset ℤ) ⊂ {0, 1, 2, 3, 4} ∧
      (7 : ℤ) ≤ (#(Finset.restrictedAdd ({0, 1, 2, 3, 4} : Finset ℤ) {0, 1, 2, 3}) : ℤ) := by
  have hssub : ({0, 1, 2, 3} : Finset ℤ) ⊂ {0, 1, 2, 3, 4} :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto, by decide⟩
  have hB : 2 ≤ #({0, 1, 2, 3} : Finset ℤ) := by decide
  have hbound := card_restrictedAdd_ge_of_ssubset hB hssub
  have hcardA : (#({0, 1, 2, 3, 4} : Finset ℤ) : ℤ) = 5 := by decide
  have hcardB : (#({0, 1, 2, 3} : Finset ℤ) : ℤ) = 4 := by decide
  rw [hcardA, hcardB] at hbound
  exact ⟨hssub, by omega⟩

end Benchmarks

end Papers.arxiv_2408_13755
