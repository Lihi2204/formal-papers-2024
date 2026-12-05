module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sina Eghbal, Badri N. Vellambi, Lawrence
   Ong, Parastoo Sadeghi, "Group Complete-$\{s\}$ Pliable Index Coding", arXiv:2405.07151 (v1),
   https://arxiv.org/abs/2405.07151v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Binary Matrix Subset Lemma for Group Complete-`{s}` Pliable Index Coding

This module formalizes Lemma 6 (`\label{lem:lemma4liurestated}` in
`main.tex`, lines 711--716, citing Liu and Tuninetti 2019,
Lemma 4) under standard Lean axioms: every $(s + 1) \times s$ binary matrix with $s \ge 1$
contains a non-empty subset $P$ of rows whose common $1$-columns have cardinality $|P| - 1$.

## Main declarations

- `Papers.arxiv_2405_07151.lemma6_binaryMatrix_subset`: existence of a non-empty row subset `P`
  with $|\{j : \forall i \in P,\, B_{i, j} = 1\}| = |P| - 1$.

## Source correspondence

- `main.tex` (`arXiv:2405.07151v1`), Appendix,
  Lemma 6 (`\label{lem:lemma4liurestated}`, lines 711--716; invoked at lines 608 and 650).
-/

public section

namespace Papers.arxiv_2405_07151

open Finset

private theorem exists_row_col_one_card_lt {s : ℕ} (B : Fin (s + 1) → Fin s → Bool)
    (hO_pos : ∀ i : Fin (s + 1),
      1 ≤ (Finset.univ.filter fun j : Fin s ↦ B i j = true).card) :
    ∃ (i₀ : Fin (s + 1)) (j₀ : Fin s), B i₀ j₀ = true ∧
      (Finset.univ.filter fun j : Fin s ↦ B i₀ j = true).card <
        (Finset.univ.filter fun i : Fin (s + 1) ↦ B i j₀ = true).card := by
  let O : Fin (s + 1) → Finset (Fin s) := fun i ↦ Finset.univ.filter fun j ↦ B i j = true
  let D : Fin s → Finset (Fin (s + 1)) := fun j ↦ Finset.univ.filter fun i ↦ B i j = true
  let lhs : ℝ := ∑ p : Fin (s + 1) × Fin s,
    if B p.1 p.2 = true then ((O p.1).card : ℝ)⁻¹ else 0
  let rhs : ℝ := ∑ p : Fin (s + 1) × Fin s,
    if B p.1 p.2 = true then ((D p.2).card : ℝ)⁻¹ else 0
  have hlhs : lhs = (s : ℝ) + 1 := by
    change (∑ p : Fin (s + 1) × Fin s,
      if B p.1 p.2 = true then ((O p.1).card : ℝ)⁻¹ else 0) = (s : ℝ) + 1
    rw [Fintype.sum_prod_type]
    have hrow : ∀ i : Fin (s + 1),
        (∑ j : Fin s, if B i j = true then ((O i).card : ℝ)⁻¹ else 0) = 1 := by
      intro i
      rw [← Finset.sum_filter]
      change (∑ _ ∈ O i, ((O i).card : ℝ)⁻¹) = 1
      rw [Finset.sum_const, nsmul_eq_mul]
      have hne : ((O i).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hO_pos i))
      exact mul_inv_cancel₀ hne
    simp [hrow]
  have hrhs : rhs ≤ (s : ℝ) := by
    change (∑ p : Fin (s + 1) × Fin s,
      if B p.1 p.2 = true then ((D p.2).card : ℝ)⁻¹ else 0) ≤ (s : ℝ)
    rw [Fintype.sum_prod_type_right]
    have hcol : ∀ j : Fin s,
        (∑ i : Fin (s + 1), if B i j = true then ((D j).card : ℝ)⁻¹ else 0) ≤ 1 := by
      intro j
      rw [← Finset.sum_filter]
      change (∑ _ ∈ D j, ((D j).card : ℝ)⁻¹) ≤ 1
      rw [Finset.sum_const, nsmul_eq_mul]
      by_cases h0 : (D j).card = 0
      · simp [h0]
      · have hne : ((D j).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
        rw [mul_inv_cancel₀ hne]
    calc ∑ j : Fin s, ∑ i : Fin (s + 1),
          (if B i j = true then ((D j).card : ℝ)⁻¹ else 0)
        ≤ ∑ _ : Fin s, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hcol j
      _ = (s : ℝ) := by simp
  have hlt_sum : rhs < lhs := lt_of_le_of_lt hrhs (hlhs ▸ lt_add_one (s : ℝ))
  have hex : ∃ p : Fin (s + 1) × Fin s,
      (if B p.1 p.2 = true then ((D p.2).card : ℝ)⁻¹ else 0) <
        (if B p.1 p.2 = true then ((O p.1).card : ℝ)⁻¹ else 0) := by
    by_contra hall
    simp only [not_exists, not_lt] at hall
    exact absurd (Finset.sum_le_sum fun p _ ↦ hall p) (not_le_of_gt hlt_sum)
  rcases hex with ⟨⟨i₀, j₀⟩, hp⟩
  by_cases hB : B i₀ j₀ = true
  · simp only [hB, ↓reduceIte] at hp
    have hi₀_mem : i₀ ∈ D j₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩
    have hD_pos : (0 : ℝ) < ((D j₀).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₀, hi₀_mem⟩)
    have hO_posR : (0 : ℝ) < ((O i₀).card : ℝ) := Nat.cast_pos.mpr (hO_pos i₀)
    refine ⟨i₀, j₀, hB, ?_⟩
    exact_mod_cast (inv_lt_inv₀ hD_pos hO_posR).mp hp
  · simp [hB] at hp

/-- **Lemma 6** (`\label{lem:lemma4liurestated}`, `main.tex:711-716`, citing Liu & Tuninetti 2019
Lemma 4): every `(s + 1) × s` binary matrix with `1 ≤ s` admits a non-empty subset `P` of rows
such that the columns equal to `true` on every row in `P` have cardinality `P.card - 1`. -/
theorem lemma6_binaryMatrix_subset {s : ℕ} (hs : 1 ≤ s)
    (B : Fin (s + 1) → Fin s → Bool) :
    ∃ P : Finset (Fin (s + 1)), P.Nonempty ∧
      (Finset.univ.filter fun j : Fin s ↦ ∀ i ∈ P, B i j = true).card = P.card - 1 := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    let O : Fin (s + 1) → Finset (Fin s) := fun i ↦ Finset.univ.filter fun j ↦ B i j = true
    let D : Fin s → Finset (Fin (s + 1)) := fun j ↦ Finset.univ.filter fun i ↦ B i j = true
    by_cases hzero : ∃ i₀ : Fin (s + 1), O i₀ = ∅
    · rcases hzero with ⟨i₀, hi₀⟩
      refine ⟨{i₀}, Finset.singleton_nonempty i₀, ?_⟩
      have heq : (Finset.univ.filter fun j : Fin s ↦
          ∀ i ∈ ({i₀} : Finset (Fin (s + 1))), B i j = true) = O i₀ := by
        ext j
        simp [O]
      rw [heq, hi₀, Finset.card_empty, Finset.card_singleton]
    · have hO_pos : ∀ i : Fin (s + 1), 1 ≤ (O i).card := fun i ↦ by
        have hne : O i ≠ ∅ := fun h ↦ hzero ⟨i, h⟩
        exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      obtain ⟨i₀, j₀, hB, hlt_card⟩ := exists_row_col_one_card_lt B hO_pos
      have hi₀_D : i₀ ∈ D j₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩
      have hj₀_O : j₀ ∈ O i₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩
      let R₁ : Finset (Fin (s + 1)) := (D j₀).erase i₀
      let C₁ : Finset (Fin s) := (O i₀).erase j₀
      have hR₁_card : R₁.card = (D j₀).card - 1 := Finset.card_erase_of_mem hi₀_D
      have hC₁_card : C₁.card = (O i₀).card - 1 := Finset.card_erase_of_mem hj₀_O
      have hC₁_add_le : C₁.card + 1 ≤ R₁.card := by
        have h1 : 1 ≤ (O i₀).card := hO_pos i₀
        have hlt' : (O i₀).card < (D j₀).card := hlt_card
        omega
      by_cases hC₁_zero : C₁.card = 0
      · have hR₁_pos : 1 ≤ R₁.card := by omega
        obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp hR₁_pos
        have hi₁_ne : i₁ ≠ i₀ := (Finset.mem_erase.mp hi₁).1
        have hi₁_D : i₁ ∈ D j₀ := (Finset.mem_erase.mp hi₁).2
        have hB₁ : B i₁ j₀ = true := (Finset.mem_filter.mp hi₁_D).2
        refine ⟨{i₀, i₁}, Finset.insert_nonempty i₀ {i₁}, ?_⟩
        have heq : (Finset.univ.filter fun j : Fin s ↦
            ∀ i ∈ ({i₀, i₁} : Finset (Fin (s + 1))), B i j = true) = {j₀} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro hj
            by_contra hj_ne
            have hj_O : j ∈ O i₀ := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hj i₀ (Or.inl rfl)⟩
            have hj_C₁ : j ∈ C₁ := Finset.mem_erase.mpr ⟨hj_ne, hj_O⟩
            have hpos := Finset.card_pos.mpr ⟨j, hj_C₁⟩
            omega
          · rintro rfl i (rfl | rfl)
            · exact hB
            · exact hB₁
        rw [heq, Finset.card_singleton, Finset.card_pair hi₁_ne.symm]
      · set c' : ℕ := C₁.card
        have hc'_pos : 1 ≤ c' := Nat.pos_of_ne_zero hC₁_zero
        have hc'_lt : c' < s := by
          have hO_le : (O i₀).card ≤ s := by
            simpa using Finset.card_le_univ (O i₀)
          have h1 : 1 ≤ (O i₀).card := hO_pos i₀
          omega
        obtain ⟨R₁', hR₁'_sub, hR₁'_card⟩ := Finset.exists_subset_card_eq hC₁_add_le
        let rOf : Fin (c' + 1) ≃ R₁' := (Finset.equivFinOfCardEq hR₁'_card).symm
        let cOf : Fin c' ≃ C₁ := (Finset.equivFinOfCardEq (rfl : C₁.card = c')).symm
        let B' : Fin (c' + 1) → Fin c' → Bool := fun a b ↦ B (rOf a).1 (cOf b).1
        obtain ⟨P', hP'_ne, hJ'_card⟩ := ih c' hc'_lt hc'_pos B'
        let J' : Finset (Fin c') :=
          Finset.univ.filter fun b : Fin c' ↦ ∀ a ∈ P', B' a b = true
        change J'.card = P'.card - 1 at hJ'_card
        let P₀ : Finset (Fin (s + 1)) := P'.image fun a ↦ (rOf a).1
        have hrOf_inj : Function.Injective (fun a : Fin (c' + 1) ↦ (rOf a).1) :=
          Subtype.coe_injective.comp rOf.injective
        have hcOf_inj : Function.Injective (fun b : Fin c' ↦ (cOf b).1) :=
          Subtype.coe_injective.comp cOf.injective
        have hi₀_not_P₀ : i₀ ∉ P₀ := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨a, _, ha⟩
          have hmem_R₁ : i₀ ∈ R₁ := ha ▸ hR₁'_sub (rOf a).2
          exact (Finset.mem_erase.mp hmem_R₁).1 rfl
        let P : Finset (Fin (s + 1)) := insert i₀ P₀
        have hP_card : P.card = P'.card + 1 := by
          rw [Finset.card_insert_of_notMem hi₀_not_P₀, Finset.card_image_of_injective _ hrOf_inj]
        let J : Finset (Fin s) := Finset.univ.filter fun j : Fin s ↦ ∀ i ∈ P, B i j = true
        have heq_J : J = insert j₀ (J'.image fun b ↦ (cOf b).1) := by
          ext j
          simp only [J, P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_image]
          constructor
          · intro hj
            by_cases hj₀ : j = j₀
            · exact Or.inl hj₀
            · refine Or.inr ?_
              have hj_O : j ∈ O i₀ := Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hj i₀ (Or.inl rfl)⟩
              have hj_C₁ : j ∈ C₁ := Finset.mem_erase.mpr ⟨hj₀, hj_O⟩
              refine ⟨cOf.symm ⟨j, hj_C₁⟩, ?_, ?_⟩
              · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a haP' ↦ ?_⟩
                have haP₀ : (rOf a).1 ∈ P₀ := Finset.mem_image.mpr ⟨a, haP', rfl⟩
                have hB_aj := hj (rOf a).1 (Or.inr haP₀)
                simpa [B', cOf.apply_symm_apply] using hB_aj
              · exact congrArg Subtype.val (cOf.apply_symm_apply ⟨j, hj_C₁⟩)
          · rintro (rfl | ⟨b, hbJ', rfl⟩)
            · intro i hi
              rcases hi with rfl | hiP₀
              · exact hB
              · rcases Finset.mem_image.mp hiP₀ with ⟨a, _, rfl⟩
                have ha_R₁ : (rOf a).1 ∈ R₁ := hR₁'_sub (rOf a).2
                exact (Finset.mem_filter.mp (Finset.mem_erase.mp ha_R₁).2).2
            · intro i hi
              rcases hi with rfl | hiP₀
              · exact (Finset.mem_filter.mp (Finset.mem_erase.mp (cOf b).2).2).2
              · rcases Finset.mem_image.mp hiP₀ with ⟨a, haP', rfl⟩
                exact (Finset.mem_filter.mp hbJ').2 a haP'
        have hj₀_not_img : j₀ ∉ J'.image fun b ↦ (cOf b).1 := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨b, _, hb⟩
          have hb_C₁ : j₀ ∈ C₁ := hb ▸ (cOf b).2
          exact (Finset.mem_erase.mp hb_C₁).1 rfl
        have hJ_card : J.card = P.card - 1 := by
          rw [heq_J, Finset.card_insert_of_notMem hj₀_not_img,
            Finset.card_image_of_injective _ hcOf_inj, hJ'_card, hP_card]
          have hP'_pos : 1 ≤ P'.card := Finset.card_pos.mpr hP'_ne
          omega
        exact ⟨P, Finset.insert_nonempty i₀ P₀, hJ_card⟩

end Papers.arxiv_2405_07151
