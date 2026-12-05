module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Pebody, "Admissable sets do not exist
   for all parameters", arXiv:2403.00478, https://arxiv.org/abs/2403.00478. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00478.Summary

import Mathlib.Tactic.FinCases

/-!
# Explicit $I(6, 4)$ Witness and Intended-Domain Non-Vacuity

This module provides an explicit `I(6, 4)` admissible set `exI64` in `{0, 1, 2}^6`, establishing
nonemptiness of the nontrivial admissible parameter set in Theorem 1 and
confirming that the `S_2` parameter `(m - w) - 4` in Section 4 (`admissable.tex:270`) becomes
negative on `(m, w) = (6, 4)` whereas `m - w + 4` equals `6`.

## Main declarations

- `Papers.arxiv_2403_00478.exI64`: explicit $15$-element `I(6, 4)` admissible set.
- `Papers.arxiv_2403_00478.isIAdmissible_exI64`: verification that `exI64` is an `I(6, 4)`
  admissible set.
- `Papers.arxiv_2403_00478.nonempty_isIAdmissible_between_four_and_sub_two`: nonemptiness of
  `{p : ℕ × ℕ | 4 ≤ p.2 ∧ p.2 + 2 ≤ p.1 ∧ ∃ A, IsIAdmissible p.1 p.2 A}`.
- `Papers.arxiv_2403_00478.exI64_sub_four_lt_zero`: counterexample showing that `(6, 4)`
  satisfies `4 ≤ w ≤ m - 2` and admits an `I(6, 4)` admissible set while `(6 : ℤ) - 4 - 4 < 0`.

## Source correspondence

Supports non-vacuity of Theorem 1 (`\label{T:main}`, `admissable.tex:98-100`) and documents the
Section 4 step-down arithmetic discrepancy (`admissable.tex:270`) of `arXiv:2403.00478`.

## Formalization Notes

Section 4 (`admissable.tex:270`) writes $I((m - w) - 4, 4)$ when applying $w - 4$ steps of $S_2$
to an $I(m, w)$ admissible set. For `(m, w) = (6, 4)`, `(m - w) - 4 = -2 < 0`
(`exI64_sub_four_lt_zero`), whereas `m - (w - 4) = m - w + 4 = 6`.
-/

@[expose] public section

namespace Papers.arxiv_2403_00478

/-- Indexed family of the fifteen vectors forming `exI64`. -/
def exI64Vec (i : Fin 15) : Fin 6 → Fin 3 :=
  match i with
  | 0  => ![1, 1, 1, 1, 0, 0]
  | 1  => ![1, 1, 1, 0, 1, 0]
  | 2  => ![1, 1, 1, 0, 0, 1]
  | 3  => ![1, 1, 0, 1, 2, 0]
  | 4  => ![1, 1, 0, 1, 0, 2]
  | 5  => ![1, 1, 0, 0, 1, 2]
  | 6  => ![1, 0, 1, 2, 1, 0]
  | 7  => ![1, 0, 1, 2, 0, 1]
  | 8  => ![1, 0, 1, 0, 2, 1]
  | 9  => ![1, 0, 0, 1, 2, 1]
  | 10 => ![0, 1, 2, 1, 2, 0]
  | 11 => ![0, 1, 2, 1, 0, 2]
  | 12 => ![0, 1, 2, 0, 1, 2]
  | 13 => ![0, 1, 0, 2, 1, 2]
  | 14 => ![0, 0, 1, 2, 1, 2]

/-- Definitional equality for `exI64Vec`. -/
lemma exI64Vec_def (i : Fin 15) :
    exI64Vec i =
      match i with
      | 0  => ![1, 1, 1, 1, 0, 0]
      | 1  => ![1, 1, 1, 0, 1, 0]
      | 2  => ![1, 1, 1, 0, 0, 1]
      | 3  => ![1, 1, 0, 1, 2, 0]
      | 4  => ![1, 1, 0, 1, 0, 2]
      | 5  => ![1, 1, 0, 0, 1, 2]
      | 6  => ![1, 0, 1, 2, 1, 0]
      | 7  => ![1, 0, 1, 2, 0, 1]
      | 8  => ![1, 0, 1, 0, 2, 1]
      | 9  => ![1, 0, 0, 1, 2, 1]
      | 10 => ![0, 1, 2, 1, 2, 0]
      | 11 => ![0, 1, 2, 1, 0, 2]
      | 12 => ![0, 1, 2, 0, 1, 2]
      | 13 => ![0, 1, 0, 2, 1, 2]
      | 14 => ![0, 0, 1, 2, 1, 2] := rfl

/-- Explicit $15$-element `I(6, 4)` admissible set in `{0, 1, 2}^6`. -/
def exI64 : Finset (Fin 6 → Fin 3) :=
  Finset.univ.image exI64Vec

/-- Definitional equality for `exI64`. -/
lemma exI64_def : exI64 = Finset.univ.image exI64Vec := rfl

private lemma vecSupp_exI64Vec_card (i : Fin 15) :
    (vecSupp (exI64Vec i)).card = 4 := by
  fin_cases i <;> decide

private lemma vecSupp_exI64Vec_inj :
    Function.Injective (fun i : Fin 15 ↦ vecSupp (exI64Vec i)) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

private lemma exists_badCoord_exI64_ordered (a b c : Fin 15) (hab : a < b) (hbc : b < c) :
    ∃ x : Fin 6, ¬ IsClashCoord (exI64Vec a x) (exI64Vec b x) (exI64Vec c x) := by
  revert b c hab hbc
  fin_cases a <;> decide

private lemma not_isThreeClash_exI64_ordered {a b c : Fin 15} (hab : a < b) (hbc : b < c) :
    ¬ IsThreeClash (exI64Vec a) (exI64Vec b) (exI64Vec c) := by
  intro hc
  obtain ⟨x, hx⟩ := exists_badCoord_exI64_ordered a b c hab hbc
  exact hx (hc.2.2.2 x)

private lemma not_isThreeClash_exI64_lt {a b c : Fin 15}
    (hab : a < b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ IsThreeClash (exI64Vec a) (exI64Vec b) (exI64Vec c) := by
  rcases lt_or_gt_of_ne hbc with hbc_lt | hcb_lt
  · exact not_isThreeClash_exI64_ordered hab hbc_lt
  · rcases lt_or_gt_of_ne hac with hac_lt | hca_lt
    · exact fun hc ↦ not_isThreeClash_exI64_ordered hac_lt hcb_lt hc.swap₂₃
    · exact fun hc ↦ not_isThreeClash_exI64_ordered hca_lt hab hc.swap₂₃.swap₁₂

/-- `exI64` is a genuine `I(6, 4)` admissible set. -/
theorem isIAdmissible_exI64 : IsIAdmissible 6 4 exI64 := by
  have hI : IsI 6 4 exI64 := by
    rw [isI_iff]
    constructor
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      exact vecSupp_exI64Vec_card i
    · intro S hS
      let suppMap : Fin 15 → Finset (Fin 6) := fun i ↦ vecSupp (exI64Vec i)
      have himg_sub : Finset.univ.image suppMap ⊆ Finset.univ.powersetCard 4 := by
        intro T hT
        rcases Finset.mem_image.mp hT with ⟨i, _, rfl⟩
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, vecSupp_exI64Vec_card i⟩
      have himg_card : (Finset.univ.image suppMap).card = 15 := by
        rw [Finset.card_image_of_injective _ vecSupp_exI64Vec_inj, Finset.card_univ,
          Fintype.card_fin]
      have hpow_card : (Finset.univ.powersetCard 4 : Finset (Finset (Fin 6))).card = 15 := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        decide
      have heq_img : Finset.univ.image suppMap = Finset.univ.powersetCard 4 :=
        Finset.eq_of_subset_of_card_le himg_sub (by rw [himg_card, hpow_card])
      have hSin : S ∈ Finset.univ.image suppMap := by
        rw [heq_img]
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hSin
      refine ⟨exI64Vec i, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩, ?_⟩
      rintro u ⟨huA, huS⟩
      rcases Finset.mem_image.mp huA with ⟨j, _, rfl⟩
      have hij : j = i := vecSupp_exI64Vec_inj (huS.trans hi.symm)
      rw [hij]
  rw [isIAdmissible_iff_no_threeClash hI]
  intro v₁ hv₁ v₂ hv₂ v₃ hv₃ hc
  rcases Finset.mem_image.mp hv₁ with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hv₂ with ⟨j, _, rfl⟩
  rcases Finset.mem_image.mp hv₃ with ⟨k, _, rfl⟩
  have hij : i ≠ j := fun h ↦ hc.1 (congrArg exI64Vec h)
  have hik : i ≠ k := fun h ↦ hc.2.1 (congrArg exI64Vec h)
  have hjk : j ≠ k := fun h ↦ hc.2.2.1 (congrArg exI64Vec h)
  rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
  · exact not_isThreeClash_exI64_lt hij_lt hik hjk hc
  · exact not_isThreeClash_exI64_lt hji_lt hjk hik hc.swap₁₂

/-- The parameter set of pairs `(m, w)` with `4 ≤ w ≤ m - 2` admitting an `I(m, w)` admissible
set is nonempty, witnessed by `(6, 4)`. -/
theorem nonempty_isIAdmissible_between_four_and_sub_two :
    {p : ℕ × ℕ | 4 ≤ p.2 ∧ p.2 + 2 ≤ p.1 ∧
      ∃ A : Finset (Fin p.1 → Fin 3), IsIAdmissible p.1 p.2 A}.Nonempty :=
  ⟨(6, 4), by decide, by decide, exI64, isIAdmissible_exI64⟩

/-- Witness showing that `(6, 4)` satisfies `4 ≤ w ≤ m - 2` and admits an `I(6, 4)` admissible
set `exI64`, while `(6 : ℤ) - 4 - 4 < 0` (contrasting with `6 - (4 - 4) = 6`). -/
theorem exI64_sub_four_lt_zero :
    4 ≤ (4 : ℕ) ∧ (4 : ℕ) + 2 ≤ 6 ∧
      (∃ A : Finset (Fin 6 → Fin 3), IsIAdmissible 6 4 A) ∧
      ((6 : ℤ) - 4 - 4 < 0) :=
  ⟨by decide, by decide, ⟨exI64, isIAdmissible_exI64⟩, by decide⟩

end Papers.arxiv_2403_00478
