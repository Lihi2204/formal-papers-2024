/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuqi Hu, Changyu Ren, Ziyi Wang,
   "Newton-Maclaurin type inequalities for linear combinations of elementary symmetric
   functions", arXiv:2410.13913, https://arxiv.org/abs/2410.13913, DOI:
   https://doi.org/10.1017/prm.2025.26. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13913.Operators

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Top-Dimensional Binomial Newton Identities and Lemma 11

Top-dimensional sum-of-squares identities (Eqs. (3.2) and (3.3)), the explicit
ten-term specialization at `s = 3, k = 4, n = 5`, and Lemma 11 (Eq. (3.1))
with its exact equality characterization from Shuqi Hu, Changyu Ren, and Ziyi Wang,
*Newton-Maclaurin type inequalities for linear combinations of elementary symmetric functions*
(`arXiv:2410.13913`).

## Main declarations

* `Papers.arxiv_2410_13913.elemSymmMean_top_newton_sum_sq`:
  Equation 1 (Eq. (3.2), Section 3, `lines 719–746`).
* `Papers.arxiv_2410_13913.binomSymmMean_top_shift_newton_eq`:
  Equation 2 (Eq. (3.3), Section 3, `lines 750–885`).
* `Papers.arxiv_2410_13913.binomSymmMean_top_sum_sq`:
  Top-dimensional binomial sum-of-squares identity (`Section 3, lines 887–894`).
* `Papers.arxiv_2410_13913.binomSymmMean_top_four_special`:
  Explicit ten-term sum-of-squares identity at `s = 3, k = 4, n = 5` (`Section 3, lines 895–903`).
* `Papers.arxiv_2410_13913.binomSymmMean_top_mul_le_sq`:
  Lemma 11 inequality (Eq. (3.1), `Section 3, lines 704–715`).
* `Papers.arxiv_2410_13913.binomSymmMean_top_mul_eq_sq_iff`:
  Exact equality characterization in Lemma 11 (`Section 3, lines 710–714`).

## Source correspondence

Read against `main.tex` (`arXiv:2410.13913`):

* Section 3 Equation 1 (Eq. (3.2), `lines 719–746`):
  `Papers.arxiv_2410_13913.elemSymmMean_top_newton_sum_sq`.
* Section 3 Equation 2 (Eq. (3.3), `lines 750–885`):
  `Papers.arxiv_2410_13913.binomSymmMean_top_shift_newton_eq`.
* Section 3 Lemma 11 (Eq. (3.1), `lines 704–715`, `887–950`):
  `Papers.arxiv_2410_13913.binomSymmMean_top_sum_sq`,
  `Papers.arxiv_2410_13913.binomSymmMean_top_four_special`,
  `Papers.arxiv_2410_13913.binomSymmMean_top_mul_le_sq`,
  `Papers.arxiv_2410_13913.binomSymmMean_top_mul_eq_sq_iff`.
-/

public section

namespace Papers.arxiv_2410_13913

/-! ### 1. Top-dimensional Newton sum-of-squares identity (Eq. (3.2)) -/

private lemma elemSymm_top_eq_sum_erase (k : ℕ) (z : Fin (k + 1) → ℝ) :
    elemSymm k z = ∑ i : Fin (k + 1), ∏ l ∈ Finset.univ.erase i, z l := by
  classical
  have hinj : ∀ i j : Fin (k + 1), Finset.univ.erase i = Finset.univ.erase j → i = j :=
    fun i j h ↦ by
      have hnot : j ∉ Finset.univ.erase i := by rw [h]; exact Finset.notMem_erase j Finset.univ
      exact (by simpa using hnot : j = i).symm
  have himg : (Finset.univ : Finset (Fin (k + 1))).image (fun i ↦ Finset.univ.erase i) =
      (Finset.univ : Finset (Fin (k + 1))).powersetCard k := by
    refine Finset.eq_of_subset_of_card_le (fun t ht ↦ ?_) ?_
    · rcases Finset.mem_image.mp ht with ⟨i, _, rfl⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin, Nat.choose_succ_self_right]
  rw [elemSymm_def, Finset.esymmSum_def, ← himg, Finset.sum_image fun _ _ _ _ h ↦ hinj _ _ h]

private lemma elemSymm_sub_two_eq_sum_erase {k : ℕ} (hk : 2 ≤ k) (z : Fin (k + 1) → ℝ) :
    elemSymm (k - 1) z = ∑ i : Fin (k + 1),
      ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ i < j),
        ∏ l ∈ (Finset.univ.erase i).erase j, z l := by
  classical
  let P := ((Finset.univ : Finset (Fin (k + 1))) ×ˢ Finset.univ).filter
    (fun p : Fin (k + 1) × Fin (k + 1) ↦ p.1 < p.2)
  have hinj : Set.InjOn (fun p : Fin (k + 1) × Fin (k + 1) ↦
      (Finset.univ.erase p.1).erase p.2) P := by
    intro p₁ hp₁ p₂ hp₂ heq
    have := (Finset.mem_filter.mp hp₁).2; have := (Finset.mem_filter.mp hp₂).2
    have hmem1 : p₁.1 ∉ (Finset.univ.erase p₁.1).erase p₁.2 :=
      Finset.mem_erase.not.mpr (not_and_of_not_right _ (Finset.notMem_erase _ _))
    have h1 : p₁.1 ∉ (Finset.univ.erase p₂.1).erase p₂.2 := by convert hmem1 using 2; exact heq.symm
    have h2 : p₁.2 ∉ (Finset.univ.erase p₂.1).erase p₂.2 := by
      convert Finset.notMem_erase p₁.2 (Finset.univ.erase p₁.1) using 2; exact heq.symm
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_and, not_not] at h1 h2
    have ha : p₁.1 = p₂.1 ∨ p₁.1 = p₂.2 :=
      by_cases (fun h : p₁.1 = p₂.2 ↦ Or.inr h) (fun h ↦ Or.inl (h1 h))
    have hb : p₁.2 = p₂.1 ∨ p₁.2 = p₂.2 :=
      by_cases (fun h : p₁.2 = p₂.2 ↦ Or.inr h) (fun h ↦ Or.inl (h2 h))
    ext <;> omega
  have hcardP : P.card = Nat.choose (k + 1) (k - 1) := by
    rw [← Nat.choose_symm (by omega : k - 1 ≤ k + 1), show k + 1 - (k - 1) = 2 by omega,
      Finset.card_filter, Finset.sum_product]
    have hcnt : ∀ i : Fin (k + 1), (∑ j : Fin (k + 1), if i < j then 1 else 0) = k - i.val := by
      intro i; rw [← Finset.card_filter]
      have hbi : Finset.univ.filter (fun j : Fin (k + 1) ↦ i < j) =
          (Finset.Ico (i.val + 1) (k + 1)).attachFin (fun m hm ↦ (Finset.mem_Ico.mp hm).2) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
          Finset.mem_Ico]
        exact ⟨fun h ↦ ⟨Nat.succ_le_of_lt h, j.isLt⟩, fun h ↦ Nat.lt_of_succ_le h.1⟩
      rw [hbi, Finset.card_attachFin, Nat.card_Ico]; omega
    simp_rw [hcnt, Fin.sum_univ_eq_sum_range]
    have hrefl : ∑ i ∈ Finset.range (k + 1), (k - i) = ∑ i ∈ Finset.range (k + 1), i := by
      rw [← Finset.sum_range_reflect (fun i ↦ i) (k + 1)]
      exact Finset.sum_congr rfl fun i hi ↦ by have := Finset.mem_range.mp hi; omega
    rw [hrefl, Finset.sum_range_id, Nat.choose_two_right, Nat.add_sub_cancel]
  have himg : P.image (fun p : Fin (k + 1) × Fin (k + 1) ↦
      (Finset.univ.erase p.1).erase p.2) =
      (Finset.univ : Finset (Fin (k + 1))).powersetCard (k - 1) := by
    refine Finset.eq_of_subset_of_card_le (fun t ht ↦ ?_) ?_
    · rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
      have hmem := Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hp).2.ne', Finset.mem_univ _⟩
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]; omega
    · rw [Finset.card_image_of_injOn hinj, hcardP, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin]
  rw [elemSymm_def, Finset.esymmSum_def, ← himg, Finset.sum_image hinj,
    Finset.sum_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_filter]

/-- Equation 1 (Eq. (3.2)): exact top-dimensional Newton sum-of-squares identity on
`Fin (k + 1) → ℝ` (`2 ≤ k`), valid without non-vanishing assumptions on coordinates. -/
theorem elemSymmMean_top_newton_sum_sq {k : ℕ} (hk : 2 ≤ k) (z : Fin (k + 1) → ℝ) :
    (k : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 *
      (elemSymmMean k z ^ 2 - elemSymmMean (k - 1) z * elemSymmMean (k + 1) z) =
    ∑ i : Fin (k + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ i < j),
      (z i - z j) ^ 2 * ∏ l ∈ (Finset.univ.erase i).erase j, z l ^ 2 := by
  classical
  let P : Fin (k + 1) → ℝ := fun i ↦ ∏ l ∈ Finset.univ.erase i, z l
  let Q : Fin (k + 1) → Fin (k + 1) → ℝ := fun i j ↦ ∏ l ∈ (Finset.univ.erase i).erase j, z l
  let σ : ℝ := ∏ l : Fin (k + 1), z l
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hσ_eq : ∀ i, z i * P i = σ := fun i ↦
    Finset.mul_prod_erase Finset.univ z (Finset.mem_univ i)
  have hP_eq : ∀ {i j : Fin (k + 1)}, i ≠ j → z j * Q i j = P i := fun {i j} hij ↦
    Finset.mul_prod_erase (Finset.univ.erase i) z
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)
  have hEk : elemSymmMean k z = (∑ i, P i) / ((k + 1 : ℕ) : ℝ) := by
    rw [elemSymmMean_def, Nat.choose_succ_self_right, elemSymm_top_eq_sum_erase]
  have hEkm1 : elemSymmMean (k - 1) z =
      (2 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ i < j), Q i j) /
        ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
    rw [elemSymmMean_def, elemSymm_sub_two_eq_sum_erase hk]
    have hch : 2 * (Nat.choose (k + 1) (k - 1) : ℝ) = (k : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      have : 2 * Nat.choose (k + 1) (k - 1) = k * (k + 1) := by
        have h2c := Nat.choose_succ_right_eq (k + 1) 1
        simp only [Nat.choose_one_right, Nat.add_sub_cancel] at h2c
        rw [← Nat.choose_symm (by omega : k - 1 ≤ k + 1), show k + 1 - (k - 1) = 2 by omega]
        linarith
      exact_mod_cast this
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
      (mul_ne_zero hk_ne hk1_ne)]
    have h1 : (2 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ i < j), Q i j) *
        (Nat.choose (k + 1) (k - 1) : ℝ) =
        (∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ i < j), Q i j) *
          ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
      calc _ = (∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ i < j), Q i j) *
            (2 * (Nat.choose (k + 1) (k - 1) : ℝ)) := by ring
        _ = _ := by rw [hch]
    dsimp only [Q] at h1; exact h1.symm
  have hsq_sum : (∑ i, P i) ^ 2 = (∑ i, P i ^ 2) +
      2 * σ * ∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ i < j), Q i j := by
    rw [sq, Fintype.sum_mul_sum]
    have hsplit : ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), P i * P j = (∑ i, P i ^ 2) +
        (∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ i < j), P i * P j) +
        (∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ j < i), P i * P j) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have htri : ∀ j : Fin (k + 1), P i * P j = (if j = i then P i ^ 2 else 0) +
          (if i < j then P i * P j else 0) + (if j < i then P i * P j else 0) := fun j ↦ by
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
            ite_eq_right_iff.mpr (by omega)]; ring
        · simp [sq]
        · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
            ite_eq_left_iff.mpr (fun h ↦ absurd hgt h)]; ring
      rw [Finset.sum_congr rfl fun j _ ↦ htri j]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp_rw [← Finset.sum_filter]
    have hswap : (∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ j < i), P i * P j) =
        ∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ i < j), P i * P j := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    have hpair : ∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ i < j), P i * P j =
        σ * ∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ i < j), Q i j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij := (Finset.mem_filter.mp hj).2.ne
      calc P i * P j = (z j * Q i j) * P j := by rw [hP_eq hij]
        _ = (z j * P j) * Q i j := by ring
        _ = σ * Q i j := by rw [hσ_eq j]
    rw [hsplit, hswap, hpair]; ring
  have hlhs : (k : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 *
      (elemSymmMean k z ^ 2 - elemSymmMean (k - 1) z * elemSymmMean (k + 1) z) =
      (k : ℝ) * (∑ i, P i ^ 2) -
        2 * σ * ∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ i < j), Q i j := by
    rw [hEk, hEkm1, elemSymmMean_self]
    have h1 : (k : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 * (((∑ i, P i) / ((k + 1 : ℕ) : ℝ)) ^ 2 -
        ((2 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ i < j), Q i j) /
          ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) * σ) = (k : ℝ) * (∑ i, P i) ^ 2 -
        2 * ((k + 1 : ℕ) : ℝ) * σ *
          ∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ i < j), Q i j := by
      field_simp [hk_ne, hk1_ne]
    rw [h1, hsq_sum]; push_cast; ring
  have hdiag : ∑ i : Fin (k + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ i < j),
      (P i ^ 2 + P j ^ 2) = (k : ℝ) * ∑ i, P i ^ 2 := by
    have h1 : ∑ i : Fin (k + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ i < j), P j ^ 2 =
        ∑ i : Fin (k + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ j < i), P i ^ 2 := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    simp_rw [Finset.sum_add_distrib]; rw [h1, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun j : Fin (k + 1) ↦ i < j)).card +
        (Finset.univ.filter (fun j : Fin (k + 1) ↦ j < i)).card = k := by
      have hunion : Finset.univ.filter (fun j : Fin (k + 1) ↦ i < j) ∪
          Finset.univ.filter (fun j : Fin (k + 1) ↦ j < i) = Finset.univ.erase i := by
        ext j; have := i.isLt; have := j.isLt
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, ne_eq, and_true, Fin.lt_def, Fin.ext_iff]; omega
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2), hunion,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    have hcard_real : ((Finset.univ.filter (fun j : Fin (k + 1) ↦ i < j)).card : ℝ) +
        ((Finset.univ.filter (fun j : Fin (k + 1) ↦ j < i)).card : ℝ) = (k : ℝ) := by
      exact_mod_cast hcard
    linear_combination P i ^ 2 * hcard_real
  rw [hlhs]
  have hcongr : ∑ i : Fin (k + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ i < j),
      (z i - z j) ^ 2 * ∏ l ∈ (Finset.univ.erase i).erase j, z l ^ 2 =
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ i < j),
        ((P i ^ 2 + P j ^ 2) - 2 * σ * Q i j) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hij := (Finset.mem_filter.mp hj).2.ne
    have hPj : z i * Q i j = P j := by
      have h := hP_eq hij.symm; dsimp only [Q] at h ⊢; rwa [Finset.erase_right_comm] at h
    have hσ : z i * z j * Q i j = σ := by rw [mul_assoc, hP_eq hij, hσ_eq i]
    rw [Finset.prod_pow _ 2 z]
    calc (z i - z j) ^ 2 * Q i j ^ 2
        = (z i * Q i j) ^ 2 + (z j * Q i j) ^ 2 - 2 * (z i * z j * Q i j) * Q i j := by ring
      _ = P i ^ 2 + P j ^ 2 - 2 * σ * Q i j := by rw [hPj, hP_eq hij, hσ]; ring
  rw [hcongr]; simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; rw [hdiag]

/-! ### 2. Equation 2 (Eq. (3.3)) and Lemma 11 -/

/-- Equation 2 (Eq. (3.3)): exact invariance of the top-dimensional Newton quadratic form
under binomial parameter shift `α` and uniform coordinate translation `z + α e`. -/
theorem binomSymmMean_top_shift_newton_eq (α : ℝ) {k : ℕ} (hk : 2 ≤ k) (z : Fin (k + 1) → ℝ) :
    binomSymmMean α (k - 1) k z ^ 2 -
      binomSymmMean α (k - 1) (k - 1) z * binomSymmMean α (k - 1) (k + 1) z =
    elemSymmMean k (fun i ↦ z i + α) ^ 2 -
      elemSymmMean (k - 1) (fun i ↦ z i + α) * elemSymmMean (k + 1) (fun i ↦ z i + α) := by
  have hkm1 := binomSymmMean_self_eq_add_const α (by omega : k - 1 ≤ k + 1) z
  have hk0 : binomSymmMean α (k - 1) k z =
      (-α) * elemSymmMean (k - 1) (fun i ↦ z i + α) + elemSymmMean k (fun i ↦ z i + α) := by
    rw [binomSymmMean_eq_sum_add_const α (by omega) (by omega) z,
      show k - (k - 1) + 1 = 2 by omega, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, show k - (k - 1) - 0 = 1 by omega,
      pow_one, add_zero, show k - (k - 1) - 1 = 0 by omega, pow_zero, show k - 1 + 1 = k by omega,
      show Nat.choose (k - (k - 1)) 1 = 1 by rw [show k - (k - 1) = 1 by omega]; decide]
  have hk1 : binomSymmMean α (k - 1) (k + 1) z =
      (-α) ^ 2 * elemSymmMean (k - 1) (fun i ↦ z i + α) +
        2 * (-α) * elemSymmMean k (fun i ↦ z i + α) + elemSymmMean (k + 1) (fun i ↦ z i + α) := by
    rw [binomSymmMean_eq_sum_add_const α (by omega) le_rfl z,
      show k + 1 - (k - 1) + 1 = 3 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, show k + 1 - (k - 1) - 0 = 2 by omega,
      add_zero, Nat.cast_ofNat, show k + 1 - (k - 1) - 1 = 1 by omega, pow_one,
      show k - 1 + 1 = k by omega, show k + 1 - (k - 1) - 2 = 0 by omega, pow_zero,
      show k - 1 + 2 = k + 1 by omega,
      show Nat.choose (k + 1 - (k - 1)) 1 = 2 by rw [show k + 1 - (k - 1) = 2 by omega]; decide,
      show Nat.choose (k + 1 - (k - 1)) 2 = 1 by rw [show k + 1 - (k - 1) = 2 by omega]; decide]
  rw [hkm1, hk0, hk1]; ring

/-- Top-dimensional binomial Newton sum-of-squares identity (`k ≥ 2`, `s = k - 1`, `n = k + 1`). -/
theorem binomSymmMean_top_sum_sq (α : ℝ) {k : ℕ} (hk : 2 ≤ k) (z : Fin (k + 1) → ℝ) :
    (k : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 *
      (binomSymmMean α (k - 1) k z ^ 2 -
        binomSymmMean α (k - 1) (k - 1) z * binomSymmMean α (k - 1) (k + 1) z) =
    ∑ i : Fin (k + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ i < j),
      (z i - z j) ^ 2 * ∏ l ∈ (Finset.univ.erase i).erase j, (z l + α) ^ 2 := by
  rw [binomSymmMean_top_shift_newton_eq α hk z,
    elemSymmMean_top_newton_sum_sq hk (fun i ↦ z i + α)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (z i + α) - (z j + α) = z i - z j by ring]

/-- Explicit 10-term sum-of-squares specialization at `s = 3, k = 4, n = 5`. -/
theorem binomSymmMean_top_four_special (α : ℝ) (z : Fin 5 → ℝ) :
    100 * (binomSymmMean α 3 4 z ^ 2 - binomSymmMean α 3 3 z * binomSymmMean α 3 5 z) =
      (z 0 - z 1) ^ 2 * (z 2 + α) ^ 2 * (z 3 + α) ^ 2 * (z 4 + α) ^ 2 +
        (z 0 - z 2) ^ 2 * (z 1 + α) ^ 2 * (z 3 + α) ^ 2 * (z 4 + α) ^ 2 +
        (z 0 - z 3) ^ 2 * (z 1 + α) ^ 2 * (z 2 + α) ^ 2 * (z 4 + α) ^ 2 +
        (z 0 - z 4) ^ 2 * (z 1 + α) ^ 2 * (z 2 + α) ^ 2 * (z 3 + α) ^ 2 +
        (z 1 - z 2) ^ 2 * (z 0 + α) ^ 2 * (z 3 + α) ^ 2 * (z 4 + α) ^ 2 +
        (z 1 - z 3) ^ 2 * (z 0 + α) ^ 2 * (z 2 + α) ^ 2 * (z 4 + α) ^ 2 +
        (z 1 - z 4) ^ 2 * (z 0 + α) ^ 2 * (z 2 + α) ^ 2 * (z 3 + α) ^ 2 +
        (z 2 - z 3) ^ 2 * (z 0 + α) ^ 2 * (z 1 + α) ^ 2 * (z 4 + α) ^ 2 +
        (z 2 - z 4) ^ 2 * (z 0 + α) ^ 2 * (z 1 + α) ^ 2 * (z 3 + α) ^ 2 +
        (z 3 - z 4) ^ 2 * (z 0 + α) ^ 2 * (z 1 + α) ^ 2 * (z 2 + α) ^ 2 := by
  have h := binomSymmMean_top_sum_sq α (k := 4) (by omega) z
  norm_num only [Nat.reduceAdd, Nat.reduceSub] at h
  rw [h, Fin.sum_univ_five,
    show Finset.univ.filter (fun j : Fin 5 ↦ (0 : Fin 5) < j) = {1, 2, 3, 4} by decide,
    show Finset.univ.filter (fun j : Fin 5 ↦ (1 : Fin 5) < j) = {2, 3, 4} by decide,
    show Finset.univ.filter (fun j : Fin 5 ↦ (2 : Fin 5) < j) = {3, 4} by decide,
    show Finset.univ.filter (fun j : Fin 5 ↦ (3 : Fin 5) < j) = {4} by decide,
    show Finset.univ.filter (fun j : Fin 5 ↦ (4 : Fin 5) < j) = ∅ by decide]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty, add_zero]
  have hp3 : ∀ (i j a b c : Fin 5), (Finset.univ.erase i).erase j = {a, b, c} →
      a ≠ b → a ≠ c → b ≠ c → ∏ l ∈ (Finset.univ.erase i).erase j, (z l + α) ^ 2 =
        (z a + α) ^ 2 * (z b + α) ^ 2 * (z c + α) ^ 2 := by
    intro i j a b c heq hab hac hbc
    rw [heq, Finset.prod_insert (by simp [hab, hac]), Finset.prod_insert (by simp [hbc]),
      Finset.prod_singleton]; ring
  have hd : ∀ (i j a b c : Fin 5), (Finset.univ.erase i).erase j = {a, b, c} →
      a ≠ b → a ≠ c → b ≠ c →
      (z i - z j) ^ 2 * ∏ l ∈ (Finset.univ.erase i).erase j, (z l + α) ^ 2 =
        (z i - z j) ^ 2 * (z a + α) ^ 2 * (z b + α) ^ 2 * (z c + α) ^ 2 :=
    fun i j a b c heq hab hac hbc ↦ by rw [hp3 i j a b c heq hab hac hbc]; ring
  rw [hd 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide),
    hd 0 2 1 3 4 (by decide) (by decide) (by decide) (by decide),
    hd 0 3 1 2 4 (by decide) (by decide) (by decide) (by decide),
    hd 0 4 1 2 3 (by decide) (by decide) (by decide) (by decide),
    hd 1 2 0 3 4 (by decide) (by decide) (by decide) (by decide),
    hd 1 3 0 2 4 (by decide) (by decide) (by decide) (by decide),
    hd 1 4 0 2 3 (by decide) (by decide) (by decide) (by decide),
    hd 2 3 0 1 4 (by decide) (by decide) (by decide) (by decide),
    hd 2 4 0 1 3 (by decide) (by decide) (by decide) (by decide),
    hd 3 4 0 1 2 (by decide) (by decide) (by decide) (by decide)]; ring

/-- Lemma 11 (Eq. (3.1)): top-dimensional binomial Newton inequality
`S_{k - 1; k - 1}(z) S_{k + 1; k - 1}(z) ≤ S_{k; k - 1}(z)^2` (`k ≥ 2`, `z : Fin (k + 1) → ℝ`). -/
theorem binomSymmMean_top_mul_le_sq (α : ℝ) {k : ℕ} (hk : 2 ≤ k) (z : Fin (k + 1) → ℝ) :
    binomSymmMean α (k - 1) (k - 1) z * binomSymmMean α (k - 1) (k + 1) z ≤
      binomSymmMean α (k - 1) k z ^ 2 := by
  have hsum := binomSymmMean_top_sum_sq α hk z
  have hnonneg : 0 ≤ ∑ i : Fin (k + 1),
      ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ i < j),
        (z i - z j) ^ 2 * ∏ l ∈ (Finset.univ.erase i).erase j, (z l + α) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  linarith [nonneg_of_mul_nonneg_right (hsum ▸ hnonneg)
    (show (0 : ℝ) < (k : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 by positivity)]

/-- Exact equality characterization in Lemma 11: equality holds iff all
coordinates of `z` coincide, both sides vanish simultaneously, or consecutive ratios equal `-α`. -/
theorem binomSymmMean_top_mul_eq_sq_iff (α : ℝ) {k : ℕ} (hk : 2 ≤ k) (z : Fin (k + 1) → ℝ) :
    binomSymmMean α (k - 1) (k - 1) z * binomSymmMean α (k - 1) (k + 1) z =
      binomSymmMean α (k - 1) k z ^ 2 ↔
      (∀ i j : Fin (k + 1), z i = z j) ∨
        (binomSymmMean α (k - 1) k z = 0 ∧
          binomSymmMean α (k - 1) (k - 1) z * binomSymmMean α (k - 1) (k + 1) z = 0) ∨
        (binomSymmMean α (k - 1) (k - 1) z ≠ 0 ∧ binomSymmMean α (k - 1) k z ≠ 0 ∧
          binomSymmMean α (k - 1) k z / binomSymmMean α (k - 1) (k - 1) z = -α ∧
          binomSymmMean α (k - 1) (k + 1) z / binomSymmMean α (k - 1) k z = -α) := by
  constructor
  · intro heq
    have hsum0 : ∑ i : Fin (k + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ i < j),
        (z i - z j) ^ 2 * ∏ l ∈ (Finset.univ.erase i).erase j, (z l + α) ^ 2 = 0 := by
      rw [← binomSymmMean_top_sum_sq α hk z, heq]; ring
    have hterm0 : ∀ a b : Fin (k + 1), a ≠ b →
        (z a - z b) ^ 2 * ∏ l ∈ (Finset.univ.erase a).erase b, (z l + α) ^ 2 = 0 := by
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
        at hsum0
      have hlt0 : ∀ i j : Fin (k + 1), i < j →
          (z i - z j) ^ 2 * ∏ l ∈ (Finset.univ.erase i).erase j, (z l + α) ^ 2 = 0 :=
        fun i j hij ↦ by
          have hi := hsum0 i (Finset.mem_univ i)
          rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)] at hi
          exact hi j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)
      intro a b hab
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact hlt0 a b hlt
      · exact absurd rfl hab
      · have h := hlt0 b a hgt; rw [Finset.erase_right_comm] at h; linear_combination h
    by_cases htwo : ∃ i₀ j₀ : Fin (k + 1), i₀ ≠ j₀ ∧ z i₀ = -α ∧ z j₀ = -α
    · right
      rcases htwo with ⟨i₀, j₀, hij₀, hzi₀, hzj₀⟩
      let T : Finset (Fin (k + 1)) := (Finset.univ.erase i₀).erase j₀
      have hT_card : T.card = k - 1 := by
        have hmem := Finset.mem_erase.mpr ⟨hij₀.symm, Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]; omega
      have hxT : ∀ l ∉ T, z l = -α := fun l hl ↦ by
        simp only [T, Finset.mem_erase, Finset.mem_univ, and_true, not_and, not_not] at hl
        by_cases hlj : l = j₀; · rwa [hlj]
        · rw [hl hlj, hzi₀]
      have hkm1 := binomSymmMean_eq_of_compl_eq_neg α le_rfl (by omega) hT_card hxT
      have hk0 := binomSymmMean_eq_of_compl_eq_neg α (by omega : k - 1 ≤ k) (by omega) hT_card hxT
      have hk1 := binomSymmMean_eq_of_compl_eq_neg α (by omega : k - 1 ≤ k + 1) le_rfl hT_card hxT
      rw [Nat.sub_self, pow_zero, one_mul] at hkm1
      rw [show k - (k - 1) = 1 by omega, pow_one] at hk0
      rw [show k + 1 - (k - 1) = 2 by omega] at hk1
      by_cases hS0 : binomSymmMean α (k - 1) k z = 0
      · exact Or.inl ⟨hS0, by rw [heq, hS0]; norm_num⟩
      · right
        have hkm1_ne : binomSymmMean α (k - 1) (k - 1) z ≠ 0 := by
          intro h0; rw [hkm1, div_eq_zero_iff] at h0
          rcases h0 with hP0 | hC0
          · rw [hk0, hP0, mul_zero, zero_div] at hS0; exact hS0 rfl
          · exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne' hC0
        exact ⟨hkm1_ne, hS0,
          div_eq_of_eq_mul hkm1_ne (by rw [hk0, hkm1]; ring),
          div_eq_of_eq_mul hS0 (by rw [hk1, hk0]; ring)⟩
    · left
      have hpair_eq : ∀ a b : Fin (k + 1), a ≠ b →
          (∀ l ∈ (Finset.univ.erase a).erase b, z l ≠ -α) → z a = z b := fun a b hab hall ↦ by
        rcases mul_eq_zero.mp (hterm0 a b hab) with hsq0 | hprod0
        · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
        · exfalso; rcases Finset.prod_eq_zero_iff.mp hprod0 with ⟨l, hl, hzl⟩
          exact hall l hl (sub_eq_zero.mp (sq_eq_zero_iff.mp (by simpa using hzl)))
      by_cases hone : ∃ l₁ : Fin (k + 1), z l₁ = -α
      · rcases hone with ⟨l₁, hzl₁⟩
        have hall_l₁ : ∀ a : Fin (k + 1), z l₁ = z a := fun a ↦ by
          rcases eq_or_ne l₁ a with rfl | hne; · rfl
          · refine hpair_eq l₁ a hne fun l hl hzl ↦ ?_
            exact htwo ⟨l₁, l, (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1.symm, hzl₁, hzl⟩
        intro i j; rw [← hall_l₁ i, ← hall_l₁ j]
      · push Not at hone
        intro i j; rcases eq_or_ne i j with rfl | hne; · rfl
        · exact hpair_eq i j hne fun l _ ↦ hone l
  · rintro (hconst | ⟨hS0, hprod0⟩ | ⟨hkm1_ne, hk0_ne, hr1, hr2⟩)
    · set i₀ : Fin (k + 1) := ⟨0, by omega⟩
      have hx_eq : z = fun _ : Fin (k + 1) ↦ z i₀ := funext fun j ↦ hconst j i₀
      rw [hx_eq, binomSymmMean_const α le_rfl (by omega),
        binomSymmMean_const α (by omega : k - 1 ≤ k + 1) le_rfl,
        binomSymmMean_const α (by omega : k - 1 ≤ k) (by omega), Nat.sub_self, pow_zero, mul_one,
        show k + 1 - (k - 1) = 2 by omega, show k - (k - 1) = 1 by omega, pow_one]; ring
    · rw [hprod0, hS0]; norm_num
    · rw [(div_eq_iff hk0_ne).mp hr2, (div_eq_iff hkm1_ne).mp hr1]; ring

end Papers.arxiv_2410_13913

end
