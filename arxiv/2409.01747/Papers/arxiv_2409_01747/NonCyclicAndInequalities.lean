module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yisheng Song, "Positive definiteness of a
   class of cyclic symmetric tensors", arXiv:2409.01747, https://arxiv.org/abs/2409.01747.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01747.CyclicSymmetricTheorems

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Cyclic 4th-Order 3-Dimensional Tensors and Ternary Quartic Inequalities (`thm:46`–`cor:48`)

Positive-definiteness theorems for non-cyclic symmetric 4th-order 3-dimensional tensors
(`thm:46`, `rem:41`), union and interval counterexamples (`rem:41`, `rem:42`), and ternary quartic
homogeneous polynomial inequalities (`cor:47`, `cor:48`) in Section 4 of `arXiv:2409.01747`.

## Main declarations

* `thm46_posDef`: non-cyclic positive definiteness on `(-7 / 12, -1 / 4]` and `[-1 / 4, -1 / 6]`
  (`thm:46`).
* `rem41_posDef`, `rem41_union_counterexamples`, `rem41_union_tensor_counterexample`,
  `rem41_15_14_14_pos`, `rem41_46d3_14_14_pos` (`rem:41`).
* `rem42_noncyclic_counterexample`, `rem42_noncyclic_tensor_counterexample` (`rem:42`).
* `cor47_part1`–`cor47_part6`, `cor47_part1_refl`–`cor47_part6_refl` (`cor:47`).
* `cor48_part1`, `cor48_part3`–`cor48_part6`, `cor48_part1_refl`,
  `cor48_part3_refl`–`cor48_part6_refl` (`cor:48`; item `(ii)` is absent in source).

## Source correspondence (`main.tex`, `arXiv:2409.01747`)

* `thm:46` (`L386-467`): `thm46_posDef`.
* `rem:41` (`L469-476`): `rem41_posDef`, `rem41_union_counterexamples`,
  `rem41_union_tensor_counterexample`, `rem41_15_14_14_pos`, `rem41_46d3_14_14_pos`.
* `rem:42` (`L478-480`): `rem42_noncyclic_counterexample`, `rem42_noncyclic_tensor_counterexample`.
* `cor:47` (`L486-497`): `cor47_part1`–`cor47_part6`, `cor47_part1_refl`–`cor47_part6_refl`.
* `cor:48` (`L498-507`): `cor48_part1`, `cor48_part3`–`cor48_part6`,
  `cor48_part1_refl`, `cor48_part3_refl`–`cor48_part6_refl`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_01747

open CubicTensor

/-! ### Helper Reductions and Sign-Pattern Positivity -/

section Helpers

private lemma triple_ne_zero_iff {x₁ x₂ x₃ : ℝ} :
    (x₁, x₂, x₃) ≠ (0, 0, 0) ↔ x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0 := by
  rw [ne_eq, Prod.mk.injEq, Prod.mk.injEq]; tauto

private lemma triple_ne_zero_refl {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    x₁ ≠ 0 ∨ x₃ ≠ 0 ∨ x₂ ≠ 0 := by
  have := triple_ne_zero_iff.mp hx; tauto

private lemma nonzero_fin3_vec {x : Fin 3 → ℝ} (hx : x ≠ 0) : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
  by_contra h; push Not at h
  exact hx (funext fun i ↦ by fin_cases i <;> first | exact h.1 | exact h.2.1 | exact h.2.2)

private lemma noncyclic_homogForm_cases {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (hc1 : T ![0, 1, 1, 1] = T ![1, 2, 2, 2] ∧ T ![1, 2, 2, 2] = T ![0, 0, 0, 2])
    (hc2 : T ![0, 0, 0, 1] = T ![0, 2, 2, 2] ∧ T ![0, 2, 2, 2] = T ![1, 1, 1, 2])
    (hpair : ∀ i j : Fin 3, i ≠ j → |T ![i, i, i, j]| = 1 ∧ T ![i, i, i, i] = 1 ∧
      T ![i, i, j, j] = 1 ∧ T ![i, j, j, j] * T ![i, i, i, j] = -1) :
    (∀ x : Fin 3 → ℝ, T.homogForm x =
      ternaryQuartic (12 * (1 - T ![0, 0, 1, 2])) (12 * (1 - T ![0, 1, 1, 2]))
        (12 * (1 - T ![0, 1, 2, 2])) (x 0) (x 1) (x 2)) ∨
    (∀ x : Fin 3 → ℝ, T.homogForm x =
      ternaryQuartic (12 * (1 - T ![0, 0, 1, 2])) (12 * (1 - T ![0, 1, 2, 2]))
        (12 * (1 - T ![0, 1, 1, 2])) (x 0) (x 2) (x 1)) := by
  obtain ⟨habs, ha0, h01, hprod⟩ := hpair 0 1 (by decide)
  have ha1 : T ![1, 1, 1, 1] = 1 := (hpair 1 0 (by decide)).2.1
  have ha2 : T ![2, 2, 2, 2] = 1 := (hpair 2 0 (by decide)).2.1
  have h02 : T ![0, 0, 2, 2] = 1 := (hpair 0 2 (by decide)).2.2.1
  have h12 : T ![1, 1, 2, 2] = 1 := (hpair 1 2 (by decide)).2.2.1
  rcases abs_eq zero_le_one |>.mp habs with h01s | h01s
  · right; rw [h01s, mul_one] at hprod
    have h02s := hc2.1.symm.trans h01s; have h12s := hc2.2.symm.trans h02s
    have h2s := hc1.1.symm.trans hprod; have h002s := hc1.2.symm.trans h2s
    intro x; rw [isSymm4_homogForm_three hT, ternaryQuartic_def]
    rw [ha0, ha1, ha2, h01, h02, h12, h01s, hprod, h02s, h12s, h2s, h002s]; ring
  · left; rw [h01s, mul_neg_one, neg_eq_iff_eq_neg, neg_neg] at hprod
    have h02s := hc2.1.symm.trans h01s; have h12s := hc2.2.symm.trans h02s
    have h2s := hc1.1.symm.trans hprod; have h002s := hc1.2.symm.trans h2s
    intro x; rw [isSymm4_homogForm_three hT, ternaryQuartic_def]
    rw [ha0, ha1, ha2, h01, h02, h12, h01s, hprod, h02s, h12s, h2s, h002s]; ring

private lemma ternaryQuartic_sub_eq (a b c A B C x₁ x₂ x₃ : ℝ) :
    ternaryQuartic a b c x₁ x₂ x₃ - ternaryQuartic A B C x₁ x₂ x₃ =
      (A - a) * (x₁ ^ 2 * x₂ * x₃) + (B - b) * (x₁ * x₂ ^ 2 * x₃) +
        (C - c) * (x₁ * x₂ * x₃ ^ 2) := by
  rw [ternaryQuartic_def, ternaryQuartic_def]; ring

private lemma pair_sign_cases {x₁ x₂ x₃ : ℝ} (h₁ : x₁ ≠ 0) (h₂ : x₂ ≠ 0) (h₃ : x₃ ≠ 0) :
    (0 < x₂ * x₃ ∧ 0 < x₁ * x₃ ∧ 0 < x₁ * x₂) ∨
    (0 < x₂ * x₃ ∧ x₁ * x₃ < 0 ∧ x₁ * x₂ < 0) ∨
    (0 < x₁ * x₃ ∧ x₁ * x₂ < 0 ∧ x₂ * x₃ < 0) ∨
    (0 < x₁ * x₂ ∧ x₂ * x₃ < 0 ∧ x₁ * x₃ < 0) := by
  have p23 := mul_ne_zero h₂ h₃; have p13 := mul_ne_zero h₁ h₃; have p12 := mul_ne_zero h₁ h₂
  have hprod : 0 < (x₂ * x₃) * (x₁ * x₃) * (x₁ * x₂) := by
    have hsq : 0 < (x₁ * x₂ * x₃) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero h₁ h₂) h₃)
    linarith [show (x₂ * x₃) * (x₁ * x₃) * (x₁ * x₂) = (x₁ * x₂ * x₃) ^ 2 by ring]
  rcases lt_or_gt_of_ne p23 with h23 | h23 <;> rcases lt_or_gt_of_ne p13 with h13 | h13 <;>
    rcases lt_or_gt_of_ne p12 with h12 | h12
  · exfalso; nlinarith [mul_pos_of_neg_of_neg h23 h13]
  · exact Or.inr (Or.inr (Or.inr ⟨h12, h23, h13⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨h13, h12, h23⟩))
  · exfalso; nlinarith [mul_pos h13 h12]
  · exact Or.inr (Or.inl ⟨h23, h13, h12⟩)
  · exfalso; nlinarith [mul_pos h23 h12]
  · exfalso; nlinarith [mul_pos h23 h13]
  · exact Or.inl ⟨h23, h13, h12⟩

private lemma ternaryQuartic_pos_of_pos_neg_neg {a b c A B C x₁ x₂ x₃ : ℝ}
    (ha : a ≤ A) (hb : B ≤ b) (hc : C ≤ c)
    (h23 : 0 < x₂ * x₃) (h13 : x₁ * x₃ < 0) (h12 : x₁ * x₂ < 0)
    (hpos : 0 < ternaryQuartic A B C x₁ x₂ x₃) : 0 < ternaryQuartic a b c x₁ x₂ x₃ := by
  have hd := ternaryQuartic_sub_eq a b c A B C x₁ x₂ x₃
  have t1 : 0 ≤ (A - a) * (x₁ ^ 2 * x₂ * x₃) := mul_nonneg (sub_nonneg.mpr ha)
    (by linear_combination x₁ ^ 2 * h23.le)
  have t2 : 0 ≤ (B - b) * (x₁ * x₂ ^ 2 * x₃) := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hb)
    (by linear_combination x₂ ^ 2 * h13.le)
  have t3 : 0 ≤ (C - c) * (x₁ * x₂ * x₃ ^ 2) := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hc)
    (by linear_combination x₃ ^ 2 * h12.le)
  linarith

private lemma ternaryQuartic_pos_of_mem_Ico {a b c x₁ x₂ x₃ : ℝ}
    (ha : a ∈ Set.Ico 15 19) (hb : b ∈ Set.Ico 15 19) (hc : c ∈ Set.Ico 15 19)
    (hx : x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0) : 0 < ternaryQuartic a b c x₁ x₂ x₃ := by
  by_cases hz : x₁ = 0 ∨ x₂ = 0 ∨ x₃ = 0
  · have hzero : x₁ * x₂ * x₃ = 0 := by rcases hz with rfl | rfl | rfl <;> simp
    rw [show ternaryQuartic a b c x₁ x₂ x₃ = ternaryQuartic 15 15 15 x₁ x₂ x₃ by
      rw [ternaryQuartic_def, ternaryQuartic_def, hzero]; ring]
    exact ternaryQuartic_15_pos hx
  · push Not at hz
    rcases pair_sign_cases hz.1 hz.2.1 hz.2.2 with
      ⟨h23, h13, h12⟩ | ⟨h23, h13, h12⟩ | ⟨h13, h12, h23⟩ | ⟨h12, h23, h13⟩
    · have hd := ternaryQuartic_sub_eq a b c 19 19 19 x₁ x₂ x₃
      have ht1 : 0 < (19 - a) * (x₁ ^ 2 * x₂ * x₃) := mul_pos (sub_pos.mpr ha.2)
        (by rw [show x₁ ^ 2 * x₂ * x₃ = x₁ ^ 2 * (x₂ * x₃) by ring]
            exact mul_pos (sq_pos_of_ne_zero hz.1) h23)
      have ht2 : 0 < (19 - b) * (x₁ * x₂ ^ 2 * x₃) := mul_pos (sub_pos.mpr hb.2)
        (by rw [show x₁ * x₂ ^ 2 * x₃ = x₂ ^ 2 * (x₁ * x₃) by ring]
            exact mul_pos (sq_pos_of_ne_zero hz.2.1) h13)
      have ht3 : 0 < (19 - c) * (x₁ * x₂ * x₃ ^ 2) := mul_pos (sub_pos.mpr hc.2)
        (by rw [show x₁ * x₂ * x₃ ^ 2 = x₃ ^ 2 * (x₁ * x₂) by ring]
            exact mul_pos (sq_pos_of_ne_zero hz.2.2) h12)
      linarith [ternaryQuartic_19_19_19_nonneg x₁ x₂ x₃]
    · exact ternaryQuartic_pos_of_pos_neg_neg ha.2.le hb.1 hc.1 h23 h13 h12
        (ternaryQuartic_19_15_15_pos hx)
    · rw [ternaryQuartic_cyclic]
      exact ternaryQuartic_pos_of_pos_neg_neg hb.2.le hc.1 ha.1
        (mul_comm x₁ x₃ ▸ h13) (mul_comm x₁ x₂ ▸ h12) h23 (ternaryQuartic_19_15_15_pos (by tauto))
    · rw [ternaryQuartic_cyclic, ternaryQuartic_cyclic]
      exact ternaryQuartic_pos_of_pos_neg_neg hc.2.le ha.1 hb.1
        (mul_comm x₁ x₂ ▸ h12) (mul_comm x₂ x₃ ▸ h23) (mul_comm x₁ x₃ ▸ h13)
        (ternaryQuartic_19_15_15_pos (by tauto))

private lemma ternaryQuartic_pos_of_mem_Icc {a b c x₁ x₂ x₃ : ℝ}
    (ha : a ∈ Set.Icc 14 (46 / 3)) (hb : b ∈ Set.Icc 14 (46 / 3))
    (hc : c ∈ Set.Icc 14 (46 / 3)) (hx : x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0) :
    0 < ternaryQuartic a b c x₁ x₂ x₃ := by
  by_cases hz : x₁ = 0 ∨ x₂ = 0 ∨ x₃ = 0
  · have hzero : x₁ * x₂ * x₃ = 0 := by rcases hz with rfl | rfl | rfl <;> simp
    rw [show ternaryQuartic a b c x₁ x₂ x₃ = ternaryQuartic 14 14 14 x₁ x₂ x₃ by
      rw [ternaryQuartic_def, ternaryQuartic_def, hzero]; ring]
    exact ternaryQuartic_14_pos hx
  · push Not at hz
    rcases pair_sign_cases hz.1 hz.2.1 hz.2.2 with
      ⟨h23, h13, h12⟩ | ⟨h23, h13, h12⟩ | ⟨h13, h12, h23⟩ | ⟨h12, h23, h13⟩
    · have hd := ternaryQuartic_sub_eq a b c (46 / 3) (46 / 3) (46 / 3) x₁ x₂ x₃
      have ht1 : 0 ≤ (46 / 3 - a) * (x₁ ^ 2 * x₂ * x₃) := mul_nonneg (sub_nonneg.mpr ha.2)
        (by rw [show x₁ ^ 2 * x₂ * x₃ = x₁ ^ 2 * (x₂ * x₃) by ring]
            exact mul_nonneg (sq_nonneg x₁) h23.le)
      have ht2 : 0 ≤ (46 / 3 - b) * (x₁ * x₂ ^ 2 * x₃) := mul_nonneg (sub_nonneg.mpr hb.2)
        (by rw [show x₁ * x₂ ^ 2 * x₃ = x₂ ^ 2 * (x₁ * x₃) by ring]
            exact mul_nonneg (sq_nonneg x₂) h13.le)
      have ht3 : 0 ≤ (46 / 3 - c) * (x₁ * x₂ * x₃ ^ 2) := mul_nonneg (sub_nonneg.mpr hc.2)
        (by rw [show x₁ * x₂ * x₃ ^ 2 = x₃ ^ 2 * (x₁ * x₂) by ring]
            exact mul_nonneg (sq_nonneg x₃) h12.le)
      linarith [ternaryQuartic_46d3_pos hx]
    · exact ternaryQuartic_pos_of_pos_neg_neg ha.2 hb.1 hc.1 h23 h13 h12
        (ternaryQuartic_46d3_14_14_pos hx)
    · rw [ternaryQuartic_cyclic]
      exact ternaryQuartic_pos_of_pos_neg_neg hb.2 hc.1 ha.1
        (mul_comm x₁ x₃ ▸ h13) (mul_comm x₁ x₂ ▸ h12) h23
        (ternaryQuartic_46d3_14_14_pos (by tauto))
    · rw [ternaryQuartic_cyclic, ternaryQuartic_cyclic]
      exact ternaryQuartic_pos_of_pos_neg_neg hc.2 ha.1 hb.1
        (mul_comm x₁ x₂ ▸ h12) (mul_comm x₂ x₃ ▸ h23) (mul_comm x₁ x₃ ▸ h13)
        (ternaryQuartic_46d3_14_14_pos (by tauto))

private def nonCyclicTestTensor (e₀ e₁ e₂ : ℝ) : CubicTensor 4 3 ℝ := fun idx ↦
  match countModeIdx idx 0, countModeIdx idx 1, countModeIdx idx 2 with
  | 4, 0, 0 => 1 | 0, 4, 0 => 1 | 0, 0, 4 => 1
  | 2, 2, 0 => 1 | 2, 0, 2 => 1 | 0, 2, 2 => 1
  | 3, 1, 0 => -1 | 0, 3, 1 => -1 | 1, 0, 3 => -1
  | 1, 3, 0 => 1 | 0, 1, 3 => 1 | 3, 0, 1 => 1
  | 2, 1, 1 => e₀ | 1, 2, 1 => e₁ | 1, 1, 2 => e₂ | _, _, _ => 0

private lemma nonCyclicTestTensor_isSymmetric (e₀ e₁ e₂ : ℝ) :
    (nonCyclicTestTensor e₀ e₁ e₂).IsSymmetric := fun π idx ↦ by simp [nonCyclicTestTensor]

private lemma nonCyclicTestTensor_conds (e₀ e₁ e₂ : ℝ) :
    nonCyclicTestTensor e₀ e₁ e₂ ![0, 1, 1, 1] = nonCyclicTestTensor e₀ e₁ e₂ ![1, 2, 2, 2] ∧
    nonCyclicTestTensor e₀ e₁ e₂ ![1, 2, 2, 2] = nonCyclicTestTensor e₀ e₁ e₂ ![0, 0, 0, 2] ∧
    nonCyclicTestTensor e₀ e₁ e₂ ![0, 0, 0, 1] = nonCyclicTestTensor e₀ e₁ e₂ ![0, 2, 2, 2] ∧
    nonCyclicTestTensor e₀ e₁ e₂ ![0, 2, 2, 2] = nonCyclicTestTensor e₀ e₁ e₂ ![1, 1, 1, 2] ∧
    nonCyclicTestTensor e₀ e₁ e₂ ![0, 0, 1, 2] = e₀ ∧
    nonCyclicTestTensor e₀ e₁ e₂ ![0, 1, 1, 2] = e₁ ∧
    nonCyclicTestTensor e₀ e₁ e₂ ![0, 1, 2, 2] = e₂ ∧
    (∀ i j : Fin 3, i ≠ j →
      |nonCyclicTestTensor e₀ e₁ e₂ ![i, i, i, j]| = 1 ∧
      nonCyclicTestTensor e₀ e₁ e₂ ![i, i, i, i] = 1 ∧
      nonCyclicTestTensor e₀ e₁ e₂ ![i, i, j, j] = 1 ∧
      nonCyclicTestTensor e₀ e₁ e₂ ![i, j, j, j] *
        nonCyclicTestTensor e₀ e₁ e₂ ![i, i, i, j] = -1) := by
  have hc : ∀ idx : Fin 4 → Fin 3, ∀ k : Fin 3,
      countModeIdx idx k = (if idx 0 = k then 1 else 0) + (if idx 1 = k then 1 else 0) +
        (if idx 2 = k then 1 else 0) + (if idx 3 = k then 1 else 0) := fun idx k ↦ by
    simp only [countModeIdx_def, Fin.sum_univ_four, add_assoc]
  refine ⟨by simp [nonCyclicTestTensor, hc], by simp [nonCyclicTestTensor, hc],
    by simp [nonCyclicTestTensor, hc], by simp [nonCyclicTestTensor, hc],
    by simp [nonCyclicTestTensor, hc], by simp [nonCyclicTestTensor, hc],
    by simp [nonCyclicTestTensor, hc], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [nonCyclicTestTensor, hc]⟩

private lemma nonCyclicTestTensor_homogForm (e₀ e₁ e₂ x₁ x₂ x₃ : ℝ) :
    (nonCyclicTestTensor e₀ e₁ e₂).homogForm ![x₁, x₂, x₃] =
      ternaryQuartic (12 * (1 - e₀)) (12 * (1 - e₁)) (12 * (1 - e₂)) x₁ x₂ x₃ := by
  have hc := nonCyclicTestTensor_conds e₀ e₁ e₂
  have hc' : nonCyclicTestTensor e₀ e₁ e₂ ![0, 1, 1, 1] = 1 ∧
      nonCyclicTestTensor e₀ e₁ e₂ ![0, 0, 0, 1] = -1 := by
    have hsum : ∀ idx : Fin 4 → Fin 3, ∀ k : Fin 3,
        countModeIdx idx k = (if idx 0 = k then 1 else 0) + (if idx 1 = k then 1 else 0) +
          (if idx 2 = k then 1 else 0) + (if idx 3 = k then 1 else 0) := fun idx k ↦ by
      simp only [countModeIdx_def, Fin.sum_univ_four, add_assoc]
    constructor <;> simp [nonCyclicTestTensor, hsum]
  rw [isSymm4_homogForm_three (nonCyclicTestTensor_isSymmetric e₀ e₁ e₂), ternaryQuartic_def]
  have hp01 := hc.2.2.2.2.2.2.2 0 1 (by decide); have hp10 := hc.2.2.2.2.2.2.2 1 0 (by decide)
  have hp20 := hc.2.2.2.2.2.2.2 2 0 (by decide); have hp02 := hc.2.2.2.2.2.2.2 0 2 (by decide)
  have hp12 := hc.2.2.2.2.2.2.2 1 2 (by decide)
  have h1222 := hc.1.symm.trans hc'.1; have h0002 := hc.2.1.symm.trans h1222
  have h0222 := hc.2.2.1.symm.trans hc'.2; have h1112 := hc.2.2.2.1.symm.trans h0222
  rw [hp01.2.1, hp10.2.1, hp20.2.1, hp01.2.2.1, hp02.2.2.1, hp12.2.2.1,
    hc'.1, hc'.2, h1222, h0002, h0222, h1112, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1]
  change _ = _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma ineq_of_ternaryQuartic_pos {a b c x₁ x₂ x₃ : ℝ}
    (h : 0 < ternaryQuartic a b c x₁ x₂ x₃) :
    (x₁ + x₂ + x₃) ^ 4 > 8 * (x₁ ^ 3 * x₂ + x₁ * x₃ ^ 3 + x₂ ^ 3 * x₃) +
      x₁ * x₂ * x₃ * (a * x₁ + b * x₂ + c * x₃) := by
  rw [ternaryQuartic_def] at h; linarith

private lemma ineq_refl_of_ternaryQuartic_pos {a b c x₁ x₂ x₃ : ℝ}
    (h : 0 < ternaryQuartic a c b x₁ x₃ x₂) :
    (x₁ + x₂ + x₃) ^ 4 > 8 * (x₁ * x₂ ^ 3 + x₁ ^ 3 * x₃ + x₂ * x₃ ^ 3) +
      x₁ * x₂ * x₃ * (a * x₁ + b * x₂ + c * x₃) := by
  rw [← ternaryQuarticRefl_eq, ternaryQuarticRefl_def] at h; linarith

private lemma cor47_strict_of_mem_Ico {k x₁ x₂ x₃ : ℝ} (hk : k ∈ Set.Ico (41 / 3) 19)
    (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    (x₁ + x₂ + x₃) ^ 4 > 8 * (x₁ ^ 3 * x₂ + x₁ * x₃ ^ 3 + x₂ ^ 3 * x₃) +
      k * x₁ * x₂ * x₃ * (x₁ + x₂ + x₃) := by
  have hpos := ternaryQuartic_diag_pos_of_mem_Ico hk (triple_ne_zero_iff.mp hx)
  rw [ternaryQuartic_def] at hpos; linarith

private lemma cor47_strict_refl_of_mem_Ico {k x₁ x₂ x₃ : ℝ} (hk : k ∈ Set.Ico (41 / 3) 19)
    (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    (x₁ + x₂ + x₃) ^ 4 > 8 * (x₁ * x₂ ^ 3 + x₁ ^ 3 * x₃ + x₂ * x₃ ^ 3) +
      k * x₁ * x₂ * x₃ * (x₁ + x₂ + x₃) := by
  have h := ineq_refl_of_ternaryQuartic_pos (ternaryQuartic_diag_pos_of_mem_Ico
    (a := k) (x₁ := x₁) (x₂ := x₃) (x₃ := x₂) hk (triple_ne_zero_refl hx))
  linarith [show x₁ * x₂ * x₃ * (k * x₁ + k * x₂ + k * x₃) =
    k * x₁ * x₂ * x₃ * (x₁ + x₂ + x₃) by ring]

end Helpers

/-! ### Non-Cyclic Positive Definiteness (`thm:46`, `rem:41`) -/

private lemma thm46_posDef_part1_aux {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (hc1 : T ![0, 1, 1, 1] = T ![1, 2, 2, 2] ∧ T ![1, 2, 2, 2] = T ![0, 0, 0, 2])
    (hc2 : T ![0, 0, 0, 1] = T ![0, 2, 2, 2] ∧ T ![0, 2, 2, 2] = T ![1, 1, 1, 2])
    (hpair : ∀ i j : Fin 3, i ≠ j → |T ![i, i, i, j]| = 1 ∧ T ![i, i, i, i] = 1 ∧
      T ![i, i, j, j] = 1 ∧ T ![i, j, j, j] * T ![i, i, i, j] = -1)
    (he₀ : T ![0, 0, 1, 2] ∈ Set.Ioc (-(7 / 12 : ℝ)) (-(1 / 4 : ℝ)))
    (he₁ : T ![0, 1, 1, 2] ∈ Set.Ioc (-(7 / 12 : ℝ)) (-(1 / 4 : ℝ)))
    (he₂ : T ![0, 1, 2, 2] ∈ Set.Ioc (-(7 / 12 : ℝ)) (-(1 / 4 : ℝ))) : T.IsPosDef := by
  intro x hx; have hx' := nonzero_fin3_vec hx
  have ha : 12 * (1 - T ![0, 0, 1, 2]) ∈ Set.Ico 15 19 := ⟨by linarith [he₀.2], by linarith [he₀.1]⟩
  have hb : 12 * (1 - T ![0, 1, 1, 2]) ∈ Set.Ico 15 19 := ⟨by linarith [he₁.2], by linarith [he₁.1]⟩
  have hc : 12 * (1 - T ![0, 1, 2, 2]) ∈ Set.Ico 15 19 := ⟨by linarith [he₂.2], by linarith [he₂.1]⟩
  rcases noncyclic_homogForm_cases hT hc1 hc2 hpair with hform | hform
  · rw [hform x]; exact ternaryQuartic_pos_of_mem_Ico ha hb hc hx'
  · rw [hform x]; exact ternaryQuartic_pos_of_mem_Ico ha hc hb (by tauto)

private lemma rem41_posDef_part2_aux {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (hc1 : T ![0, 1, 1, 1] = T ![1, 2, 2, 2] ∧ T ![1, 2, 2, 2] = T ![0, 0, 0, 2])
    (hc2 : T ![0, 0, 0, 1] = T ![0, 2, 2, 2] ∧ T ![0, 2, 2, 2] = T ![1, 1, 1, 2])
    (hpair : ∀ i j : Fin 3, i ≠ j → |T ![i, i, i, j]| = 1 ∧ T ![i, i, i, i] = 1 ∧
      T ![i, i, j, j] = 1 ∧ T ![i, j, j, j] * T ![i, i, i, j] = -1)
    (he₀ : T ![0, 0, 1, 2] ∈ Set.Icc (-(5 / 18 : ℝ)) (-(1 / 6 : ℝ)))
    (he₁ : T ![0, 1, 1, 2] ∈ Set.Icc (-(5 / 18 : ℝ)) (-(1 / 6 : ℝ)))
    (he₂ : T ![0, 1, 2, 2] ∈ Set.Icc (-(5 / 18 : ℝ)) (-(1 / 6 : ℝ))) : T.IsPosDef := by
  intro x hx; have hx' := nonzero_fin3_vec hx
  have ha : 12 * (1 - T ![0, 0, 1, 2]) ∈ Set.Icc 14 (46 / 3) :=
    ⟨by linarith [he₀.2], by linarith [he₀.1]⟩
  have hb : 12 * (1 - T ![0, 1, 1, 2]) ∈ Set.Icc 14 (46 / 3) :=
    ⟨by linarith [he₁.2], by linarith [he₁.1]⟩
  have hc : 12 * (1 - T ![0, 1, 2, 2]) ∈ Set.Icc 14 (46 / 3) :=
    ⟨by linarith [he₂.2], by linarith [he₂.1]⟩
  rcases noncyclic_homogForm_cases hT hc1 hc2 hpair with hform | hform
  · rw [hform x]; exact ternaryQuartic_pos_of_mem_Icc ha hb hc hx'
  · rw [hform x]; exact ternaryQuartic_pos_of_mem_Icc ha hc hb (by tauto)

section NonCyclicTheorems

/-- Theorem 4.6 (`\label{thm:46}`, `main.tex:386-467`): positive definiteness of a 4th-order
3-dimensional non-cyclic symmetric tensor when `(t_{1123}, t_{1223}, t_{1233})` all lie in
`(-(7 / 12), -(1 / 4)]` (part (i)) or all lie in `[-(1 / 4), -(1 / 6)]` (part (ii)). -/
theorem thm46_posDef {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (hc1 : T ![0, 1, 1, 1] = T ![1, 2, 2, 2] ∧ T ![1, 2, 2, 2] = T ![0, 0, 0, 2])
    (hc2 : T ![0, 0, 0, 1] = T ![0, 2, 2, 2] ∧ T ![0, 2, 2, 2] = T ![1, 1, 1, 2])
    (hpair : ∀ i j : Fin 3, i ≠ j → |T ![i, i, i, j]| = 1 ∧ T ![i, i, i, i] = 1 ∧
      T ![i, i, j, j] = 1 ∧ T ![i, j, j, j] * T ![i, i, i, j] = -1) :
    (T ![0, 0, 1, 2] ∈ Set.Ioc (-(7 / 12 : ℝ)) (-(1 / 4 : ℝ)) →
      T ![0, 1, 1, 2] ∈ Set.Ioc (-(7 / 12 : ℝ)) (-(1 / 4 : ℝ)) →
      T ![0, 1, 2, 2] ∈ Set.Ioc (-(7 / 12 : ℝ)) (-(1 / 4 : ℝ)) → T.IsPosDef) ∧
    (T ![0, 0, 1, 2] ∈ Set.Icc (-(1 / 4 : ℝ)) (-(1 / 6 : ℝ)) →
      T ![0, 1, 1, 2] ∈ Set.Icc (-(1 / 4 : ℝ)) (-(1 / 6 : ℝ)) →
      T ![0, 1, 2, 2] ∈ Set.Icc (-(1 / 4 : ℝ)) (-(1 / 6 : ℝ)) → T.IsPosDef) :=
  ⟨fun he₀ he₁ he₂ ↦ thm46_posDef_part1_aux hT hc1 hc2 hpair he₀ he₁ he₂,
   fun he₀ he₁ he₂ ↦ rem41_posDef_part2_aux hT hc1 hc2 hpair
     ⟨le_trans (by norm_num) he₀.1, he₀.2⟩
     ⟨le_trans (by norm_num) he₁.1, he₁.2⟩
     ⟨le_trans (by norm_num) he₂.1, he₂.2⟩⟩

/-- Remark 4.1 (`\label{rem:41}`, `main.tex:469-476`): extended interval split for Theorem 4.6,
replacing `(-(7 / 12), -(1 / 4)]` and `[-(1 / 4), -(1 / 6)]` with `(-(7 / 12), -(5 / 18)]`
and `[-(5 / 18), -(1 / 6)]`. -/
theorem rem41_posDef {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (hc1 : T ![0, 1, 1, 1] = T ![1, 2, 2, 2] ∧ T ![1, 2, 2, 2] = T ![0, 0, 0, 2])
    (hc2 : T ![0, 0, 0, 1] = T ![0, 2, 2, 2] ∧ T ![0, 2, 2, 2] = T ![1, 1, 1, 2])
    (hpair : ∀ i j : Fin 3, i ≠ j → |T ![i, i, i, j]| = 1 ∧ T ![i, i, i, i] = 1 ∧
      T ![i, i, j, j] = 1 ∧ T ![i, j, j, j] * T ![i, i, i, j] = -1) :
    (T ![0, 0, 1, 2] ∈ Set.Ioc (-(7 / 12 : ℝ)) (-(5 / 18 : ℝ)) →
      T ![0, 1, 1, 2] ∈ Set.Ioc (-(7 / 12 : ℝ)) (-(5 / 18 : ℝ)) →
      T ![0, 1, 2, 2] ∈ Set.Ioc (-(7 / 12 : ℝ)) (-(5 / 18 : ℝ)) → T.IsPosDef) ∧
    (T ![0, 0, 1, 2] ∈ Set.Icc (-(5 / 18 : ℝ)) (-(1 / 6 : ℝ)) →
      T ![0, 1, 1, 2] ∈ Set.Icc (-(5 / 18 : ℝ)) (-(1 / 6 : ℝ)) →
      T ![0, 1, 2, 2] ∈ Set.Icc (-(5 / 18 : ℝ)) (-(1 / 6 : ℝ)) → T.IsPosDef) :=
  ⟨fun he₀ he₁ he₂ ↦ thm46_posDef_part1_aux hT hc1 hc2 hpair
     ⟨he₀.1, le_trans he₀.2 (by norm_num)⟩
     ⟨he₁.1, le_trans he₁.2 (by norm_num)⟩
     ⟨he₂.1, le_trans he₂.2 (by norm_num)⟩,
   fun he₀ he₁ he₂ ↦ rem41_posDef_part2_aux hT hc1 hc2 hpair he₀ he₁ he₂⟩

end NonCyclicTheorems

/-! ### Remarks 4.1 and 4.2 Counterexamples and Boundary Certificates -/

section Remarks

/-- Remark 4.1 (`\label{rem:41}`, `main.tex:470-476`): `(-6 / 5, 5, 1)` makes all four
polynomials `ternaryQuartic k 14 14` (`k ∈ {19, 18, 17, 16}`) strictly negative. -/
theorem rem41_union_counterexamples :
    ∃ x₁ x₂ x₃ : ℝ, (x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0) ∧
      ternaryQuartic 19 14 14 x₁ x₂ x₃ < 0 ∧ ternaryQuartic 18 14 14 x₁ x₂ x₃ < 0 ∧
      ternaryQuartic 17 14 14 x₁ x₂ x₃ < 0 ∧ ternaryQuartic 16 14 14 x₁ x₂ x₃ < 0 := by
  refine ⟨-(6 / 5), 5, 1, Or.inr (Or.inr one_ne_zero), ?_, ?_, ?_, ?_⟩ <;>
  · rw [ternaryQuartic_def]; norm_num

/-- Tensor-level witness for Remark 4.1 (`main.tex:470-476`): mixed entries in
`(-(7 / 12), -(1 / 6)]` (`(-1 / 3, -1 / 6, -1 / 6)`) fail positive definiteness. -/
theorem rem41_union_tensor_counterexample :
    ∃ T : CubicTensor 4 3 ℝ, T.IsSymmetric ∧
      (T ![0, 1, 1, 1] = T ![1, 2, 2, 2] ∧ T ![1, 2, 2, 2] = T ![0, 0, 0, 2]) ∧
      (T ![0, 0, 0, 1] = T ![0, 2, 2, 2] ∧ T ![0, 2, 2, 2] = T ![1, 1, 1, 2]) ∧
      (∀ i j : Fin 3, i ≠ j → |T ![i, i, i, j]| = 1 ∧ T ![i, i, i, i] = 1 ∧
        T ![i, i, j, j] = 1 ∧ T ![i, j, j, j] * T ![i, i, i, j] = -1) ∧
      T ![0, 0, 1, 2] ∈ Set.Ioc (-(7 / 12 : ℝ)) (-(1 / 6 : ℝ)) ∧
      T ![0, 1, 1, 2] ∈ Set.Ioc (-(7 / 12 : ℝ)) (-(1 / 6 : ℝ)) ∧
      T ![0, 1, 2, 2] ∈ Set.Ioc (-(7 / 12 : ℝ)) (-(1 / 6 : ℝ)) ∧ ¬ T.IsPosDef := by
  have hc := nonCyclicTestTensor_conds (-(1 / 3)) (-(1 / 6)) (-(1 / 6))
  refine ⟨nonCyclicTestTensor (-(1 / 3)) (-(1 / 6)) (-(1 / 6)),
    nonCyclicTestTensor_isSymmetric _ _ _, ⟨hc.1, hc.2.1⟩, ⟨hc.2.2.1, hc.2.2.2.1⟩,
    hc.2.2.2.2.2.2.2, ?_, ?_, ?_, fun hpd ↦ ?_⟩
  · rw [hc.2.2.2.2.1]; constructor <;> norm_num
  · rw [hc.2.2.2.2.2.1]; constructor <;> norm_num
  · rw [hc.2.2.2.2.2.2.1]; constructor <;> norm_num
  · have hx : (![-(6 / 5 : ℝ), 5, 1] : Fin 3 → ℝ) ≠ 0 := fun h0 ↦ by
      have := congrFun h0 2; norm_num at this
    have hpos := hpd ![-(6 / 5), 5, 1] hx
    rw [nonCyclicTestTensor_homogForm, ternaryQuartic_def] at hpos; norm_num at hpos

/-- Remark 4.1 (`\label{rem:41}`, `main.tex:476`): strict positivity of `ternaryQuartic 15 14 14`
on `ℝ³ \ {0}`. -/
theorem rem41_15_14_14_pos {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    0 < ternaryQuartic 15 14 14 x₁ x₂ x₃ :=
  ternaryQuartic_15_14_14_pos (triple_ne_zero_iff.mp hx)

/-- Remark 4.1 (`\label{rem:41}`, `main.tex:476`): strict positivity of
`ternaryQuartic (46 / 3) 14 14` on `ℝ³ \ {0}`. -/
theorem rem41_46d3_14_14_pos {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    0 < ternaryQuartic (46 / 3) 14 14 x₁ x₂ x₃ :=
  ternaryQuartic_46d3_14_14_pos (triple_ne_zero_iff.mp hx)

/-- Remark 4.2 (`\label{rem:42}`, `main.tex:478-480`): `(-47 / 5, -2, 23 / 10)` makes
`ternaryQuartic (41 / 3) 15 15` strictly negative. -/
theorem rem42_noncyclic_counterexample :
    ∃ x₁ x₂ x₃ : ℝ, (x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0) ∧ ternaryQuartic (41 / 3) 15 15 x₁ x₂ x₃ < 0 := by
  refine ⟨-(47 / 5), -2, 23 / 10, Or.inr (Or.inl (by norm_num)), ?_⟩
  rw [ternaryQuartic_def]; norm_num

/-- Tensor-level witness for Remark 4.2 (`main.tex:478-480`): mixed entries in
`[-(1 / 4), -(5 / 36)]` (`(-5 / 36, -1 / 4, -1 / 4)`) fail positive definiteness. -/
theorem rem42_noncyclic_tensor_counterexample :
    ∃ T : CubicTensor 4 3 ℝ, T.IsSymmetric ∧
      (T ![0, 1, 1, 1] = T ![1, 2, 2, 2] ∧ T ![1, 2, 2, 2] = T ![0, 0, 0, 2]) ∧
      (T ![0, 0, 0, 1] = T ![0, 2, 2, 2] ∧ T ![0, 2, 2, 2] = T ![1, 1, 1, 2]) ∧
      (∀ i j : Fin 3, i ≠ j → |T ![i, i, i, j]| = 1 ∧ T ![i, i, i, i] = 1 ∧
        T ![i, i, j, j] = 1 ∧ T ![i, j, j, j] * T ![i, i, i, j] = -1) ∧
      T ![0, 0, 1, 2] ∈ Set.Icc (-(1 / 4 : ℝ)) (-(5 / 36 : ℝ)) ∧
      T ![0, 1, 1, 2] ∈ Set.Icc (-(1 / 4 : ℝ)) (-(5 / 36 : ℝ)) ∧
      T ![0, 1, 2, 2] ∈ Set.Icc (-(1 / 4 : ℝ)) (-(5 / 36 : ℝ)) ∧ ¬ T.IsPosDef := by
  have hc := nonCyclicTestTensor_conds (-(5 / 36)) (-(1 / 4)) (-(1 / 4))
  refine ⟨nonCyclicTestTensor (-(5 / 36)) (-(1 / 4)) (-(1 / 4)),
    nonCyclicTestTensor_isSymmetric _ _ _, ⟨hc.1, hc.2.1⟩, ⟨hc.2.2.1, hc.2.2.2.1⟩,
    hc.2.2.2.2.2.2.2, ?_, ?_, ?_, fun hpd ↦ ?_⟩
  · rw [hc.2.2.2.2.1]; constructor <;> norm_num
  · rw [hc.2.2.2.2.2.1]; constructor <;> norm_num
  · rw [hc.2.2.2.2.2.2.1]; constructor <;> norm_num
  · have hx : (![-(47 / 5 : ℝ), -2, 23 / 10] : Fin 3 → ℝ) ≠ 0 := fun h0 ↦ by
      have := congrFun h0 1; norm_num at this
    have hpos := hpd ![-(47 / 5), -2, 23 / 10] hx
    rw [nonCyclicTestTensor_homogForm, ternaryQuartic_def] at hpos; norm_num at hpos

end Remarks

/-! ### Ternary Quartic Homogeneous Polynomial Inequalities (`cor:47`, `cor:48`) -/

section Corollary47

/-- Corollary 4.7 (i) (`\label{cor:47}`, `main.tex:486-489`): inequality with coefficient `19` and
equality locus `x₁ = x₂ = x₃`. -/
theorem cor47_part1 (x₁ x₂ x₃ : ℝ) :
    (x₁ + x₂ + x₃) ^ 4 ≥ 8 * (x₁ ^ 3 * x₂ + x₁ * x₃ ^ 3 + x₂ ^ 3 * x₃) +
        19 * x₁ * x₂ * x₃ * (x₁ + x₂ + x₃) ∧
      ((x₁ + x₂ + x₃) ^ 4 = 8 * (x₁ ^ 3 * x₂ + x₁ * x₃ ^ 3 + x₂ ^ 3 * x₃) +
        19 * x₁ * x₂ * x₃ * (x₁ + x₂ + x₃) ↔ x₁ = x₂ ∧ x₂ = x₃) := by
  have hnn := ternaryQuartic_19_19_19_nonneg x₁ x₂ x₃
  have heq := ternaryQuartic_19_19_19_eq_zero_iff x₁ x₂ x₃
  rw [ternaryQuartic_def] at hnn heq
  refine ⟨by linarith, ?_⟩; rw [← heq]; constructor <;> intro h <;> linarith

/-- Corollary 4.7 (i), reflected form (`main.tex:488-496`). -/
theorem cor47_part1_refl (x₁ x₂ x₃ : ℝ) :
    (x₁ + x₂ + x₃) ^ 4 ≥ 8 * (x₁ * x₂ ^ 3 + x₁ ^ 3 * x₃ + x₂ * x₃ ^ 3) +
        19 * x₁ * x₂ * x₃ * (x₁ + x₂ + x₃) ∧
      ((x₁ + x₂ + x₃) ^ 4 = 8 * (x₁ * x₂ ^ 3 + x₁ ^ 3 * x₃ + x₂ * x₃ ^ 3) +
        19 * x₁ * x₂ * x₃ * (x₁ + x₂ + x₃) ↔ x₁ = x₂ ∧ x₂ = x₃) := by
  have hnn := ternaryQuartic_19_19_19_nonneg x₁ x₃ x₂
  have heq := ternaryQuartic_19_19_19_eq_zero_iff x₁ x₃ x₂
  rw [← ternaryQuarticRefl_eq, ternaryQuarticRefl_def] at hnn heq
  refine ⟨by linarith, ?_⟩; constructor
  · intro h; obtain ⟨h13, h32⟩ := heq.mp (by linarith :
      (x₁ + x₂ + x₃) ^ 4 - 8 * (x₁ * x₂ ^ 3 + x₁ ^ 3 * x₃ + x₂ * x₃ ^ 3) -
        x₁ * x₂ * x₃ * (19 * x₁ + 19 * x₂ + 19 * x₃) = 0)
    exact ⟨h13.trans h32, h32.symm⟩
  · rintro ⟨rfl, rfl⟩; ring

/-- Corollary 4.7 (ii) (`\label{cor:47}`, `main.tex:490`): strict inequality with `14`. -/
theorem cor47_part2 {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    (x₁ + x₂ + x₃) ^ 4 > 8 * (x₁ ^ 3 * x₂ + x₁ * x₃ ^ 3 + x₂ ^ 3 * x₃) +
      14 * x₁ * x₂ * x₃ * (x₁ + x₂ + x₃) := cor47_strict_of_mem_Ico ⟨by norm_num, by norm_num⟩ hx

/-- Corollary 4.7 (ii), reflected form (`main.tex:490, 496`). -/
theorem cor47_part2_refl {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    (x₁ + x₂ + x₃) ^ 4 > 8 * (x₁ * x₂ ^ 3 + x₁ ^ 3 * x₃ + x₂ * x₃ ^ 3) +
      14 * x₁ * x₂ * x₃ * (x₁ + x₂ + x₃) :=
  cor47_strict_refl_of_mem_Ico ⟨by norm_num, by norm_num⟩ hx

/-- Corollary 4.7 (iii) (`\label{cor:47}`, `main.tex:491`): strict inequality with `15`. -/
theorem cor47_part3 {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    (x₁ + x₂ + x₃) ^ 4 > 8 * (x₁ ^ 3 * x₂ + x₁ * x₃ ^ 3 + x₂ ^ 3 * x₃) +
      15 * x₁ * x₂ * x₃ * (x₁ + x₂ + x₃) := cor47_strict_of_mem_Ico ⟨by norm_num, by norm_num⟩ hx

/-- Corollary 4.7 (iii), reflected form (`main.tex:491, 496`). -/
theorem cor47_part3_refl {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    (x₁ + x₂ + x₃) ^ 4 > 8 * (x₁ * x₂ ^ 3 + x₁ ^ 3 * x₃ + x₂ * x₃ ^ 3) +
      15 * x₁ * x₂ * x₃ * (x₁ + x₂ + x₃) :=
  cor47_strict_refl_of_mem_Ico ⟨by norm_num, by norm_num⟩ hx

/-- Corollary 4.7 (iv) (`\label{cor:47}`, `main.tex:492`): strict inequality with `16`. -/
theorem cor47_part4 {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    (x₁ + x₂ + x₃) ^ 4 > 8 * (x₁ ^ 3 * x₂ + x₁ * x₃ ^ 3 + x₂ ^ 3 * x₃) +
      16 * x₁ * x₂ * x₃ * (x₁ + x₂ + x₃) := cor47_strict_of_mem_Ico ⟨by norm_num, by norm_num⟩ hx

/-- Corollary 4.7 (iv), reflected form (`main.tex:492, 496`). -/
theorem cor47_part4_refl {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    (x₁ + x₂ + x₃) ^ 4 > 8 * (x₁ * x₂ ^ 3 + x₁ ^ 3 * x₃ + x₂ * x₃ ^ 3) +
      16 * x₁ * x₂ * x₃ * (x₁ + x₂ + x₃) :=
  cor47_strict_refl_of_mem_Ico ⟨by norm_num, by norm_num⟩ hx

/-- Corollary 4.7 (v) (`\label{cor:47}`, `main.tex:493`): strict inequality with `17`. -/
theorem cor47_part5 {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    (x₁ + x₂ + x₃) ^ 4 > 8 * (x₁ ^ 3 * x₂ + x₁ * x₃ ^ 3 + x₂ ^ 3 * x₃) +
      17 * x₁ * x₂ * x₃ * (x₁ + x₂ + x₃) := cor47_strict_of_mem_Ico ⟨by norm_num, by norm_num⟩ hx

/-- Corollary 4.7 (v), reflected form (`main.tex:493, 496`). -/
theorem cor47_part5_refl {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    (x₁ + x₂ + x₃) ^ 4 > 8 * (x₁ * x₂ ^ 3 + x₁ ^ 3 * x₃ + x₂ * x₃ ^ 3) +
      17 * x₁ * x₂ * x₃ * (x₁ + x₂ + x₃) :=
  cor47_strict_refl_of_mem_Ico ⟨by norm_num, by norm_num⟩ hx

/-- Corollary 4.7 (vi) (`\label{cor:47}`, `main.tex:494`): strict inequality with `18`. -/
theorem cor47_part6 {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    (x₁ + x₂ + x₃) ^ 4 > 8 * (x₁ ^ 3 * x₂ + x₁ * x₃ ^ 3 + x₂ ^ 3 * x₃) +
      18 * x₁ * x₂ * x₃ * (x₁ + x₂ + x₃) := cor47_strict_of_mem_Ico ⟨by norm_num, by norm_num⟩ hx

/-- Corollary 4.7 (vi), reflected form (`main.tex:494, 496`). -/
theorem cor47_part6_refl {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    (x₁ + x₂ + x₃) ^ 4 > 8 * (x₁ * x₂ ^ 3 + x₁ ^ 3 * x₃ + x₂ * x₃ ^ 3) +
      18 * x₁ * x₂ * x₃ * (x₁ + x₂ + x₃) :=
  cor47_strict_refl_of_mem_Ico ⟨by norm_num, by norm_num⟩ hx

end Corollary47

section Corollary48

/-- Corollary 4.8 (i) (`\label{cor:48}`, `main.tex:500`): `(19, 17, 15)`. -/
theorem cor48_part1 {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    (x₁ + x₂ + x₃) ^ 4 > 8 * (x₁ ^ 3 * x₂ + x₁ * x₃ ^ 3 + x₂ ^ 3 * x₃) +
      x₁ * x₂ * x₃ * (19 * x₁ + 17 * x₂ + 15 * x₃) :=
  ineq_of_ternaryQuartic_pos (ternaryQuartic_19_17_15_pos (triple_ne_zero_iff.mp hx))

/-- Corollary 4.8 (i), reflected form (`main.tex:500, 506`). -/
theorem cor48_part1_refl {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    (x₁ + x₂ + x₃) ^ 4 > 8 * (x₁ * x₂ ^ 3 + x₁ ^ 3 * x₃ + x₂ * x₃ ^ 3) +
      x₁ * x₂ * x₃ * (19 * x₁ + 17 * x₂ + 15 * x₃) :=
  ineq_refl_of_ternaryQuartic_pos (ternaryQuartic_19_15_17_pos (triple_ne_zero_refl hx))

/-- Corollary 4.8 (iii) (`\label{cor:48}`, `main.tex:501`): `(19, 16, 15)`. -/
theorem cor48_part3 {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    (x₁ + x₂ + x₃) ^ 4 > 8 * (x₁ ^ 3 * x₂ + x₁ * x₃ ^ 3 + x₂ ^ 3 * x₃) +
      x₁ * x₂ * x₃ * (19 * x₁ + 16 * x₂ + 15 * x₃) :=
  ineq_of_ternaryQuartic_pos (ternaryQuartic_19_16_15_pos (triple_ne_zero_iff.mp hx))

/-- Corollary 4.8 (iii), reflected form (`main.tex:501, 506`). -/
theorem cor48_part3_refl {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    (x₁ + x₂ + x₃) ^ 4 > 8 * (x₁ * x₂ ^ 3 + x₁ ^ 3 * x₃ + x₂ * x₃ ^ 3) +
      x₁ * x₂ * x₃ * (19 * x₁ + 16 * x₂ + 15 * x₃) :=
  ineq_refl_of_ternaryQuartic_pos (ternaryQuartic_19_15_16_pos (triple_ne_zero_refl hx))

/-- Corollary 4.8 (iv) (`\label{cor:48}`, `main.tex:502`): `(15, 14, 14)`. -/
theorem cor48_part4 {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    (x₁ + x₂ + x₃) ^ 4 > 8 * (x₁ ^ 3 * x₂ + x₁ * x₃ ^ 3 + x₂ ^ 3 * x₃) +
      x₁ * x₂ * x₃ * (15 * x₁ + 14 * x₂ + 14 * x₃) :=
  ineq_of_ternaryQuartic_pos (ternaryQuartic_15_14_14_pos (triple_ne_zero_iff.mp hx))

/-- Corollary 4.8 (iv), reflected form (`main.tex:502, 506`). -/
theorem cor48_part4_refl {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    (x₁ + x₂ + x₃) ^ 4 > 8 * (x₁ * x₂ ^ 3 + x₁ ^ 3 * x₃ + x₂ * x₃ ^ 3) +
      x₁ * x₂ * x₃ * (15 * x₁ + 14 * x₂ + 14 * x₃) :=
  ineq_refl_of_ternaryQuartic_pos (ternaryQuartic_15_14_14_pos (triple_ne_zero_refl hx))

/-- Corollary 4.8 (v) (`\label{cor:48}`, `main.tex:503`): `(15, 16, 14)`. -/
theorem cor48_part5 {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    (x₁ + x₂ + x₃) ^ 4 > 8 * (x₁ ^ 3 * x₂ + x₁ * x₃ ^ 3 + x₂ ^ 3 * x₃) +
      x₁ * x₂ * x₃ * (15 * x₁ + 16 * x₂ + 14 * x₃) :=
  ineq_of_ternaryQuartic_pos (ternaryQuartic_15_16_14_pos (triple_ne_zero_iff.mp hx))

/-- Corollary 4.8 (v), reflected form (`main.tex:503, 506`). -/
theorem cor48_part5_refl {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    (x₁ + x₂ + x₃) ^ 4 > 8 * (x₁ * x₂ ^ 3 + x₁ ^ 3 * x₃ + x₂ * x₃ ^ 3) +
      x₁ * x₂ * x₃ * (15 * x₁ + 16 * x₂ + 14 * x₃) :=
  ineq_refl_of_ternaryQuartic_pos (ternaryQuartic_15_14_16_pos (triple_ne_zero_refl hx))

/-- Corollary 4.8 (vi) (`\label{cor:48}`, `main.tex:504`): `(17, 15, 18)`. -/
theorem cor48_part6 {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    (x₁ + x₂ + x₃) ^ 4 > 8 * (x₁ ^ 3 * x₂ + x₁ * x₃ ^ 3 + x₂ ^ 3 * x₃) +
      x₁ * x₂ * x₃ * (17 * x₁ + 15 * x₂ + 18 * x₃) :=
  ineq_of_ternaryQuartic_pos (ternaryQuartic_17_15_18_pos (triple_ne_zero_iff.mp hx))

/-- Corollary 4.8 (vi), reflected form (`main.tex:504, 506`). -/
theorem cor48_part6_refl {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    (x₁ + x₂ + x₃) ^ 4 > 8 * (x₁ * x₂ ^ 3 + x₁ ^ 3 * x₃ + x₂ * x₃ ^ 3) +
      x₁ * x₂ * x₃ * (17 * x₁ + 15 * x₂ + 18 * x₃) :=
  ineq_refl_of_ternaryQuartic_pos (ternaryQuartic_17_18_15_pos (triple_ne_zero_refl hx))

end Corollary48

end Papers.arxiv_2409_01747
