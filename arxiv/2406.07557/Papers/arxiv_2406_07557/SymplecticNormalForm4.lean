module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Yury Volkov,
   "Degenerations of noncommutative Heisenberg algebras", arXiv:2406.07557,
   https://arxiv.org/abs/2406.07557, DOI: https://doi.org/10.1080/00927872.2023.2202752. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_07557/README.md.
-/

public import Papers.arxiv_2406_07557.SymplecticForm4
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Symplectic Cosquare Normal Forms for Indecomposable Rank-4 Skew Matrices

This module completes the symplectic cosquare classification for $4 \times 4$ complex matrices whose
skew-symmetric part has rank $4$, covering Jordan-block-2 pairs, nilpotent cosquares, and the
general rank-$4$ skew reduction to `Heisenberg5Model`.

## Main declarations

* `Papers.arxiv_2406_07557.exists_model_of_skew_rank4_norm`: congruence reduction of $4 \times 4$
  complex matrices with normalized rank-$4$ skew part to `Heisenberg5Model`.

## Source correspondence

* `main.tex`, lines 263–391 (indecomposable rank-$4$ skew-part
  representatives $\mathfrak{H}_{08}$, $\mathfrak{H}_{09}^\lambda$, and $\mathfrak{H}_{15}$).
-/

@[expose] public section

namespace Papers.arxiv_2406_07557

open AlgebraVariety
open scoped Matrix

/-! ### Symplectic Cosquare Analysis for Nondegenerate Skew Part -/

section SymplecticFour

private lemma sympForm_cosquare_symm {H : Matrix (Fin 4) (Fin 4) ℂ} (hsymm : Hᵀ = H)
    (u v : Fin 4 → ℂ) :
    sympForm ((sympCosquare H).mulVec u) v = sympForm ((sympCosquare H).mulVec v) u := by
  have hsk := sympForm_cosquare_skew hsymm u v
  rw [sympForm_skew u ((sympCosquare H).mulVec v)] at hsk
  linear_combination hsk

private lemma exists_model_of_jordan2_pair_ne_neg_one
    {M H : Matrix (Fin 4) (Fin 4) ℂ} (hsymm : Hᵀ = H)
    (hH : ∀ i j : Fin 4, 2 * M i j = H i j +
      (match i, j with
       | 0, 1 => 2 | 1, 0 => -2 | 2, 3 => 2 | 3, 2 => -2 | _, _ => 0))
    (α : ℂ) (hm1 : α ≠ -1) {v0 v1 w0 w1 : Fin 4 → ℂ}
    (hv0w0 : sympForm v0 w0 = 2) (hv1w1 : sympForm v1 w1 = 2)
    (hv0v1 : sympForm v0 v1 = 0) (hv0w1 : sympForm v0 w1 = 0)
    (hv1w0 : sympForm v1 w0 = 0) (hw0w1 : sympForm w0 w1 = 0)
    (hAv0 : (sympCosquare H).mulVec v0 = α • v0)
    (hAv1 : (sympCosquare H).mulVec v1 = α • v1 + v0)
    (hAw0 : (sympCosquare H).mulVec w0 = (-α) • w0 - w1)
    (hAw1 : (sympCosquare H).mulVec w1 = (-α) • w1) :
    ∃ m : Heisenberg5Model, Matrix.IsCongruent M m.toMatrix := by
  have hdetP_raw := basis_det_ne_zero_of_symp_orth
    (by rw [hv0w0]; norm_num) (by rw [hv1w1]; norm_num) hv0v1 hv0w1
    (by rw [sympForm_skew, hv1w0, neg_zero]) hw0w1
  let P : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of ![v0, w0, v1, w1]
  have hP_eq : rowMat4 (v0 0) (v0 1) (v0 2) (v0 3)
      (w0 0) (w0 1) (w0 2) (w0 3)
      (v1 0) (v1 1) (v1 2) (v1 3)
      (w1 0) (w1 1) (w1 2) (w1 3) = P := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hdetP : P.det ≠ 0 := by rwa [hP_eq] at hdetP_raw
  let Mα := rowMat4 0 (1 + α) 0 0 (α - 1) 0 1 0 0 1 0 (1 + α) 0 0 (α - 1) 0
  have hPM : P * M * Pᵀ = Mα := by
    have hpair : ∀ (u z : Fin 4 → ℂ) (rhs : ℂ),
        sympForm ((sympCosquare H).mulVec u) z + sympForm u z = 2 * rhs →
        (∑ j : Fin 4, (∑ i : Fin 4, u i * M i j) * z j) = rhs := by
      intro u z rhs heq
      have hq := quad_eq_sympForm hsymm hH u z
      rw [heq] at hq
      have hsum : (∑ j : Fin 4, (∑ i : Fin 4, u i * M i j) * z j) =
          ∑ i : Fin 4, ∑ j : Fin 4, u i * M i j * z j := by
        simp only [Finset.sum_mul]; exact Finset.sum_comm
      rw [hsum]
      linear_combination (1 / 2 : ℂ) * hq
    have hw0v0 : sympForm w0 v0 = -2 := by rw [sympForm_skew, hv0w0]
    have hw1v1 : sympForm w1 v1 = -2 := by rw [sympForm_skew, hv1w1]
    have hv1v0 : sympForm v1 v0 = 0 := by rw [sympForm_skew, hv0v1, neg_zero]
    have hw1v0 : sympForm w1 v0 = 0 := by rw [sympForm_skew, hv0w1, neg_zero]
    have hw0v1 : sympForm w0 v1 = 0 := by rw [sympForm_skew, hv1w0, neg_zero]
    have hw1w0 : sympForm w1 w0 = 0 := by rw [sympForm_skew, hw0w1, neg_zero]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Mα, Matrix.mul_apply, Matrix.transpose_apply, rowMat4_apply]
    · exact hpair v0 v0 0 (by rw [hAv0, sympForm_smul_left, sympForm_self]; ring)
    · exact hpair v0 w0 (1 + α) (by rw [hAv0, sympForm_smul_left, hv0w0]; ring)
    · exact hpair v0 v1 0 (by rw [hAv0, sympForm_smul_left, hv0v1]; ring)
    · exact hpair v0 w1 0 (by rw [hAv0, sympForm_smul_left, hv0w1]; ring)
    · exact hpair w0 v0 (α - 1) (by
        rw [hAw0, sub_eq_add_neg, sympForm_add_left, sympForm_neg_left, sympForm_smul_left,
          hw0v0, hw1v0]; ring)
    · exact hpair w0 w0 0 (by
        rw [hAw0, sub_eq_add_neg, sympForm_add_left, sympForm_neg_left, sympForm_smul_left,
          sympForm_self, hw1w0]; ring)
    · exact hpair w0 v1 1 (by
        rw [hAw0, sub_eq_add_neg, sympForm_add_left, sympForm_neg_left, sympForm_smul_left,
          hw0v1, hw1v1]; ring)
    · exact hpair w0 w1 0 (by
        rw [hAw0, sub_eq_add_neg, sympForm_add_left, sympForm_neg_left, sympForm_smul_left,
          hw0w1, sympForm_self]; ring)
    · exact hpair v1 v0 0 (by
        rw [hAv1, sympForm_add_left, sympForm_smul_left, hv1v0, sympForm_self]; ring)
    · exact hpair v1 w0 1 (by
        rw [hAv1, sympForm_add_left, sympForm_smul_left, hv1w0, hv0w0]; ring)
    · exact hpair v1 v1 0 (by
        rw [hAv1, sympForm_add_left, sympForm_smul_left, sympForm_self, hv0v1]; ring)
    · exact hpair v1 w1 (1 + α) (by
        rw [hAv1, sympForm_add_left, sympForm_smul_left, hv1w1, hv0w1]; ring)
    · exact hpair w1 v0 0 (by rw [hAw1, sympForm_smul_left, hw1v0]; ring)
    · exact hpair w1 w0 0 (by rw [hAw1, sympForm_smul_left, hw1w0]; ring)
    · exact hpair w1 v1 (α - 1) (by rw [hAw1, sympForm_smul_left, hw1v1]; ring)
    · exact hpair w1 w1 0 (by rw [hAw1, sympForm_smul_left, sympForm_self]; ring)
  have hMα_congr : Matrix.IsCongruent M Mα := isCongruent_of_det_ne_zero P hdetP hPM
  by_cases h1 : α = 1
  · subst h1
    refine ⟨.h09 0, isCongruent_trans hMα_congr ?_⟩
    refine congruence4_of_fun
      (rowMat4 (1 / 2) 0 0 0 (-1 / 2) 0 1 0 0 1 0 0 0 0 0 (1 / 2))
      (by simp only [rowMat4_apply]; norm_num) ?_
    intro i j; rw [Heisenberg5Model.toMatrix_h09]
    fin_cases i <;> fin_cases j <;>
      (simp only [Mα, rowMat4_apply, matH09_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Fin.reduceEq, and_self, and_true, and_false, zero_ne_one, one_ne_zero,
        or_self, or_true, or_false, ↓reduceIte]; norm_num)
  · let lam := (α + 1) / (α - 1)
    have ha_sub : α - 1 ≠ 0 := sub_ne_zero.mpr h1
    have ha_add : α + 1 ≠ 0 := fun h ↦ hm1 (eq_neg_of_add_eq_zero_left h)
    have h2a : (2 * α - 2 : ℂ) ≠ 0 := by
      intro h; apply ha_sub; linear_combination (1 / 2 : ℂ) * h
    let Pa := rowMat4 0 0 0 (-((α + 1) ^ 2 / (α - 1) ^ 2))
      0 ((α + 1) ^ 2 / 2) 0 (-((α + 1) ^ 2 / (2 * α - 2)))
      0 0 (-((α - 1) / (α + 1) ^ 2)) 0
      (2 / ((α + 1) ^ 2 * (α - 1))) 0 0 0
    refine ⟨.h09 lam, isCongruent_trans hMα_congr (congruence4_of_fun Pa ?_ ?_)⟩
    · simp only [Pa, rowMat4_apply]
      intro hdet0
      have hEq :
          -(-((α + 1) ^ 2 / (α - 1) ^ 2)) * ((α + 1) ^ 2 / 2) *
            (-((α - 1) / (α + 1) ^ 2)) * (2 / ((α + 1) ^ 2 * (α - 1))) = 0 := by
        linear_combination hdet0
      have hne :
          -(-((α + 1) ^ 2 / (α - 1) ^ 2)) * ((α + 1) ^ 2 / 2) *
            (-((α - 1) / (α + 1) ^ 2)) * (2 / ((α + 1) ^ 2 * (α - 1))) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
        · exact neg_ne_zero.mpr (neg_ne_zero.mpr
            (div_ne_zero (pow_ne_zero 2 ha_add) (pow_ne_zero 2 ha_sub)))
        · exact div_ne_zero (pow_ne_zero 2 ha_add) (by norm_num)
        · exact neg_ne_zero.mpr (div_ne_zero ha_sub (pow_ne_zero 2 ha_add))
        · exact div_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 ha_add) ha_sub)
      exact hne hEq
    · intro i j; rw [Heisenberg5Model.toMatrix_h09]
      fin_cases i <;> fin_cases j <;>
        simp only [Mα, Pa, rowMat4_apply, matH09_apply, lam, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, and_self, and_true, and_false,
          zero_ne_one, one_ne_zero, or_self, or_true, or_false, ↓reduceIte]
      · ring
      · ring
      · field_simp [ha_sub, ha_add]; ring
      · ring
      · ring
      · ring
      · field_simp [ha_sub, ha_add, h2a]; ring
      · field_simp [ha_sub, ha_add, h2a]; ring
      · field_simp [ha_sub, ha_add]; ring
      · field_simp [ha_sub, ha_add, h2a]; ring
      · ring
      · ring
      · ring
      · field_simp [ha_sub, ha_add]; ring
      · ring
      · ring

private lemma exists_model_of_jordan2_pair
    {M H : Matrix (Fin 4) (Fin 4) ℂ} (hsymm : Hᵀ = H)
    (hH : ∀ i j : Fin 4, 2 * M i j = H i j +
      (match i, j with
       | 0, 1 => 2 | 1, 0 => -2 | 2, 3 => 2 | 3, 2 => -2 | _, _ => 0))
    (α : ℂ) {v0 v1 w0 w1 : Fin 4 → ℂ}
    (hv0w0 : sympForm v0 w0 = 2) (hv1w1 : sympForm v1 w1 = 2)
    (hv0v1 : sympForm v0 v1 = 0) (hv0w1 : sympForm v0 w1 = 0)
    (hv1w0 : sympForm v1 w0 = 0) (hw0w1 : sympForm w0 w1 = 0)
    (hAv0 : (sympCosquare H).mulVec v0 = α • v0)
    (hAv1 : (sympCosquare H).mulVec v1 = α • v1 + v0)
    (hAw0 : (sympCosquare H).mulVec w0 = (-α) • w0 - w1)
    (hAw1 : (sympCosquare H).mulVec w1 = (-α) • w1) :
    ∃ m : Heisenberg5Model, Matrix.IsCongruent M m.toMatrix := by
  by_cases hm1 : α = -1
  · subst hm1
    refine exists_model_of_jordan2_pair_ne_neg_one hsymm hH 1 (by norm_num)
      (v0 := -w1) (v1 := w0) (w0 := v1) (w1 := -v0)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [sympForm_neg_left, sympForm_skew, hv1w1]; ring
    · rw [sympForm_neg_right, sympForm_skew, hv0w0]; ring
    · rw [sympForm_neg_left, sympForm_skew, hw0w1]; ring
    · rw [sympForm_neg_left, sympForm_neg_right, sympForm_skew, hv0w1]; ring
    · rw [sympForm_skew, hv1w0, neg_zero]
    · rw [sympForm_neg_right, sympForm_skew, hv0v1]; ring
    · rw [Matrix.mulVec_neg, hAw1]; ext i; simp
    · rw [hAw0]; ext i; simp [sub_eq_add_neg]
    · rw [hAv1]; ext i; simp [sub_eq_add_neg]
    · rw [Matrix.mulVec_neg, hAv0]; ext i; simp
  · exact exists_model_of_jordan2_pair_ne_neg_one hsymm hH α hm1 hv0w0 hv1w1 hv0v1 hv0w1 hv1w0 hw0w1
      hAv0 hAv1 hAw0 hAw1

private lemma exists_model_of_nilp4_chain
    {M H : Matrix (Fin 4) (Fin 4) ℂ} (hsymm : Hᵀ = H)
    (hH : ∀ i j : Fin 4, 2 * M i j = H i j +
      (match i, j with
       | 0, 1 => 2 | 1, 0 => -2 | 2, 3 => 2 | 3, 2 => -2 | _, _ => 0))
    {v0 v1 v2 v3 : Fin 4 → ℂ}
    (hv0v1 : sympForm v0 v1 = -2) (hv2v3 : sympForm v2 v3 = -2)
    (hv0v2 : sympForm v0 v2 = 0) (hv0v3 : sympForm v0 v3 = 0)
    (hv1v2 : sympForm v1 v2 = 0) (hv1v3 : sympForm v1 v3 = 0)
    (hAv0 : (sympCosquare H).mulVec v0 = v3)
    (hAv3 : (sympCosquare H).mulVec v3 = v2)
    (hAv2 : (sympCosquare H).mulVec v2 = v1)
    (hAv1 : (sympCosquare H).mulVec v1 = 0) :
    ∃ m : Heisenberg5Model, Matrix.IsCongruent M m.toMatrix := by
  have hdetP_raw := basis_det_ne_zero_of_symp_orth
    (by rw [hv0v1]; norm_num) (by rw [hv2v3]; norm_num) hv0v2 hv0v3 hv1v2 hv1v3
  let P : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of ![v0, v1, v2, v3]
  have hP_eq : rowMat4 (v0 0) (v0 1) (v0 2) (v0 3)
      (v1 0) (v1 1) (v1 2) (v1 3)
      (v2 0) (v2 1) (v2 2) (v2 3)
      (v3 0) (v3 1) (v3 2) (v3 3) = P := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hdetP : P.det ≠ 0 := by rwa [hP_eq] at hdetP_raw
  let M4 := rowMat4 0 (-1) 1 0 1 0 0 0 1 0 0 (-1) 0 0 1 (-1)
  have hPM : P * M * Pᵀ = M4 := by
    have hpair : ∀ (u z : Fin 4 → ℂ) (rhs : ℂ),
        sympForm ((sympCosquare H).mulVec u) z + sympForm u z = 2 * rhs →
        (∑ j : Fin 4, (∑ i : Fin 4, u i * M i j) * z j) = rhs := by
      intro u z rhs heq
      have hq := quad_eq_sympForm hsymm hH u z
      rw [heq] at hq
      have hsum : (∑ j : Fin 4, (∑ i : Fin 4, u i * M i j) * z j) =
          ∑ i : Fin 4, ∑ j : Fin 4, u i * M i j * z j := by
        simp only [Finset.sum_mul]; exact Finset.sum_comm
      rw [hsum]
      linear_combination (1 / 2 : ℂ) * hq
    have hv1v0 : sympForm v1 v0 = 2 := by rw [sympForm_skew, hv0v1]; norm_num
    have hv3v2 : sympForm v3 v2 = 2 := by rw [sympForm_skew, hv2v3]; norm_num
    have hv2v0 : sympForm v2 v0 = 0 := by rw [sympForm_skew, hv0v2, neg_zero]
    have hv3v0 : sympForm v3 v0 = 0 := by rw [sympForm_skew, hv0v3, neg_zero]
    have hv2v1 : sympForm v2 v1 = 0 := by rw [sympForm_skew, hv1v2, neg_zero]
    have hv3v1 : sympForm v3 v1 = 0 := by rw [sympForm_skew, hv1v3, neg_zero]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [M4, Matrix.mul_apply, Matrix.transpose_apply, rowMat4_apply]
    · exact hpair v0 v0 0 (by rw [hAv0, hv3v0, sympForm_self]; ring)
    · exact hpair v0 v1 (-1) (by rw [hAv0, hv3v1, hv0v1]; ring)
    · exact hpair v0 v2 1 (by rw [hAv0, hv3v2, hv0v2]; ring)
    · exact hpair v0 v3 0 (by rw [hAv0, sympForm_self, hv0v3]; ring)
    · exact hpair v1 v0 1 (by rw [hAv1, sympForm_zero_left, hv1v0]; ring)
    · exact hpair v1 v1 0 (by rw [hAv1, sympForm_zero_left, sympForm_self]; ring)
    · exact hpair v1 v2 0 (by rw [hAv1, sympForm_zero_left, hv1v2]; ring)
    · exact hpair v1 v3 0 (by rw [hAv1, sympForm_zero_left, hv1v3]; ring)
    · exact hpair v2 v0 1 (by rw [hAv2, hv1v0, hv2v0]; ring)
    · exact hpair v2 v1 0 (by rw [hAv2, sympForm_self, hv2v1]; ring)
    · exact hpair v2 v2 0 (by rw [hAv2, hv1v2, sympForm_self]; ring)
    · exact hpair v2 v3 (-1) (by rw [hAv2, hv1v3, hv2v3]; ring)
    · exact hpair v3 v0 0 (by rw [hAv3, hv2v0, hv3v0]; ring)
    · exact hpair v3 v1 0 (by rw [hAv3, hv2v1, hv3v1]; ring)
    · exact hpair v3 v2 1 (by rw [hAv3, sympForm_self, hv3v2]; ring)
    · exact hpair v3 v3 (-1) (by rw [hAv3, hv2v3, sympForm_self]; ring)
  refine ⟨.h08, isCongruent_trans (isCongruent_of_det_ne_zero P hdetP hPM) ?_⟩
  refine congruence4_of_fun
    (rowMat4 0 (-1) 0 0 0 0 1 0 0 0 0 (-1) 1 0 0 0)
    (by simp only [rowMat4_apply]; norm_num) ?_
  intro i j; rw [Heisenberg5Model.toMatrix_h08]
  fin_cases i <;> fin_cases j <;>
    (dsimp only; simp only [M4, rowMat4_apply, matH08_apply]; norm_num)

private lemma exists_isotropic_dual {v0 v1 : Fin 4 → ℂ} (hv0 : v0 ≠ 0)
    (hv1 : ∀ c : ℂ, v1 ≠ c • v0) (horth : sympForm v0 v1 = 0) :
    ∃ w0 w1 : Fin 4 → ℂ,
      sympForm v0 w0 = 2 ∧ sympForm v1 w0 = 0 ∧
      sympForm v0 w1 = 0 ∧ sympForm v1 w1 = 2 ∧
      sympForm w0 w1 = 0 := by
  let e : Fin 4 → Fin 4 → ℂ := fun k i ↦ if i = k then 1 else 0
  have ha : ∃ a : Fin 4, sympForm v0 (e a) ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨y, hy⟩ := exists_sympForm_ne_zero hv0
    apply hy
    have hy' : y = y 0 • e 0 + y 1 • e 1 + y 2 • e 2 + y 3 • e 3 := by
      ext i; fin_cases i <;> simp [e]
    rw [hy']
    simp only [sympForm_add_right, sympForm_smul_right, hall, mul_zero, add_zero]
  obtain ⟨a, ha0⟩ := ha
  have hb : ∃ b : Fin 4,
      sympForm v0 (e a) * sympForm v1 (e b) - sympForm v0 (e b) * sympForm v1 (e a) ≠ 0 := by
    by_contra hall
    push Not at hall
    let c := sympForm v1 (e a) / sympForm v0 (e a)
    have hzero : v1 - c • v0 = 0 := by
      by_contra hne
      obtain ⟨y, hy⟩ := exists_sympForm_ne_zero hne
      apply hy
      have hy' : y = y 0 • e 0 + y 1 • e 1 + y 2 • e 2 + y 3 • e 3 := by
        ext i; fin_cases i <;> simp [e]
      have hk : ∀ k : Fin 4, sympForm (v1 - c • v0) (e k) = 0 := by
        intro k
        rw [sub_eq_add_neg, sympForm_add_left, ← neg_smul, sympForm_smul_left]
        dsimp [c]
        have hk' := hall k
        field_simp [ha0]
        linear_combination hk'
      rw [hy']
      simp only [sympForm_add_right, sympForm_smul_right, hk, mul_zero, add_zero]
    exact hv1 c (sub_eq_zero.mp hzero)
  obtain ⟨b, hb0⟩ := hb
  let Δ := sympForm v0 (e a) * sympForm v1 (e b) - sympForm v0 (e b) * sympForm v1 (e a)
  let u0 := (2 * sympForm v1 (e b) / Δ) • e a - (2 * sympForm v1 (e a) / Δ) • e b
  let u1 := (-2 * sympForm v0 (e b) / Δ) • e a + (2 * sympForm v0 (e a) / Δ) • e b
  have hu0_0 : sympForm v0 u0 = 2 := by
    dsimp [u0]
    rw [sub_eq_add_neg, sympForm_add_right, ← neg_smul, sympForm_smul_right, sympForm_smul_right]
    have h1 : (2 * sympForm v1 (e b) / Δ) * sympForm v0 (e a) +
        -(2 * sympForm v1 (e a) / Δ) * sympForm v0 (e b) = 2 * Δ / Δ := by
      dsimp [Δ]; ring
    rw [h1, mul_div_cancel_right₀ 2 hb0]
  have hu1_0 : sympForm v1 u0 = 0 := by
    dsimp [u0]
    rw [sub_eq_add_neg, sympForm_add_right, ← neg_smul, sympForm_smul_right, sympForm_smul_right]
    ring
  have hu0_1 : sympForm v0 u1 = 0 := by
    dsimp [u1]
    rw [sympForm_add_right, sympForm_smul_right, sympForm_smul_right]
    ring
  have hu1_1 : sympForm v1 u1 = 2 := by
    dsimp [u1]
    rw [sympForm_add_right, sympForm_smul_right, sympForm_smul_right]
    have h1 : (-2 * sympForm v0 (e b) / Δ) * sympForm v1 (e a) +
        (2 * sympForm v0 (e a) / Δ) * sympForm v1 (e b) = 2 * Δ / Δ := by
      dsimp [Δ]; ring
    rw [h1, mul_div_cancel_right₀ 2 hb0]
  exact ⟨u0 - (sympForm u0 u1 / 2) • v1, u1,
    by rw [sub_eq_add_neg, sympForm_add_right, ← neg_smul, sympForm_smul_right, hu0_0, horth]; ring,
    by rw [sub_eq_add_neg, sympForm_add_right, ← neg_smul, sympForm_smul_right, hu1_0,
      sympForm_self]; ring,
    hu0_1, hu1_1,
    by rw [sub_eq_add_neg, sympForm_add_left, ← neg_smul, sympForm_smul_left, hu1_1]; ring⟩

private lemma symp_basis_decomp {v0 z0 y0 y1 : Fin 4 → ℂ}
    (hvz : sympForm v0 z0 = 2) (hy : sympForm y0 y1 ≠ 0)
    (hvy0 : sympForm v0 y0 = 0) (hvy1 : sympForm v0 y1 = 0)
    (hzy0 : sympForm z0 y0 = 0) (hzy1 : sympForm z0 y1 = 0)
    (x : Fin 4 → ℂ) :
    x = (sympForm x z0 / 2) • v0 + (sympForm v0 x / 2) • z0 +
      (sympForm x y1 / sympForm y0 y1) • y0 + (sympForm y0 x / sympForm y0 y1) • y1 := by
  let d := x - ((sympForm x z0 / 2) • v0 + (sympForm v0 x / 2) • z0 +
    (sympForm x y1 / sympForm y0 y1) • y0 + (sympForm y0 x / sympForm y0 y1) • y1)
  have hzv : sympForm z0 v0 = -2 := by rw [sympForm_skew, hvz]
  have hy10 : sympForm y1 y0 = -sympForm y0 y1 := sympForm_skew y1 y0
  have hd0 : sympForm v0 d = 0 := by
    dsimp [d]
    rw [sub_eq_add_neg, sympForm_add_right, sympForm_neg_right]
    simp only [sympForm_add_right, sympForm_smul_right, sympForm_self, hvz, hvy0, hvy1]
    ring
  have hd1 : sympForm z0 d = 0 := by
    dsimp [d]
    rw [sub_eq_add_neg, sympForm_add_right, sympForm_neg_right]
    simp only [sympForm_add_right, sympForm_smul_right, sympForm_self, hzv, hzy0, hzy1]
    rw [sympForm_skew z0 x]; ring
  have hd2 : sympForm y0 d = 0 := by
    dsimp [d]
    rw [sub_eq_add_neg, sympForm_add_right, sympForm_neg_right]
    simp only [sympForm_add_right, sympForm_smul_right, sympForm_self,
      sympForm_skew y0 v0, hvy0, sympForm_skew y0 z0, hzy0]
    field_simp [hy]; ring
  have hd3 : sympForm y1 d = 0 := by
    dsimp [d]
    rw [sub_eq_add_neg, sympForm_add_right, sympForm_neg_right]
    simp only [sympForm_add_right, sympForm_smul_right, sympForm_self,
      sympForm_skew y1 v0, hvy1, sympForm_skew y1 z0, hzy1, hy10]
    rw [sympForm_skew y1 x]
    field_simp [hy]; ring
  have hdetP := basis_det_ne_zero_of_symp_orth
    (by rw [hvz]; norm_num) hy hvy0 hvy1 hzy0 hzy1
  have hd_zero : d = 0 := by
    by_contra hne
    let P := rowMat4 (v0 0) (v0 1) (v0 2) (v0 3)
      (z0 0) (z0 1) (z0 2) (z0 3)
      (y0 0) (y0 1) (y0 2) (y0 3)
      (y1 0) (y1 1) (y1 2) (y1 3)
    let J := rowMat4 0 2 0 0 (-2) 0 0 0 0 0 0 2 0 0 (-2) 0
    have hmul0 : (P * J).mulVec d = 0 := by
      ext i; fin_cases i <;>
        (simp only [P, J, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_four,
          rowMat4_apply, Pi.zero_apply];
         simp only [sympForm_def] at hd0 hd1 hd2 hd3; ring_nf at hd0 hd1 hd2 hd3)
      · linear_combination (norm := ring) hd0
      · linear_combination (norm := ring) hd1
      · linear_combination (norm := ring) hd2
      · linear_combination (norm := ring) hd3
    have hdetPJ : (P * J).det ≠ 0 := by
      rw [Matrix.det_mul]
      have hJ : J.det = 16 := by rw [det_fin_four]; simp only [J, rowMat4_apply]; norm_num
      exact mul_ne_zero hdetP (by rw [hJ]; norm_num)
    have hunit : IsUnit (P * J) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetPJ)
    have hd0' := congrArg (fun v ↦ (↑hunit.unit⁻¹ : Matrix (Fin 4) (Fin 4) ℂ).mulVec v) hmul0
    rw [Matrix.mulVec_mulVec, hunit.val_inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at hd0'
    exact hne hd0'
  exact sub_eq_zero.mp hd_zero

private lemma exists_upper_eigenvector {H : Matrix (Fin 4) (Fin 4) ℂ} (hsymm : Hᵀ = H)
    {α : ℂ} {v0 : Fin 4 → ℂ} (hv0 : v0 ≠ 0)
    (hAv0 : (sympCosquare H).mulVec v0 = α • v0) :
    ∃ (y : Fin 4 → ℂ) (β c : ℂ),
      sympForm v0 y = 0 ∧ (∀ t : ℂ, y ≠ t • v0) ∧
      (sympCosquare H).mulVec y = β • y + c • v0 := by
  obtain ⟨z, hz⟩ := exists_sympForm_ne_zero hv0
  let z0 := (2 / sympForm v0 z) • z
  have hvz : sympForm v0 z0 = 2 := by
    dsimp [z0]; rw [sympForm_smul_right]; field_simp [hz]
  obtain ⟨y0, y1, hy, hvy0, hvy1, hzy0, hzy1⟩ :=
    exists_symp_complement v0 z0 (by rw [hvz]; norm_num)
  let A := sympCosquare H
  have hAy0_orth : sympForm v0 (A.mulVec y0) = 0 := by
    have hsk := sympForm_cosquare_skew hsymm v0 y0
    rw [hAv0, sympForm_smul_left, hvy0] at hsk
    linear_combination hsk
  have hAy1_orth : sympForm v0 (A.mulVec y1) = 0 := by
    have hsk := sympForm_cosquare_skew hsymm v0 y1
    rw [hAv0, sympForm_smul_left, hvy1] at hsk
    linear_combination hsk
  have hAy0 := symp_basis_decomp hvz hy hvy0 hvy1 hzy0 hzy1 (A.mulVec y0)
  have hAy1 := symp_basis_decomp hvz hy hvy0 hvy1 hzy0 hzy1 (A.mulVec y1)
  rw [hAy0_orth, zero_div, zero_smul, add_zero] at hAy0
  rw [hAy1_orth, zero_div, zero_smul, add_zero] at hAy1
  let c0 := sympForm (A.mulVec y0) z0 / 2
  let m00 := sympForm (A.mulVec y0) y1 / sympForm y0 y1
  let m10 := sympForm y0 (A.mulVec y0) / sympForm y0 y1
  let c1 := sympForm (A.mulVec y1) z0 / 2
  let m01 := sympForm (A.mulVec y1) y1 / sympForm y0 y1
  let m11 := sympForm y0 (A.mulVec y1) / sympForm y0 y1
  let M2 : Matrix (Fin 2) (Fin 2) ℂ := rowMat2 m00 m01 m10 m11
  obtain ⟨β, hβ⟩ := Module.End.exists_eigenvalue M2.toLin'
  obtain ⟨pq, hpq⟩ := hβ.exists_hasEigenvector
  have hpq_eq := hpq.apply_eq_smul
  have hpq0 : m00 * pq 0 + m01 * pq 1 = β * pq 0 := by
    simpa [M2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, rowMat2_apply] using
      congrFun hpq_eq 0
  have hpq1 : m10 * pq 0 + m11 * pq 1 = β * pq 1 := by
    simpa [M2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, rowMat2_apply] using
      congrFun hpq_eq 1
  let y := pq 0 • y0 + pq 1 • y1
  refine ⟨y, β, pq 0 * c0 + pq 1 * c1, ?_, ?_, ?_⟩
  · dsimp [y]; rw [sympForm_add_right, sympForm_smul_right, sympForm_smul_right, hvy0, hvy1]; ring
  · intro t ht
    have h1 : sympForm y y1 = 0 := by
      rw [ht, sympForm_smul_left, hvy1, mul_zero]
    have h2 : sympForm y0 y = 0 := by
      rw [ht, sympForm_smul_right, sympForm_skew y0 v0, hvy0, neg_zero, mul_zero]
    dsimp [y] at h1 h2
    rw [sympForm_add_left, sympForm_smul_left, sympForm_smul_left, sympForm_self] at h1
    rw [sympForm_add_right, sympForm_smul_right, sympForm_smul_right, sympForm_self] at h2
    have hp0 : pq 0 = 0 := (mul_eq_zero.mp (by linear_combination h1)).resolve_right hy
    have hp1 : pq 1 = 0 := (mul_eq_zero.mp (by linear_combination h2)).resolve_right hy
    apply hpq.2
    ext i; fin_cases i <;> assumption
  · dsimp [y]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hAy0, hAy1]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination y0 i * hpq0 + y1 i * hpq1

private lemma exists_model_of_nonzero_eig
    {M H : Matrix (Fin 4) (Fin 4) ℂ} (hsymm : Hᵀ = H)
    (hH : ∀ i j : Fin 4, 2 * M i j = H i j +
      (match i, j with
       | 0, 1 => 2 | 1, 0 => -2 | 2, 3 => 2 | 3, 2 => -2 | _, _ => 0))
    {β : ℂ} (hβ : β ≠ 0) {u0 : Fin 4 → ℂ} (hu0 : u0 ≠ 0)
    (hAu0 : (sympCosquare H).mulVec u0 = β • u0) :
    ∃ m : Heisenberg5Model, Matrix.IsCongruent M m.toMatrix := by
  let A := sympCosquare H
  by_cases hsplit : ∃ (γ : ℂ) (u1 : Fin 4 → ℂ), A.mulVec u1 = γ • u1 ∧ sympForm u0 u1 ≠ 0
  · obtain ⟨γ, u1, hAu1, horth⟩ := hsplit
    exact exists_model_of_invariant_symp_plane hsymm hH horth
      ⟨β, 0, by rw [hAu0, zero_smul, add_zero]⟩
      ⟨0, γ, by rw [hAu1, zero_smul, zero_add]⟩
  · push Not at hsplit
    obtain ⟨y, γ, c, horth, hlin, hAy⟩ := exists_upper_eigenvector hsymm hu0 hAu0
    by_cases hγ : γ = β
    · subst γ
      by_cases hc : c = 0
      · subst hc
        rw [zero_smul, add_zero] at hAy
        obtain ⟨w0, w1, huw0, hyw0, huw1, hyw1, hw01⟩ := exists_isotropic_dual hu0 hlin horth
        have hw0_orth : sympForm u0 (A.mulVec w0 + β • w0) = 0 ∧
            sympForm y (A.mulVec w0 + β • w0) = 0 := by
          refine ⟨?_, ?_⟩
          · have hsk := sympForm_cosquare_skew hsymm u0 w0
            rw [hAu0, sympForm_smul_left, huw0] at hsk
            rw [sympForm_add_right, sympForm_smul_right, huw0]
            linear_combination hsk
          · have hsk := sympForm_cosquare_skew hsymm y w0
            rw [hAy, sympForm_smul_left, hyw0] at hsk
            rw [sympForm_add_right, sympForm_smul_right, hyw0]
            linear_combination hsk
        have hAw0 := symp_basis_decomp huw0 (by rw [hyw1]; norm_num) horth huw1
          (by rw [sympForm_skew, hyw0]; ring) hw01 (A.mulVec w0 + β • w0)
        rw [hw0_orth.1, hw0_orth.2] at hAw0
        simp only [zero_div, zero_smul, add_zero] at hAw0
        let c0 := sympForm (A.mulVec w0 + β • w0) w0 / 2
        let c1 := sympForm (A.mulVec w0 + β • w0) w1 / 2
        have hAw0_eq : A.mulVec w0 + β • w0 = c0 • u0 + c1 • y := by
          rw [hAw0, hyw1]
        have h2β : 2 * β ≠ 0 := mul_ne_zero (by norm_num) hβ
        let w0' := w0 - (c0 / (2 * β)) • u0 - (c1 / (2 * β)) • y
        have huw0' : sympForm u0 w0' = 2 := by
          dsimp [w0']
          simp only [sub_eq_add_neg, sympForm_add_right, sympForm_neg_right,
            sympForm_smul_right, huw0, horth, sympForm_self]
          ring
        have hAw0' : A.mulVec w0' = (-β) • w0' := by
          dsimp [w0']
          simp only [sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul]
          rw [hAu0, hAy]
          ext i; have hi := congrFun hAw0_eq i
          simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_mul] at hi ⊢
          have h1 : A.mulVec w0 i = c0 * u0 i + c1 * y i - β * w0 i := by linear_combination hi
          rw [h1]; field_simp [hβ, h2β]; ring
        exact exists_model_of_invariant_symp_plane hsymm hH (by rw [huw0']; norm_num)
          ⟨β, 0, by rw [hAu0, zero_smul, add_zero]⟩
          ⟨0, -β, by rw [hAw0', zero_smul, zero_add]⟩
      · let v1 := c⁻¹ • y
        have hAv1 : A.mulVec v1 = β • v1 + u0 := by
          dsimp [v1]
          rw [Matrix.mulVec_smul, hAy]
          ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          calc c⁻¹ * (β * y i + c * u0 i) = β * (c⁻¹ * y i) + (c * c⁻¹) * u0 i := by ring
            _ = β * (c⁻¹ * y i) + u0 i := by rw [mul_inv_cancel₀ hc, one_mul]
        have horth' : sympForm u0 v1 = 0 := by
          dsimp [v1]; rw [sympForm_smul_right, horth, mul_zero]
        have hlin' : ∀ t : ℂ, v1 ≠ t • u0 := by
          intro t ht
          apply hlin (c * t)
          have hmul := congrArg (fun z : Fin 4 → ℂ ↦ c • z) ht
          dsimp [v1] at hmul
          rw [smul_smul, mul_inv_cancel₀ hc, one_smul, smul_smul] at hmul
          exact hmul
        obtain ⟨w0, w1, huw0, hvw0, huw1, hvw1, hw01⟩ := exists_isotropic_dual hu0 hlin' horth'
        have hw0_orth0 : sympForm u0 (A.mulVec w0 + β • w0) = 0 := by
          have hsk := sympForm_cosquare_skew hsymm u0 w0
          rw [hAu0, sympForm_smul_left, huw0] at hsk
          rw [sympForm_add_right, sympForm_smul_right, huw0]
          linear_combination hsk
        have hw0_orth1 : sympForm v1 (A.mulVec w0 + β • w0) = -2 := by
          have hsk := sympForm_cosquare_skew hsymm v1 w0
          rw [hAv1, sympForm_add_left, sympForm_smul_left, hvw0, huw0] at hsk
          rw [sympForm_add_right, sympForm_smul_right, hvw0]
          linear_combination hsk
        have hAw0 := symp_basis_decomp huw0 (by rw [hvw1]; norm_num) horth' huw1
          (by rw [sympForm_skew, hvw0]; ring) hw01 (A.mulVec w0 + β • w0)
        rw [hw0_orth0, hw0_orth1] at hAw0
        simp only [zero_div, zero_smul, add_zero] at hAw0
        have hw1_orth0 : sympForm u0 (A.mulVec w1 + β • w1) = 0 := by
          have hsk := sympForm_cosquare_skew hsymm u0 w1
          rw [hAu0, sympForm_smul_left, huw1] at hsk
          rw [sympForm_add_right, sympForm_smul_right, huw1]
          linear_combination hsk
        have hw1_orth1 : sympForm v1 (A.mulVec w1 + β • w1) = 0 := by
          have hsk := sympForm_cosquare_skew hsymm v1 w1
          rw [hAv1, sympForm_add_left, sympForm_smul_left, hvw1, huw1] at hsk
          rw [sympForm_add_right, sympForm_smul_right, hvw1]
          linear_combination hsk
        have hAw1 := symp_basis_decomp huw0 (by rw [hvw1]; norm_num) horth' huw1
          (by rw [sympForm_skew, hvw0]; ring) hw01 (A.mulVec w1 + β • w1)
        rw [hw1_orth0, hw1_orth1] at hAw1
        simp only [zero_div, zero_smul, add_zero] at hAw1
        let c00 := sympForm (A.mulVec w0 + β • w0) w0 / 2
        let d10 := sympForm (A.mulVec w0 + β • w0) w1 / 2
        let b01 := sympForm (A.mulVec w1 + β • w1) w0 / 2
        let c11 := sympForm (A.mulVec w1 + β • w1) w1 / 2
        have hb01_eq : b01 = d10 := by
          have hsk := sympForm_cosquare_skew hsymm w0 w1
          change sympForm (A.mulVec w0) w1 + sympForm w0 (A.mulVec w1) = 0 at hsk
          rw [sympForm_skew w0 (A.mulVec w1)] at hsk
          dsimp [b01, d10]
          rw [sympForm_add_left, sympForm_add_left, sympForm_smul_left, sympForm_smul_left,
            sympForm_skew w1 w0, hw01]
          linear_combination -(1 / 2 : ℂ) * hsk
        have hAw0_eq : A.mulVec w0 + β • w0 = c00 • u0 + d10 • v1 - w1 := by
          rw [hAw0, hvw1]; dsimp [c00, d10]
          ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        have hAw1_eq : A.mulVec w1 + β • w1 = d10 • u0 + c11 • v1 := by
          have h0 : A.mulVec w1 + β • w1 = b01 • u0 + c11 • v1 := by
            rw [hAw1, hvw1]
          rwa [hb01_eq] at h0
        have h2β : 2 * β ≠ 0 := mul_ne_zero (by norm_num) hβ
        have h4β2 : 4 * β ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hβ)
        let α1 := c11 / (4 * β ^ 2) - d10 / (2 * β)
        let w1' := w1 - (c11 / (2 * β)) • v1 + α1 • u0
        let w0' := w0 + α1 • v1 - (c00 / (2 * β) + α1 / β) • u0
        have hAw1' : A.mulVec w1' = (-β) • w1' := by
          dsimp [w1']
          simp only [sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul]
          rw [hAv1, hAu0]
          ext i; have hi := congrFun hAw1_eq i
          simp only [smul_add, neg_add_rev, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
            smul_eq_mul, neg_mul] at hi ⊢
          have h1 : A.mulVec w1 i = d10 * u0 i + c11 * v1 i - β * w1 i := by linear_combination hi
          rw [h1]; dsimp [α1]
          field_simp [hβ, h2β, h4β2]; ring
        have hAw0' : A.mulVec w0' = (-β) • w0' - w1' := by
          dsimp [w0', w1']
          simp only [sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul]
          rw [hAv1, hAu0]
          ext i; have hi := congrFun hAw0_eq i
          simp only [smul_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            Pi.neg_apply, neg_smul, smul_neg, neg_neg, neg_add_rev] at hi ⊢
          have h1 : A.mulVec w0 i = c00 * u0 i + d10 * v1 i - w1 i - β * w0 i := by
            linear_combination hi
          rw [h1]; dsimp [α1]
          field_simp [hβ, h2β, h4β2]; ring
        refine exists_model_of_jordan2_pair hsymm hH β (v0 := u0) (v1 := v1) (w0 := w0') (w1 := w1')
          ?_ ?_ horth' ?_ ?_ ?_ hAu0 hAv1 hAw0' hAw1'
        · dsimp [w0']
          simp only [sub_eq_add_neg, sympForm_add_right, sympForm_neg_right,
            sympForm_smul_right, huw0, horth', sympForm_self]
          ring
        · dsimp [w1']
          simp only [sub_eq_add_neg, sympForm_add_right, sympForm_neg_right,
            sympForm_smul_right, hvw1, sympForm_skew v1 u0, horth', sympForm_self]
          ring
        · dsimp [w1']
          simp only [sub_eq_add_neg, sympForm_add_right, sympForm_neg_right,
            sympForm_smul_right, huw1, horth', sympForm_self]
          ring
        · dsimp [w0']
          simp only [sub_eq_add_neg, sympForm_add_right, sympForm_neg_right,
            sympForm_smul_right, hvw0, sympForm_self, sympForm_skew v1 u0, horth']
          ring
        · dsimp [w0', w1']
          simp only [sub_eq_add_neg, sympForm_add_left, sympForm_add_right,
            sympForm_neg_left, sympForm_neg_right, sympForm_smul_left, sympForm_smul_right,
            hw01, sympForm_skew w0 u0, huw0, hvw1, horth']
          rw [huw1, sympForm_skew w0 v1, hvw0, sympForm_skew v1 u0, horth']
          simp only [sympForm_self]
          ring
    · let v1 := y + (c / (γ - β)) • u0
      have hγβ : γ - β ≠ 0 := sub_ne_zero.mpr hγ
      have hAv1 : A.mulVec v1 = γ • v1 := by
        dsimp [v1]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAy, hAu0]
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hγβ]; ring
      have horth' : sympForm u0 v1 = 0 := by
        dsimp [v1]; rw [sympForm_add_right, sympForm_smul_right, horth, sympForm_self]; ring
      have hlin' : ∀ t : ℂ, v1 ≠ t • u0 := by
        intro t ht
        apply hlin (t - c / (γ - β))
        dsimp [v1] at ht
        ext i; have hi := congrFun ht i; simp at hi ⊢; linear_combination hi
      obtain ⟨w0, w1, huw0, hvw0, huw1, hvw1, hw01⟩ := exists_isotropic_dual hu0 hlin' horth'
      have hw0v : sympForm w0 v1 = 0 := by rw [sympForm_skew, hvw0, neg_zero]
      have hw0_orth0 : sympForm u0 (A.mulVec w0 + β • w0) = 0 := by
        have hsk := sympForm_cosquare_skew hsymm u0 w0
        rw [hAu0, sympForm_smul_left, huw0] at hsk
        rw [sympForm_add_right, sympForm_smul_right, huw0]
        linear_combination hsk
      have hw0_orth1 : sympForm v1 (A.mulVec w0 + β • w0) = 0 := by
        have hsk := sympForm_cosquare_skew hsymm v1 w0
        rw [hAv1, sympForm_smul_left, hvw0] at hsk
        rw [sympForm_add_right, sympForm_smul_right, hvw0]
        linear_combination hsk
      let c00 := sympForm (A.mulVec w0 + β • w0) w0 / 2
      let a1 := sympForm (A.mulVec w0 + β • w0) w1 / 2
      have hAw0_raw : A.mulVec w0 + β • w0 = c00 • u0 + a1 • v1 := by
        have h0 := symp_basis_decomp huw0 (by rw [hvw1]; norm_num) horth' huw1 hw0v hw01
          (A.mulVec w0 + β • w0)
        rw [hw0_orth0, hw0_orth1, hvw1] at h0
        simpa [c00, a1] using h0
      have h2β : 2 * β ≠ 0 := mul_ne_zero (by norm_num) hβ
      let w0t := w0 - (c00 / (2 * β)) • u0
      have huw0t : sympForm u0 w0t = 2 := by
        dsimp [w0t]
        rw [sub_eq_add_neg, sympForm_add_right, sympForm_neg_right, sympForm_smul_right,
          huw0, sympForm_self]; ring
      have hvw0t : sympForm v1 w0t = 0 := by
        dsimp [w0t]
        rw [sub_eq_add_neg, sympForm_add_right, sympForm_neg_right, sympForm_smul_right,
          hvw0, sympForm_skew v1 u0, horth']; ring
      have hw0tw1 : sympForm w0t w1 = 0 := by
        dsimp [w0t]
        rw [sub_eq_add_neg, sympForm_add_left, sympForm_neg_left, sympForm_smul_left,
          hw01, huw1]; ring
      have hAw0 : A.mulVec w0t + β • w0t = a1 • v1 := by
        dsimp [w0t]
        simp only [sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul]
        rw [hAu0]
        ext i; have hi := congrFun hAw0_raw i
        simp only [smul_add, smul_neg, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
          smul_eq_mul] at hi ⊢
        have h1 : A.mulVec w0 i = c00 * u0 i + a1 * v1 i - β * w0 i := by linear_combination hi
        rw [h1]; field_simp [hβ, h2β]; ring
      by_cases hγneg : γ = -β
      · subst hγneg
        have hw1_orth0 : sympForm u0 (A.mulVec w1 + (-β) • w1) = 0 := by
          have hsk := sympForm_cosquare_skew hsymm u0 w1
          rw [hAu0, sympForm_smul_left, huw1] at hsk
          rw [sympForm_add_right, sympForm_smul_right, huw1]
          linear_combination hsk
        have hw1_orth1 : sympForm v1 (A.mulVec w1 + (-β) • w1) = 0 := by
          have hsk := sympForm_cosquare_skew hsymm v1 w1
          rw [hAv1, sympForm_smul_left, hvw1] at hsk
          rw [sympForm_add_right, sympForm_smul_right, hvw1]
          linear_combination hsk
        let b0 := sympForm (A.mulVec w1 + (-β) • w1) w0 / 2
        let c11 := sympForm (A.mulVec w1 + (-β) • w1) w1 / 2
        have hAw1_raw : A.mulVec w1 + (-β) • w1 = b0 • u0 + c11 • v1 := by
          have h0 := symp_basis_decomp huw0 (by rw [hvw1]; norm_num) horth' huw1 hw0v hw01
            (A.mulVec w1 + (-β) • w1)
          rw [hw1_orth0, hw1_orth1, hvw1] at h0
          simpa [b0, c11] using h0
        let w1t := w1 + (c11 / (2 * β)) • v1
        have huw1t : sympForm u0 w1t = 0 := by
          dsimp [w1t]
          rw [sympForm_add_right, sympForm_smul_right, huw1, horth']; ring
        have hvw1t : sympForm v1 w1t = 2 := by
          dsimp [w1t]
          rw [sympForm_add_right, sympForm_smul_right, hvw1, sympForm_self]; ring
        have hw0tw1t : sympForm w0t w1t = 0 := by
          dsimp [w1t]
          rw [sympForm_add_right, sympForm_smul_right, hw0tw1, sympForm_skew w0t v1, hvw0t]; ring
        have hAw1 : A.mulVec w1t + (-β) • w1t = b0 • u0 := by
          dsimp [w1t]
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
          rw [hAv1]
          ext i; have hi := congrFun hAw1_raw i
          simp only [neg_smul, smul_neg, smul_add, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
            smul_eq_mul] at hi ⊢
          have h1 : A.mulVec w1 i = b0 * u0 i + c11 * v1 i - (-β) * w1 i := by
            linear_combination hi
          rw [h1]; field_simp [hβ, h2β]; ring
        have ha1b0 : a1 - b0 = 0 := by
          dsimp [a1, b0]
          rw [sympForm_add_left, sympForm_add_left, sympForm_smul_left, sympForm_smul_left,
            hw01, sympForm_skew w1 w0, hw01, sympForm_cosquare_symm hsymm w0 w1]
          ring
        by_cases ha1 : a1 = 0
        · have hAw0' : A.mulVec w0t = (-β) • w0t := by
            have h0 : A.mulVec w0t + β • w0t = 0 := by rw [hAw0, ha1, zero_smul]
            ext i; have hi := congrFun h0 i; simp at hi ⊢; linear_combination hi
          exact exists_model_of_invariant_symp_plane hsymm hH (by rw [huw0t]; norm_num)
            ⟨β, 0, by rw [hAu0, zero_smul, add_zero]⟩
            ⟨0, -β, by rw [hAw0', zero_smul, zero_add]⟩
        · have hb0 : b0 = a1 := by linear_combination -ha1b0
          refine exists_model_of_jordan2_pair hsymm hH β (v0 := u0) (v1 := a1⁻¹ • w1t)
            (w0 := w0t) (w1 := (-a1) • v1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · exact huw0t
          · rw [sympForm_smul_left, sympForm_smul_right, sympForm_skew w1t v1, hvw1t]
            field_simp [ha1]
          · rw [sympForm_smul_right, huw1t, mul_zero]
          · rw [sympForm_smul_right, horth', mul_zero]
          · rw [sympForm_smul_left, sympForm_skew w1t w0t, hw0tw1t]; ring
          · rw [sympForm_smul_right, sympForm_skew w0t v1, hvw0t]; ring
          · exact hAu0
          · have hAw1' : A.mulVec w1t + (-β) • w1t = a1 • u0 := by rw [hAw1, hb0]
            rw [Matrix.mulVec_smul]
            ext i; have hi := congrFun hAw1' i
            simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hi ⊢
            have hi' : (A.mulVec w1t) i + (-β) * w1t i = a1 * u0 i := by linear_combination hi
            calc a1⁻¹ * (A.mulVec w1t i) = a1⁻¹ * (A.mulVec w1t i + (-β) * w1t i) -
                  a1⁻¹ * ((-β) * w1t i) := by ring
              _ = a1⁻¹ * (a1 * u0 i) - a1⁻¹ * ((-β) * w1t i) := by rw [hi']
              _ = β * (a1⁻¹ * w1t i) + u0 i := by field_simp [ha1]; ring
          · ext i; have hi := congrFun hAw0 i; simp at hi ⊢; linear_combination hi
          · rw [Matrix.mulVec_smul, hAv1]
            ext i; simp only [Pi.smul_apply, smul_eq_mul]; ring
      · have hβγ : β + γ ≠ 0 := by intro h0; apply hγneg; linear_combination h0
        let w0' := w0t - (a1 / (β + γ)) • v1
        have huw0' : sympForm u0 w0' = 2 := by
          dsimp [w0']
          rw [sub_eq_add_neg, sympForm_add_right, sympForm_neg_right, sympForm_smul_right,
            huw0t, horth']; ring
        have hAw0' : A.mulVec w0' = (-β) • w0' := by
          dsimp [w0']
          rw [sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, hAv1]
          ext i; have hi := congrFun hAw0 i
          simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_mul] at hi ⊢
          have h1 : A.mulVec w0t i = a1 * v1 i - β * w0t i := by linear_combination hi
          rw [h1]
          field_simp [hβγ]; ring
        exact exists_model_of_invariant_symp_plane hsymm hH (by rw [huw0']; norm_num)
          ⟨β, 0, by rw [hAu0, zero_smul, add_zero]⟩
          ⟨0, -β, by rw [hAw0', zero_smul, zero_add]⟩

private lemma exists_model_of_nilp
    {M H : Matrix (Fin 4) (Fin 4) ℂ} (hsymm : Hᵀ = H)
    (hH : ∀ i j : Fin 4, 2 * M i j = H i j +
      (match i, j with
       | 0, 1 => 2 | 1, 0 => -2 | 2, 3 => 2 | 3, 2 => -2 | _, _ => 0))
    (hnilp : (sympCosquare H) ^ 4 = 0) :
    ∃ m : Heisenberg5Model, Matrix.IsCongruent M m.toMatrix := by
  set A := sympCosquare H
  by_cases hA1 : A = 0
  · let e0 : Fin 4 → ℂ := fun i ↦ if i = 0 then 1 else 0
    let e1 : Fin 4 → ℂ := fun i ↦ if i = 1 then 1 else 0
    exact exists_model_of_invariant_symp_plane hsymm hH (v0 := e0) (v1 := e1)
      (by simp [sympForm_def, e0, e1])
      ⟨0, 0, by simp [A, hA1]⟩ ⟨0, 0, by simp [A, hA1]⟩
  · by_cases hA2 : A ^ 2 = 0
    · have hex : ∃ v : Fin 4 → ℂ, sympForm (A.mulVec v) v ≠ 0 := by
        by_contra hall
        push Not at hall
        have hpol : ∀ u v : Fin 4 → ℂ, sympForm (A.mulVec u) v = 0 := by
          intro u v
          have huv := hall (u + v)
          simp only [Matrix.mulVec_add, sympForm_add_left, sympForm_add_right,
            hall u, hall v, zero_add, add_zero] at huv
          rw [sympForm_cosquare_symm hsymm v u] at huv
          linear_combination (1 / 2 : ℂ) * huv
        apply hA1
        ext i j
        by_contra hij
        let ej : Fin 4 → ℂ := fun k ↦ if k = j then 1 else 0
        have hAej : A.mulVec ej ≠ 0 := by
          intro h0
          have hi := congrFun h0 i
          simp only [Matrix.mulVec, dotProduct, ej, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hi
          exact hij hi
        obtain ⟨w, hw⟩ := exists_sympForm_ne_zero hAej
        exact hw (hpol ej w)
      obtain ⟨v, hv⟩ := hex
      have hA2v : A.mulVec (A.mulVec v) = 0 := by
        rw [Matrix.mulVec_mulVec, ← pow_two, hA2, Matrix.zero_mulVec]
      exact exists_model_of_invariant_symp_plane hsymm hH hv
        ⟨0, 0, by change A.mulVec (A.mulVec v) = 0 • A.mulVec v + 0 • v
                  rw [hA2v, zero_smul, zero_smul, add_zero]⟩
        ⟨1, 0, by change A.mulVec v = 1 • A.mulVec v + 0 • v
                  rw [one_smul, zero_smul, add_zero]⟩
    · by_cases hA3 : A ^ 3 = 0
      · have hex : ∃ v : Fin 4 → ℂ, A.mulVec (A.mulVec v) ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hA2
          ext i j
          let ej : Fin 4 → ℂ := fun k ↦ if k = j then 1 else 0
          have h0 := congrFun (hall ej) i
          rw [pow_two, Matrix.mul_apply]
          simpa [Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, ej] using h0
        obtain ⟨v, hv⟩ := hex
        let v1 := A.mulVec v
        let v0 := A.mulVec v1
        have hAv0 : A.mulVec v0 = 0 := by
          dsimp [v0, v1]
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          have hp : (A * A) * A = A ^ 3 := by simp [pow_succ]
          rw [hp, hA3, Matrix.zero_mulVec]
        have hv0v : sympForm v0 v = 0 := by
          have h1 := sympForm_cosquare_skew hsymm v1 v
          change sympForm v0 v + sympForm v1 v1 = 0 at h1
          rw [sympForm_self] at h1
          linear_combination h1
        have hv0v1 : sympForm v0 v1 = 0 := by
          have h1 := sympForm_cosquare_skew hsymm v0 v
          rw [hAv0, sympForm_zero_left] at h1
          linear_combination h1
        have hlin : ∀ t : ℂ, v1 ≠ t • v0 := by
          intro t ht
          apply hv
          have hmul := congrArg A.mulVec ht
          rw [Matrix.mulVec_smul, hAv0, smul_zero] at hmul
          exact hmul
        obtain ⟨w0, w1, hv0w0, hv1w0, hv0w1, hv1w1, hw01⟩ := exists_isotropic_dual hv hlin hv0v1
        have hw1_orth0 : sympForm v0 (A.mulVec w1) = 0 := by
          have hsk := sympForm_cosquare_skew hsymm v0 w1
          rw [hAv0, sympForm_zero_left] at hsk
          linear_combination hsk
        have hw1_orth1 : sympForm v1 (A.mulVec w1) = 0 := by
          have hsk := sympForm_cosquare_skew hsymm v1 w1
          change sympForm v0 w1 + sympForm v1 (A.mulVec w1) = 0 at hsk
          rw [hv0w1] at hsk
          linear_combination hsk
        have hw0v1 : sympForm w0 v1 = 0 := by rw [sympForm_skew, hv1w0, neg_zero]
        let α := sympForm (A.mulVec w1) w0 / 2
        let β := sympForm (A.mulVec w1) w1 / 2
        have hAw1 : A.mulVec w1 = α • v0 + β • v1 := by
          have h0 := symp_basis_decomp hv0w0 (by rw [hv1w1]; norm_num) hv0v1 hv0w1 hw0v1 hw01
            (A.mulVec w1)
          rw [hw1_orth0, hw1_orth1, hv1w1] at h0
          simp only [zero_div, zero_smul, add_zero] at h0
          exact h0
        let w1' := w1 - α • v1
        have hAw1' : A.mulVec w1' = β • v1 := by
          dsimp [w1']
          rw [sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, hAw1]
          ext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
        have hv0w1' : sympForm v0 w1' = 0 := by
          dsimp [w1']
          rw [sub_eq_add_neg, sympForm_add_right, sympForm_neg_right, sympForm_smul_right,
            hv0w1, hv0v1]; ring
        have hv1w1' : sympForm v1 w1' = 2 := by
          dsimp [w1']
          rw [sub_eq_add_neg, sympForm_add_right, sympForm_neg_right, sympForm_smul_right,
            hv1w1, sympForm_self]; ring
        let γ := sympForm w0 w1' / 2
        let w0' := w0 - γ • v1
        have hv0w0' : sympForm v0 w0' = 2 := by
          dsimp [w0']
          rw [sub_eq_add_neg, sympForm_add_right, sympForm_neg_right, sympForm_smul_right,
            hv0w0, hv0v1]; ring
        have hv1w0' : sympForm v1 w0' = 0 := by
          dsimp [w0']
          rw [sub_eq_add_neg, sympForm_add_right, sympForm_neg_right, sympForm_smul_right,
            hv1w0, sympForm_self]; ring
        have hw0'v1 : sympForm w0' v1 = 0 := by rw [sympForm_skew, hv1w0', neg_zero]
        have hw0'w1' : sympForm w0' w1' = 0 := by
          dsimp [w0', γ]
          rw [sub_eq_add_neg, sympForm_add_left, sympForm_neg_left, sympForm_smul_left,
            hv1w1']; ring
        have hw0_orth0 : sympForm v0 (A.mulVec w0' + w1') = 0 := by
          have hsk := sympForm_cosquare_skew hsymm v0 w0'
          rw [hAv0, sympForm_zero_left] at hsk
          rw [sympForm_add_right, hv0w1']
          linear_combination hsk
        have hw0_orth1 : sympForm v1 (A.mulVec w0' + w1') = 0 := by
          have hsk := sympForm_cosquare_skew hsymm v1 w0'
          change sympForm v0 w0' + sympForm v1 (A.mulVec w0') = 0 at hsk
          rw [hv0w0'] at hsk
          rw [sympForm_add_right, hv1w1']
          linear_combination hsk
        have hw0_w1' : sympForm (A.mulVec w0' + w1') w1' = 0 := by
          have hsk := sympForm_cosquare_skew hsymm w0' w1'
          rw [hAw1', sympForm_smul_right, hw0'v1, mul_zero, add_zero] at hsk
          rw [sympForm_add_left, sympForm_self]
          linear_combination hsk
        let δ := sympForm (A.mulVec w0' + w1') w0' / 2
        have hAw0' : A.mulVec w0' + w1' = δ • v0 := by
          have h0 := symp_basis_decomp hv0w0' (by rw [hv1w1']; norm_num) hv0v1 hv0w1' hw0'v1
            hw0'w1' (A.mulVec w0' + w1')
          rw [hw0_orth0, hw0_orth1, hw0_w1', hv1w1'] at h0
          simpa [δ] using h0
        have hAw0'' : A.mulVec w0' = -w1' + δ • v0 := by linear_combination hAw0'
        have hA2w0' : A.mulVec (A.mulVec w0') = (-β) • v1 := by
          rw [hAw0'', Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, hAw1', hAv0,
            smul_zero, add_zero]
          ext i; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
        have hA3w0' : A.mulVec (A.mulVec (A.mulVec w0')) = 0 := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          have hp : (A * A) * A = A ^ 3 := by simp [pow_succ]
          rw [hp, hA3, Matrix.zero_mulVec]
        have hβ0 : β = 0 := by
          have h3 : (-β) • v0 = 0 := by
            rw [← hA3w0', hA2w0', Matrix.mulVec_smul]
          by_contra hβne
          apply hv
          ext i
          have hi := congrFun h3 i
          simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_eq_zero, neg_eq_zero] at hi
          exact hi.resolve_left hβne
        have hA2_zero : A.mulVec (A.mulVec w0') = 0 := by
          rw [hA2w0', hβ0, neg_zero, zero_smul]
        have h1 := sympForm_cosquare_skew hsymm v1 w0'
        have h2 := sympForm_cosquare_skew hsymm v (A.mulVec w0')
        rw [hA2_zero, sympForm_zero_right, add_zero] at h2
        change sympForm v0 w0' + sympForm v1 (A.mulVec w0') = 0 at h1
        rw [hv0w0', h2] at h1
        exfalso
        norm_num at h1
      · have hex : ∃ z : Fin 4 → ℂ, A.mulVec (A.mulVec (A.mulVec z)) ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hA3
          ext i j
          let ej : Fin 4 → ℂ := fun k ↦ if k = j then 1 else 0
          have h0 := congrFun (hall ej) i
          have hpow : A ^ 3 = A * (A * A) := by simp [pow_succ']
          rw [hpow, Matrix.mul_apply]
          simp only [Matrix.mul_apply]
          simpa [Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, ej] using h0
        obtain ⟨z, hz⟩ := hex
        have hex_pair : ∃ z' : Fin 4 → ℂ, sympForm (A.mulVec (A.mulVec (A.mulVec z'))) z' ≠ 0 := by
          by_cases hzz : sympForm (A.mulVec (A.mulVec (A.mulVec z))) z ≠ 0
          · exact ⟨z, hzz⟩
          · push Not at hzz
            obtain ⟨y, hy⟩ := exists_sympForm_ne_zero hz
            by_cases hyy : sympForm (A.mulVec (A.mulVec (A.mulVec y))) y ≠ 0
            · exact ⟨y, hyy⟩
            · push Not at hyy
              refine ⟨z + y, ?_⟩
              have hA3_add : A.mulVec (A.mulVec (A.mulVec (z + y))) =
                  A.mulVec (A.mulVec (A.mulVec z)) + A.mulVec (A.mulVec (A.mulVec y)) := by
                simp only [Matrix.mulVec_add]
              have hcross : sympForm (A.mulVec (A.mulVec (A.mulVec y))) z =
                  sympForm (A.mulVec (A.mulVec (A.mulVec z))) y := by
                have h1 := sympForm_cosquare_skew hsymm (A.mulVec (A.mulVec y)) z
                have h2 := sympForm_cosquare_skew hsymm (A.mulVec y) (A.mulVec z)
                have h3 := sympForm_cosquare_skew hsymm y (A.mulVec (A.mulVec z))
                rw [sympForm_skew y ((sympCosquare H).mulVec (A.mulVec (A.mulVec z)))] at h3
                linear_combination h1 - h2 + h3
              rw [hA3_add, sympForm_add_left, sympForm_add_right, sympForm_add_right,
                hzz, hyy, hcross, zero_add, add_zero, ← two_mul]
              exact mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hy
        obtain ⟨z', hz'⟩ := hex_pair
        obtain ⟨s, hs⟩ := exists_sqrt_complex (2 / sympForm (A.mulVec (A.mulVec (A.mulVec z'))) z')
        let v0 := s • z'
        let v3 := A.mulVec v0
        let v2 := A.mulVec v3
        let v1 := A.mulVec v2
        have hv0v1 : sympForm v0 v1 = -2 := by
          dsimp [v1, v2, v3, v0]
          simp only [Matrix.mulVec_smul]
          rw [sympForm_smul_left, sympForm_smul_right, sympForm_skew]
          calc s * (s * -sympForm (A.mulVec (A.mulVec (A.mulVec z'))) z')
              = -(s ^ 2 * sympForm (A.mulVec (A.mulVec (A.mulVec z'))) z') := by ring
            _ = -((2 / sympForm (A.mulVec (A.mulVec (A.mulVec z'))) z') *
                  sympForm (A.mulVec (A.mulVec (A.mulVec z'))) z') := by rw [hs]
            _ = -2 := by field_simp [hz']
        have hAv1 : A.mulVec v1 = 0 := by
          dsimp [v1, v2, v3, v0]
          simp only [Matrix.mulVec_smul]
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          have hpow : ((A * A) * A) * A = A ^ 4 := by simp [pow_succ]
          rw [hpow, hnilp, Matrix.zero_mulVec, smul_zero]
        have hv0v2 : sympForm v0 v2 = 0 := by
          have hsk := sympForm_cosquare_skew hsymm v0 v3
          change sympForm v3 v3 + sympForm v0 v2 = 0 at hsk
          rw [sympForm_self] at hsk
          linear_combination hsk
        have hv1v3 : sympForm v1 v3 = 0 := by
          have hsk := sympForm_cosquare_skew hsymm v1 v0
          change sympForm (A.mulVec v1) v0 + sympForm v1 v3 = 0 at hsk
          rw [hAv1, sympForm_zero_left] at hsk
          linear_combination hsk
        have hv1v2 : sympForm v1 v2 = 0 := by
          have hsk := sympForm_cosquare_skew hsymm v1 v3
          change sympForm (A.mulVec v1) v3 + sympForm v1 v2 = 0 at hsk
          rw [hAv1, sympForm_zero_left, zero_add] at hsk
          exact hsk
        obtain ⟨α, hα⟩ := exists_sqrt_complex (-sympForm v0 v3 / 2)
        let u0 := v0 + α • v3
        let u3 := A.mulVec u0
        let u2 := A.mulVec u3
        let u1 := A.mulVec u2
        have hu3_eq : u3 = v3 + α • v2 := by
          change A.mulVec (v0 + α • v3) = v3 + α • v2
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul]; rfl
        have hu2_eq : u2 = v2 + α • v1 := by
          change A.mulVec u3 = v2 + α • v1
          rw [hu3_eq]
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul]; rfl
        have hu1_eq : u1 = v1 := by
          change A.mulVec u2 = v1
          rw [hu2_eq, Matrix.mulVec_add, Matrix.mulVec_smul, hAv1, smul_zero, add_zero]
        have hAu1 : A.mulVec u1 = 0 := by rw [hu1_eq, hAv1]
        have hu0u1 : sympForm u0 u1 = -2 := by
          rw [hu1_eq]
          change sympForm (v0 + α • v3) v1 = -2
          rw [sympForm_add_left, sympForm_smul_left α v3 v1, hv0v1, sympForm_skew v3 v1, hv1v3]
          ring
        have hu2u3 : sympForm u2 u3 = -2 := by
          have hsk := sympForm_cosquare_skew hsymm u2 u0
          change sympForm u1 u0 + sympForm u2 u3 = 0 at hsk
          rw [sympForm_skew u1 u0, hu0u1] at hsk
          linear_combination hsk
        have hu0u2 : sympForm u0 u2 = 0 := by
          have hsk := sympForm_cosquare_skew hsymm u0 u3
          change sympForm u3 u3 + sympForm u0 u2 = 0 at hsk
          rw [sympForm_self] at hsk
          linear_combination hsk
        have hu1u3 : sympForm u1 u3 = 0 := by
          have hsk := sympForm_cosquare_skew hsymm u1 u0
          change sympForm (A.mulVec u1) u0 + sympForm u1 u3 = 0 at hsk
          rw [hAu1, sympForm_zero_left] at hsk
          linear_combination hsk
        have hu1u2 : sympForm u1 u2 = 0 := by
          have hsk := sympForm_cosquare_skew hsymm u3 u1
          change sympForm u2 u1 + sympForm u3 (A.mulVec u1) = 0 at hsk
          rw [hAu1, sympForm_zero_right, sympForm_skew u2 u1] at hsk
          linear_combination -hsk
        have hu0u3 : sympForm u0 u3 = 0 := by
          rw [hu3_eq]
          change sympForm (v0 + α • v3) (v3 + α • v2) = 0
          rw [sympForm_add_left, sympForm_add_right, sympForm_add_right,
            sympForm_smul_left α v3 _, sympForm_smul_right α v0 v2,
            sympForm_smul_right α (α • v3) v2, sympForm_smul_left α v3 v2,
            hv0v2, sympForm_self, sympForm_skew v3 v2]
          have hv2v3 : sympForm v2 v3 = -2 := by
            have h0 := hu2u3
            rw [hu2_eq, hu3_eq] at h0
            rw [sympForm_add_left, sympForm_add_right, sympForm_add_right,
              sympForm_smul_left α v1 _, sympForm_smul_right α v2 v2,
              sympForm_smul_right α (α • v1) v2, sympForm_smul_left α v1 v2,
              sympForm_self, hv1v3, hv1v2] at h0
            linear_combination h0
          rw [hv2v3]
          calc sympForm v0 v3 + α * 0 + (α * 0 + α * (α * - -2))
              = sympForm v0 v3 + 2 * α ^ 2 := by ring
            _ = sympForm v0 v3 + 2 * (-sympForm v0 v3 / 2) := by rw [hα]
            _ = 0 := by ring
        exact exists_model_of_nilp4_chain hsymm hH hu0u1 hu2u3 hu0u2 hu0u3 hu1u2 hu1u3
          rfl rfl rfl hAu1

/-- Every $4 \times 4$ complex matrix whose skew-symmetric part has been normalized to
$\mathrm{diag}(J_2, J_2)$ is congruent to `m.toMatrix` for some `m : Heisenberg5Model`. -/
theorem exists_model_of_skew_rank4_norm
    {M H : Matrix (Fin 4) (Fin 4) ℂ} (hsymm : Hᵀ = H)
    (hH : ∀ i j : Fin 4, 2 * M i j = H i j +
      (match i, j with
       | 0, 1 => 2 | 1, 0 => -2 | 2, 3 => 2 | 3, 2 => -2 | _, _ => 0)) :
    ∃ m : Heisenberg5Model, Matrix.IsCongruent M m.toMatrix := by
  let A := sympCosquare H
  by_cases hnonzero : ∃ (β : ℂ) (u0 : Fin 4 → ℂ), β ≠ 0 ∧ u0 ≠ 0 ∧ A.mulVec u0 = β • u0
  · obtain ⟨β, u0, hβ, hu0, hAu0⟩ := hnonzero
    exact exists_model_of_nonzero_eig hsymm hH hβ hu0 hAu0
  · push Not at hnonzero
    let f : Module.End ℂ (Fin 4 → ℂ) := A.toLin'
    let K : ℕ → Submodule ℂ (Fin 4 → ℂ) := fun k ↦ LinearMap.ker (f ^ k)
    have hmono : Monotone K := by
      intro a b hab x hx
      rw [LinearMap.mem_ker] at hx ⊢
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      rw [add_comm, pow_add, mul_apply_eq_comp, hx, map_zero]
    have h0 : Module.finrank ℂ (K 0) = 0 := by
      rw [Submodule.finrank_eq_zero]
      ext x
      simp [K, pow_zero]
    have h4 : Module.finrank ℂ (K 4) ≤ 4 := by
      simpa using Submodule.finrank_le (K 4)
    have hle1 := Submodule.finrank_mono (hmono (by omega : 0 ≤ 1))
    have hle2 := Submodule.finrank_mono (hmono (by omega : 1 ≤ 2))
    have hle3 := Submodule.finrank_mono (hmono (by omega : 2 ≤ 3))
    have hle4 := Submodule.finrank_mono (hmono (by omega : 3 ≤ 4))
    have heq_step : ∀ k : ℕ, K k = K (k + 1) → K (k + 1) = K (k + 2) := by
      intro k hk
      refine le_antisymm (hmono (Nat.le_succ _)) (fun x hx ↦ ?_)
      rw [LinearMap.mem_ker, pow_succ', mul_apply_eq_comp] at hx ⊢
      have hx' : f x ∈ K (k + 1) := by
        rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_succ, pow_succ']; exact hx
      rw [← hk] at hx'
      rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_succ] at hx'
      change (f ^ (k + 1)) x = 0 at hx'
      rwa [pow_succ', mul_apply_eq_comp] at hx'
    have hK4_top : K 4 = ⊤ := by
      by_cases hfull : Module.finrank ℂ (K 4) = 4
      · exact Submodule.eq_top_of_finrank_eq (by simp [hfull])
      · have hK34 : K 3 = K 4 := by
          by_cases h01 : Module.finrank ℂ (K 0) = Module.finrank ℂ (K 1)
          · have h01' := Submodule.eq_of_le_of_finrank_eq (hmono (by omega : 0 ≤ 1)) h01
            exact heq_step 2 (heq_step 1 (heq_step 0 h01'))
          · by_cases h12 : Module.finrank ℂ (K 1) = Module.finrank ℂ (K 2)
            · have h12' := Submodule.eq_of_le_of_finrank_eq (hmono (by omega : 1 ≤ 2)) h12
              exact heq_step 2 (heq_step 1 h12')
            · by_cases h23 : Module.finrank ℂ (K 2) = Module.finrank ℂ (K 3)
              · have h23' := Submodule.eq_of_le_of_finrank_eq (hmono (by omega : 2 ≤ 3)) h23
                exact heq_step 2 h23'
              · have h34 : Module.finrank ℂ (K 3) = Module.finrank ℂ (K 4) := by omega
                exact Submodule.eq_of_le_of_finrank_eq (hmono (by omega : 3 ≤ 4)) h34
        by_contra hne
        have hinv : ∀ x ∈ K 4, f x ∈ K 4 := by
          intro x hx
          rw [LinearMap.mem_ker] at hx ⊢
          have hcomm : (f ^ 4) (f x) = f ((f ^ 4) x) := by
            rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ', ← pow_succ]
          rw [hcomm, hx, map_zero]
        let fbar : Module.End ℂ ((Fin 4 → ℂ) ⧸ K 4) :=
          Submodule.mapQ (K 4) (K 4) f (fun x hx ↦ hinv x hx)
        have : Nontrivial ((Fin 4 → ℂ) ⧸ K 4) := Submodule.Quotient.nontrivial_iff.mpr hne
        obtain ⟨β, hβ⟩ := Module.End.exists_eigenvalue fbar
        obtain ⟨q, hq⟩ := hβ.exists_hasEigenvector
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (K 4) q
        have hx_not_mem : x ∉ K 4 := fun hx ↦ hq.2 ((Submodule.Quotient.mk_eq_zero _).mpr hx)
        have heig_mem : f x - β • x ∈ K 4 := by
          have h0 : (K 4).mkQ (f x - β • x) = 0 := by
            rw [map_sub, map_smul]
            change fbar ((K 4).mkQ x) - β • (K 4).mkQ x = 0
            rw [hq.apply_eq_smul, sub_self]
          exact (Submodule.ker_mkQ (K 4)) ▸ LinearMap.mem_ker.mpr h0
        by_cases hβ0 : β = 0
        · subst hβ0
          rw [zero_smul, sub_zero] at heig_mem
          rw [← hK34] at heig_mem
          apply hx_not_mem
          rw [LinearMap.mem_ker, pow_succ', mul_apply_eq_comp]
          exact heig_mem
        · let y := (f ^ 4) x
          have hy_ne : y ≠ 0 := fun hy ↦ hx_not_mem hy
          have hAy : A.mulVec y = β • y := by
            have h0 : (f ^ 4) (f x - β • x) = 0 := heig_mem
            rw [map_sub, map_smul] at h0
            have hcomm : (f ^ 4) (f x) = f ((f ^ 4) x) := by
              rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ', ← pow_succ]
            rw [hcomm] at h0
            exact sub_eq_zero.mp h0
          exact hnonzero β y hβ0 hy_ne hAy
    have hnilp : A ^ 4 = 0 := by
      ext i j
      let ej : Fin 4 → ℂ := fun k ↦ if k = j then 1 else 0
      have h0 : (f ^ 4) ej = 0 := by
        have hmem : ej ∈ K 4 := by rw [hK4_top]; trivial
        exact hmem
      have h0' : (Matrix.toLin' (A ^ 4)) ej = 0 := by
        rw [Matrix.toLin'_pow]
        exact h0
      have hi := congrFun h0' i
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, ej] at hi
      simpa using hi
    exact exists_model_of_nilp hsymm hH hnilp

end SymplecticFour

end Papers.arxiv_2406_07557
