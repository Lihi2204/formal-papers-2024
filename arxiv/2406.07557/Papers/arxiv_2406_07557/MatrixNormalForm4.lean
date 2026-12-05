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

public import Papers.arxiv_2406_07557.SymplecticNormalForm4
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# Canonical Congruence Normal Forms for $4 \times 4$ Complex Matrices

This module proves that every nonzero $4 \times 4$ complex matrix is congruent over
$\mathrm{GL}_4(\mathbb{C})$ to `m.toMatrix` for a canonical model `m : Heisenberg5Model`
(`m.IsCanonical`), completing the matrix-congruence classification underlying Theorem 3 of Ivan
Kaygorodov and Yury Volkov, *Degenerations of noncommutative Heisenberg algebras*, Communications
in Algebra (2023) (`arXiv:2406.07557v1`).

## Main declarations

* `Papers.arxiv_2406_07557.exists_model_congruent`: every nonzero $4 \times 4$ complex matrix is
  congruent to `m.toMatrix` for some `m : Heisenberg5Model`.
* `Papers.arxiv_2406_07557.exists_canonical_model_congruent`: every nonzero $4 \times 4$ complex
  matrix is congruent to `m.toMatrix` for a canonical `m : Heisenberg5Model` (`m.IsCanonical`).

## Source correspondence

* `main.tex`, lines 263–391 (classification of $4 \times 4$ complex
  matrices under congruence into $\mathfrak{H}_{01}$–$\mathfrak{H}_{15}$).
-/

@[expose] public section

namespace Papers.arxiv_2406_07557

open AlgebraVariety
open scoped Matrix

/-! ### Block-Diagonal Matrix Helpers -/

section Helpers

private lemma blockDiag1_3_eq_rowMat4 (a : ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ) :
    blockDiag1_3 a B =
      rowMat4 a 0 0 0
        0 (B 0 0) (B 0 1) (B 0 2)
        0 (B 1 0) (B 1 1) (B 1 2)
        0 (B 2 0) (B 2 1) (B 2 2) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma blockDiag2_2_eq_rowMat4 (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiag2_2 A B =
      rowMat4 (A 0 0) (A 0 1) 0 0
        (A 1 0) (A 1 1) 0 0
        0 0 (B 0 0) (B 0 1)
        0 0 (B 1 0) (B 1 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

end Helpers

/-! ### Symmetric $4 \times 4$ Matrices -/

section SymmetricFour

private lemma exists_model_of_symm_pivot (M : Matrix (Fin 4) (Fin 4) ℂ)
    (hsymm : Mᵀ = M) (h00 : M 0 0 ≠ 0) :
    ∃ m : Heisenberg5Model, Matrix.IsCongruent M m.toMatrix := by
  let a := M 0 0
  let p1 := -M 0 1 * a⁻¹
  let p2 := -M 0 2 * a⁻¹
  let p3 := -M 0 3 * a⁻¹
  let P := rowMat4 1 0 0 0 p1 1 0 0 p2 0 1 0 p3 0 0 1
  let B : Matrix (Fin 3) (Fin 3) ℂ :=
    rowMat3 (p1 * M 0 1 + M 1 1) (p1 * M 0 2 + M 1 2) (p1 * M 0 3 + M 1 3)
      (p2 * M 0 1 + M 2 1) (p2 * M 0 2 + M 2 2) (p2 * M 0 3 + M 2 3)
      (p3 * M 0 1 + M 3 1) (p3 * M 0 2 + M 3 2) (p3 * M 0 3 + M 3 3)
  have h10 : M 1 0 = M 0 1 := congrFun (congrFun hsymm 0) 1
  have h20 : M 2 0 = M 0 2 := congrFun (congrFun hsymm 0) 2
  have h30 : M 3 0 = M 0 3 := congrFun (congrFun hsymm 0) 3
  have hcongr : Matrix.IsCongruent M (blockDiag1_3 a B) := by
    rw [blockDiag1_3_eq_rowMat4]
    refine congruence4_of_fun P (by simp only [P, rowMat4_apply]; norm_num) ?_
    intro i j
    fin_cases i <;> fin_cases j <;>
      (dsimp only;
       simp only [P, B, rowMat4_apply, rowMat3_apply, h10, h20, h30];
       dsimp [p1, p2, p3, a])
    · ring
    all_goals (field_simp [h00]; ring)
  obtain ⟨c, hc⟩ := exists_canon3_congruent B
  obtain ⟨m, hm⟩ := exists_model_blockDiag1_3 (Or.inl h00)
  exact ⟨m, isCongruent_trans hcongr
    (isCongruent_trans (isCongruent_blockDiag1_3 (Matrix.IsCongruent.refl _) hc) hm)⟩

private lemma exists_model_of_symm (M : Matrix (Fin 4) (Fin 4) ℂ)
    (hsymm : Mᵀ = M) (hM : M ≠ 0) :
    ∃ m : Heisenberg5Model, Matrix.IsCongruent M m.toMatrix := by
  by_cases h00 : M 0 0 ≠ 0
  · exact exists_model_of_symm_pivot M hsymm h00
  · push Not at h00
    by_cases h11 : M 1 1 ≠ 0
    · let P := rowMat4 0 1 0 0 1 0 0 0 0 0 1 0 0 0 0 1
      have hP : P.det ≠ 0 := by rw [det_fin_four]; simp only [P, rowMat4_apply]; norm_num
      have hsymm' : (P * M * Pᵀ)ᵀ = P * M * Pᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hsymm,
          Matrix.mul_assoc]
      have h00' : (P * M * Pᵀ) 0 0 ≠ 0 := by
        simpa [P, Matrix.mul_apply, Fin.sum_univ_four] using h11
      obtain ⟨m, hm⟩ := exists_model_of_symm_pivot (P * M * Pᵀ) hsymm' h00'
      exact ⟨m, isCongruent_trans (isCongruent_of_det_ne_zero P hP rfl) hm⟩
    · push Not at h11
      by_cases h22 : M 2 2 ≠ 0
      · let P := rowMat4 0 0 1 0 0 1 0 0 1 0 0 0 0 0 0 1
        have hP : P.det ≠ 0 := by rw [det_fin_four]; simp only [P, rowMat4_apply]; norm_num
        have hsymm' : (P * M * Pᵀ)ᵀ = P * M * Pᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hsymm,
            Matrix.mul_assoc]
        have h00' : (P * M * Pᵀ) 0 0 ≠ 0 := by
          simpa [P, Matrix.mul_apply, Fin.sum_univ_four] using h22
        obtain ⟨m, hm⟩ := exists_model_of_symm_pivot (P * M * Pᵀ) hsymm' h00'
        exact ⟨m, isCongruent_trans (isCongruent_of_det_ne_zero P hP rfl) hm⟩
      · push Not at h22
        by_cases h33 : M 3 3 ≠ 0
        · let P := rowMat4 0 0 0 1 0 1 0 0 0 0 1 0 1 0 0 0
          have hP : P.det ≠ 0 := by rw [det_fin_four]; simp only [P, rowMat4_apply]; norm_num
          have hsymm' : (P * M * Pᵀ)ᵀ = P * M * Pᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hsymm,
              Matrix.mul_assoc]
          have h00' : (P * M * Pᵀ) 0 0 ≠ 0 := by
            simpa [P, Matrix.mul_apply, Fin.sum_univ_four] using h33
          obtain ⟨m, hm⟩ := exists_model_of_symm_pivot (P * M * Pᵀ) hsymm' h00'
          exact ⟨m, isCongruent_trans (isCongruent_of_det_ne_zero P hP rfl) hm⟩
        · push Not at h33
          have hoff : ∃ i j : Fin 4, i < j ∧ M i j ≠ 0 := by
            by_contra hall
            push Not at hall
            apply hM
            ext i j
            rcases lt_trichotomy i j with hlt | rfl | hgt
            · exact hall i j hlt
            · fin_cases i <;> assumption
            · have hsym := congrFun (congrFun hsymm i) j
              dsimp at hsym
              rw [← hsym]
              exact hall j i hgt
          obtain ⟨i, j, hlt, hmij⟩ := hoff
          have hstep : ∀ (P : Matrix (Fin 4) (Fin 4) ℂ), P.det ≠ 0 → (P * M * Pᵀ) 0 0 ≠ 0 →
              ∃ m : Heisenberg5Model, Matrix.IsCongruent M m.toMatrix := by
            intro P hP h00'
            have hsymm' : (P * M * Pᵀ)ᵀ = P * M * Pᵀ := by
              rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hsymm,
                Matrix.mul_assoc]
            obtain ⟨m, hm⟩ := exists_model_of_symm_pivot (P * M * Pᵀ) hsymm' h00'
            exact ⟨m, isCongruent_trans (isCongruent_of_det_ne_zero P hP rfl) hm⟩
          fin_cases i <;> fin_cases j <;> (try exact absurd hlt (by decide))
          · refine hstep (rowMat4 1 1 0 0 1 0 0 0 0 0 1 0 0 0 0 1)
              (by rw [det_fin_four]; simp only [rowMat4_apply]; norm_num) ?_
            have hm10 : M 1 0 = M 0 1 := congrFun (congrFun hsymm 0) 1
            simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, rowMat4_apply,
              h00, h11, hm10]
            intro h
            have hzero : 2 * M 0 1 = 0 := by linear_combination h
            exact mul_ne_zero (by norm_num) hmij hzero
          · refine hstep (rowMat4 1 0 1 0 0 1 0 0 1 0 0 0 0 0 0 1)
              (by rw [det_fin_four]; simp only [rowMat4_apply]; norm_num) ?_
            have hm20 : M 2 0 = M 0 2 := congrFun (congrFun hsymm 0) 2
            simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, rowMat4_apply,
              h00, h22, hm20]
            intro h
            have hzero : 2 * M 0 2 = 0 := by linear_combination h
            exact mul_ne_zero (by norm_num) hmij hzero
          · refine hstep (rowMat4 1 0 0 1 0 1 0 0 0 0 1 0 1 0 0 0)
              (by rw [det_fin_four]; simp only [rowMat4_apply]; norm_num) ?_
            have hm30 : M 3 0 = M 0 3 := congrFun (congrFun hsymm 0) 3
            simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, rowMat4_apply,
              h00, h33, hm30]
            intro h
            have hzero : 2 * M 0 3 = 0 := by linear_combination h
            exact mul_ne_zero (by norm_num) hmij hzero
          · refine hstep (rowMat4 0 1 1 0 1 0 0 0 0 0 1 0 0 0 0 1)
              (by rw [det_fin_four]; simp only [rowMat4_apply]; norm_num) ?_
            have hm21 : M 2 1 = M 1 2 := congrFun (congrFun hsymm 1) 2
            simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, rowMat4_apply,
              h11, h22, hm21]
            intro h
            have hzero : 2 * M 1 2 = 0 := by linear_combination h
            exact mul_ne_zero (by norm_num) hmij hzero
          · refine hstep (rowMat4 0 1 0 1 1 0 0 0 0 0 1 0 0 0 0 1)
              (by rw [det_fin_four]; simp only [rowMat4_apply]; norm_num) ?_
            have hm31 : M 3 1 = M 1 3 := congrFun (congrFun hsymm 1) 3
            simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, rowMat4_apply,
              h11, h33, hm31]
            intro h
            have hzero : 2 * M 1 3 = 0 := by linear_combination h
            exact mul_ne_zero (by norm_num) hmij hzero
          · refine hstep (rowMat4 0 0 1 1 0 1 0 0 1 0 0 0 0 0 0 1)
              (by rw [det_fin_four]; simp only [rowMat4_apply]; norm_num) ?_
            have hm32 : M 3 2 = M 2 3 := congrFun (congrFun hsymm 2) 3
            simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, rowMat4_apply,
              h22, h33, hm32]
            intro h
            have hzero : 2 * M 2 3 = 0 := by linear_combination h
            exact mul_ne_zero (by norm_num) hmij hzero

end SymmetricFour

/-! ### Skew-Part Normalization and Rank-2 Skew Case -/

section SkewRankTwo

private lemma exists_skew_first_block (M : Matrix (Fin 4) (Fin 4) ℂ) (hskew : Mᵀ ≠ M) :
    ∃ N : Matrix (Fin 4) (Fin 4) ℂ,
      Matrix.IsCongruent M N ∧
      N 0 1 - N 1 0 = 2 ∧
      N 0 2 = N 2 0 ∧ N 0 3 = N 3 0 ∧ N 1 2 = N 2 1 ∧ N 1 3 = N 3 1 := by
  have hstep1 : ∀ L : Matrix (Fin 4) (Fin 4) ℂ, L 0 1 - L 1 0 ≠ 0 →
      ∃ N : Matrix (Fin 4) (Fin 4) ℂ,
        Matrix.IsCongruent L N ∧
        N 0 1 - N 1 0 = 2 ∧
        N 0 2 = N 2 0 ∧ N 0 3 = N 3 0 ∧ N 1 2 = N 2 1 ∧ N 1 3 = N 3 1 := by
    intro L hk01
    let k01 := L 0 1 - L 1 0
    let k02 := L 0 2 - L 2 0
    let k03 := L 0 3 - L 3 0
    let k12 := L 1 2 - L 2 1
    let k13 := L 1 3 - L 3 1
    let P := rowMat4 (2 * k01⁻¹) 0 0 0
      0 1 0 0
      (k12 * k01⁻¹) (-k02 * k01⁻¹) 1 0
      (k13 * k01⁻¹) (-k03 * k01⁻¹) 0 1
    have hP : P.det ≠ 0 := by
      rw [det_fin_four]
      simp only [P, rowMat4_apply]
      intro hdet0
      have hEq : 2 * k01⁻¹ = 0 := by linear_combination hdet0
      exact mul_ne_zero (by norm_num) (inv_ne_zero hk01) hEq
    refine ⟨P * L * Pᵀ, isCongruent_of_det_ne_zero P hP rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [P, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, rowMat4_apply]
      have hinv : k01 * k01⁻¹ = 1 := mul_inv_cancel₀ hk01
      calc _ = 2 * (k01 * k01⁻¹) := by dsimp [k01]; ring
        _ = 2 := by rw [hinv, mul_one]
    · simp only [P, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, rowMat4_apply]
      have hinv : k01 * k01⁻¹ = 1 := mul_inv_cancel₀ hk01
      have hdiff :
          ((2 * k01⁻¹ * L 0 0 + 0 * L 1 0 + 0 * L 2 0 + 0 * L 3 0) * (k12 * k01⁻¹) +
          (2 * k01⁻¹ * L 0 1 + 0 * L 1 1 + 0 * L 2 1 + 0 * L 3 1) * (-k02 * k01⁻¹) +
          (2 * k01⁻¹ * L 0 2 + 0 * L 1 2 + 0 * L 2 2 + 0 * L 3 2) * 1 +
          (2 * k01⁻¹ * L 0 3 + 0 * L 1 3 + 0 * L 2 3 + 0 * L 3 3) * 0) -
          ((k12 * k01⁻¹ * L 0 0 + -k02 * k01⁻¹ * L 1 0 + 1 * L 2 0 + 0 * L 3 0) * (2 * k01⁻¹) +
          (k12 * k01⁻¹ * L 0 1 + -k02 * k01⁻¹ * L 1 1 + 1 * L 2 1 + 0 * L 3 1) * 0 +
          (k12 * k01⁻¹ * L 0 2 + -k02 * k01⁻¹ * L 1 2 + 1 * L 2 2 + 0 * L 3 2) * 0 +
          (k12 * k01⁻¹ * L 0 3 + -k02 * k01⁻¹ * L 1 3 + 1 * L 2 3 + 0 * L 3 3) * 0) =
          2 * k01⁻¹ * (k02 - k02 * (k01 * k01⁻¹)) := by dsimp [k01, k02, k12]; ring
      rw [hinv] at hdiff
      linear_combination hdiff
    · simp only [P, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, rowMat4_apply]
      have hinv : k01 * k01⁻¹ = 1 := mul_inv_cancel₀ hk01
      have hdiff :
          ((2 * k01⁻¹ * L 0 0 + 0 * L 1 0 + 0 * L 2 0 + 0 * L 3 0) * (k13 * k01⁻¹) +
          (2 * k01⁻¹ * L 0 1 + 0 * L 1 1 + 0 * L 2 1 + 0 * L 3 1) * (-k03 * k01⁻¹) +
          (2 * k01⁻¹ * L 0 2 + 0 * L 1 2 + 0 * L 2 2 + 0 * L 3 2) * 0 +
          (2 * k01⁻¹ * L 0 3 + 0 * L 1 3 + 0 * L 2 3 + 0 * L 3 3) * 1) -
          ((k13 * k01⁻¹ * L 0 0 + -k03 * k01⁻¹ * L 1 0 + 0 * L 2 0 + 1 * L 3 0) * (2 * k01⁻¹) +
          (k13 * k01⁻¹ * L 0 1 + -k03 * k01⁻¹ * L 1 1 + 0 * L 2 1 + 1 * L 3 1) * 0 +
          (k13 * k01⁻¹ * L 0 2 + -k03 * k01⁻¹ * L 1 2 + 0 * L 2 2 + 1 * L 3 2) * 0 +
          (k13 * k01⁻¹ * L 0 3 + -k03 * k01⁻¹ * L 1 3 + 0 * L 2 3 + 1 * L 3 3) * 0) =
          2 * k01⁻¹ * (k03 - k03 * (k01 * k01⁻¹)) := by dsimp [k01, k03, k13]; ring
      rw [hinv] at hdiff
      linear_combination hdiff
    · simp only [P, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, rowMat4_apply]
      have hinv : k01 * k01⁻¹ = 1 := mul_inv_cancel₀ hk01
      have hdiff :
          ((0 * L 0 0 + 1 * L 1 0 + 0 * L 2 0 + 0 * L 3 0) * (k12 * k01⁻¹) +
          (0 * L 0 1 + 1 * L 1 1 + 0 * L 2 1 + 0 * L 3 1) * (-k02 * k01⁻¹) +
          (0 * L 0 2 + 1 * L 1 2 + 0 * L 2 2 + 0 * L 3 2) * 1 +
          (0 * L 0 3 + 1 * L 1 3 + 0 * L 2 3 + 0 * L 3 3) * 0) -
          ((k12 * k01⁻¹ * L 0 0 + -k02 * k01⁻¹ * L 1 0 + 1 * L 2 0 + 0 * L 3 0) * 0 +
          (k12 * k01⁻¹ * L 0 1 + -k02 * k01⁻¹ * L 1 1 + 1 * L 2 1 + 0 * L 3 1) * 1 +
          (k12 * k01⁻¹ * L 0 2 + -k02 * k01⁻¹ * L 1 2 + 1 * L 2 2 + 0 * L 3 2) * 0 +
          (k12 * k01⁻¹ * L 0 3 + -k02 * k01⁻¹ * L 1 3 + 1 * L 2 3 + 0 * L 3 3) * 0) =
          k12 - k12 * (k01 * k01⁻¹) := by dsimp [k01, k02, k12]; ring
      rw [hinv] at hdiff
      linear_combination hdiff
    · simp only [P, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, rowMat4_apply]
      have hinv : k01 * k01⁻¹ = 1 := mul_inv_cancel₀ hk01
      have hdiff :
          ((0 * L 0 0 + 1 * L 1 0 + 0 * L 2 0 + 0 * L 3 0) * (k13 * k01⁻¹) +
          (0 * L 0 1 + 1 * L 1 1 + 0 * L 2 1 + 0 * L 3 1) * (-k03 * k01⁻¹) +
          (0 * L 0 2 + 1 * L 1 2 + 0 * L 2 2 + 0 * L 3 2) * 0 +
          (0 * L 0 3 + 1 * L 1 3 + 0 * L 2 3 + 0 * L 3 3) * 1) -
          ((k13 * k01⁻¹ * L 0 0 + -k03 * k01⁻¹ * L 1 0 + 0 * L 2 0 + 1 * L 3 0) * 0 +
          (k13 * k01⁻¹ * L 0 1 + -k03 * k01⁻¹ * L 1 1 + 0 * L 2 1 + 1 * L 3 1) * 1 +
          (k13 * k01⁻¹ * L 0 2 + -k03 * k01⁻¹ * L 1 2 + 0 * L 2 2 + 1 * L 3 2) * 0 +
          (k13 * k01⁻¹ * L 0 3 + -k03 * k01⁻¹ * L 1 3 + 0 * L 2 3 + 1 * L 3 3) * 0) =
          k13 - k13 * (k01 * k01⁻¹) := by dsimp [k01, k03, k13]; ring
      rw [hinv] at hdiff
      linear_combination hdiff
  have hex : ∃ i j : Fin 4, i ≠ j ∧ M i j - M j i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hskew
    ext i j
    by_cases hij : i = j
    · subst hij; rfl
    · exact sub_eq_zero.mp (hall j i (Ne.symm hij))
  obtain ⟨i, j, hij, hkij⟩ := hex
  have hex_lt : ∃ i j : Fin 4, i < j ∧ M i j - M j i ≠ 0 := by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact ⟨i, j, hlt, hkij⟩
    · exact (hij rfl).elim
    · exact ⟨j, i, hgt, fun h ↦ hkij (by linear_combination -h)⟩
  obtain ⟨i, j, hlt, hkij'⟩ := hex_lt
  fin_cases i <;> fin_cases j <;> (try exact absurd hlt (by decide))
  · exact hstep1 M hkij'
  · let P := rowMat4 1 0 0 0 0 0 1 0 0 1 0 0 0 0 0 1
    have hP : P.det ≠ 0 := by rw [det_fin_four]; simp only [P, rowMat4_apply]; norm_num
    obtain ⟨N, hN, hrest⟩ := hstep1 (P * M * Pᵀ) (by
      simpa [P, Matrix.mul_apply, Fin.sum_univ_four] using hkij')
    exact ⟨N, isCongruent_trans (isCongruent_of_det_ne_zero P hP rfl) hN, hrest⟩
  · let P := rowMat4 1 0 0 0 0 0 0 1 0 0 1 0 0 1 0 0
    have hP : P.det ≠ 0 := by rw [det_fin_four]; simp only [P, rowMat4_apply]; norm_num
    obtain ⟨N, hN, hrest⟩ := hstep1 (P * M * Pᵀ) (by
      simpa [P, Matrix.mul_apply, Fin.sum_univ_four] using hkij')
    exact ⟨N, isCongruent_trans (isCongruent_of_det_ne_zero P hP rfl) hN, hrest⟩
  · let P := rowMat4 0 1 0 0 0 0 1 0 1 0 0 0 0 0 0 1
    have hP : P.det ≠ 0 := by rw [det_fin_four]; simp only [P, rowMat4_apply]; norm_num
    obtain ⟨N, hN, hrest⟩ := hstep1 (P * M * Pᵀ) (by
      simpa [P, Matrix.mul_apply, Fin.sum_univ_four] using hkij')
    exact ⟨N, isCongruent_trans (isCongruent_of_det_ne_zero P hP rfl) hN, hrest⟩
  · let P := rowMat4 0 1 0 0 0 0 0 1 0 0 1 0 1 0 0 0
    have hP : P.det ≠ 0 := by rw [det_fin_four]; simp only [P, rowMat4_apply]; norm_num
    obtain ⟨N, hN, hrest⟩ := hstep1 (P * M * Pᵀ) (by
      simpa [P, Matrix.mul_apply, Fin.sum_univ_four] using hkij')
    exact ⟨N, isCongruent_trans (isCongruent_of_det_ne_zero P hP rfl) hN, hrest⟩
  · let P := rowMat4 0 0 1 0 0 0 0 1 1 0 0 0 0 1 0 0
    have hP : P.det ≠ 0 := by rw [det_fin_four]; simp only [P, rowMat4_apply]; norm_num
    obtain ⟨N, hN, hrest⟩ := hstep1 (P * M * Pᵀ) (by
      simpa [P, Matrix.mul_apply, Fin.sum_univ_four] using hkij')
    exact ⟨N, isCongruent_trans (isCongruent_of_det_ne_zero P hP rfl) hN, hrest⟩

private lemma schurComplement4_33 (X : Matrix (Fin 4) (Fin 4) ℂ)
    (h03 : X 0 3 = X 3 0) (h13 : X 1 3 = X 3 1) (h23 : X 2 3 = X 3 2) (h33 : X 3 3 ≠ 0) :
    let piv := X 3 3
    let r0 := -X 0 3 * piv⁻¹
    let r1 := -X 1 3 * piv⁻¹
    let r2 := -X 2 3 * piv⁻¹
    let B : Matrix (Fin 3) (Fin 3) ℂ :=
      rowMat3 (X 0 0 + r0 * X 3 0) (X 0 1 + r0 * X 3 1) (X 0 2 + r0 * X 3 2)
        (X 1 0 + r1 * X 3 0) (X 1 1 + r1 * X 3 1) (X 1 2 + r1 * X 3 2)
        (X 2 0 + r2 * X 3 0) (X 2 1 + r2 * X 3 1) (X 2 2 + r2 * X 3 2)
    Matrix.IsCongruent X (blockDiag1_3 piv B) := by
  intro piv r0 r1 r2 B
  rw [blockDiag1_3_eq_rowMat4]
  refine congruence4_of_fun
    (rowMat4 0 0 0 1 1 0 0 r0 0 1 0 r1 0 0 1 r2)
    (by simp only [rowMat4_apply]; norm_num) ?_
  intro i j
  fin_cases i <;> fin_cases j <;>
    (dsimp only;
     simp only [B, r0, r1, r2, piv, rowMat4_apply, rowMat3_apply, h03, h13, h23];
     field_simp [h33]; ring)

private lemma exists_model_of_skew_rank2_norm (a b d c1 c2 e1 e2 f11 f12 f22 : ℂ) :
    ∃ m : Heisenberg5Model,
      Matrix.IsCongruent
        (rowMat4 a (b + 1) c1 c2 (b - 1) d e1 e2 c1 e1 f11 f12 c2 e2 f12 f22) m.toMatrix := by
  let M := rowMat4 a (b + 1) c1 c2 (b - 1) d e1 e2 c1 e1 f11 f12 c2 e2 f12 f22
  by_cases hF : f11 = 0 ∧ f12 = 0 ∧ f22 = 0
  · rcases hF with ⟨hf11, hf12, hf22⟩
    subst hf11; subst hf12; subst hf22
    by_cases hC0 : c1 = 0 ∧ c2 = 0 ∧ e1 = 0 ∧ e2 = 0
    · rcases hC0 with ⟨hc1, hc2, he1, he2⟩
      subst hc1; subst hc2; subst he1; subst he2
      have hblk : M = blockDiag2_2 (rowMat2 a (b + 1) (b - 1) d) 0 := by
        rw [blockDiag2_2_eq_rowMat4]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [M, rowMat4_apply, rowMat2_apply]
      obtain ⟨c, hc⟩ := exists_canon2_congruent (rowMat2 a (b + 1) (b - 1) d)
      have hc_ne : c ≠ .zero := by
        rintro rfl
        rcases hc with ⟨P, hP⟩
        have hP' : P.val * rowMat2 a (b + 1) (b - 1) d * P.valᵀ = 0 := hP
        have hPinv : (P⁻¹).val * P.val = 1 := P.inv_val
        have hzero : rowMat2 a (b + 1) (b - 1) d = 0 := by
          calc
            rowMat2 a (b + 1) (b - 1) d
                = ((P⁻¹).val * P.val) * rowMat2 a (b + 1) (b - 1) d *
                    ((P⁻¹).val * P.val)ᵀ := by
                  rw [hPinv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
            _ = (P⁻¹).val * (P.val * rowMat2 a (b + 1) (b - 1) d * P.valᵀ) *
                  ((P⁻¹).val)ᵀ := by
                rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hP']; simp
        have h01 := congrFun (congrFun hzero 0) 1
        have h10 := congrFun (congrFun hzero 1) 0
        simp only [rowMat2_apply, Matrix.zero_apply, Fin.isValue] at h01 h10
        have h2 : (2 : ℂ) = 0 := by linear_combination h01 - h10
        norm_num at h2
      obtain ⟨m, hm⟩ := exists_model_blockDiag2_2 c .zero (Or.inl hc_ne)
      change ∃ m : Heisenberg5Model, Matrix.IsCongruent M m.toMatrix
      rw [hblk]
      exact ⟨m, isCongruent_trans (isCongruent_blockDiag2_2 hc (Matrix.IsCongruent.refl _)) hm⟩
    · by_cases hdetC : c1 * e2 - c2 * e1 = 0
      · have hcol : ∃ q00 q01 q10 q11 : ℂ, q00 * q11 - q01 * q10 ≠ 0 ∧
            c1 * q01 + c2 * q11 = 0 ∧ e1 * q01 + e2 * q11 = 0 := by
          by_cases hc1 : c1 ≠ 0
          · refine ⟨1, -c2 * c1⁻¹, 0, 1, by norm_num, ?_, ?_⟩
            · calc c1 * (-c2 * c1⁻¹) + c2 * 1 = c2 - c2 * (c1 * c1⁻¹) := by ring
                _ = 0 := by rw [mul_inv_cancel₀ hc1]; ring
            · have hmul : c1 * (e1 * (-c2 * c1⁻¹) + e2 * 1) =
                  (c1 * e2 - c2 * e1) + e1 * c2 * (1 - c1 * c1⁻¹) := by ring
              rw [hdetC, mul_inv_cancel₀ hc1] at hmul
              have h0 : c1 * (e1 * (-c2 * c1⁻¹) + e2 * 1) = 0 := by linear_combination hmul
              exact (mul_eq_zero.mp h0).resolve_left hc1
          · push Not at hc1
            by_cases hc2 : c2 ≠ 0
            · refine ⟨0, 1, 1, 0, by norm_num, by simp [hc1], ?_⟩
              have h0 : -c2 * e1 = 0 := by linear_combination hdetC - e2 * hc1
              have he1 : e1 = 0 := (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr hc2)
              simp [he1]
            · push Not at hc2
              by_cases he1 : e1 ≠ 0
              · refine ⟨1, -e2 * e1⁻¹, 0, 1, by norm_num, by simp [hc1, hc2], ?_⟩
                calc e1 * (-e2 * e1⁻¹) + e2 * 1 = e2 - e2 * (e1 * e1⁻¹) := by ring
                  _ = 0 := by rw [mul_inv_cancel₀ he1]; ring
              · push Not at he1
                have he2 : e2 ≠ 0 := fun h ↦ hC0 ⟨hc1, hc2, he1, h⟩
                exact ⟨0, 1, 1, 0, by norm_num, by simp [hc1, hc2], by simp [he1]⟩
        obtain ⟨q00, q01, q10, q11, hqdet, hcq, heq⟩ := hcol
        let B : Matrix (Fin 3) (Fin 3) ℂ :=
          rowMat3 a (b + 1) (c1 * q00 + c2 * q10)
            (b - 1) d (e1 * q00 + e2 * q10)
            (c1 * q00 + c2 * q10) (e1 * q00 + e2 * q10) 0
        have hstep : Matrix.IsCongruent M (blockDiag1_3 0 B) := by
          rw [blockDiag1_3_eq_rowMat4]
          refine congruence4_of_fun
            (rowMat4 0 0 q01 q11 1 0 0 0 0 1 0 0 0 0 q00 q10) ?_ ?_
          · simp only [rowMat4_apply]
            intro hdet0
            have hEq : q00 * q11 - q01 * q10 = 0 := by linear_combination -hdet0
            exact hqdet hEq
          · intro i j
            fin_cases i <;> fin_cases j <;>
              (dsimp only;
               simp only [M, B, rowMat4_apply, rowMat3_apply])
            · ring
            · linear_combination hcq
            · linear_combination heq
            · ring
            · linear_combination hcq
            · ring
            · ring
            · ring
            · linear_combination heq
            all_goals ring
        obtain ⟨c3, hc3⟩ := exists_canon3_congruent B
        have hc3_ne : c3 ≠ .zero := by
          rintro rfl
          rcases hc3 with ⟨P, hP⟩
          have hP' : P.val * B * P.valᵀ = 0 := hP
          have hPinv : (P⁻¹).val * P.val = 1 := P.inv_val
          have hB0 : B = 0 := by
            calc
              B = ((P⁻¹).val * P.val) * B * ((P⁻¹).val * P.val)ᵀ := by
                rw [hPinv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
              _ = (P⁻¹).val * (P.val * B * P.valᵀ) * ((P⁻¹).val)ᵀ := by
                rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hP']; simp
          have h01 := congrFun (congrFun hB0 0) 1
          have h10 := congrFun (congrFun hB0 1) 0
          simp only [B, rowMat3_apply, Matrix.zero_apply, Fin.isValue] at h01 h10
          have h2 : (2 : ℂ) = 0 := by linear_combination h01 - h10
          norm_num at h2
        obtain ⟨m, hm⟩ := exists_model_blockDiag1_3 (Or.inr hc3_ne)
        exact ⟨m, isCongruent_trans hstep
          (isCongruent_trans (isCongruent_blockDiag1_3 (Matrix.IsCongruent.refl _) hc3) hm)⟩
      · let Δ := c1 * e2 - c2 * e1
        let δ := Δ⁻¹
        let P := rowMat4 0 0 (δ * e2) (-δ * e1)
          0 (1 / 2) (δ * ((1 - b) * e2 / 2 + d * c2 / 4))
            (δ * (-(1 - b) * e1 / 2 - d * c1 / 4))
          1 0 (-a * δ * e2 / 2) (a * δ * e1 / 2)
          0 0 (-2 * δ * c2) (2 * δ * c1)
        have hinv : Δ * δ = 1 := mul_inv_cancel₀ hdetC
        have hinv' : (c1 * e2 - c2 * e1) * δ = 1 := hinv
        have hPdet : P.det ≠ 0 := by
          rw [det_fin_four]
          simp only [P, rowMat4_apply]
          intro hdet0
          have hEq : -(Δ * δ) * δ = 0 := by dsimp [Δ]; linear_combination hdet0
          rw [hinv] at hEq
          have hδ0 : δ = 0 := by linear_combination -hEq
          exact inv_ne_zero hdetC hδ0
        have hPM : P * M =
            rowMat4 1 0 0 0
              0 (d / 4) (e1 / 2) (e2 / 2)
              (a / 2) (b + 1) c1 c2
              0 2 0 0 := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp only [P, M, Matrix.mul_apply, Fin.sum_univ_four, rowMat4_apply,
              Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
          · linear_combination hinv'
          · ring
          · ring
          · ring
          · linear_combination ((1 - b) / 2) * hinv'
          · linear_combination -(d / 4) * hinv'
          · ring
          · ring
          · linear_combination -(a / 2) * hinv'
          · ring
          · ring
          · ring
          · ring
          · linear_combination 2 * hinv'
          · ring
          · ring
        have hmat09 : matH09 1 = rowMat4 0 0 1 0 0 0 0 1 1 1 0 0 0 1 0 0 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [matH09_apply, rowMat4_apply]
        refine ⟨.h09 1, isCongruent_of_det_ne_zero P hPdet ?_⟩
        rw [Heisenberg5Model.toMatrix_h09, hPM, hmat09]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, rowMat4_apply,
            Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
        · ring
        · ring
        · ring
        · ring
        · ring
        · linear_combination -(d / 8) * hinv'
        · ring
        · linear_combination hinv'
        · linear_combination hinv'
        · linear_combination ((1 - b) / 2) * hinv'
        · linear_combination -(a / 2) * hinv'
        · ring
        · ring
        · ring
        · ring
        · ring
  · have hpivot : ∃ q00 q01 q10 q11 : ℂ, q00 * q11 - q01 * q10 ≠ 0 ∧
        q10 * (f11 * q10 + f12 * q11) + q11 * (f12 * q10 + f22 * q11) ≠ 0 := by
      by_cases hf22 : f22 ≠ 0
      · exact ⟨1, 0, 0, 1, by norm_num, by simpa using hf22⟩
      · push Not at hf22
        by_cases hf11 : f11 ≠ 0
        · exact ⟨0, 1, 1, 0, by norm_num, by simpa using hf11⟩
        · push Not at hf11
          have hf12 : f12 ≠ 0 := fun h ↦ hF ⟨hf11, h, hf22⟩
          refine ⟨1, 0, 1, 1, by norm_num, ?_⟩
          intro h
          apply hf12
          simp only [hf11, hf22] at h
          linear_combination (1 / 2 : ℂ) * h
    obtain ⟨q00, q01, q10, q11, hqdet, hfpiv⟩ := hpivot
    let M₁ := rowMat4 1 0 0 0 0 1 0 0 0 0 q00 q01 0 0 q10 q11 * M *
      (rowMat4 1 0 0 0 0 1 0 0 0 0 q00 q01 0 0 q10 q11)ᵀ
    have hM₁_congr : Matrix.IsCongruent M M₁ := by
      refine isCongruent_of_det_ne_zero (rowMat4 1 0 0 0 0 1 0 0 0 0 q00 q01 0 0 q10 q11) ?_ rfl
      rw [det_fin_four]
      simp only [rowMat4_apply]
      intro hdet0
      have hEq : q00 * q11 - q01 * q10 = 0 := by linear_combination hdet0
      exact hqdet hEq
    have hM₁33 : M₁ 3 3 ≠ 0 := by
      convert hfpiv using 1
      simp only [M₁, M, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, rowMat4_apply]
      ring
    have h03x : M₁ 0 3 = M₁ 3 0 := by
      simp only [M₁, M, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, rowMat4_apply]
      ring
    have h13x : M₁ 1 3 = M₁ 3 1 := by
      simp only [M₁, M, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, rowMat4_apply]
      ring
    have h23x : M₁ 2 3 = M₁ 3 2 := by
      simp only [M₁, M, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, rowMat4_apply]
      ring
    have hstep2 := schurComplement4_33 M₁ h03x h13x h23x hM₁33
    obtain ⟨c3, hc3⟩ := exists_canon3_congruent _
    obtain ⟨m, hm⟩ := exists_model_blockDiag1_3 (Or.inl hM₁33)
    exact ⟨m, isCongruent_trans hM₁_congr
      (isCongruent_trans hstep2
        (isCongruent_trans (isCongruent_blockDiag1_3 (Matrix.IsCongruent.refl _) hc3) hm))⟩

end SkewRankTwo

/-! ### Complete $4 \times 4$ Complex Congruence Classification -/

section Classification4

/-- Every nonzero $4 \times 4$ complex matrix is congruent over $\mathrm{GL}_4(\mathbb{C})$ to
`m.toMatrix` for some `m : Heisenberg5Model`. -/
theorem exists_model_congruent (M : Matrix (Fin 4) (Fin 4) ℂ) (hM : M ≠ 0) :
    ∃ m : Heisenberg5Model, Matrix.IsCongruent M m.toMatrix := by
  by_cases hsymm : Mᵀ = M
  · exact exists_model_of_symm M hsymm hM
  · obtain ⟨N, hMN, hk01, hs02, hs03, hs12, hs13⟩ := exists_skew_first_block M hsymm
    let k23 := N 2 3 - N 3 2
    by_cases hk23 : k23 = 0
    · have hs23 : N 2 3 = N 3 2 := sub_eq_zero.mp hk23
      let a := N 0 0
      let b := N 0 1 - 1
      let d := N 1 1
      let c1 := N 0 2
      let c2 := N 0 3
      let e1 := N 1 2
      let e2 := N 1 3
      let f11 := N 2 2
      let f12 := N 2 3
      let f22 := N 3 3
      have hN_eq : N = rowMat4 a (b + 1) c1 c2 (b - 1) d e1 e2 c1 e1 f11 f12 c2 e2 f12 f22 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [a, b, d, c1, c2, e1, e2, f11, f12, f22, rowMat4_apply, hs02, hs03, hs12, hs13,
            hs23]
        linear_combination -hk01
      obtain ⟨m, hm⟩ := exists_model_of_skew_rank2_norm a b d c1 c2 e1 e2 f11 f12 f22
      rw [← hN_eq] at hm
      exact ⟨m, isCongruent_trans hMN hm⟩
    · let P := rowMat4 1 0 0 0 0 1 0 0 0 0 (2 * k23⁻¹) 0 0 0 0 1
      have hP : P.det ≠ 0 := by
        rw [det_fin_four]; simp only [P, rowMat4_apply]
        intro hdet0
        have hEq : 2 * k23⁻¹ = 0 := by linear_combination hdet0
        exact mul_ne_zero (by norm_num) (inv_ne_zero hk23) hEq
      let L := P * N * Pᵀ
      let H : Matrix (Fin 4) (Fin 4) ℂ := L + Lᵀ
      have hHsymm : Hᵀ = H := by
        dsimp [H]; rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
      have hk01' : N 0 1 = 2 + N 1 0 := eq_add_of_sub_eq hk01
      have hk23' : N 2 3 = k23 + N 3 2 := eq_add_of_sub_eq rfl
      have hk23inv : k23⁻¹ * k23 = 1 := inv_mul_cancel₀ hk23
      have hH : ∀ i j : Fin 4, 2 * L i j = H i j +
          (match i, j with
           | 0, 1 => 2 | 1, 0 => -2 | 2, 3 => 2 | 3, 2 => -2 | _, _ => 0) := by
        intro i j
        dsimp [H, L]
        fin_cases i <;> fin_cases j <;>
          (simp only [P, Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_four, rowMat4_apply,
             Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, hs02, hs03, hs12, hs13,
             hk01', hk23', mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul];
           first | ring1 | (linear_combination (2 : ℂ) * hk23inv) |
             (linear_combination (-2 : ℂ) * hk23inv))
      obtain ⟨m, hm⟩ := exists_model_of_skew_rank4_norm hHsymm hH
      exact ⟨m, isCongruent_trans hMN (isCongruent_trans (isCongruent_of_det_ne_zero P hP rfl) hm)⟩

/-- Every nonzero $4 \times 4$ complex matrix is congruent over $\mathrm{GL}_4(\mathbb{C})$ to
`m.toMatrix` for a canonical model `m : Heisenberg5Model` satisfying `m.IsCanonical`. -/
theorem exists_canonical_model_congruent (M : Matrix (Fin 4) (Fin 4) ℂ) (hM : M ≠ 0) :
    ∃ m : Heisenberg5Model, m.IsCanonical ∧ Matrix.IsCongruent M m.toMatrix := by
  obtain ⟨m₀, hm₀⟩ := exists_model_congruent M hM
  obtain ⟨m, hm, hm₀m⟩ := exists_canonical_of_model m₀
  exact ⟨m, hm, isCongruent_trans hm₀ hm₀m⟩

end Classification4

end Papers.arxiv_2406_07557
