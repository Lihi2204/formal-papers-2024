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

public import Papers.arxiv_2406_07557.MatrixNormalForm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# Block-Diagonal Congruence Bridges to `Heisenberg5Model`

This module reduces nonzero $1 \oplus 3$ and $2 \oplus 2$ block-diagonal $4 \times 4$ complex
matrices built from the lower-dimensional congruence normal forms `Canon2` and `Canon3` to the
explicit model matrices `m.toMatrix` for `m : Heisenberg5Model`.

## Main declarations

* `Papers.arxiv_2406_07557.exists_model_blockDiag1_3`: congruence reduction of nonzero
  $(a) \oplus c.\mathrm{toMatrix}$ block matrices to `Heisenberg5Model`.
* `Papers.arxiv_2406_07557.exists_model_blockDiag2_2`: congruence reduction of nonzero
  $c_1.\mathrm{toMatrix} \oplus c_2.\mathrm{toMatrix}$ block matrices to `Heisenberg5Model`.

## Source correspondence

* `main.tex`, lines 263–391 (decomposable $4 \times 4$ matrix
  representatives $\mathfrak{H}_{01}$–$\mathfrak{H}_{07}$, $\mathfrak{H}_{10}$,
  $\mathfrak{H}_{11}$, $\mathfrak{H}_{12}$, $\mathfrak{H}_{13}^{\lambda;\mu}$, and
  $\mathfrak{H}_{14}^\lambda$).
-/

@[expose] public section

namespace Papers.arxiv_2406_07557

open AlgebraVariety
open scoped Matrix

section BlockBridges

private noncomputable def glOfDetNeZero {K : Type*} [Field K] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) K) (hdet : P.det ≠ 0) : GL (Fin n) K :=
  Matrix.nonsingInvUnit P (isUnit_iff_ne_zero.mpr hdet)

private lemma isCongruent_of_det_ne_zero {K : Type*} [Field K] {n : ℕ}
    {M N : Matrix (Fin n) (Fin n) K} (P : Matrix (Fin n) (Fin n) K)
    (hdet : P.det ≠ 0) (heq : P * M * Pᵀ = N) :
    Matrix.IsCongruent M N :=
  ⟨glOfDetNeZero P hdet, heq⟩

private lemma isCongruent_trans {K : Type*} [CommRing K] {n : ℕ}
    {M N L : Matrix (Fin n) (Fin n) K}
    (h1 : Matrix.IsCongruent M N) (h2 : Matrix.IsCongruent N L) :
    Matrix.IsCongruent M L := by
  rcases h1 with ⟨P, rfl⟩
  rcases h2 with ⟨Q, rfl⟩
  refine ⟨Q * P, ?_⟩
  change (Q.val * P.val) * M * (Q.val * P.val)ᵀ = Q.val * (P.val * M * P.valᵀ) * Q.valᵀ
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

private lemma congruence4_of_fun {M N : Matrix (Fin 4) (Fin 4) ℂ}
    (P : Matrix (Fin 4) (Fin 4) ℂ)
    (hdet :
      P 0 0 * (P 1 1 * P 2 2 * P 3 3 - P 1 1 * P 2 3 * P 3 2 - P 1 2 * P 2 1 * P 3 3 +
        P 1 2 * P 2 3 * P 3 1 + P 1 3 * P 2 1 * P 3 2 - P 1 3 * P 2 2 * P 3 1) -
      P 0 1 * (P 1 0 * P 2 2 * P 3 3 - P 1 0 * P 2 3 * P 3 2 - P 1 2 * P 2 0 * P 3 3 +
        P 1 2 * P 2 3 * P 3 0 + P 1 3 * P 2 0 * P 3 2 - P 1 3 * P 2 2 * P 3 0) +
      P 0 2 * (P 1 0 * P 2 1 * P 3 3 - P 1 0 * P 2 3 * P 3 1 - P 1 1 * P 2 0 * P 3 3 +
        P 1 1 * P 2 3 * P 3 0 + P 1 3 * P 2 0 * P 3 1 - P 1 3 * P 2 1 * P 3 0) -
      P 0 3 * (P 1 0 * P 2 1 * P 3 2 - P 1 0 * P 2 2 * P 3 1 - P 1 1 * P 2 0 * P 3 2 +
        P 1 1 * P 2 2 * P 3 0 + P 1 2 * P 2 0 * P 3 1 - P 1 2 * P 2 1 * P 3 0) ≠ 0)
    (heq : ∀ i j : Fin 4,
      (P i 0 * M 0 0 + P i 1 * M 1 0 + P i 2 * M 2 0 + P i 3 * M 3 0) * P j 0 +
      (P i 0 * M 0 1 + P i 1 * M 1 1 + P i 2 * M 2 1 + P i 3 * M 3 1) * P j 1 +
      (P i 0 * M 0 2 + P i 1 * M 1 2 + P i 2 * M 2 2 + P i 3 * M 3 2) * P j 2 +
      (P i 0 * M 0 3 + P i 1 * M 1 3 + P i 2 * M 2 3 + P i 3 * M 3 3) * P j 3 = N i j) :
    Matrix.IsCongruent M N := by
  refine isCongruent_of_det_ne_zero P ?_ ?_
  · rw [det_fin_four]; exact hdet
  · ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
    exact heq i j

private def rowMat4 (r00 r01 r02 r03 r10 r11 r12 r13 r20 r21 r22 r23 r30 r31 r32 r33 : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => r00 | 0, 1 => r01 | 0, 2 => r02 | 0, 3 => r03
    | 1, 0 => r10 | 1, 1 => r11 | 1, 2 => r12 | 1, 3 => r13
    | 2, 0 => r20 | 2, 1 => r21 | 2, 2 => r22 | 2, 3 => r23
    | 3, 0 => r30 | 3, 1 => r31 | 3, 2 => r32 | 3, 3 => r33

@[simp] private lemma rowMat4_apply
    (r00 r01 r02 r03 r10 r11 r12 r13 r20 r21 r22 r23 r30 r31 r32 r33 : ℂ) (i j : Fin 4) :
    rowMat4 r00 r01 r02 r03 r10 r11 r12 r13 r20 r21 r22 r23 r30 r31 r32 r33 i j =
      match i, j with
      | 0, 0 => r00 | 0, 1 => r01 | 0, 2 => r02 | 0, 3 => r03
      | 1, 0 => r10 | 1, 1 => r11 | 1, 2 => r12 | 1, 3 => r13
      | 2, 0 => r20 | 2, 1 => r21 | 2, 2 => r22 | 2, 3 => r23
      | 3, 0 => r30 | 3, 1 => r31 | 3, 2 => r32 | 3, 3 => r33 := rfl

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

private lemma exists_model_blockDiag1_3_zero {c : Canon3} (hc : c ≠ .zero) :
    ∃ m : Heisenberg5Model, Matrix.IsCongruent (blockDiag1_3 0 c.toMatrix) m.toMatrix := by
  have hshift : Matrix.IsCongruent (blockDiag1_3 0 c.toMatrix)
      (rowMat4 (c.toMatrix 0 0) (c.toMatrix 0 1) (c.toMatrix 0 2) 0
        (c.toMatrix 1 0) (c.toMatrix 1 1) (c.toMatrix 1 2) 0
        (c.toMatrix 2 0) (c.toMatrix 2 1) (c.toMatrix 2 2) 0
        0 0 0 0) := by
    rw [blockDiag1_3_eq_rowMat4]
    refine congruence4_of_fun
      (rowMat4 0 1 0 0 0 0 1 0 0 0 0 1 1 0 0 0)
      (by simp only [rowMat4_apply]; norm_num) ?_
    intro i j; fin_cases i <;> fin_cases j <;>
      (dsimp only; simp only [rowMat4_apply]; norm_num)
  cases c with
  | zero => exact (hc rfl).elim
  | oneZeroZero =>
    refine ⟨.h01, isCongruent_trans hshift ?_⟩
    refine congruence4_of_fun (rowMat4 1 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1)
      (by simp only [rowMat4_apply]; norm_num) ?_
    intro i j; rw [Heisenberg5Model.toMatrix_h01]
    fin_cases i <;> fin_cases j <;>
      (dsimp only; simp only [rowMat4_apply, Canon3.toMatrix_oneZeroZero, blockDiag1_2_apply,
        matH01_apply];
       norm_num)
  | g2Zero =>
    refine ⟨.h02, isCongruent_trans hshift ?_⟩
    refine congruence4_of_fun (rowMat4 1 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1)
      (by simp only [rowMat4_apply]; norm_num) ?_
    intro i j; rw [Heisenberg5Model.toMatrix_h02]
    fin_cases i <;> fin_cases j <;>
      (dsimp only; simp only [rowMat4_apply, Canon3.toMatrix_g2Zero, rowMat3_apply, matH02_apply];
       norm_num)
  | h2Zero lam =>
    refine ⟨.h03 lam, isCongruent_trans hshift ?_⟩
    refine congruence4_of_fun (rowMat4 1 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1)
      (by simp only [rowMat4_apply]; norm_num) ?_
    intro i j; rw [Heisenberg5Model.toMatrix_h03]
    fin_cases i <;> fin_cases j <;>
      (dsimp only; simp only [rowMat4_apply, Canon3.toMatrix_h2Zero, rowMat3_apply, matH03_apply];
       norm_num)
  | oneG2 =>
    refine ⟨.h04, isCongruent_trans hshift ?_⟩
    refine congruence4_of_fun (rowMat4 1 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1)
      (by simp only [rowMat4_apply]; norm_num) ?_
    intro i j; rw [Heisenberg5Model.toMatrix_h04]
    fin_cases i <;> fin_cases j <;>
      (dsimp only; simp only [rowMat4_apply, Canon3.toMatrix_oneG2, blockDiag1_2_apply,
        mat2_G2_apply, rowMat2_apply, matH04_apply]; norm_num)
  | oneH2 lam =>
    refine ⟨.h05 lam, isCongruent_trans hshift ?_⟩
    refine congruence4_of_fun (rowMat4 1 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1)
      (by simp only [rowMat4_apply]; norm_num) ?_
    intro i j; rw [Heisenberg5Model.toMatrix_h05]
    fin_cases i <;> fin_cases j <;>
      (dsimp only; simp only [rowMat4_apply, Canon3.toMatrix_oneH2, blockDiag1_2_apply,
        mat2_H2_apply, rowMat2_apply, matH05_apply]; norm_num)
  | j3 =>
    refine ⟨.h06, isCongruent_trans hshift ?_⟩
    refine congruence4_of_fun (rowMat4 1 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1)
      (by simp only [rowMat4_apply]; norm_num) ?_
    intro i j; rw [Heisenberg5Model.toMatrix_h06]
    fin_cases i <;> fin_cases j <;>
      (dsimp only; simp only [rowMat4_apply, Canon3.toMatrix_j3, mat3_J3_apply, rowMat3_apply,
        matH06_apply]; norm_num)
  | g3 =>
    refine ⟨.h07, isCongruent_trans hshift ?_⟩
    refine congruence4_of_fun (rowMat4 1 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1)
      (by simp only [rowMat4_apply]; norm_num) ?_
    intro i j; rw [Heisenberg5Model.toMatrix_h07]
    fin_cases i <;> fin_cases j <;>
      (dsimp only; simp only [rowMat4_apply, Canon3.toMatrix_g3, mat3_G3_apply, rowMat3_apply,
        matH07_apply]; norm_num)

private lemma exists_model_blockDiag1_3_one (c : Canon3) :
    ∃ m : Heisenberg5Model, Matrix.IsCongruent (blockDiag1_3 1 c.toMatrix) m.toMatrix := by
  rw [blockDiag1_3_eq_rowMat4]
  cases c with
  | zero =>
    refine ⟨.h01, congruence4_of_fun (rowMat4 1 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1)
      (by simp only [rowMat4_apply]; norm_num) ?_⟩
    intro i j; rw [Heisenberg5Model.toMatrix_h01]
    fin_cases i <;> fin_cases j <;>
      (dsimp only; simp only [rowMat4_apply, Canon3.toMatrix_zero, matH01_apply]; norm_num)
  | oneZeroZero =>
    refine ⟨.h03 1, congruence4_of_fun
      (rowMat4 (1 / 2) (Complex.I / 2) 0 0 1 (-Complex.I) 0 0 0 0 1 0 0 0 0 1) ?_ ?_⟩
    · simp only [rowMat4_apply]
      intro hdet0
      have h1 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hzero : Complex.I = 0 := by linear_combination -hdet0
      rw [hzero] at h1
      norm_num at h1
    · intro i j; rw [Heisenberg5Model.toMatrix_h03]
      fin_cases i <;> fin_cases j
      all_goals
        dsimp only
        simp only [rowMat4_apply, Canon3.toMatrix_oneZeroZero, blockDiag1_2_apply,
          matH03_apply]
        norm_num
      all_goals (ring_nf; simp only [Complex.I_sq]; ring)
  | g2Zero =>
    refine ⟨.h04, congruence4_of_fun (rowMat4 1 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1)
      (by simp only [rowMat4_apply]; norm_num) ?_⟩
    intro i j; rw [Heisenberg5Model.toMatrix_h04]
    fin_cases i <;> fin_cases j <;>
      (dsimp only; simp only [rowMat4_apply, Canon3.toMatrix_g2Zero, rowMat3_apply, matH04_apply];
       norm_num)
  | h2Zero lam =>
    refine ⟨.h05 lam, congruence4_of_fun (rowMat4 1 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1)
      (by simp only [rowMat4_apply]; norm_num) ?_⟩
    intro i j; rw [Heisenberg5Model.toMatrix_h05]
    fin_cases i <;> fin_cases j <;>
      (dsimp only; simp only [rowMat4_apply, Canon3.toMatrix_h2Zero, rowMat3_apply, matH05_apply];
       norm_num)
  | oneG2 =>
    refine ⟨.h14 1, congruence4_of_fun
      (rowMat4 (1 / 2) (Complex.I / 2) 0 0 1 (-Complex.I) 0 0 0 0 1 0 0 0 0 1) ?_ ?_⟩
    · simp only [rowMat4_apply]
      intro hdet0
      have h1 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hzero : Complex.I = 0 := by linear_combination -hdet0
      rw [hzero] at h1
      norm_num at h1
    · intro i j; rw [Heisenberg5Model.toMatrix_h14]
      fin_cases i <;> fin_cases j
      all_goals
        dsimp only
        simp only [rowMat4_apply, Canon3.toMatrix_oneG2, blockDiag1_2_apply,
          mat2_G2_apply, rowMat2_apply, matH14_apply]
        norm_num
      all_goals (ring_nf; simp only [Complex.I_sq]; ring)
  | oneH2 lam =>
    refine ⟨.h13 lam 1, congruence4_of_fun
      (rowMat4 (1 / 2) (Complex.I / 2) 0 0 1 (-Complex.I) 0 0 0 0 1 0 0 0 0 1) ?_ ?_⟩
    · simp only [rowMat4_apply]
      intro hdet0
      have h1 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hzero : Complex.I = 0 := by linear_combination -hdet0
      rw [hzero] at h1
      norm_num at h1
    · intro i j; rw [Heisenberg5Model.toMatrix_h13]
      fin_cases i <;> fin_cases j
      all_goals
        dsimp only
        simp only [rowMat4_apply, Canon3.toMatrix_oneH2, blockDiag1_2_apply,
          mat2_H2_apply, rowMat2_apply, matH13_apply]
        norm_num
      all_goals (ring_nf; simp only [Complex.I_sq]; ring)
  | j3 =>
    refine ⟨.h10, congruence4_of_fun (rowMat4 1 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1)
      (by simp only [rowMat4_apply]; norm_num) ?_⟩
    intro i j; rw [Heisenberg5Model.toMatrix_h10]
    fin_cases i <;> fin_cases j <;>
      (dsimp only; simp only [rowMat4_apply, Canon3.toMatrix_j3, mat3_J3_apply, rowMat3_apply,
        matH10_apply]; norm_num)
  | g3 =>
    refine ⟨.h11, congruence4_of_fun (rowMat4 1 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1)
      (by simp only [rowMat4_apply]; norm_num) ?_⟩
    intro i j; rw [Heisenberg5Model.toMatrix_h11]
    fin_cases i <;> fin_cases j <;>
      (dsimp only; simp only [rowMat4_apply, Canon3.toMatrix_g3, mat3_G3_apply, rowMat3_apply,
        matH11_apply]; norm_num)

/-- Congruence reduction of a nonzero `(a) ⊕ c.toMatrix` block matrix to `Heisenberg5Model`. -/
theorem exists_model_blockDiag1_3 {a : ℂ} {c : Canon3}
    (hne : a ≠ 0 ∨ c ≠ .zero) :
    ∃ m : Heisenberg5Model, Matrix.IsCongruent (blockDiag1_3 a c.toMatrix) m.toMatrix := by
  by_cases ha : a = 0
  · subst ha
    obtain ⟨m, hm⟩ := exists_model_blockDiag1_3_zero (hne.resolve_left (not_not.mpr rfl))
    exact ⟨m, hm⟩
  · have ha1 := exists_congr_one_of_ne_zero ha
    obtain ⟨m, hm⟩ := exists_model_blockDiag1_3_one c
    exact ⟨m, isCongruent_trans
      (isCongruent_blockDiag1_3 ha1 (Matrix.IsCongruent.refl _)) hm⟩

private lemma exists_model_blockDiag2_2_nonzero (c1 c2 : Canon2)
    (hc1 : c1 ≠ .zero) (hc2 : c2 ≠ .zero) :
    ∃ m : Heisenberg5Model,
      Matrix.IsCongruent (blockDiag2_2 c1.toMatrix c2.toMatrix) m.toMatrix := by
  have h1_bridge : ∀ d : Canon2,
      ∃ m : Heisenberg5Model,
        Matrix.IsCongruent (blockDiag2_2 (rowMat2 1 0 0 0) d.toMatrix) m.toMatrix := by
    intro d
    have hperm : Matrix.IsCongruent (blockDiag2_2 (rowMat2 1 0 0 0) d.toMatrix)
        (blockDiag1_3 1 (blockDiag1_2 0 d.toMatrix)) := by
      rw [blockDiag2_2_eq_rowMat4, blockDiag1_3_eq_rowMat4]
      refine congruence4_of_fun
        (rowMat4 1 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1)
        (by simp only [rowMat4_apply]; norm_num) ?_
      intro i j
      fin_cases i <;> fin_cases j <;>
        (dsimp only; simp only [rowMat4_apply, rowMat2_apply, blockDiag1_2_apply]; norm_num)
    obtain ⟨c3, hc3⟩ := exists_canon3_congruent (blockDiag1_2 0 d.toMatrix)
    obtain ⟨m, hm⟩ := exists_model_blockDiag1_3 (Or.inl one_ne_zero)
    exact ⟨m, isCongruent_trans hperm
      (isCongruent_trans (isCongruent_blockDiag1_3 (Matrix.IsCongruent.refl _) hc3) hm)⟩
  have hswap : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.IsCongruent (blockDiag2_2 A B) (blockDiag2_2 B A) := by
    intro A B
    rw [blockDiag2_2_eq_rowMat4, blockDiag2_2_eq_rowMat4]
    refine congruence4_of_fun
      (rowMat4 0 0 1 0 0 0 0 1 1 0 0 0 0 1 0 0)
      (by simp only [rowMat4_apply]; norm_num) ?_
    intro i j; fin_cases i <;> fin_cases j <;>
      (dsimp only; simp only [rowMat4_apply]; norm_num)
  cases c1 with
  | zero => exact (hc1 rfl).elim
  | oneZero => exact h1_bridge c2
  | g2 =>
    cases c2 with
    | zero => exact (hc2 rfl).elim
    | oneZero =>
      obtain ⟨m, hm⟩ := h1_bridge .g2
      exact ⟨m, isCongruent_trans (hswap _ _) hm⟩
    | g2 =>
      rw [blockDiag2_2_eq_rowMat4]
      refine ⟨.h12, congruence4_of_fun (rowMat4 1 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1)
        (by simp only [rowMat4_apply]; norm_num) ?_⟩
      intro i j; rw [Heisenberg5Model.toMatrix_h12]
      fin_cases i <;> fin_cases j <;>
        (dsimp only; simp only [rowMat4_apply, Canon2.toMatrix_g2, mat2_G2_apply,
          rowMat2_apply, matH12_apply]; norm_num)
    | h2 lam =>
      refine ⟨.h14 lam, isCongruent_trans (hswap _ _) ?_⟩
      rw [blockDiag2_2_eq_rowMat4]
      refine congruence4_of_fun (rowMat4 1 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1)
        (by simp only [rowMat4_apply]; norm_num) ?_
      intro i j; rw [Heisenberg5Model.toMatrix_h14]
      fin_cases i <;> fin_cases j <;>
        (dsimp only; simp only [rowMat4_apply, Canon2.toMatrix_g2, Canon2.toMatrix_h2,
          mat2_G2_apply, mat2_H2_apply, rowMat2_apply, matH14_apply]; norm_num)
  | h2 lam =>
    cases c2 with
    | zero => exact (hc2 rfl).elim
    | oneZero =>
      obtain ⟨m, hm⟩ := h1_bridge (.h2 lam)
      exact ⟨m, isCongruent_trans (hswap _ _) hm⟩
    | g2 =>
      rw [blockDiag2_2_eq_rowMat4]
      refine ⟨.h14 lam, congruence4_of_fun (rowMat4 1 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1)
        (by simp only [rowMat4_apply]; norm_num) ?_⟩
      intro i j; rw [Heisenberg5Model.toMatrix_h14]
      fin_cases i <;> fin_cases j <;>
        (dsimp only; simp only [rowMat4_apply, Canon2.toMatrix_g2, Canon2.toMatrix_h2,
          mat2_G2_apply, mat2_H2_apply, rowMat2_apply, matH14_apply]; norm_num)
    | h2 mu =>
      rw [blockDiag2_2_eq_rowMat4]
      refine ⟨.h13 mu lam, congruence4_of_fun (rowMat4 1 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1)
        (by simp only [rowMat4_apply]; norm_num) ?_⟩
      intro i j; rw [Heisenberg5Model.toMatrix_h13]
      fin_cases i <;> fin_cases j <;>
        (dsimp only; simp only [rowMat4_apply, Canon2.toMatrix_h2, mat2_H2_apply,
          rowMat2_apply, matH13_apply]; norm_num)

/-- Congruence reduction of a nonzero `c1.toMatrix ⊕ c2.toMatrix` block matrix to
`Heisenberg5Model`. -/
theorem exists_model_blockDiag2_2 (c1 c2 : Canon2)
    (hne : c1 ≠ .zero ∨ c2 ≠ .zero) :
    ∃ m : Heisenberg5Model,
      Matrix.IsCongruent (blockDiag2_2 c1.toMatrix c2.toMatrix) m.toMatrix := by
  have hzero_bridge : ∀ d : Canon2, d ≠ .zero →
      ∃ m : Heisenberg5Model,
        Matrix.IsCongruent (blockDiag2_2 0 d.toMatrix) m.toMatrix := by
    intro d hd
    have h1 : Matrix.IsCongruent (blockDiag2_2 0 d.toMatrix)
        (blockDiag1_3 0 (blockDiag1_2 0 d.toMatrix)) := by
      rw [blockDiag2_2_eq_rowMat4, blockDiag1_3_eq_rowMat4]
      refine congruence4_of_fun (rowMat4 1 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1)
        (by simp only [rowMat4_apply]; norm_num) ?_
      intro i j; fin_cases i <;> fin_cases j <;>
        (dsimp only; simp only [rowMat4_apply, blockDiag1_2_apply]; norm_num)
    obtain ⟨c3, hc3⟩ := exists_canon3_congruent (blockDiag1_2 0 d.toMatrix)
    have hc3_ne : c3 ≠ .zero := by
      rintro rfl
      have h0 : blockDiag1_2 (0 : ℂ) d.toMatrix = 0 := by
        rcases hc3 with ⟨P, hP⟩
        have hP' : P.val * blockDiag1_2 0 d.toMatrix * P.valᵀ = 0 := hP
        have hinv : (P⁻¹).val * P.val = 1 := P.inv_val
        calc
          blockDiag1_2 (0 : ℂ) d.toMatrix
              = ((P⁻¹).val * P.val) * blockDiag1_2 0 d.toMatrix * ((P⁻¹).val * P.val)ᵀ := by
                rw [hinv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
          _ = (P⁻¹).val * (P.val * blockDiag1_2 0 d.toMatrix * P.valᵀ) * ((P⁻¹).val)ᵀ := by
                rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hP']; simp
      apply hd
      cases d with
      | zero => rfl
      | oneZero =>
        have := congrFun (congrFun h0 1) 1
        simp [blockDiag1_2_apply, Canon2.toMatrix_oneZero, rowMat2_apply] at this
      | g2 =>
        have := congrFun (congrFun h0 2) 1
        simp [blockDiag1_2_apply, Canon2.toMatrix_g2, mat2_G2_apply, rowMat2_apply] at this
      | h2 lam =>
        have := congrFun (congrFun h0 1) 2
        simp [blockDiag1_2_apply, Canon2.toMatrix_h2, mat2_H2_apply, rowMat2_apply] at this
    obtain ⟨m, hm⟩ := exists_model_blockDiag1_3 (Or.inr hc3_ne)
    exact ⟨m, isCongruent_trans h1
      (isCongruent_trans (isCongruent_blockDiag1_3 (Matrix.IsCongruent.refl _) hc3) hm)⟩
  by_cases hc1 : c1 = .zero
  · subst hc1
    exact hzero_bridge c2 (hne.resolve_left (not_not.mpr rfl))
  · by_cases hc2 : c2 = .zero
    · subst hc2
      have hswap :
          Matrix.IsCongruent (blockDiag2_2 c1.toMatrix 0) (blockDiag2_2 0 c1.toMatrix) := by
        rw [blockDiag2_2_eq_rowMat4, blockDiag2_2_eq_rowMat4]
        refine congruence4_of_fun (rowMat4 0 0 1 0 0 0 0 1 1 0 0 0 0 1 0 0)
          (by simp only [rowMat4_apply]; norm_num) ?_
        intro i j; fin_cases i <;> fin_cases j <;>
          (dsimp only; simp only [rowMat4_apply]; norm_num)
      obtain ⟨m, hm⟩ := hzero_bridge c1 hc1
      exact ⟨m, isCongruent_trans hswap hm⟩
    · exact exists_model_blockDiag2_2_nonzero c1 c2 hc1 hc2

end BlockBridges

end Papers.arxiv_2406_07557
