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

public import Papers.arxiv_2406_07557.MatrixBridge
public import Papers.arxiv_2406_07557.Models
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Classification of $4 \times 4$ Complex Matrices Under Congruence

This module formalizes the classification of nonzero $4 \times 4$ complex matrices under
congruence $M \mapsto P M P^T$ ($P \in \mathrm{GL}_4(\mathbb{C})$) into the fifteen canonical
matrix families `matH01`–`matH15` on the canonical parameter domain $\mathbb{C}_{|\cdot| \le 1}$
with $\lambda - \mu \in \mathbb{C}_{\ge 0}$, from Ivan Kaygorodov and Yury Volkov, *Degenerations of
noncommutative Heisenberg algebras*, Communications in Algebra (2023) (`arXiv:2406.07557v1`).

## Main declarations

* `Papers.arxiv_2406_07557.isCongruent_rank_eq`: matrix congruence preserves matrix rank.
* `Papers.arxiv_2406_07557.isCongruent_matH03_inv` ..
  `Papers.arxiv_2406_07557.isCongruent_matH14_inv`: parameter-inversion and swap congruences.
* `Papers.arxiv_2406_07557.exists_canonical_of_model`: every model `m : Heisenberg5Model` is
  congruent to `m'.toMatrix` for a canonical `m'` (`m'.IsCanonical`).

## Source correspondence

* `main.tex`, lines 263–391 (the sixteen congruence representatives
  of $4 \times 4$ complex matrices and parameter domain reduction).
-/

@[expose] public section

namespace Papers.arxiv_2406_07557

open AlgebraVariety
open scoped Matrix

/-! ### Basic Congruence Operations and Rank Invariance -/

section CongruenceBasics

/-- Matrix congruence preserves matrix rank over any field. -/
theorem isCongruent_rank_eq {K : Type*} [Field K] {n : ℕ}
    {M N : Matrix (Fin n) (Fin n) K} (h : Matrix.IsCongruent M N) :
    M.rank = N.rank := by
  rcases h with ⟨P, rfl⟩
  have hP : IsUnit P.val.det := (Matrix.isUnit_iff_isUnit_det P.val).mp P.isUnit
  have hPT : IsUnit P.valᵀ.det := by rw [Matrix.det_transpose]; exact hP
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hPT,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hP]

private noncomputable def glOfDetNeZero {K : Type*} [Field K] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) K) (hdet : P.det ≠ 0) : GL (Fin n) K :=
  Matrix.nonsingInvUnit P (isUnit_iff_ne_zero.mpr hdet)

private lemma isCongruent_of_det_ne_zero {K : Type*} [Field K] {n : ℕ}
    {M N : Matrix (Fin n) (Fin n) K} (P : Matrix (Fin n) (Fin n) K)
    (hdet : P.det ≠ 0) (heq : P * M * Pᵀ = N) :
    Matrix.IsCongruent M N :=
  ⟨glOfDetNeZero P hdet, heq⟩

private lemma isCongruent_symm {K : Type*} [CommRing K] {n : ℕ}
    {M N : Matrix (Fin n) (Fin n) K} (h : Matrix.IsCongruent M N) :
    Matrix.IsCongruent N M := by
  rcases h with ⟨P, rfl⟩
  refine ⟨P⁻¹, ?_⟩
  have hinv : (P⁻¹).val * P.val = 1 := P.inv_val
  calc
    (P⁻¹).val * (P.val * M * P.valᵀ) * ((P⁻¹).val)ᵀ
        = ((P⁻¹).val * P.val) * M * ((P⁻¹).val * P.val)ᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = 1 * M * (1 : Matrix (Fin n) (Fin n) K)ᵀ := by rw [hinv]
    _ = M := by rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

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

/-- Explicit Laplace expansion determinant formula for $4 \times 4$ matrices over a
commutative ring. -/
theorem det_fin_four {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 +
        A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) -
      A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 +
        A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
      A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 +
        A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) -
      A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 +
        A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, Matrix.det_fin_three, Matrix.det_fin_three,
    Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    Fin.zero_succAbove, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [show ((3 : Fin 4) : ℕ) = 3 from rfl, show (2 : Fin 3).succ = 3 from rfl,
    show (1 : Fin 4).succAbove 0 = 0 from rfl, show (1 : Fin 4).succAbove 1 = 2 from rfl,
    show (1 : Fin 4).succAbove 2 = 3 from rfl, show (2 : Fin 4).succAbove 0 = 0 from rfl,
    show (2 : Fin 4).succAbove 1 = 1 from rfl, show (2 : Fin 4).succAbove 2 = 3 from rfl,
    show (3 : Fin 4).succAbove 0 = 0 from rfl, show (3 : Fin 4).succAbove 1 = 1 from rfl,
    show (3 : Fin 4).succAbove 2 = 2 from rfl]
  ring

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

/-- Parameter-normalization congruences on the canonical $4 \times 4$ matrix families. -/
theorem isCongruent_matH03_inv {lam : ℂ} (hlam : lam ≠ 0) :
    Matrix.IsCongruent (matH03 lam) (matH03 lam⁻¹) := by
  refine congruence4_of_fun
    (rowMat4 0 1 0 0 lam⁻¹ 0 0 0 0 0 1 0 0 0 0 1) ?_ ?_
  · simp only [rowMat4_apply]
    intro hdet0
    have : lam⁻¹ = 0 := by linear_combination -hdet0
    exact (inv_ne_zero hlam) this
  · intro i j; fin_cases i <;> fin_cases j <;>
      (dsimp only; simp only [rowMat4_apply, matH03_apply]; norm_num [mul_inv_cancel₀ hlam])

theorem isCongruent_matH05_inv {lam : ℂ} (hlam : lam ≠ 0) :
    Matrix.IsCongruent (matH05 lam) (matH05 lam⁻¹) := by
  refine congruence4_of_fun
    (rowMat4 1 0 0 0 0 0 1 0 0 lam⁻¹ 0 0 0 0 0 1) ?_ ?_
  · simp only [rowMat4_apply]
    intro hdet0
    have : lam⁻¹ = 0 := by linear_combination -hdet0
    exact (inv_ne_zero hlam) this
  · intro i j; fin_cases i <;> fin_cases j <;>
      (dsimp only; simp only [rowMat4_apply, matH05_apply]; norm_num [mul_inv_cancel₀ hlam])

theorem isCongruent_matH09_inv {lam : ℂ} (hlam : lam ≠ 0) :
    Matrix.IsCongruent (matH09 lam) (matH09 lam⁻¹) := by
  refine congruence4_of_fun
    (rowMat4 0 0 0 (-lam⁻¹ ^ 2) 0 0 1 0 1 (-lam) 0 0 lam⁻¹ 0 0 0) ?_ ?_
  · simp only [rowMat4_apply]
    intro hdet0
    have hEq : lam * lam⁻¹ ^ 3 = 0 := by linear_combination hdet0
    have hne : lam * lam⁻¹ ^ 3 ≠ 0 := mul_ne_zero hlam (pow_ne_zero 3 (inv_ne_zero hlam))
    exact hne hEq
  · intro i j; fin_cases i <;> fin_cases j <;>
      (dsimp only; simp only [rowMat4_apply, matH09_apply]; norm_num) <;>
      field_simp [hlam]

theorem isCongruent_matH13_swap (lam mu : ℂ) :
    Matrix.IsCongruent (matH13 lam mu) (matH13 mu lam) := by
  refine congruence4_of_fun
    (rowMat4 0 0 1 0 0 0 0 1 1 0 0 0 0 1 0 0)
    (by simp only [rowMat4_apply]; norm_num) ?_
  intro i j; fin_cases i <;> fin_cases j <;>
    (dsimp only; simp only [rowMat4_apply, matH13_apply]; norm_num)

theorem isCongruent_matH13_inv_left {lam mu : ℂ} (hlam : lam ≠ 0) :
    Matrix.IsCongruent (matH13 lam mu) (matH13 lam⁻¹ mu) := by
  refine congruence4_of_fun
    (rowMat4 1 0 0 0 0 1 0 0 0 0 0 1 0 0 lam⁻¹ 0) ?_ ?_
  · simp only [rowMat4_apply]
    intro hdet0
    have : lam⁻¹ = 0 := by linear_combination -hdet0
    exact (inv_ne_zero hlam) this
  · intro i j; fin_cases i <;> fin_cases j <;>
      (dsimp only; simp only [rowMat4_apply, matH13_apply]; norm_num [mul_inv_cancel₀ hlam])

theorem isCongruent_matH13_inv_right {lam mu : ℂ} (hmu : mu ≠ 0) :
    Matrix.IsCongruent (matH13 lam mu) (matH13 lam mu⁻¹) :=
  isCongruent_trans (isCongruent_matH13_swap lam mu)
    (isCongruent_trans (isCongruent_matH13_inv_left hmu) (isCongruent_matH13_swap mu⁻¹ lam))

theorem isCongruent_matH14_inv {lam : ℂ} (hlam : lam ≠ 0) :
    Matrix.IsCongruent (matH14 lam) (matH14 lam⁻¹) := by
  refine congruence4_of_fun
    (rowMat4 0 1 0 0 lam⁻¹ 0 0 0 0 0 1 0 0 0 0 1) ?_ ?_
  · simp only [rowMat4_apply]
    intro hdet0
    have : lam⁻¹ = 0 := by linear_combination -hdet0
    exact (inv_ne_zero hlam) this
  · intro i j; fin_cases i <;> fin_cases j <;>
      (dsimp only; simp only [rowMat4_apply, matH14_apply]; norm_num [mul_inv_cancel₀ hlam])

end CongruenceBasics

/-! ### Normalizing Raw Models into the Canonical Parameter Domain -/

section ParameterNormalization

private lemma normalize_param (z : ℂ) :
    ∃ z' : ℂ, inClosedUnitHalfDisk z' ∧ (z' = z ∨ (z ≠ 0 ∧ z' = z⁻¹)) := by
  by_cases hz : inClosedUnitHalfDisk z
  · exact ⟨z, hz, Or.inl rfl⟩
  · have hz0 : z ≠ 0 := by rintro rfl; exact hz inClosedUnitHalfDisk_zero
    exact ⟨z⁻¹, (inClosedUnitHalfDisk_or_inv hz0).resolve_left hz, Or.inr ⟨hz0, rfl⟩⟩

/-- Any model in `Heisenberg5Model` is congruent to a canonical model satisfying
`IsCanonical`. -/
theorem exists_canonical_of_model (m : Heisenberg5Model) :
    ∃ m' : Heisenberg5Model, m'.IsCanonical ∧ Matrix.IsCongruent m.toMatrix m'.toMatrix := by
  cases m with
  | h01 => exact ⟨.h01, trivial, Matrix.IsCongruent.refl _⟩
  | h02 => exact ⟨.h02, trivial, Matrix.IsCongruent.refl _⟩
  | h04 => exact ⟨.h04, trivial, Matrix.IsCongruent.refl _⟩
  | h06 => exact ⟨.h06, trivial, Matrix.IsCongruent.refl _⟩
  | h07 => exact ⟨.h07, trivial, Matrix.IsCongruent.refl _⟩
  | h08 => exact ⟨.h08, trivial, Matrix.IsCongruent.refl _⟩
  | h10 => exact ⟨.h10, trivial, Matrix.IsCongruent.refl _⟩
  | h11 => exact ⟨.h11, trivial, Matrix.IsCongruent.refl _⟩
  | h12 => exact ⟨.h12, trivial, Matrix.IsCongruent.refl _⟩
  | h15 => exact ⟨.h15, trivial, Matrix.IsCongruent.refl _⟩
  | h03 lam =>
    obtain ⟨lam', hlam', rfl | ⟨h0, rfl⟩⟩ := normalize_param lam
    · exact ⟨.h03 lam', hlam', Matrix.IsCongruent.refl _⟩
    · exact ⟨.h03 lam⁻¹, hlam', isCongruent_matH03_inv h0⟩
  | h05 lam =>
    obtain ⟨lam', hlam', rfl | ⟨h0, rfl⟩⟩ := normalize_param lam
    · exact ⟨.h05 lam', hlam', Matrix.IsCongruent.refl _⟩
    · exact ⟨.h05 lam⁻¹, hlam', isCongruent_matH05_inv h0⟩
  | h09 lam =>
    obtain ⟨lam', hlam', hcase⟩ := normalize_param lam
    have hcongr : Matrix.IsCongruent (matH09 lam) (matH09 lam') := by
      rcases hcase with rfl | ⟨h0, rfl⟩
      · exact Matrix.IsCongruent.refl _
      · exact isCongruent_matH09_inv h0
    by_cases h0 : lam' = 0
    · subst h0
      refine ⟨.h15, trivial, isCongruent_trans hcongr ?_⟩
      refine congruence4_of_fun
        (rowMat4 1 0 0 0 0 0 1 0 0 1 0 0 0 0 0 1) (by simp only [rowMat4_apply]; norm_num) ?_
      intro i j
      rw [Heisenberg5Model.toMatrix_h15]
      fin_cases i <;> fin_cases j <;>
        (dsimp only; simp only [rowMat4_apply, matH09_apply, matH15_apply]; norm_num)
    · by_cases hm1 : lam' = -1
      · subst hm1
        refine ⟨.h12, trivial, isCongruent_trans hcongr ?_⟩
        refine congruence4_of_fun
          (rowMat4 (-1 / 2) 0 0 (1 / 2) 0 1 1 0
            (-Complex.I / 2) 0 0 (-Complex.I / 2) Complex.I Complex.I (-Complex.I) 0) ?_ ?_
        · simp only [rowMat4_apply]
          intro hdet0
          have h1 : Complex.I ^ 2 = -1 := Complex.I_sq
          have hzero : Complex.I ^ 2 = 0 := by
            have hdet_eval :
                -1 / 2 * (1 * 0 * 0 - 1 * (-Complex.I / 2) * -Complex.I - 1 * 0 * 0 +
                  1 * (-Complex.I / 2) * Complex.I + 0 * 0 * -Complex.I - 0 * 0 * Complex.I) -
                0 * (0 * 0 * 0 - 0 * (-Complex.I / 2) * -Complex.I - 1 * (-Complex.I / 2) * 0 +
                  1 * (-Complex.I / 2) * Complex.I + 0 * (-Complex.I / 2) * -Complex.I -
                  0 * 0 * Complex.I) +
                0 * (0 * 0 * 0 - 0 * (-Complex.I / 2) * Complex.I - 1 * (-Complex.I / 2) * 0 +
                  1 * (-Complex.I / 2) * Complex.I + 0 * (-Complex.I / 2) * Complex.I -
                  0 * 0 * Complex.I) -
                1 / 2 * (0 * 0 * -Complex.I - 0 * 0 * Complex.I -
                  1 * (-Complex.I / 2) * -Complex.I + 1 * 0 * Complex.I +
                  1 * (-Complex.I / 2) * Complex.I - 1 * 0 * Complex.I) =
                Complex.I ^ 2 := by ring
            rw [hdet_eval] at hdet0
            exact hdet0
          rw [h1] at hzero
          norm_num at hzero
        · intro i j
          rw [Heisenberg5Model.toMatrix_h12]
          (fin_cases i <;> fin_cases j <;>
            (dsimp only; simp only [rowMat4_apply, matH09_apply, matH12_apply];
             ring_nf; simp [Complex.I_sq])) <;> norm_num
      · exact ⟨.h09 lam', ⟨hlam', hm1, h0⟩, hcongr⟩
  | h13 lam mu =>
    obtain ⟨lam', hlam', hcase1⟩ := normalize_param lam
    obtain ⟨mu', hmu', hcase2⟩ := normalize_param mu
    have h1 : Matrix.IsCongruent (matH13 lam mu) (matH13 lam' mu) := by
      rcases hcase1 with rfl | ⟨h0, rfl⟩
      · exact Matrix.IsCongruent.refl _
      · exact isCongruent_matH13_inv_left h0
    have h2 : Matrix.IsCongruent (matH13 lam' mu) (matH13 lam' mu') := by
      rcases hcase2 with rfl | ⟨h0, rfl⟩
      · exact Matrix.IsCongruent.refl _
      · exact isCongruent_matH13_inv_right h0
    have h12 := isCongruent_trans h1 h2
    rcases inRightHalfPlane_sub_total lam' mu' with hord | hord
    · exact ⟨.h13 lam' mu', ⟨hlam', hmu', hord⟩, h12⟩
    · exact ⟨.h13 mu' lam', ⟨hmu', hlam', hord⟩,
        isCongruent_trans h12 (isCongruent_matH13_swap lam' mu')⟩
  | h14 lam =>
    obtain ⟨lam', hlam', rfl | ⟨h0, rfl⟩⟩ := normalize_param lam
    · exact ⟨.h14 lam', hlam', Matrix.IsCongruent.refl _⟩
    · exact ⟨.h14 lam⁻¹, hlam', isCongruent_matH14_inv h0⟩

end ParameterNormalization

end Papers.arxiv_2406_07557
