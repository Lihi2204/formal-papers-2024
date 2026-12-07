module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Il'yn, A. V. Kopyev, V. A. Sirota, K.
   P. Zybin, "Stochastic identities for random isotropic fields", arXiv:2409.04131 (v2),
   https://arxiv.org/abs/2409.04131, DOI: https://doi.org/10.1103/PhysRevFluids.10.L022602.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04131.AxialSymmetry

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Table 2 Identities Across the Six Coordinate Frames for Axially Symmetric Tensors

Complete formalization of the six `SO(3)` coordinate frames, principal `2 × 2` minor reductions,
and all twelve expectation-equals-one identities of Table 2 in Section 5 of
A. S. Il'yn, A. V. Kopyev, V. A. Sirota, and K. P. Zybin, *Stochastic identities for random
isotropic fields* (`arXiv:2409.04131v2`, *Phys. Rev. Fluids* 10, L022602).

## Main declarations

* `Papers.arxiv_2409_04131.principalMinor2`, `principalMinor2_pos`,
  `principalMinor2_gramMatrix_pos`: principal `2 × 2` minors
  `m_{ij} = Γ_{ii} Γ_{jj} - Γ_{ij} Γ_{ji}` and positivity on `Γ = Aᵀ * A`.
* `Papers.arxiv_2409_04131.frame123`, `frame13m2`, `frame231`, `frame2m13`, `frame312`,
  `frame3m21`: the six `SO(3)` coordinate frames of Table 2.
* `Papers.arxiv_2409_04131.table2_row1_x_integrand` through `table2_row6_z_integrand`:
  algebraic frame-reduction identities expressing the rotated leading minors in terms of
  `s_1, s_2, s_3, Γ_{22}, Γ_{33}, m_{13}, m_{23}`.
* `Papers.arxiv_2409_04131.table2_row1_x`, `table2_row1_z`, `table2_row2_x`, `table2_row2_y`,
  `table2_row3_x`, `table2_row3_y`, `table2_row4_y`, `table2_row4_z`, `table2_row5_y`,
  `table2_row5_z`, `table2_row6_x`, `table2_row6_z`: all twelve entries of Table 2.

## Source correspondence

* `png-PRFluids-Let_2024_invariants_v-arx.tex` (`arXiv:2409.04131v2`, Section 5):
  - Unnumbered displays (L289–L335) -> `table2_row2_x_integrand`, `table2_row3_x_integrand`,
    `table2_row3_y_integrand`, `table2_row2_y_integrand`
  - Table 2 (`\label{tab:2}`, L349–L380) -> `table2_row1_x` through `table2_row6_z`

## Formalization Notes

None.
-/

public section

open scoped Matrix BigOperators ENNReal
open MeasureTheory

namespace Papers.arxiv_2409_04131

/-! ### 1. Principal `2 × 2` minors and the six `SO(3)` frames of Table 2 -/

section Table2Frames

/-- Principal `2 × 2` minor `m_{ij} = Γ_{ii} Γ_{jj} - Γ_{ij} Γ_{ji}` of a `3 × 3` matrix. -/
@[expose] def principalMinor2 (Γ : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) : ℝ :=
  Γ i i * Γ j j - Γ i j * Γ j i

theorem principalMinor2_def (Γ : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    principalMinor2 Γ i j = Γ i i * Γ j j - Γ i j * Γ j i := rfl

theorem principalMinor2_eq_det_submatrix (Γ : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    principalMinor2 Γ i j = (Γ.submatrix ![i, j] ![i, j]).det := by
  rw [principalMinor2_def, Matrix.det_fin_two]
  simp

/-- Any principal `2 × 2` minor (`i ≠ j`) of a positive-definite `3 × 3` matrix is strictly
positive. -/
theorem principalMinor2_pos {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : Γ.PosDef)
    {i j : Fin 3} (hij : i ≠ j) :
    0 < principalMinor2 Γ i j := by
  have hinj : Function.Injective ![i, j] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  rw [principalMinor2_eq_det_submatrix]
  exact (hΓ.submatrix hinj).det_pos

/-- Any principal `2 × 2` minor (`i ≠ j`) of `gramMatrix A` is strictly positive when `A.det ≠ 0`.
-/
theorem principalMinor2_gramMatrix_pos {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0)
    {i j : Fin 3} (hij : i ≠ j) :
    0 < principalMinor2 (gramMatrix A) i j :=
  principalMinor2_pos (gramMatrix_posDef hA) hij

/-- Table 2 Row 1 coordinate frame `(e₁, e₂, e₃)`. -/
def frame123 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 1, 0; 0, 0, 1]

/-- Table 2 Row 2 coordinate frame `(e₁, e₃, -e₂)`. -/
def frame13m2 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 0, -1; 0, 1, 0]

/-- Table 2 Row 3 coordinate frame `(e₂, e₃, e₁)`. -/
def frame231 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 1; 1, 0, 0; 0, 1, 0]

/-- Table 2 Row 4 coordinate frame `(e₂, -e₁, e₃)`. -/
def frame2m13 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -1, 0; 1, 0, 0; 0, 0, 1]

/-- Table 2 Row 5 coordinate frame `(e₃, e₁, e₂)`. -/
def frame312 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 0, 0, 1; 1, 0, 0]

/-- Table 2 Row 6 coordinate frame `(e₃, -e₂, e₁)`. -/
def frame3m21 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 1; 0, -1, 0; 1, 0, 0]

theorem frame123_mem_specialOrthogonalGroup :
    frame123 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [frame123, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [frame123, Matrix.det_fin_three]

theorem frame13m2_mem_specialOrthogonalGroup :
    frame13m2 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [frame13m2, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [frame13m2, Matrix.det_fin_three]

theorem frame231_mem_specialOrthogonalGroup :
    frame231 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [frame231, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [frame231, Matrix.det_fin_three]

theorem frame2m13_mem_specialOrthogonalGroup :
    frame2m13 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [frame2m13, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [frame2m13, Matrix.det_fin_three]

theorem frame312_mem_specialOrthogonalGroup :
    frame312 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [frame312, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [frame312, Matrix.det_fin_three]

theorem frame3m21_mem_specialOrthogonalGroup :
    frame3m21 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [frame3m21, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [frame3m21, Matrix.det_fin_three]

private lemma frame123_col0 :
    frame123 *ᵥ (EuclideanSpace.single 0 1).ofLp = (EuclideanSpace.single 0 1).ofLp := by
  ext i; fin_cases i <;> simp [frame123, Matrix.mulVec, dotProduct]

private lemma frame123_col2 :
    frame123 *ᵥ (EuclideanSpace.single 2 1).ofLp = (EuclideanSpace.single 2 1).ofLp := by
  ext i; fin_cases i <;> simp [frame123, Matrix.mulVec, dotProduct]

private lemma frame13m2_col0 :
    frame13m2 *ᵥ (EuclideanSpace.single 0 1).ofLp = (EuclideanSpace.single 0 1).ofLp := by
  ext i; fin_cases i <;> simp [frame13m2, Matrix.mulVec, dotProduct]

private lemma frame13m2_col2 :
    frame13m2 *ᵥ (EuclideanSpace.single 2 1).ofLp = -(EuclideanSpace.single 1 1).ofLp := by
  ext i; fin_cases i <;> simp [frame13m2, Matrix.mulVec, dotProduct]

private lemma frame231_col0 :
    frame231 *ᵥ (EuclideanSpace.single 0 1).ofLp = (EuclideanSpace.single 1 1).ofLp := by
  ext i; fin_cases i <;> simp [frame231, Matrix.mulVec, dotProduct]

private lemma frame231_col2 :
    frame231 *ᵥ (EuclideanSpace.single 2 1).ofLp = (EuclideanSpace.single 0 1).ofLp := by
  ext i; fin_cases i <;> simp [frame231, Matrix.mulVec, dotProduct]

private lemma frame2m13_col0 :
    frame2m13 *ᵥ (EuclideanSpace.single 0 1).ofLp = (EuclideanSpace.single 1 1).ofLp := by
  ext i; fin_cases i <;> simp [frame2m13, Matrix.mulVec, dotProduct]

private lemma frame2m13_col2 :
    frame2m13 *ᵥ (EuclideanSpace.single 2 1).ofLp = (EuclideanSpace.single 2 1).ofLp := by
  ext i; fin_cases i <;> simp [frame2m13, Matrix.mulVec, dotProduct]

private lemma frame312_col0 :
    frame312 *ᵥ (EuclideanSpace.single 0 1).ofLp = (EuclideanSpace.single 2 1).ofLp := by
  ext i; fin_cases i <;> simp [frame312, Matrix.mulVec, dotProduct]

private lemma frame312_col2 :
    frame312 *ᵥ (EuclideanSpace.single 2 1).ofLp = (EuclideanSpace.single 1 1).ofLp := by
  ext i; fin_cases i <;> simp [frame312, Matrix.mulVec, dotProduct]

private lemma frame3m21_col0 :
    frame3m21 *ᵥ (EuclideanSpace.single 0 1).ofLp = (EuclideanSpace.single 2 1).ofLp := by
  ext i; fin_cases i <;> simp [frame3m21, Matrix.mulVec, dotProduct]

private lemma frame3m21_col2 :
    frame3m21 *ᵥ (EuclideanSpace.single 2 1).ofLp = (EuclideanSpace.single 0 1).ofLp := by
  ext i; fin_cases i <;> simp [frame3m21, Matrix.mulVec, dotProduct]

private lemma isAxiallySymmetricMatrixLaw_neg {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)}
    {u : EuclideanSpace ℝ (Fin 3)} (hμ : IsAxiallySymmetricMatrixLaw μ u) :
    IsAxiallySymmetricMatrixLaw μ (-u) := by
  rw [isAxiallySymmetricMatrixLaw_iff] at hμ ⊢
  intro R hR hRneg
  apply hμ R hR
  have h1 : R *ᵥ (-u.ofLp) = -u.ofLp := hRneg
  rw [Matrix.mulVec_neg] at h1
  exact neg_inj.mp h1

private lemma sqrt_rpow_neg_two' {x : ℝ} (hx : 0 < x) : (Real.sqrt x) ^ (-2 : ℝ) = x⁻¹ := by
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Real.sqrt_nonneg x),
    Real.rpow_natCast, Real.sq_sqrt hx.le]

private lemma leadingMinorSqrt_one_three (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    leadingMinorSqrt Γ 1 (by omega) = Real.sqrt (Γ 0 0) := by
  rw [leadingMinorSqrt_def, Matrix.leadingPrincipalMinor_def, Matrix.det_fin_one,
    Matrix.leadingPrincipalSubmatrix_apply]
  rfl

private lemma leadingMinorSqrt_two_three (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    leadingMinorSqrt Γ 2 (by omega) = Real.sqrt (Γ 0 0 * Γ 1 1 - Γ 0 1 * Γ 1 0) := by
  rw [leadingMinorSqrt_def, Matrix.leadingPrincipalMinor_def, Matrix.det_fin_two,
    Matrix.leadingPrincipalSubmatrix_apply, Matrix.leadingPrincipalSubmatrix_apply,
    Matrix.leadingPrincipalSubmatrix_apply, Matrix.leadingPrincipalSubmatrix_apply]
  rfl

private lemma leadingMinorSqrt_three_conj_so {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    leadingMinorSqrt (gramMatrix (Qᵀ * A * Q)) 3 le_rfl =
      leadingMinorSqrt (gramMatrix A) 3 le_rfl := by
  have hQ_det : Q.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).2
  rw [leadingMinorSqrt_self_gramMatrix, leadingMinorSqrt_self_gramMatrix]
  simp [Matrix.det_mul, Matrix.det_transpose, hQ_det]

private lemma frame13m2_leadingMinorSqrt_two (A : Matrix (Fin 3) (Fin 3) ℝ) :
    leadingMinorSqrt (gramMatrix (frame13m2ᵀ * A * frame13m2)) 2 (by omega) =
      Real.sqrt (principalMinor2 (gramMatrix A) 0 2) := by
  rw [gramMatrix_conj_orthogonal
      (Matrix.mem_specialOrthogonalGroup_iff.mp frame13m2_mem_specialOrthogonalGroup).1,
    leadingMinorSqrt_two_three, principalMinor2_def]
  congr 1
  simp [frame13m2, Matrix.mul_apply, Fin.sum_univ_three]

private lemma frame231_leadingMinorSqrt_two (A : Matrix (Fin 3) (Fin 3) ℝ) :
    leadingMinorSqrt (gramMatrix (frame231ᵀ * A * frame231)) 2 (by omega) =
      Real.sqrt (principalMinor2 (gramMatrix A) 1 2) := by
  rw [gramMatrix_conj_orthogonal
      (Matrix.mem_specialOrthogonalGroup_iff.mp frame231_mem_specialOrthogonalGroup).1,
    leadingMinorSqrt_two_three, principalMinor2_def]
  congr 1
  simp [frame231, Matrix.mul_apply, Fin.sum_univ_three]

private lemma frame2m13_leadingMinorSqrt_two (A : Matrix (Fin 3) (Fin 3) ℝ) :
    leadingMinorSqrt (gramMatrix (frame2m13ᵀ * A * frame2m13)) 2 (by omega) =
      leadingMinorSqrt (gramMatrix A) 2 (by omega) := by
  rw [gramMatrix_conj_orthogonal
      (Matrix.mem_specialOrthogonalGroup_iff.mp frame2m13_mem_specialOrthogonalGroup).1,
    leadingMinorSqrt_two_three, leadingMinorSqrt_two_three]
  congr 1
  simp [frame2m13, Matrix.mul_apply, Fin.sum_univ_three]
  ring

private lemma frame312_leadingMinorSqrt_two (A : Matrix (Fin 3) (Fin 3) ℝ) :
    leadingMinorSqrt (gramMatrix (frame312ᵀ * A * frame312)) 2 (by omega) =
      Real.sqrt (principalMinor2 (gramMatrix A) 0 2) := by
  rw [gramMatrix_conj_orthogonal
      (Matrix.mem_specialOrthogonalGroup_iff.mp frame312_mem_specialOrthogonalGroup).1,
    leadingMinorSqrt_two_three, principalMinor2_def]
  congr 1
  simp [frame312, Matrix.mul_apply, Fin.sum_univ_three]
  ring

private lemma frame3m21_leadingMinorSqrt_two (A : Matrix (Fin 3) (Fin 3) ℝ) :
    leadingMinorSqrt (gramMatrix (frame3m21ᵀ * A * frame3m21)) 2 (by omega) =
      Real.sqrt (principalMinor2 (gramMatrix A) 1 2) := by
  rw [gramMatrix_conj_orthogonal
      (Matrix.mem_specialOrthogonalGroup_iff.mp frame3m21_mem_specialOrthogonalGroup).1,
    leadingMinorSqrt_two_three, principalMinor2_def]
  congr 1
  simp [frame3m21, Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-! #### Algebraic frame-reduction identities for Table 2 -/

/-- Algebraic reduction of the Row 1 (`(e₁, e₂, e₃)`) `x`-axis integrand. -/
theorem table2_row1_x_integrand (A : Matrix (Fin 3) (Fin 3) ℝ) :
    leadingMinorSqrt (gramMatrix (frame123ᵀ * A * frame123)) 1 (by omega) *
      (leadingMinorSqrt (gramMatrix (frame123ᵀ * A * frame123)) 2 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix (frame123ᵀ * A * frame123)) 3 le_rfl =
    leadingMinorSqrt (gramMatrix A) 1 (by omega) *
      (leadingMinorSqrt (gramMatrix A) 2 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix A) 3 le_rfl := by
  have h1 : frame123 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  simp [h1]

/-- Algebraic reduction of the Row 1 (`(e₁, e₂, e₃)`) `z`-axis integrand. -/
theorem table2_row1_z_integrand (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (leadingMinorSqrt (gramMatrix (frame123ᵀ * A * frame123)) 1 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix (frame123ᵀ * A * frame123)) 2 (by omega) =
    (leadingMinorSqrt (gramMatrix A) 1 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix A) 2 (by omega) := by
  have h1 : frame123 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  simp [h1]

/-- Algebraic reduction of the Row 2 (`(e₁, e₃, -e₂)`) `x`-axis integrand:
`s'_1 s'_2^{-2} s'_3 = s_1 m_{13}^{-1} s_3`. -/
theorem table2_row2_x_integrand {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) :
    leadingMinorSqrt (gramMatrix (frame13m2ᵀ * A * frame13m2)) 1 (by omega) *
      (leadingMinorSqrt (gramMatrix (frame13m2ᵀ * A * frame13m2)) 2 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix (frame13m2ᵀ * A * frame13m2)) 3 le_rfl =
    leadingMinorSqrt (gramMatrix A) 1 (by omega) *
      (principalMinor2 (gramMatrix A) 0 2)⁻¹ *
      leadingMinorSqrt (gramMatrix A) 3 le_rfl := by
  have hm13 : 0 < principalMinor2 (gramMatrix A) 0 2 :=
    principalMinor2_gramMatrix_pos hA (by decide)
  have hs1 : leadingMinorSqrt (gramMatrix (frame13m2ᵀ * A * frame13m2)) 1 (by omega) =
      leadingMinorSqrt (gramMatrix A) 1 (by omega) := by
    rw [gramMatrix_conj_orthogonal
        (Matrix.mem_specialOrthogonalGroup_iff.mp frame13m2_mem_specialOrthogonalGroup).1,
      leadingMinorSqrt_one_three, leadingMinorSqrt_one_three]
    congr 1
    simp [frame13m2, Matrix.mul_apply, Fin.sum_univ_three]
  rw [hs1, frame13m2_leadingMinorSqrt_two, sqrt_rpow_neg_two' hm13,
    leadingMinorSqrt_three_conj_so frame13m2_mem_specialOrthogonalGroup]

/-- Algebraic reduction of the Row 2 (`(e₁, e₃, -e₂)`) `y`-axis integrand:
`s'_1^{-2} s'_2 = s_1^{-2} √m_{13}`. -/
theorem table2_row2_y_integrand (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (leadingMinorSqrt (gramMatrix (frame13m2ᵀ * A * frame13m2)) 1 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix (frame13m2ᵀ * A * frame13m2)) 2 (by omega) =
    (leadingMinorSqrt (gramMatrix A) 1 (by omega)) ^ (-2 : ℝ) *
      Real.sqrt (principalMinor2 (gramMatrix A) 0 2) := by
  have hs1 : leadingMinorSqrt (gramMatrix (frame13m2ᵀ * A * frame13m2)) 1 (by omega) =
      leadingMinorSqrt (gramMatrix A) 1 (by omega) := by
    rw [gramMatrix_conj_orthogonal
        (Matrix.mem_specialOrthogonalGroup_iff.mp frame13m2_mem_specialOrthogonalGroup).1,
      leadingMinorSqrt_one_three, leadingMinorSqrt_one_three]
    congr 1
    simp [frame13m2, Matrix.mul_apply, Fin.sum_univ_three]
  rw [hs1, frame13m2_leadingMinorSqrt_two]

/-- Algebraic reduction of the Row 3 (`(e₂, e₃, e₁)`) `x`-axis integrand:
`s''_1^{-2} s''_2 = Γ_{22}^{-1} √m_{23}`. -/
theorem table2_row3_x_integrand {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) :
    (leadingMinorSqrt (gramMatrix (frame231ᵀ * A * frame231)) 1 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix (frame231ᵀ * A * frame231)) 2 (by omega) =
    (gramMatrix A 1 1)⁻¹ * Real.sqrt (principalMinor2 (gramMatrix A) 1 2) := by
  have h22 : 0 < gramMatrix A 1 1 := (gramMatrix_posDef hA).diag_pos
  have hs1 : leadingMinorSqrt (gramMatrix (frame231ᵀ * A * frame231)) 1 (by omega) =
      Real.sqrt (gramMatrix A 1 1) := by
    rw [gramMatrix_conj_orthogonal
        (Matrix.mem_specialOrthogonalGroup_iff.mp frame231_mem_specialOrthogonalGroup).1,
      leadingMinorSqrt_one_three]
    congr 1
    simp [frame231, Matrix.mul_apply, Fin.sum_univ_three]
  rw [hs1, sqrt_rpow_neg_two' h22, frame231_leadingMinorSqrt_two]

/-- Algebraic reduction of the Row 3 (`(e₂, e₃, e₁)`) `y`-axis integrand:
`s''_1 s''_2^{-2} s''_3 = √Γ_{22} m_{23}^{-1} s_3`. -/
theorem table2_row3_y_integrand {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) :
    leadingMinorSqrt (gramMatrix (frame231ᵀ * A * frame231)) 1 (by omega) *
      (leadingMinorSqrt (gramMatrix (frame231ᵀ * A * frame231)) 2 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix (frame231ᵀ * A * frame231)) 3 le_rfl =
    Real.sqrt (gramMatrix A 1 1) * (principalMinor2 (gramMatrix A) 1 2)⁻¹ *
      leadingMinorSqrt (gramMatrix A) 3 le_rfl := by
  have hm23 : 0 < principalMinor2 (gramMatrix A) 1 2 :=
    principalMinor2_gramMatrix_pos hA (by decide)
  have hs1 : leadingMinorSqrt (gramMatrix (frame231ᵀ * A * frame231)) 1 (by omega) =
      Real.sqrt (gramMatrix A 1 1) := by
    rw [gramMatrix_conj_orthogonal
        (Matrix.mem_specialOrthogonalGroup_iff.mp frame231_mem_specialOrthogonalGroup).1,
      leadingMinorSqrt_one_three]
    congr 1
    simp [frame231, Matrix.mul_apply, Fin.sum_univ_three]
  rw [hs1, frame231_leadingMinorSqrt_two, sqrt_rpow_neg_two' hm23,
    leadingMinorSqrt_three_conj_so frame231_mem_specialOrthogonalGroup]

/-- Algebraic reduction of the Row 4 (`(e₂, -e₁, e₃)`) `y`-axis integrand:
`s'_1 s'_2^{-2} s'_3 = √Γ_{22} s_2^{-2} s_3`. -/
theorem table2_row4_y_integrand (A : Matrix (Fin 3) (Fin 3) ℝ) :
    leadingMinorSqrt (gramMatrix (frame2m13ᵀ * A * frame2m13)) 1 (by omega) *
      (leadingMinorSqrt (gramMatrix (frame2m13ᵀ * A * frame2m13)) 2 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix (frame2m13ᵀ * A * frame2m13)) 3 le_rfl =
    Real.sqrt (gramMatrix A 1 1) *
      (leadingMinorSqrt (gramMatrix A) 2 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix A) 3 le_rfl := by
  have hs1 : leadingMinorSqrt (gramMatrix (frame2m13ᵀ * A * frame2m13)) 1 (by omega) =
      Real.sqrt (gramMatrix A 1 1) := by
    rw [gramMatrix_conj_orthogonal
        (Matrix.mem_specialOrthogonalGroup_iff.mp frame2m13_mem_specialOrthogonalGroup).1,
      leadingMinorSqrt_one_three]
    congr 1
    simp [frame2m13, Matrix.mul_apply, Fin.sum_univ_three]
  rw [hs1, frame2m13_leadingMinorSqrt_two,
    leadingMinorSqrt_three_conj_so frame2m13_mem_specialOrthogonalGroup]

/-- Algebraic reduction of the Row 4 (`(e₂, -e₁, e₃)`) `z`-axis integrand:
`s'_1^{-2} s'_2 = Γ_{22}^{-1} s_2`. -/
theorem table2_row4_z_integrand {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) :
    (leadingMinorSqrt (gramMatrix (frame2m13ᵀ * A * frame2m13)) 1 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix (frame2m13ᵀ * A * frame2m13)) 2 (by omega) =
    (gramMatrix A 1 1)⁻¹ * leadingMinorSqrt (gramMatrix A) 2 (by omega) := by
  have h22 : 0 < gramMatrix A 1 1 := (gramMatrix_posDef hA).diag_pos
  have hs1 : leadingMinorSqrt (gramMatrix (frame2m13ᵀ * A * frame2m13)) 1 (by omega) =
      Real.sqrt (gramMatrix A 1 1) := by
    rw [gramMatrix_conj_orthogonal
        (Matrix.mem_specialOrthogonalGroup_iff.mp frame2m13_mem_specialOrthogonalGroup).1,
      leadingMinorSqrt_one_three]
    congr 1
    simp [frame2m13, Matrix.mul_apply, Fin.sum_univ_three]
  rw [hs1, sqrt_rpow_neg_two' h22, frame2m13_leadingMinorSqrt_two]

/-- Algebraic reduction of the Row 5 (`(e₃, e₁, e₂)`) `y`-axis integrand:
`s'_1^{-2} s'_2 = √m_{13} Γ_{33}^{-1}`. -/
theorem table2_row5_y_integrand {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) :
    (leadingMinorSqrt (gramMatrix (frame312ᵀ * A * frame312)) 1 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix (frame312ᵀ * A * frame312)) 2 (by omega) =
    Real.sqrt (principalMinor2 (gramMatrix A) 0 2) * (gramMatrix A 2 2)⁻¹ := by
  have h33 : 0 < gramMatrix A 2 2 := (gramMatrix_posDef hA).diag_pos
  have hs1 : leadingMinorSqrt (gramMatrix (frame312ᵀ * A * frame312)) 1 (by omega) =
      Real.sqrt (gramMatrix A 2 2) := by
    rw [gramMatrix_conj_orthogonal
        (Matrix.mem_specialOrthogonalGroup_iff.mp frame312_mem_specialOrthogonalGroup).1,
      leadingMinorSqrt_one_three]
    congr 1
    simp [frame312, Matrix.mul_apply, Fin.sum_univ_three]
  rw [hs1, sqrt_rpow_neg_two' h33, frame312_leadingMinorSqrt_two, mul_comm]

/-- Algebraic reduction of the Row 5 (`(e₃, e₁, e₂)`) `z`-axis integrand:
`s'_1 s'_2^{-2} s'_3 = √Γ_{33} m_{13}^{-1} s_3`. -/
theorem table2_row5_z_integrand {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) :
    leadingMinorSqrt (gramMatrix (frame312ᵀ * A * frame312)) 1 (by omega) *
      (leadingMinorSqrt (gramMatrix (frame312ᵀ * A * frame312)) 2 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix (frame312ᵀ * A * frame312)) 3 le_rfl =
    Real.sqrt (gramMatrix A 2 2) * (principalMinor2 (gramMatrix A) 0 2)⁻¹ *
      leadingMinorSqrt (gramMatrix A) 3 le_rfl := by
  have hm13 : 0 < principalMinor2 (gramMatrix A) 0 2 :=
    principalMinor2_gramMatrix_pos hA (by decide)
  have hs1 : leadingMinorSqrt (gramMatrix (frame312ᵀ * A * frame312)) 1 (by omega) =
      Real.sqrt (gramMatrix A 2 2) := by
    rw [gramMatrix_conj_orthogonal
        (Matrix.mem_specialOrthogonalGroup_iff.mp frame312_mem_specialOrthogonalGroup).1,
      leadingMinorSqrt_one_three]
    congr 1
    simp [frame312, Matrix.mul_apply, Fin.sum_univ_three]
  rw [hs1, frame312_leadingMinorSqrt_two, sqrt_rpow_neg_two' hm13,
    leadingMinorSqrt_three_conj_so frame312_mem_specialOrthogonalGroup]

/-- Algebraic reduction of the Row 6 (`(e₃, -e₂, e₁)`) `x`-axis integrand:
`s'_1^{-2} s'_2 = Γ_{33}^{-1} √m_{23}`. -/
theorem table2_row6_x_integrand {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) :
    (leadingMinorSqrt (gramMatrix (frame3m21ᵀ * A * frame3m21)) 1 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix (frame3m21ᵀ * A * frame3m21)) 2 (by omega) =
    (gramMatrix A 2 2)⁻¹ * Real.sqrt (principalMinor2 (gramMatrix A) 1 2) := by
  have h33 : 0 < gramMatrix A 2 2 := (gramMatrix_posDef hA).diag_pos
  have hs1 : leadingMinorSqrt (gramMatrix (frame3m21ᵀ * A * frame3m21)) 1 (by omega) =
      Real.sqrt (gramMatrix A 2 2) := by
    rw [gramMatrix_conj_orthogonal
        (Matrix.mem_specialOrthogonalGroup_iff.mp frame3m21_mem_specialOrthogonalGroup).1,
      leadingMinorSqrt_one_three]
    congr 1
    simp [frame3m21, Matrix.mul_apply, Fin.sum_univ_three]
  rw [hs1, sqrt_rpow_neg_two' h33, frame3m21_leadingMinorSqrt_two]

/-- Algebraic reduction of the Row 6 (`(e₃, -e₂, e₁)`) `z`-axis integrand:
`s'_1 s'_2^{-2} s'_3 = √Γ_{33} m_{23}^{-1} s_3`. -/
theorem table2_row6_z_integrand {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) :
    leadingMinorSqrt (gramMatrix (frame3m21ᵀ * A * frame3m21)) 1 (by omega) *
      (leadingMinorSqrt (gramMatrix (frame3m21ᵀ * A * frame3m21)) 2 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix (frame3m21ᵀ * A * frame3m21)) 3 le_rfl =
    Real.sqrt (gramMatrix A 2 2) * (principalMinor2 (gramMatrix A) 1 2)⁻¹ *
      leadingMinorSqrt (gramMatrix A) 3 le_rfl := by
  have hm23 : 0 < principalMinor2 (gramMatrix A) 1 2 :=
    principalMinor2_gramMatrix_pos hA (by decide)
  have hs1 : leadingMinorSqrt (gramMatrix (frame3m21ᵀ * A * frame3m21)) 1 (by omega) =
      Real.sqrt (gramMatrix A 2 2) := by
    rw [gramMatrix_conj_orthogonal
        (Matrix.mem_specialOrthogonalGroup_iff.mp frame3m21_mem_specialOrthogonalGroup).1,
      leadingMinorSqrt_one_three]
    congr 1
    simp [frame3m21, Matrix.mul_apply, Fin.sum_univ_three]
  rw [hs1, frame3m21_leadingMinorSqrt_two, sqrt_rpow_neg_two' hm23,
    leadingMinorSqrt_three_conj_so frame3m21_mem_specialOrthogonalGroup]

end Table2Frames

/-! ### 2. All twelve expectation-equals-one identities of Table 2 -/

section Table2Identities

/-- **Table 2, Row 1, `x`-axis (`(e₁, e₂, e₃)`)**: `⟨s_1 s_2^{-2} s_3⟩ = 1`. -/
theorem table2_row1_x {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)} [IsProbabilityMeasure μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0)
    (hμ : IsAxiallySymmetricMatrixLaw μ (EuclideanSpace.single 0 1)) :
    (∫ A, leadingMinorSqrt (gramMatrix A) 1 (by omega) *
      (leadingMinorSqrt (gramMatrix A) 2 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix A) 3 le_rfl ∂μ) = 1 := by
  have hid := axial_first_axis_frame_identity hdet hμ
    frame123_mem_specialOrthogonalGroup frame123_col0
  simp_rw [table2_row1_x_integrand] at hid
  exact hid

/-- **Table 2, Row 1, `z`-axis (`(e₁, e₂, e₃)`)**: `⟨s_1^{-2} s_2⟩ = 1`. -/
theorem table2_row1_z {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)} [IsProbabilityMeasure μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0)
    (hμ : IsAxiallySymmetricMatrixLaw μ (EuclideanSpace.single 2 1)) :
    (∫ A, (leadingMinorSqrt (gramMatrix A) 1 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix A) 2 (by omega) ∂μ) = 1 := by
  have hid := axial_third_axis_frame_identity hdet hμ
    frame123_mem_specialOrthogonalGroup frame123_col2
  simp_rw [table2_row1_z_integrand] at hid
  exact hid

/-- **Table 2, Row 2, `x`-axis (`(e₁, e₃, -e₂)`)**: `⟨s_1 m_{13}^{-1} s_3⟩ = 1`. -/
theorem table2_row2_x {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)} [IsProbabilityMeasure μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0)
    (hμ : IsAxiallySymmetricMatrixLaw μ (EuclideanSpace.single 0 1)) :
    (∫ A, leadingMinorSqrt (gramMatrix A) 1 (by omega) *
      (principalMinor2 (gramMatrix A) 0 2)⁻¹ *
      leadingMinorSqrt (gramMatrix A) 3 le_rfl ∂μ) = 1 := by
  have hid := axial_first_axis_frame_identity hdet hμ
    frame13m2_mem_specialOrthogonalGroup frame13m2_col0
  have hae : (fun A ↦ leadingMinorSqrt (gramMatrix (frame13m2ᵀ * A * frame13m2)) 1 (by omega) *
      (leadingMinorSqrt (gramMatrix (frame13m2ᵀ * A * frame13m2)) 2 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix (frame13m2ᵀ * A * frame13m2)) 3 le_rfl) =ᵐ[μ]
      fun A ↦ leadingMinorSqrt (gramMatrix A) 1 (by omega) *
        (principalMinor2 (gramMatrix A) 0 2)⁻¹ *
        leadingMinorSqrt (gramMatrix A) 3 le_rfl := by
    filter_upwards [hdet] with A hA
    exact table2_row2_x_integrand hA
  rw [← integral_congr_ae hae]
  exact hid

/-- **Table 2, Row 2, `y`-axis (`(e₁, e₃, -e₂)`)**: `⟨s_1^{-2} √m_{13}⟩ = 1`. -/
theorem table2_row2_y {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)} [IsProbabilityMeasure μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0)
    (hμ : IsAxiallySymmetricMatrixLaw μ (EuclideanSpace.single 1 1)) :
    (∫ A, (leadingMinorSqrt (gramMatrix A) 1 (by omega)) ^ (-2 : ℝ) *
      Real.sqrt (principalMinor2 (gramMatrix A) 0 2) ∂μ) = 1 := by
  have hid := axial_third_axis_frame_identity hdet (isAxiallySymmetricMatrixLaw_neg hμ)
    frame13m2_mem_specialOrthogonalGroup frame13m2_col2
  simp_rw [table2_row2_y_integrand] at hid
  exact hid

/-- **Table 2, Row 3, `x`-axis (`(e₂, e₃, e₁)`)**: `⟨Γ_{22}^{-1} √m_{23}⟩ = 1`. -/
theorem table2_row3_x {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)} [IsProbabilityMeasure μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0)
    (hμ : IsAxiallySymmetricMatrixLaw μ (EuclideanSpace.single 0 1)) :
    (∫ A, (gramMatrix A 1 1)⁻¹ * Real.sqrt (principalMinor2 (gramMatrix A) 1 2) ∂μ) = 1 := by
  have hid := axial_third_axis_frame_identity hdet hμ
    frame231_mem_specialOrthogonalGroup frame231_col2
  have hae :
      (fun A ↦ (leadingMinorSqrt (gramMatrix (frame231ᵀ * A * frame231)) 1 (by omega)) ^ (-2 : ℝ) *
        leadingMinorSqrt (gramMatrix (frame231ᵀ * A * frame231)) 2 (by omega)) =ᵐ[μ]
      fun A ↦ (gramMatrix A 1 1)⁻¹ * Real.sqrt (principalMinor2 (gramMatrix A) 1 2) := by
    filter_upwards [hdet] with A hA
    exact table2_row3_x_integrand hA
  rw [← integral_congr_ae hae]
  exact hid

/-- **Table 2, Row 3, `y`-axis (`(e₂, e₃, e₁)`)**: `⟨√Γ_{22} m_{23}^{-1} s_3⟩ = 1`. -/
theorem table2_row3_y {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)} [IsProbabilityMeasure μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0)
    (hμ : IsAxiallySymmetricMatrixLaw μ (EuclideanSpace.single 1 1)) :
    (∫ A, Real.sqrt (gramMatrix A 1 1) * (principalMinor2 (gramMatrix A) 1 2)⁻¹ *
      leadingMinorSqrt (gramMatrix A) 3 le_rfl ∂μ) = 1 := by
  have hid := axial_first_axis_frame_identity hdet hμ
    frame231_mem_specialOrthogonalGroup frame231_col0
  have hae : (fun A ↦ leadingMinorSqrt (gramMatrix (frame231ᵀ * A * frame231)) 1 (by omega) *
      (leadingMinorSqrt (gramMatrix (frame231ᵀ * A * frame231)) 2 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix (frame231ᵀ * A * frame231)) 3 le_rfl) =ᵐ[μ]
      fun A ↦ Real.sqrt (gramMatrix A 1 1) * (principalMinor2 (gramMatrix A) 1 2)⁻¹ *
        leadingMinorSqrt (gramMatrix A) 3 le_rfl := by
    filter_upwards [hdet] with A hA
    exact table2_row3_y_integrand hA
  rw [← integral_congr_ae hae]
  exact hid

/-- **Table 2, Row 4, `y`-axis (`(e₂, -e₁, e₃)`)**: `⟨√Γ_{22} s_2^{-2} s_3⟩ = 1`. -/
theorem table2_row4_y {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)} [IsProbabilityMeasure μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0)
    (hμ : IsAxiallySymmetricMatrixLaw μ (EuclideanSpace.single 1 1)) :
    (∫ A, Real.sqrt (gramMatrix A 1 1) *
      (leadingMinorSqrt (gramMatrix A) 2 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix A) 3 le_rfl ∂μ) = 1 := by
  have hid := axial_first_axis_frame_identity hdet hμ
    frame2m13_mem_specialOrthogonalGroup frame2m13_col0
  simp_rw [table2_row4_y_integrand] at hid
  exact hid

/-- **Table 2, Row 4, `z`-axis (`(e₂, -e₁, e₃)`)**: `⟨Γ_{22}^{-1} s_2⟩ = 1`. -/
theorem table2_row4_z {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)} [IsProbabilityMeasure μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0)
    (hμ : IsAxiallySymmetricMatrixLaw μ (EuclideanSpace.single 2 1)) :
    (∫ A, (gramMatrix A 1 1)⁻¹ * leadingMinorSqrt (gramMatrix A) 2 (by omega) ∂μ) = 1 := by
  have hid := axial_third_axis_frame_identity hdet hμ
    frame2m13_mem_specialOrthogonalGroup frame2m13_col2
  have hae : (fun A ↦
      (leadingMinorSqrt (gramMatrix (frame2m13ᵀ * A * frame2m13)) 1 (by omega)) ^ (-2 : ℝ) *
        leadingMinorSqrt (gramMatrix (frame2m13ᵀ * A * frame2m13)) 2 (by omega)) =ᵐ[μ]
      fun A ↦ (gramMatrix A 1 1)⁻¹ * leadingMinorSqrt (gramMatrix A) 2 (by omega) := by
    filter_upwards [hdet] with A hA
    exact table2_row4_z_integrand hA
  rw [← integral_congr_ae hae]
  exact hid

/-- **Table 2, Row 5, `y`-axis (`(e₃, e₁, e₂)`)**: `⟨√m_{13} Γ_{33}^{-1}⟩ = 1`. -/
theorem table2_row5_y {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)} [IsProbabilityMeasure μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0)
    (hμ : IsAxiallySymmetricMatrixLaw μ (EuclideanSpace.single 1 1)) :
    (∫ A, Real.sqrt (principalMinor2 (gramMatrix A) 0 2) * (gramMatrix A 2 2)⁻¹ ∂μ) = 1 := by
  have hid := axial_third_axis_frame_identity hdet hμ
    frame312_mem_specialOrthogonalGroup frame312_col2
  have hae : (fun A ↦
      (leadingMinorSqrt (gramMatrix (frame312ᵀ * A * frame312)) 1 (by omega)) ^ (-2 : ℝ) *
        leadingMinorSqrt (gramMatrix (frame312ᵀ * A * frame312)) 2 (by omega)) =ᵐ[μ]
      fun A ↦ Real.sqrt (principalMinor2 (gramMatrix A) 0 2) * (gramMatrix A 2 2)⁻¹ := by
    filter_upwards [hdet] with A hA
    exact table2_row5_y_integrand hA
  rw [← integral_congr_ae hae]
  exact hid

/-- **Table 2, Row 5, `z`-axis (`(e₃, e₁, e₂)`)**: `⟨√Γ_{33} m_{13}^{-1} s_3⟩ = 1`. -/
theorem table2_row5_z {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)} [IsProbabilityMeasure μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0)
    (hμ : IsAxiallySymmetricMatrixLaw μ (EuclideanSpace.single 2 1)) :
    (∫ A, Real.sqrt (gramMatrix A 2 2) * (principalMinor2 (gramMatrix A) 0 2)⁻¹ *
      leadingMinorSqrt (gramMatrix A) 3 le_rfl ∂μ) = 1 := by
  have hid := axial_first_axis_frame_identity hdet hμ
    frame312_mem_specialOrthogonalGroup frame312_col0
  have hae : (fun A ↦ leadingMinorSqrt (gramMatrix (frame312ᵀ * A * frame312)) 1 (by omega) *
      (leadingMinorSqrt (gramMatrix (frame312ᵀ * A * frame312)) 2 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix (frame312ᵀ * A * frame312)) 3 le_rfl) =ᵐ[μ]
      fun A ↦ Real.sqrt (gramMatrix A 2 2) * (principalMinor2 (gramMatrix A) 0 2)⁻¹ *
        leadingMinorSqrt (gramMatrix A) 3 le_rfl := by
    filter_upwards [hdet] with A hA
    exact table2_row5_z_integrand hA
  rw [← integral_congr_ae hae]
  exact hid

/-- **Table 2, Row 6, `x`-axis (`(e₃, -e₂, e₁)`)**: `⟨Γ_{33}^{-1} √m_{23}⟩ = 1`. -/
theorem table2_row6_x {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)} [IsProbabilityMeasure μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0)
    (hμ : IsAxiallySymmetricMatrixLaw μ (EuclideanSpace.single 0 1)) :
    (∫ A, (gramMatrix A 2 2)⁻¹ * Real.sqrt (principalMinor2 (gramMatrix A) 1 2) ∂μ) = 1 := by
  have hid := axial_third_axis_frame_identity hdet hμ
    frame3m21_mem_specialOrthogonalGroup frame3m21_col2
  have hae : (fun A ↦
      (leadingMinorSqrt (gramMatrix (frame3m21ᵀ * A * frame3m21)) 1 (by omega)) ^ (-2 : ℝ) *
        leadingMinorSqrt (gramMatrix (frame3m21ᵀ * A * frame3m21)) 2 (by omega)) =ᵐ[μ]
      fun A ↦ (gramMatrix A 2 2)⁻¹ * Real.sqrt (principalMinor2 (gramMatrix A) 1 2) := by
    filter_upwards [hdet] with A hA
    exact table2_row6_x_integrand hA
  rw [← integral_congr_ae hae]
  exact hid

/-- **Table 2, Row 6, `z`-axis (`(e₃, -e₂, e₁)`)**: `⟨√Γ_{33} m_{23}^{-1} s_3⟩ = 1`. -/
theorem table2_row6_z {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)} [IsProbabilityMeasure μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0)
    (hμ : IsAxiallySymmetricMatrixLaw μ (EuclideanSpace.single 2 1)) :
    (∫ A, Real.sqrt (gramMatrix A 2 2) * (principalMinor2 (gramMatrix A) 1 2)⁻¹ *
      leadingMinorSqrt (gramMatrix A) 3 le_rfl ∂μ) = 1 := by
  have hid := axial_first_axis_frame_identity hdet hμ
    frame3m21_mem_specialOrthogonalGroup frame3m21_col0
  have hae : (fun A ↦ leadingMinorSqrt (gramMatrix (frame3m21ᵀ * A * frame3m21)) 1 (by omega) *
      (leadingMinorSqrt (gramMatrix (frame3m21ᵀ * A * frame3m21)) 2 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix (frame3m21ᵀ * A * frame3m21)) 3 le_rfl) =ᵐ[μ]
      fun A ↦ Real.sqrt (gramMatrix A 2 2) * (principalMinor2 (gramMatrix A) 1 2)⁻¹ *
        leadingMinorSqrt (gramMatrix A) 3 le_rfl := by
    filter_upwards [hdet] with A hA
    exact table2_row6_z_integrand hA
  rw [← integral_congr_ae hae]
  exact hid

end Table2Identities

end Papers.arxiv_2409_04131
