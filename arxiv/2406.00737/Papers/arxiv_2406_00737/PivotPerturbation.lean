module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Edelman, John Urschel, Bowen Zhu, "On
   a perturbation analysis of Higham squared maximum Gaussian elimination growth matrices",
   arXiv:2406.00737, https://arxiv.org/abs/2406.00737. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alan Edelman, John Urschel, and Bowen Zhu,
"On a perturbation analysis of Higham squared maximum Gaussian elimination growth matrices",
arXiv:2406.00737 (2025-04-15 e-print), https://arxiv.org/abs/2406.00737.
Original paper copyright (c) 2025 Alan Edelman, John Urschel, and Bowen Zhu, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2406_00737/README.md.
-/

public import Papers.arxiv_2406_00737.Defs

import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Entrywise Pivot Perturbation Analysis for Bordered LU and Higham Squared Matrices

Non-infinitesimal perturbation formulas for the last pivot of the LU factorization without pivoting
under rank-one coordinate perturbations `A + ε • Matrix.single i j 1`, first for general invertible
bordered block-LU matrices and then specialized to unpermuted Higham squared (`Higham²`) maximum
growth matrices and Wilkinson's growth matrix.

## Main declarations

* `Papers.arxiv_2406_00737.perturbedLastPivot`,
  `Papers.arxiv_2406_00737.perturbedLastPivot_def`,
  `Papers.arxiv_2406_00737.hasUniqueLU_add_smul_single_last_right`,
  `Papers.arxiv_2406_00737.hasUniqueLU_add_smul_single_last_left`,
  `Papers.arxiv_2406_00737.hasUniqueLU_add_smul_single_last_last`,
  `Papers.arxiv_2406_00737.hasUniqueLU_add_smul_single_iff`,
  `Papers.arxiv_2406_00737.hasUniqueLU_add_smul_single_castSucc_lastPred_iff`,
  `Papers.arxiv_2406_00737.one_add_mul_inv_ne_zero_of_hasUniqueLU_border`: the entrywise perturbed
  last pivot `p_ε^{(i, j)}` and exact characterizations of unique LU existence under coordinate
  perturbations.
* `Papers.arxiv_2406_00737.perturbedLastPivot_border_castSucc_castSucc`,
  `Papers.arxiv_2406_00737.perturbedLastPivot_border_castSucc_last`,
  `Papers.arxiv_2406_00737.perturbedLastPivot_border_last_castSucc`,
  `Papers.arxiv_2406_00737.perturbedLastPivot_border_last_last`: exact last-pivot perturbation
  formulas across all four coordinate regimes of a bordered block-LU matrix.
* `Papers.arxiv_2406_00737.highamUpperFactor`,
  `Papers.arxiv_2406_00737.highamUpperFactor_highamSqMatrix`,
  `Papers.arxiv_2406_00737.IsUnpermutedHighamSqMatrix.eq_highamSqMatrix_highamUpperFactor`,
  `Papers.arxiv_2406_00737.highamDenom_ne_zero_of_lt`,
  `Papers.arxiv_2406_00737.highamDenom_ne_zero_of_le`,
  `Papers.arxiv_2406_00737.perturbedLastPivot_highamSqMatrix_of_lt`,
  `Papers.arxiv_2406_00737.perturbedLastPivot_highamSqMatrix_of_le`,
  `Papers.arxiv_2406_00737.perturbedLastPivot_highamSqMatrix_castSucc_last`,
  `Papers.arxiv_2406_00737.perturbedLastPivot_highamSqMatrix_last_castSucc`,
  `Papers.arxiv_2406_00737.perturbedLastPivot_highamSqMatrix_last_last`,
  `Papers.arxiv_2406_00737.IsUnpermutedHighamSqMatrix.perturbedLastPivot_of_lt`,
  `Papers.arxiv_2406_00737.IsUnpermutedHighamSqMatrix.perturbedLastPivot_of_le`,
  `Papers.arxiv_2406_00737.IsUnpermutedHighamSqMatrix.perturbedLastPivot_castSucc_last`,
  `Papers.arxiv_2406_00737.IsUnpermutedHighamSqMatrix.perturbedLastPivot_last_castSucc`,
  `Papers.arxiv_2406_00737.IsUnpermutedHighamSqMatrix.perturbedLastPivot_last_last`: closed-form
  rational expressions for `p_ε^{(i, j)}` on Higham squared matrices in terms of dyadic weights and
  entries of `U_hat⁻¹`.
* `Papers.arxiv_2406_00737.perturbedLastPivot_wilkinsonGrowthMatrix_of_lt`,
  `Papers.arxiv_2406_00737.perturbedLastPivot_wilkinsonGrowthMatrix_of_gt`,
  `Papers.arxiv_2406_00737.perturbedLastPivot_wilkinsonGrowthMatrix_diag`,
  `Papers.arxiv_2406_00737.perturbedLastPivot_wilkinsonGrowthMatrix_castSucc_last`,
  `Papers.arxiv_2406_00737.perturbedLastPivot_wilkinsonGrowthMatrix_last_castSucc`,
  `Papers.arxiv_2406_00737.perturbedLastPivot_wilkinsonGrowthMatrix_last_last`: explicit
  specialization to Wilkinson's matrix (`U_hat = 1`), exhibiting exponentially small top-left
  sensitivity.

## Source correspondence

Corresponds to `main.tex`:
* `\label{lemma}`: `perturbedLastPivot`, `one_add_mul_inv_ne_zero_of_hasUniqueLU_border`,
  `perturbedLastPivot_border_castSucc_castSucc`, `perturbedLastPivot_border_castSucc_last`,
  `perturbedLastPivot_border_last_castSucc`, `perturbedLastPivot_border_last_last`.
* `\label{theorem}` and `\label{eq:higham}`: `highamUpperFactor`, `highamDenom_ne_zero_of_lt`,
  `highamDenom_ne_zero_of_le`, `perturbedLastPivot_highamSqMatrix_of_lt`,
  `perturbedLastPivot_highamSqMatrix_of_le`, `perturbedLastPivot_highamSqMatrix_castSucc_last`,
  `perturbedLastPivot_highamSqMatrix_last_castSucc`, `perturbedLastPivot_highamSqMatrix_last_last`,
  `IsUnpermutedHighamSqMatrix.perturbedLastPivot_of_lt`,
  `IsUnpermutedHighamSqMatrix.perturbedLastPivot_of_le`,
  `IsUnpermutedHighamSqMatrix.perturbedLastPivot_castSucc_last`,
  `IsUnpermutedHighamSqMatrix.perturbedLastPivot_last_castSucc`,
  `IsUnpermutedHighamSqMatrix.perturbedLastPivot_last_last`.
* `\label{eqn:wilk}` and `\label{sec:experiments}` (`U_hat = I` Wilkinson specialization):
  `perturbedLastPivot_wilkinsonGrowthMatrix_of_lt`,
  `perturbedLastPivot_wilkinsonGrowthMatrix_of_gt`,
  `perturbedLastPivot_wilkinsonGrowthMatrix_diag`,
  `perturbedLastPivot_wilkinsonGrowthMatrix_castSucc_last`,
  `perturbedLastPivot_wilkinsonGrowthMatrix_last_castSucc`,
  `perturbedLastPivot_wilkinsonGrowthMatrix_last_last`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_00737

open Matrix

open scoped Matrix.Norms.Elementwise

/-! ### 1. Coordinate-perturbed last pivot and unique LU characterization -/

section PerturbedLU

private theorem smul_single_one_eq_vecMulVec {n : ℕ} (ε : ℝ) (i j : Fin n) :
    ε • Matrix.single i j (1 : ℝ) = vecMulVec (ε • Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) := by
  ext a b
  rw [Matrix.smul_apply, Matrix.single_apply, vecMulVec_apply, Pi.smul_apply, Pi.single_apply,
    Pi.single_apply, smul_eq_mul, smul_eq_mul]
  by_cases ha : i = a <;> by_cases hb : j = b
  · subst ha hb; simp
  · subst ha; simp [hb, Ne.symm hb]
  · simp [ha, Ne.symm ha]
  · simp [ha, Ne.symm ha]

private theorem det_add_smul_single_one {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnit B) (ε : ℝ) (i j : Fin n) :
    (B + ε • Matrix.single i j (1 : ℝ)).det = B.det * (1 + ε * B⁻¹ j i) := by
  rw [smul_single_one_eq_vecMulVec, det_add_vecMulVec hB]
  congr 2
  simp [dotProduct, mulVec, Pi.single_apply, mul_comm]

private theorem isUnit_add_smul_single_one_iff {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnit B) (ε : ℝ) (i j : Fin n) :
    IsUnit (B + ε • Matrix.single i j (1 : ℝ)) ↔ 1 + ε * B⁻¹ j i ≠ 0 := by
  have hBdet : B.det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det B).mp hB)
  rw [isUnit_iff_isUnit_det, det_add_smul_single_one hB, isUnit_iff_ne_zero,
    mul_ne_zero_iff]
  exact and_iff_right hBdet

/-- The last pivot of the LU factorization without pivoting of the entrywise perturbed matrix
`A + ε • Matrix.single i j 1` (or `0` when a unique LU factorization does not exist). -/
noncomputable def perturbedLastPivot {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (ε : ℝ) (i j : Fin (m + 1)) : ℝ :=
  (luLastPivot (A + ε • Matrix.single i j (1 : ℝ)))

theorem perturbedLastPivot_def {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (ε : ℝ) (i j : Fin (m + 1)) :
    perturbedLastPivot A ε i j = (luLastPivot (A + ε • Matrix.single i j (1 : ℝ))) :=
  rfl

@[simp, grind =] theorem perturbedLastPivot_zero {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (i j : Fin (m + 1)) :
    perturbedLastPivot A 0 i j = luLastPivot A := by
  simp [perturbedLastPivot_def]

private theorem submatrix_castSucc_add_smul_single_last_right {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (ε : ℝ) (i : Fin (m + 1)) :
    (M + ε • Matrix.single i (Fin.last m) (1 : ℝ)).submatrix Fin.castSucc Fin.castSucc =
      M.submatrix Fin.castSucc Fin.castSucc := by
  ext a b
  have hb : Fin.last m ≠ b.castSucc := (Fin.castSucc_lt_last b).ne'
  simp [hb]

private theorem submatrix_castSucc_add_smul_single_last_left {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (ε : ℝ) (j : Fin (m + 1)) :
    (M + ε • Matrix.single (Fin.last m) j (1 : ℝ)).submatrix Fin.castSucc Fin.castSucc =
      M.submatrix Fin.castSucc Fin.castSucc := by
  ext a b
  have ha : Fin.last m ≠ a.castSucc := (Fin.castSucc_lt_last a).ne'
  simp [ha]

private theorem submatrix_castSucc_add_smul_single_castSucc {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (ε : ℝ) (i j : Fin m) :
    (M + ε • Matrix.single i.castSucc j.castSucc (1 : ℝ)).submatrix Fin.castSucc Fin.castSucc =
      M.submatrix Fin.castSucc Fin.castSucc + ε • Matrix.single i j (1 : ℝ) := by
  ext a b
  simp [Matrix.single_apply, Fin.castSucc_inj]

/-- Perturbing any entry in the last column leaves all strict leading principal submatrices
unchanged and therefore preserves `HasUniqueLU` for every `ε : ℝ`. -/
theorem hasUniqueLU_add_smul_single_last_right_iff {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (ε : ℝ) (i : Fin (m + 1)) :
    (HasUniqueLU (M + ε • Matrix.single i (Fin.last m) (1 : ℝ))) ↔ HasUniqueLU M := by
  rw [hasUniqueLU_succ_iff, hasUniqueLU_succ_iff,
    submatrix_castSucc_add_smul_single_last_right]

/-- Perturbing any entry in the last row leaves all strict leading principal submatrices unchanged
and therefore preserves `HasUniqueLU` for every `ε : ℝ`. -/
theorem hasUniqueLU_add_smul_single_last_left_iff {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (ε : ℝ) (j : Fin (m + 1)) :
    (HasUniqueLU (M + ε • Matrix.single (Fin.last m) j (1 : ℝ))) ↔ HasUniqueLU M := by
  rw [hasUniqueLU_succ_iff, hasUniqueLU_succ_iff,
    submatrix_castSucc_add_smul_single_last_left]

/-- Every bordered matrix `borderLower L₀ ℓ * borderUpper U₀ u p` with unit-lower-triangular `L₀`
and invertible upper-triangular `U₀` retains a unique LU factorization under any perturbation in
its last column. -/
theorem hasUniqueLU_add_smul_single_last_right {m : ℕ} {L₀ : Matrix (Fin m) (Fin m) ℝ}
    (hL₀ : L₀.IsUnitLowerTriangular) (ℓ : Fin m → ℝ) {U₀ : Matrix (Fin m) (Fin m) ℝ}
    (hU₀ : U₀.IsUpperTriangular) (hU₀_unit : IsUnit U₀) (u : Fin m → ℝ) (p ε : ℝ)
    (i : Fin (m + 1)) :
    HasUniqueLU (borderLower L₀ ℓ * borderUpper U₀ u p +
      ε • Matrix.single i (Fin.last m) (1 : ℝ)) := by
  rw [hasUniqueLU_add_smul_single_last_right_iff, hasUniqueLU_iff_exists_isGENPLU]
  exact ⟨_, _, isGENPLU_borderLower_mul_borderUpper hL₀ ℓ hU₀ hU₀_unit u p⟩

/-- Every bordered matrix `borderLower L₀ ℓ * borderUpper U₀ u p` with unit-lower-triangular `L₀`
and invertible upper-triangular `U₀` retains a unique LU factorization under any perturbation in
its last row. -/
theorem hasUniqueLU_add_smul_single_last_left {m : ℕ} {L₀ : Matrix (Fin m) (Fin m) ℝ}
    (hL₀ : L₀.IsUnitLowerTriangular) (ℓ : Fin m → ℝ) {U₀ : Matrix (Fin m) (Fin m) ℝ}
    (hU₀ : U₀.IsUpperTriangular) (hU₀_unit : IsUnit U₀) (u : Fin m → ℝ) (p ε : ℝ)
    (j : Fin (m + 1)) :
    HasUniqueLU (borderLower L₀ ℓ * borderUpper U₀ u p +
      ε • Matrix.single (Fin.last m) j (1 : ℝ)) := by
  rw [hasUniqueLU_add_smul_single_last_left_iff, hasUniqueLU_iff_exists_isGENPLU]
  exact ⟨_, _, isGENPLU_borderLower_mul_borderUpper hL₀ ℓ hU₀ hU₀_unit u p⟩

/-- Every bordered matrix `borderLower L₀ ℓ * borderUpper U₀ u p` with unit-lower-triangular `L₀`
and invertible upper-triangular `U₀` retains a unique LU factorization under any perturbation to
its bottom-right corner entry. -/
theorem hasUniqueLU_add_smul_single_last_last {m : ℕ} {L₀ : Matrix (Fin m) (Fin m) ℝ}
    (hL₀ : L₀.IsUnitLowerTriangular) (ℓ : Fin m → ℝ) {U₀ : Matrix (Fin m) (Fin m) ℝ}
    (hU₀ : U₀.IsUpperTriangular) (hU₀_unit : IsUnit U₀) (u : Fin m → ℝ) (p ε : ℝ) :
    HasUniqueLU (borderLower L₀ ℓ * borderUpper U₀ u p +
      ε • Matrix.single (Fin.last m) (Fin.last m) (1 : ℝ)) :=
  hasUniqueLU_add_smul_single_last_right hL₀ ℓ hU₀ hU₀_unit u p ε (Fin.last m)

/-- Exact characterization of `HasUniqueLU` for `borderLower L₀ ℓ * borderUpper U₀ u p +
ε • Matrix.single i j 1` across all coordinates `(i, j)`. -/
theorem hasUniqueLU_add_smul_single_iff {m : ℕ} {L₀ : Matrix (Fin m) (Fin m) ℝ}
    (hL₀ : L₀.IsUnitLowerTriangular) (ℓ : Fin m → ℝ) {U₀ : Matrix (Fin m) (Fin m) ℝ}
    (hU₀ : U₀.IsUpperTriangular) (hU₀_unit : IsUnit U₀) (u : Fin m → ℝ) (p ε : ℝ)
    (i j : Fin (m + 1)) :
    (HasUniqueLU (borderLower L₀ ℓ * borderUpper U₀ u p + ε • Matrix.single i j (1 : ℝ))) ↔
      ∀ (i₀ j₀ : Fin m), i = i₀.castSucc → j = j₀.castSucc →
        (HasUniqueLU (L₀ * U₀ + ε • Matrix.single i₀ j₀ (1 : ℝ))) ∧
          1 + ε * (L₀ * U₀)⁻¹ j₀ i₀ ≠ 0 := by
  have hLU_unit : IsUnit (L₀ * U₀) := hL₀.isUnit.mul hU₀_unit
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · refine ⟨fun _ i₀ _ hi _ ↦ False.elim ((Fin.castSucc_lt_last i₀).ne' hi),
      fun _ ↦ hasUniqueLU_add_smul_single_last_last hL₀ ℓ hU₀ hU₀_unit u p ε⟩
  · refine ⟨fun _ i₀ _ hi _ ↦ False.elim ((Fin.castSucc_lt_last i₀).ne' hi),
      fun _ ↦ hasUniqueLU_add_smul_single_last_left hL₀ ℓ hU₀ hU₀_unit u p ε j'.castSucc⟩
  · refine ⟨fun _ _ j₀ _ hj ↦ False.elim ((Fin.castSucc_lt_last j₀).ne' hj),
      fun _ ↦ hasUniqueLU_add_smul_single_last_right hL₀ ℓ hU₀ hU₀_unit u p ε i'.castSucc⟩
  · rw [hasUniqueLU_succ_iff, submatrix_castSucc_add_smul_single_castSucc,
      borderLower_mul_borderUpper_submatrix_castSucc,
      isUnit_add_smul_single_one_iff hLU_unit]
    constructor
    · rintro ⟨huniq, hne⟩ i₀ j₀ hi hj
      obtain rfl := Fin.castSucc_inj.mp hi
      obtain rfl := Fin.castSucc_inj.mp hj
      exact ⟨huniq, hne⟩
    · intro hall
      exact hall i' j' rfl rfl

/-- If `borderLower L₀ ℓ * borderUpper U₀ u p + ε • Matrix.single i.castSucc j.castSucc 1` has a
unique LU factorization, then the rank-one determinant factor `1 + ε * (L₀ * U₀)⁻¹ j i` is
automatically nonzero. -/
theorem one_add_mul_inv_ne_zero_of_hasUniqueLU_border {m : ℕ} {L₀ : Matrix (Fin m) (Fin m) ℝ}
    (hL₀ : L₀.IsUnitLowerTriangular) {ℓ : Fin m → ℝ} {U₀ : Matrix (Fin m) (Fin m) ℝ}
    (hU₀_unit : IsUnit U₀) {u : Fin m → ℝ} {p ε : ℝ} {i j : Fin m}
    (hLU : HasUniqueLU (borderLower L₀ ℓ * borderUpper U₀ u p +
      ε • Matrix.single i.castSucc j.castSucc (1 : ℝ))) :
    1 + ε * (L₀ * U₀)⁻¹ j i ≠ 0 := by
  have hunit := ((hasUniqueLU_succ_iff _).mp hLU).2
  rw [submatrix_castSucc_add_smul_single_castSucc,
    borderLower_mul_borderUpper_submatrix_castSucc] at hunit
  exact (isUnit_add_smul_single_one_iff (hL₀.isUnit.mul hU₀_unit) ε i j).mp hunit

/-- When perturbing column `m' = n - 2` (`(Fin.last m').castSucc`) in row `i₀.castSucc`, all
leading principal minors of orders `1, …, m'` are unaffected, so a unique LU factorization exists
if and only if `1 + ε * (L₀ * U₀)⁻¹ (Fin.last m') i₀ ≠ 0`. -/
theorem hasUniqueLU_add_smul_single_castSucc_lastPred_iff {m' : ℕ}
    {L₀ : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ} (hL₀ : L₀.IsUnitLowerTriangular)
    (ℓ : Fin (m' + 1) → ℝ) {U₀ : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ}
    (hU₀ : U₀.IsUpperTriangular) (hU₀_unit : IsUnit U₀)
    (u : Fin (m' + 1) → ℝ) (p ε : ℝ) (i₀ : Fin (m' + 1)) :
    HasUniqueLU (borderLower L₀ ℓ * borderUpper U₀ u p +
      ε • Matrix.single i₀.castSucc (Fin.last m').castSucc (1 : ℝ)) ↔
      1 + ε * (L₀ * U₀)⁻¹ (Fin.last m') i₀ ≠ 0 := by
  rw [hasUniqueLU_succ_iff, submatrix_castSucc_add_smul_single_castSucc,
    borderLower_mul_borderUpper_submatrix_castSucc,
    hasUniqueLU_add_smul_single_last_right_iff,
    isUnit_add_smul_single_one_iff (hL₀.isUnit.mul hU₀_unit)]
  have hbase : (HasUniqueLU (L₀ * U₀)) := by
    rw [hasUniqueLU_iff_exists_isGENPLU]
    exact ⟨L₀, U₀,
      (IsLUFactorization.isGENPLU_of_isUnit ⟨hL₀, hU₀, rfl⟩ (hL₀.isUnit.mul hU₀_unit))⟩
  exact and_iff_right hbase

end PerturbedLU

/-! ### 2. Entrywise perturbed last pivot of a bordered block-LU matrix -/

section BorderPerturbation

variable {m : ℕ}

/-- Perturbed last pivot of `A = borderLower L₀ ℓ * borderUpper U₀ u p` at an interior leading
block entry `(i.castSucc, j.castSucc)` whenever the perturbed matrix has a unique LU factorization.
-/
theorem perturbedLastPivot_border_castSucc_castSucc {L₀ : Matrix (Fin m) (Fin m) ℝ}
    (hL₀ : L₀.IsUnitLowerTriangular) (ℓ : Fin m → ℝ) {U₀ : Matrix (Fin m) (Fin m) ℝ}
    (hU₀_unit : IsUnit U₀) (u : Fin m → ℝ) {p : ℝ} (hp : p ≠ 0) (ε : ℝ) (i j : Fin m)
    (hLU : HasUniqueLU (borderLower L₀ ℓ * borderUpper U₀ u p +
      ε • Matrix.single i.castSucc j.castSucc (1 : ℝ))) :
    (perturbedLastPivot (borderLower L₀ ℓ * borderUpper U₀ u p)) ε i.castSucc j.castSucc =
      p + ε * ((U₀⁻¹ *ᵥ u) j * (ℓ ᵥ* L₀⁻¹) i) / (1 + ε * (L₀ * U₀)⁻¹ j i) := by
  let A := borderLower L₀ ℓ * borderUpper U₀ u p
  have hA_unit : IsUnit A :=
    (isUnit_borderLower_mul_borderUpper_iff hL₀ ℓ U₀ u p).mpr ⟨hU₀_unit, hp⟩
  have hLU_unit : IsUnit (L₀ * U₀) := hL₀.isUnit.mul hU₀_unit
  have hU₀_det : U₀.det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det U₀).mp hU₀_unit)
  have hdenom : 1 + ε * (L₀ * U₀)⁻¹ j i ≠ 0 :=
    one_add_mul_inv_ne_zero_of_hasUniqueLU_border hL₀ hU₀_unit hLU
  rw [perturbedLastPivot_def, hLU.luLastPivot_eq_det_div]
  have htop : (A + ε • Matrix.single i.castSucc j.castSucc (1 : ℝ)).det =
      U₀.det * (p * (1 + ε * A⁻¹ j.castSucc i.castSucc)) := by
    rw [det_add_smul_single_one hA_unit, det_borderLower_mul_borderUpper hL₀]
    ring
  have hbot : ((A + ε • Matrix.single i.castSucc j.castSucc (1 : ℝ)).submatrix
      Fin.castSucc Fin.castSucc).det = U₀.det * (1 + ε * (L₀ * U₀)⁻¹ j i) := by
    rw [submatrix_castSucc_add_smul_single_castSucc,
      borderLower_mul_borderUpper_submatrix_castSucc, det_add_smul_single_one hLU_unit,
      det_mul, hL₀.det_eq_one, one_mul]
  have hAinv : A⁻¹ j.castSucc i.castSucc =
      (L₀ * U₀)⁻¹ j i + p⁻¹ * (U₀⁻¹ *ᵥ u) j * (ℓ ᵥ* L₀⁻¹) i :=
    borderLower_mul_borderUpper_inv_castSucc_castSucc hL₀ ℓ hU₀_unit u hp j i
  rw [htop, hbot, mul_div_mul_left _ _ hU₀_det, hAinv, div_eq_iff hdenom]
  have hcancel :
      (p + ε * ((U₀⁻¹ *ᵥ u) j * (ℓ ᵥ* L₀⁻¹) i) / (1 + ε * (L₀ * U₀)⁻¹ j i)) *
        (1 + ε * (L₀ * U₀)⁻¹ j i) =
      p * (1 + ε * (L₀ * U₀)⁻¹ j i) + ε * ((U₀⁻¹ *ᵥ u) j * (ℓ ᵥ* L₀⁻¹) i) := by
    rw [add_mul, div_mul_cancel₀ _ hdenom]
  have hp_inv : p * p⁻¹ = 1 := mul_inv_cancel₀ hp
  rw [hcancel]
  linear_combination ε * ((U₀⁻¹ *ᵥ u) j * (ℓ ᵥ* L₀⁻¹) i) * hp_inv

private theorem perturbedLastPivot_border_of_submatrix_eq {L₀ : Matrix (Fin m) (Fin m) ℝ}
    (hL₀ : L₀.IsUnitLowerTriangular) (ℓ : Fin m → ℝ) {U₀ : Matrix (Fin m) (Fin m) ℝ}
    (hU₀_unit : IsUnit U₀) (u : Fin m → ℝ) {p : ℝ} (hp : p ≠ 0) (ε : ℝ) (i j : Fin (m + 1))
    (hLU : HasUniqueLU (borderLower L₀ ℓ * borderUpper U₀ u p +
      ε • Matrix.single i j (1 : ℝ)))
    (hsub : (borderLower L₀ ℓ * borderUpper U₀ u p +
      ε • Matrix.single i j (1 : ℝ)).submatrix Fin.castSucc Fin.castSucc =
      (borderLower L₀ ℓ * borderUpper U₀ u p).submatrix Fin.castSucc Fin.castSucc) :
    (perturbedLastPivot (borderLower L₀ ℓ * borderUpper U₀ u p)) ε i j =
      p * (1 + ε * (borderLower L₀ ℓ * borderUpper U₀ u p)⁻¹ j i) := by
  have hA_unit : IsUnit (borderLower L₀ ℓ * borderUpper U₀ u p) :=
    (isUnit_borderLower_mul_borderUpper_iff hL₀ ℓ U₀ u p).mpr ⟨hU₀_unit, hp⟩
  have hU₀_det : U₀.det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det U₀).mp hU₀_unit)
  rw [perturbedLastPivot_def, hLU.luLastPivot_eq_det_div,
    det_add_smul_single_one hA_unit, det_borderLower_mul_borderUpper hL₀, hsub,
    borderLower_mul_borderUpper_submatrix_castSucc, det_mul, hL₀.det_eq_one, one_mul,
    mul_assoc, mul_div_cancel_left₀ _ hU₀_det]

/-- Perturbed last pivot of `A = borderLower L₀ ℓ * borderUpper U₀ u p` in the last column above
the corner (`(i.castSucc, Fin.last m)`), valid unconditionally for all `ε : ℝ`. -/
theorem perturbedLastPivot_border_castSucc_last {L₀ : Matrix (Fin m) (Fin m) ℝ}
    (hL₀ : L₀.IsUnitLowerTriangular) (ℓ : Fin m → ℝ) {U₀ : Matrix (Fin m) (Fin m) ℝ}
    (hU₀ : U₀.IsUpperTriangular) (hU₀_unit : IsUnit U₀) (u : Fin m → ℝ) {p : ℝ} (hp : p ≠ 0)
    (ε : ℝ) (i : Fin m) :
    (perturbedLastPivot (borderLower L₀ ℓ * borderUpper U₀ u p)) ε i.castSucc (Fin.last m) =
      p - ε * (ℓ ᵥ* L₀⁻¹) i := by
  rw [perturbedLastPivot_border_of_submatrix_eq hL₀ ℓ hU₀_unit u hp ε i.castSucc (Fin.last m)
      (hasUniqueLU_add_smul_single_last_right hL₀ ℓ hU₀ hU₀_unit u p ε i.castSucc)
      (submatrix_castSucc_add_smul_single_last_right _ ε i.castSucc),
    borderLower_mul_borderUpper_inv_last_castSucc hL₀ ℓ hU₀_unit u hp i]
  linear_combination -ε * (ℓ ᵥ* L₀⁻¹) i * mul_inv_cancel₀ hp

/-- Perturbed last pivot of `A = borderLower L₀ ℓ * borderUpper U₀ u p` in the last row before the
corner (`(Fin.last m, j.castSucc)`), valid unconditionally for all `ε : ℝ`. -/
theorem perturbedLastPivot_border_last_castSucc {L₀ : Matrix (Fin m) (Fin m) ℝ}
    (hL₀ : L₀.IsUnitLowerTriangular) (ℓ : Fin m → ℝ) {U₀ : Matrix (Fin m) (Fin m) ℝ}
    (hU₀ : U₀.IsUpperTriangular) (hU₀_unit : IsUnit U₀) (u : Fin m → ℝ) {p : ℝ} (hp : p ≠ 0)
    (ε : ℝ) (j : Fin m) :
    (perturbedLastPivot (borderLower L₀ ℓ * borderUpper U₀ u p)) ε (Fin.last m) j.castSucc =
      p - ε * (U₀⁻¹ *ᵥ u) j := by
  rw [perturbedLastPivot_border_of_submatrix_eq hL₀ ℓ hU₀_unit u hp ε (Fin.last m) j.castSucc
      (hasUniqueLU_add_smul_single_last_left hL₀ ℓ hU₀ hU₀_unit u p ε j.castSucc)
      (submatrix_castSucc_add_smul_single_last_left _ ε j.castSucc),
    borderLower_mul_borderUpper_inv_castSucc_last hL₀ ℓ hU₀_unit u hp j]
  linear_combination -ε * (U₀⁻¹ *ᵥ u) j * mul_inv_cancel₀ hp

/-- Perturbed last pivot of `A = borderLower L₀ ℓ * borderUpper U₀ u p` at the bottom-right corner
`(Fin.last m, Fin.last m)`, valid unconditionally for all `ε : ℝ`. -/
theorem perturbedLastPivot_border_last_last {L₀ : Matrix (Fin m) (Fin m) ℝ}
    (hL₀ : L₀.IsUnitLowerTriangular) (ℓ : Fin m → ℝ) {U₀ : Matrix (Fin m) (Fin m) ℝ}
    (hU₀ : U₀.IsUpperTriangular) (hU₀_unit : IsUnit U₀) (u : Fin m → ℝ) {p : ℝ} (hp : p ≠ 0)
    (ε : ℝ) :
    (perturbedLastPivot (borderLower L₀ ℓ * borderUpper U₀ u p)) ε (Fin.last m) (Fin.last m) =
      p + ε := by
  rw [perturbedLastPivot_border_of_submatrix_eq hL₀ ℓ hU₀_unit u hp ε (Fin.last m) (Fin.last m)
      (hasUniqueLU_add_smul_single_last_last hL₀ ℓ hU₀ hU₀_unit u p ε)
      (submatrix_castSucc_add_smul_single_last_right _ ε (Fin.last m)),
    borderLower_mul_borderUpper_inv_last_last hL₀ ℓ hU₀_unit u hp]
  linear_combination ε * mul_inv_cancel₀ hp

end BorderPerturbation

/-! ### 3. Higham squared upper factor and exact dyadic perturbation formulas -/

section HighamPerturbation

variable {m : ℕ}

/-- The canonical leading `m × m` upper-triangular factor `(highamLower m)⁻¹ * A₀` recovered from an
`(m + 1) × (m + 1)` matrix `A`, equal to `U_hat` whenever `A = highamSqMatrix U_hat`. -/
noncomputable def highamUpperFactor (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (highamLower m)⁻¹ * A.submatrix Fin.castSucc Fin.castSucc

theorem highamUpperFactor_def (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    highamUpperFactor A = (highamLower m)⁻¹ * A.submatrix Fin.castSucc Fin.castSucc :=
  rfl

@[simp, grind =] theorem highamUpperFactor_highamSqMatrix (U_hat : Matrix (Fin m) (Fin m) ℝ) :
    (highamUpperFactor (highamSqMatrix U_hat)) = U_hat := by
  rw [highamUpperFactor_def, highamSqMatrix_submatrix_castSucc, ← Matrix.mul_assoc,
    (isUnitLowerTriangular_highamLower m).inv_mul, Matrix.one_mul]

/-- Every unpermuted Higham squared matrix `A` equals `highamSqMatrix (highamUpperFactor A)`. -/
theorem IsUnpermutedHighamSqMatrix.eq_highamSqMatrix_highamUpperFactor
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsUnpermutedHighamSqMatrix A) :
    A = highamSqMatrix (highamUpperFactor A) := by
  obtain ⟨U_hat, _, _, _, _, rfl⟩ := (isUnpermutedHighamSqMatrix_def A).mp hA
  rw [highamUpperFactor_highamSqMatrix]

/-- For an unpermuted Higham squared matrix `A`, `highamUpperFactor A` is upper triangular. -/
theorem IsUnpermutedHighamSqMatrix.isUpperTriangular_highamUpperFactor
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsUnpermutedHighamSqMatrix A) :
    (highamUpperFactor A).IsUpperTriangular := by
  obtain ⟨U_hat, hU, _, _, _, rfl⟩ := (isUnpermutedHighamSqMatrix_def A).mp hA
  simpa using hU

/-- For an unpermuted Higham squared matrix `A`, `highamUpperFactor A` is invertible. -/
theorem IsUnpermutedHighamSqMatrix.isUnit_highamUpperFactor
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsUnpermutedHighamSqMatrix A) :
    IsUnit (highamUpperFactor A) := by
  obtain ⟨U_hat, _, hunit, _, _, rfl⟩ := (isUnpermutedHighamSqMatrix_def A).mp hA
  simpa using hunit

/-- For an unpermuted Higham squared matrix `A`, `‖highamLower m * highamUpperFactor A‖ ≤ 1`. -/
theorem IsUnpermutedHighamSqMatrix.norm_highamLower_mul_highamUpperFactor_le_one
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsUnpermutedHighamSqMatrix A) :
    ‖highamLower m * highamUpperFactor A‖ ≤ 1 := by
  obtain ⟨U_hat, _, _, hLU, _, rfl⟩ := (isUnpermutedHighamSqMatrix_def A).mp hA
  simpa using hLU

/-- For an unpermuted Higham squared matrix `A`, `‖1ᵀ * highamUpperFactor A‖ ≤ 1`. -/
theorem IsUnpermutedHighamSqMatrix.norm_ones_vecMul_highamUpperFactor_le_one
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsUnpermutedHighamSqMatrix A) :
    ‖(fun _ : Fin m ↦ (1 : ℝ)) ᵥ* highamUpperFactor A‖ ≤ 1 := by
  obtain ⟨U_hat, _, _, _, h1U, rfl⟩ := (isUnpermutedHighamSqMatrix_def A).mp hA
  simpa using h1U

private theorem neg_ones_vecMul_highamLower_inv_apply (i : Fin m) :
    ((-1 : Fin m → ℝ) ᵥ* (highamLower m)⁻¹) i =
      -((2 : ℝ) ^ m * (2 : ℝ) ^ (-((i.val + 1 : ℕ) : ℤ))) := by
  have hneg : (-1 : Fin m → ℝ) = -(fun _ : Fin m ↦ (1 : ℝ)) := rfl
  rw [hneg, neg_vecMul, Pi.neg_apply, ones_vecMul_highamLower_inv_apply, neg_inj]
  have hexp : ((m - 1 - i.val : ℕ) : ℤ) = (m : ℤ) + (-((i.val + 1 : ℕ) : ℤ)) := by
    have := i.isLt
    omega
  rw [← zpow_natCast, hexp, zpow_add₀ two_ne_zero, zpow_natCast]

private theorem isUpperTriangular_inv_of_isUpperTriangular {U_hat : Matrix (Fin m) (Fin m) ℝ}
    (hU : U_hat.IsUpperTriangular) (hU_unit : IsUnit U_hat) :
    U_hat⁻¹.IsUpperTriangular := by
  let _ : Invertible U_hat := U_hat.invertibleOfIsUnitDet ((isUnit_iff_isUnit_det U_hat).mp hU_unit)
  exact blockTriangular_inv_of_blockTriangular hU

private theorem sum_filter_val_Ico_eq_sum_fin_sub {a b : ℕ} (hb : b ≤ m) (f : Fin m → ℝ) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ a ≤ k.val ∧ k.val < b), f k) =
      ∑ ℓ : Fin (b - a), f ⟨b - 1 - ℓ.val, by have := ℓ.isLt; omega⟩ := by
  symm
  refine Finset.sum_bij (fun (ℓ : Fin (b - a)) _ ↦
    (⟨b - 1 - ℓ.val, by have := ℓ.isLt; omega⟩ : Fin m)) ?_ ?_ ?_ ?_
  · intro ℓ _
    rw [Finset.mem_filter]
    dsimp only
    have := ℓ.isLt
    exact ⟨Finset.mem_univ _, by omega, by omega⟩
  · intro x _ y _ hxy
    have hval : b - 1 - x.val = b - 1 - y.val := congrArg Fin.val hxy
    ext
    have := x.isLt
    have := y.isLt
    omega
  · intro k hk
    obtain ⟨hak, hkb⟩ := (Finset.mem_filter.mp hk).2
    refine ⟨⟨b - 1 - k.val, by omega⟩, Finset.mem_univ _, ?_⟩
    ext
    dsimp only
    omega
  · intro _ _
    rfl

private theorem sum_filter_ge_eq_sum_fin_sub (j : Fin m) (f : Fin m → ℝ) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ j ≤ k), f k) =
      ∑ ℓ : Fin (m - j.val), f ⟨m - 1 - ℓ.val, by have := j.isLt; omega⟩ := by
  have hfilt : Finset.univ.filter (fun k : Fin m ↦ j ≤ k) =
      Finset.univ.filter (fun k : Fin m ↦ j.val ≤ k.val ∧ k.val < m) := by
    ext k; simp
  rw [hfilt, sum_filter_val_Ico_eq_sum_fin_sub le_rfl]

private theorem sum_filter_gt_eq_sum_fin_sub (i : Fin m) (f : Fin m → ℝ) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i < k), f k) =
      ∑ ℓ : Fin (m - 1 - i.val), f ⟨m - 1 - ℓ.val, by have := i.isLt; omega⟩ := by
  have hfilt : Finset.univ.filter (fun k : Fin m ↦ i < k) =
      Finset.univ.filter (fun k : Fin m ↦ i.val + 1 ≤ k.val ∧ k.val < m) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
  have hsub : m - (i.val + 1) = m - 1 - i.val := by omega
  rw [hfilt, sum_filter_val_Ico_eq_sum_fin_sub le_rfl]
  exact Fintype.sum_equiv (finCongr hsub) _ _ fun _ ↦ rfl

private theorem sum_filter_Ico_eq_sum_fin_sub (i j : Fin m) (f : Fin m → ℝ) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ j ≤ k ∧ k < i), f k) =
      ∑ ℓ : Fin (i.val - j.val),
        f ⟨i.val - 1 - ℓ.val, by have := i.isLt; have := ℓ.isLt; omega⟩ := by
  have hfilt : Finset.univ.filter (fun k : Fin m ↦ j ≤ k ∧ k < i) =
      Finset.univ.filter (fun k : Fin m ↦ j.val ≤ k.val ∧ k.val < i.val) := by
    ext k; simp
  rw [hfilt, sum_filter_val_Ico_eq_sum_fin_sub i.isLt.le]

private theorem inv_mulVec_highamUpperCol_apply {U_hat : Matrix (Fin m) (Fin m) ℝ}
    (hU : U_hat.IsUpperTriangular) (hU_unit : IsUnit U_hat) (j : Fin m) :
    (U_hat⁻¹ *ᵥ highamUpperCol m) j =
      (2 : ℝ) ^ m * ∑ ℓ : Fin (m - j.val),
        (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
          U_hat⁻¹ j ⟨m - 1 - ℓ.val, by have := j.isLt; omega⟩ := by
  have hUinv := isUpperTriangular_inv_of_isUpperTriangular hU hU_unit
  simp only [mulVec, dotProduct, highamUpperCol_apply]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun k : Fin m ↦ j ≤ k)]
  have hlt : (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ ¬j ≤ k),
      U_hat⁻¹ j k * (2 : ℝ) ^ k.val) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [hUinv (not_le.mp (Finset.mem_filter.mp hk).2), zero_mul]
  rw [hlt, add_zero, sum_filter_ge_eq_sum_fin_sub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hexp : ((m - 1 - ℓ.val : ℕ) : ℤ) = (m : ℤ) + (-((ℓ.val + 1 : ℕ) : ℤ)) := by
    have := ℓ.isLt
    omega
  have hpow : (2 : ℝ) ^ (m - 1 - ℓ.val) =
      (2 : ℝ) ^ m * (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) := by
    rw [← zpow_natCast, hexp, zpow_add₀ two_ne_zero, zpow_natCast]
  rw [hpow]
  ring

private theorem highamLower_mul_inv_apply_eq (U_hat : Matrix (Fin m) (Fin m) ℝ) (j i : Fin m) :
    (highamLower m * U_hat)⁻¹ j i =
      U_hat⁻¹ j i +
        (2 : ℝ) ^ m * (2 : ℝ) ^ (-((i.val + 1 : ℕ) : ℤ)) *
          ∑ ℓ : Fin (m - 1 - i.val),
            (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
              U_hat⁻¹ j ⟨m - 1 - ℓ.val, by have := i.isLt; omega⟩ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_apply]
  simp only [highamLower_inv_apply]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun k : Fin m ↦ i ≤ k)]
  have hlt : (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ ¬i ≤ k),
      U_hat⁻¹ j k * highamPhi ((k.val : ℤ) - (i.val : ℤ))) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hki : k.val < i.val := Fin.lt_def.mp (not_le.mp (Finset.mem_filter.mp hk).2)
    rw [highamPhi_of_lt_zero (by omega), mul_zero]
  rw [hlt, add_zero,
    ← Finset.sum_filter_add_sum_filter_not
      (s := Finset.univ.filter (fun k : Fin m ↦ i ≤ k)) (p := fun k : Fin m ↦ k = i)]
  have heq : (∑ k ∈ (Finset.univ.filter (fun k : Fin m ↦ i ≤ k)).filter (fun k : Fin m ↦ k = i),
      U_hat⁻¹ j k * highamPhi ((k.val : ℤ) - (i.val : ℤ))) = U_hat⁻¹ j i := by
    rw [Finset.sum_eq_single i]
    · rw [sub_self, highamPhi_zero, mul_one]
    · intro k hk hki
      exact False.elim (hki (Finset.mem_filter.mp hk).2)
    · intro hi
      exact False.elim (hi (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩, rfl⟩))
  have hfilt : (Finset.univ.filter (fun k : Fin m ↦ i ≤ k)).filter (fun k : Fin m ↦ ¬k = i) =
      Finset.univ.filter (fun k : Fin m ↦ i < k) := by
    ext k
    simp [lt_iff_le_and_ne, eq_comm]
  rw [heq, hfilt, sum_filter_gt_eq_sum_fin_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hpos : (0 : ℤ) < ((m - 1 - ℓ.val : ℕ) : ℤ) - (i.val : ℤ) := by
    have := ℓ.isLt
    omega
  have hexp : ((m - 1 - ℓ.val : ℕ) : ℤ) - (i.val : ℤ) - 1 =
      (m : ℤ) + (-((i.val + 1 : ℕ) : ℤ)) + (-((ℓ.val + 1 : ℕ) : ℤ)) := by
    have := ℓ.isLt
    omega
  rw [highamPhi_of_pos hpos, hexp, zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_natCast]
  ring

private theorem highamLower_mul_inv_apply_of_lt {U_hat : Matrix (Fin m) (Fin m) ℝ}
    (hU : U_hat.IsUpperTriangular) (hU_unit : IsUnit U_hat) {i j : Fin m} (hij : i < j) :
    (highamLower m * U_hat)⁻¹ j i =
      (2 : ℝ) ^ m * (2 : ℝ) ^ (-((i.val + 1 : ℕ) : ℤ)) *
        ∑ ℓ : Fin (m - j.val),
          (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
            U_hat⁻¹ j ⟨m - 1 - ℓ.val, by have := j.isLt; omega⟩ := by
  have hUinv := isUpperTriangular_inv_of_isUpperTriangular hU hU_unit
  rw [Matrix.mul_inv_rev, Matrix.mul_apply]
  simp only [highamLower_inv_apply]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun k : Fin m ↦ j ≤ k)]
  have hlt : (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ ¬j ≤ k),
      U_hat⁻¹ j k * highamPhi ((k.val : ℤ) - (i.val : ℤ))) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [hUinv (not_le.mp (Finset.mem_filter.mp hk).2), zero_mul]
  rw [hlt, add_zero, sum_filter_ge_eq_sum_fin_sub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hij_val : i.val < j.val := hij
  have hpos : (0 : ℤ) < ((m - 1 - ℓ.val : ℕ) : ℤ) - (i.val : ℤ) := by
    have := ℓ.isLt
    omega
  have hexp : ((m - 1 - ℓ.val : ℕ) : ℤ) - (i.val : ℤ) - 1 =
      (m : ℤ) + (-((i.val + 1 : ℕ) : ℤ)) + (-((ℓ.val + 1 : ℕ) : ℤ)) := by
    have := ℓ.isLt
    omega
  rw [highamPhi_of_pos hpos, hexp, zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_natCast]
  ring

private theorem inv_mulVec_highamUpperCol_of_le {U_hat : Matrix (Fin m) (Fin m) ℝ}
    (hU : U_hat.IsUpperTriangular) (hU_unit : IsUnit U_hat) {i j : Fin m} (hji : j ≤ i) :
    (2 : ℝ) ^ (-((i.val + 1 : ℕ) : ℤ)) * (U_hat⁻¹ *ᵥ highamUpperCol m) j =
      (1 / 2 : ℝ) * (∑ ℓ : Fin (i.val - j.val),
          (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
            U_hat⁻¹ j ⟨i.val - 1 - ℓ.val, by have := i.isLt; have := ℓ.isLt; omega⟩) +
        (1 / 2 : ℝ) * U_hat⁻¹ j i +
        (2 : ℝ) ^ m * (2 : ℝ) ^ (-((i.val + 1 : ℕ) : ℤ)) *
          ∑ ℓ : Fin (m - 1 - i.val),
            (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
              U_hat⁻¹ j ⟨m - 1 - ℓ.val, by have := i.isLt; omega⟩ := by
  have hUinv := isUpperTriangular_inv_of_isUpperTriangular hU hU_unit
  simp only [mulVec, dotProduct, highamUpperCol_apply]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun k : Fin m ↦ j ≤ k)]
  have hlt_j : (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ ¬j ≤ k),
      U_hat⁻¹ j k * (2 : ℝ) ^ k.val) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [hUinv (not_le.mp (Finset.mem_filter.mp hk).2), zero_mul]
  rw [hlt_j, add_zero,
    ← Finset.sum_filter_add_sum_filter_not
      (s := Finset.univ.filter (fun k : Fin m ↦ j ≤ k)) (p := fun k : Fin m ↦ k < i)]
  have hIco : (Finset.univ.filter (fun k : Fin m ↦ j ≤ k)).filter (fun k : Fin m ↦ k < i) =
      Finset.univ.filter (fun k : Fin m ↦ j ≤ k ∧ k < i) := Finset.filter_filter _ _ _
  have hge_i : (Finset.univ.filter (fun k : Fin m ↦ j ≤ k)).filter (fun k : Fin m ↦ ¬k < i) =
      Finset.univ.filter (fun k : Fin m ↦ i ≤ k) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact ⟨fun h ↦ h.2, fun hik ↦ ⟨le_trans hji hik, hik⟩⟩
  rw [hIco, hge_i,
    ← Finset.sum_filter_add_sum_filter_not
      (s := Finset.univ.filter (fun k : Fin m ↦ i ≤ k)) (p := fun k : Fin m ↦ k = i)]
  have heq_i : (∑ k ∈ (Finset.univ.filter (fun k : Fin m ↦ i ≤ k)).filter (fun k : Fin m ↦ k = i),
      U_hat⁻¹ j k * (2 : ℝ) ^ k.val) = U_hat⁻¹ j i * (2 : ℝ) ^ i.val := by
    rw [Finset.sum_eq_single i]
    · intro k hk hki
      exact False.elim (hki (Finset.mem_filter.mp hk).2)
    · intro hi
      exact False.elim (hi (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩, rfl⟩))
  have hgt_i : (Finset.univ.filter (fun k : Fin m ↦ i ≤ k)).filter (fun k : Fin m ↦ ¬k = i) =
      Finset.univ.filter (fun k : Fin m ↦ i < k) := by
    ext k
    simp [lt_iff_le_and_ne, eq_comm]
  rw [heq_i, hgt_i, sum_filter_Ico_eq_sum_fin_sub, sum_filter_gt_eq_sum_fin_sub,
    ← add_assoc, mul_add, mul_add]
  congr 1
  · congr 1
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      dsimp only
      have hexp : (-((i.val + 1 : ℕ) : ℤ)) + ((i.val - 1 - ℓ.val : ℕ) : ℤ) =
          (-1 : ℤ) + (-((ℓ.val + 1 : ℕ) : ℤ)) := by
        have := ℓ.isLt
        omega
      have hpow : (2 : ℝ) ^ (-((i.val + 1 : ℕ) : ℤ)) * (2 : ℝ) ^ (i.val - 1 - ℓ.val) =
          (1 / 2 : ℝ) * (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) := by
        rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, hexp, zpow_add₀ two_ne_zero]
        norm_num
      linear_combination U_hat⁻¹ j ⟨i.val - 1 - ℓ.val, by have := i.isLt; have := ℓ.isLt; omega⟩ *
        hpow
    · have hexp : (-((i.val + 1 : ℕ) : ℤ)) + (i.val : ℤ) = -1 := by omega
      have hpow : (2 : ℝ) ^ (-((i.val + 1 : ℕ) : ℤ)) * (2 : ℝ) ^ i.val = (1 / 2 : ℝ) := by
        rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, hexp]
        norm_num
      linear_combination U_hat⁻¹ j i * hpow
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    dsimp only
    have hexp : (-((i.val + 1 : ℕ) : ℤ)) + ((m - 1 - ℓ.val : ℕ) : ℤ) =
        (m : ℤ) + (-((i.val + 1 : ℕ) : ℤ)) + (-((ℓ.val + 1 : ℕ) : ℤ)) := by
      have := ℓ.isLt
      omega
    have hpow : (2 : ℝ) ^ (-((i.val + 1 : ℕ) : ℤ)) * (2 : ℝ) ^ (m - 1 - ℓ.val) =
        (2 : ℝ) ^ m * (2 : ℝ) ^ (-((i.val + 1 : ℕ) : ℤ)) *
          (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) := by
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, hexp, zpow_add₀ two_ne_zero,
        zpow_add₀ two_ne_zero, zpow_natCast]
    linear_combination U_hat⁻¹ j ⟨m - 1 - ℓ.val, by have := i.isLt; omega⟩ * hpow

/-- Nonvanishing of the Higham squared perturbation denominator in the strict upper regime `i < j`
whenever `(HasUniqueLU (highamSqMatrix U_hat + ε • Matrix.single i.castSucc j.castSucc 1))`. -/
theorem highamDenom_ne_zero_of_lt {U_hat : Matrix (Fin m) (Fin m) ℝ}
    (hU : U_hat.IsUpperTriangular) (hU_unit : IsUnit U_hat) {ε : ℝ} {i j : Fin m} (hij : i < j)
    (hLU : HasUniqueLU (highamSqMatrix U_hat +
      ε • Matrix.single i.castSucc j.castSucc (1 : ℝ))) :
    (2 : ℝ) ^ (-(m : ℤ)) +
      ε * (2 : ℝ) ^ (-((i.val + 1 : ℕ) : ℤ)) *
        (∑ ℓ : Fin (m - j.val),
          (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
            U_hat⁻¹ j ⟨m - 1 - ℓ.val, by have := j.isLt; omega⟩) ≠ 0 := by
  rw [highamSqMatrix_def] at hLU
  have hne := one_add_mul_inv_ne_zero_of_hasUniqueLU_border
    (isUnitLowerTriangular_highamLower m) hU_unit hLU
  rw [highamLower_mul_inv_apply_of_lt hU hU_unit hij] at hne
  have h2m : (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ m = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
  have hfac :
      (2 : ℝ) ^ (-(m : ℤ)) +
        ε * (2 : ℝ) ^ (-((i.val + 1 : ℕ) : ℤ)) *
          (∑ ℓ : Fin (m - j.val),
            (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
              U_hat⁻¹ j ⟨m - 1 - ℓ.val, by have := j.isLt; omega⟩) =
      (2 : ℝ) ^ (-(m : ℤ)) *
        (1 + ε * ((2 : ℝ) ^ m * (2 : ℝ) ^ (-((i.val + 1 : ℕ) : ℤ)) *
          ∑ ℓ : Fin (m - j.val),
            (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
              U_hat⁻¹ j ⟨m - 1 - ℓ.val, by have := j.isLt; omega⟩)) := by
    linear_combination -ε * (2 : ℝ) ^ (-((i.val + 1 : ℕ) : ℤ)) *
      (∑ ℓ : Fin (m - j.val),
        (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
          U_hat⁻¹ j ⟨m - 1 - ℓ.val, by have := j.isLt; omega⟩) * h2m
  rw [hfac]
  exact mul_ne_zero (zpow_ne_zero _ two_ne_zero) hne

/-- Nonvanishing of the Higham squared perturbation denominator in the lower/diagonal regime `j ≤ i`
whenever `(HasUniqueLU (highamSqMatrix U_hat + ε • Matrix.single i.castSucc j.castSucc 1))`. -/
theorem highamDenom_ne_zero_of_le {U_hat : Matrix (Fin m) (Fin m) ℝ}
    (hU_unit : IsUnit U_hat) {ε : ℝ} {i j : Fin m}
    (hLU : HasUniqueLU (highamSqMatrix U_hat +
      ε • Matrix.single i.castSucc j.castSucc (1 : ℝ))) :
    (2 : ℝ) ^ (-(m : ℤ)) +
      ε * ((2 : ℝ) ^ (-(m : ℤ)) * U_hat⁻¹ j i +
        (2 : ℝ) ^ (-((i.val + 1 : ℕ) : ℤ)) *
          ∑ ℓ : Fin (m - 1 - i.val),
            (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
              U_hat⁻¹ j ⟨m - 1 - ℓ.val, by have := i.isLt; omega⟩) ≠ 0 := by
  rw [highamSqMatrix_def] at hLU
  have hne := one_add_mul_inv_ne_zero_of_hasUniqueLU_border
    (isUnitLowerTriangular_highamLower m) hU_unit hLU
  rw [highamLower_mul_inv_apply_eq U_hat j i] at hne
  have h2m : (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ m = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
  have hfac :
      (2 : ℝ) ^ (-(m : ℤ)) +
        ε * ((2 : ℝ) ^ (-(m : ℤ)) * U_hat⁻¹ j i +
          (2 : ℝ) ^ (-((i.val + 1 : ℕ) : ℤ)) *
            ∑ ℓ : Fin (m - 1 - i.val),
              (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
                U_hat⁻¹ j ⟨m - 1 - ℓ.val, by have := i.isLt; omega⟩) =
      (2 : ℝ) ^ (-(m : ℤ)) *
        (1 + ε * (U_hat⁻¹ j i +
          (2 : ℝ) ^ m * (2 : ℝ) ^ (-((i.val + 1 : ℕ) : ℤ)) *
            ∑ ℓ : Fin (m - 1 - i.val),
              (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
                U_hat⁻¹ j ⟨m - 1 - ℓ.val, by have := i.isLt; omega⟩)) := by
    linear_combination -ε * (2 : ℝ) ^ (-((i.val + 1 : ℕ) : ℤ)) *
      (∑ ℓ : Fin (m - 1 - i.val),
        (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
          U_hat⁻¹ j ⟨m - 1 - ℓ.val, by have := i.isLt; omega⟩) * h2m
  rw [hfac]
  exact mul_ne_zero (zpow_ne_zero _ two_ne_zero) hne

/-- Perturbed last pivot of `highamSqMatrix U_hat` in the strict upper leading-block regime
`i < j` (`i, j : Fin m`), whenever the perturbed matrix has a unique LU factorization. -/
theorem perturbedLastPivot_highamSqMatrix_of_lt {U_hat : Matrix (Fin m) (Fin m) ℝ}
    (hU : U_hat.IsUpperTriangular) (hU_unit : IsUnit U_hat) (ε : ℝ) {i j : Fin m} (hij : i < j)
    (hLU : HasUniqueLU (highamSqMatrix U_hat +
      ε • Matrix.single i.castSucc j.castSucc (1 : ℝ))) :
    (perturbedLastPivot (highamSqMatrix U_hat)) ε i.castSucc j.castSucc =
      1 / ((2 : ℝ) ^ (-(m : ℤ)) +
        ε * (2 : ℝ) ^ (-((i.val + 1 : ℕ) : ℤ)) *
          ∑ ℓ : Fin (m - j.val),
            (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
              U_hat⁻¹ j ⟨m - 1 - ℓ.val, by have := j.isLt; omega⟩) := by
  have hdenom2 := highamDenom_ne_zero_of_lt hU hU_unit hij hLU
  rw [highamSqMatrix_def] at hLU ⊢
  have hdenom1 := one_add_mul_inv_ne_zero_of_hasUniqueLU_border
    (isUnitLowerTriangular_highamLower m) hU_unit hLU
  rw [perturbedLastPivot_border_castSucc_castSucc (isUnitLowerTriangular_highamLower m) (-1)
      hU_unit (highamUpperCol m) (pow_ne_zero m two_ne_zero) ε i j hLU,
    inv_mulVec_highamUpperCol_apply hU hU_unit j, neg_ones_vecMul_highamLower_inv_apply i,
    highamLower_mul_inv_apply_of_lt hU hU_unit hij]
  rw [highamLower_mul_inv_apply_of_lt hU hU_unit hij] at hdenom1
  set S : ℝ := ∑ ℓ : Fin (m - j.val),
    (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) * U_hat⁻¹ j ⟨m - 1 - ℓ.val, by have := j.isLt; omega⟩
  have hPQ : (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero]
  set P : ℝ := (2 : ℝ) ^ m
  set Q : ℝ := (2 : ℝ) ^ (-(m : ℤ))
  rw [add_div' _ _ _ hdenom1, div_eq_div_iff hdenom1 hdenom2]
  linear_combination hPQ

/-- Perturbed last pivot of `highamSqMatrix U_hat` in the lower/diagonal leading-block regime
`j ≤ i` (`i, j : Fin m`), whenever the perturbed matrix has a unique LU factorization. -/
theorem perturbedLastPivot_highamSqMatrix_of_le {U_hat : Matrix (Fin m) (Fin m) ℝ}
    (hU : U_hat.IsUpperTriangular) (hU_unit : IsUnit U_hat) (ε : ℝ) {i j : Fin m} (hji : j ≤ i)
    (hLU : HasUniqueLU (highamSqMatrix U_hat +
      ε • Matrix.single i.castSucc j.castSucc (1 : ℝ))) :
    (perturbedLastPivot (highamSqMatrix U_hat)) ε i.castSucc j.castSucc =
      (1 + (1 / 2 : ℝ) * ε *
          (U_hat⁻¹ j i - ∑ ℓ : Fin (i.val - j.val),
            (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
              U_hat⁻¹ j ⟨i.val - 1 - ℓ.val, by have := i.isLt; have := ℓ.isLt; omega⟩)) /
        ((2 : ℝ) ^ (-(m : ℤ)) +
          ε * ((2 : ℝ) ^ (-(m : ℤ)) * U_hat⁻¹ j i +
            (2 : ℝ) ^ (-((i.val + 1 : ℕ) : ℤ)) *
              ∑ ℓ : Fin (m - 1 - i.val),
                (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
                  U_hat⁻¹ j ⟨m - 1 - ℓ.val, by have := i.isLt; omega⟩)) := by
  have hdenom2 := highamDenom_ne_zero_of_le hU_unit hLU
  rw [highamSqMatrix_def] at hLU ⊢
  have hdenom1 := one_add_mul_inv_ne_zero_of_hasUniqueLU_border
    (isUnitLowerTriangular_highamLower m) hU_unit hLU
  rw [perturbedLastPivot_border_castSucc_castSucc (isUnitLowerTriangular_highamLower m) (-1)
      hU_unit (highamUpperCol m) (pow_ne_zero m two_ne_zero) ε i j hLU,
    neg_ones_vecMul_highamLower_inv_apply i, highamLower_mul_inv_apply_eq U_hat j i]
  rw [highamLower_mul_inv_apply_eq U_hat j i] at hdenom1
  have hu := inv_mulVec_highamUpperCol_of_le hU hU_unit hji
  set S_top : ℝ := ∑ ℓ : Fin (i.val - j.val),
    (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
      U_hat⁻¹ j ⟨i.val - 1 - ℓ.val, by have := i.isLt; have := ℓ.isLt; omega⟩
  set S_bot : ℝ := ∑ ℓ : Fin (m - 1 - i.val),
    (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) * U_hat⁻¹ j ⟨m - 1 - ℓ.val, by have := i.isLt; omega⟩
  have hprod : (U_hat⁻¹ *ᵥ highamUpperCol m) j *
      -((2 : ℝ) ^ m * (2 : ℝ) ^ (-((i.val + 1 : ℕ) : ℤ))) =
      -(2 : ℝ) ^ m * ((1 / 2 : ℝ) * S_top + (1 / 2 : ℝ) * U_hat⁻¹ j i +
        (2 : ℝ) ^ m * (2 : ℝ) ^ (-((i.val + 1 : ℕ) : ℤ)) * S_bot) := by
    linear_combination -(2 : ℝ) ^ m * hu
  have hPQ : (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero]
  set P : ℝ := (2 : ℝ) ^ m
  set Q : ℝ := (2 : ℝ) ^ (-(m : ℤ))
  rw [hprod, add_div' _ _ _ hdenom1, div_eq_div_iff hdenom1 hdenom2]
  linear_combination
    (1 + (1 / 2 : ℝ) * ε * (U_hat⁻¹ j i - S_top)) * (1 + ε * U_hat⁻¹ j i) * hPQ

/-- Perturbed last pivot of `highamSqMatrix U_hat` in the last column above the corner
(`(i.castSucc, Fin.last m)`), valid unconditionally for all `ε : ℝ`. -/
theorem perturbedLastPivot_highamSqMatrix_castSucc_last {U_hat : Matrix (Fin m) (Fin m) ℝ}
    (hU : U_hat.IsUpperTriangular) (hU_unit : IsUnit U_hat) (ε : ℝ) (i : Fin m) :
    (perturbedLastPivot (highamSqMatrix U_hat)) ε i.castSucc (Fin.last m) =
      (2 : ℝ) ^ m * (1 + ε * (2 : ℝ) ^ (-((i.val + 1 : ℕ) : ℤ))) := by
  rw [highamSqMatrix_def,
    perturbedLastPivot_border_castSucc_last (isUnitLowerTriangular_highamLower m) (-1) hU hU_unit
      (highamUpperCol m) (pow_ne_zero m two_ne_zero) ε i,
    neg_ones_vecMul_highamLower_inv_apply i]
  ring

/-- Perturbed last pivot of `highamSqMatrix U_hat` in the last row before the corner
(`(Fin.last m, j.castSucc)`), valid unconditionally for all `ε : ℝ`. -/
theorem perturbedLastPivot_highamSqMatrix_last_castSucc {U_hat : Matrix (Fin m) (Fin m) ℝ}
    (hU : U_hat.IsUpperTriangular) (hU_unit : IsUnit U_hat) (ε : ℝ) (j : Fin m) :
    (perturbedLastPivot (highamSqMatrix U_hat)) ε (Fin.last m) j.castSucc =
      (2 : ℝ) ^ m * (1 - ε * ∑ ℓ : Fin (m - j.val),
        (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
          U_hat⁻¹ j ⟨m - 1 - ℓ.val, by have := j.isLt; omega⟩) := by
  rw [highamSqMatrix_def,
    perturbedLastPivot_border_last_castSucc (isUnitLowerTriangular_highamLower m) (-1) hU hU_unit
      (highamUpperCol m) (pow_ne_zero m two_ne_zero) ε j,
    inv_mulVec_highamUpperCol_apply hU hU_unit j]
  ring

/-- Perturbed last pivot of `highamSqMatrix U_hat` at the bottom-right corner
`(Fin.last m, Fin.last m)`, valid unconditionally for all `ε : ℝ`. -/
theorem perturbedLastPivot_highamSqMatrix_last_last {U_hat : Matrix (Fin m) (Fin m) ℝ}
    (hU : U_hat.IsUpperTriangular) (hU_unit : IsUnit U_hat) (ε : ℝ) :
    (perturbedLastPivot (highamSqMatrix U_hat)) ε (Fin.last m) (Fin.last m) =
      (2 : ℝ) ^ m + ε := by
  rw [highamSqMatrix_def]
  exact perturbedLastPivot_border_last_last (isUnitLowerTriangular_highamLower m) (-1) hU hU_unit
    (highamUpperCol m) (pow_ne_zero m two_ne_zero) ε

/-- Perturbed last pivot of an unpermuted Higham squared matrix `A` in the strict upper
leading-block regime `i < j` (`i, j : Fin m`), expressed directly via `(highamUpperFactor A)⁻¹`. -/
theorem IsUnpermutedHighamSqMatrix.perturbedLastPivot_of_lt
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsUnpermutedHighamSqMatrix A) (ε : ℝ)
    {i j : Fin m} (hij : i < j)
    (hLU : (HasUniqueLU (A + ε • Matrix.single i.castSucc j.castSucc (1 : ℝ)))) :
    perturbedLastPivot A ε i.castSucc j.castSucc =
      1 / ((2 : ℝ) ^ (-(m : ℤ)) +
        ε * (2 : ℝ) ^ (-((i.val + 1 : ℕ) : ℤ)) *
          ∑ ℓ : Fin (m - j.val),
            (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
              (highamUpperFactor A)⁻¹ j ⟨m - 1 - ℓ.val, by have := j.isLt; omega⟩) := by
  have hLU' : HasUniqueLU (highamSqMatrix (highamUpperFactor A) +
      ε • Matrix.single i.castSucc j.castSucc (1 : ℝ)) := by
    rwa [← hA.eq_highamSqMatrix_highamUpperFactor]
  conv_lhs => rw [hA.eq_highamSqMatrix_highamUpperFactor]
  exact perturbedLastPivot_highamSqMatrix_of_lt
    hA.isUpperTriangular_highamUpperFactor hA.isUnit_highamUpperFactor ε hij hLU'

/-- Perturbed last pivot of an unpermuted Higham squared matrix `A` in the lower/diagonal
leading-block regime `j ≤ i` (`i, j : Fin m`), expressed directly via `(highamUpperFactor A)⁻¹`. -/
theorem IsUnpermutedHighamSqMatrix.perturbedLastPivot_of_le
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsUnpermutedHighamSqMatrix A) (ε : ℝ)
    {i j : Fin m} (hji : j ≤ i)
    (hLU : (HasUniqueLU (A + ε • Matrix.single i.castSucc j.castSucc (1 : ℝ)))) :
    perturbedLastPivot A ε i.castSucc j.castSucc =
      (1 + (1 / 2 : ℝ) * ε *
          ((highamUpperFactor A)⁻¹ j i - ∑ ℓ : Fin (i.val - j.val),
            (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
              (highamUpperFactor A)⁻¹ j ⟨i.val - 1 - ℓ.val, by
                have := i.isLt; have := ℓ.isLt; omega⟩)) /
        ((2 : ℝ) ^ (-(m : ℤ)) +
          ε * ((2 : ℝ) ^ (-(m : ℤ)) * (highamUpperFactor A)⁻¹ j i +
            (2 : ℝ) ^ (-((i.val + 1 : ℕ) : ℤ)) *
              ∑ ℓ : Fin (m - 1 - i.val),
                (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
                  (highamUpperFactor A)⁻¹ j ⟨m - 1 - ℓ.val, by have := i.isLt; omega⟩)) := by
  have hLU' : HasUniqueLU (highamSqMatrix (highamUpperFactor A) +
      ε • Matrix.single i.castSucc j.castSucc (1 : ℝ)) := by
    rwa [← hA.eq_highamSqMatrix_highamUpperFactor]
  conv_lhs => rw [hA.eq_highamSqMatrix_highamUpperFactor]
  exact perturbedLastPivot_highamSqMatrix_of_le
    hA.isUpperTriangular_highamUpperFactor hA.isUnit_highamUpperFactor ε hji hLU'

/-- Perturbed last pivot of an unpermuted Higham squared matrix `A` in the last column above the
corner (`(i.castSucc, Fin.last m)`), valid unconditionally for all `ε : ℝ`. -/
theorem IsUnpermutedHighamSqMatrix.perturbedLastPivot_castSucc_last
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsUnpermutedHighamSqMatrix A) (ε : ℝ)
    (i : Fin m) :
    perturbedLastPivot A ε i.castSucc (Fin.last m) =
      (2 : ℝ) ^ m * (1 + ε * (2 : ℝ) ^ (-((i.val + 1 : ℕ) : ℤ))) := by
  rw [hA.eq_highamSqMatrix_highamUpperFactor]
  exact perturbedLastPivot_highamSqMatrix_castSucc_last
    hA.isUpperTriangular_highamUpperFactor hA.isUnit_highamUpperFactor ε i

/-- Perturbed last pivot of an unpermuted Higham squared matrix `A` in the last row before the
corner (`(Fin.last m, j.castSucc)`), valid unconditionally for all `ε : ℝ`. -/
theorem IsUnpermutedHighamSqMatrix.perturbedLastPivot_last_castSucc
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsUnpermutedHighamSqMatrix A) (ε : ℝ)
    (j : Fin m) :
    perturbedLastPivot A ε (Fin.last m) j.castSucc =
      (2 : ℝ) ^ m * (1 - ε * ∑ ℓ : Fin (m - j.val),
        (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
          (highamUpperFactor A)⁻¹ j ⟨m - 1 - ℓ.val, by have := j.isLt; omega⟩) := by
  conv_lhs => rw [hA.eq_highamSqMatrix_highamUpperFactor]
  exact perturbedLastPivot_highamSqMatrix_last_castSucc
    hA.isUpperTriangular_highamUpperFactor hA.isUnit_highamUpperFactor ε j

/-- Perturbed last pivot of an unpermuted Higham squared matrix `A` at the bottom-right corner
`(Fin.last m, Fin.last m)`, valid unconditionally for all `ε : ℝ`. -/
theorem IsUnpermutedHighamSqMatrix.perturbedLastPivot_last_last
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsUnpermutedHighamSqMatrix A) (ε : ℝ) :
    perturbedLastPivot A ε (Fin.last m) (Fin.last m) = (2 : ℝ) ^ m + ε := by
  rw [hA.eq_highamSqMatrix_highamUpperFactor]
  exact perturbedLastPivot_highamSqMatrix_last_last
    hA.isUpperTriangular_highamUpperFactor hA.isUnit_highamUpperFactor ε

end HighamPerturbation

/-! ### 4. Wilkinson matrix (`U_hat = I`) benchmark specializations -/

section WilkinsonPerturbation

variable {m : ℕ}

private theorem sum_dyadic_one_sub {b : ℕ} (hb : b ≤ m) {j : Fin m} (hjb : j.val < b) :
    (∑ ℓ : Fin (b - j.val),
      (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
        (1 : Matrix (Fin m) (Fin m) ℝ) j ⟨b - 1 - ℓ.val, by have := ℓ.isLt; omega⟩) =
      (2 : ℝ) ^ (-((b - j.val : ℕ) : ℤ)) := by
  let ℓ₀ : Fin (b - j.val) := ⟨b - 1 - j.val, by omega⟩
  rw [Finset.sum_eq_single ℓ₀]
  · have hj_eq : (⟨b - 1 - ℓ₀.val, by have := ℓ₀.isLt; omega⟩ : Fin m) = j := by
      ext; simp [ℓ₀]; omega
    have hexp : ℓ₀.val + 1 = b - j.val := by simp [ℓ₀]; omega
    rw [hj_eq, one_apply_eq, mul_one, hexp]
  · intro ℓ _ hne
    have hj_ne : j ≠ ⟨b - 1 - ℓ.val, by have := ℓ.isLt; omega⟩ := by
      intro heq
      apply hne
      have hval : j.val = b - 1 - ℓ.val := congrArg Fin.val heq
      ext; have := ℓ.isLt; simp [ℓ₀]; omega
    rw [one_apply_ne hj_ne, mul_zero]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ ℓ₀))

/-- On Wilkinson's `(m + 1) × (m + 1)` growth matrix (`U_hat = 1`), perturbing a strict upper
entry `(i.castSucc, j.castSucc)` (`i < j`) yields
`((2 : ℝ) ^ (-m) + ε * 2 ^ (-(i + 1 + m - j)))⁻¹`, showing that top-left perturbations (`i` and `j`
small) carry an exponentially small `2 ^ (-m)` coefficient. -/
theorem perturbedLastPivot_wilkinsonGrowthMatrix_of_lt (ε : ℝ) {i j : Fin m} (hij : i < j)
    (hLU : HasUniqueLU (wilkinsonGrowthMatrix (m + 1) +
      ε • Matrix.single i.castSucc j.castSucc (1 : ℝ))) :
    (perturbedLastPivot (wilkinsonGrowthMatrix (m + 1))) ε i.castSucc j.castSucc =
      ((2 : ℝ) ^ (-(m : ℤ)) + ε * (2 : ℝ) ^ (-((i.val + 1 + (m - j.val) : ℕ) : ℤ)))⁻¹ := by
  rw [wilkinsonGrowthMatrix_succ_eq_highamSqMatrix_one] at hLU ⊢
  rw [perturbedLastPivot_highamSqMatrix_of_lt blockTriangular_one isUnit_one ε hij hLU,
    inv_one, sum_dyadic_one_sub le_rfl j.isLt, one_div]
  congr 2
  have hexp : (-((i.val + 1 + (m - j.val) : ℕ) : ℤ)) =
      (-((i.val + 1 : ℕ) : ℤ)) + (-((m - j.val : ℕ) : ℤ)) := by omega
  rw [hexp, zpow_add₀ two_ne_zero, mul_assoc]

private theorem hasUniqueLU_wilkinson_of_gt (ε : ℝ) {i j : Fin m} (hji : j < i) :
    HasUniqueLU (wilkinsonGrowthMatrix (m + 1) +
      ε • Matrix.single i.castSucc j.castSucc (1 : ℝ)) := by
  rw [wilkinsonGrowthMatrix_succ_eq_highamSqMatrix_one, highamSqMatrix_def,
    hasUniqueLU_succ_iff, submatrix_castSucc_add_smul_single_castSucc,
    borderLower_mul_borderUpper_submatrix_castSucc, Matrix.mul_one]
  let L' : Matrix (Fin m) (Fin m) ℝ := highamLower m + ε • Matrix.single i j (1 : ℝ)
  have hL'_unit : L'.IsUnitLowerTriangular := by
    refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
    · change a < b at hab
      have hne : ¬(a = i ∧ b = j) := by
        rintro ⟨rfl, rfl⟩
        exact not_lt_of_gt hji hab
      change highamLower m a b + (ε • Matrix.single i j (1 : ℝ)) a b = 0
      rw [highamLower_apply_of_gt hab, zero_add, Matrix.smul_apply, Matrix.single_apply]
      by_cases ha : i = a
      · subst ha
        have hb : j ≠ b := fun hjb ↦ hne ⟨rfl, hjb.symm⟩
        simp [hb]
      · simp [ha]
    · have hne : i ≠ a ∨ j ≠ a := by
        by_cases ha : i = a
        · subst ha; exact Or.inr hji.ne
        · exact Or.inl ha
      change highamLower m a a + (ε • Matrix.single i j (1 : ℝ)) a a = 1
      rw [highamLower_apply_diag, Matrix.smul_apply, Matrix.single_apply]
      rcases hne with ha | hb
      · simp [ha]
      · simp [hb]
  refine ⟨?_, hL'_unit.isUnit⟩
  rw [hasUniqueLU_iff_exists_isGENPLU]
  exact ⟨L', 1, IsLUFactorization.isGENPLU_of_isUnit
    ⟨hL'_unit, blockTriangular_one, (Matrix.mul_one L').symm⟩ hL'_unit.isUnit⟩

/-- On Wilkinson's `(m + 1) × (m + 1)` growth matrix, perturbing a strict lower entry
`(i.castSucc, j.castSucc)` (`j < i`) preserves unit-lower-triangularity of the leading block for
all `ε : ℝ` and yields `2 ^ m - ε * 2 ^ (m - 1 - i + j)`. -/
theorem perturbedLastPivot_wilkinsonGrowthMatrix_of_gt (ε : ℝ) {i j : Fin m} (hji : j < i) :
    (perturbedLastPivot (wilkinsonGrowthMatrix (m + 1))) ε i.castSucc j.castSucc =
      (2 : ℝ) ^ m - ε * (2 : ℝ) ^ (m - 1 - i.val + j.val) := by
  have hLU := hasUniqueLU_wilkinson_of_gt ε hji
  rw [wilkinsonGrowthMatrix_succ_eq_highamSqMatrix_one] at hLU ⊢
  rw [perturbedLastPivot_highamSqMatrix_of_le blockTriangular_one isUnit_one ε hji.le hLU,
    inv_one, one_apply_ne hji.ne, sum_dyadic_one_sub i.isLt.le hji]
  have hbot : (∑ ℓ : Fin (m - 1 - i.val),
      (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
        (1 : Matrix (Fin m) (Fin m) ℝ) j ⟨m - 1 - ℓ.val, by have := i.isLt; omega⟩) = 0 := by
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    have hj_ne : j ≠ ⟨m - 1 - ℓ.val, by have := i.isLt; omega⟩ := by
      intro heq
      have hval : j.val = m - 1 - ℓ.val := congrArg Fin.val heq
      have : j.val < i.val := hji
      have := ℓ.isLt
      omega
    rw [one_apply_ne hj_ne, mul_zero]
  rw [hbot]
  have hd : (2 : ℝ) ^ (-(m : ℤ)) +
      ε * ((2 : ℝ) ^ (-(m : ℤ)) * 0 + (2 : ℝ) ^ (-((i.val + 1 : ℕ) : ℤ)) * 0) =
      (2 : ℝ) ^ (-(m : ℤ)) := by ring
  have h2m_ne : (2 : ℝ) ^ (-(m : ℤ)) ≠ 0 := zpow_ne_zero _ two_ne_zero
  rw [hd, div_eq_iff h2m_ne]
  have h1 : (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero]
  have hexp : ((m - 1 - i.val + j.val : ℕ) : ℤ) + (-(m : ℤ)) =
      (-1 : ℤ) + (-((i.val - j.val : ℕ) : ℤ)) := by
    have : j.val < i.val := hji
    have := i.isLt
    omega
  have h2 : (2 : ℝ) ^ (m - 1 - i.val + j.val) * (2 : ℝ) ^ (-(m : ℤ)) =
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-((i.val - j.val : ℕ) : ℤ)) := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, hexp, zpow_add₀ two_ne_zero]
    norm_num
  linear_combination -h1 + ε * h2

private theorem hasUniqueLU_wilkinson_diag {ε : ℝ} (hε : 1 + ε ≠ 0) (i : Fin m) :
    HasUniqueLU (wilkinsonGrowthMatrix (m + 1) +
      ε • Matrix.single i.castSucc i.castSucc (1 : ℝ)) := by
  rw [hasUniqueLU_iff_leadingPrincipalMinors_ne_zero]
  intro k hk
  have hk' : k < m := Nat.lt_of_succ_lt_succ hk
  have hbase : (HasUniqueLU (wilkinsonGrowthMatrix (m + 1))) :=
    (hasUniqueLU_iff_exists_isGENPLU _).mpr ⟨_, _, by
      rw [wilkinsonGrowthMatrix_succ_eq_highamSqMatrix_one]
      exact isGENPLU_highamSqMatrix blockTriangular_one isUnit_one⟩
  have hbase_minor := (hasUniqueLU_iff_leadingPrincipalMinors_ne_zero _).mp hbase k hk
  by_cases hik : i.val ≤ k
  · let M₀ := (wilkinsonGrowthMatrix (m + 1)).submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)
    let i_k : Fin (k + 1) := ⟨i.val, Nat.lt_succ_of_le hik⟩
    have hsub : ((wilkinsonGrowthMatrix (m + 1) +
        ε • Matrix.single i.castSucc i.castSucc (1 : ℝ)).submatrix
          (Fin.castLE hk.le) (Fin.castLE hk.le)) =
        M₀ + ε • Matrix.single i_k i_k (1 : ℝ) := by
      ext a b
      have ha_iff : i.castSucc = Fin.castLE hk.le a ↔ i_k = a := by
        simp [Fin.ext_iff, i_k]
      have hb_iff : i.castSucc = Fin.castLE hk.le b ↔ i_k = b := by
        simp [Fin.ext_iff, i_k]
      simp [M₀, Matrix.single_apply, ha_iff, hb_iff]
    have hM₀_lower : M₀.IsUnitLowerTriangular := by
      refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
      · change a < b at hab
        have hb_last : (Fin.castLE hk.le b).val + 1 ≠ m + 1 := by
          have := b.isLt
          change b.val + 1 ≠ m + 1
          omega
        exact wilkinsonGrowthMatrix_apply_of_gt (Fin.strictMono_castLE hk.le hab) hb_last
      · exact wilkinsonGrowthMatrix_apply_diag (m + 1) (Fin.castLE hk.le a)
    have hdiag_inv : M₀⁻¹ i_k i_k = 1 := hM₀_lower.inv.apply_diag i_k
    rw [hsub, det_add_smul_single_one hM₀_lower.isUnit, hM₀_lower.det_eq_one, one_mul, hdiag_inv,
      mul_one]
    exact hε
  · have hsub : ((wilkinsonGrowthMatrix (m + 1) +
        ε • Matrix.single i.castSucc i.castSucc (1 : ℝ)).submatrix
          (Fin.castLE hk.le) (Fin.castLE hk.le)) =
        (wilkinsonGrowthMatrix (m + 1)).submatrix (Fin.castLE hk.le) (Fin.castLE hk.le) := by
      ext a b
      have ha : i.castSucc ≠ Fin.castLE hk.le a := by
        intro heq
        have hval : i.val = a.val := congrArg Fin.val heq
        have := a.isLt
        omega
      simp [ha]
    rwa [hsub]

/-- On Wilkinson's `(m + 1) × (m + 1)` growth matrix, perturbing a leading diagonal entry
`(i.castSucc, i.castSucc)` (`1 + ε ≠ 0`) yields `2 ^ m * (1 + ε / 2) / (1 + ε)`. -/
theorem perturbedLastPivot_wilkinsonGrowthMatrix_diag {ε : ℝ} (hε : 1 + ε ≠ 0) (i : Fin m) :
    (perturbedLastPivot (wilkinsonGrowthMatrix (m + 1))) ε i.castSucc i.castSucc =
      (2 : ℝ) ^ m * (1 + ε / 2) / (1 + ε) := by
  have hLU := hasUniqueLU_wilkinson_diag hε i
  rw [wilkinsonGrowthMatrix_succ_eq_highamSqMatrix_one] at hLU ⊢
  rw [perturbedLastPivot_highamSqMatrix_of_le blockTriangular_one isUnit_one ε le_rfl hLU,
    inv_one, one_apply_eq]
  have htop : (∑ ℓ : Fin (i.val - i.val),
      (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
        (1 : Matrix (Fin m) (Fin m) ℝ) i
          ⟨i.val - 1 - ℓ.val, by have := i.isLt; have := ℓ.isLt; omega⟩) = 0 := by
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    exact False.elim (by have := ℓ.isLt; omega)
  have hbot : (∑ ℓ : Fin (m - 1 - i.val),
      (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
        (1 : Matrix (Fin m) (Fin m) ℝ) i ⟨m - 1 - ℓ.val, by have := i.isLt; omega⟩) = 0 := by
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    have hi_ne : i ≠ ⟨m - 1 - ℓ.val, by have := i.isLt; omega⟩ := by
      intro heq
      have hval : i.val = m - 1 - ℓ.val := congrArg Fin.val heq
      have := ℓ.isLt
      omega
    rw [one_apply_ne hi_ne, mul_zero]
  rw [htop, hbot, sub_zero, mul_zero, add_zero]
  have hdenom : (2 : ℝ) ^ (-(m : ℤ)) + ε * ((2 : ℝ) ^ (-(m : ℤ)) * 1) ≠ 0 := by
    have hfac : (2 : ℝ) ^ (-(m : ℤ)) + ε * ((2 : ℝ) ^ (-(m : ℤ)) * 1) =
        (2 : ℝ) ^ (-(m : ℤ)) * (1 + ε) := by ring
    rw [hfac]
    exact mul_ne_zero (zpow_ne_zero _ two_ne_zero) hε
  rw [div_eq_div_iff hdenom hε]
  have h2m : (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero]
  linear_combination -(1 + ε / 2) * (1 + ε) * h2m

/-- On Wilkinson's `(m + 1) × (m + 1)` growth matrix, perturbing `(i.castSucc, Fin.last m)` yields
`2 ^ m * (1 + ε * 2 ^ (-(i + 1)))` for all `ε : ℝ`. -/
theorem perturbedLastPivot_wilkinsonGrowthMatrix_castSucc_last (ε : ℝ) (i : Fin m) :
    (perturbedLastPivot (wilkinsonGrowthMatrix (m + 1))) ε i.castSucc (Fin.last m) =
      (2 : ℝ) ^ m * (1 + ε * (2 : ℝ) ^ (-((i.val + 1 : ℕ) : ℤ))) :=
  (isUnpermutedHighamSqMatrix_wilkinsonGrowthMatrix m).perturbedLastPivot_castSucc_last ε i

/-- On Wilkinson's `(m + 1) × (m + 1)` growth matrix, perturbing `(Fin.last m, j.castSucc)` yields
`2 ^ m - ε * 2 ^ j` for all `ε : ℝ`. -/
theorem perturbedLastPivot_wilkinsonGrowthMatrix_last_castSucc (ε : ℝ) (j : Fin m) :
    (perturbedLastPivot (wilkinsonGrowthMatrix (m + 1))) ε (Fin.last m) j.castSucc =
      (2 : ℝ) ^ m - ε * (2 : ℝ) ^ j.val := by
  rw [wilkinsonGrowthMatrix_succ_eq_highamSqMatrix_one,
    perturbedLastPivot_highamSqMatrix_last_castSucc blockTriangular_one isUnit_one ε j,
    inv_one, sum_dyadic_one_sub le_rfl j.isLt]
  have hexp : (m : ℤ) + (-((m - j.val : ℕ) : ℤ)) = (j.val : ℤ) := by
    have := j.isLt
    omega
  have hpow : (2 : ℝ) ^ m * (2 : ℝ) ^ (-((m - j.val : ℕ) : ℤ)) = (2 : ℝ) ^ j.val := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, hexp, zpow_natCast]
  linear_combination -ε * hpow

/-- On Wilkinson's `(m + 1) × (m + 1)` growth matrix, perturbing the bottom-right corner
`(Fin.last m, Fin.last m)` yields `2 ^ m + ε` for all `ε : ℝ`. -/
theorem perturbedLastPivot_wilkinsonGrowthMatrix_last_last (ε : ℝ) :
    (perturbedLastPivot (wilkinsonGrowthMatrix (m + 1))) ε (Fin.last m) (Fin.last m) =
      (2 : ℝ) ^ m + ε :=
  (isUnpermutedHighamSqMatrix_wilkinsonGrowthMatrix m).perturbedLastPivot_last_last ε

end WilkinsonPerturbation

end Papers.arxiv_2406_00737
