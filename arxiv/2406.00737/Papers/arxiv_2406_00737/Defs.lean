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

public import PaperLib.LinearAlgebra.Matrix.SemidefLDLT
public import Mathlib.Analysis.Matrix.Normed

import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# LU Factorization Without Pivoting, Bordered Block Calculus, and Higham Squared Matrices

Foundational definitions and algebraic structure for Gaussian elimination without pivoting (GENP),
bordered triangular block factorizations and their inverses, Higham squared (`Higham²`) maximum
partial-pivoting growth matrices, sign-diagonal scalings, Wilkinson's growth matrix, and submatrix
last-pivot restrictions.

## Main declarations

* `Papers.arxiv_2406_00737.IsLUFactorization`, `Papers.arxiv_2406_00737.IsGENPLU`,
  `Papers.arxiv_2406_00737.HasUniqueLU`,
  `Papers.arxiv_2406_00737.hasUniqueLU_iff_exists_isGENPLU`,
  `Papers.arxiv_2406_00737.hasUniqueLU_succ_iff`,
  `Papers.arxiv_2406_00737.hasUniqueLU_iff_leadingPrincipalMinors_ne_zero`: LU factorization
  without pivoting, non-degenerate pivot uniqueness, and equivalence with nonvanishing strict
  leading principal minors.
* `Papers.arxiv_2406_00737.luLastPivot`,
  `Papers.arxiv_2406_00737.IsLUFactorization.luLastPivot_eq`,
  `Papers.arxiv_2406_00737.IsGENPLU.luLastPivot_eq`,
  `Papers.arxiv_2406_00737.HasUniqueLU.luLastPivot_eq_det_div`: the last pivot of a unique LU
  factorization and its determinant-ratio formula.
* `Papers.arxiv_2406_00737.luSubmatrixCol`,
  `Papers.arxiv_2406_00737.IsLUFactorization.submatrix_luSubmatrixCol`,
  `Papers.arxiv_2406_00737.IsGENPLU.submatrix_luSubmatrixCol`,
  `Papers.arxiv_2406_00737.IsGENPLU.luLastPivot_submatrix_luSubmatrixCol`: the submatrix
  last-pivot principle expressing each upper-triangular entry `U r c` (`r ≤ c`) as the last pivot
  of an `(r + 1) × (r + 1)` submatrix.
* `Papers.arxiv_2406_00737.borderUpper`, `Papers.arxiv_2406_00737.det_borderUpper`,
  `Papers.arxiv_2406_00737.isUnit_borderUpper_iff`, `Papers.arxiv_2406_00737.borderUpper_inv`,
  `Papers.arxiv_2406_00737.isGENPLU_borderLower_mul_borderUpper`,
  `Papers.arxiv_2406_00737.borderLower_mul_borderUpper_inv_castSucc_castSucc`: bordered
  upper-triangular matrices and block-LU product, determinant, and inverse entry formulas.
* `Papers.arxiv_2406_00737.highamLower`, `Papers.arxiv_2406_00737.highamPhi`,
  `Papers.arxiv_2406_00737.highamLower_inv_apply`,
  `Papers.arxiv_2406_00737.ones_vecMul_highamLower_inv_apply`,
  `Papers.arxiv_2406_00737.highamUpperCol`: the lower unitriangular factor, integer-indexed power
  kernel, explicit inverse entries, and right border column of Higham squared matrices.
* `Papers.arxiv_2406_00737.highamSqMatrix`,
  `Papers.arxiv_2406_00737.IsUnpermutedHighamSqMatrix`,
  `Papers.arxiv_2406_00737.IsUnpermutedHighamSqMatrix.maxNorm_eq_one`,
  `Papers.arxiv_2406_00737.abs_diag_last_le_one`, `Papers.arxiv_2406_00737.IsSignDiagonal`,
  `Papers.arxiv_2406_00737.wilkinsonGrowthMatrix`,
  `Papers.arxiv_2406_00737.wilkinsonGrowthMatrix_succ_eq_highamSqMatrix_one`,
  `Papers.arxiv_2406_00737.isUnpermutedHighamSqMatrix_wilkinsonGrowthMatrix`,
  `Papers.arxiv_2406_00737.submatrix_highamSqMatrix_luSubmatrixCol`,
  `Papers.arxiv_2406_00737.IsUnpermutedHighamSqMatrix.highamSqMatrix_submatrix`: unpermuted
  Higham squared matrices, max-norm and trailing diagonal bounds, sign-diagonal matrices,
  Wilkinson's growth matrix, and closure under submatrix restriction.

## Source correspondence

Corresponds to `main.tex`:
* `\label{eqn:wilk}`: `wilkinsonGrowthMatrix`, `wilkinsonGrowthMatrix_succ_eq_highamSqMatrix_one`,
  `isUnpermutedHighamSqMatrix_wilkinsonGrowthMatrix`.
* Section 1 and `\label{sec:theory}` (LU factorization without pivoting, last pivot, and submatrix
  last-pivot principle): `IsLUFactorization`, `IsGENPLU`, `HasUniqueLU`,
  `hasUniqueLU_iff_exists_isGENPLU`, `hasUniqueLU_iff_leadingPrincipalMinors_ne_zero`,
  `luLastPivot`, `HasUniqueLU.luLastPivot_eq_det_div`, `luSubmatrixCol`,
  `IsGENPLU.luLastPivot_submatrix_luSubmatrixCol`, `submatrix_highamSqMatrix_luSubmatrixCol`,
  `IsUnpermutedHighamSqMatrix.highamSqMatrix_submatrix`.
* `\label{lemma}` (bordered LU block structure and explicit block inverse): `borderUpper`,
  `borderUpper_inv`, `det_borderLower_mul_borderUpper`,
  `isGENPLU_borderLower_mul_borderUpper`,
  `borderLower_mul_borderUpper_inv_castSucc_castSucc`,
  `borderLower_mul_borderUpper_inv_castSucc_last`,
  `borderLower_mul_borderUpper_inv_last_castSucc`,
  `borderLower_mul_borderUpper_inv_last_last`.
* `\label{prop}`, and `\label{cor:topright}`
  (Higham squared matrix parameterization, inverse of `\hat L`, and diagonal bound):
  `highamLower`, `highamPhi`, `highamLower_inv_apply`, `ones_vecMul_highamLower_inv_apply`,
  `highamUpperCol`, `highamSqMatrix`, `IsUnpermutedHighamSqMatrix`,
  `IsUnpermutedHighamSqMatrix.maxNorm_eq_one`, `abs_diag_last_le_one`, `IsSignDiagonal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_00737

open Matrix

/-! ### 1. LU factorization without pivoting and GENP uniqueness -/

section LUFactorization

variable {n : ℕ}

/-- A square real matrix `M` has LU factorization `(L, U)` without pivoting if `L` is unit lower
triangular, `U` is upper triangular, and `M = L * U`. -/
def IsLUFactorization (M L U : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  L.IsUnitLowerTriangular ∧ U.IsUpperTriangular ∧ M = L * U

theorem isLUFactorization_def (M L U : Matrix (Fin n) (Fin n) ℝ) :
    IsLUFactorization M L U ↔ L.IsUnitLowerTriangular ∧ U.IsUpperTriangular ∧ M = L * U := Iff.rfl

theorem IsLUFactorization.isUnitLowerTriangular {M L U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsLUFactorization M L U) : L.IsUnitLowerTriangular := h.1

theorem IsLUFactorization.isUpperTriangular {M L U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsLUFactorization M L U) : U.IsUpperTriangular := h.2.1

theorem IsLUFactorization.eq_mul {M L U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsLUFactorization M L U) : M = L * U := h.2.2

/-- In an LU factorization `M = L * U`, the determinant of `M` equals the determinant of `U`. -/
theorem IsLUFactorization.det_eq {M L U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsLUFactorization M L U) : M.det = U.det := by
  rw [h.eq_mul, det_mul, h.isUnitLowerTriangular.det_eq_one, one_mul]

/-- In an LU factorization `M = L * U`, the determinant of `M` equals the product of the diagonal
entries of `U`. -/
theorem IsLUFactorization.det_eq_prod_diag {M L U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsLUFactorization M L U) : M.det = ∏ i : Fin n, U i i := by
  rw [h.det_eq, det_of_isUpperTriangular h.isUpperTriangular]

/-- Left-multiplying `M` by `L⁻¹` recovers `U` whenever `IsLUFactorization M L U`. -/
theorem IsLUFactorization.inv_mul_eq {M L U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsLUFactorization M L U) : L⁻¹ * M = U := by
  rw [h.eq_mul, ← Matrix.mul_assoc, h.isUnitLowerTriangular.inv_mul, Matrix.one_mul]

/-- In an LU factorization `M = L * U`, `M` is invertible if and only if `U` is invertible. -/
theorem IsLUFactorization.isUnit_iff {M L U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsLUFactorization M L U) : IsUnit M ↔ IsUnit U := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, h.det_eq]

/-- A square real matrix `M` has a non-degenerate Gaussian-elimination-without-pivoting (GENP) LU
factorization `(L, U)` if `(L, U)` is an LU factorization of `M` whose first `n - 1` diagonal
pivots `U k k` (`k + 1 < n`) are nonzero. -/
def IsGENPLU (M L U : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsLUFactorization M L U ∧ ∀ k : Fin n, k.val + 1 < n → U k k ≠ 0

theorem isGENPLU_def (M L U : Matrix (Fin n) (Fin n) ℝ) :
    IsGENPLU M L U ↔ IsLUFactorization M L U ∧ ∀ k : Fin n, k.val + 1 < n → U k k ≠ 0 := Iff.rfl

theorem IsGENPLU.isLUFactorization {M L U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsGENPLU M L U) : IsLUFactorization M L U := h.1

theorem IsGENPLU.isUnitLowerTriangular {M L U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsGENPLU M L U) : L.IsUnitLowerTriangular := h.1.isUnitLowerTriangular

theorem IsGENPLU.isUpperTriangular {M L U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsGENPLU M L U) : U.IsUpperTriangular := h.1.isUpperTriangular

theorem IsGENPLU.eq_mul {M L U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsGENPLU M L U) : M = L * U := h.1.eq_mul

theorem IsGENPLU.pivot_ne_zero {M L U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsGENPLU M L U) {k : Fin n} (hk : k.val + 1 < n) : U k k ≠ 0 := h.2 k hk

/-- Any LU factorization of an invertible matrix `M` automatically has all pivots nonzero and
therefore satisfies `IsGENPLU`. -/
theorem IsLUFactorization.isGENPLU_of_isUnit {M L U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsLUFactorization M L U) (hM : IsUnit M) : IsGENPLU M L U := by
  refine ⟨h, fun k _ ↦ ?_⟩
  have hdet : M.det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det M).mp hM)
  rw [h.det_eq_prod_diag] at hdet
  exact (Finset.prod_ne_zero_iff.mp hdet) k (Finset.mem_univ k)

/-- If `M` admits a GENP LU factorization `(L₁, U₁)`, then every LU factorization `(L₂, U₂)` of `M`
coincides with `(L₁, U₁)`. -/
theorem IsGENPLU.eq_of_isLUFactorization {M L₁ U₁ L₂ U₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : IsGENPLU M L₁ U₁) (h₂ : IsLUFactorization M L₂ U₂) : L₁ = L₂ ∧ U₁ = U₂ := by
  let Q : Matrix (Fin n) (Fin n) ℝ := L₂⁻¹ * L₁
  have hQ : Q.IsUnitLowerTriangular :=
    h₂.isUnitLowerTriangular.inv.mul h₁.isUnitLowerTriangular
  have hQU : Q * U₁ = U₂ := by
    calc
      Q * U₁ = L₂⁻¹ * (L₁ * U₁) := by simp only [Q, Matrix.mul_assoc]
      _ = L₂⁻¹ * M := by rw [← h₁.eq_mul]
      _ = U₂ := h₂.inv_mul_eq
  have hcol : ∀ (d : ℕ) (j : Fin n), j.val = d → ∀ i : Fin n, j < i → Q i j = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro j hjd i hji
      have hj_lt : j.val + 1 < n := by omega
      have hzero : (Q * U₁) i j = 0 := by
        rw [hQU]
        exact h₂.isUpperTriangular hji
      rw [Matrix.mul_apply, Finset.sum_eq_single j] at hzero
      · exact (mul_eq_zero.mp hzero).resolve_right (h₁.pivot_ne_zero hj_lt)
      · intro k _ hkj
        rcases lt_or_gt_of_ne hkj with hkj_lt | hjk_lt
        · have hQik : Q i k = 0 :=
            ih k.val (by omega) k rfl i (lt_trans hkj_lt hji)
          rw [hQik, zero_mul]
        · rw [h₁.isUpperTriangular hjk_lt, mul_zero]
      · exact fun hmem ↦ absurd (Finset.mem_univ j) hmem
  have hQ_one : Q = 1 := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [hQ.apply_of_lt hij, one_apply_ne hij.ne]
    · rw [hQ.apply_diag i, one_apply_eq]
    · rw [hcol j.val j rfl i hji, one_apply_ne hji.ne']
  have hL : L₁ = L₂ := by
    calc
      L₁ = L₂ * (L₂⁻¹ * L₁) := by
        rw [← Matrix.mul_assoc, h₂.isUnitLowerTriangular.mul_inv, Matrix.one_mul]
      _ = L₂ * 1 := by rw [← hQ_one]
      _ = L₂ := Matrix.mul_one L₂
  refine ⟨hL, ?_⟩
  rw [← hQU, hQ_one, Matrix.one_mul]

/-- Uniqueness of GENP LU factorization: if `IsGENPLU M L₁ U₁` and `IsGENPLU M L₂ U₂`, then
`L₁ = L₂` and `U₁ = U₂`. -/
theorem IsGENPLU.unique {M L₁ U₁ L₂ U₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : IsGENPLU M L₁ U₁) (h₂ : IsGENPLU M L₂ U₂) : L₁ = L₂ ∧ U₁ = U₂ :=
  h₁.eq_of_isLUFactorization h₂.isLUFactorization

/-- A square real matrix `M` has a unique LU factorization without pivoting if there exists a
unique pair `(L, U)` such that `IsLUFactorization M L U`. -/
def HasUniqueLU (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃! p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ, IsLUFactorization M p.1 p.2

theorem hasUniqueLU_def (M : Matrix (Fin n) (Fin n) ℝ) :
    HasUniqueLU M ↔
      ∃! p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ, IsLUFactorization M p.1 p.2 :=
  Iff.rfl

/-- A square real matrix `M` has a unique LU factorization without pivoting if and only if it
admits a GENP LU factorization with nonzero first `n - 1` pivots. -/
theorem hasUniqueLU_iff_exists_isGENPLU (M : Matrix (Fin n) (Fin n) ℝ) :
    HasUniqueLU M ↔ ∃ L U, IsGENPLU M L U := by
  constructor
  · rintro ⟨⟨L, U⟩, hLU, huniq⟩
    dsimp only at hLU huniq
    refine ⟨L, U, hLU, fun k hk hUkk ↦ ?_⟩
    let k' : Fin n := ⟨k.val + 1, hk⟩
    have hkk' : k < k' := Fin.lt_def.mpr (Nat.lt_succ_self k.val)
    let E : Matrix (Fin n) (Fin n) ℝ := Matrix.single k' k (1 : ℝ)
    have hEE : E * E = 0 := by
      ext a b
      change (E * E) a b = 0
      simp only [E, Matrix.mul_apply, single_apply]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      split_ifs with h₁ h₂
      · exact False.elim (hkk'.ne' (h₂.1.trans h₁.2.symm))
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
    let Tpos : Matrix (Fin n) (Fin n) ℝ := 1 + E
    let Tneg : Matrix (Fin n) (Fin n) ℝ := 1 - E
    have hTmul : Tpos * Tneg = 1 := by
      calc
        (1 + E) * (1 - E) = 1 - E + E - E * E := by noncomm_ring
        _ = 1 := by rw [hEE, sub_add_cancel, sub_zero]
    have hTpos_unit : Tpos.IsUnitLowerTriangular := by
      rw [isUnitLowerTriangular_def]
      refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · change i < j at hij
        have hne : ¬(k' = i ∧ k = j) := by
          rintro ⟨rfl, rfl⟩
          exact not_lt_of_gt hkk' hij
        change (1 : Matrix (Fin n) (Fin n) ℝ) i j + E i j = 0
        rw [one_apply_ne hij.ne, zero_add]
        simp only [E, single_apply, hne, ↓reduceIte]
      · have hne : ¬(k' = i ∧ k = i) := by
          rintro ⟨rfl, hik⟩
          exact hkk'.ne hik
        change (1 : Matrix (Fin n) (Fin n) ℝ) i i + E i i = 1
        rw [one_apply_eq]
        simp only [E, single_apply, hne, ↓reduceIte, add_zero]
    have hTnegU_upper : (Tneg * U).IsUpperTriangular := by
      intro a b hba
      change b < a at hba
      have hEU : (E * U) a b = 0 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single k]
        · by_cases hak' : k' = a
          · subst hak'
            have hbk : b ≤ k := Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ hba)
            rcases lt_or_eq_of_le hbk with hbk_lt | rfl
            · rw [hLU.isUpperTriangular hbk_lt, mul_zero]
            · rw [hUkk, mul_zero]
          · simp only [E, single_apply, hak', false_and, ↓reduceIte, zero_mul]
        · intro t _ htk
          have hkt : k ≠ t := htk.symm
          simp only [E, single_apply, hkt, and_false, ↓reduceIte, zero_mul]
        · exact fun hmem ↦ absurd (Finset.mem_univ k) hmem
      have hsub : ((1 - E) * U) a b = U a b - (E * U) a b := by
        rw [sub_mul, Matrix.one_mul]
        rfl
      change ((1 - E) * U) a b = 0
      rw [hsub, hLU.isUpperTriangular hba, hEU, sub_zero]
    have hLU' : IsLUFactorization M (L * Tpos) (Tneg * U) := by
      refine ⟨hLU.isUnitLowerTriangular.mul hTpos_unit, hTnegU_upper, ?_⟩
      calc
        M = L * (1 * U) := by rw [Matrix.one_mul, hLU.eq_mul]
        _ = L * ((Tpos * Tneg) * U) := by rw [hTmul]
        _ = (L * Tpos) * (Tneg * U) := by simp only [Matrix.mul_assoc]
    have heq : (⟨L * Tpos, Tneg * U⟩ : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) =
        ⟨L, U⟩ := huniq ⟨L * Tpos, Tneg * U⟩ hLU'
    have hLT : L * Tpos = L := congrArg Prod.fst heq
    have hTpos_eq_one : Tpos = 1 := by
      calc
        Tpos = L⁻¹ * (L * Tpos) := by
          rw [← Matrix.mul_assoc, hLU.isUnitLowerTriangular.inv_mul, Matrix.one_mul]
        _ = L⁻¹ * L := by rw [hLT]
        _ = 1 := hLU.isUnitLowerTriangular.inv_mul
    have hentry : Tpos k' k = (1 : Matrix (Fin n) (Fin n) ℝ) k' k :=
      congrFun (congrFun hTpos_eq_one k') k
    change (1 : Matrix (Fin n) (Fin n) ℝ) k' k + E k' k =
      (1 : Matrix (Fin n) (Fin n) ℝ) k' k at hentry
    rw [one_apply_ne hkk'.ne', zero_add] at hentry
    simp only [E, single_apply, and_self, ↓reduceIte] at hentry
    exact one_ne_zero hentry
  · rintro ⟨L, U, hGENP⟩
    refine ⟨⟨L, U⟩, hGENP.isLUFactorization, ?_⟩
    rintro ⟨L', U'⟩ hLU'
    obtain ⟨rfl, rfl⟩ := hGENP.eq_of_isLUFactorization hLU'
    rfl

end LUFactorization

/-! ### 2. Bordered upper-triangular matrices and block-LU calculus -/

section BorderUpper

variable {m : ℕ}

/-- Upper-triangular extension of `U₀ : Matrix (Fin m) (Fin m) ℝ` by right column `u : Fin m → ℝ`,
zero bottom row on the first `m` entries, and bottom-right pivot `p : ℝ`. -/
def borderUpper (U₀ : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) (p : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases p (fun _ ↦ 0) j)
      (fun i' ↦ Fin.lastCases (u i') (fun j' ↦ U₀ i' j') j) i

theorem borderUpper_def (U₀ : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) (p : ℝ) :
    borderUpper U₀ u p = Matrix.of fun i j ↦
      Fin.lastCases (Fin.lastCases p (fun _ ↦ 0) j)
        (fun i' ↦ Fin.lastCases (u i') (fun j' ↦ U₀ i' j') j) i := rfl

@[simp, grind =] theorem borderUpper_castSucc_castSucc (U₀ : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ) (p : ℝ) (i j : Fin m) :
    borderUpper U₀ u p i.castSucc j.castSucc = U₀ i j := by simp [borderUpper]

@[simp, grind =] theorem borderUpper_castSucc_last (U₀ : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ) (p : ℝ) (i : Fin m) :
    borderUpper U₀ u p i.castSucc (Fin.last m) = u i := by simp [borderUpper]

@[simp, grind =] theorem borderUpper_last_castSucc (U₀ : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ) (p : ℝ) (j : Fin m) :
    borderUpper U₀ u p (Fin.last m) j.castSucc = 0 := by simp [borderUpper]

@[simp, grind =] theorem borderUpper_last_last (U₀ : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ) (p : ℝ) :
    borderUpper U₀ u p (Fin.last m) (Fin.last m) = p := by simp [borderUpper]

@[simp, grind =] theorem borderUpper_submatrix_castSucc (U₀ : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ) (p : ℝ) :
    (borderUpper U₀ u p).submatrix Fin.castSucc Fin.castSucc = U₀ := by ext i j; simp

/-- Extending an upper-triangular matrix by `borderUpper` preserves upper triangularity. -/
theorem IsUpperTriangular.borderUpper {U₀ : Matrix (Fin m) (Fin m) ℝ}
    (hU₀ : U₀.IsUpperTriangular) (u : Fin m → ℝ) (p : ℝ) :
    (borderUpper U₀ u p).IsUpperTriangular := by
  intro i j hji
  revert hji
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · exact fun hlt ↦ False.elim (lt_irrefl _ hlt)
  · exact fun _ ↦ borderUpper_last_castSucc U₀ u p j'
  · exact fun hlt ↦ False.elim ((Fin.le_last i'.castSucc).not_gt hlt)
  · intro hlt
    rw [borderUpper_castSucc_castSucc]
    exact hU₀ (Fin.castSucc_lt_castSucc_iff.mp hlt)

private theorem eq_borderLower_of_isUnitLowerTriangular
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hL : L.IsUnitLowerTriangular) :
    L = borderLower (L.submatrix Fin.castSucc Fin.castSucc)
      (fun j ↦ L (Fin.last m) j.castSucc) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp [hL.apply_diag (Fin.last m)]
  · simp
  · simp [hL.apply_of_lt (Fin.castSucc_lt_last i')]
  · simp

private theorem eq_borderUpper_of_isUpperTriangular
    {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hU : U.IsUpperTriangular) :
    U = borderUpper (U.submatrix Fin.castSucc Fin.castSucc)
      (fun i ↦ U i.castSucc (Fin.last m)) (U (Fin.last m) (Fin.last m)) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · rw [borderUpper_last_castSucc]
    exact hU (Fin.castSucc_lt_last j')
  · simp
  · simp

/-- The determinant of `borderUpper U₀ u p` equals `U₀.det * p`. -/
theorem det_borderUpper (U₀ : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) (p : ℝ) :
    (borderUpper U₀ u p).det = U₀.det * p := by
  rw [det_succ_row (borderUpper U₀ u p) (Fin.last m), Fin.sum_univ_castSucc]
  have hsum : (∑ j : Fin m, (-1 : ℝ) ^ ((Fin.last m : ℕ) + (j.castSucc : ℕ)) *
      borderUpper U₀ u p (Fin.last m) j.castSucc *
      ((borderUpper U₀ u p).submatrix (Fin.last m).succAbove j.castSucc.succAbove).det) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp
  have hsign : (-1 : ℝ) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by
    rw [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hsum, zero_add, hsign, one_mul, borderUpper_last_last, Fin.succAbove_last,
    borderUpper_submatrix_castSucc, mul_comm]

/-- `borderUpper U₀ u p` is invertible if and only if `U₀` is invertible and `p ≠ 0`. -/
theorem isUnit_borderUpper_iff (U₀ : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) (p : ℝ) :
    IsUnit (borderUpper U₀ u p) ↔ IsUnit U₀ ∧ p ≠ 0 := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, det_borderUpper, isUnit_iff_ne_zero,
    isUnit_iff_ne_zero, mul_ne_zero_iff]

/-- Explicit block inverse of an invertible bordered upper-triangular matrix `borderUpper U₀ u p`.
-/
theorem borderUpper_inv {U₀ : Matrix (Fin m) (Fin m) ℝ} (hU₀ : IsUnit U₀) (u : Fin m → ℝ)
    {p : ℝ} (hp : p ≠ 0) :
    (borderUpper U₀ u p)⁻¹ = borderUpper U₀⁻¹ (-(p⁻¹ • (U₀⁻¹ *ᵥ u))) p⁻¹ := by
  have hU₀_det : IsUnit U₀.det := (isUnit_iff_isUnit_det U₀).mp hU₀
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp [Matrix.mul_apply, Fin.sum_univ_castSucc, inv_mul_cancel₀ hp]
  · simp [Matrix.mul_apply, Fin.sum_univ_castSucc, one_apply_ne (Fin.castSucc_lt_last j').ne']
  · simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, borderUpper_castSucc_castSucc,
      borderUpper_castSucc_last, borderUpper_last_last, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      one_apply_ne (Fin.castSucc_lt_last i').ne]
    have hmul : (∑ x : Fin m, U₀⁻¹ i' x * u x) = (U₀⁻¹ *ᵥ u) i' := rfl
    have hp_inv : p⁻¹ * p = 1 := inv_mul_cancel₀ hp
    rw [hmul]
    linear_combination -((U₀⁻¹ *ᵥ u) i') * hp_inv
  · simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, borderUpper_castSucc_castSucc,
      borderUpper_last_castSucc, mul_zero, add_zero]
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_inj] using
      congrFun (congrFun (nonsing_inv_mul U₀ hU₀_det) i') j'

@[simp, grind =] theorem borderLower_mul_borderUpper_castSucc_castSucc
    (L₀ : Matrix (Fin m) (Fin m) ℝ) (ℓ : Fin m → ℝ)
    (U₀ : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) (p : ℝ) (i j : Fin m) :
    (borderLower L₀ ℓ * borderUpper U₀ u p) i.castSucc j.castSucc = (L₀ * U₀) i j := by
  simp [Matrix.mul_apply, Fin.sum_univ_castSucc]

@[simp, grind =] theorem borderLower_mul_borderUpper_castSucc_last
    (L₀ : Matrix (Fin m) (Fin m) ℝ) (ℓ : Fin m → ℝ)
    (U₀ : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) (p : ℝ) (i : Fin m) :
    (borderLower L₀ ℓ * borderUpper U₀ u p) i.castSucc (Fin.last m) = (L₀ *ᵥ u) i := by
  simp [Matrix.mul_apply, Fin.sum_univ_castSucc, mulVec, dotProduct]

@[simp, grind =] theorem borderLower_mul_borderUpper_last_castSucc
    (L₀ : Matrix (Fin m) (Fin m) ℝ) (ℓ : Fin m → ℝ)
    (U₀ : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) (p : ℝ) (j : Fin m) :
    (borderLower L₀ ℓ * borderUpper U₀ u p) (Fin.last m) j.castSucc = (ℓ ᵥ* U₀) j := by
  simp [Matrix.mul_apply, Fin.sum_univ_castSucc, vecMul, dotProduct]

@[simp, grind =] theorem borderLower_mul_borderUpper_last_last
    (L₀ : Matrix (Fin m) (Fin m) ℝ) (ℓ : Fin m → ℝ)
    (U₀ : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) (p : ℝ) :
    (borderLower L₀ ℓ * borderUpper U₀ u p) (Fin.last m) (Fin.last m) = ℓ ⬝ᵥ u + p := by
  simp [Matrix.mul_apply, Fin.sum_univ_castSucc, dotProduct]

@[simp, grind =] theorem borderLower_mul_borderUpper_submatrix_castSucc
    (L₀ : Matrix (Fin m) (Fin m) ℝ) (ℓ : Fin m → ℝ)
    (U₀ : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) (p : ℝ) :
    (borderLower L₀ ℓ * borderUpper U₀ u p).submatrix Fin.castSucc Fin.castSucc = L₀ * U₀ := by
  ext i j
  simp

/-- When `L₀` is unit lower triangular, the determinant of `borderLower L₀ ℓ * borderUpper U₀ u p`
equals `U₀.det * p`. -/
theorem det_borderLower_mul_borderUpper {L₀ : Matrix (Fin m) (Fin m) ℝ}
    (hL₀ : L₀.IsUnitLowerTriangular) (ℓ : Fin m → ℝ)
    (U₀ : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) (p : ℝ) :
    (borderLower L₀ ℓ * borderUpper U₀ u p).det = U₀.det * p := by
  rw [det_mul, (hL₀.borderLower ℓ).det_eq_one, one_mul, det_borderUpper]

/-- When `L₀` is unit lower triangular, `borderLower L₀ ℓ * borderUpper U₀ u p` is invertible if and
only if `U₀` is invertible and `p ≠ 0`. -/
theorem isUnit_borderLower_mul_borderUpper_iff {L₀ : Matrix (Fin m) (Fin m) ℝ}
    (hL₀ : L₀.IsUnitLowerTriangular) (ℓ : Fin m → ℝ)
    (U₀ : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) (p : ℝ) :
    IsUnit (borderLower L₀ ℓ * borderUpper U₀ u p) ↔ IsUnit U₀ ∧ p ≠ 0 := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, det_borderLower_mul_borderUpper hL₀,
    isUnit_iff_ne_zero, isUnit_iff_ne_zero, mul_ne_zero_iff]

/-- Bordered product `borderLower L₀ ℓ * borderUpper U₀ u p` has LU factorization
`(borderLower L₀ ℓ, borderUpper U₀ u p)` whenever `L₀` is unit lower triangular and `U₀` is upper
triangular. -/
theorem isLUFactorization_borderLower_mul_borderUpper {L₀ : Matrix (Fin m) (Fin m) ℝ}
    (hL₀ : L₀.IsUnitLowerTriangular) (ℓ : Fin m → ℝ) {U₀ : Matrix (Fin m) (Fin m) ℝ}
    (hU₀ : U₀.IsUpperTriangular) (u : Fin m → ℝ) (p : ℝ) :
    (IsLUFactorization (borderLower L₀ ℓ * borderUpper U₀ u p))
      (borderLower L₀ ℓ) (borderUpper U₀ u p) :=
  ⟨hL₀.borderLower ℓ, IsUpperTriangular.borderUpper hU₀ u p, rfl⟩

/-- When `L₀` is unit lower triangular and `U₀` is an invertible upper-triangular matrix,
`borderLower L₀ ℓ * borderUpper U₀ u p` has GENP LU factorization
`(borderLower L₀ ℓ, borderUpper U₀ u p)` regardless of whether `p` vanishes. -/
theorem isGENPLU_borderLower_mul_borderUpper {L₀ : Matrix (Fin m) (Fin m) ℝ}
    (hL₀ : L₀.IsUnitLowerTriangular) (ℓ : Fin m → ℝ) {U₀ : Matrix (Fin m) (Fin m) ℝ}
    (hU₀ : U₀.IsUpperTriangular) (hU₀_unit : IsUnit U₀) (u : Fin m → ℝ) (p : ℝ) :
    (IsGENPLU (borderLower L₀ ℓ * borderUpper U₀ u p))
      (borderLower L₀ ℓ) (borderUpper U₀ u p) := by
  refine ⟨isLUFactorization_borderLower_mul_borderUpper hL₀ ℓ hU₀ u p, fun k hk ↦ ?_⟩
  have hk' : k.val < m := Nat.lt_of_succ_lt_succ hk
  let k₀ : Fin m := ⟨k.val, hk'⟩
  have hk_eq : k = k₀.castSucc := by ext; rfl
  have hdet : U₀.det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det U₀).mp hU₀_unit)
  rw [det_of_isUpperTriangular hU₀] at hdet
  rw [hk_eq, borderUpper_castSucc_castSucc]
  exact (Finset.prod_ne_zero_iff.mp hdet) k₀ (Finset.mem_univ k₀)

/-- Leading `m × m` block entry of `(borderLower L₀ ℓ * borderUpper U₀ u p)⁻¹`. -/
theorem borderLower_mul_borderUpper_inv_castSucc_castSucc {L₀ : Matrix (Fin m) (Fin m) ℝ}
    (hL₀ : L₀.IsUnitLowerTriangular) (ℓ : Fin m → ℝ) {U₀ : Matrix (Fin m) (Fin m) ℝ}
    (hU₀ : IsUnit U₀) (u : Fin m → ℝ) {p : ℝ} (hp : p ≠ 0) (j i : Fin m) :
    (borderLower L₀ ℓ * borderUpper U₀ u p)⁻¹ j.castSucc i.castSucc =
      (L₀ * U₀)⁻¹ j i + p⁻¹ * (U₀⁻¹ *ᵥ u) j * (ℓ ᵥ* L₀⁻¹) i := by
  rw [Matrix.mul_inv_rev, borderUpper_inv hU₀ u hp, hL₀.borderLower_inv ℓ,
    Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [borderUpper_castSucc_castSucc, borderLower_castSucc_castSucc,
    borderUpper_castSucc_last, borderLower_last_castSucc, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul]
  have hinv : (∑ x : Fin m, U₀⁻¹ j x * L₀⁻¹ x i) = (L₀ * U₀)⁻¹ j i := by
    rw [Matrix.mul_inv_rev, Matrix.mul_apply]
  rw [hinv]
  ring

/-- Top-right column entry of `(borderLower L₀ ℓ * borderUpper U₀ u p)⁻¹`. -/
theorem borderLower_mul_borderUpper_inv_castSucc_last {L₀ : Matrix (Fin m) (Fin m) ℝ}
    (hL₀ : L₀.IsUnitLowerTriangular) (ℓ : Fin m → ℝ) {U₀ : Matrix (Fin m) (Fin m) ℝ}
    (hU₀ : IsUnit U₀) (u : Fin m → ℝ) {p : ℝ} (hp : p ≠ 0) (j : Fin m) :
    (borderLower L₀ ℓ * borderUpper U₀ u p)⁻¹ j.castSucc (Fin.last m) =
      -p⁻¹ * (U₀⁻¹ *ᵥ u) j := by
  rw [Matrix.mul_inv_rev, borderUpper_inv hU₀ u hp, hL₀.borderLower_inv ℓ,
    Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp

/-- Bottom-left row entry of `(borderLower L₀ ℓ * borderUpper U₀ u p)⁻¹`. -/
theorem borderLower_mul_borderUpper_inv_last_castSucc {L₀ : Matrix (Fin m) (Fin m) ℝ}
    (hL₀ : L₀.IsUnitLowerTriangular) (ℓ : Fin m → ℝ) {U₀ : Matrix (Fin m) (Fin m) ℝ}
    (hU₀ : IsUnit U₀) (u : Fin m → ℝ) {p : ℝ} (hp : p ≠ 0) (i : Fin m) :
    (borderLower L₀ ℓ * borderUpper U₀ u p)⁻¹ (Fin.last m) i.castSucc =
      -p⁻¹ * (ℓ ᵥ* L₀⁻¹) i := by
  rw [Matrix.mul_inv_rev, borderUpper_inv hU₀ u hp, hL₀.borderLower_inv ℓ,
    Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp

/-- Bottom-right scalar entry of `(borderLower L₀ ℓ * borderUpper U₀ u p)⁻¹`. -/
theorem borderLower_mul_borderUpper_inv_last_last {L₀ : Matrix (Fin m) (Fin m) ℝ}
    (hL₀ : L₀.IsUnitLowerTriangular) (ℓ : Fin m → ℝ) {U₀ : Matrix (Fin m) (Fin m) ℝ}
    (hU₀ : IsUnit U₀) (u : Fin m → ℝ) {p : ℝ} (hp : p ≠ 0) :
    (borderLower L₀ ℓ * borderUpper U₀ u p)⁻¹ (Fin.last m) (Fin.last m) = p⁻¹ := by
  rw [Matrix.mul_inv_rev, borderUpper_inv hU₀ u hp, hL₀.borderLower_inv ℓ,
    Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp

end BorderUpper

/-! ### 3. Leading principal minors and last-pivot calculus -/

section LeadingMinorsAndLastPivot

/-- An `(m + 1) × (m + 1)` real matrix `M` has a unique LU factorization without pivoting if and
only if its leading `m × m` principal submatrix has a unique LU factorization and is invertible. -/
theorem hasUniqueLU_succ_iff {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    HasUniqueLU M ↔
      (HasUniqueLU (M.submatrix Fin.castSucc Fin.castSucc)) ∧
        IsUnit (M.submatrix Fin.castSucc Fin.castSucc) := by
  let M₀ : Matrix (Fin m) (Fin m) ℝ := M.submatrix Fin.castSucc Fin.castSucc
  constructor
  · intro hM
    obtain ⟨L, U, hGENP⟩ := (hasUniqueLU_iff_exists_isGENPLU M).mp hM
    let L₀ : Matrix (Fin m) (Fin m) ℝ := L.submatrix Fin.castSucc Fin.castSucc
    let U₀ : Matrix (Fin m) (Fin m) ℝ := U.submatrix Fin.castSucc Fin.castSucc
    have hL₀ : L₀.IsUnitLowerTriangular :=
      hGENP.isUnitLowerTriangular.submatrix Fin.strictMono_castSucc
    have hU₀ : U₀.IsUpperTriangular :=
      hGENP.isUpperTriangular.submatrix_of_strictMono Fin.strictMono_castSucc
    have hL_eq := eq_borderLower_of_isUnitLowerTriangular hGENP.isUnitLowerTriangular
    have hU_eq := eq_borderUpper_of_isUpperTriangular hGENP.isUpperTriangular
    have hM₀_LU : IsLUFactorization M₀ L₀ U₀ := by
      refine ⟨hL₀, hU₀, ?_⟩
      have hsub := congrArg (fun X ↦ X.submatrix Fin.castSucc Fin.castSucc) hGENP.eq_mul
      rw [hL_eq, hU_eq, borderLower_mul_borderUpper_submatrix_castSucc] at hsub
      exact hsub
    have hU₀_unit : IsUnit U₀ := by
      rw [isUnit_iff_isUnit_det, det_of_isUpperTriangular hU₀, isUnit_iff_ne_zero]
      refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
      exact hGENP.pivot_ne_zero (k := k.castSucc) (Nat.succ_lt_succ k.isLt)
    have hM₀_unit : IsUnit M₀ := hM₀_LU.isUnit_iff.mpr hU₀_unit
    exact ⟨(hasUniqueLU_iff_exists_isGENPLU M₀).mpr ⟨L₀, U₀, hM₀_LU.isGENPLU_of_isUnit hM₀_unit⟩,
      hM₀_unit⟩
  · rintro ⟨hM₀_LU, hM₀_unit⟩
    obtain ⟨L₀, U₀, hGENP₀⟩ := (hasUniqueLU_iff_exists_isGENPLU M₀).mp hM₀_LU
    have hL₀ : L₀.IsUnitLowerTriangular := hGENP₀.isUnitLowerTriangular
    have hU₀ : U₀.IsUpperTriangular := hGENP₀.isUpperTriangular
    have hU₀_unit : IsUnit U₀ := hGENP₀.isLUFactorization.isUnit_iff.mp hM₀_unit
    have hU₀_det : IsUnit U₀.det := (isUnit_iff_isUnit_det U₀).mp hU₀_unit
    let c : Fin m → ℝ := fun i ↦ M i.castSucc (Fin.last m)
    let r : Fin m → ℝ := fun j ↦ M (Fin.last m) j.castSucc
    let u : Fin m → ℝ := L₀⁻¹ *ᵥ c
    let ℓ : Fin m → ℝ := r ᵥ* U₀⁻¹
    let p : ℝ := M (Fin.last m) (Fin.last m) - ℓ ⬝ᵥ u
    have hM_eq : M = borderLower L₀ ℓ * borderUpper U₀ u p := by
      ext i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp [p]
      · simp only [borderLower_mul_borderUpper_last_castSucc, ℓ]
        have hr : (r ᵥ* U₀⁻¹) ᵥ* U₀ = r := by
          rw [vecMul_vecMul, nonsing_inv_mul U₀ hU₀_det, vecMul_one]
        exact (congrFun hr j').symm
      · simp only [borderLower_mul_borderUpper_castSucc_last, u]
        have hc : L₀ *ᵥ (L₀⁻¹ *ᵥ c) = c := by
          rw [mulVec_mulVec, hL₀.mul_inv, one_mulVec]
        exact (congrFun hc i').symm
      · simp only [borderLower_mul_borderUpper_castSucc_castSucc]
        exact congrFun (congrFun hGENP₀.eq_mul i') j'
    rw [hasUniqueLU_iff_exists_isGENPLU]
    refine ⟨borderLower L₀ ℓ, borderUpper U₀ u p, ?_⟩
    rw [hM_eq]
    exact isGENPLU_borderLower_mul_borderUpper hL₀ ℓ hU₀ hU₀_unit u p

/-- A square real matrix `M` has a unique LU factorization without pivoting if and only if all of
its strict leading principal minors (of orders `1, …, n - 1`) are nonzero. -/
theorem hasUniqueLU_iff_leadingPrincipalMinors_ne_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    HasUniqueLU M ↔
      ∀ (k : ℕ) (hk : k + 1 < n), (M.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).det ≠ 0 := by
  induction n with
  | zero =>
    refine ⟨fun _ k hk ↦ by omega, fun _ ↦ ?_⟩
    rw [hasUniqueLU_iff_exists_isGENPLU]
    refine ⟨1, 1, ⟨⟨isUnitLowerTriangular_one, blockTriangular_one, ?_⟩, fun k ↦ k.elim0⟩⟩
    ext i
    exact i.elim0
  | succ m ih =>
    rw [hasUniqueLU_succ_iff, ih (M.submatrix Fin.castSucc Fin.castSucc)]
    have hcast : ∀ (k : ℕ) (hk : k + 1 < m),
        ((M.submatrix Fin.castSucc Fin.castSucc).submatrix
          (Fin.castLE hk.le) (Fin.castLE hk.le)) =
          M.submatrix (Fin.castLE (Nat.le_succ_of_le hk.le))
            (Fin.castLE (Nat.le_succ_of_le hk.le)) := by
      intro k hk
      ext i j
      rfl
    constructor
    · rintro ⟨hminors, hunit⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk_lt | heq
      · have hsub := hminors k hk_lt
        rwa [hcast k hk_lt] at hsub
      · subst heq
        have hfun : (Fin.castLE hk.le : Fin (k + 1) → Fin (k + 2)) = Fin.castSucc := by
          ext x
          rfl
        rw [hfun]
        exact isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hunit)
    · intro hall
      refine ⟨fun k hk ↦ ?_, ?_⟩
      · rw [hcast k hk]
        exact hall k (Nat.lt_succ_of_lt hk)
      · rcases m with _ | m'
        · rw [isUnit_iff_isUnit_det, det_fin_zero]
          exact isUnit_one
        · rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
          have hm' : m' + 1 < m' + 2 := Nat.lt_succ_self (m' + 1)
          have hfun : (Fin.castLE hm'.le : Fin (m' + 1) → Fin (m' + 2)) = Fin.castSucc := by
            ext x
            rfl
          simpa [hfun] using hall m' hm'

/-- The last pivot `U (Fin.last m) (Fin.last m)` of the unique LU factorization without pivoting of
`M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ`, or `0` if `M` does not have a unique LU factorization.
-/
noncomputable def luLastPivot {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : ℝ :=
  by classical exact if h : HasUniqueLU M then h.choose.2 (Fin.last m) (Fin.last m) else 0

theorem luLastPivot_def {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    luLastPivot M =
      @dite ℝ (HasUniqueLU M) (Classical.propDecidable _)
        (fun h ↦ h.choose.2 (Fin.last m) (Fin.last m)) (fun _ ↦ 0) :=
  rfl

/-- When `M` does not have a unique LU factorization, `luLastPivot M = 0`. -/
theorem luLastPivot_of_not_hasUniqueLU {m : ℕ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (h : ¬HasUniqueLU M) : luLastPivot M = 0 := by
  simp only [luLastPivot_def, h, ↓reduceDIte]

/-- If `M` has a unique LU factorization and `IsLUFactorization M L U`, then `luLastPivot M` equals
`U (Fin.last m) (Fin.last m)`. -/
theorem IsLUFactorization.luLastPivot_eq {m : ℕ} {M L U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hU : HasUniqueLU M) (h : IsLUFactorization M L U) :
    luLastPivot M = U (Fin.last m) (Fin.last m) := by
  simp only [luLastPivot_def, hU, ↓reduceDIte]
  have heq : (⟨L, U⟩ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ × Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
      = hU.choose := hU.choose_spec.2 ⟨L, U⟩ h
  exact congrFun (congrFun (congrArg Prod.snd heq.symm) (Fin.last m)) (Fin.last m)

/-- If `IsGENPLU M L U`, then `luLastPivot M` equals `U (Fin.last m) (Fin.last m)`. -/
theorem IsGENPLU.luLastPivot_eq {m : ℕ} {M L U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (h : IsGENPLU M L U) : luLastPivot M = U (Fin.last m) (Fin.last m) :=
  h.isLUFactorization.luLastPivot_eq ((hasUniqueLU_iff_exists_isGENPLU M).mpr ⟨L, U, h⟩)

/-- If `M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ` has a unique LU factorization, its leading
`m × m` principal minor is nonzero. -/
theorem HasUniqueLU.det_castSucc_ne_zero {m : ℕ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hU : HasUniqueLU M) : (M.submatrix Fin.castSucc Fin.castSucc).det ≠ 0 := by
  have hunit := ((hasUniqueLU_succ_iff M).mp hU).2
  exact isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hunit)

/-- Determinant-ratio formula for the last pivot: whenever `M` has a unique LU factorization,
`M.luLastPivot = M.det / (M.submatrix Fin.castSucc Fin.castSucc).det`. -/
theorem HasUniqueLU.luLastPivot_eq_det_div {m : ℕ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hU : HasUniqueLU M) :
    luLastPivot M = M.det / (M.submatrix Fin.castSucc Fin.castSucc).det := by
  obtain ⟨L, U, hGENP⟩ := (hasUniqueLU_iff_exists_isGENPLU M).mp hU
  have hL_eq := eq_borderLower_of_isUnitLowerTriangular hGENP.isUnitLowerTriangular
  have hU_eq := eq_borderUpper_of_isUpperTriangular hGENP.isUpperTriangular
  let L₀ : Matrix (Fin m) (Fin m) ℝ := L.submatrix Fin.castSucc Fin.castSucc
  let U₀ : Matrix (Fin m) (Fin m) ℝ := U.submatrix Fin.castSucc Fin.castSucc
  have hL₀ : L₀.IsUnitLowerTriangular :=
    hGENP.isUnitLowerTriangular.submatrix Fin.strictMono_castSucc
  have hdetM : M.det = U₀.det * U (Fin.last m) (Fin.last m) := by
    rw [hGENP.isLUFactorization.det_eq, hU_eq, det_borderUpper, borderUpper_last_last]
  have hsub : M.submatrix Fin.castSucc Fin.castSucc = L₀ * U₀ := by
    have h := congrArg (fun X ↦ X.submatrix Fin.castSucc Fin.castSucc) hGENP.eq_mul
    rw [hL_eq, hU_eq, borderLower_mul_borderUpper_submatrix_castSucc] at h
    exact h
  have hdetSub : (M.submatrix Fin.castSucc Fin.castSucc).det = U₀.det := by
    rw [hsub, det_mul, hL₀.det_eq_one, one_mul]
  have hU₀_ne : U₀.det ≠ 0 := by
    rw [← hdetSub]
    exact hU.det_castSucc_ne_zero
  rw [hGENP.luLastPivot_eq, hdetM, hdetSub, mul_div_cancel_left₀ _ hU₀_ne]

end LeadingMinorsAndLastPivot

/-! ### 4. Submatrix last-pivot principle -/

section SubmatrixLastPivot

variable {n : ℕ}

/-- Column index embedding `Fin (r.val + 1) → Fin n` for `r ≤ c`, selecting columns `0, …, r - 1`
followed by column `c` at the last position. -/
def luSubmatrixCol (r c : Fin n) (hrc : r ≤ c) : Fin (r.val + 1) → Fin n :=
  Fin.lastCases c (fun t ↦ ⟨t.val, Nat.lt_trans t.isLt (Nat.lt_of_le_of_lt hrc c.isLt)⟩)

theorem luSubmatrixCol_def (r c : Fin n) (hrc : r ≤ c) :
    luSubmatrixCol r c hrc =
      Fin.lastCases c (fun t ↦ ⟨t.val, Nat.lt_trans t.isLt (Nat.lt_of_le_of_lt hrc c.isLt)⟩) :=
  rfl

@[simp, grind =] theorem luSubmatrixCol_castSucc (r c : Fin n) (hrc : r ≤ c) (t : Fin r.val) :
    luSubmatrixCol r c hrc t.castSucc =
      ⟨t.val, Nat.lt_trans t.isLt (Nat.lt_of_le_of_lt hrc c.isLt)⟩ := by
  simp [luSubmatrixCol]

@[simp, grind =] theorem luSubmatrixCol_last (r c : Fin n) (hrc : r ≤ c) :
    luSubmatrixCol r c hrc (Fin.last r.val) = c := by
  simp [luSubmatrixCol]

/-- The column selection `luSubmatrixCol r c hrc` is strictly increasing whenever `r ≤ c`. -/
theorem strictMono_luSubmatrixCol (r c : Fin n) (hrc : r ≤ c) :
    StrictMono (luSubmatrixCol r c hrc) := by
  intro a b hab
  revert hab
  refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b' ↦ ?_) b
  · exact fun hlt ↦ False.elim (lt_irrefl _ hlt)
  · exact fun hlt ↦ False.elim ((Fin.le_last b'.castSucc).not_gt hlt)
  · intro _
    rw [luSubmatrixCol_castSucc, luSubmatrixCol_last]
    exact Fin.lt_def.mpr (Nat.lt_of_lt_of_le a'.isLt hrc)
  · intro hlt
    rw [luSubmatrixCol_castSucc, luSubmatrixCol_castSucc]
    exact Fin.lt_def.mpr (Fin.castSucc_lt_castSucc_iff.mp hlt)

/-- Restricting `M = L * U` to rows `0, …, r` and columns `0, …, r - 1, c` (`r ≤ c`) produces an
LU factorization of the `(r + 1) × (r + 1)` submatrix. -/
theorem IsLUFactorization.submatrix_luSubmatrixCol {M L U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsLUFactorization M L U) (r c : Fin n) (hrc : r ≤ c) :
    IsLUFactorization
      (M.submatrix (Fin.castLE (Nat.succ_le_of_lt r.isLt)) (luSubmatrixCol r c hrc))
      (L.submatrix (Fin.castLE (Nat.succ_le_of_lt r.isLt))
        (Fin.castLE (Nat.succ_le_of_lt r.isLt)))
      (U.submatrix (Fin.castLE (Nat.succ_le_of_lt r.isLt)) (luSubmatrixCol r c hrc)) := by
  let rowEmb : Fin (r.val + 1) → Fin n := Fin.castLE (Nat.succ_le_of_lt r.isLt)
  let colEmb : Fin (r.val + 1) → Fin n := luSubmatrixCol r c hrc
  refine ⟨h.isUnitLowerTriangular.submatrix (Fin.strictMono_castLE _), ?_, ?_⟩
  · intro i j hji
    have hj_ne : j ≠ Fin.last r.val := ne_of_lt (lt_of_lt_of_le hji (Fin.le_last i))
    obtain ⟨t, rfl⟩ := Fin.eq_castSucc_of_ne_last hj_ne
    have hlt : colEmb t.castSucc < rowEmb i := by
      change (luSubmatrixCol r c hrc t.castSucc).val < i.val
      rw [luSubmatrixCol_castSucc]
      exact hji
    exact h.isUpperTriangular hlt
  · ext i j
    simp only [submatrix_apply, Matrix.mul_apply, h.eq_mul]
    symm
    refine Fintype.sum_of_injective rowEmb (Fin.castLE_injective _) _ _ ?_ (fun _ ↦ rfl)
    intro k hk
    have hkr : r.val + 1 ≤ k.val := by
      by_contra hlt
      exact hk ⟨⟨k.val, Nat.lt_of_not_ge hlt⟩, by ext; rfl⟩
    have hik : rowEmb i < k := Fin.lt_def.mpr (Nat.lt_of_lt_of_le i.isLt hkr)
    rw [h.isUnitLowerTriangular.apply_of_lt hik, zero_mul]

/-- The bottom-right entry of `U.submatrix (Fin.castLE _) (luSubmatrixCol r c hrc)` equals `U r c`.
-/
theorem submatrix_luSubmatrixCol_last_last (U : Matrix (Fin n) (Fin n) ℝ)
    (r c : Fin n) (hrc : r ≤ c) :
    U.submatrix (Fin.castLE (Nat.succ_le_of_lt r.isLt)) (luSubmatrixCol r c hrc)
      (Fin.last r.val) (Fin.last r.val) = U r c := by
  have hr : Fin.castLE (Nat.succ_le_of_lt r.isLt) (Fin.last r.val) = r := by
    ext
    simp
  simp [hr]

/-- Restricting a GENP LU factorization `IsGENPLU M L U` to rows `0, …, r` and columns
`0, …, r - 1, c` (`r ≤ c`) preserves `IsGENPLU`. -/
theorem IsGENPLU.submatrix_luSubmatrixCol {M L U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsGENPLU M L U) (r c : Fin n) (hrc : r ≤ c) :
    (IsGENPLU (M.submatrix (Fin.castLE (Nat.succ_le_of_lt r.isLt)) (luSubmatrixCol r c hrc)))
      (L.submatrix (Fin.castLE (Nat.succ_le_of_lt r.isLt))
        (Fin.castLE (Nat.succ_le_of_lt r.isLt)))
      (U.submatrix (Fin.castLE (Nat.succ_le_of_lt r.isLt)) (luSubmatrixCol r c hrc)) := by
  refine ⟨h.isLUFactorization.submatrix_luSubmatrixCol r c hrc, fun k hk ↦ ?_⟩
  have hk' : k.val < r.val := Nat.lt_of_succ_lt_succ hk
  let t : Fin r.val := ⟨k.val, hk'⟩
  have hk_eq : k = t.castSucc := by ext; rfl
  let k₀ : Fin n := ⟨k.val, Nat.lt_trans hk' r.isLt⟩
  have hrow : Fin.castLE (Nat.succ_le_of_lt r.isLt) k = k₀ := by ext; rfl
  have hcol : luSubmatrixCol r c hrc k = k₀ := by
    rw [hk_eq, luSubmatrixCol_castSucc]
  rw [submatrix_apply, hrow, hcol]
  exact h.pivot_ne_zero (Nat.lt_of_le_of_lt hk' r.isLt)

/-- Under `IsGENPLU M L U`, the `(r + 1) × (r + 1)` submatrix on rows `0, …, r` and columns
`0, …, r - 1, c` (`r ≤ c`) has a unique LU factorization. -/
theorem IsGENPLU.hasUniqueLU_submatrix_luSubmatrixCol {M L U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsGENPLU M L U) (r c : Fin n) (hrc : r ≤ c) :
    (HasUniqueLU (M.submatrix (Fin.castLE (Nat.succ_le_of_lt r.isLt)) (luSubmatrixCol r c hrc))) :=
  (hasUniqueLU_iff_exists_isGENPLU _).mpr ⟨_, _, h.submatrix_luSubmatrixCol r c hrc⟩

/-- Submatrix last-pivot principle: every upper-triangular entry `U r c` (`r ≤ c`) of a GENP LU
factorization of `M` is the last pivot of the `(r + 1) × (r + 1)` submatrix of `M` on rows
`0, …, r` and columns `0, …, r - 1, c`. -/
theorem IsGENPLU.luLastPivot_submatrix_luSubmatrixCol {M L U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsGENPLU M L U) (r c : Fin n) (hrc : r ≤ c) :
    luLastPivot (M.submatrix (Fin.castLE (Nat.succ_le_of_lt r.isLt))
      (luSubmatrixCol r c hrc)) = U r c := by
  rw [(h.submatrix_luSubmatrixCol r c hrc).luLastPivot_eq, submatrix_luSubmatrixCol_last_last]

end SubmatrixLastPivot

/-! ### 5. Higham squared matrices, sign diagonals, Wilkinson's matrix, and submatrix closure -/

section HighamSq

open scoped Matrix.Norms.Elementwise

/-- The `m × m` unit-lower-triangular matrix with `1` on the diagonal, `-1` strictly below the
diagonal, and `0` strictly above the diagonal. -/
def highamLower (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if j < i then -1 else 0

theorem highamLower_def (m : ℕ) :
    highamLower m = Matrix.of fun i j ↦ if i = j then 1 else if j < i then -1 else 0 := rfl

@[simp, grind =] theorem highamLower_apply_diag (m : ℕ) (i : Fin m) :
    highamLower m i i = 1 := by simp [highamLower]

theorem highamLower_apply_of_lt {m : ℕ} {i j : Fin m} (hji : j < i) :
    highamLower m i j = -1 := by simp [highamLower, hji.ne', hji]

theorem highamLower_apply_of_gt {m : ℕ} {i j : Fin m} (hij : i < j) :
    highamLower m i j = 0 := by simp [highamLower, hij.ne, not_lt_of_gt hij]

/-- `highamLower m` is unit lower triangular. -/
theorem isUnitLowerTriangular_highamLower (m : ℕ) : (highamLower m).IsUnitLowerTriangular :=
  ⟨fun _ _ hij ↦ highamLower_apply_of_gt hij, highamLower_apply_diag m⟩

/-- Bordering `highamLower m` by the all-`(-1)` row yields `highamLower (m + 1)`. -/
theorem borderLower_highamLower_neg_one (m : ℕ) :
    borderLower (highamLower m) (-1) = highamLower (m + 1) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · rw [borderLower_last_castSucc, highamLower_apply_of_lt (Fin.castSucc_lt_last j')]; rfl
  · rw [borderLower_castSucc_last, highamLower_apply_of_gt (Fin.castSucc_lt_last i')]
  · simp [highamLower, Fin.castSucc_inj, Fin.castSucc_lt_castSucc_iff]

/-- The integer-indexed kernel `ϕ(k)` giving the entries of `(highamLower m)⁻¹`: `0` for `k < 0`,
`1` for `k = 0`, and `2 ^ (k - 1)` for `k > 0`. -/
noncomputable def highamPhi (k : ℤ) : ℝ :=
  if k < 0 then 0 else if k = 0 then 1 else (2 : ℝ) ^ (k - 1)

theorem highamPhi_def (k : ℤ) :
    highamPhi k = if k < 0 then 0 else if k = 0 then 1 else (2 : ℝ) ^ (k - 1) := rfl

@[simp] theorem highamPhi_of_lt_zero {k : ℤ} (hk : k < 0) : highamPhi k = 0 := by
  simp [highamPhi, hk]

@[simp, grind =] theorem highamPhi_zero : highamPhi 0 = 1 := by simp [highamPhi]

@[simp] theorem highamPhi_of_pos {k : ℤ} (hk : 0 < k) : highamPhi k = (2 : ℝ) ^ (k - 1) := by
  simp [highamPhi, not_lt_of_gt hk, hk.ne']

private theorem sum_highamPhi_fin (m : ℕ) (j : Fin m) :
    (∑ k : Fin m, highamPhi ((k.val : ℤ) - (j.val : ℤ))) = (2 : ℝ) ^ (m - 1 - j.val) := by
  induction m with
  | zero => exact j.elim0
  | succ m' ih =>
    rw [Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · have hzero :
          (∑ k' : Fin m', highamPhi ((k'.castSucc.val : ℤ) - ((Fin.last m').val : ℤ))) = 0 := by
        refine Finset.sum_eq_zero fun k' _ ↦ ?_
        have hlt : (k'.castSucc.val : ℤ) - ((Fin.last m').val : ℤ) < 0 := by
          have := k'.isLt
          rw [Fin.val_last, Fin.val_castSucc]
          omega
        exact highamPhi_of_lt_zero hlt
      rw [hzero, zero_add, sub_self, highamPhi_zero, Fin.val_last, Nat.add_sub_cancel,
        Nat.sub_self, pow_zero]
    · have hprev : (∑ k' : Fin m', highamPhi ((k'.castSucc.val : ℤ) - (j'.castSucc.val : ℤ))) =
          (2 : ℝ) ^ (m' - 1 - j'.val) := ih j'
      have hpos : 0 < ((Fin.last m').val : ℤ) - (j'.castSucc.val : ℤ) := by
        have := j'.isLt
        rw [Fin.val_last, Fin.val_castSucc]
        omega
      have hexp : ((Fin.last m').val : ℤ) - (j'.castSucc.val : ℤ) - 1 =
          ((m' - 1 - j'.val : ℕ) : ℤ) := by
        have := j'.isLt
        rw [Fin.val_last, Fin.val_castSucc]
        omega
      have hnat : m' + 1 - 1 - j'.castSucc.val = (m' - 1 - j'.val) + 1 := by
        have := j'.isLt
        rw [Fin.val_castSucc]
        omega
      rw [hprev, highamPhi_of_pos hpos, hexp, zpow_natCast, hnat, pow_succ]
      ring

/-- Explicit entries of the inverse of `highamLower m`: `(highamLower m)⁻¹ i j =
highamPhi (i - j)`. -/
theorem highamLower_inv_apply (m : ℕ) (i j : Fin m) :
    (highamLower m)⁻¹ i j = highamPhi ((i.val : ℤ) - (j.val : ℤ)) := by
  induction m with
  | zero => exact i.elim0
  | succ m' ih =>
    rw [← borderLower_highamLower_neg_one,
      (isUnitLowerTriangular_highamLower m').borderLower_inv (-1)]
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp
    · simp only [borderLower_last_castSucc, Pi.neg_apply, Pi.one_apply, vecMul, dotProduct]
      have hsum : -∑ k : Fin m', -(1 : ℝ) * (highamLower m')⁻¹ k j' =
          ∑ k : Fin m', highamPhi ((k.val : ℤ) - (j'.val : ℤ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ih k j']
        ring
      have hpos : 0 < ((Fin.last m').val : ℤ) - (j'.castSucc.val : ℤ) := by
        have := j'.isLt
        rw [Fin.val_last, Fin.val_castSucc]
        omega
      have hexp : ((Fin.last m').val : ℤ) - (j'.castSucc.val : ℤ) - 1 =
          ((m' - 1 - j'.val : ℕ) : ℤ) := by
        have := j'.isLt
        rw [Fin.val_last, Fin.val_castSucc]
        omega
      rw [hsum, sum_highamPhi_fin m' j', highamPhi_of_pos hpos, hexp, zpow_natCast]
    · have hlt : (i'.castSucc.val : ℤ) - ((Fin.last m').val : ℤ) < 0 := by
        have := i'.isLt
        rw [Fin.val_last, Fin.val_castSucc]
        omega
      rw [borderLower_castSucc_last, highamPhi_of_lt_zero hlt]
    · rw [borderLower_castSucc_castSucc, ih i' j']
      rfl

/-- Column sums of `(highamLower m)⁻¹`: `(1ᵀ * (highamLower m)⁻¹) i = 2 ^ (m - 1 - i)`. -/
theorem ones_vecMul_highamLower_inv_apply (m : ℕ) (i : Fin m) :
    ((fun _ : Fin m ↦ (1 : ℝ)) ᵥ* (highamLower m)⁻¹) i = (2 : ℝ) ^ (m - 1 - i.val) := by
  simp only [vecMul, dotProduct, one_mul, highamLower_inv_apply]
  exact sum_highamPhi_fin m i

/-- The geometric border column `(1, 2, …, 2 ^ (m - 1))ᵀ` of a Higham squared matrix. -/
def highamUpperCol (m : ℕ) : Fin m → ℝ :=
  fun i ↦ (2 : ℝ) ^ i.val

theorem highamUpperCol_def (m : ℕ) : highamUpperCol m = fun i ↦ (2 : ℝ) ^ i.val :=
  rfl

@[simp, grind =] theorem highamUpperCol_apply (m : ℕ) (i : Fin m) :
    highamUpperCol m i = (2 : ℝ) ^ i.val :=
  rfl

/-- Geometric sum identity `-∑_{i=0}^{m-1} 2^i + 2^m = 1` for `highamUpperCol m`. -/
theorem neg_one_dotProduct_highamUpperCol_add_two_pow (m : ℕ) :
    (fun _ : Fin m ↦ (-1 : ℝ)) ⬝ᵥ highamUpperCol m + (2 : ℝ) ^ m = 1 := by
  induction m with
  | zero => simp [dotProduct]
  | succ m' ih =>
    simp only [dotProduct, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last,
      highamUpperCol_apply, pow_succ] at ih ⊢
    linarith

/-- Multiplying `highamLower m` by `highamUpperCol m` produces the all-ones vector. -/
theorem highamLower_mulVec_highamUpperCol (m : ℕ) :
    highamLower m *ᵥ highamUpperCol m = fun _ ↦ 1 := by
  induction m with
  | zero =>
    ext i
    exact i.elim0
  | succ m' ih =>
    ext i
    rw [← borderLower_highamLower_neg_one]
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, borderLower_last_castSucc,
        borderLower_last_last, one_mul, highamUpperCol_apply, Fin.val_last]
      simpa [dotProduct] using neg_one_dotProduct_highamUpperCol_add_two_pow m'
    · simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, borderLower_castSucc_castSucc,
        borderLower_castSucc_last, zero_mul, add_zero]
      exact congrFun ih i'

/-- The `(m + 1) × (m + 1)` matrix constructed from an `m × m` matrix `U_hat` via the Higham
squared block-LU parameterization `borderLower (highamLower m) (-1) * borderUpper U_hat
(highamUpperCol m) (2 ^ m)`. -/
def highamSqMatrix {m : ℕ} (U_hat : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  borderLower (highamLower m) (-1) * borderUpper U_hat (highamUpperCol m) ((2 : ℝ) ^ m)

theorem highamSqMatrix_def {m : ℕ} (U_hat : Matrix (Fin m) (Fin m) ℝ) :
    highamSqMatrix U_hat =
      borderLower (highamLower m) (-1) * borderUpper U_hat (highamUpperCol m) ((2 : ℝ) ^ m) :=
  rfl

@[simp, grind =] theorem highamSqMatrix_castSucc_castSucc {m : ℕ}
    (U_hat : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    highamSqMatrix U_hat i.castSucc j.castSucc = (highamLower m * U_hat) i j := by
  simp [highamSqMatrix]

@[simp, grind =] theorem highamSqMatrix_castSucc_last {m : ℕ}
    (U_hat : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    highamSqMatrix U_hat i.castSucc (Fin.last m) = 1 := by
  rw [highamSqMatrix_def, borderLower_mul_borderUpper_castSucc_last,
    highamLower_mulVec_highamUpperCol]

@[simp, grind =] theorem highamSqMatrix_last_castSucc {m : ℕ}
    (U_hat : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    highamSqMatrix U_hat (Fin.last m) j.castSucc =
      -(((fun _ : Fin m ↦ (1 : ℝ)) ᵥ* U_hat) j) := by
  rw [highamSqMatrix_def, borderLower_mul_borderUpper_last_castSucc]
  change (-(fun _ : Fin m ↦ (1 : ℝ)) ᵥ* U_hat) j = _
  rw [neg_vecMul, Pi.neg_apply]

@[simp, grind =] theorem highamSqMatrix_last_last {m : ℕ} (U_hat : Matrix (Fin m) (Fin m) ℝ) :
    highamSqMatrix U_hat (Fin.last m) (Fin.last m) = 1 := by
  rw [highamSqMatrix_def, borderLower_mul_borderUpper_last_last]
  exact neg_one_dotProduct_highamUpperCol_add_two_pow m

/-- Every entry in the last column of `highamSqMatrix U_hat` equals `1`. -/
theorem highamSqMatrix_apply_last {m : ℕ} (U_hat : Matrix (Fin m) (Fin m) ℝ) (i : Fin (m + 1)) :
    highamSqMatrix U_hat i (Fin.last m) = 1 :=
  Fin.lastCases (highamSqMatrix_last_last U_hat) (highamSqMatrix_castSucc_last U_hat) i

@[simp, grind =] theorem highamSqMatrix_submatrix_castSucc {m : ℕ}
    (U_hat : Matrix (Fin m) (Fin m) ℝ) :
    (highamSqMatrix U_hat).submatrix Fin.castSucc Fin.castSucc = highamLower m * U_hat := by
  ext i j
  simp

/-- The determinant of `highamSqMatrix U_hat` equals `U_hat.det * 2 ^ m`. -/
theorem det_highamSqMatrix {m : ℕ} (U_hat : Matrix (Fin m) (Fin m) ℝ) :
    (highamSqMatrix U_hat).det = U_hat.det * (2 : ℝ) ^ m :=
  det_borderLower_mul_borderUpper (isUnitLowerTriangular_highamLower m) (-1) U_hat
    (highamUpperCol m) ((2 : ℝ) ^ m)

/-- `highamSqMatrix U_hat` is invertible if and only if `U_hat` is invertible. -/
theorem isUnit_highamSqMatrix_iff {m : ℕ} (U_hat : Matrix (Fin m) (Fin m) ℝ) :
    IsUnit (highamSqMatrix U_hat) ↔ IsUnit U_hat := by
  rw [highamSqMatrix_def, isUnit_borderLower_mul_borderUpper_iff
    (isUnitLowerTriangular_highamLower m)]
  exact and_iff_left (pow_ne_zero m two_ne_zero)

/-- When `U_hat` is an invertible upper-triangular matrix, `highamSqMatrix U_hat` has GENP LU
factorization `(borderLower (highamLower m) (-1), borderUpper U_hat (highamUpperCol m) (2 ^ m))`.
-/
theorem isGENPLU_highamSqMatrix {m : ℕ} {U_hat : Matrix (Fin m) (Fin m) ℝ}
    (hU : U_hat.IsUpperTriangular) (hU_unit : IsUnit U_hat) :
    (IsGENPLU (highamSqMatrix U_hat)) (borderLower (highamLower m) (-1))
      (borderUpper U_hat (highamUpperCol m) ((2 : ℝ) ^ m)) :=
  isGENPLU_borderLower_mul_borderUpper (isUnitLowerTriangular_highamLower m) (-1) hU hU_unit
    (highamUpperCol m) ((2 : ℝ) ^ m)

/-- When `U_hat` is an invertible upper-triangular matrix, `highamSqMatrix U_hat` has last pivot
`2 ^ m`. -/
theorem luLastPivot_highamSqMatrix {m : ℕ} {U_hat : Matrix (Fin m) (Fin m) ℝ}
    (hU : U_hat.IsUpperTriangular) (hU_unit : IsUnit U_hat) :
    (luLastPivot (highamSqMatrix U_hat)) = (2 : ℝ) ^ m := by
  rw [(isGENPLU_highamSqMatrix hU hU_unit).luLastPivot_eq, borderUpper_last_last]

/-- An `(m + 1) × (m + 1)` real matrix `A` is an unpermuted Higham squared matrix (with `P = D =
I`) if `A = highamSqMatrix U_hat` for an invertible upper-triangular `U_hat` satisfying the
max-norm bounds `‖highamLower m * U_hat‖ ≤ 1` and `‖1ᵀ * U_hat‖ ≤ 1`. -/
def IsUnpermutedHighamSqMatrix {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Prop :=
  ∃ U_hat : Matrix (Fin m) (Fin m) ℝ,
    U_hat.IsUpperTriangular ∧ IsUnit U_hat ∧
      ‖highamLower m * U_hat‖ ≤ 1 ∧
      ‖(fun _ : Fin m ↦ (1 : ℝ)) ᵥ* U_hat‖ ≤ 1 ∧
      A = highamSqMatrix U_hat

theorem isUnpermutedHighamSqMatrix_def {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    IsUnpermutedHighamSqMatrix A ↔
      ∃ U_hat : Matrix (Fin m) (Fin m) ℝ,
        U_hat.IsUpperTriangular ∧ IsUnit U_hat ∧
          ‖highamLower m * U_hat‖ ≤ 1 ∧
          ‖(fun _ : Fin m ↦ (1 : ℝ)) ᵥ* U_hat‖ ≤ 1 ∧
          A = highamSqMatrix U_hat :=
  Iff.rfl

/-- The parameterization `U_hat ↦ highamSqMatrix U_hat` is injective. -/
theorem highamSqMatrix_injective {m : ℕ} : Function.Injective (@highamSqMatrix m) := by
  intro U₁ U₂ h
  have hsub := congrArg (fun X ↦ X.submatrix Fin.castSucc Fin.castSucc) h
  rw [highamSqMatrix_submatrix_castSucc, highamSqMatrix_submatrix_castSucc] at hsub
  calc
    U₁ = (highamLower m)⁻¹ * (highamLower m * U₁) := by
      rw [← Matrix.mul_assoc, (isUnitLowerTriangular_highamLower m).inv_mul, Matrix.one_mul]
    _ = (highamLower m)⁻¹ * (highamLower m * U₂) := by rw [hsub]
    _ = U₂ := by
      rw [← Matrix.mul_assoc, (isUnitLowerTriangular_highamLower m).inv_mul, Matrix.one_mul]

@[simp] theorem highamSqMatrix_isUnpermutedHighamSqMatrix_iff {m : ℕ}
    (U_hat : Matrix (Fin m) (Fin m) ℝ) :
    (IsUnpermutedHighamSqMatrix (highamSqMatrix U_hat)) ↔
      U_hat.IsUpperTriangular ∧ IsUnit U_hat ∧
        ‖highamLower m * U_hat‖ ≤ 1 ∧
        ‖(fun _ : Fin m ↦ (1 : ℝ)) ᵥ* U_hat‖ ≤ 1 := by
  rw [isUnpermutedHighamSqMatrix_def]
  constructor
  · rintro ⟨U', hU', hunit, hLU, h1U, heq⟩
    obtain rfl := highamSqMatrix_injective heq.symm
    exact ⟨hU', hunit, hLU, h1U⟩
  · rintro ⟨hU, hunit, hLU, h1U⟩
    exact ⟨U_hat, hU, hunit, hLU, h1U, rfl⟩

/-- Every unpermuted Higham squared matrix is invertible. -/
theorem IsUnpermutedHighamSqMatrix.isUnit {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : IsUnpermutedHighamSqMatrix A) : IsUnit A := by
  obtain ⟨U_hat, _, hunit, _, _, rfl⟩ := hA
  exact (isUnit_highamSqMatrix_iff U_hat).mpr hunit

/-- Every unpermuted Higham squared matrix has elementwise maximum norm equal to `1`. -/
theorem IsUnpermutedHighamSqMatrix.maxNorm_eq_one {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsUnpermutedHighamSqMatrix A) :
    ‖A‖ = 1 := by
  obtain ⟨U_hat, _, _, hLU, h1U, rfl⟩ := hA
  refine le_antisymm ?_ ?_
  · rw [Matrix.norm_le_iff zero_le_one]
    intro i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp
    · rw [highamSqMatrix_last_castSucc, norm_neg]
      exact (norm_le_pi_norm ((fun _ : Fin m ↦ (1 : ℝ)) ᵥ* U_hat) j').trans h1U
    · simp
    · rw [highamSqMatrix_castSucc_castSucc]
      exact (Matrix.norm_apply_le_norm (highamLower m * U_hat)).trans hLU
  · calc
      (1 : ℝ) = ‖(1 : ℝ)‖ := norm_one.symm
      _ = ‖highamSqMatrix U_hat (Fin.last m) (Fin.last m)‖ := by rw [highamSqMatrix_last_last]
      _ ≤ ‖highamSqMatrix U_hat‖ := Matrix.norm_apply_le_norm (highamSqMatrix U_hat)

/-- Under the Higham squared norm bounds `‖highamLower (m' + 1) * U_hat‖ ≤ 1` and
`‖1ᵀ * U_hat‖ ≤ 1`, the trailing diagonal entry of `U_hat` satisfies
`|U_hat (Fin.last m') (Fin.last m')| ≤ 1`. -/
theorem abs_diag_last_le_one {m' : ℕ} {U_hat : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ}
    (hLU : ‖highamLower (m' + 1) * U_hat‖ ≤ 1)
    (h1U : ‖(fun _ : Fin (m' + 1) ↦ (1 : ℝ)) ᵥ* U_hat‖ ≤ 1) :
    |U_hat (Fin.last m') (Fin.last m')| ≤ 1 := by
  let r : Fin (m' + 1) := Fin.last m'
  have hsum : (highamLower (m' + 1) * U_hat) r r +
      ((fun _ : Fin (m' + 1) ↦ (1 : ℝ)) ᵥ* U_hat) r = 2 * U_hat r r := by
    simp only [Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_castSucc, r,
      highamLower_apply_diag, one_mul]
    have hneg : (∑ k : Fin m', highamLower (m' + 1) (Fin.last m') k.castSucc *
        U_hat k.castSucc (Fin.last m')) =
        -∑ k : Fin m', U_hat k.castSucc (Fin.last m') := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [highamLower_apply_of_lt (Fin.castSucc_lt_last k), neg_one_mul]
    rw [hneg]
    ring
  have hb₁ : |(highamLower (m' + 1) * U_hat) r r| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (Matrix.norm_apply_le_norm (highamLower (m' + 1) * U_hat)).trans hLU
  have hb₂ : |((fun _ : Fin (m' + 1) ↦ (1 : ℝ)) ᵥ* U_hat) r| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm ((fun _ : Fin (m' + 1) ↦ (1 : ℝ)) ᵥ* U_hat) r).trans h1U
  rw [abs_le] at hb₁ hb₂ ⊢
  constructor <;> linarith

/-- A square real matrix `D` is a `±1` sign-diagonal matrix if `D = Matrix.diagonal d` for some
vector `d` with `d i = 1 ∨ d i = -1` at every coordinate. -/
def IsSignDiagonal {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ d : Fin n → ℝ, (∀ i, d i = 1 ∨ d i = -1) ∧ D = Matrix.diagonal d

theorem isSignDiagonal_def {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    IsSignDiagonal D ↔ ∃ d : Fin n → ℝ, (∀ i, d i = 1 ∨ d i = -1) ∧ D = Matrix.diagonal d :=
  Iff.rfl

/-- Every sign-diagonal matrix is involutive: `D * D = 1`. -/
theorem IsSignDiagonal.mul_self_eq_one {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsSignDiagonal D) : D * D = 1 := by
  obtain ⟨d, hd, rfl⟩ := hD
  rw [diagonal_mul_diagonal]
  have hsq : (fun i ↦ d i * d i) = fun _ ↦ 1 := by
    ext i
    rcases hd i with h | h <;> simp [h]
  rw [hsq, diagonal_one]

/-- Every sign-diagonal matrix is symmetric. -/
theorem IsSignDiagonal.transpose_eq {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsSignDiagonal D) : Dᵀ = D := by
  obtain ⟨d, _, rfl⟩ := hD
  exact diagonal_transpose d

/-- Every sign-diagonal matrix is invertible. -/
theorem IsSignDiagonal.isUnit {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsSignDiagonal D) : IsUnit D :=
  IsUnit.of_mul_eq_one D hD.mul_self_eq_one

private theorem IsSignDiagonal.norm_mul_le {n k : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsSignDiagonal D) (A : Matrix (Fin n) (Fin k) ℝ) : ‖D * A‖ ≤ ‖A‖ := by
  obtain ⟨d, hd, rfl⟩ := hD
  rw [Matrix.norm_le_iff (norm_nonneg A)]
  intro i j
  rw [diagonal_mul, norm_mul]
  have hd_norm : ‖d i‖ = 1 := by
    rcases hd i with h | h <;> simp [h]
  rw [hd_norm, one_mul]
  exact Matrix.norm_apply_le_norm A

/-- Left multiplication by a sign-diagonal matrix preserves the elementwise maximum norm. -/
theorem IsSignDiagonal.norm_mul {n k : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsSignDiagonal D) (A : Matrix (Fin n) (Fin k) ℝ) : ‖D * A‖ = ‖A‖ := by
  refine le_antisymm (hD.norm_mul_le A) ?_
  calc
    ‖A‖ = ‖D * (D * A)‖ := by rw [← Matrix.mul_assoc, hD.mul_self_eq_one, Matrix.one_mul]
    _ ≤ ‖D * A‖ := hD.norm_mul_le (D * A)

/-- Right multiplication by a sign-diagonal matrix preserves the elementwise maximum norm. -/
theorem IsSignDiagonal.norm_mul_right {k n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsSignDiagonal D) (A : Matrix (Fin k) (Fin n) ℝ) : ‖A * D‖ = ‖A‖ := by
  rw [← norm_transpose, transpose_mul, hD.transpose_eq, hD.norm_mul, norm_transpose]

/-- Wilkinson's `n × n` maximum partial-pivoting growth matrix, with `1` on the diagonal and in the
last column, `-1` strictly below the diagonal, and `0` strictly above the diagonal outside the last
column. -/
def wilkinsonGrowthMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j ∨ j.val + 1 = n then 1 else if j < i then -1 else 0

theorem wilkinsonGrowthMatrix_def (n : ℕ) :
    wilkinsonGrowthMatrix n =
      Matrix.of fun i j ↦ if i = j ∨ j.val + 1 = n then 1 else if j < i then -1 else 0 := rfl

theorem wilkinsonGrowthMatrix_apply (n : ℕ) (i j : Fin n) :
    wilkinsonGrowthMatrix n i j =
      if i = j ∨ j.val + 1 = n then 1 else if j < i then -1 else 0 := rfl

@[simp, grind =] theorem wilkinsonGrowthMatrix_apply_diag (n : ℕ) (i : Fin n) :
    wilkinsonGrowthMatrix n i i = 1 := by simp [wilkinsonGrowthMatrix]

@[simp, grind =] theorem wilkinsonGrowthMatrix_apply_last (m : ℕ) (i : Fin (m + 1)) :
    wilkinsonGrowthMatrix (m + 1) i (Fin.last m) = 1 := by simp [wilkinsonGrowthMatrix]

theorem wilkinsonGrowthMatrix_apply_of_lt {n : ℕ} {i j : Fin n} (hji : j < i)
    (hj : j.val + 1 ≠ n) : wilkinsonGrowthMatrix n i j = -1 := by
  simp [wilkinsonGrowthMatrix, hji.ne', hj, hji]

theorem wilkinsonGrowthMatrix_apply_of_gt {n : ℕ} {i j : Fin n} (hij : i < j)
    (hj : j.val + 1 ≠ n) : wilkinsonGrowthMatrix n i j = 0 := by
  simp [wilkinsonGrowthMatrix, hij.ne, hj, not_lt_of_gt hij]

/-- Wilkinson's `(m + 1) × (m + 1)` growth matrix equals `highamSqMatrix 1`. -/
theorem wilkinsonGrowthMatrix_succ_eq_highamSqMatrix_one (m : ℕ) :
    wilkinsonGrowthMatrix (m + 1) = highamSqMatrix (1 : Matrix (Fin m) (Fin m) ℝ) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · have hj : j'.castSucc.val + 1 ≠ m + 1 := by
      have := j'.isLt
      rw [Fin.val_castSucc]
      omega
    rw [wilkinsonGrowthMatrix_apply_of_lt (Fin.castSucc_lt_last j') hj,
      highamSqMatrix_last_castSucc, vecMul_one]
  · simp
  · have hj : (j' : ℕ) ≠ m := j'.isLt.ne
    rw [highamSqMatrix_castSucc_castSucc, Matrix.mul_one]
    simp [wilkinsonGrowthMatrix_apply, highamLower_def, hj, Fin.castSucc_inj,
      Fin.castSucc_lt_castSucc_iff]

/-- Wilkinson's `(m + 1) × (m + 1)` growth matrix is an unpermuted Higham squared matrix. -/
theorem isUnpermutedHighamSqMatrix_wilkinsonGrowthMatrix (m : ℕ) :
    (IsUnpermutedHighamSqMatrix (wilkinsonGrowthMatrix (m + 1))) := by
  rw [wilkinsonGrowthMatrix_succ_eq_highamSqMatrix_one,
    highamSqMatrix_isUnpermutedHighamSqMatrix_iff]
  refine ⟨blockTriangular_one, isUnit_one, ?_, ?_⟩
  · rw [Matrix.mul_one, Matrix.norm_le_iff zero_le_one]
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [highamLower_apply_of_gt hij]
    · simp
    · simp [highamLower_apply_of_lt hji]
  · rw [vecMul_one, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    simp

/-- Submatrix restriction of a Higham squared matrix: for any `r : Fin (m + 1)` and upper-triangular
`U_hat`, the `(r + 1) × (r + 1)` submatrix of `highamSqMatrix U_hat` on rows `0, …, r` and columns
`0, …, r - 1, m` equals `highamSqMatrix` applied to the leading `r × r` submatrix of `U_hat`. -/
theorem submatrix_highamSqMatrix_luSubmatrixCol {m : ℕ} {U_hat : Matrix (Fin m) (Fin m) ℝ}
    (hU : U_hat.IsUpperTriangular) (r : Fin (m + 1)) :
    (highamSqMatrix U_hat).submatrix
      (Fin.castLE (Nat.succ_le_of_lt r.isLt))
      (luSubmatrixCol r (Fin.last m) (Fin.le_last r)) =
      highamSqMatrix (U_hat.submatrix
        (Fin.castLE (Nat.le_of_lt_succ r.isLt))
        (Fin.castLE (Nat.le_of_lt_succ r.isLt))) := by
  let rowEmb : Fin (r.val + 1) → Fin (m + 1) := Fin.castLE (Nat.succ_le_of_lt r.isLt)
  let colEmb : Fin (r.val + 1) → Fin (m + 1) := luSubmatrixCol r (Fin.last m) (Fin.le_last r)
  let leadEmb : Fin r.val → Fin m := Fin.castLE (Nat.le_of_lt_succ r.isLt)
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · change highamSqMatrix U_hat (rowEmb (Fin.last r.val)) (colEmb (Fin.last r.val)) = _
    have hcol : colEmb (Fin.last r.val) = Fin.last m := luSubmatrixCol_last _ _ _
    rw [hcol, highamSqMatrix_apply_last, highamSqMatrix_last_last]
  · change highamSqMatrix U_hat (rowEmb (Fin.last r.val)) (colEmb j'.castSucc) = _
    have hrow : rowEmb (Fin.last r.val) = r := by ext; simp [rowEmb]
    have hcol : colEmb j'.castSucc = (leadEmb j').castSucc := by
      ext
      simp [colEmb, leadEmb]
    rw [hrow, hcol, highamSqMatrix_last_castSucc]
    simp only [vecMul, dotProduct, one_mul, submatrix_apply]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ r.isLt) with hrm | hrm
    · have hr_eq : r = Fin.last m := Fin.ext hrm
      have hlhs : highamSqMatrix U_hat r (leadEmb j').castSucc =
          highamSqMatrix U_hat (Fin.last m) (leadEmb j').castSucc :=
        congrFun (congrArg (highamSqMatrix U_hat) hr_eq) (leadEmb j').castSucc
      rw [hlhs, highamSqMatrix_last_castSucc]
      simp only [vecMul, dotProduct, one_mul, neg_inj]
      symm
      refine Fintype.sum_of_injective leadEmb (Fin.castLE_injective _) _ _ ?_ (fun _ ↦ rfl)
      intro k hk
      exact False.elim (hk ⟨⟨k.val, hrm.symm ▸ k.isLt⟩, by ext; rfl⟩)
    · let r₀ : Fin m := ⟨r.val, hrm⟩
      have hr_eq : r = r₀.castSucc := Fin.ext rfl
      have hlhs : highamSqMatrix U_hat r (leadEmb j').castSucc =
          highamSqMatrix U_hat r₀.castSucc (leadEmb j').castSucc :=
        congrFun (congrArg (highamSqMatrix U_hat) hr_eq) (leadEmb j').castSucc
      rw [hlhs, highamSqMatrix_castSucc_castSucc, Matrix.mul_apply, ← Finset.sum_neg_distrib]
      symm
      refine Fintype.sum_of_injective leadEmb (Fin.castLE_injective _) _ _ ?_ ?_
      · intro k hk
        have hkr : r.val ≤ k.val := by
          by_contra hlt
          exact hk ⟨⟨k.val, Nat.lt_of_not_ge hlt⟩, by ext; rfl⟩
        have hjk : leadEmb j' < k := by
          rw [Fin.lt_def]
          exact Nat.lt_of_lt_of_le j'.isLt hkr
        have hzero : U_hat k (leadEmb j') = 0 := hU hjk
        rw [hzero, mul_zero]
      · intro s
        by_cases hjs : leadEmb j' < leadEmb s
        · have hzero : U_hat (leadEmb s) (leadEmb j') = 0 := hU hjs
          change -U_hat (leadEmb s) (leadEmb j') = _
          rw [hzero, neg_zero, mul_zero]
        · have hsr₀ : leadEmb s < r₀ := by
            have hsj : s.val ≤ j'.val := not_lt.mp (Fin.lt_def.not.mp hjs)
            rw [Fin.lt_def]
            exact Nat.lt_of_le_of_lt hsj j'.isLt
          change -U_hat (leadEmb s) (leadEmb j') = _
          rw [highamLower_apply_of_lt hsr₀, neg_one_mul]
  · change highamSqMatrix U_hat (rowEmb i'.castSucc) (colEmb (Fin.last r.val)) = _
    have hcol : colEmb (Fin.last r.val) = Fin.last m := luSubmatrixCol_last _ _ _
    rw [hcol, highamSqMatrix_apply_last, highamSqMatrix_castSucc_last]
  · change highamSqMatrix U_hat (rowEmb i'.castSucc) (colEmb j'.castSucc) = _
    have hrow : rowEmb i'.castSucc = (leadEmb i').castSucc := by ext; rfl
    have hcol : colEmb j'.castSucc = (leadEmb j').castSucc := by
      ext
      simp [colEmb, leadEmb]
    rw [hrow, hcol, highamSqMatrix_castSucc_castSucc, highamSqMatrix_castSucc_castSucc,
      Matrix.mul_apply, Matrix.mul_apply]
    symm
    refine Fintype.sum_of_injective leadEmb (Fin.castLE_injective _) _ _ ?_ ?_
    · intro k hk
      have hkr : r.val ≤ k.val := by
        by_contra hlt
        exact hk ⟨⟨k.val, Nat.lt_of_not_ge hlt⟩, by ext; rfl⟩
      have hik : leadEmb i' < k := Fin.lt_def.mpr (Nat.lt_of_lt_of_le i'.isLt hkr)
      rw [highamLower_apply_of_gt hik, zero_mul]
    · intro s
      have heq_iff : leadEmb i' = leadEmb s ↔ i' = s := (Fin.castLE_injective _).eq_iff
      have hlt_iff : leadEmb s < leadEmb i' ↔ s < i' :=
        (Fin.strictMono_castLE _).lt_iff_lt
      simp only [submatrix_apply, highamLower_def, of_apply, heq_iff, hlt_iff]
      rfl

/-- If `highamSqMatrix U_hat` is an unpermuted Higham squared matrix, then for every
`r : Fin (m + 1)` the Higham squared matrix built from the leading `r × r` submatrix of `U_hat` is
also an unpermuted Higham squared matrix. -/
theorem IsUnpermutedHighamSqMatrix.highamSqMatrix_submatrix {m : ℕ}
    {U_hat : Matrix (Fin m) (Fin m) ℝ}
    (hA : (IsUnpermutedHighamSqMatrix (highamSqMatrix U_hat))) (r : Fin (m + 1)) :
    IsUnpermutedHighamSqMatrix (highamSqMatrix (U_hat.submatrix
      (Fin.castLE (Nat.le_of_lt_succ r.isLt))
      (Fin.castLE (Nat.le_of_lt_succ r.isLt)))) := by
  have hnorm_one : ‖highamSqMatrix U_hat‖ = 1 := hA.maxNorm_eq_one
  obtain ⟨hU, hU_unit, _, _⟩ := (highamSqMatrix_isUnpermutedHighamSqMatrix_iff U_hat).mp hA
  let leadEmb : Fin r.val → Fin m := Fin.castLE (Nat.le_of_lt_succ r.isLt)
  let U' : Matrix (Fin r.val) (Fin r.val) ℝ := U_hat.submatrix leadEmb leadEmb
  have hU'_upper : U'.IsUpperTriangular :=
    hU.submatrix_of_strictMono (Fin.strictMono_castLE _)
  have hU'_unit : IsUnit U' := by
    have hdet : U_hat.det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det U_hat).mp hU_unit)
    rw [det_of_isUpperTriangular hU] at hdet
    rw [isUnit_iff_isUnit_det, det_of_isUpperTriangular hU'_upper, isUnit_iff_ne_zero]
    refine Finset.prod_ne_zero_iff.mpr fun s _ ↦ ?_
    exact (Finset.prod_ne_zero_iff.mp hdet) (leadEmb s) (Finset.mem_univ _)
  have hsub := submatrix_highamSqMatrix_luSubmatrixCol hU r
  rw [highamSqMatrix_isUnpermutedHighamSqMatrix_iff]
  refine ⟨hU'_upper, hU'_unit, ?_, ?_⟩
  · rw [Matrix.norm_le_iff zero_le_one]
    intro i' j'
    have hentry : (highamLower r.val * U') i' j' =
        highamSqMatrix U_hat (Fin.castLE (Nat.succ_le_of_lt r.isLt) i'.castSucc)
          (luSubmatrixCol r (Fin.last m) (Fin.le_last r) j'.castSucc) := by
      have h := congrFun (congrFun hsub i'.castSucc) j'.castSucc
      simpa [U'] using h.symm
    rw [hentry, ← hnorm_one]
    exact Matrix.norm_apply_le_norm (highamSqMatrix U_hat)
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j'
    have hentry : -(((fun _ : Fin r.val ↦ (1 : ℝ)) ᵥ* U') j') =
        highamSqMatrix U_hat (Fin.castLE (Nat.succ_le_of_lt r.isLt) (Fin.last r.val))
          (luSubmatrixCol r (Fin.last m) (Fin.le_last r) j'.castSucc) := by
      have h := congrFun (congrFun hsub (Fin.last r.val)) j'.castSucc
      simpa [U'] using h.symm
    rw [← norm_neg, hentry, ← hnorm_one]
    exact Matrix.norm_apply_le_norm (highamSqMatrix U_hat)

end HighamSq

end Papers.arxiv_2406_00737
