module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ['Hideto Nakashima'], "An example of
   homogeneous cones whose basic relative invariant has maximal degree", arXiv:2405.09089 (v1),
   https://arxiv.org/abs/2405.09089. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09089.DegreeAlgorithm
public import Papers.arxiv_2405_09089.RankThreeDuality
public import Papers.arxiv_2405_09089.RankThreeZero
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Classification of Degrees for Irreducible Homogeneous Cones of Rank 3

This module formalizes Proposition 4.5 and its four-case proof in Section 4.2 of Hideto
Nakashima (arXiv:2405.09089v1, lines 1104–1301), proved under standard Lean axioms:

## Main declarations

- `rank3DimMat`, `nakashimaDegrees_rank3DimMat_eq`, `nakashimaDegrees_rank3DimMat_lt`,
  `nakashimaDegrees_rank3DimMat_zero_left`, `nakashimaDegrees_rank3DimMat_zero_mid`: exact
  evaluations of Nakashima's degree vector `(d₁, d₂, d₃)` across all rank-3 structure-constant
  configurations.
- `isSymmetricCone_rank3System_eq`, `isSymmetricCone_of_rank3_eq_dims`: self-duality
  (`IsSymmetricCone`) of every rank-3 homogeneous cone with equal positive structure constants
  `(d₃₂, d₂₁, d₃₁) = (n, n, n)`.
- `rank3DualSystemOfPos`, `rank3DualIsoOfPos`, `rank3DualIsoOfPos_image_dualCone`: linear
  equivalence between `dualCone S.ambientInner S.cone` and `(rank3DualSystemOfPos S).cone` for any
  rank-3 Ishi system with positive structure constants.
- `Rank3PrimalDualDegrees`, `prop_4_5_case1`, `prop_4_5_case2`, `prop_4_5_case3`,
  `prop_4_5_case4`, `prop_4_5_classification`: Proposition 4.5 classifying `(d₁, d₂, d₃)` and
  `(d₁*, d₂*, d₃*)` across all four exhaustive cases for irreducible rank-3 homogeneous cones.

## Formalization Notes

None in Proposition 4.5 (see `RankThreeCaseTwo.lean` and `README.md#formalization-notes` for line
1338).
-/

public section

namespace Papers.arxiv_2405_09089

open Matrix
open scoped BigOperators Matrix

/-! ### Section 1: Combinatorial Degree Evaluations for Rank-3 Structure Matrices -/

section CombinatorialRank3

private lemma fin3_ind {motive : Fin 3 → Prop}
    (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) (i : Fin 3) : motive i := by
  rcases i with ⟨_ | _ | _ | i, hi⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

/-- Rank-3 strictly lower-triangular structure-constant matrix with
`(d₃₂, d₂₁, d₃₁) = (r, s, n)`. -/
@[expose] def rank3DimMat (r s n : ℕ) (k j : Fin 3) : ℕ :=
  match k, j with
  | ⟨1, _⟩, ⟨0, _⟩ => s
  | ⟨2, _⟩, ⟨0, _⟩ => n
  | ⟨2, _⟩, ⟨1, _⟩ => r
  | _, _ => 0

@[simp]
theorem rank3DimMat_10 (r s n : ℕ) : rank3DimMat r s n 1 0 = s := rfl

@[simp]
theorem rank3DimMat_20 (r s n : ℕ) : rank3DimMat r s n 2 0 = n := rfl

@[simp]
theorem rank3DimMat_21 (r s n : ℕ) : rank3DimMat r s n 2 1 = r := rfl

/-- Identification of `S.dimMat` with `rank3DimMat` for any `S : IshiSystem 3`. -/
theorem IshiSystem.dimMat_eq_rank3DimMat (S : IshiSystem 3) :
    S.dimMat =
      rank3DimMat (S.dim 2 1 (by decide)) (S.dim 1 0 (by decide)) (S.dim 2 0 (by decide)) := by
  ext k j
  cases k using fin3_ind <;> cases j using fin3_ind
  · exact S.dimMat_of_le (by decide)
  · exact S.dimMat_of_le (by decide)
  · exact S.dimMat_of_le (by decide)
  · exact S.dimMat_of_lt (by decide)
  · exact S.dimMat_of_le (by decide)
  · exact S.dimMat_of_le (by decide)
  · exact S.dimMat_of_lt (by decide)
  · exact S.dimMat_of_lt (by decide)
  · exact S.dimMat_of_le (by decide)

private lemma nakashimaEps_rank3_10 (d : Fin 3 → Fin 3 → ℕ) :
    nakashimaEps d 1 0 = if 0 < d 1 0 then 1 else 0 := by
  rw [nakashimaEps_def, nakashimaL_final_eq_sub_sum d (by decide : (0 : Fin 3) < 1)]
  have hemp : Finset.univ.filter (fun k : Fin 3 ↦ (0 : Fin 3) < k ∧ k < 1) = ∅ := by
    ext k; cases k using fin3_ind <;> decide
  rw [hemp, Finset.sum_empty, sub_zero]
  have hlt : (0 : Fin 3) < 1 := by decide
  simp only [hlt, true_and, Nat.cast_pos]

private lemma nakashimaEps_rank3_21 (d : Fin 3 → Fin 3 → ℕ) :
    nakashimaEps d 2 1 = if 0 < d 2 1 then 1 else 0 := by
  rw [nakashimaEps_def, nakashimaL_final_eq_sub_sum d (by decide : (1 : Fin 3) < 2)]
  have hemp : Finset.univ.filter (fun k : Fin 3 ↦ (1 : Fin 3) < k ∧ k < 2) = ∅ := by
    ext k; cases k using fin3_ind <;> decide
  rw [hemp, Finset.sum_empty, sub_zero]
  have hlt : (1 : Fin 3) < 2 := by decide
  simp only [hlt, true_and, Nat.cast_pos]

private lemma nakashimaEps_rank3_20 (d : Fin 3 → Fin 3 → ℕ) :
    nakashimaEps d 2 0 = if nakashimaEps d 1 0 * d 2 1 < d 2 0 then 1 else 0 := by
  rw [nakashimaEps_def, nakashimaL_final_eq_sub_sum d (by decide : (0 : Fin 3) < 2)]
  have hsing : Finset.univ.filter (fun k : Fin 3 ↦ (0 : Fin 3) < k ∧ k < 2) = {1} := by
    ext k; cases k using fin3_ind <;> decide
  rw [hsing, Finset.sum_singleton]
  have hlt : (0 : Fin 3) < 2 := by decide
  simp only [hlt, true_and, sub_pos]
  have hiff : ((nakashimaEps d 1 0 : ℤ) * (d 2 1 : ℤ) < (d 2 0 : ℤ)) ↔
      nakashimaEps d 1 0 * d 2 1 < d 2 0 := by exact_mod_cast Iff.rfl
  simp only [hiff]

private lemma nakashimaSigma_rank3_10 (d : Fin 3 → Fin 3 → ℕ) :
    nakashimaSigma d 1 0 = nakashimaEps d 1 0 := by
  rw [nakashimaSigma_recurrence d (by decide : (0 : Fin 3) < 1)]
  have hsing : Finset.univ.filter (fun i : Fin 3 ↦ (0 : Fin 3) ≤ i ∧ i < 1) = {0} := by
    ext i; cases i using fin3_ind <;> decide
  rw [hsing, Finset.sum_singleton, nakashimaSigma_diag, mul_one]

private lemma nakashimaSigma_rank3_21 (d : Fin 3 → Fin 3 → ℕ) :
    nakashimaSigma d 2 1 = nakashimaEps d 2 1 := by
  rw [nakashimaSigma_recurrence d (by decide : (1 : Fin 3) < 2)]
  have hsing : Finset.univ.filter (fun i : Fin 3 ↦ (1 : Fin 3) ≤ i ∧ i < 2) = {1} := by
    ext i; cases i using fin3_ind <;> decide
  rw [hsing, Finset.sum_singleton, nakashimaSigma_diag, mul_one]

private lemma nakashimaSigma_rank3_20 (d : Fin 3 → Fin 3 → ℕ) :
    nakashimaSigma d 2 0 = nakashimaEps d 2 0 + nakashimaEps d 2 1 * nakashimaEps d 1 0 := by
  rw [nakashimaSigma_recurrence d (by decide : (0 : Fin 3) < 2)]
  have hpair : Finset.univ.filter (fun i : Fin 3 ↦ (0 : Fin 3) ≤ i ∧ i < 2) = {0, 1} := by
    ext i; cases i using fin3_ind <;> decide
  rw [hpair, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), nakashimaSigma_diag, mul_one,
    nakashimaSigma_rank3_10]

private lemma nakashimaDegrees_rank3_eq (d : Fin 3 → Fin 3 → ℕ) :
    nakashimaDegrees d =
      ![1,
        nakashimaEps d 1 0 + 1,
        nakashimaEps d 2 0 + nakashimaEps d 2 1 * nakashimaEps d 1 0 +
          nakashimaEps d 2 1 + 1] := by
  ext j
  rw [nakashimaDegrees_def, Fin.sum_univ_three]
  cases j using fin3_ind
  · rw [nakashimaSigma_diag, nakashimaSigma_eq_zero_of_lt d (by decide : (0 : Fin 3) < 1),
      nakashimaSigma_eq_zero_of_lt d (by decide : (0 : Fin 3) < 2)]
    rfl
  · rw [nakashimaSigma_rank3_10, nakashimaSigma_diag,
      nakashimaSigma_eq_zero_of_lt d (by decide : (1 : Fin 3) < 2)]
    simp [Matrix.cons_val_one]
  · rw [nakashimaSigma_rank3_20, nakashimaSigma_rank3_21, nakashimaSigma_diag]
    simp [Matrix.cons_val_two]

/-- When `0 < a`, `0 < b`, and `a = c`, `nakashimaDegrees (rank3DimMat a b c) = ![1, 2, 3]`. -/
theorem nakashimaDegrees_rank3DimMat_eq {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hac : a = c) :
    nakashimaDegrees (rank3DimMat a b c) = ![1, 2, 3] := by
  subst hac
  rw [nakashimaDegrees_rank3_eq, nakashimaEps_rank3_20, nakashimaEps_rank3_10,
    nakashimaEps_rank3_21]
  simp [ha, hb]

/-- When `0 < a`, `0 < b`, and `a < c`, `nakashimaDegrees (rank3DimMat a b c) = ![1, 2, 4]`. -/
theorem nakashimaDegrees_rank3DimMat_lt {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hac : a < c) :
    nakashimaDegrees (rank3DimMat a b c) = ![1, 2, 4] := by
  rw [nakashimaDegrees_rank3_eq, nakashimaEps_rank3_20, nakashimaEps_rank3_10,
    nakashimaEps_rank3_21]
  simp [ha, hb, hac]

/-- When `a = 0`, `0 < b`, and `0 < c`, `nakashimaDegrees (rank3DimMat a b c) = ![1, 2, 2]`. -/
theorem nakashimaDegrees_rank3DimMat_zero_left {a b c : ℕ}
    (ha : a = 0) (hb : 0 < b) (hc : 0 < c) :
    nakashimaDegrees (rank3DimMat a b c) = ![1, 2, 2] := by
  subst ha
  rw [nakashimaDegrees_rank3_eq, nakashimaEps_rank3_20, nakashimaEps_rank3_10,
    nakashimaEps_rank3_21]
  simp [hb, hc]

/-- When `0 < a`, `b = 0`, and `0 < c`, `nakashimaDegrees (rank3DimMat a b c) = ![1, 1, 3]`. -/
theorem nakashimaDegrees_rank3DimMat_zero_mid {a b c : ℕ}
    (ha : 0 < a) (hb : b = 0) (hc : 0 < c) :
    nakashimaDegrees (rank3DimMat a b c) = ![1, 1, 3] := by
  subst hb
  rw [nakashimaDegrees_rank3_eq, nakashimaEps_rank3_20, nakashimaEps_rank3_10,
    nakashimaEps_rank3_21]
  simp [ha, hc]

end CombinatorialRank3

/-! ### Section 2: Square Orthogonal Multiplication and Case (1) Self-Duality -/

section Case1Symmetric

/-- Every left inverse of a square real matrix is also a right inverse. -/
theorem matrix_mul_eq_one_of_left_inv {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : B * A = 1) : A * B = 1 := by
  have hA : IsUnit A.det := Matrix.isUnit_det_of_left_inverse h
  calc A * B = A * (B * (A * A⁻¹)) := by rw [Matrix.mul_nonsing_inv A hA, Matrix.mul_one]
    _ = A * ((B * A) * A⁻¹) := by rw [Matrix.mul_assoc B A A⁻¹]
    _ = A * A⁻¹ := by rw [h, Matrix.one_mul]
    _ = 1 := Matrix.mul_nonsing_inv A hA

/-- If a real `n × n` matrix satisfies `Mᵀ * M = c • 1`, then it also satisfies
`M * Mᵀ = c • 1`. -/
theorem square_mul_transpose_of_transpose_mul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (h : Mᵀ * M = c • 1) : M * Mᵀ = c • 1 := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul] at h ⊢
    have hM : M = 0 := by
      ext k j
      have hjj := congrFun (congrFun h j) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at hjj
      have hsq : ∑ i : Fin n, M i j ^ 2 = 0 := by
        rw [← hjj]
        exact Finset.sum_congr rfl fun i _ ↦ sq (M i j)
      have h0 : M k j ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (M i j)).mp hsq k
          (Finset.mem_univ k)
      exact sq_eq_zero_iff.mp h0
    rw [hM, Matrix.zero_mul]
  · have hleft : (c⁻¹ • Mᵀ) * M = 1 := by
      rw [Matrix.smul_mul, h, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hright : M * (c⁻¹ • Mᵀ) = 1 := matrix_mul_eq_one_of_left_inv hleft
    rw [Matrix.mul_smul] at hright
    calc M * Mᵀ = (1 : ℝ) • (M * Mᵀ) := (one_smul ℝ _).symm
      _ = (c * c⁻¹) • (M * Mᵀ) := by rw [mul_inv_cancel₀ hc]
      _ = c • (c⁻¹ • (M * Mᵀ)) := mul_smul c c⁻¹ _
      _ = c • 1 := by rw [hright]

/-- For `F : SumOfSquaresFormula r n n`, `F.leftMatrix ξ * (F.leftMatrix ξ)ᵀ =
(∑ i, ξ i ^ 2) • 1`. -/
theorem leftMatrix_mul_transpose {r n : ℕ} (F : HurwitzRadon.SumOfSquaresFormula r n n)
    (ξ : Fin r → ℝ) :
    F.leftMatrix ξ * (F.leftMatrix ξ)ᵀ = (∑ i, ξ i ^ 2) • 1 :=
  square_mul_transpose_of_transpose_mul (F.transpose_leftMatrix_mul_leftMatrix ξ)

/-- Norm multiplicativity `‖L(ξ)ᵀ ζ‖² = ‖ξ‖² ‖ζ‖²` when `s = n`. -/
theorem transpose_leftMatrix_mulVec_norm_sq {r n : ℕ} (F : HurwitzRadon.SumOfSquaresFormula r n n)
    (ξ : Fin r → ℝ) (ζ : Fin n → ℝ) :
    ∑ j : Fin n, (((F.leftMatrix ξ)ᵀ *ᵥ ζ) j) ^ 2 =
      (∑ i : Fin r, ξ i ^ 2) * (∑ k : Fin n, ζ k ^ 2) := by
  have hMM := leftMatrix_mul_transpose F ξ
  have hdot : ((F.leftMatrix ξ)ᵀ *ᵥ ζ) ⬝ᵥ ((F.leftMatrix ξ)ᵀ *ᵥ ζ) =
      (∑ i, ξ i ^ 2) * (ζ ⬝ᵥ ζ) := by
    rw [dotProduct_mulVec, vecMul_transpose, Matrix.mulVec_mulVec, hMM,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul]
  simpa [dotProduct, sq] using hdot

/-- Norm multiplicativity `‖R(η)ᵀ ζ‖² = ‖η‖² ‖ζ‖²` when `r = n`. -/
theorem transpose_rightMatrix_mulVec_norm_sq {s n : ℕ} (F : HurwitzRadon.SumOfSquaresFormula n s n)
    (η : Fin s → ℝ) (ζ : Fin n → ℝ) :
    ∑ i : Fin n, (((F.rightMatrix η)ᵀ *ᵥ ζ) i) ^ 2 =
      (∑ j : Fin s, η j ^ 2) * (∑ k : Fin n, ζ k ^ 2) := by
  simpa [swapFormula_leftMatrix] using transpose_leftMatrix_mulVec_norm_sq (swapFormula F) η ζ

/-- Self-duality of `(rank3System F hn hn hn).cone` with respect to `ambientInner` for any
`F : SumOfSquaresFormula n n n` (`0 < n`). -/
theorem dualCone_rank3System_self_eq {n : ℕ} (F : HurwitzRadon.SumOfSquaresFormula n n n)
    (hn : 0 < n) :
    dualCone (rank3System F hn hn hn).ambientInner (rank3System F hn hn hn).cone =
      (rank3System F hn hn hn).cone := by
  rw [dualCone_rank3System_eq F hn hn hn]
  ext Y
  obtain ⟨⟨ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ⟩, rfl⟩ := (rank3ParamEquiv F hn hn hn).surjective Y
  have himg :
      rank3ParamEquiv F hn hn hn (ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ) ∈
        (rank3DualCoordEquiv F hn hn hn).symm '' rank3DualCone F ↔
      rank3DualParamEquiv F hn hn hn (ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ) ∈ rank3DualCone F := by
    constructor
    · rintro ⟨Ξ, hΞ, hEq⟩
      have hEq' := congrArg (rank3DualCoordEquiv F hn hn hn) hEq
      rw [LinearEquiv.apply_symm_apply] at hEq'
      have hcoord : rank3DualCoordEquiv F hn hn hn
          (rank3ParamEquiv F hn hn hn (ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ)) =
          rank3DualParamEquiv F hn hn hn (ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ) := by
        change rank3DualParamEquiv F hn hn hn
          ((rank3ParamEquiv F hn hn hn).symm
            (rank3ParamEquiv F hn hn hn (ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ))) = _
        rw [LinearEquiv.symm_apply_apply]
      rwa [← hcoord, ← hEq']
    · intro hΞ
      refine ⟨rank3DualParamEquiv F hn hn hn (ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ), hΞ, ?_⟩
      change (rank3ParamEquiv F hn hn hn)
        ((rank3DualParamEquiv F hn hn hn).symm
          (rank3DualParamEquiv F hn hn hn (ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ))) = _
      rw [LinearEquiv.symm_apply_apply]
  rw [himg, rank3DualParamEquiv_mem_cone_iff F hn hn hn, rank3ParamEquiv_mem_cone_iff F hn hn hn]
  let C : ℝ := ξ₁₁ * ξ₂₂ * ξ₃₃ + 2 * (ζ ⬝ᵥ F.bilin ξ η) -
    ξ₁₁ * (∑ i, ξ i ^ 2) - ξ₂₂ * (∑ k, ζ k ^ 2) - ξ₃₃ * (∑ j, η j ^ 2)
  have hAdjR : ξ ⬝ᵥ ((F.rightMatrix η)ᵀ *ᵥ ζ) = ζ ⬝ᵥ F.bilin ξ η := by
    rw [dotProduct_mulVec, vecMul_transpose, F.rightMatrix_mulVec, dotProduct_comm]
  have hAdjL : η ⬝ᵥ ((F.leftMatrix ξ)ᵀ *ᵥ ζ) = ζ ⬝ᵥ F.bilin ξ η := by
    rw [dotProduct_mulVec, vecMul_transpose, F.leftMatrix_mulVec, dotProduct_comm]
  have hPrimNorm : ∑ i, (ξ₁₁ * ξ i - ((F.rightMatrix η)ᵀ *ᵥ ζ) i) ^ 2 =
      ξ₁₁ ^ 2 * (∑ i, ξ i ^ 2) - 2 * ξ₁₁ * (ζ ⬝ᵥ F.bilin ξ η) +
        (∑ j, η j ^ 2) * (∑ k, ζ k ^ 2) := by
    have h1 : ∑ i, (ξ₁₁ * ξ i - ((F.rightMatrix η)ᵀ *ᵥ ζ) i) ^ 2 =
        (ξ₁₁ • ξ - (F.rightMatrix η)ᵀ *ᵥ ζ) ⬝ᵥ (ξ₁₁ • ξ - (F.rightMatrix η)ᵀ *ᵥ ζ) := by
      simp [dotProduct, sq]
    rw [h1, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm ((F.rightMatrix η)ᵀ *ᵥ ζ) ξ, hAdjR]
    have hξ : ξ ⬝ᵥ ξ = ∑ i, ξ i ^ 2 := by simp [dotProduct, sq]
    have hR := transpose_rightMatrix_mulVec_norm_sq F η ζ
    have hR' : ((F.rightMatrix η)ᵀ *ᵥ ζ) ⬝ᵥ ((F.rightMatrix η)ᵀ *ᵥ ζ) =
        ∑ i, (((F.rightMatrix η)ᵀ *ᵥ ζ) i) ^ 2 := by simp [dotProduct, sq]
    rw [hξ, hR', hR]
    ring
  have hDualNorm : ∑ j, (ξ₃₃ * η j - ((F.leftMatrix ξ)ᵀ *ᵥ ζ) j) ^ 2 =
      ξ₃₃ ^ 2 * (∑ j, η j ^ 2) - 2 * ξ₃₃ * (ζ ⬝ᵥ F.bilin ξ η) +
        (∑ i, ξ i ^ 2) * (∑ k, ζ k ^ 2) := by
    have h1 : ∑ j, (ξ₃₃ * η j - ((F.leftMatrix ξ)ᵀ *ᵥ ζ) j) ^ 2 =
        (ξ₃₃ • η - (F.leftMatrix ξ)ᵀ *ᵥ ζ) ⬝ᵥ (ξ₃₃ • η - (F.leftMatrix ξ)ᵀ *ᵥ ζ) := by
      simp [dotProduct, sq]
    rw [h1, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm ((F.leftMatrix ξ)ᵀ *ᵥ ζ) η, hAdjL]
    have hη : η ⬝ᵥ η = ∑ j, η j ^ 2 := by simp [dotProduct, sq]
    have hL := transpose_leftMatrix_mulVec_norm_sq F ξ ζ
    have hL' : ((F.leftMatrix ξ)ᵀ *ᵥ ζ) ⬝ᵥ ((F.leftMatrix ξ)ᵀ *ᵥ ζ) =
        ∑ j, (((F.leftMatrix ξ)ᵀ *ᵥ ζ) j) ^ 2 := by simp [dotProduct, sq]
    rw [hη, hL', hL]
    ring
  have hPrimId :
      (ξ₁₁ * ξ₂₂ - ∑ j, η j ^ 2) * (ξ₁₁ * ξ₃₃ - ∑ k, ζ k ^ 2) -
        ∑ i, (ξ₁₁ * ξ i - ((F.rightMatrix η)ᵀ *ᵥ ζ) i) ^ 2 = ξ₁₁ * C := by
    rw [hPrimNorm]; dsimp only [C]; ring
  have hDualId :
      (ξ₁₁ * ξ₃₃ - ∑ k, ζ k ^ 2) * (ξ₂₂ * ξ₃₃ - ∑ i, ξ i ^ 2) -
        ∑ j, (ξ₃₃ * η j - ((F.leftMatrix ξ)ᵀ *ᵥ ζ) j) ^ 2 = ξ₃₃ * C := by
    rw [hDualNorm]; dsimp only [C]; ring
  have hnnζ : 0 ≤ ∑ k, ζ k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  constructor
  · rintro ⟨hξ33, hP', hQ'⟩
    have hC : 0 < C := (mul_pos_iff_of_pos_left hξ33).mp (hDualId ▸ hQ')
    have hnnL : 0 ≤ ∑ j, (ξ₃₃ * η j - ((F.leftMatrix ξ)ᵀ *ᵥ ζ) j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hprod : 0 < (ξ₁₁ * ξ₃₃ - ∑ k, ζ k ^ 2) * (ξ₂₂ * ξ₃₃ - ∑ i, ξ i ^ 2) := by linarith
    have h13 : 0 < ξ₁₁ * ξ₃₃ - ∑ k, ζ k ^ 2 := (mul_pos_iff_of_pos_right hP').mp hprod
    have hξ11 : 0 < ξ₁₁ := (mul_pos_iff_of_pos_right hξ33).mp (by linarith)
    have hPrimQ : 0 < (ξ₁₁ * ξ₂₂ - ∑ j, η j ^ 2) * (ξ₁₁ * ξ₃₃ - ∑ k, ζ k ^ 2) -
        ∑ i, (ξ₁₁ * ξ i - ((F.rightMatrix η)ᵀ *ᵥ ζ) i) ^ 2 := by
      rw [hPrimId]; exact mul_pos hξ11 hC
    have hnnR : 0 ≤ ∑ i, (ξ₁₁ * ξ i - ((F.rightMatrix η)ᵀ *ᵥ ζ) i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h12 : 0 < ξ₁₁ * ξ₂₂ - ∑ j, η j ^ 2 :=
      (mul_pos_iff_of_pos_right h13).mp (by linarith)
    exact ⟨hξ11, h12, hPrimQ⟩
  · rintro ⟨hξ11, h12, hQ⟩
    have hC : 0 < C := (mul_pos_iff_of_pos_left hξ11).mp (hPrimId ▸ hQ)
    have hnnR : 0 ≤ ∑ i, (ξ₁₁ * ξ i - ((F.rightMatrix η)ᵀ *ᵥ ζ) i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hprod : 0 < (ξ₁₁ * ξ₂₂ - ∑ j, η j ^ 2) * (ξ₁₁ * ξ₃₃ - ∑ k, ζ k ^ 2) := by linarith
    have h13 : 0 < ξ₁₁ * ξ₃₃ - ∑ k, ζ k ^ 2 := (mul_pos_iff_of_pos_left h12).mp hprod
    have hξ33 : 0 < ξ₃₃ := (mul_pos_iff_of_pos_left hξ11).mp (by linarith)
    have hDualQ : 0 < (ξ₁₁ * ξ₃₃ - ∑ k, ζ k ^ 2) * (ξ₂₂ * ξ₃₃ - ∑ i, ξ i ^ 2) -
        ∑ j, (ξ₃₃ * η j - ((F.leftMatrix ξ)ᵀ *ᵥ ζ) j) ^ 2 := by
      rw [hDualId]; exact mul_pos hξ33 hC
    have hnnL : 0 ≤ ∑ j, (ξ₃₃ * η j - ((F.leftMatrix ξ)ᵀ *ᵥ ζ) j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h23 : 0 < ξ₂₂ * ξ₃₃ - ∑ i, ξ i ^ 2 :=
      (mul_pos_iff_of_pos_left h13).mp (by linarith)
    exact ⟨hξ33, h23, hDualQ⟩

/-- `(rank3System F hn hn hn).cone` is a symmetric cone for any `F : SumOfSquaresFormula n n n`
(`0 < n`). -/
theorem isSymmetricCone_rank3System_eq {n : ℕ} (F : HurwitzRadon.SumOfSquaresFormula n n n)
    (hn : 0 < n) :
    IsSymmetricCone (rank3System F hn hn hn).cone := by
  rw [isSymmetricCone_iff]
  exact ⟨isHomogeneousCone_rank3System F hn hn hn,
    (rank3System F hn hn hn).ambientInner,
    (rank3System F hn hn hn).isInnerProductBilin_ambientInner,
    dualCone_rank3System_self_eq F hn⟩

private lemma isSymmetricCone_rank3System_of_eq {r s n : ℕ}
    (F : HurwitzRadon.SumOfSquaresFormula r s n)
    (hr : 0 < r) (hs : 0 < s) (hn : 0 < n) (hrn : r = n) (hsn : s = n) :
    IsSymmetricCone (rank3System F hr hs hn).cone := by
  subst hrn; subst hsn
  exact isSymmetricCone_rank3System_eq F hn

/-- Every rank-3 Ishi system `S` with equal positive structure constants
`(d₃₂, d₂₁, d₃₁) = (n, n, n)` (`0 < n`) is a symmetric cone. -/
theorem isSymmetricCone_of_rank3_eq_dims (S : IshiSystem 3) {n : ℕ} (hn : 0 < n)
    (hr : S.dim 2 1 (by decide) = n) (hs : S.dim 1 0 (by decide) = n)
    (hn_eq : S.dim 2 0 (by decide) = n) :
    IsSymmetricCone S.cone := by
  have hr' : 0 < S.dim 2 1 (by decide) := by omega
  have hs' : 0 < S.dim 1 0 (by decide) := by omega
  have hn' : 0 < S.dim 2 0 (by decide) := by omega
  have hSym := isSymmetricCone_rank3System_of_eq (sumOfSquaresOfRank3 S) hr' hs' hn'
    (hr.trans hn_eq.symm) (hs.trans hn_eq.symm)
  have himg : (rank3CanonEquiv S hr' hs' hn').symm ''
      (rank3System (sumOfSquaresOfRank3 S) hr' hs' hn').cone = S.cone := by
    ext X
    constructor
    · rintro ⟨Y, hY, rfl⟩
      rw [← rank3CanonEquiv_mem_cone_iff S hr' hs' hn']
      simpa using hY
    · intro hX
      exact ⟨rank3CanonEquiv S hr' hs' hn' X,
        (rank3CanonEquiv_mem_cone_iff S hr' hs' hn' X).mpr hX, by simp⟩
  rw [← himg]
  exact hSym.of_linearEquiv (rank3CanonEquiv S hr' hs' hn').symm

end Case1Symmetric

/-! ### Section 3: Dual Ishi System Isomorphism for Positive `(r, s, n)` -/

section DualIsoPos

/-- Dual Ishi system associated to any rank-3 Ishi system `S` with positive structure constants. -/
noncomputable abbrev rank3DualSystemOfPos (S : IshiSystem 3)
    (hr : 0 < S.dim 2 1 (by decide)) (hs : 0 < S.dim 1 0 (by decide))
    (hn : 0 < S.dim 2 0 (by decide)) : IshiSystem 3 :=
  rank3DualSystem (sumOfSquaresOfRank3 S) hr hs hn

/-- Linear equivalence mapping `dualCone S.ambientInner S.cone` onto
`(rank3DualSystemOfPos S hr hs hn).cone`. -/
noncomputable def rank3DualIsoOfPos (S : IshiSystem 3)
    (hr : 0 < S.dim 2 1 (by decide)) (hs : 0 < S.dim 1 0 (by decide))
    (hn : 0 < S.dim 2 0 (by decide)) :
    S.ambientSpace ≃ₗ[ℝ] (rank3DualSystemOfPos S hr hs hn).ambientSpace :=
  ((rank3CanonEquiv S hr hs hn).trans
    (rank3DualCoordEquiv (sumOfSquaresOfRank3 S) hr hs hn)).trans
    (rank3DualEquiv (sumOfSquaresOfRank3 S) hr hs hn)

/-- `rank3DualIsoOfPos` maps `dualCone S.ambientInner S.cone` onto
`(rank3DualSystemOfPos S hr hs hn).cone`. -/
theorem rank3DualIsoOfPos_image_dualCone (S : IshiSystem 3)
    (hr : 0 < S.dim 2 1 (by decide)) (hs : 0 < S.dim 1 0 (by decide))
    (hn : 0 < S.dim 2 0 (by decide)) :
    rank3DualIsoOfPos S hr hs hn '' dualCone S.ambientInner S.cone =
      (rank3DualSystemOfPos S hr hs hn).cone := by
  let F := sumOfSquaresOfRank3 S
  have h1 := image_dualCone_of_isometry (rank3CanonEquiv S hr hs hn)
    (rank3CanonEquiv_ambientInner S hr hs hn) (rank3CanonEquiv_mem_cone_iff S hr hs hn)
  have h2 := dualCone_rank3System_eq F hr hs hn
  ext Z
  constructor
  · rintro ⟨X, hX, rfl⟩
    have hX1 : rank3CanonEquiv S hr hs hn X ∈
        dualCone (rank3System F hr hs hn).ambientInner (rank3System F hr hs hn).cone := by
      rw [← h1]; exact ⟨X, hX, rfl⟩
    rw [h2] at hX1
    obtain ⟨Ξ, hΞ, hEq⟩ := hX1
    have hEq' : rank3DualCoordEquiv F hr hs hn (rank3CanonEquiv S hr hs hn X) = Ξ := by
      simpa using (congrArg (rank3DualCoordEquiv F hr hs hn) hEq).symm
    change rank3DualEquiv F hr hs hn
      (rank3DualCoordEquiv F hr hs hn (rank3CanonEquiv S hr hs hn X)) ∈ _
    rw [hEq', rank3DualEquiv_mem_cone_iff]
    exact hΞ
  · intro hZ
    let Ξ := (rank3DualEquiv F hr hs hn).symm Z
    have hΞ : Ξ ∈ rank3DualCone F := by
      rw [← rank3DualEquiv_mem_cone_iff F hr hs hn]; simpa [Ξ] using hZ
    have hM : (rank3DualCoordEquiv F hr hs hn).symm Ξ ∈
        dualCone (rank3System F hr hs hn).ambientInner (rank3System F hr hs hn).cone := by
      rw [h2]; exact ⟨Ξ, hΞ, rfl⟩
    rw [← h1] at hM
    obtain ⟨X, hX, hXEq⟩ := hM
    refine ⟨X, hX, ?_⟩
    change rank3DualEquiv F hr hs hn
      (rank3DualCoordEquiv F hr hs hn (rank3CanonEquiv S hr hs hn X)) = Z
    rw [hXEq, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end DualIsoPos

/-! ### Section 4: Proposition 4.5 (Four-Case Classification of Degrees) -/

section Prop45

/-- Joint specification of the primal degree triple `d = (d₁, d₂, d₃)` of `S : IshiSystem 3` and
the dual degree triple `dStar = (d₁*, d₂*, d₃*)` of `dualCone S.ambientInner S.cone` (ordered
according to the upper-triangular dual block action, i.e., `Fin.rev` of the block-reversed
lower-triangular dual Ishi realization). -/
def Rank3PrimalDualDegrees (S : IshiSystem 3) (d dStar : Fin 3 → ℕ) : Prop :=
  (∀ (Δ : Fin 3 → MvPolynomial S.CoordIdx ℝ) (σ : Matrix (Fin 3) (Fin 3) ℕ),
    S.IsBasicRelativeInvariants Δ σ → (fun i ↦ (Δ i).totalDegree) = d) ∧
  ∃ (S_dual : IshiSystem 3) (e : S.ambientSpace ≃ₗ[ℝ] S_dual.ambientSpace),
    IsIrreducibleHomogeneousCone S_dual.cone ∧
    e '' dualCone S.ambientInner S.cone = S_dual.cone ∧
    S_dual.dim 2 1 (by decide) = S.dim 1 0 (by decide) ∧
    S_dual.dim 1 0 (by decide) = S.dim 2 1 (by decide) ∧
    S_dual.dim 2 0 (by decide) = S.dim 2 0 (by decide) ∧
    ∀ (Δ' : Fin 3 → MvPolynomial S_dual.CoordIdx ℝ) (σ' : Matrix (Fin 3) (Fin 3) ℕ),
      S_dual.IsBasicRelativeInvariants Δ' σ' →
        (fun i ↦ (Δ' (Fin.rev i)).totalDegree) = dStar

private lemma rev_vec3 (a b c : ℕ) : (fun i : Fin 3 ↦ (![a, b, c] : Fin 3 → ℕ) (Fin.rev i)) =
    ![c, b, a] := by
  ext i; cases i using fin3_ind <;> rfl

private lemma rank3PrimalDualDegrees_of_pos (S : IshiSystem 3)
    (hr : 0 < S.dim 2 1 (by decide)) (hs : 0 < S.dim 1 0 (by decide))
    (hn : 0 < S.dim 2 0 (by decide)) {d : Fin 3 → ℕ} {a b c : ℕ}
    (hprim : nakashimaDegrees (rank3DimMat (S.dim 2 1 (by decide))
      (S.dim 1 0 (by decide)) (S.dim 2 0 (by decide))) = d)
    (hdual : nakashimaDegrees (rank3DimMat (S.dim 1 0 (by decide))
      (S.dim 2 1 (by decide)) (S.dim 2 0 (by decide))) = ![a, b, c]) :
    Rank3PrimalDualDegrees S d ![c, b, a] := by
  refine ⟨?_, rank3DualSystemOfPos S hr hs hn, rank3DualIsoOfPos S hr hs hn,
    isIrreducibleHomogeneousCone_rank3System _ hs hr hn,
    rank3DualIsoOfPos_image_dualCone S hr hs hn,
    rank3System_dim_21 _ hs hr hn,
    rank3System_dim_10 _ hs hr hn,
    rank3System_dim_20 _ hs hr hn, ?_⟩
  · intro Δ σ hΔ
    ext i
    rw [hΔ.totalDegree_eq_nakashimaDegrees i, S.dimMat_eq_rank3DimMat, hprim]
  · intro Δ' σ' hΔ'
    have hdeg : (fun j ↦ (Δ' j).totalDegree) = ![a, b, c] := by
      ext j
      rw [hΔ'.totalDegree_eq_nakashimaDegrees j,
        (rank3DualSystemOfPos S hr hs hn).dimMat_eq_rank3DimMat,
        rank3System_dim_21, rank3System_dim_10, rank3System_dim_20, hdual]
    change (fun i ↦ (fun j ↦ (Δ' j).totalDegree) (Fin.rev i)) = ![c, b, a]
    rw [hdeg]
    exact rev_vec3 a b c

/-- Proposition 4.5 Case (1) (`r = s = n ≥ 1`): `n ∈ {1, 2, 4, 8}`, `S.cone` is a symmetric cone,
`(d₁, d₂, d₃) = (1, 2, 3)`, and `(d₁*, d₂*, d₃*) = (3, 2, 1)`. -/
theorem prop_4_5_case1 (S : IshiSystem 3) {r s n : ℕ}
    (hr_eq : S.dim 2 1 (by decide) = r) (hs_eq : S.dim 1 0 (by decide) = s)
    (hn_eq : S.dim 2 0 (by decide) = n)
    (hr : 1 ≤ r) (hrs : r = s) (hsn : s = n) :
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) ∧
      IsSymmetricCone S.cone ∧
      Rank3PrimalDualDegrees S ![1, 2, 3] ![3, 2, 1] := by
  subst hrs; subst hsn
  have hn_pos : 0 < r := hr
  have hrS : 0 < S.dim 2 1 (by decide) := by omega
  have hsS : 0 < S.dim 1 0 (by decide) := by omega
  have hnS : 0 < S.dim 2 0 (by decide) := by omega
  refine ⟨rank3_eq_dims_mem_hurwitz S hn_pos hr_eq hs_eq hn_eq,
    isSymmetricCone_of_rank3_eq_dims S hn_pos hr_eq hs_eq hn_eq,
    rank3PrimalDualDegrees_of_pos S hrS hsS hnS ?_ ?_⟩
  · rw [hr_eq, hs_eq, hn_eq]; exact nakashimaDegrees_rank3DimMat_eq hn_pos hn_pos rfl
  · rw [hs_eq, hr_eq, hn_eq]; exact nakashimaDegrees_rank3DimMat_eq hn_pos hn_pos rfl

/-- Proposition 4.5 Case (2) (`1 ≤ r < s = n`): `r ≤ TauCeti.radonHurwitz n`,
`(d₁, d₂, d₃) = (1, 2, 4)`, and `(d₁*, d₂*, d₃*) = (3, 2, 1)`. -/
theorem prop_4_5_case2 (S : IshiSystem 3) {r s n : ℕ}
    (hr_eq : S.dim 2 1 (by decide) = r) (hs_eq : S.dim 1 0 (by decide) = s)
    (hn_eq : S.dim 2 0 (by decide) = n)
    (hr : 1 ≤ r) (hrs : r < s) (hsn : s = n) :
    r ≤ TauCeti.radonHurwitz n ∧
      Rank3PrimalDualDegrees S ![1, 2, 4] ![3, 2, 1] := by
  subst hsn
  have hr_pos : 0 < r := hr
  have hs_pos : 0 < s := by omega
  have hrS : 0 < S.dim 2 1 (by decide) := by omega
  have hsS : 0 < S.dim 1 0 (by decide) := by omega
  have hnS : 0 < S.dim 2 0 (by decide) := by omega
  have hadm : HurwitzRadon.IsHurwitzAdmissible r s s := by
    have h := isHurwitzAdmissible_of_rank3 S
    rwa [hr_eq, hs_eq, hn_eq] at h
  refine ⟨(HurwitzRadon.isHurwitzAdmissible_self_iff hr_pos hs_pos).mp hadm,
    rank3PrimalDualDegrees_of_pos S hrS hsS hnS ?_ ?_⟩
  · rw [hr_eq, hs_eq, hn_eq]; exact nakashimaDegrees_rank3DimMat_lt hr_pos hs_pos hrs
  · rw [hs_eq, hr_eq, hn_eq]; exact nakashimaDegrees_rank3DimMat_eq hs_pos hr_pos rfl

/-- Proposition 4.5 Case (3) (`1 ≤ r ≤ s < n`):
`(d₁, d₂, d₃) = (1, 2, 4)` and `(d₁*, d₂*, d₃*) = (4, 2, 1)`. -/
theorem prop_4_5_case3 (S : IshiSystem 3) {r s n : ℕ}
    (hr_eq : S.dim 2 1 (by decide) = r) (hs_eq : S.dim 1 0 (by decide) = s)
    (hn_eq : S.dim 2 0 (by decide) = n)
    (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n) :
    Rank3PrimalDualDegrees S ![1, 2, 4] ![4, 2, 1] := by
  have hr_pos : 0 < r := hr
  have hs_pos : 0 < s := by omega
  have hrn : r < n := lt_of_le_of_lt hrs hsn
  have hrS : 0 < S.dim 2 1 (by decide) := by omega
  have hsS : 0 < S.dim 1 0 (by decide) := by omega
  have hnS : 0 < S.dim 2 0 (by decide) := by omega
  refine rank3PrimalDualDegrees_of_pos S hrS hsS hnS ?_ ?_
  · rw [hr_eq, hs_eq, hn_eq]; exact nakashimaDegrees_rank3DimMat_lt hr_pos hs_pos hrn
  · rw [hs_eq, hr_eq, hn_eq]; exact nakashimaDegrees_rank3DimMat_lt hs_pos hr_pos hsn

/-- Proposition 4.5 Case (4) (`r = 0` for an irreducible rank-3 cone):
`s ≥ 1`, `n ≥ 1`, `(d₁, d₂, d₃) = (1, 2, 2)`, and `(d₁*, d₂*, d₃*) = (3, 1, 1)`. -/
theorem prop_4_5_case4 (S : IshiSystem 3) (hirr : IsIrreducibleHomogeneousCone S.cone)
    {r s n : ℕ}
    (hr_eq : S.dim 2 1 (by decide) = r) (hs_eq : S.dim 1 0 (by decide) = s)
    (hn_eq : S.dim 2 0 (by decide) = n) (hr0 : r = 0) :
    1 ≤ s ∧ 1 ≤ n ∧ Rank3PrimalDualDegrees S ![1, 2, 2] ![3, 1, 1] := by
  have hrS0 : S.dim 2 1 (by decide) = 0 := hr_eq.trans hr0
  have hpos2 := S.rank3_at_most_one_zero_of_irreducible hirr
  have hsS : 0 < S.dim 1 0 (by decide) := by
    rcases hpos2 with ⟨h10, _⟩ | ⟨_, h21⟩ | ⟨_, h21⟩
    · exact h10
    · omega
    · omega
  have hnS : 0 < S.dim 2 0 (by decide) := by
    rcases hpos2 with ⟨_, h20⟩ | ⟨_, h21⟩ | ⟨h20, _⟩
    · exact h20
    · omega
    · exact h20
  have hs_pos : 0 < s := hs_eq ▸ hsS
  have hn_pos : 0 < n := hn_eq ▸ hnS
  refine ⟨hs_pos, hn_pos, ?_, ?_⟩
  · intro Δ σ hΔ
    ext i
    rw [hΔ.totalDegree_eq_nakashimaDegrees i, S.dimMat_eq_rank3DimMat, hr_eq, hs_eq, hn_eq,
      nakashimaDegrees_rank3DimMat_zero_left hr0 hs_pos hn_pos]
  · let S_dual := rank3ZeroDualSystem (S.dim 1 0 (by decide)) (S.dim 2 0 (by decide)) hsS hnS
    refine ⟨S_dual, rank3ZeroDualIso S hrS0 hsS hnS,
      isIrreducibleHomogeneousCone_rank3ZeroDualSystem _ _ hsS hnS,
      rank3ZeroDualIso_image_dualCone S hrS0 hsS hnS,
      rank3ZeroDualSystem_dim_21 _ _ hsS hnS,
      (rank3ZeroDualSystem_dim_10 _ _ hsS hnS).trans hrS0.symm,
      rank3ZeroDualSystem_dim_20 _ _ hsS hnS, ?_⟩
    intro Δ' σ' hΔ'
    have hdeg : (fun j ↦ (Δ' j).totalDegree) = ![1, 1, 3] := by
      ext j
      rw [hΔ'.totalDegree_eq_nakashimaDegrees j, S_dual.dimMat_eq_rank3DimMat,
        rank3ZeroDualSystem_dim_21, rank3ZeroDualSystem_dim_10, rank3ZeroDualSystem_dim_20,
        nakashimaDegrees_rank3DimMat_zero_mid hsS rfl hnS]
    change (fun i ↦ (fun j ↦ (Δ' j).totalDegree) (Fin.rev i)) = ![3, 1, 1]
    rw [hdeg]
    exact rev_vec3 1 1 3

/-- Proposition 4.5 (arXiv:2405.09089v1): four-case classification of the degrees
`(d₁, d₂, d₃)` and `(d₁*, d₂*, d₃*)` for any irreducible homogeneous cone `S` of rank 3 with
`d₃₂ ≤ d₂₁`. -/
theorem prop_4_5_classification (S : IshiSystem 3)
    (hirr : IsIrreducibleHomogeneousCone S.cone)
    (hrs : S.dim 2 1 (by decide) ≤ S.dim 1 0 (by decide)) :
    let r := S.dim 2 1 (by decide)
    let s := S.dim 1 0 (by decide)
    let n := S.dim 2 0 (by decide)
    (1 ≤ r ∧ r = s ∧ s = n ∧
      (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) ∧
      IsSymmetricCone S.cone ∧
      Rank3PrimalDualDegrees S ![1, 2, 3] ![3, 2, 1]) ∨
    (1 ≤ r ∧ r < s ∧ s = n ∧
      r ≤ TauCeti.radonHurwitz n ∧
      Rank3PrimalDualDegrees S ![1, 2, 4] ![3, 2, 1]) ∨
    (1 ≤ r ∧ r ≤ s ∧ s < n ∧
      Rank3PrimalDualDegrees S ![1, 2, 4] ![4, 2, 1]) ∨
    (r = 0 ∧ 1 ≤ s ∧ 1 ≤ n ∧
      Rank3PrimalDualDegrees S ![1, 2, 2] ![3, 1, 1]) := by
  intro r s n
  by_cases hr0 : r = 0
  · obtain ⟨hs1, hn1, hdeg⟩ := prop_4_5_case4 S hirr rfl rfl rfl hr0
    exact Or.inr (Or.inr (Or.inr ⟨hr0, hs1, hn1, hdeg⟩))
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hs1 : 1 ≤ s := le_trans hr1 hrs
    have hmax : max r s ≤ n := rank3_max_le S hr1 hs1
    have hsn_le : s ≤ n := le_trans (le_max_right r s) hmax
    rcases lt_or_eq_of_le hsn_le with hsn_lt | hsn_eq
    · exact Or.inr (Or.inr (Or.inl ⟨hr1, hrs, hsn_lt,
        prop_4_5_case3 S rfl rfl rfl hr1 hrs hsn_lt⟩))
    · rcases lt_or_eq_of_le hrs with hrs_lt | hrs_eq
      · obtain ⟨hrh, hdeg⟩ := prop_4_5_case2 S rfl rfl rfl hr1 hrs_lt hsn_eq
        exact Or.inr (Or.inl ⟨hr1, hrs_lt, hsn_eq, hrh, hdeg⟩)
      · obtain ⟨hmem, hsym, hdeg⟩ := prop_4_5_case1 S rfl rfl rfl hr1 hrs_eq hsn_eq
        exact Or.inl ⟨hr1, hrs_eq, hsn_eq, hmem, hsym, hdeg⟩

end Prop45

end Papers.arxiv_2405_09089
