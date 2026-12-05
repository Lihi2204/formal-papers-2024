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

public import Papers.arxiv_2405_09089.RankThreeClassification
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Explicit Case-(2) Invariants and Repair of Line 1338 (`1 ≤ r < s = n`)

This module formalizes the concluding discussion of Case (2) (`1 ≤ r < s = n`) in Section 4.2 of
Hideto Nakashima (arXiv:2405.09089v1, lines 1308–1342), together with a public counterexample and
sharp repair for the missing transpose in the displayed formula for `Δ'_1(Ξ)` at line 1338:

1. **Primal irreducibility explanation (`note_deg.tex:1308-1325`)**:
   - `rightMatrix_mul_transpose_ne_iff_exists_norm_ne`:
     `R(y) R(y)ᵀ ≠ ‖y‖² I_n ↔ ∃ z, ‖R(y)ᵀ z‖² ≠ ‖y‖² ‖z‖²`.
   - `rightMatrix_mul_transpose_ne_of_lt` and `exists_rightMatrix_norm_ne_of_lt`: whenever
     `r < n` and `y ≠ 0`, `R(y) R(y)ᵀ ≠ ‖y‖² I_n`, explaining why the primal quartic factor is
     irreducible (`(d₁, d₂, d₃) = (1, 2, 4)`).
   - `rank3Case2Delta1`, `rank3Case2Delta2`, `rank3Case2Delta3`, `rank3System_case2_det`:
     explicit primal Case-(2) basic relative invariants matching lines 1320–1324.
2. **Dual reducibility and sharp repair (`note_deg.tex:1326-1342`)**:
   - `leftMatrix_inv_norm_orthogonal` and `leftMatrix_mulVec_norm_sq`: orthogonality of
     `‖ξ‖⁻¹ L(ξ)` (`ξ ≠ 0`) and `‖L(ξ) ζ‖² = ‖ξ‖² ‖ζ‖²` when `s = n`.
   - `rank3DualLiteralDelta1` (verbatim line 1338 with `2 ⟨η, L(ξ) ζ⟩`) and
     `rank3DualRepairedDelta1` (repaired with `2 ⟨η, L(ξ)ᵀ ζ⟩ = 2 ⟨ζ, L(ξ) η⟩`).
   - `rank3Dual_quartic_eq_mul_repaired_delta1`, `rank3DualParamEquiv_mem_cone_iff_repaired`,
     and `rank3Dual_repaired_delta1_det`: exact factorization of the dual quartic factor by `ξ₃₃`
     and determinant identity `det Ξ = (ξ₂₂ ξ₃₃ - ‖ξ‖²)^(n - 1) Δ'_1(Ξ)` on `Ω'`.
3. **Counterexample and non-vacuity witness for literal line 1338 (`(r, s, n) = (6, 8, 8)`)**:
   - `isHurwitzAdmissible_6_8_8` and `nonempty_sumOfSquaresFormula_6_8_8`: `(6, 8, 8)` satisfies
     Case (2) (`1 ≤ 6 < 8 = 8`, `6 ≤ ρ(8) = 8`).
   - `exists_leftMatrix_not_symmetric_6_8_8`: for *every* bilinear sum-of-squares formula `F` of
     size `(6, 8, 8)`, there exists `ξ` with `L(ξ)ᵀ ≠ L(ξ)`.
   - `rank3Dual_literal_delta1_neg_6_8_8`: for *every* `F : SumOfSquaresFormula 6 8 8`, there
     exists a point `Ξ ∈ rank3DualCone F` on which `rank3DualLiteralDelta1 < 0` and
     `det Ξ ≠ (ξ₂₂ ξ₃₃ - ‖ξ‖²)^(8 - 1) * rank3DualLiteralDelta1`.
-/

public section

namespace Papers.arxiv_2405_09089

open Matrix
open scoped BigOperators Matrix

/-! ### Section 1: Primal Case-(2) Irreducibility Explanation (`note_deg.tex:1308-1325`) -/

section PrimalCaseTwo

/-- Equality characterization complementary to `note_deg.tex:1313-1315`:
`R(y) R(y)ᵀ = ‖y‖² I_n` holds if and only if `‖R(y)ᵀ z‖² = ‖y‖² ‖z‖²` for every `z ∈ ℝ^n`. -/
theorem rightMatrix_mul_transpose_eq_iff_forall_norm_eq {r s n : ℕ}
    (F : HurwitzRadon.SumOfSquaresFormula r s n) (y : Fin s → ℝ) :
    F.rightMatrix y * (F.rightMatrix y)ᵀ = (∑ j, y j ^ 2) • 1 ↔
      ∀ z : Fin n → ℝ,
        ∑ i : Fin r, (((F.rightMatrix y)ᵀ *ᵥ z) i) ^ 2 =
          (∑ j : Fin s, y j ^ 2) * (∑ k : Fin n, z k ^ 2) := by
  let S : Matrix (Fin n) (Fin n) ℝ :=
    F.rightMatrix y * (F.rightMatrix y)ᵀ - (∑ j, y j ^ 2) • 1
  have hquad : ∀ z : Fin n → ℝ,
      z ⬝ᵥ (S *ᵥ z) =
        (∑ i, (((F.rightMatrix y)ᵀ *ᵥ z) i) ^ 2) -
          (∑ j, y j ^ 2) * (∑ k, z k ^ 2) := by
    intro z
    have h1 : z ⬝ᵥ ((F.rightMatrix y * (F.rightMatrix y)ᵀ) *ᵥ z) =
        ∑ i, (((F.rightMatrix y)ᵀ *ᵥ z) i) ^ 2 := by
      have hdot : ((F.rightMatrix y)ᵀ *ᵥ z) ⬝ᵥ ((F.rightMatrix y)ᵀ *ᵥ z) =
          z ⬝ᵥ ((F.rightMatrix y * (F.rightMatrix y)ᵀ) *ᵥ z) := by
        rw [dotProduct_mulVec, vecMul_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
      rw [← hdot]
      simp only [dotProduct, sq]
    have h2 : z ⬝ᵥ (((∑ j, y j ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ z) =
        (∑ j, y j ^ 2) * (∑ k, z k ^ 2) := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, sq]
    dsimp only [S]
    rw [Matrix.sub_mulVec, dotProduct_sub, h1, h2]
  constructor
  · intro heq z
    have hS : S = 0 := sub_eq_zero.mpr heq
    have hz := hquad z
    rw [hS, Matrix.zero_mulVec, dotProduct_zero] at hz
    linarith
  · intro hforall
    have hS0 : ∀ z : Fin n → ℝ, z ⬝ᵥ (S *ᵥ z) = 0 := fun z ↦ by
      rw [hquad z, hforall z, sub_self]
    have hsym : Sᵀ = S := by
      dsimp only [S]
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_smul, Matrix.transpose_one]
    have hbil : ∀ u v : Fin n → ℝ, u ⬝ᵥ (S *ᵥ v) = 0 := by
      intro u v
      have h1 := hS0 (u + v)
      have h2 := hS0 u
      have h3 := hS0 v
      have hcomm : v ⬝ᵥ (S *ᵥ u) = u ⬝ᵥ (S *ᵥ v) := by
        rw [dotProduct_mulVec, ← vecMul_transpose, hsym, dotProduct_comm]
      rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
        h2, h3, hcomm] at h1
      linarith
    have hS : S = 0 := by
      ext a b
      have hab := hbil (Pi.single a 1) (Pi.single b 1)
      simpa [Matrix.mulVec_single, single_dotProduct] using hab
    exact sub_eq_zero.mp hS

/-- Equivalence `R(y) R(y)ᵀ ≠ ‖y‖² I_n ↔ ∃ z, ‖R(y)ᵀ z‖² ≠ ‖y‖² ‖z‖²` (`note_deg.tex:1313-1315`). -/
theorem rightMatrix_mul_transpose_ne_iff_exists_norm_ne {r s n : ℕ}
    (F : HurwitzRadon.SumOfSquaresFormula r s n) (y : Fin s → ℝ) :
    F.rightMatrix y * (F.rightMatrix y)ᵀ ≠ (∑ j, y j ^ 2) • 1 ↔
      ∃ z : Fin n → ℝ,
        ∑ i : Fin r, (((F.rightMatrix y)ᵀ *ᵥ z) i) ^ 2 ≠
          (∑ j : Fin s, y j ^ 2) * (∑ k : Fin n, z k ^ 2) := by
  have hiff := rightMatrix_mul_transpose_eq_iff_forall_norm_eq F y
  constructor
  · intro hne
    by_contra hno
    exact hne (hiff.mpr fun z ↦ by
      by_contra hz
      exact hno ⟨z, hz⟩)
  · rintro ⟨z, hz⟩ heq
    exact hz (hiff.mp heq z)

/-- Whenever `r < n` and `y ≠ 0`, `R(y) R(y)ᵀ ≠ ‖y‖² I_n` (`note_deg.tex:1310-1313`), since an
`n × r` matrix of rank at most `r < n` cannot right-invert onto `ℝ^n`. -/
theorem rightMatrix_mul_transpose_ne_of_lt {r s n : ℕ}
    (F : HurwitzRadon.SumOfSquaresFormula r s n) (hrn : r < n)
    {y : Fin s → ℝ} (hy : y ≠ 0) :
    F.rightMatrix y * (F.rightMatrix y)ᵀ ≠ (∑ j, y j ^ 2) • 1 := by
  intro heq
  have hc : ∑ j, y j ^ 2 ≠ 0 := by
    intro h0
    apply hy
    ext j
    have hj : y j ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ sq_nonneg (y m)).mp h0 j
        (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  let L_map : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ) := Matrix.mulVecLin (F.rightMatrix y)ᵀ
  have hinj : Function.Injective L_map := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have h0 : F.rightMatrix y *ᵥ ((F.rightMatrix y)ᵀ *ᵥ z) = 0 := by
      have hz' : (F.rightMatrix y)ᵀ *ᵥ z = 0 := hz
      rw [hz', Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, heq, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
    exact (smul_eq_zero.mp h0).resolve_left hc
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hle
  omega

/-- Whenever `r < n` and `y ≠ 0`, there exists `z ∈ ℝ^n` with `‖R(y)ᵀ z‖² ≠ ‖y‖² ‖z‖²`
(`note_deg.tex:1310-1316`). -/
theorem exists_rightMatrix_norm_ne_of_lt {r s n : ℕ}
    (F : HurwitzRadon.SumOfSquaresFormula r s n) (hrn : r < n)
    {y : Fin s → ℝ} (hy : y ≠ 0) :
    ∃ z : Fin n → ℝ,
      ∑ i : Fin r, (((F.rightMatrix y)ᵀ *ᵥ z) i) ^ 2 ≠
        (∑ j : Fin s, y j ^ 2) * (∑ k : Fin n, z k ^ 2) :=
  (rightMatrix_mul_transpose_ne_iff_exists_norm_ne F y).mp
    (rightMatrix_mul_transpose_ne_of_lt F hrn hy)

/-- First primal basic relative invariant `Δ_1(X) = x₁₁` in Case (2) (`note_deg.tex:1321`). -/
@[expose] def rank3Case2Delta1 (x₁₁ : ℝ) : ℝ := x₁₁

/-- Second primal basic relative invariant `Δ_2(X) = x₁₁ x₂₂ - ‖y‖²` in Case (2)
(`note_deg.tex:1321`). -/
@[expose] def rank3Case2Delta2 {s : ℕ} (x₁₁ x₂₂ : ℝ) (y : Fin s → ℝ) : ℝ :=
  x₁₁ * x₂₂ - ∑ j, y j ^ 2

/-- Third primal basic relative invariant
`Δ_3(X) = (x₁₁ x₂₂ - ‖y‖²)(x₁₁ x₃₃ - ‖z‖²) - ‖x₁₁ x - R(y)ᵀ z‖²` in Case (2)
(`note_deg.tex:1323`). -/
@[expose] def rank3Case2Delta3 {r s n : ℕ} (F : HurwitzRadon.SumOfSquaresFormula r s n)
    (x₁₁ x₂₂ x₃₃ : ℝ) (x : Fin r → ℝ) (y : Fin s → ℝ) (z : Fin n → ℝ) : ℝ :=
  (x₁₁ * x₂₂ - ∑ j, y j ^ 2) * (x₁₁ * x₃₃ - ∑ k, z k ^ 2) -
    ∑ i, (x₁₁ * x i - ((F.rightMatrix y)ᵀ *ᵥ z) i) ^ 2

/-- Determinant decomposition of `X ∈ (rank3System F hr hs hn).cone` in terms of
`rank3Case2Delta1`, `rank3Case2Delta2`, and `rank3Case2Delta3` (`note_deg.tex:1318-1324`). -/
theorem rank3System_case2_det {r s n : ℕ} (F : HurwitzRadon.SumOfSquaresFormula r s n)
    (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (x₁₁ x₂₂ x₃₃ : ℝ) (x : Fin r → ℝ) (y : Fin s → ℝ) (z : Fin n → ℝ)
    (hX : rank3ParamEquiv F hr hs hn (x₁₁, x₂₂, x₃₃, x, y, z) ∈
      (rank3System F hr hs hn).cone) :
    Matrix.det (rank3ParamEquiv F hr hs hn (x₁₁, x₂₂, x₃₃, x, y, z)).1 =
      (rank3Case2Delta1 x₁₁) ^ ((n : ℤ) - (r : ℤ) - 1) *
        (rank3Case2Delta2 x₁₁ x₂₂ y) ^ (r - 1) *
        rank3Case2Delta3 F x₁₁ x₂₂ x₃₃ x y z :=
  rank3System_det F hr hs hn x₁₁ x₂₂ x₃₃ x y z hX

end PrimalCaseTwo

/-! ### Section 2: Dual Case-(2) Reducibility and Sharp Repair (`note_deg.tex:1326-1342`) -/

section DualCaseTwo

/-- Norm multiplicativity `‖L(ξ) ζ‖² = ‖ξ‖² ‖ζ‖²` (`note_deg.tex:1331`). -/
theorem leftMatrix_mulVec_norm_sq {r s n : ℕ} (F : HurwitzRadon.SumOfSquaresFormula r s n)
    (ξ : Fin r → ℝ) (ζ : Fin s → ℝ) :
    ∑ k : Fin n, ((F.leftMatrix ξ *ᵥ ζ) k) ^ 2 =
      (∑ i : Fin r, ξ i ^ 2) * (∑ j : Fin s, ζ j ^ 2) := by
  simp_rw [F.leftMatrix_mulVec]
  exact (F.sum_sq ξ ζ).symm

/-- When `s = n` and `ξ ≠ 0`, the normalized square matrix `‖ξ‖⁻¹ L(ξ)` is orthogonal
(`note_deg.tex:1329`). -/
theorem leftMatrix_inv_norm_orthogonal {r n : ℕ} (F : HurwitzRadon.SumOfSquaresFormula r n n)
    {ξ : Fin r → ℝ} (hξ : ξ ≠ 0) :
    let U := (Real.sqrt (∑ i, ξ i ^ 2))⁻¹ • F.leftMatrix ξ
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 := by
  have hc_ne : ∑ i, ξ i ^ 2 ≠ 0 := by
    intro h0
    apply hξ
    ext i
    have hi : ξ i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ sq_nonneg (ξ m)).mp h0 i
        (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  have hc_pos : 0 < ∑ i, ξ i ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun m _ ↦ sq_nonneg (ξ m)) (Ne.symm hc_ne)
  have hsq : Real.sqrt (∑ i, ξ i ^ 2) * Real.sqrt (∑ i, ξ i ^ 2) = ∑ i, ξ i ^ 2 :=
    Real.mul_self_sqrt hc_pos.le
  intro U
  have hleft : Uᵀ * U = 1 := by
    dsimp only [U]
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      F.transpose_leftMatrix_mul_leftMatrix ξ, smul_smul, ← mul_inv, hsq,
      inv_mul_cancel₀ hc_ne, one_smul]
  exact ⟨hleft, matrix_mul_eq_one_of_left_inv hleft⟩

/-- The literal cubic expression written in `note_deg.tex:1338`:
`ξ₁₁ ξ₂₂ ξ₃₃ + 2 ⟨η, L(ξ) ζ⟩ - ξ₁₁ ‖ξ‖² - ξ₂₂ ‖ζ‖² - ξ₃₃ ‖η‖²` (missing the transpose on `L(ξ)`). -/
@[expose] def rank3DualLiteralDelta1 {r n : ℕ} (F : HurwitzRadon.SumOfSquaresFormula r n n)
    (ξ₁₁ ξ₂₂ ξ₃₃ : ℝ) (ξ : Fin r → ℝ) (η ζ : Fin n → ℝ) : ℝ :=
  ξ₁₁ * ξ₂₂ * ξ₃₃ + 2 * (η ⬝ᵥ (F.leftMatrix ξ *ᵥ ζ)) -
    ξ₁₁ * (∑ i, ξ i ^ 2) - ξ₂₂ * (∑ k, ζ k ^ 2) - ξ₃₃ * (∑ j, η j ^ 2)

/-- Definitional expansion of `rank3DualLiteralDelta1`. -/
theorem rank3DualLiteralDelta1_def {r n : ℕ} (F : HurwitzRadon.SumOfSquaresFormula r n n)
    (ξ₁₁ ξ₂₂ ξ₃₃ : ℝ) (ξ : Fin r → ℝ) (η ζ : Fin n → ℝ) :
    rank3DualLiteralDelta1 F ξ₁₁ ξ₂₂ ξ₃₃ ξ η ζ =
      ξ₁₁ * ξ₂₂ * ξ₃₃ + 2 * (η ⬝ᵥ (F.leftMatrix ξ *ᵥ ζ)) -
        ξ₁₁ * (∑ i, ξ i ^ 2) - ξ₂₂ * (∑ k, ζ k ^ 2) - ξ₃₃ * (∑ j, η j ^ 2) := rfl

/-- Repaired first basic relative invariant `Δ'_1(Ξ)` of `rank3DualCone F` when `s = n`:
`ξ₁₁ ξ₂₂ ξ₃₃ + 2 ⟨η, L(ξ)ᵀ ζ⟩ - ξ₁₁ ‖ξ‖² - ξ₂₂ ‖ζ‖² - ξ₃₃ ‖η‖²` (repairing `note_deg.tex:1338`). -/
@[expose] def rank3DualRepairedDelta1 {r n : ℕ} (F : HurwitzRadon.SumOfSquaresFormula r n n)
    (ξ₁₁ ξ₂₂ ξ₃₃ : ℝ) (ξ : Fin r → ℝ) (η ζ : Fin n → ℝ) : ℝ :=
  ξ₁₁ * ξ₂₂ * ξ₃₃ + 2 * (η ⬝ᵥ ((F.leftMatrix ξ)ᵀ *ᵥ ζ)) -
    ξ₁₁ * (∑ i, ξ i ^ 2) - ξ₂₂ * (∑ k, ζ k ^ 2) - ξ₃₃ * (∑ j, η j ^ 2)

/-- Definitional expansion of `rank3DualRepairedDelta1`. -/
theorem rank3DualRepairedDelta1_def {r n : ℕ} (F : HurwitzRadon.SumOfSquaresFormula r n n)
    (ξ₁₁ ξ₂₂ ξ₃₃ : ℝ) (ξ : Fin r → ℝ) (η ζ : Fin n → ℝ) :
    rank3DualRepairedDelta1 F ξ₁₁ ξ₂₂ ξ₃₃ ξ η ζ =
      ξ₁₁ * ξ₂₂ * ξ₃₃ + 2 * (η ⬝ᵥ ((F.leftMatrix ξ)ᵀ *ᵥ ζ)) -
        ξ₁₁ * (∑ i, ξ i ^ 2) - ξ₂₂ * (∑ k, ζ k ^ 2) - ξ₃₃ * (∑ j, η j ^ 2) := rfl

/-- Second dual basic relative invariant `Δ'_2(Ξ) = ξ₂₂ ξ₃₃ - ‖ξ‖²` (`note_deg.tex:1339`). -/
@[expose] def rank3DualDelta2 {r : ℕ} (ξ₂₂ ξ₃₃ : ℝ) (ξ : Fin r → ℝ) : ℝ :=
  ξ₂₂ * ξ₃₃ - ∑ i, ξ i ^ 2

/-- Third dual basic relative invariant `Δ'_3(Ξ) = ξ₃₃` (`note_deg.tex:1340`). -/
@[expose] def rank3DualDelta3 (ξ₃₃ : ℝ) : ℝ := ξ₃₃

/-- Equivalent adjoint formulation of `rank3DualRepairedDelta1` using `⟨ζ, L(ξ) η⟩`. -/
theorem rank3DualRepairedDelta1_eq_zeta_dot {r n : ℕ}
    (F : HurwitzRadon.SumOfSquaresFormula r n n)
    (ξ₁₁ ξ₂₂ ξ₃₃ : ℝ) (ξ : Fin r → ℝ) (η ζ : Fin n → ℝ) :
    rank3DualRepairedDelta1 F ξ₁₁ ξ₂₂ ξ₃₃ ξ η ζ =
      ξ₁₁ * ξ₂₂ * ξ₃₃ + 2 * (ζ ⬝ᵥ (F.leftMatrix ξ *ᵥ η)) -
        ξ₁₁ * (∑ i, ξ i ^ 2) - ξ₂₂ * (∑ k, ζ k ^ 2) - ξ₃₃ * (∑ j, η j ^ 2) := by
  rw [rank3DualRepairedDelta1_def]
  have hadj : η ⬝ᵥ ((F.leftMatrix ξ)ᵀ *ᵥ ζ) = ζ ⬝ᵥ (F.leftMatrix ξ *ᵥ η) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  rw [hadj]

/-- Exact reducible factorization of the dual quartic factor when `s = n` (`note_deg.tex:1333-1338`
repaired): the quartic factor equals `ξ₃₃ * rank3DualRepairedDelta1`. -/
theorem rank3Dual_quartic_eq_mul_repaired_delta1 {r n : ℕ}
    (F : HurwitzRadon.SumOfSquaresFormula r n n)
    (ξ₁₁ ξ₂₂ ξ₃₃ : ℝ) (ξ : Fin r → ℝ) (η ζ : Fin n → ℝ) :
    (ξ₁₁ * ξ₃₃ - ∑ k, ζ k ^ 2) * (ξ₂₂ * ξ₃₃ - ∑ i, ξ i ^ 2) -
        ∑ j, (ξ₃₃ * η j - ((F.leftMatrix ξ)ᵀ *ᵥ ζ) j) ^ 2 =
      ξ₃₃ * rank3DualRepairedDelta1 F ξ₁₁ ξ₂₂ ξ₃₃ ξ η ζ := by
  have hsum : ∑ j, (ξ₃₃ * η j - ((F.leftMatrix ξ)ᵀ *ᵥ ζ) j) ^ 2 =
      ξ₃₃ ^ 2 * (∑ j, η j ^ 2) - 2 * ξ₃₃ * (η ⬝ᵥ ((F.leftMatrix ξ)ᵀ *ᵥ ζ)) +
        ∑ j, (((F.leftMatrix ξ)ᵀ *ᵥ ζ) j) ^ 2 := by
    have h1 : ∀ j, (ξ₃₃ * η j - ((F.leftMatrix ξ)ᵀ *ᵥ ζ) j) ^ 2 =
        (ξ₃₃ ^ 2 * η j ^ 2 - 2 * ξ₃₃ * (η j * ((F.leftMatrix ξ)ᵀ *ᵥ ζ) j)) +
          (((F.leftMatrix ξ)ᵀ *ᵥ ζ) j) ^ 2 := fun j ↦ by ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rfl
  rw [hsum, transpose_leftMatrix_mulVec_norm_sq F ξ ζ, rank3DualRepairedDelta1_def]
  ring

/-- Repaired characterization of `rank3DualCone F` when `s = n` in terms of `Δ'_3`, `Δ'_2`, and
`rank3DualRepairedDelta1`. -/
theorem rank3DualParamEquiv_mem_cone_iff_repaired {r n : ℕ}
    (F : HurwitzRadon.SumOfSquaresFormula r n n) (hr : 0 < r) (hn : 0 < n)
    (ξ₁₁ ξ₂₂ ξ₃₃ : ℝ) (ξ : Fin r → ℝ) (η ζ : Fin n → ℝ) :
    rank3DualParamEquiv F hr hn hn (ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ) ∈ rank3DualCone F ↔
      0 < rank3DualDelta3 ξ₃₃ ∧
      0 < rank3DualDelta2 ξ₂₂ ξ₃₃ ξ ∧
      0 < rank3DualRepairedDelta1 F ξ₁₁ ξ₂₂ ξ₃₃ ξ η ζ := by
  rw [rank3DualParamEquiv_mem_cone_iff F hr hn hn, rank3Dual_quartic_eq_mul_repaired_delta1]
  dsimp only [rank3DualDelta3, rank3DualDelta2]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (mul_pos_iff_of_pos_left h1).mp h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, mul_pos h1 h3⟩

/-- Repaired determinant identity on `rank3DualCone F` when `s = n`:
`det Ξ = (ξ₂₂ ξ₃₃ - ‖ξ‖²)^(n - 1) * rank3DualRepairedDelta1`. -/
theorem rank3Dual_repaired_delta1_det {r n : ℕ} (F : HurwitzRadon.SumOfSquaresFormula r n n)
    (hr : 0 < r) (hn : 0 < n) (ξ₁₁ ξ₂₂ ξ₃₃ : ℝ) (ξ : Fin r → ℝ) (η ζ : Fin n → ℝ)
    (hΞ : rank3DualParamEquiv F hr hn hn (ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ) ∈ rank3DualCone F) :
    Matrix.det (rank3DualParamEquiv F hr hn hn (ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ)).1 =
      (rank3DualDelta2 ξ₂₂ ξ₃₃ ξ) ^ (n - 1) *
        rank3DualRepairedDelta1 F ξ₁₁ ξ₂₂ ξ₃₃ ξ η ζ := by
  have hξ33 : 0 < ξ₃₃ :=
    ((rank3DualParamEquiv_mem_cone_iff F hr hn hn _ _ _ _ _ _).mp hΞ).1
  rw [rank3DualCone_det F hr hn hn _ _ _ _ _ _ hΞ,
    rank3Dual_quartic_eq_mul_repaired_delta1]
  dsimp only [rank3DualDelta2]
  have hexp : (n : ℤ) - n - 1 = -1 := by omega
  rw [hexp, _root_.zpow_neg_one]
  field_simp [hξ33.ne']

end DualCaseTwo

/-! ### Section 3: Public Non-Vacuity Witness and Counterexample to Literal Line 1338 -/

section CounterexampleLine1338

private lemma finrank_ker_sub_id_of_anticomm_invol
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (P J : V →ₗ[ℝ] V) (hP : P.comp P = LinearMap.id) (hJ : J.comp J = LinearMap.id)
    (hPJ : P.comp J = -(J.comp P)) :
    2 * Module.finrank ℝ (LinearMap.ker (P - LinearMap.id)) = Module.finrank ℝ V := by
  let Vp : Submodule ℝ V := LinearMap.ker (P - LinearMap.id)
  let Vm : Submodule ℝ V := LinearMap.ker (P + LinearMap.id)
  have hPP : ∀ v : V, P (P v) = v := fun v ↦ LinearMap.congr_fun hP v
  have hJJ : ∀ v : V, J (J v) = v := fun v ↦ LinearMap.congr_fun hJ v
  have hPJv : ∀ v : V, P (J v) = -J (P v) := fun v ↦ LinearMap.congr_fun hPJ v
  have hmem_p : ∀ v : V, v ∈ Vp ↔ P v = v := fun v ↦ by simp [Vp, sub_eq_zero]
  have hmem_m : ∀ v : V, v ∈ Vm ↔ P v = -v := fun v ↦ by simp [Vm, add_eq_zero_iff_eq_neg]
  have hinf : (Vp ⊓ Vm : Submodule ℝ V) = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf, hmem_p, hmem_m] at hv
    rw [Submodule.mem_bot]
    have hsum : P v + v = 0 := by rw [hv.2, neg_add_cancel]
    rw [hv.1, ← two_smul ℝ v] at hsum
    exact (smul_eq_zero.mp hsum).resolve_left (by norm_num)
  have hsup : (Vp ⊔ Vm : Submodule ℝ V) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    let v₁ : V := (2⁻¹ : ℝ) • (v + P v)
    let v₂ : V := (2⁻¹ : ℝ) • (v - P v)
    have hv₁ : v₁ ∈ Vp := by
      rw [hmem_p]; dsimp only [v₁]; rw [map_smul, map_add, hPP v, add_comm]
    have hv₂ : v₂ ∈ Vm := by
      rw [hmem_m]; dsimp only [v₂]; rw [map_smul, map_sub, hPP v, ← smul_neg, neg_sub]
    have hab : (v + P v) + (v - P v) = (2 : ℝ) • v := by rw [two_smul]; abel
    have hsum : v₁ + v₂ = v := by
      dsimp only [v₁, v₂]; rw [← smul_add, hab, smul_smul]; norm_num
    rw [← hsum]
    exact Submodule.add_mem_sup hv₁ hv₂
  let eJ : Vp ≃ₗ[ℝ] Vm :=
    { toFun := fun x ↦ ⟨J x.1, (hmem_m _).mpr (by rw [hPJv, (hmem_p _).mp x.2])⟩
      invFun := fun y ↦ ⟨J y.1, (hmem_p _).mpr (by
        rw [hPJv, (hmem_m _).mp y.2, map_neg, neg_neg])⟩
      left_inv := fun x ↦ Subtype.ext (hJJ x.1)
      right_inv := fun y ↦ Subtype.ext (hJJ y.1)
      map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add J x₁.1 x₂.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul J c x.1) }
  have heq_dim : Module.finrank ℝ Vp = Module.finrank ℝ Vm := eJ.finrank_eq
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq Vp Vm
  have hbot_dim : Module.finrank ℝ (⊥ : Submodule ℝ V) = 0 := finrank_bot ℝ V
  rw [hsup, hinf, finrank_top, hbot_dim, add_zero] at hdim
  dsimp only [Vp, Vm] at heq_dim hdim ⊢
  omega

private lemma dotProduct_mulVec_eq_zero_of_skew {m : ℕ}
    {K : Matrix (Fin m) (Fin m) ℝ} (hskew : Kᵀ = -K) (v : Fin m → ℝ) :
    v ⬝ᵥ (K *ᵥ v) = 0 := by
  have h1 : v ⬝ᵥ (K *ᵥ v) = (Kᵀ *ᵥ v) ⬝ᵥ v := by
    rw [dotProduct_mulVec]
    have hvt : v ᵥ* K = Kᵀ *ᵥ v := by
      have := vecMul_transpose Kᵀ v
      rwa [Matrix.transpose_transpose] at this
    rw [hvt]
  rw [hskew, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm (K *ᵥ v) v] at h1
  linarith

/-- Non-vacuity witness for Case (2) (`1 ≤ r < s = n`): `(6, 8, 8)` is Hurwitz-admissible
(`6 ≤ ρ(8) = 8`). -/
theorem isHurwitzAdmissible_6_8_8 : HurwitzRadon.IsHurwitzAdmissible 6 8 8 := by
  rw [HurwitzRadon.isHurwitzAdmissible_self_iff (by decide) (by decide)]
  have hrh : TauCeti.radonHurwitz 8 = 8 :=
    (TauCeti.radonHurwitz_eq_self_iff (by decide : 8 ≠ 0)).mpr (Or.inr (Or.inr (Or.inr rfl)))
  omega

/-- Non-emptiness of `HurwitzRadon.SumOfSquaresFormula 6 8 8`. -/
theorem nonempty_sumOfSquaresFormula_6_8_8 :
    Nonempty (HurwitzRadon.SumOfSquaresFormula 6 8 8) :=
  HurwitzRadon.isHurwitzAdmissible_iff.mp isHurwitzAdmissible_6_8_8

/-- No real sum-of-squares formula of size `(6, 8, 8)` can have `L(ξ)` symmetric for all `ξ`:
six pairwise-anticommuting symmetric involutions on `ℝ^8` would force `4 ≤ 2` on their joint
Clifford `+1`-eigenspace. -/
theorem exists_leftMatrix_not_symmetric_6_8_8
    (F : HurwitzRadon.SumOfSquaresFormula 6 8 8) :
    ∃ ξ : Fin 6 → ℝ, (F.leftMatrix ξ)ᵀ ≠ F.leftMatrix ξ := by
  by_contra hno
  have hsym : ∀ ξ : Fin 6 → ℝ, (F.leftMatrix ξ)ᵀ = F.leftMatrix ξ := fun ξ ↦ by
    by_contra hne
    exact hno ⟨ξ, hne⟩
  let A : Fin 6 → Matrix (Fin 8) (Fin 8) ℝ := fun m ↦ F.leftMatrix (Pi.single m 1)
  have hA_sym : ∀ m : Fin 6, (A m)ᵀ = A m := fun m ↦ hsym _
  have hA_sq : ∀ m : Fin 6, A m * A m = 1 := by
    intro m
    have h := F.transpose_leftMatrix_mul_leftMatrix (Pi.single m 1)
    rw [hA_sym m] at h
    have h1 : ∑ i : Fin 6, ((Pi.single m 1 : Fin 6 → ℝ) i) ^ 2 = 1 := by
      simp [Pi.single_apply]
    rwa [h1, one_smul] at h
  have hA_anti : ∀ {m k : Fin 6}, m ≠ k → A m * A k = -(A k * A m) := by
    intro m k hne
    let u : Fin 6 → ℝ := Pi.single m 1 + Pi.single k 1
    have hLu : F.leftMatrix u = A m + A k := map_add F.leftMatrix _ _
    have hu_sq : ∑ i : Fin 6, u i ^ 2 = 2 := by
      have hpw : ∀ i : Fin 6, u i ^ 2 =
          (if i = m then (1 : ℝ) else 0) + (if i = k then (1 : ℝ) else 0) := by
        intro i
        dsimp only [u, Pi.add_apply, Pi.single_apply]
        by_cases him : i = m
        · subst him; simp [hne]
        · by_cases hik : i = k
          · subst hik; simp [him]
          · simp [him, hik]
      simp_rw [hpw]
      rw [Finset.sum_add_distrib]
      simp
      norm_num
    have h := F.transpose_leftMatrix_mul_leftMatrix u
    rw [hLu, Matrix.transpose_add, hA_sym m, hA_sym k, hu_sq, two_smul] at h
    ext a b
    have hab := congrFun (congrFun h a) b
    simp only [Matrix.add_mul, Matrix.mul_add, hA_sq, Matrix.add_apply] at hab
    simp only [Matrix.neg_apply]
    linarith
  have hmul_self : ∀ (m : Fin 6) (X : Matrix (Fin 8) (Fin 8) ℝ),
      A m * (A m * X) = X := fun m X ↦ by
    rw [← Matrix.mul_assoc, hA_sq m, Matrix.one_mul]
  have hmul_swap : ∀ {m k : Fin 6}, m ≠ k → ∀ X : Matrix (Fin 8) (Fin 8) ℝ,
      A m * (A k * X) = -(A k * (A m * X)) := fun hne X ↦ by
    rw [← Matrix.mul_assoc, hA_anti hne, Matrix.neg_mul, Matrix.mul_assoc]
  let M₁ : Matrix (Fin 8) (Fin 8) ℝ := A 0 * (A 1 * (A 2 * A 3))
  have hA3_M1 : A 3 * M₁ = -(A 0 * (A 1 * A 2)) := by
    dsimp only [M₁]
    rw [hmul_swap (by decide : (3 : Fin 6) ≠ 0), hmul_swap (by decide : (3 : Fin 6) ≠ 1),
      Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc (A 3) (A 2), hA_anti (by decide),
      Matrix.neg_mul, Matrix.mul_assoc (A 2), hA_sq 3, Matrix.mul_one,
      Matrix.mul_neg, Matrix.mul_neg]
  have hM1_A3 : M₁ * A 3 = -(A 3 * M₁) := by
    have hL : M₁ * A 3 = A 0 * (A 1 * A 2) := by
      dsimp only [M₁]
      simp only [Matrix.mul_assoc, hA_sq 3, Matrix.mul_one]
    rw [hL, hA3_M1, neg_neg]
  have hM1_sq : M₁ * M₁ = 1 := by
    have h1 : M₁ * M₁ = A 0 * (A 1 * (A 2 * (A 3 * M₁))) := by
      dsimp only [M₁]; simp only [Matrix.mul_assoc]
    rw [h1, hA3_M1, Matrix.mul_neg, Matrix.mul_neg, Matrix.mul_neg,
      hmul_swap (by decide : (2 : Fin 6) ≠ 0), hmul_swap (by decide : (2 : Fin 6) ≠ 1)]
    simp only [Matrix.mul_neg, neg_neg, hA_sq, Matrix.mul_one]
    rw [hmul_swap (by decide : (1 : Fin 6) ≠ 0), Matrix.mul_neg, neg_neg, hmul_self 0, hA_sq 1]
  have hM1_comm : ∀ {k : Fin 6},
      k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → M₁ * A k = A k * M₁ := by
    intro k hk0 hk1 hk2 hk3
    dsimp only [M₁]
    have hstep : A k * (A 0 * (A 1 * (A 2 * A 3))) =
         A 0 * (A 1 * (A 2 * (A 3 * A k))) := by
      rw [hmul_swap hk0, hmul_swap hk1, Matrix.mul_neg, neg_neg,
        hmul_swap hk2, hA_anti hk3]
      simp only [Matrix.mul_neg, neg_neg]
    rw [hstep]
    simp only [Matrix.mul_assoc]
  let P₁ : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) := Matrix.mulVecLin M₁
  let J₁ : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) := Matrix.mulVecLin (A 3)
  have hP₁ : P₁.comp P₁ = LinearMap.id := by
    refine LinearMap.ext fun v ↦ ?_
    change M₁ *ᵥ (M₁ *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, hM1_sq, Matrix.one_mulVec]
  have hJ₁ : J₁.comp J₁ = LinearMap.id := by
    refine LinearMap.ext fun v ↦ ?_
    change A 3 *ᵥ (A 3 *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, hA_sq 3, Matrix.one_mulVec]
  have hP₁J₁ : P₁.comp J₁ = -(J₁.comp P₁) := by
    refine LinearMap.ext fun v ↦ ?_
    change M₁ *ᵥ (A 3 *ᵥ v) = -(A 3 *ᵥ (M₁ *ᵥ v))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM1_A3, Matrix.neg_mulVec]
  let W₁ : Submodule ℝ (Fin 8 → ℝ) := LinearMap.ker (P₁ - LinearMap.id)
  have hmem_W₁ : ∀ x : Fin 8 → ℝ, x ∈ W₁ ↔ M₁ *ᵥ x = x := fun x ↦ by
    simp [W₁, P₁, sub_eq_zero]
  have hdim_W₁ : Module.finrank ℝ W₁ = 4 := by
    have h := finrank_ker_sub_id_of_anticomm_invol P₁ J₁ hP₁ hJ₁ hP₁J₁
    rw [Module.finrank_fin_fun] at h
    change 2 * Module.finrank ℝ W₁ = 8 at h
    omega
  have hA4_W₁ : ∀ x : W₁, A 4 *ᵥ x.1 ∈ W₁ := fun x ↦ by
    rw [hmem_W₁, Matrix.mulVec_mulVec, hM1_comm (by decide) (by decide) (by decide) (by decide),
      ← Matrix.mulVec_mulVec, (hmem_W₁ x.1).mp x.2]
  have hA5_W₁ : ∀ x : W₁, A 5 *ᵥ x.1 ∈ W₁ := fun x ↦ by
    rw [hmem_W₁, Matrix.mulVec_mulVec, hM1_comm (by decide) (by decide) (by decide) (by decide),
      ← Matrix.mulVec_mulVec, (hmem_W₁ x.1).mp x.2]
  let P₂ : W₁ →ₗ[ℝ] W₁ :=
    { toFun := fun x ↦ ⟨A 4 *ᵥ x.1, hA4_W₁ x⟩
      map_add' := fun x y ↦ by apply Subtype.ext; exact Matrix.mulVec_add _ x.1 y.1
      map_smul' := fun c x ↦ by apply Subtype.ext; exact Matrix.mulVec_smul _ c x.1 }
  let J₂ : W₁ →ₗ[ℝ] W₁ :=
    { toFun := fun x ↦ ⟨A 5 *ᵥ x.1, hA5_W₁ x⟩
      map_add' := fun x y ↦ by apply Subtype.ext; exact Matrix.mulVec_add _ x.1 y.1
      map_smul' := fun c x ↦ by apply Subtype.ext; exact Matrix.mulVec_smul _ c x.1 }
  have hP₂ : P₂.comp P₂ = LinearMap.id := by
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    change A 4 *ᵥ (A 4 *ᵥ x.1) = x.1
    rw [Matrix.mulVec_mulVec, hA_sq 4, Matrix.one_mulVec]
  have hJ₂ : J₂.comp J₂ = LinearMap.id := by
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    change A 5 *ᵥ (A 5 *ᵥ x.1) = x.1
    rw [Matrix.mulVec_mulVec, hA_sq 5, Matrix.one_mulVec]
  have hP₂J₂ : P₂.comp J₂ = -(J₂.comp P₂) := by
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    change A 4 *ᵥ (A 5 *ᵥ x.1) = -(A 5 *ᵥ (A 4 *ᵥ x.1))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hA_anti (by decide), Matrix.neg_mulVec]
  let W₁₂ : Submodule ℝ W₁ := LinearMap.ker (P₂ - LinearMap.id)
  have hdim_W₁₂ : Module.finrank ℝ W₁₂ = 2 := by
    have h := finrank_ker_sub_id_of_anticomm_invol P₂ J₂ hP₂ hJ₂ hP₂J₂
    rw [hdim_W₁] at h
    change 2 * Module.finrank ℝ W₁₂ = 4 at h
    omega
  have hW₁₂_ne : W₁₂ ≠ ⊥ := by
    intro hbot
    have hbot_dim : Module.finrank ℝ (⊥ : Submodule ℝ W₁) = 0 := finrank_bot ℝ W₁
    rw [hbot, hbot_dim] at hdim_W₁₂
    omega
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW₁₂_ne
  let v : Fin 8 → ℝ := w₀.1
  have hv_ne : v ≠ 0 := fun hv0 ↦ hw₀_ne (Subtype.ext hv0)
  have hv_pos : 0 < v ⬝ᵥ v := by
    have hsum_ne : ∑ a : Fin 8, v a ^ 2 ≠ 0 := by
      intro h0
      apply hv_ne
      ext a
      have ha : v a ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg (v b)).mp h0 a
          (Finset.mem_univ a)
      exact sq_eq_zero_iff.mp ha
    have hsum_pos : 0 < ∑ a : Fin 8, v a ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun b _ ↦ sq_nonneg (v b)) (Ne.symm hsum_ne)
    simpa [dotProduct, sq] using hsum_pos
  have hv_M₁ : M₁ *ᵥ v = v := (hmem_W₁ v).mp w₀.2
  have hv_A4 : A 4 *ᵥ v = v := by
    have h0 : P₂ w₀ - w₀ = 0 := LinearMap.mem_ker.mp hw₀_mem
    exact congrArg Subtype.val (sub_eq_zero.mp h0)
  have hM1_anti0 : M₁ * A 0 = -(A 0 * M₁) := by
    have hR : A 0 * M₁ = A 1 * (A 2 * A 3) := hmul_self 0 _
    have hL : M₁ * A 0 = -(A 1 * (A 2 * A 3)) := by
      have h03 : (A 2 * A 3) * A 0 = A 0 * (A 2 * A 3) := by
        rw [Matrix.mul_assoc, hA_anti (by decide : (3 : Fin 6) ≠ 0), Matrix.mul_neg,
          ← Matrix.mul_assoc, hA_anti (by decide : (2 : Fin 6) ≠ 0), Matrix.neg_mul,
          neg_neg, Matrix.mul_assoc]
      dsimp only [M₁]
      rw [Matrix.mul_assoc (A 0), Matrix.mul_assoc (A 1), h03,
        hmul_swap (by decide : (1 : Fin 6) ≠ 0), Matrix.mul_neg, hmul_self 0]
    rw [hL, hR]
  have hM1_anti1 : M₁ * A 1 = -(A 1 * M₁) := by
    have hR : A 1 * M₁ = -(A 0 * (A 2 * A 3)) := by
      dsimp only [M₁]
      rw [hmul_swap (by decide : (1 : Fin 6) ≠ 0), hmul_self 1]
    have hL : M₁ * A 1 = A 0 * (A 2 * A 3) := by
      have h13 : (A 2 * A 3) * A 1 = A 1 * (A 2 * A 3) := by
        rw [Matrix.mul_assoc, hA_anti (by decide : (3 : Fin 6) ≠ 1), Matrix.mul_neg,
          ← Matrix.mul_assoc, hA_anti (by decide : (2 : Fin 6) ≠ 1), Matrix.neg_mul,
          neg_neg, Matrix.mul_assoc]
      dsimp only [M₁]
      rw [Matrix.mul_assoc (A 0), Matrix.mul_assoc (A 1), h13, hmul_self 1]
    rw [hL, hR, neg_neg]
  have hM1_anti2 : M₁ * A 2 = -(A 2 * M₁) := by
    have hR : A 2 * M₁ = A 0 * (A 1 * A 3) := by
      dsimp only [M₁]
      rw [hmul_swap (by decide : (2 : Fin 6) ≠ 0), hmul_swap (by decide : (2 : Fin 6) ≠ 1),
        Matrix.mul_neg, neg_neg, hmul_self 2]
    have hL : M₁ * A 2 = -(A 0 * (A 1 * A 3)) := by
      dsimp only [M₁]
      rw [Matrix.mul_assoc (A 0), Matrix.mul_assoc (A 1), Matrix.mul_assoc (A 2),
        hA_anti (by decide : (3 : Fin 6) ≠ 2), Matrix.mul_neg, Matrix.mul_neg, Matrix.mul_neg,
        ← Matrix.mul_assoc (A 2) (A 2), hA_sq 2, Matrix.one_mul]
    rw [hL, hR]
  have hpair_comm : ∀ {C X Y : Matrix (Fin 8) (Fin 8) ℝ},
      C * X = -(X * C) → C * Y = -(Y * C) → C * (X * Y) = (X * Y) * C := by
    intro C X Y hX hY
    rw [← Matrix.mul_assoc, hX, Matrix.neg_mul, Matrix.mul_assoc, hY, Matrix.mul_neg,
      neg_neg, Matrix.mul_assoc]
  let B : Fin 4 → Matrix (Fin 8) (Fin 8) ℝ := ![1, A 0 * A 1, A 0 * A 2, A 1 * A 2]
  have hB_M₁ : ∀ t : Fin 4, M₁ * B t = B t * M₁ := by
    intro t
    fin_cases t
    · simp [B]
    · exact hpair_comm hM1_anti0 hM1_anti1
    · exact hpair_comm hM1_anti0 hM1_anti2
    · exact hpair_comm hM1_anti1 hM1_anti2
  have hB_A4 : ∀ t : Fin 4, A 4 * B t = B t * A 4 := by
    intro t
    fin_cases t
    · simp [B]
    · exact hpair_comm (hA_anti (by decide)) (hA_anti (by decide))
    · exact hpair_comm (hA_anti (by decide)) (hA_anti (by decide))
    · exact hpair_comm (hA_anti (by decide)) (hA_anti (by decide))
  have hpair_skew : ∀ {p q : Fin 6}, p ≠ q → (A p * A q)ᵀ = -(A p * A q) := by
    intro p q hpq
    rw [Matrix.transpose_mul, hA_sym q, hA_sym p, hA_anti hpq.symm]
  have hpair_orth : ∀ {p q : Fin 6}, p ≠ q → (A p * A q)ᵀ * (A p * A q) = 1 := by
    intro p q hpq
    rw [Matrix.transpose_mul, hA_sym q, hA_sym p, Matrix.mul_assoc, hmul_self p, hA_sq q]
  have hB_self : ∀ t : Fin 4, (B t)ᵀ * B t = 1 := by
    intro t
    fin_cases t
    · simp [B]
    · exact hpair_orth (by decide)
    · exact hpair_orth (by decide)
    · exact hpair_orth (by decide)
  have hB_skew_ne : ∀ {t s : Fin 4}, t ≠ s →
      ((B t)ᵀ * B s)ᵀ = -((B t)ᵀ * B s) := by
    intro t s hts
    fin_cases t <;> fin_cases s <;> try exact absurd rfl hts
    · simpa [B] using hpair_skew (by decide : (0 : Fin 6) ≠ 1)
    · simpa [B] using hpair_skew (by decide : (0 : Fin 6) ≠ 2)
    · simpa [B] using hpair_skew (by decide : (1 : Fin 6) ≠ 2)
    · change ((A 0 * A 1)ᵀ * 1)ᵀ = -((A 0 * A 1)ᵀ * 1)
      rw [Matrix.mul_one, Matrix.transpose_transpose, hpair_skew (by decide : (0 : Fin 6) ≠ 1),
        neg_neg]
    · have hmul : (A 0 * A 1)ᵀ * (A 0 * A 2) = A 1 * A 2 := by
        rw [hpair_skew (by decide : (0 : Fin 6) ≠ 1), Matrix.neg_mul, Matrix.mul_assoc,
          hmul_swap (by decide : (1 : Fin 6) ≠ 0), Matrix.mul_neg, neg_neg, hmul_self 0]
      change ((A 0 * A 1)ᵀ * (A 0 * A 2))ᵀ = -((A 0 * A 1)ᵀ * (A 0 * A 2))
      rw [hmul]
      exact hpair_skew (by decide : (1 : Fin 6) ≠ 2)
    · have hmul : (A 0 * A 1)ᵀ * (A 1 * A 2) = -(A 0 * A 2) := by
        rw [hpair_skew (by decide : (0 : Fin 6) ≠ 1), Matrix.neg_mul, Matrix.mul_assoc,
          hmul_self 1]
      change ((A 0 * A 1)ᵀ * (A 1 * A 2))ᵀ = -((A 0 * A 1)ᵀ * (A 1 * A 2))
      rw [hmul, Matrix.transpose_neg, hpair_skew (by decide : (0 : Fin 6) ≠ 2)]
    · change ((A 0 * A 2)ᵀ * 1)ᵀ = -((A 0 * A 2)ᵀ * 1)
      rw [Matrix.mul_one, Matrix.transpose_transpose, hpair_skew (by decide : (0 : Fin 6) ≠ 2),
        neg_neg]
    · have hmul : (A 0 * A 2)ᵀ * (A 0 * A 1) = -(A 1 * A 2) := by
        rw [hpair_skew (by decide : (0 : Fin 6) ≠ 2), Matrix.neg_mul, Matrix.mul_assoc,
          hmul_swap (by decide : (2 : Fin 6) ≠ 0), Matrix.mul_neg, neg_neg, hmul_self 0,
          hA_anti (by decide : (2 : Fin 6) ≠ 1)]
      change ((A 0 * A 2)ᵀ * (A 0 * A 1))ᵀ = -((A 0 * A 2)ᵀ * (A 0 * A 1))
      rw [hmul, Matrix.transpose_neg, hpair_skew (by decide : (1 : Fin 6) ≠ 2)]
    · have hmul : (A 0 * A 2)ᵀ * (A 1 * A 2) = A 0 * A 1 := by
        rw [hpair_skew (by decide : (0 : Fin 6) ≠ 2), Matrix.neg_mul, Matrix.mul_assoc,
          hmul_swap (by decide : (2 : Fin 6) ≠ 1), Matrix.mul_neg, neg_neg,
          ← Matrix.mul_assoc (A 0), Matrix.mul_assoc (A 0), hA_sq 2, Matrix.mul_one]
      change ((A 0 * A 2)ᵀ * (A 1 * A 2))ᵀ = -((A 0 * A 2)ᵀ * (A 1 * A 2))
      rw [hmul]
      exact hpair_skew (by decide : (0 : Fin 6) ≠ 1)
    · change ((A 1 * A 2)ᵀ * 1)ᵀ = -((A 1 * A 2)ᵀ * 1)
      rw [Matrix.mul_one, Matrix.transpose_transpose, hpair_skew (by decide : (1 : Fin 6) ≠ 2),
        neg_neg]
    · have hmul : (A 1 * A 2)ᵀ * (A 0 * A 1) = A 0 * A 2 := by
        rw [Matrix.transpose_mul, hA_sym 2, hA_sym 1, Matrix.mul_assoc,
          hmul_swap (by decide : (1 : Fin 6) ≠ 0), hA_sq 1, Matrix.mul_one,
          Matrix.mul_neg, hA_anti (by decide : (2 : Fin 6) ≠ 0), neg_neg]
      change ((A 1 * A 2)ᵀ * (A 0 * A 1))ᵀ = -((A 1 * A 2)ᵀ * (A 0 * A 1))
      rw [hmul]
      exact hpair_skew (by decide : (0 : Fin 6) ≠ 2)
    · have hmul : (A 1 * A 2)ᵀ * (A 0 * A 2) = -(A 0 * A 1) := by
        rw [Matrix.transpose_mul, hA_sym 2, hA_sym 1, Matrix.mul_assoc,
          hmul_swap (by decide : (1 : Fin 6) ≠ 0), Matrix.mul_neg,
          hmul_swap (by decide : (2 : Fin 6) ≠ 0), neg_neg,
          hmul_swap (by decide : (2 : Fin 6) ≠ 1), hA_sq 2, Matrix.mul_one, Matrix.mul_neg]
      change ((A 1 * A 2)ᵀ * (A 0 * A 2))ᵀ = -((A 1 * A 2)ᵀ * (A 0 * A 2))
      rw [hmul, Matrix.transpose_neg, hpair_skew (by decide : (0 : Fin 6) ≠ 1)]
  let w : Fin 4 → W₁₂ := fun t ↦
    ⟨⟨B t *ᵥ v, by
        rw [hmem_W₁, Matrix.mulVec_mulVec, hB_M₁ t, ← Matrix.mulVec_mulVec, hv_M₁]⟩,
      by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
        apply Subtype.ext
        change A 4 *ᵥ (B t *ᵥ v) = B t *ᵥ v
        rw [Matrix.mulVec_mulVec, hB_A4 t, ← Matrix.mulVec_mulVec, hv_A4]⟩
  have hw_orth : ∀ t s : Fin 4,
      (B t *ᵥ v) ⬝ᵥ (B s *ᵥ v) = if t = s then v ⬝ᵥ v else 0 := by
    intro t s
    have hstep : (B t *ᵥ v) ⬝ᵥ (B s *ᵥ v) = v ⬝ᵥ (((B t)ᵀ * B s) *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec v (B t)ᵀ (B s *ᵥ v),
        vecMul_transpose (B t) v]
    rw [hstep]
    by_cases hts : t = s
    · subst hts
      simp only [↓reduceIte, hB_self t, Matrix.one_mulVec]
    · simp only [hts, ↓reduceIte]
      exact dotProduct_mulVec_eq_zero_of_skew (hB_skew_ne hts) v
  have hw_lin : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg s
    have hval : (B s *ᵥ v) ⬝ᵥ (∑ t : Fin 4, g t • (w t).1.1) = 0 := by
      have hcoe : ∑ t : Fin 4, g t • (w t).1.1 = 0 := by
        have h1 : ((∑ t : Fin 4, g t • w t : W₁₂).1).1 = 0 := by rw [hg]; rfl
        simpa only [Submodule.coe_sum, SetLike.val_smul] using h1
      rw [hcoe, dotProduct_zero]
    rw [dotProduct_sum] at hval
    have hsum : ∑ t : Fin 4, (B s *ᵥ v) ⬝ᵥ (g t • (B t *ᵥ v)) = g s * (v ⬝ᵥ v) := by
      simp_rw [dotProduct_smul, smul_eq_mul, hw_orth s]
      simp
    rw [hsum] at hval
    exact (mul_eq_zero.mp hval).resolve_right hv_pos.ne'
  have hcard := LinearIndependent.fintype_card_le_finrank hw_lin
  rw [Fintype.card_fin, hdim_W₁₂] at hcard
  omega

/-- Disproof of the literal `note_deg.tex:1338` formula for `Δ'_1(Ξ)`: for every sum-of-squares
formula `F` of size `(6, 8, 8)` (`1 ≤ 6 < 8 = 8`), there exists a point inside `rank3DualCone F`
where `rank3DualLiteralDelta1 < 0` and the literal determinant factorization fails. -/
theorem rank3Dual_literal_delta1_neg_6_8_8
    (F : HurwitzRadon.SumOfSquaresFormula 6 8 8) :
    ∃ (ξ₁₁ ξ₂₂ ξ₃₃ : ℝ) (ξ : Fin 6 → ℝ) (η ζ : Fin 8 → ℝ),
      rank3DualParamEquiv F (by decide) (by decide) (by decide) (ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ) ∈
        rank3DualCone F ∧
      rank3DualLiteralDelta1 F ξ₁₁ ξ₂₂ ξ₃₃ ξ η ζ < 0 ∧
      Matrix.det
          (rank3DualParamEquiv F (by decide) (by decide) (by decide)
            (ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ)).1 ≠
        (rank3DualDelta2 ξ₂₂ ξ₃₃ ξ) ^ (8 - 1) *
          rank3DualLiteralDelta1 F ξ₁₁ ξ₂₂ ξ₃₃ ξ η ζ := by
  obtain ⟨ξ₀, hne_mat⟩ := exists_leftMatrix_not_symmetric_6_8_8 F
  have hex_col : ∃ ζ₀ : Fin 8 → ℝ,
      (F.leftMatrix ξ₀)ᵀ *ᵥ ζ₀ ≠ F.leftMatrix ξ₀ *ᵥ ζ₀ := by
    by_contra hno
    apply hne_mat
    ext a b
    have hb : ((F.leftMatrix ξ₀)ᵀ *ᵥ Pi.single b 1) a =
        (F.leftMatrix ξ₀ *ᵥ Pi.single b 1) a := by
      have heq : (F.leftMatrix ξ₀)ᵀ *ᵥ Pi.single b 1 =
          F.leftMatrix ξ₀ *ᵥ Pi.single b 1 := by
        by_contra hne
        exact hno ⟨Pi.single b 1, hne⟩
      exact congrFun heq a
    simpa [Matrix.mulVec_single] using hb
  obtain ⟨ζ₀, hζ₀⟩ := hex_col
  let u : Fin 8 → ℝ := (F.leftMatrix ξ₀)ᵀ *ᵥ ζ₀
  let w : Fin 8 → ℝ := F.leftMatrix ξ₀ *ᵥ ζ₀
  have hu_norm : ∑ j : Fin 8, u j ^ 2 = (∑ i, ξ₀ i ^ 2) * (∑ k, ζ₀ k ^ 2) :=
    transpose_leftMatrix_mulVec_norm_sq F ξ₀ ζ₀
  have hw_norm : ∑ j : Fin 8, w j ^ 2 = (∑ i, ξ₀ i ^ 2) * (∑ k, ζ₀ k ^ 2) :=
    leftMatrix_mulVec_norm_sq F ξ₀ ζ₀
  let D : ℝ := ∑ j : Fin 8, (u j - w j) ^ 2
  have hD_pos : 0 < D := by
    have hD_ne : D ≠ 0 := by
      intro h0
      apply hζ₀
      ext j
      have hj : (u j - w j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ sq_nonneg _).mp h0 j (Finset.mem_univ j)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj)
    exact lt_of_le_of_ne (Finset.sum_nonneg fun m _ ↦ sq_nonneg _) (Ne.symm hD_ne)
  have hD_expand : D = 2 * (∑ j, u j ^ 2) - 2 * (u ⬝ᵥ w) := by
    have h1 : ∀ j : Fin 8, (u j - w j) ^ 2 = (u j ^ 2 + w j ^ 2) - 2 * (u j * w j) :=
      fun j ↦ by ring
    dsimp only [D]
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hw_norm, ← hu_norm]
    change (∑ j, u j ^ 2 + ∑ j, u j ^ 2) - 2 * (u ⬝ᵥ w) = _
    ring
  let ε : ℝ := Real.sqrt D / 2
  have hε_pos : 0 < ε := half_pos (Real.sqrt_pos.mpr hD_pos)
  have hε_sq : ε ^ 2 = D / 4 := by
    dsimp only [ε]
    rw [div_pow, Real.sq_sqrt hD_pos.le]
    norm_num
  let ξ₁₁ : ℝ := (∑ k, ζ₀ k ^ 2) + ε
  let ξ₂₂ : ℝ := (∑ i, ξ₀ i ^ 2) + ε
  let ξ₃₃ : ℝ := 1
  let η : Fin 8 → ℝ := u
  have hmem : rank3DualParamEquiv F (by decide) (by decide) (by decide)
      (ξ₁₁, ξ₂₂, ξ₃₃, ξ₀, η, ζ₀) ∈ rank3DualCone F := by
    rw [rank3DualParamEquiv_mem_cone_iff]
    refine ⟨zero_lt_one, ?_, ?_⟩
    · dsimp only [ξ₂₂, ξ₃₃]; linarith
    · have hzero : ∑ j : Fin 8, (ξ₃₃ * η j - ((F.leftMatrix ξ₀)ᵀ *ᵥ ζ₀) j) ^ 2 = 0 := by
        dsimp only [ξ₃₃, η, u]; simp
      rw [hzero, sub_zero]
      dsimp only [ξ₁₁, ξ₂₂, ξ₃₃]
      nlinarith [sq_pos_of_pos hε_pos]
  have hlit_eq : rank3DualLiteralDelta1 F ξ₁₁ ξ₂₂ ξ₃₃ ξ₀ η ζ₀ = -(3 / 4) * D := by
    rw [rank3DualLiteralDelta1_def]
    change ξ₁₁ * ξ₂₂ * ξ₃₃ + 2 * (u ⬝ᵥ w) -
      ξ₁₁ * (∑ i, ξ₀ i ^ 2) - ξ₂₂ * (∑ k, ζ₀ k ^ 2) - ξ₃₃ * (∑ j, u j ^ 2) = -(3 / 4) * D
    dsimp only [ξ₁₁, ξ₂₂, ξ₃₃]
    have hprod : ((∑ k, ζ₀ k ^ 2) + ε) * ((∑ i, ξ₀ i ^ 2) + ε) * 1 -
        ((∑ k, ζ₀ k ^ 2) + ε) * (∑ i, ξ₀ i ^ 2) -
        ((∑ i, ξ₀ i ^ 2) + ε) * (∑ k, ζ₀ k ^ 2) - 1 * (∑ j, u j ^ 2) =
        ε ^ 2 - 2 * (∑ j, u j ^ 2) := by
      rw [hu_norm]; ring
    linarith [hprod, hε_sq, hD_expand]
  have hlit_neg : rank3DualLiteralDelta1 F ξ₁₁ ξ₂₂ ξ₃₃ ξ₀ η ζ₀ < 0 := by
    rw [hlit_eq]; linarith
  refine ⟨ξ₁₁, ξ₂₂, ξ₃₃, ξ₀, η, ζ₀, hmem, hlit_neg, ?_⟩
  have hrep_pos : 0 < rank3DualRepairedDelta1 F ξ₁₁ ξ₂₂ ξ₃₃ ξ₀ η ζ₀ :=
    ((rank3DualParamEquiv_mem_cone_iff_repaired F (by decide) (by decide)
      ξ₁₁ ξ₂₂ ξ₃₃ ξ₀ η ζ₀).mp hmem).2.2
  have hd2_pos : 0 < rank3DualDelta2 ξ₂₂ ξ₃₃ ξ₀ := by
    dsimp only [rank3DualDelta2, ξ₂₂, ξ₃₃]; linarith
  have hdet_pos : 0 < Matrix.det
      (rank3DualParamEquiv F (by decide) (by decide) (by decide)
        (ξ₁₁, ξ₂₂, ξ₃₃, ξ₀, η, ζ₀)).1 := by
    rw [rank3Dual_repaired_delta1_det F (by decide) (by decide) _ _ _ _ _ _ hmem]
    exact mul_pos (pow_pos hd2_pos _) hrep_pos
  have hrhs_neg : (rank3DualDelta2 ξ₂₂ ξ₃₃ ξ₀) ^ (8 - 1) *
      rank3DualLiteralDelta1 F ξ₁₁ ξ₂₂ ξ₃₃ ξ₀ η ζ₀ < 0 :=
    mul_neg_of_pos_of_neg (pow_pos hd2_pos _) hlit_neg
  linarith

end CounterexampleLine1338

end Papers.arxiv_2405_09089
