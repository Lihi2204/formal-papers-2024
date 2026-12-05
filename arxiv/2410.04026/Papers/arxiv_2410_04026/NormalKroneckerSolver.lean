module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Y. Al-Dweik, Abdallah Sayyed-Ahmad,
   "Efficient tensor-based approach to solving linear systems involving Kronecker sum of
   matrices", arXiv:2410.04026 (v1), https://arxiv.org/abs/2410.04026. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchurTriangular
public import Papers.arxiv_2410_04026.TensorCalculus

/-!
# Tensor-Based Solver for Kronecker Sums of Normal Matrices

This module formalizes the closed-form spectral Kronecker-sum solver for normal matrices from
Ahmad Y. Al-Dweik and Abdallah Sayyed-Ahmad, *"Efficient tensor-based approach to solving linear
systems involving Kronecker sum of matrices"* (`arXiv:2410.04026v1`).

## Main declarations

* `Papers.arxiv_2410_04026.kroneckerSum3_eq_conj_diagonal`: unitary diagonalization of
  `kroneckerSum3 A⁽³⁾ A⁽²⁾ A⁽¹⁾` given unitary eigendecompositions
  `A⁽ⁱ⁾ = U⁽ⁱ⁾ * diagonal λ⁽ⁱ⁾ * (U⁽ⁱ⁾)ᴴ`.
* `Papers.arxiv_2410_04026.kroneckerSum_eq_conj_diagonal`: two-factor unitary diagonalization
  `A⁽²⁾ ⊕ A⁽¹⁾ = (U⁽²⁾ ⊗ₖ U⁽¹⁾) * (diag λ⁽²⁾ ⊕ diag λ⁽¹⁾) * (U⁽²⁾ ⊗ₖ U⁽¹⁾)ᴴ`.
* `Papers.arxiv_2410_04026.normalTensorSolver3`: explicit closed-form tensor solution
  `(C ⊙₃ (Y ×₁ U⁽¹⁾ᴴ ×₂ U⁽²⁾ᴴ ×₃ U⁽³⁾ᴴ)) ×₁ U⁽¹⁾ ×₂ U⁽²⁾ ×₃ U⁽³⁾`.
* `Papers.arxiv_2410_04026.normalKroneckerSum3_solve_iff`: equivalence
  `(A⁽³⁾ ⊕ A⁽²⁾ ⊕ A⁽¹⁾) *ᵥ vec3 X = vec3 Y ↔ X = normalTensorSolver3 ...` under
  `λ⁽¹⁾ i + λ⁽²⁾ j + λ⁽³⁾ k ≠ 0`, plus the existential spectral-theorem version
  `Papers.arxiv_2410_04026.normalKroneckerSum3_solve_of_isStarNormal` starting from
  `IsStarNormal A⁽ⁱ⁾`.
* `Papers.arxiv_2410_04026.normalMatrixSolver2`,
  `Papers.arxiv_2410_04026.normalKroneckerSum2_solve_iff`,
  `Papers.arxiv_2410_04026.normalKroneckerSum2_solve_real_iff`,
  `Papers.arxiv_2410_04026.corollary1_complex_literal_counterexample`: two-factor matrix
  specialization `X = U⁽¹⁾ * (C ⊙ (U⁽¹⁾ᴴ * Y * (U⁽²⁾.map star))) * U⁽²⁾ᵀ` (reducing to
  `U⁽¹⁾ * (C ⊙ (U⁽¹⁾ᴴ * Y * U⁽²⁾)) * U⁽²⁾ᴴ` when `U₂` is real) and complex conjugation
  counterexample.

## Source correspondence

* Section 4.1, Theorem `\label{th1}` (`arXiv:2410.04026v1`, lines 195–242).
* Section 4.1, Corollary `\label{co1}` (`arXiv:2410.04026v1`, lines 244–259).

## Formalization Notes

* Section 4.1 prose at line 173 assumes `λ⁽¹⁾_i + λ⁽²⁾_j + λ⁽³⁾_k ≠ 0` for all `i, j, k`, and the
  formal theorems state this nonvanishing condition explicitly so `C_{i,j,k}` and matrix inversion
  remain well-defined.
* In Corollary `\label{co1}` (`arXiv:2410.04026v1`, lines 252 and 258), over `ℂ` the 2-mode identity
  `Y ×₂ U⁽²⁾* = Y (U⁽²⁾*)ᵀ = Y \overline{U⁽²⁾}` conjugates `U⁽²⁾` rather than leaving `U⁽²⁾`
  unconjugated as printed in `U⁽¹⁾ (C ⊙ (U⁽¹⁾* Y U⁽²⁾)) U⁽²⁾*`. Over `ℝ` (`TrivialStar`) both forms
  agree, while `corollary1_complex_literal_counterexample` demonstrates failure of the literal
  unconjugated complex formula.
-/

public section

namespace Papers.arxiv_2410_04026

open Matrix
open scoped BigOperators Kronecker

section NormalSolver

/-- Unitary factorization of a 3-factor Kronecker sum of diagonalizable matrices:
`kroneckerSum3 (U₃ * diag λ₃ * U₃ᴴ) (U₂ * diag λ₂ * U₂ᴴ) (U₁ * diag λ₁ * U₁ᴴ) =`
`(U₃ ⊗ₖ U₂ ⊗ₖ U₁) * kroneckerSum3 (diag λ₃) (diag λ₂) (diag λ₁) * (U₃ ⊗ₖ U₂ ⊗ₖ U₁)ᴴ`. -/
theorem kroneckerSum3_eq_conj_diagonal {n₁ n₂ n₃ : ℕ} {K : Type*} [CommRing K] [StarRing K]
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (U₃ : Matrix (Fin n₃) (Fin n₃) K)
    (lam₁ : Fin n₁ → K) (lam₂ : Fin n₂ → K) (lam₃ : Fin n₃ → K)
    (hU₁ : U₁ ∈ unitaryGroup (Fin n₁) K) (hU₂ : U₂ ∈ unitaryGroup (Fin n₂) K)
    (hU₃ : U₃ ∈ unitaryGroup (Fin n₃) K) :
    kroneckerSum3 (U₃ * diagonal lam₃ * U₃ᴴ) (U₂ * diagonal lam₂ * U₂ᴴ)
        (U₁ * diagonal lam₁ * U₁ᴴ) =
      (U₃ ⊗ₖ U₂ ⊗ₖ U₁) * kroneckerSum3 (diagonal lam₃) (diagonal lam₂) (diagonal lam₁) *
        (U₃ ⊗ₖ U₂ ⊗ₖ U₁)ᴴ := by
  have hu₁ : U₁ * U₁ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU₁
  have hu₂ : U₂ * U₂ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU₂
  have hu₃ : U₃ * U₃ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU₃
  rw [kroneckerSum3_def, kroneckerSum_def, kroneckerSum_def,
    kroneckerSum3_def, kroneckerSum_def, kroneckerSum_def,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.add_kronecker, Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_add, Matrix.add_mul]
  congr 1
  · congr 1
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, Matrix.mul_one, hu₂, hu₁, Matrix.mul_assoc U₃]
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, Matrix.mul_one, hu₃, hu₁, Matrix.mul_assoc U₂]
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, ← Matrix.mul_kronecker_mul, hu₃, hu₂, Matrix.one_kronecker_one,
      Matrix.mul_assoc U₁]

/-- Unitary factorization of a 2-factor Kronecker sum of diagonalizable matrices:
`kroneckerSum (U₂ * diag λ₂ * U₂ᴴ) (U₁ * diag λ₁ * U₁ᴴ) =`
`(U₂ ⊗ₖ U₁) * kroneckerSum (diag λ₂) (diag λ₁) * (U₂ ⊗ₖ U₁)ᴴ`. -/
theorem kroneckerSum_eq_conj_diagonal {n₁ n₂ : ℕ} {K : Type*} [CommRing K] [StarRing K]
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (lam₁ : Fin n₁ → K) (lam₂ : Fin n₂ → K)
    (hU₁ : U₁ ∈ unitaryGroup (Fin n₁) K) (hU₂ : U₂ ∈ unitaryGroup (Fin n₂) K) :
    kroneckerSum (U₂ * diagonal lam₂ * U₂ᴴ) (U₁ * diagonal lam₁ * U₁ᴴ) =
      (U₂ ⊗ₖ U₁) * kroneckerSum (diagonal lam₂) (diagonal lam₁) * (U₂ ⊗ₖ U₁)ᴴ := by
  have hu₁ : U₁ * U₁ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU₁
  have hu₂ : U₂ * U₂ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU₂
  rw [kroneckerSum_def, kroneckerSum_def, Matrix.conjTranspose_kronecker,
    Matrix.mul_add, Matrix.add_mul]
  congr 1
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, hu₁, Matrix.mul_assoc U₂]
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, hu₂, Matrix.mul_assoc U₁]

private lemma kronecker3_mem_unitaryGroup {n₁ n₂ n₃ : ℕ} {K : Type*} [CommRing K] [StarRing K]
    {U₁ : Matrix (Fin n₁) (Fin n₁) K} {U₂ : Matrix (Fin n₂) (Fin n₂) K}
    {U₃ : Matrix (Fin n₃) (Fin n₃) K}
    (hU₁ : U₁ ∈ unitaryGroup (Fin n₁) K) (hU₂ : U₂ ∈ unitaryGroup (Fin n₂) K)
    (hU₃ : U₃ ∈ unitaryGroup (Fin n₃) K) :
    (U₃ ⊗ₖ U₂ ⊗ₖ U₁) ∈ unitaryGroup ((Fin n₃ × Fin n₂) × Fin n₁) K :=
  Matrix.kronecker_mem_unitary (Matrix.kronecker_mem_unitary hU₃ hU₂) hU₁

/-- Explicit closed-form tensor solution for three-factor normal Kronecker-sum systems:
`X = (C ⊙₃ (Y ×₁ U₁ᴴ ×₂ U₂ᴴ ×₃ U₃ᴴ)) ×₁ U₁ ×₂ U₂ ×₃ U₃` where `C i j k = (λ₁ i + λ₂ j + λ₃ k)⁻¹`.
-/
def normalTensorSolver3 {n₁ n₂ n₃ : ℕ} {K : Type*} [CommRing K] [StarRing K] [Inv K]
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (U₃ : Matrix (Fin n₃) (Fin n₃) K)
    (lam₁ : Fin n₁ → K) (lam₂ : Fin n₂ → K) (lam₃ : Fin n₃ → K)
    (Y : Tensor3 n₁ n₂ n₃ K) : Tensor3 n₁ n₂ n₃ K :=
  let C : Tensor3 n₁ n₂ n₃ K := fun i j k ↦ (lam₁ i + lam₂ j + lam₃ k)⁻¹
  let yHat := mode3Prod (mode2Prod (mode1Prod Y U₁ᴴ) U₂ᴴ) U₃ᴴ
  mode3Prod (mode2Prod (mode1Prod (hadamard3 C yHat) U₁) U₂) U₃

/-- Definitional expansion of `normalTensorSolver3`. -/
theorem normalTensorSolver3_def {n₁ n₂ n₃ : ℕ} {K : Type*} [CommRing K] [StarRing K] [Inv K]
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (U₃ : Matrix (Fin n₃) (Fin n₃) K)
    (lam₁ : Fin n₁ → K) (lam₂ : Fin n₂ → K) (lam₃ : Fin n₃ → K)
    (Y : Tensor3 n₁ n₂ n₃ K) :
    normalTensorSolver3 U₁ U₂ U₃ lam₁ lam₂ lam₃ Y =
      mode3Prod (mode2Prod (mode1Prod
        (hadamard3 (fun i j k ↦ (lam₁ i + lam₂ j + lam₃ k)⁻¹)
          (mode3Prod (mode2Prod (mode1Prod Y U₁ᴴ) U₂ᴴ) U₃ᴴ)) U₁) U₂) U₃ := by
  rfl

private lemma diagonal_mulVec_eq_mul_fun {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (d v : ι → R) : diagonal d *ᵥ v = d * v := by
  ext i; simp [mulVec_diagonal]

private lemma normalTensorSolver3_vec3 {n₁ n₂ n₃ : ℕ} {K : Type*} [Field K] [StarRing K]
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (U₃ : Matrix (Fin n₃) (Fin n₃) K)
    (lam₁ : Fin n₁ → K) (lam₂ : Fin n₂ → K) (lam₃ : Fin n₃ → K)
    (hsum : ∀ i j k, lam₁ i + lam₂ j + lam₃ k ≠ 0)
    (Y : Tensor3 n₁ n₂ n₃ K) :
    vec3 (normalTensorSolver3 U₁ U₂ U₃ lam₁ lam₂ lam₃ Y) =
      (U₃ ⊗ₖ U₂ ⊗ₖ U₁) *ᵥ
        ((kroneckerSum3 (diagonal lam₃) (diagonal lam₂) (diagonal lam₁))⁻¹ *ᵥ
          ((U₃ ⊗ₖ U₂ ⊗ₖ U₁)ᴴ *ᵥ vec3 Y)) := by
  rw [normalTensorSolver3_def, vec3_mode3Prod_mode2Prod_mode1Prod, vec3_hadamard3,
    vec3_mode3Prod_mode2Prod_mode1Prod, ← Matrix.conjTranspose_kronecker,
    ← Matrix.conjTranspose_kronecker, ← diagonal_mulVec_eq_mul_fun,
    ← inv_kroneckerSum3_diagonal lam₁ lam₂ lam₃ hsum]

/-- Tensor-based solver equivalence for a three-factor Kronecker sum of unitarily diagonalized
matrices: given `Aᵢ = Uᵢ * diagonal λᵢ * Uᵢᴴ` with `Uᵢ ∈ unitaryGroup (Fin nᵢ) K` and nonvanishing
eigenvalue sums `λ₁ i + λ₂ j + λ₃ k ≠ 0`, `(A₃ ⊕ A₂ ⊕ A₁) *ᵥ vec3 X = vec3 Y` holds if and only if
`X = normalTensorSolver3 U₁ U₂ U₃ lam₁ lam₂ lam₃ Y`. -/
theorem normalKroneckerSum3_solve_iff {n₁ n₂ n₃ : ℕ} {K : Type*} [Field K] [StarRing K]
    (A₁ : Matrix (Fin n₁) (Fin n₁) K) (A₂ : Matrix (Fin n₂) (Fin n₂) K)
    (A₃ : Matrix (Fin n₃) (Fin n₃) K)
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (U₃ : Matrix (Fin n₃) (Fin n₃) K)
    (lam₁ : Fin n₁ → K) (lam₂ : Fin n₂ → K) (lam₃ : Fin n₃ → K)
    (hU₁ : U₁ ∈ unitaryGroup (Fin n₁) K) (hU₂ : U₂ ∈ unitaryGroup (Fin n₂) K)
    (hU₃ : U₃ ∈ unitaryGroup (Fin n₃) K)
    (hA₁ : A₁ = U₁ * diagonal lam₁ * U₁ᴴ) (hA₂ : A₂ = U₂ * diagonal lam₂ * U₂ᴴ)
    (hA₃ : A₃ = U₃ * diagonal lam₃ * U₃ᴴ)
    (hsum : ∀ i j k, lam₁ i + lam₂ j + lam₃ k ≠ 0)
    (X Y : Tensor3 n₁ n₂ n₃ K) :
    kroneckerSum3 A₃ A₂ A₁ *ᵥ vec3 X = vec3 Y ↔
      X = normalTensorSolver3 U₁ U₂ U₃ lam₁ lam₂ lam₃ Y := by
  let U := U₃ ⊗ₖ U₂ ⊗ₖ U₁
  let D := kroneckerSum3 (diagonal lam₃) (diagonal lam₂) (diagonal lam₁)
  have hU_mem : U ∈ unitaryGroup ((Fin n₃ × Fin n₂) × Fin n₁) K :=
    kronecker3_mem_unitaryGroup hU₁ hU₂ hU₃
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  have hA : kroneckerSum3 A₃ A₂ A₁ = U * D * Uᴴ := by
    rw [hA₁, hA₂, hA₃]
    exact kroneckerSum3_eq_conj_diagonal U₁ U₂ U₃ lam₁ lam₂ lam₃ hU₁ hU₂ hU₃
  have hD_unit : IsUnit D := isUnit_kroneckerSum3_diagonal lam₁ lam₂ lam₃ hsum
  have hD_det : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD_unit
  rw [← vec3_inj, normalTensorSolver3_vec3 U₁ U₂ U₃ lam₁ lam₂ lam₃ hsum Y, hA]
  constructor
  · intro hxy
    have h1 : D *ᵥ (Uᴴ *ᵥ vec3 X) = Uᴴ *ᵥ vec3 Y := by
      calc D *ᵥ (Uᴴ *ᵥ vec3 X)
          = (Uᴴ * U) *ᵥ (D *ᵥ (Uᴴ *ᵥ vec3 X)) := by rw [hU'U, Matrix.one_mulVec]
        _ = Uᴴ *ᵥ ((U * D * Uᴴ) *ᵥ vec3 X) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Uᴴ *ᵥ vec3 Y := by rw [hxy]
    have h2 : Uᴴ *ᵥ vec3 X = D⁻¹ *ᵥ (Uᴴ *ᵥ vec3 Y) := by
      calc Uᴴ *ᵥ vec3 X
          = (D⁻¹ * D) *ᵥ (Uᴴ *ᵥ vec3 X) := by
              rw [Matrix.nonsing_inv_mul D hD_det, Matrix.one_mulVec]
        _ = D⁻¹ *ᵥ (D *ᵥ (Uᴴ *ᵥ vec3 X)) := by rw [← Matrix.mulVec_mulVec]
        _ = D⁻¹ *ᵥ (Uᴴ *ᵥ vec3 Y) := by rw [h1]
    calc vec3 X = (U * Uᴴ) *ᵥ vec3 X := by rw [hUU, Matrix.one_mulVec]
      _ = U *ᵥ (Uᴴ *ᵥ vec3 X) := by rw [Matrix.mulVec_mulVec]
      _ = U *ᵥ (D⁻¹ *ᵥ (Uᴴ *ᵥ vec3 Y)) := by rw [h2]
  · intro hx
    rw [hx]
    calc (U * D * Uᴴ) *ᵥ (U *ᵥ (D⁻¹ *ᵥ (Uᴴ *ᵥ vec3 Y)))
        = U *ᵥ (D *ᵥ ((Uᴴ * U) *ᵥ (D⁻¹ *ᵥ (Uᴴ *ᵥ vec3 Y)))) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = U *ᵥ ((D * D⁻¹) *ᵥ (Uᴴ *ᵥ vec3 Y)) := by
            rw [hU'U, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
      _ = (U * Uᴴ) *ᵥ vec3 Y := by
            rw [Matrix.mul_nonsing_inv D hD_det, Matrix.one_mulVec, Matrix.mulVec_mulVec]
      _ = vec3 Y := by rw [hUU, Matrix.one_mulVec]

/-- Uniqueness and existence form of the three-factor normal Kronecker-sum solver starting directly
from `IsStarNormal` hypotheses on `A₁, A₂, A₃ : Matrix (Fin nᵢ) (Fin nᵢ) ℂ`: every normal matrix
admits a unitary eigendecomposition characterizing the unique closed-form solution whenever all
eigenvalue triples have nonzero sum. -/
theorem normalKroneckerSum3_solve_of_isStarNormal {n₁ n₂ n₃ : ℕ}
    (A₁ : Matrix (Fin n₁) (Fin n₁) ℂ) (A₂ : Matrix (Fin n₂) (Fin n₂) ℂ)
    (A₃ : Matrix (Fin n₃) (Fin n₃) ℂ)
    [IsStarNormal A₁] [IsStarNormal A₂] [IsStarNormal A₃] :
    ∃ U₁ ∈ unitaryGroup (Fin n₁) ℂ, ∃ U₂ ∈ unitaryGroup (Fin n₂) ℂ,
    ∃ U₃ ∈ unitaryGroup (Fin n₃) ℂ,
    ∃ lam₁ : Fin n₁ → ℂ, ∃ lam₂ : Fin n₂ → ℂ, ∃ lam₃ : Fin n₃ → ℂ,
      A₁ = U₁ * diagonal lam₁ * U₁ᴴ ∧
      A₂ = U₂ * diagonal lam₂ * U₂ᴴ ∧
      A₃ = U₃ * diagonal lam₃ * U₃ᴴ ∧
      ((∀ i j k, lam₁ i + lam₂ j + lam₃ k ≠ 0) →
        ∀ X Y : Tensor3 n₁ n₂ n₃ ℂ,
          kroneckerSum3 A₃ A₂ A₁ *ᵥ vec3 X = vec3 Y ↔
            X = normalTensorSolver3 U₁ U₂ U₃ lam₁ lam₂ lam₃ Y) := by
  obtain ⟨U₁, hU₁, lam₁, hA₁⟩ :=
    (Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star A₁).mp inferInstance
  obtain ⟨U₂, hU₂, lam₂, hA₂⟩ :=
    (Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star A₂).mp inferInstance
  obtain ⟨U₃, hU₃, lam₃, hA₃⟩ :=
    (Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star A₃).mp inferInstance
  have hA₁' : A₁ = U₁ * diagonal lam₁ * U₁ᴴ := by simpa [star_eq_conjTranspose] using hA₁
  have hA₂' : A₂ = U₂ * diagonal lam₂ * U₂ᴴ := by simpa [star_eq_conjTranspose] using hA₂
  have hA₃' : A₃ = U₃ * diagonal lam₃ * U₃ᴴ := by simpa [star_eq_conjTranspose] using hA₃
  refine ⟨U₁, hU₁, U₂, hU₂, U₃, hU₃, lam₁, lam₂, lam₃, hA₁', hA₂', hA₃', ?_⟩
  intro hsum X Y
  exact normalKroneckerSum3_solve_iff A₁ A₂ A₃ U₁ U₂ U₃ lam₁ lam₂ lam₃ hU₁ hU₂ hU₃
    hA₁' hA₂' hA₃' hsum X Y

/-- Explicit matrix-based solution formula for two-factor normal Kronecker-sum systems:
`X = U₁ * (C ⊙ (U₁ᴴ * Y * U₂)) * U₂ᴴ`, where `C i j = (λ₁ i + λ₂ j)⁻¹`. -/
def normalMatrixSolver2 {n₁ n₂ : ℕ} {K : Type*} [CommRing K] [StarRing K] [Inv K]
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (lam₁ : Fin n₁ → K) (lam₂ : Fin n₂ → K)
    (Y : Matrix (Fin n₁) (Fin n₂) K) : Matrix (Fin n₁) (Fin n₂) K :=
  let C : Matrix (Fin n₁) (Fin n₂) K := Matrix.of fun i j ↦ (lam₁ i + lam₂ j)⁻¹
  U₁ * (C ⊙ (U₁ᴴ * Y * U₂)) * U₂ᴴ

/-- Definitional expansion of `normalMatrixSolver2`. -/
theorem normalMatrixSolver2_def {n₁ n₂ : ℕ} {K : Type*} [CommRing K] [StarRing K] [Inv K]
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (lam₁ : Fin n₁ → K) (lam₂ : Fin n₂ → K)
    (Y : Matrix (Fin n₁) (Fin n₂) K) :
    normalMatrixSolver2 U₁ U₂ lam₁ lam₂ Y =
      U₁ * ((Matrix.of fun i j ↦ (lam₁ i + lam₂ j)⁻¹) ⊙ (U₁ᴴ * Y * U₂)) * U₂ᴴ := by
  rfl

/-- Reduction of the three-factor solver `normalTensorSolver3` with trivial third dimension
`n₃ = 1`, `U₃ = 1`, `lam₃ = 0` to `normalMatrixSolver2`:
`tensor3ToMat (normalTensorSolver3 U₁ U₂ 1 lam₁ lam₂ 0 (matToTensor3 Y)) =`
`normalMatrixSolver2 U₁ (U₂.map star) lam₁ lam₂ Y`. -/
theorem tensor3ToMat_normalTensorSolver3_one {n₁ n₂ : ℕ} {K : Type*} [CommRing K] [StarRing K]
    [Inv K] (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (lam₁ : Fin n₁ → K) (lam₂ : Fin n₂ → K) (Y : Matrix (Fin n₁) (Fin n₂) K) :
    tensor3ToMat (normalTensorSolver3 U₁ U₂ (1 : Matrix (Fin 1) (Fin 1) K)
        lam₁ lam₂ (fun _ ↦ 0) (matToTensor3 Y)) =
      normalMatrixSolver2 U₁ (U₂.map star) lam₁ lam₂ Y := by
  have h1 : (U₂ᴴ)ᵀ = U₂.map star := by ext i j; simp
  have h2 : mode1Prod (matToTensor3 Y) U₁ᴴ = matToTensor3 (U₁ᴴ * Y) := by
    ext i j k; fin_cases k; simp [Matrix.mul_apply]
  have h3 : mode2Prod (matToTensor3 (U₁ᴴ * Y)) U₂ᴴ =
      matToTensor3 (U₁ᴴ * Y * (U₂.map star)) := by
    ext i j k; fin_cases k; simp [Matrix.mul_apply, mul_comm]
  have h4 : mode3Prod (matToTensor3 (U₁ᴴ * Y * U₂.map star)) (1 : Matrix (Fin 1) (Fin 1) K)ᴴ =
      matToTensor3 (U₁ᴴ * Y * U₂.map star) := by
    rw [Matrix.conjTranspose_one, mode3Prod_one]
  rw [normalTensorSolver3_def, h2, h3, h4]
  have hhad : hadamard3 (fun i j _ ↦ (lam₁ i + lam₂ j + 0)⁻¹)
        (matToTensor3 (U₁ᴴ * Y * U₂.map star)) =
      matToTensor3 ((Matrix.of fun i j ↦ (lam₁ i + lam₂ j)⁻¹) ⊙ (U₁ᴴ * Y * U₂.map star)) := by
    ext i j k; fin_cases k; simp
  rw [hhad, mode3Prod_one]
  have h5 : mode1Prod (matToTensor3
        ((Matrix.of fun i j ↦ (lam₁ i + lam₂ j)⁻¹) ⊙ (U₁ᴴ * Y * U₂.map star))) U₁ =
      matToTensor3 (U₁ * ((Matrix.of fun i j ↦ (lam₁ i + lam₂ j)⁻¹) ⊙
        (U₁ᴴ * Y * U₂.map star))) := by
    ext i j k; fin_cases k
    simp only [mode1Prod_apply, matToTensor3_apply, Matrix.mul_apply]
  rw [h5, tensor3ToMat_mode2Prod, normalMatrixSolver2_def]
  have hT : (U₂.map star)ᴴ = U₂ᵀ := by ext i j; simp
  rw [hT, Matrix.mul_assoc]

private lemma normalMatrixSolver2_vec {n₁ n₂ : ℕ} {K : Type*} [Field K] [StarRing K]
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (lam₁ : Fin n₁ → K) (lam₂ : Fin n₂ → K)
    (hsum : ∀ i j, lam₁ i + lam₂ j ≠ 0)
    (Y : Matrix (Fin n₁) (Fin n₂) K) :
    (normalMatrixSolver2 U₁ U₂ lam₁ lam₂ Y).vec =
      (U₂.map star ⊗ₖ U₁) *ᵥ
        ((kroneckerSum (diagonal lam₂) (diagonal lam₁))⁻¹ *ᵥ
          ((U₂.map star ⊗ₖ U₁)ᴴ *ᵥ Y.vec)) := by
  have hT : (U₂ᴴ)ᵀ = U₂.map star := by ext i j; simp
  have hvec1 : (U₁ * ((Matrix.of fun i j ↦ (lam₁ i + lam₂ j)⁻¹) ⊙ (U₁ᴴ * Y * U₂)) * U₂ᴴ).vec =
      ((U₂ᴴ)ᵀ ⊗ₖ U₁) *ᵥ
        (((Matrix.of fun i j ↦ (lam₁ i + lam₂ j)⁻¹) ⊙ (U₁ᴴ * Y * U₂)).vec) := by
    simpa [Matrix.mul_assoc] using
      (vec_mul_mul_eq_transpose_kronecker_mulVec U₁
        ((Matrix.of fun i j ↦ (lam₁ i + lam₂ j)⁻¹) ⊙ (U₁ᴴ * Y * U₂)) U₂ᴴ).symm
  have hvec2 : (U₁ᴴ * Y * U₂).vec = (U₂ᵀ ⊗ₖ U₁ᴴ) *ᵥ Y.vec :=
    (vec_mul_mul_eq_transpose_kronecker_mulVec U₁ᴴ Y U₂).symm
  have hconj : (U₂.map star ⊗ₖ U₁)ᴴ = U₂ᵀ ⊗ₖ U₁ᴴ := by
    rw [Matrix.conjTranspose_kronecker]
    congr 1
    ext i j; simp
  rw [normalMatrixSolver2_def, hvec1, hT, vec_hadamard_eq_mul, hvec2, ← hconj,
    ← diagonal_mulVec_eq_mul_fun, ← inv_kroneckerSum_diagonal lam₁ lam₂ hsum]

/-- Two-factor normal Kronecker-sum solver equivalence (exact conjugate form):
given unitary eigendecompositions `A₁ = U₁ * diagonal λ₁ * U₁ᴴ` and
`A₂ = U₂ * diagonal λ₂ * U₂ᴴ`, and nonvanishing sums `λ₁ i + λ₂ j ≠ 0`, the system
`(A₂ ⊕ A₁) *ᵥ X.vec = Y.vec` holds if and only if
`X = normalMatrixSolver2 U₁ (U₂.map star) lam₁ lam₂ Y = U₁ * (C ⊙ (U₁ᴴ * Y * U₂.map star)) * U₂ᵀ`.
When `U₂` has real entries (`TrivialStar K` or `U₂.map star = U₂`), this coincides with
`U₁ * (C ⊙ (U₁ᴴ * Y * U₂)) * U₂ᴴ`. -/
theorem normalKroneckerSum2_solve_iff {n₁ n₂ : ℕ} {K : Type*} [Field K] [StarRing K]
    (A₁ : Matrix (Fin n₁) (Fin n₁) K) (A₂ : Matrix (Fin n₂) (Fin n₂) K)
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (lam₁ : Fin n₁ → K) (lam₂ : Fin n₂ → K)
    (hU₁ : U₁ ∈ unitaryGroup (Fin n₁) K) (hU₂ : U₂ ∈ unitaryGroup (Fin n₂) K)
    (hA₁ : A₁ = U₁ * diagonal lam₁ * U₁ᴴ) (hA₂ : A₂ = U₂ * diagonal lam₂ * U₂ᴴ)
    (hsum : ∀ i j, lam₁ i + lam₂ j ≠ 0)
    (X Y : Matrix (Fin n₁) (Fin n₂) K) :
    kroneckerSum A₂ A₁ *ᵥ X.vec = Y.vec ↔
      X = normalMatrixSolver2 U₁ (U₂.map star) lam₁ lam₂ Y := by
  let V₂ := U₂.map star
  have hV₂ : V₂.map star = U₂ := by ext i j; simp [V₂]
  have hU : (U₂ ⊗ₖ U₁) ∈ unitaryGroup (Fin n₂ × Fin n₁) K :=
    Matrix.kronecker_mem_unitary hU₂ hU₁
  have hUU : (U₂ ⊗ₖ U₁) * (U₂ ⊗ₖ U₁)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hU'U : (U₂ ⊗ₖ U₁)ᴴ * (U₂ ⊗ₖ U₁) = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hA : kroneckerSum A₂ A₁ =
      (U₂ ⊗ₖ U₁) * kroneckerSum (diagonal lam₂) (diagonal lam₁) * (U₂ ⊗ₖ U₁)ᴴ := by
    rw [hA₁, hA₂]
    exact kroneckerSum_eq_conj_diagonal U₁ U₂ lam₁ lam₂ hU₁ hU₂
  have hD_det : IsUnit (kroneckerSum (diagonal lam₂) (diagonal lam₁)).det := by
    rw [kroneckerSum_diagonal_eq, Matrix.det_diagonal, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    rintro ⟨j, i⟩ _
    simpa using hsum i j
  rw [← Matrix.vec_inj, normalMatrixSolver2_vec U₁ V₂ lam₁ lam₂ hsum Y, hV₂, hA]
  set D := kroneckerSum (diagonal lam₂) (diagonal lam₁)
  change ((U₂ ⊗ₖ U₁) * D * (U₂ ⊗ₖ U₁)ᴴ) *ᵥ X.vec = Y.vec ↔
    X.vec = (U₂ ⊗ₖ U₁) *ᵥ (D⁻¹ *ᵥ ((U₂ ⊗ₖ U₁)ᴴ *ᵥ Y.vec))
  constructor
  · intro hxy
    have h1 : D *ᵥ ((U₂ ⊗ₖ U₁)ᴴ *ᵥ X.vec) = (U₂ ⊗ₖ U₁)ᴴ *ᵥ Y.vec := by
      calc D *ᵥ ((U₂ ⊗ₖ U₁)ᴴ *ᵥ X.vec)
          = ((U₂ ⊗ₖ U₁)ᴴ * (U₂ ⊗ₖ U₁)) *ᵥ (D *ᵥ ((U₂ ⊗ₖ U₁)ᴴ *ᵥ X.vec)) := by
              rw [hU'U, Matrix.one_mulVec]
        _ = (U₂ ⊗ₖ U₁)ᴴ *ᵥ (((U₂ ⊗ₖ U₁) * D * (U₂ ⊗ₖ U₁)ᴴ) *ᵥ X.vec) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (U₂ ⊗ₖ U₁)ᴴ *ᵥ Y.vec := by rw [hxy]
    have h2 : (U₂ ⊗ₖ U₁)ᴴ *ᵥ X.vec = D⁻¹ *ᵥ ((U₂ ⊗ₖ U₁)ᴴ *ᵥ Y.vec) := by
      calc (U₂ ⊗ₖ U₁)ᴴ *ᵥ X.vec
          = (D⁻¹ * D) *ᵥ ((U₂ ⊗ₖ U₁)ᴴ *ᵥ X.vec) := by
              rw [Matrix.nonsing_inv_mul D hD_det, Matrix.one_mulVec]
        _ = D⁻¹ *ᵥ (D *ᵥ ((U₂ ⊗ₖ U₁)ᴴ *ᵥ X.vec)) := by rw [← Matrix.mulVec_mulVec]
        _ = D⁻¹ *ᵥ ((U₂ ⊗ₖ U₁)ᴴ *ᵥ Y.vec) := by rw [h1]
    calc X.vec = ((U₂ ⊗ₖ U₁) * (U₂ ⊗ₖ U₁)ᴴ) *ᵥ X.vec := by rw [hUU, Matrix.one_mulVec]
      _ = (U₂ ⊗ₖ U₁) *ᵥ ((U₂ ⊗ₖ U₁)ᴴ *ᵥ X.vec) := by rw [Matrix.mulVec_mulVec]
      _ = (U₂ ⊗ₖ U₁) *ᵥ (D⁻¹ *ᵥ ((U₂ ⊗ₖ U₁)ᴴ *ᵥ Y.vec)) := by rw [h2]
  · intro hx
    rw [hx]
    calc ((U₂ ⊗ₖ U₁) * D * (U₂ ⊗ₖ U₁)ᴴ) *ᵥ ((U₂ ⊗ₖ U₁) *ᵥ (D⁻¹ *ᵥ ((U₂ ⊗ₖ U₁)ᴴ *ᵥ Y.vec)))
        = (U₂ ⊗ₖ U₁) *ᵥ (D *ᵥ (((U₂ ⊗ₖ U₁)ᴴ * (U₂ ⊗ₖ U₁)) *ᵥ
            (D⁻¹ *ᵥ ((U₂ ⊗ₖ U₁)ᴴ *ᵥ Y.vec)))) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (U₂ ⊗ₖ U₁) *ᵥ ((D * D⁻¹) *ᵥ ((U₂ ⊗ₖ U₁)ᴴ *ᵥ Y.vec)) := by
            rw [hU'U, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
      _ = ((U₂ ⊗ₖ U₁) * (U₂ ⊗ₖ U₁)ᴴ) *ᵥ Y.vec := by
            rw [Matrix.mul_nonsing_inv D hD_det, Matrix.one_mulVec, Matrix.mulVec_mulVec]
      _ = Y.vec := by rw [hUU, Matrix.one_mulVec]

/-- Real orthogonal specialization of `normalKroneckerSum2_solve_iff`: when `TrivialStar K` holds,
`U₂.map star = U₂` so `X = U₁ * (C ⊙ (U₁ᴴ * Y * U₂)) * U₂ᴴ`. -/
theorem normalKroneckerSum2_solve_real_iff {n₁ n₂ : ℕ} {K : Type*} [Field K] [StarRing K]
    [TrivialStar K]
    (A₁ : Matrix (Fin n₁) (Fin n₁) K) (A₂ : Matrix (Fin n₂) (Fin n₂) K)
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (lam₁ : Fin n₁ → K) (lam₂ : Fin n₂ → K)
    (hU₁ : U₁ ∈ unitaryGroup (Fin n₁) K) (hU₂ : U₂ ∈ unitaryGroup (Fin n₂) K)
    (hA₁ : A₁ = U₁ * diagonal lam₁ * U₁ᴴ) (hA₂ : A₂ = U₂ * diagonal lam₂ * U₂ᴴ)
    (hsum : ∀ i j, lam₁ i + lam₂ j ≠ 0)
    (X Y : Matrix (Fin n₁) (Fin n₂) K) :
    kroneckerSum A₂ A₁ *ᵥ X.vec = Y.vec ↔
      X = normalMatrixSolver2 U₁ U₂ lam₁ lam₂ Y := by
  have hst : U₂.map star = U₂ := by ext i j; simp
  simpa [hst] using
    normalKroneckerSum2_solve_iff A₁ A₂ U₁ U₂ lam₁ lam₂ hU₁ hU₂ hA₁ hA₂ hsum X Y

/-- Uniqueness and existence form of the two-factor normal Kronecker-sum solver starting directly
from `IsStarNormal` hypotheses on `A₁, A₂ : Matrix (Fin nᵢ) (Fin nᵢ) ℂ`: there exist unitary
eigendecompositions `Aᵢ = Uᵢ * diagonal λᵢ * Uᵢᴴ` characterizing `normalMatrixSolver2` as the
unique solution whenever all eigenvalue pairs have nonzero sum. -/
theorem normalKroneckerSum2_solve_of_isStarNormal {n₁ n₂ : ℕ}
    (A₁ : Matrix (Fin n₁) (Fin n₁) ℂ) (A₂ : Matrix (Fin n₂) (Fin n₂) ℂ)
    [IsStarNormal A₁] [IsStarNormal A₂] :
    ∃ U₁ ∈ unitaryGroup (Fin n₁) ℂ, ∃ U₂ ∈ unitaryGroup (Fin n₂) ℂ,
    ∃ lam₁ : Fin n₁ → ℂ, ∃ lam₂ : Fin n₂ → ℂ,
      A₁ = U₁ * diagonal lam₁ * U₁ᴴ ∧
      A₂ = U₂ * diagonal lam₂ * U₂ᴴ ∧
      ((∀ i j, lam₁ i + lam₂ j ≠ 0) →
        ∀ X Y : Matrix (Fin n₁) (Fin n₂) ℂ,
          kroneckerSum A₂ A₁ *ᵥ X.vec = Y.vec ↔
            X = normalMatrixSolver2 U₁ (U₂.map star) lam₁ lam₂ Y) := by
  obtain ⟨U₁, hU₁, lam₁, hA₁⟩ :=
    (Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star A₁).mp inferInstance
  obtain ⟨U₂, hU₂, lam₂, hA₂⟩ :=
    (Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star A₂).mp inferInstance
  have hA₁' : A₁ = U₁ * diagonal lam₁ * U₁ᴴ := by simpa [star_eq_conjTranspose] using hA₁
  have hA₂' : A₂ = U₂ * diagonal lam₂ * U₂ᴴ := by simpa [star_eq_conjTranspose] using hA₂
  refine ⟨U₁, hU₁, U₂, hU₂, lam₁, lam₂, hA₁', hA₂', ?_⟩
  intro hsum X Y
  exact normalKroneckerSum2_solve_iff A₁ A₂ U₁ U₂ lam₁ lam₂ hU₁ hU₂ hA₁' hA₂' hsum X Y

/-- Counterexample showing that over `ℂ`, writing `U₁ * (C ⊙ (U₁ᴴ * Y * U₂)) * U₂ᴴ` without
complex-conjugating `U₂` to `U₂.map star` fails for diagonalizable complex normal `2 × 2` matrices
`A₁, A₂` whose second unitary factor `U₂` has non-real entries. -/
theorem corollary1_complex_literal_counterexample :
    let U₁ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let U₂ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = j then (3 : ℂ) / 5 else ((4 : ℂ) / 5) * Complex.I
    let lam₁ : Fin 2 → ℂ := ![1, 2]
    let lam₂ : Fin 2 → ℂ := ![1, 3]
    let A₁ : Matrix (Fin 2) (Fin 2) ℂ := U₁ * diagonal lam₁ * U₁ᴴ
    let A₂ : Matrix (Fin 2) (Fin 2) ℂ := U₂ * diagonal lam₂ * U₂ᴴ
    let Y : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let Xliteral : Matrix (Fin 2) (Fin 2) ℂ := normalMatrixSolver2 U₁ U₂ lam₁ lam₂ Y
    let Xexact : Matrix (Fin 2) (Fin 2) ℂ := normalMatrixSolver2 U₁ (U₂.map star) lam₁ lam₂ Y
    IsStarNormal A₁ ∧ IsStarNormal A₂ ∧
      U₁ ∈ unitaryGroup (Fin 2) ℂ ∧ U₂ ∈ unitaryGroup (Fin 2) ℂ ∧
      (∀ i j, lam₁ i + lam₂ j ≠ 0) ∧
      kroneckerSum A₂ A₁ *ᵥ Xexact.vec = Y.vec ∧
      kroneckerSum A₂ A₁ *ᵥ Xliteral.vec ≠ Y.vec := by
  dsimp only
  let U₂ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then (3 : ℂ) / 5 else ((4 : ℂ) / 5) * Complex.I
  let Y : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  have hU₁ : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; simp
  have hU₂ : U₂ ∈ unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U₂, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;>
      norm_num [Complex.ext_iff]
  have hN₁ : IsStarNormal
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) * diagonal (![1, 2] : Fin 2 → ℂ) *
        (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) := by
    rw [Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star]
    exact ⟨1, hU₁, ![1, 2], by simp⟩
  have hN₂ : IsStarNormal (U₂ * diagonal (![1, 3] : Fin 2 → ℂ) * U₂ᴴ) := by
    rw [Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star]
    exact ⟨U₂, hU₂, ![1, 3], by simp [star_eq_conjTranspose]⟩
  have hsum : ∀ i j : Fin 2, (![1, 2] : Fin 2 → ℂ) i + (![1, 3] : Fin 2 → ℂ) j ≠ 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num
  have hexact := (normalKroneckerSum2_solve_iff
    (1 * diagonal (![1, 2] : Fin 2 → ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)
    (U₂ * diagonal (![1, 3] : Fin 2 → ℂ) * U₂ᴴ)
    1 U₂ ![1, 2] ![1, 3] hU₁ hU₂ rfl rfl hsum
    (normalMatrixSolver2 1 (U₂.map star) ![1, 2] ![1, 3] Y)
    Y).mpr rfl
  refine ⟨hN₁, hN₂, hU₁, hU₂, hsum, hexact, ?_⟩
  intro hbad
  rw [kroneckerSum_mulVec_vec_iff_sylvester] at hbad
  have hcoord := congrFun (congrFun hbad 0) 1
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    normalMatrixSolver2_def, Matrix.hadamard_apply, Matrix.of_apply,
    Fin.sum_univ_two, Fin.isValue] at hcoord
  simp [Complex.ext_iff] at hcoord
  norm_num at hcoord

end NormalSolver

end Papers.arxiv_2410_04026
