module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Y. Al-Dweik, Abdallah Sayyed-Ahmad,
   "Efficient tensor-based approach to solving linear systems involving Kronecker sum of
   matrices", arXiv:2410.04026 (v2), https://arxiv.org/abs/2410.04026. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04026.NormalKroneckerSolver
public import Papers.arxiv_2410_04026.UpperTriangularKronecker
public import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Tensor-Based Solver for Kronecker Sums of General Matrices

This module formalizes the recursive nilpotent Schur-form Kronecker-sum solvers and spectral
uniqueness characterizations of Ahmad Y. Al-Dweik and Abdallah Sayyed-Ahmad, *"Efficient
tensor-based approach to solving linear systems involving Kronecker sum of matrices"*
(`arXiv:2410.04026v2`).

## Main declarations

* `Papers.arxiv_2410_04026.generalTensorK`, `Papers.arxiv_2410_04026.generalTensorSolver3`,
  `Papers.arxiv_2410_04026.generalKroneckerSum3_solve_iff`,
  `Papers.arxiv_2410_04026.generalKroneckerSum3_solve_of_schur`: recursive nilpotent tensor
  solver and unconditional Schur existence/uniqueness theorem for arbitrary complex matrices
  `A₁, A₂, A₃`.
* `Papers.arxiv_2410_04026.generalTensorK_eq_zero_of_le`,
  `Papers.arxiv_2410_04026.generalTensorSolver3_truncate_of_nilpotencyClass_le`,
  `Papers.arxiv_2410_04026.spectralRadius_strictUpperKronSum3_inv_mul_lt_one`,
  `Papers.arxiv_2410_04026.tendsto_generalTensorK_atTop_nhds_zero`: finite-step nilpotent
  vanishing (`K_j = 0` for `j ≥ d`), exact truncation at `nilpotencyClass N`, spectral radius
  `< 1`, and convergence `K_j → 0` (`d`-mode extension in
  `Papers.arxiv_2410_04026.NModeKroneckerSolver`).
* `Papers.arxiv_2410_04026.sylvesterTensor_existsUnique_iff`,
  `Papers.arxiv_2410_04026.sylvester_existsUnique_iff`: exact spectral `iff` criterion for
  unique solvability of the three-factor Sylvester tensor equation and two-factor Sylvester matrix
  equation.
* `Papers.arxiv_2410_04026.generalMatrixK2`, `Papers.arxiv_2410_04026.generalMatrixSolver2`,
  `Papers.arxiv_2410_04026.generalKroneckerSum2_solve_iff`,
  `Papers.arxiv_2410_04026.generalKroneckerSum2_solve_real_iff`,
  `Papers.arxiv_2410_04026.generalKroneckerSum2_solve_of_schur`,
  `Papers.arxiv_2410_04026.corollary2_literal_counterexample`: repaired two-factor recursion
  `K_{j+1} = C ⊙ (T̃⁽¹⁾ K_j + K_j T̃⁽²⁾ᵀ)` and compiling counterexample to the literal
  `K_j T̃⁽¹⁾ᵀ` formula.

## Source correspondence

* Abstract, Section 1 Introduction, and Section 6 Conclusion (`arXiv:2410.04026v2`, lines 40,
  47, 50, 646).
* Section 4.2, Theorem 4.5 (`arXiv:2410.04026v2`, lines 309–379).
* Section 4.2, Remark 4.6 (`arXiv:2410.04026v2`, lines 381–383).
* Section 4.2, Corollary 4.7 (`arXiv:2410.04026v2`, lines 385–408).

## Formalization Notes

* In Corollary 4.7 (`arXiv:2410.04026v2`, line 401), the second-mode recursion term is
  printed as `K_j \tilde{T}^{(1)^T}` instead of `K_j \tilde{T}^{(2)^T}`, and over `ℂ` the 2-mode
  identity `Y ×₂ U⁽²⁾* = Y \overline{U⁽²⁾}` conjugates `U⁽²⁾` (`U⁽²⁾.map star`) just as in
  Corollary 4.3. The repaired recursion is proved in `generalKroneckerSum2_solve_iff`
  and `generalKroneckerSum2_solve_real_iff`, while `corollary2_literal_counterexample` exhibits an
  explicit `2 × 2` real upper-triangular non-normal system where the literal `K_j \tilde{T}^{(1)^T}`
  formula fails.
-/

public section

namespace Papers.arxiv_2410_04026

open Matrix
open scoped BigOperators Kronecker

/-! ### 1. General 3-Factor Schur Tensor Solver and Truncation -/

section GeneralSolver3

/-- Recursive tensor sequence `K_j` for three-factor upper-triangular Schur factors:
* `K₀ = C ⊙₃ (Y ×₁ U₁ᴴ ×₂ U₂ᴴ ×₃ U₃ᴴ)`
* `K_{j+1} = C ⊙₃ (K_j ×₁ T̃₁ + K_j ×₂ T̃₂ + K_j ×₃ T̃₃)`
where `C i j k = (T₁ i i + T₂ j j + T₃ k k)⁻¹` and `T̃ᵢ = Tᵢ - diag(Tᵢ)`. -/
def generalTensorK {n₁ n₂ n₃ : ℕ} {K : Type*} [CommRing K] [StarRing K] [Inv K]
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (U₃ : Matrix (Fin n₃) (Fin n₃) K)
    (T₁ : Matrix (Fin n₁) (Fin n₁) K) (T₂ : Matrix (Fin n₂) (Fin n₂) K)
    (T₃ : Matrix (Fin n₃) (Fin n₃) K)
    (Y : Tensor3 n₁ n₂ n₃ K) : ℕ → Tensor3 n₁ n₂ n₃ K
  | 0 =>
    let C : Tensor3 n₁ n₂ n₃ K := fun i j k ↦ (T₁ i i + T₂ j j + T₃ k k)⁻¹
    hadamard3 C (mode3Prod (mode2Prod (mode1Prod Y U₁ᴴ) U₂ᴴ) U₃ᴴ)
  | j + 1 =>
    let C : Tensor3 n₁ n₂ n₃ K := fun i j k ↦ (T₁ i i + T₂ j j + T₃ k k)⁻¹
    let prev := generalTensorK U₁ U₂ U₃ T₁ T₂ T₃ Y j
    hadamard3 C (mode1Prod prev (strictUpperPart T₁) +
      mode2Prod prev (strictUpperPart T₂) + mode3Prod prev (strictUpperPart T₃))

/-- Base step `K₀` of `generalTensorK`. -/
@[simp]
theorem generalTensorK_zero {n₁ n₂ n₃ : ℕ} {K : Type*} [CommRing K] [StarRing K] [Inv K]
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (U₃ : Matrix (Fin n₃) (Fin n₃) K)
    (T₁ : Matrix (Fin n₁) (Fin n₁) K) (T₂ : Matrix (Fin n₂) (Fin n₂) K)
    (T₃ : Matrix (Fin n₃) (Fin n₃) K)
    (Y : Tensor3 n₁ n₂ n₃ K) :
    generalTensorK U₁ U₂ U₃ T₁ T₂ T₃ Y 0 =
      hadamard3 (fun i j k ↦ (T₁ i i + T₂ j j + T₃ k k)⁻¹)
        (mode3Prod (mode2Prod (mode1Prod Y U₁ᴴ) U₂ᴴ) U₃ᴴ) := by
  rw [generalTensorK]

/-- Recursive step `K_{j+1}` of `generalTensorK`. -/
@[simp]
theorem generalTensorK_succ {n₁ n₂ n₃ : ℕ} {K : Type*} [CommRing K] [StarRing K] [Inv K]
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (U₃ : Matrix (Fin n₃) (Fin n₃) K)
    (T₁ : Matrix (Fin n₁) (Fin n₁) K) (T₂ : Matrix (Fin n₂) (Fin n₂) K)
    (T₃ : Matrix (Fin n₃) (Fin n₃) K)
    (Y : Tensor3 n₁ n₂ n₃ K) (j : ℕ) :
    generalTensorK U₁ U₂ U₃ T₁ T₂ T₃ Y (j + 1) =
      hadamard3 (fun i j k ↦ (T₁ i i + T₂ j j + T₃ k k)⁻¹)
        (mode1Prod (generalTensorK U₁ U₂ U₃ T₁ T₂ T₃ Y j) (strictUpperPart T₁) +
          mode2Prod (generalTensorK U₁ U₂ U₃ T₁ T₂ T₃ Y j) (strictUpperPart T₂) +
          mode3Prod (generalTensorK U₁ U₂ U₃ T₁ T₂ T₃ Y j) (strictUpperPart T₃)) := by
  rw [generalTensorK]

/-- Explicit tensor-based solution formula truncated at `m` terms (full bound `m = n₁ * n₂ * n₃`):
`X = (∑ j ∈ Finset.range m, (-1)^j • K_j) ×₁ U₁ ×₂ U₂ ×₃ U₃`. -/
def generalTensorSolver3 {n₁ n₂ n₃ : ℕ} {K : Type*} [CommRing K] [StarRing K] [Inv K]
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (U₃ : Matrix (Fin n₃) (Fin n₃) K)
    (T₁ : Matrix (Fin n₁) (Fin n₁) K) (T₂ : Matrix (Fin n₂) (Fin n₂) K)
    (T₃ : Matrix (Fin n₃) (Fin n₃) K)
    (m : ℕ) (Y : Tensor3 n₁ n₂ n₃ K) : Tensor3 n₁ n₂ n₃ K :=
  mode3Prod (mode2Prod (mode1Prod
    (∑ j ∈ Finset.range m, (-1 : K) ^ j • generalTensorK U₁ U₂ U₃ T₁ T₂ T₃ Y j) U₁) U₂) U₃

/-- Definitional expansion of `generalTensorSolver3`. -/
theorem generalTensorSolver3_def {n₁ n₂ n₃ : ℕ} {K : Type*} [CommRing K] [StarRing K] [Inv K]
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (U₃ : Matrix (Fin n₃) (Fin n₃) K)
    (T₁ : Matrix (Fin n₁) (Fin n₁) K) (T₂ : Matrix (Fin n₂) (Fin n₂) K)
    (T₃ : Matrix (Fin n₃) (Fin n₃) K)
    (m : ℕ) (Y : Tensor3 n₁ n₂ n₃ K) :
    generalTensorSolver3 U₁ U₂ U₃ T₁ T₂ T₃ m Y =
      mode3Prod (mode2Prod (mode1Prod
        (∑ j ∈ Finset.range m, (-1 : K) ^ j • generalTensorK U₁ U₂ U₃ T₁ T₂ T₃ Y j)
        U₁) U₂) U₃ := by
  rw [generalTensorSolver3]

private lemma kroneckerSum3_eq_conj_upper {n₁ n₂ n₃ : ℕ} {K : Type*} [CommRing K] [StarRing K]
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (U₃ : Matrix (Fin n₃) (Fin n₃) K)
    (T₁ : Matrix (Fin n₁) (Fin n₁) K) (T₂ : Matrix (Fin n₂) (Fin n₂) K)
    (T₃ : Matrix (Fin n₃) (Fin n₃) K)
    (hU₁ : U₁ ∈ unitaryGroup (Fin n₁) K) (hU₂ : U₂ ∈ unitaryGroup (Fin n₂) K)
    (hU₃ : U₃ ∈ unitaryGroup (Fin n₃) K) :
    kroneckerSum3 (U₃ * T₃ * U₃ᴴ) (U₂ * T₂ * U₂ᴴ) (U₁ * T₁ * U₁ᴴ) =
      (U₃ ⊗ₖ U₂ ⊗ₖ U₁) * kroneckerSum3 T₃ T₂ T₁ * (U₃ ⊗ₖ U₂ ⊗ₖ U₁)ᴴ := by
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

private lemma diagonal_mulVec_eq_mul_fun' {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (d v : ι → R) : diagonal d *ᵥ v = d * v := by
  ext i; simp [mulVec_diagonal]

private lemma vec3_generalTensorK_eq_pow_mulVec {n₁ n₂ n₃ : ℕ} {K : Type*} [Field K] [StarRing K]
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (U₃ : Matrix (Fin n₃) (Fin n₃) K)
    (T₁ : Matrix (Fin n₁) (Fin n₁) K) (T₂ : Matrix (Fin n₂) (Fin n₂) K)
    (T₃ : Matrix (Fin n₃) (Fin n₃) K)
    (hsum : ∀ i j k, T₁ i i + T₂ j j + T₃ k k ≠ 0)
    (Y : Tensor3 n₁ n₂ n₃ K) (j : ℕ) :
    let D := kroneckerSum3 (Matrix.diagPart T₃) (Matrix.diagPart T₂) (Matrix.diagPart T₁)
    let N := D⁻¹ * kroneckerSum3 (strictUpperPart T₃) (strictUpperPart T₂) (strictUpperPart T₁)
    vec3 (generalTensorK U₁ U₂ U₃ T₁ T₂ T₃ Y j) =
      N ^ j *ᵥ (D⁻¹ *ᵥ ((U₃ ⊗ₖ U₂ ⊗ₖ U₁)ᴴ *ᵥ vec3 Y)) := by
  intro D N
  have hDinv : D⁻¹ = diagonal (vec3 fun i j k ↦ (T₁ i i + T₂ j j + T₃ k k)⁻¹) :=
    inv_kroneckerSum3_diagPart T₁ T₂ T₃ hsum
  induction j with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec, generalTensorK_zero, vec3_hadamard3,
      vec3_mode3Prod_mode2Prod_mode1Prod, ← Matrix.conjTranspose_kronecker,
      ← Matrix.conjTranspose_kronecker, ← diagonal_mulVec_eq_mul_fun', ← hDinv]
  | succ j ih =>
    rw [generalTensorK_succ, vec3_hadamard3, ← diagonal_mulVec_eq_mul_fun', ← hDinv]
    have hadd_order :
        mode1Prod (generalTensorK U₁ U₂ U₃ T₁ T₂ T₃ Y j) (strictUpperPart T₁) +
          mode2Prod (generalTensorK U₁ U₂ U₃ T₁ T₂ T₃ Y j) (strictUpperPart T₂) +
          mode3Prod (generalTensorK U₁ U₂ U₃ T₁ T₂ T₃ Y j) (strictUpperPart T₃) =
        mode3Prod (generalTensorK U₁ U₂ U₃ T₁ T₂ T₃ Y j) (strictUpperPart T₃) +
          mode2Prod (generalTensorK U₁ U₂ U₃ T₁ T₂ T₃ Y j) (strictUpperPart T₂) +
          mode1Prod (generalTensorK U₁ U₂ U₃ T₁ T₂ T₃ Y j) (strictUpperPart T₁) := by
      abel
    rw [hadd_order, vec3_sylvesterTensor, ih, pow_succ', Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]

/-- Finite-step nilpotent vanishing: for upper-triangular `T₁, T₂, T₃` with
`T₁ i i + T₂ j j + T₃ k k ≠ 0`, `generalTensorK U₁ U₂ U₃ T₁ T₂ T₃ Y j = 0` whenever
`n₁ * n₂ * n₃ ≤ j`. -/
theorem generalTensorK_eq_zero_of_le {n₁ n₂ n₃ : ℕ} {K : Type*} [Field K] [StarRing K]
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (U₃ : Matrix (Fin n₃) (Fin n₃) K)
    {T₁ : Matrix (Fin n₁) (Fin n₁) K} {T₂ : Matrix (Fin n₂) (Fin n₂) K}
    {T₃ : Matrix (Fin n₃) (Fin n₃) K}
    (hT₁ : T₁.IsUpperTriangular) (hT₂ : T₂.IsUpperTriangular) (hT₃ : T₃.IsUpperTriangular)
    (hsum : ∀ i j k, T₁ i i + T₂ j j + T₃ k k ≠ 0)
    (Y : Tensor3 n₁ n₂ n₃ K) {j : ℕ} (hj : n₁ * n₂ * n₃ ≤ j) :
    generalTensorK U₁ U₂ U₃ T₁ T₂ T₃ Y j = 0 := by
  let D := kroneckerSum3 (Matrix.diagPart T₃) (Matrix.diagPart T₂) (Matrix.diagPart T₁)
  let N := D⁻¹ * kroneckerSum3 (strictUpperPart T₃) (strictUpperPart T₂) (strictUpperPart T₁)
  have hNj : N ^ j = 0 :=
    pow_eq_zero_of_le hj (pow_card_strictUpperKronSum3_inv_mul_eq_zero hT₁ hT₂ hT₃ hsum)
  rw [← vec3_inj, vec3_generalTensorK_eq_pow_mulVec U₁ U₂ U₃ T₁ T₂ T₃ hsum Y j, hNj,
    Matrix.zero_mulVec, vec3_zero]

/-- Spectral radius and power convergence for the nilpotent off-diagonal operator
`N = (Λ₃ ⊕ Λ₂ ⊕ Λ₁)⁻¹ * (T̃₃ ⊕ T̃₂ ⊕ T̃₁)` over `ℂ`: `N ^ k → 0` as `k → ∞` and
`spectralRadius ℂ N < 1`. -/
theorem spectralRadius_strictUpperKronSum3_inv_mul_lt_one {n₁ n₂ n₃ : ℕ}
    {T₁ : Matrix (Fin n₁) (Fin n₁) ℂ} {T₂ : Matrix (Fin n₂) (Fin n₂) ℂ}
    {T₃ : Matrix (Fin n₃) (Fin n₃) ℂ}
    (hT₁ : T₁.IsUpperTriangular) (hT₂ : T₂.IsUpperTriangular) (hT₃ : T₃.IsUpperTriangular)
    (hsum : ∀ i j k, T₁ i i + T₂ j j + T₃ k k ≠ 0) :
    let N := (kroneckerSum3 (Matrix.diagPart T₃) (Matrix.diagPart T₂) (Matrix.diagPart T₁))⁻¹ *
      kroneckerSum3 (strictUpperPart T₃) (strictUpperPart T₂) (strictUpperPart T₁)
    Filter.Tendsto (fun k : ℕ ↦ N ^ k) Filter.atTop (nhds 0) ∧ spectralRadius ℂ N < 1 := by
  intro N
  have hpow : N ^ (n₁ * n₂ * n₃) = 0 :=
    pow_card_strictUpperKronSum3_inv_mul_eq_zero hT₁ hT₂ hT₃ hsum
  have htend : Filter.Tendsto (fun k : ℕ ↦ N ^ k) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.congr'
      (Filter.eventually_atTop.mpr ⟨n₁ * n₂ * n₃, fun k hk ↦ (pow_eq_zero_of_le hk hpow).symm⟩)
  exact ⟨htend, (Matrix.tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one N).mp htend⟩

/-- Convergence `generalTensorK U₁ U₂ U₃ T₁ T₂ T₃ Y j → 0` as `j → ∞`. -/
theorem tendsto_generalTensorK_atTop_nhds_zero {n₁ n₂ n₃ : ℕ} {K : Type*}
    [Field K] [StarRing K] [TopologicalSpace K]
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (U₃ : Matrix (Fin n₃) (Fin n₃) K)
    {T₁ : Matrix (Fin n₁) (Fin n₁) K} {T₂ : Matrix (Fin n₂) (Fin n₂) K}
    {T₃ : Matrix (Fin n₃) (Fin n₃) K}
    (hT₁ : T₁.IsUpperTriangular) (hT₂ : T₂.IsUpperTriangular) (hT₃ : T₃.IsUpperTriangular)
    (hsum : ∀ i j k, T₁ i i + T₂ j j + T₃ k k ≠ 0)
    (Y : Tensor3 n₁ n₂ n₃ K) :
    Filter.Tendsto (generalTensorK U₁ U₂ U₃ T₁ T₂ T₃ Y) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr
    ⟨n₁ * n₂ * n₃, fun _ hj ↦ (generalTensorK_eq_zero_of_le U₁ U₂ U₃ hT₁ hT₂ hT₃ hsum Y hj).symm⟩)

/-- Exact nilpotency-class truncation: when `d = nilpotencyClass N ≤ m`, truncating
`generalTensorSolver3` at `d` produces the exact same solution tensor. -/
theorem generalTensorSolver3_truncate_of_nilpotencyClass_le {n₁ n₂ n₃ : ℕ} {K : Type*}
    [Field K] [StarRing K]
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (U₃ : Matrix (Fin n₃) (Fin n₃) K)
    (T₁ : Matrix (Fin n₁) (Fin n₁) K) (T₂ : Matrix (Fin n₂) (Fin n₂) K)
    (T₃ : Matrix (Fin n₃) (Fin n₃) K)
    (hsum : ∀ i j k, T₁ i i + T₂ j j + T₃ k k ≠ 0)
    (Y : Tensor3 n₁ n₂ n₃ K) {m : ℕ}
    (hm : nilpotencyClass ((kroneckerSum3 (Matrix.diagPart T₃) (Matrix.diagPart T₂)
        (Matrix.diagPart T₁))⁻¹ *
      kroneckerSum3 (strictUpperPart T₃) (strictUpperPart T₂) (strictUpperPart T₁)) ≤ m)
    (hN : IsNilpotent ((kroneckerSum3 (Matrix.diagPart T₃) (Matrix.diagPart T₂)
        (Matrix.diagPart T₁))⁻¹ *
      kroneckerSum3 (strictUpperPart T₃) (strictUpperPart T₂) (strictUpperPart T₁))) :
    generalTensorSolver3 U₁ U₂ U₃ T₁ T₂ T₃ m Y =
      generalTensorSolver3 U₁ U₂ U₃ T₁ T₂ T₃
        (nilpotencyClass ((kroneckerSum3 (Matrix.diagPart T₃) (Matrix.diagPart T₂)
            (Matrix.diagPart T₁))⁻¹ *
          kroneckerSum3 (strictUpperPart T₃) (strictUpperPart T₂) (strictUpperPart T₁))) Y := by
  let D := kroneckerSum3 (Matrix.diagPart T₃) (Matrix.diagPart T₂) (Matrix.diagPart T₁)
  let N := D⁻¹ * kroneckerSum3 (strictUpperPart T₃) (strictUpperPart T₂) (strictUpperPart T₁)
  let d := nilpotencyClass N
  have hzero : ∀ j, d ≤ j → generalTensorK U₁ U₂ U₃ T₁ T₂ T₃ Y j = 0 := fun j hj ↦ by
    have hNj : N ^ j = 0 := pow_eq_zero_of_le hj (pow_nilpotencyClass hN)
    rw [← vec3_inj, vec3_generalTensorK_eq_pow_mulVec U₁ U₂ U₃ T₁ T₂ T₃ hsum Y j, hNj,
      Matrix.zero_mulVec, vec3_zero]
  rw [generalTensorSolver3_def, generalTensorSolver3_def]
  congr 3
  rw [← Finset.sum_range_add_sum_Ico _ hm]
  have htail : (∑ j ∈ Finset.Ico d m, (-1 : K) ^ j •
      generalTensorK U₁ U₂ U₃ T₁ T₂ T₃ Y j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [hzero j (Finset.mem_Ico.mp hj).1, smul_zero]
  rw [htail, add_zero]

private lemma generalTensorSolver3_vec3 {n₁ n₂ n₃ : ℕ} {K : Type*} [Field K] [StarRing K]
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (U₃ : Matrix (Fin n₃) (Fin n₃) K)
    {T₁ : Matrix (Fin n₁) (Fin n₁) K} {T₂ : Matrix (Fin n₂) (Fin n₂) K}
    {T₃ : Matrix (Fin n₃) (Fin n₃) K}
    (hT₁ : T₁.IsUpperTriangular) (hT₂ : T₂.IsUpperTriangular) (hT₃ : T₃.IsUpperTriangular)
    (hsum : ∀ i j k, T₁ i i + T₂ j j + T₃ k k ≠ 0)
    (Y : Tensor3 n₁ n₂ n₃ K) :
    vec3 (generalTensorSolver3 U₁ U₂ U₃ T₁ T₂ T₃ (n₁ * n₂ * n₃) Y) =
      (U₃ ⊗ₖ U₂ ⊗ₖ U₁) *ᵥ
        ((kroneckerSum3 T₃ T₂ T₁)⁻¹ *ᵥ ((U₃ ⊗ₖ U₂ ⊗ₖ U₁)ᴴ *ᵥ vec3 Y)) := by
  let D := kroneckerSum3 (Matrix.diagPart T₃) (Matrix.diagPart T₂) (Matrix.diagPart T₁)
  let N := D⁻¹ * kroneckerSum3 (strictUpperPart T₃) (strictUpperPart T₂) (strictUpperPart T₁)
  have hinv := inv_kroneckerSum3_upperTriangular_of_pow_eq_zero hsum
    (pow_card_strictUpperKronSum3_inv_mul_eq_zero hT₁ hT₂ hT₃ hsum)
  rw [generalTensorSolver3_def, vec3_mode3Prod_mode2Prod_mode1Prod, vec3_sum, hinv,
    ← Matrix.mulVec_mulVec]
  congr 1
  simp_rw [vec3_smul, vec3_generalTensorK_eq_pow_mulVec U₁ U₂ U₃ T₁ T₂ T₃ hsum Y,
    ← Matrix.smul_mulVec]
  rw [← Matrix.sum_mulVec]

/-- Tensor-based solver equivalence for a three-factor Kronecker sum of arbitrary matrices:
given unitary Schur decompositions `Aᵢ = Uᵢ * Tᵢ * Uᵢᴴ` with `Tᵢ` upper-triangular and nonvanishing
diagonal sums `T₁ i i + T₂ j j + T₃ k k ≠ 0`, `(A₃ ⊕ A₂ ⊕ A₁) *ᵥ vec3 X = vec3 Y` holds if and only
if `X = generalTensorSolver3 U₁ U₂ U₃ T₁ T₂ T₃ (n₁ * n₂ * n₃) Y`. -/
theorem generalKroneckerSum3_solve_iff {n₁ n₂ n₃ : ℕ} {K : Type*} [Field K] [StarRing K]
    (A₁ : Matrix (Fin n₁) (Fin n₁) K) (A₂ : Matrix (Fin n₂) (Fin n₂) K)
    (A₃ : Matrix (Fin n₃) (Fin n₃) K)
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (U₃ : Matrix (Fin n₃) (Fin n₃) K)
    (T₁ : Matrix (Fin n₁) (Fin n₁) K) (T₂ : Matrix (Fin n₂) (Fin n₂) K)
    (T₃ : Matrix (Fin n₃) (Fin n₃) K)
    (hU₁ : U₁ ∈ unitaryGroup (Fin n₁) K) (hU₂ : U₂ ∈ unitaryGroup (Fin n₂) K)
    (hU₃ : U₃ ∈ unitaryGroup (Fin n₃) K)
    (hT₁ : T₁.IsUpperTriangular) (hT₂ : T₂.IsUpperTriangular) (hT₃ : T₃.IsUpperTriangular)
    (hA₁ : A₁ = U₁ * T₁ * U₁ᴴ) (hA₂ : A₂ = U₂ * T₂ * U₂ᴴ) (hA₃ : A₃ = U₃ * T₃ * U₃ᴴ)
    (hsum : ∀ i j k, T₁ i i + T₂ j j + T₃ k k ≠ 0)
    (X Y : Tensor3 n₁ n₂ n₃ K) :
    kroneckerSum3 A₃ A₂ A₁ *ᵥ vec3 X = vec3 Y ↔
      X = generalTensorSolver3 U₁ U₂ U₃ T₁ T₂ T₃ (n₁ * n₂ * n₃) Y := by
  let U := U₃ ⊗ₖ U₂ ⊗ₖ U₁
  let T := kroneckerSum3 T₃ T₂ T₁
  have hU_mem : U ∈ unitaryGroup ((Fin n₃ × Fin n₂) × Fin n₁) K :=
    Matrix.kronecker_mem_unitary (Matrix.kronecker_mem_unitary hU₃ hU₂) hU₁
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  have hA : kroneckerSum3 A₃ A₂ A₁ = U * T * Uᴴ := by
    rw [hA₁, hA₂, hA₃]
    exact kroneckerSum3_eq_conj_upper U₁ U₂ U₃ T₁ T₂ T₃ hU₁ hU₂ hU₃
  have hT_unit : IsUnit T := isUnit_kroneckerSum3_upperTriangular hT₁ hT₂ hT₃ hsum
  have hT_det : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT_unit
  rw [← vec3_inj, generalTensorSolver3_vec3 U₁ U₂ U₃ hT₁ hT₂ hT₃ hsum Y, hA]
  constructor
  · intro hxy
    have h1 : T *ᵥ (Uᴴ *ᵥ vec3 X) = Uᴴ *ᵥ vec3 Y := by
      calc T *ᵥ (Uᴴ *ᵥ vec3 X)
          = (Uᴴ * U) *ᵥ (T *ᵥ (Uᴴ *ᵥ vec3 X)) := by rw [hU'U, Matrix.one_mulVec]
        _ = Uᴴ *ᵥ ((U * T * Uᴴ) *ᵥ vec3 X) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Uᴴ *ᵥ vec3 Y := by rw [hxy]
    have h2 : Uᴴ *ᵥ vec3 X = T⁻¹ *ᵥ (Uᴴ *ᵥ vec3 Y) := by
      calc Uᴴ *ᵥ vec3 X
          = (T⁻¹ * T) *ᵥ (Uᴴ *ᵥ vec3 X) := by
              rw [Matrix.nonsing_inv_mul T hT_det, Matrix.one_mulVec]
        _ = T⁻¹ *ᵥ (T *ᵥ (Uᴴ *ᵥ vec3 X)) := by rw [← Matrix.mulVec_mulVec]
        _ = T⁻¹ *ᵥ (Uᴴ *ᵥ vec3 Y) := by rw [h1]
    calc vec3 X = (U * Uᴴ) *ᵥ vec3 X := by rw [hUU, Matrix.one_mulVec]
      _ = U *ᵥ (Uᴴ *ᵥ vec3 X) := by rw [Matrix.mulVec_mulVec]
      _ = U *ᵥ (T⁻¹ *ᵥ (Uᴴ *ᵥ vec3 Y)) := by rw [h2]
  · intro hx
    rw [hx]
    calc (U * T * Uᴴ) *ᵥ (U *ᵥ (T⁻¹ *ᵥ (Uᴴ *ᵥ vec3 Y)))
        = U *ᵥ (T *ᵥ ((Uᴴ * U) *ᵥ (T⁻¹ *ᵥ (Uᴴ *ᵥ vec3 Y)))) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = U *ᵥ ((T * T⁻¹) *ᵥ (Uᴴ *ᵥ vec3 Y)) := by
            rw [hU'U, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
      _ = (U * Uᴴ) *ᵥ vec3 Y := by
            rw [Matrix.mul_nonsing_inv T hT_det, Matrix.one_mulVec, Matrix.mulVec_mulVec]
      _ = vec3 Y := by rw [hUU, Matrix.one_mulVec]

/-- Unconditional Schur existence and uniqueness form of the three-factor Kronecker-sum solver for
arbitrary complex square matrices `A₁, A₂, A₃` via
`Matrix.exists_mem_unitaryGroup_isUpperTriangular`. -/
theorem generalKroneckerSum3_solve_of_schur {n₁ n₂ n₃ : ℕ}
    (A₁ : Matrix (Fin n₁) (Fin n₁) ℂ) (A₂ : Matrix (Fin n₂) (Fin n₂) ℂ)
    (A₃ : Matrix (Fin n₃) (Fin n₃) ℂ) :
    ∃ U₁ ∈ unitaryGroup (Fin n₁) ℂ, ∃ U₂ ∈ unitaryGroup (Fin n₂) ℂ,
    ∃ U₃ ∈ unitaryGroup (Fin n₃) ℂ,
    ∃ T₁ : Matrix (Fin n₁) (Fin n₁) ℂ, ∃ T₂ : Matrix (Fin n₂) (Fin n₂) ℂ,
    ∃ T₃ : Matrix (Fin n₃) (Fin n₃) ℂ,
      T₁.IsUpperTriangular ∧ T₂.IsUpperTriangular ∧ T₃.IsUpperTriangular ∧
      A₁ = U₁ * T₁ * U₁ᴴ ∧ A₂ = U₂ * T₂ * U₂ᴴ ∧ A₃ = U₃ * T₃ * U₃ᴴ ∧
      ((∀ i j k, T₁ i i + T₂ j j + T₃ k k ≠ 0) →
        ∀ Y : Tensor3 n₁ n₂ n₃ ℂ,
          (∃! X : Tensor3 n₁ n₂ n₃ ℂ, kroneckerSum3 A₃ A₂ A₁ *ᵥ vec3 X = vec3 Y) ∧
            kroneckerSum3 A₃ A₂ A₁ *ᵥ
              vec3 (generalTensorSolver3 U₁ U₂ U₃ T₁ T₂ T₃ (n₁ * n₂ * n₃) Y) = vec3 Y) := by
  obtain ⟨U₁, hU₁, hT₁⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A₁
  obtain ⟨U₂, hU₂, hT₂⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A₂
  obtain ⟨U₃, hU₃, hT₃⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A₃
  let T₁ := star U₁ * A₁ * U₁
  let T₂ := star U₂ * A₂ * U₂
  let T₃ := star U₃ * A₃ * U₃
  have hA₁ : A₁ = U₁ * T₁ * U₁ᴴ := by
    have hu : U₁ * U₁ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU₁
    simp only [T₁, star_eq_conjTranspose, Matrix.mul_assoc, hu, Matrix.mul_one]
    rw [← Matrix.mul_assoc U₁, hu, Matrix.one_mul]
  have hA₂ : A₂ = U₂ * T₂ * U₂ᴴ := by
    have hu : U₂ * U₂ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU₂
    simp only [T₂, star_eq_conjTranspose, Matrix.mul_assoc, hu, Matrix.mul_one]
    rw [← Matrix.mul_assoc U₂, hu, Matrix.one_mul]
  have hA₃ : A₃ = U₃ * T₃ * U₃ᴴ := by
    have hu : U₃ * U₃ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU₃
    simp only [T₃, star_eq_conjTranspose, Matrix.mul_assoc, hu, Matrix.mul_one]
    rw [← Matrix.mul_assoc U₃, hu, Matrix.one_mul]
  refine ⟨U₁, hU₁, U₂, hU₂, U₃, hU₃, T₁, T₂, T₃, hT₁, hT₂, hT₃, hA₁, hA₂, hA₃, ?_⟩
  intro hsum Y
  have hsol : kroneckerSum3 A₃ A₂ A₁ *ᵥ
      vec3 (generalTensorSolver3 U₁ U₂ U₃ T₁ T₂ T₃ (n₁ * n₂ * n₃) Y) = vec3 Y :=
    (generalKroneckerSum3_solve_iff A₁ A₂ A₃ U₁ U₂ U₃ T₁ T₂ T₃
      hU₁ hU₂ hU₃ hT₁ hT₂ hT₃ hA₁ hA₂ hA₃ hsum _ Y).mpr rfl
  refine ⟨⟨generalTensorSolver3 U₁ U₂ U₃ T₁ T₂ T₃ (n₁ * n₂ * n₃) Y, hsol, fun X hX ↦ ?_⟩, hsol⟩
  exact (generalKroneckerSum3_solve_iff A₁ A₂ A₃ U₁ U₂ U₃ T₁ T₂ T₃
    hU₁ hU₂ hU₃ hT₁ hT₂ hT₃ hA₁ hA₂ hA₃ hsum X Y).mp hX

private lemma mem_spectrum_iff_exists_diag_schur {n : ℕ}
    {M U T : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ unitaryGroup (Fin n) ℂ) (hT : T.IsUpperTriangular) (hM : M = U * T * Uᴴ)
    (μ : ℂ) :
    μ ∈ spectrum ℂ M ↔ ∃ i : Fin n, T i i = μ := by
  have hU_mul : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hT_eq : T = Uᴴ * M * U := by
    calc T = 1 * T * 1 := by simp
      _ = (Uᴴ * U) * T * (Uᴴ * U) := by rw [hU_mul]
      _ = Uᴴ * (U * T * Uᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * M * U := by rw [← hM]
  have hT' : (star U * M * U).IsUpperTriangular := by
    simpa [star_eq_conjTranspose, ← hT_eq] using hT
  have hprod := Matrix.charpoly_eq_prod_of_mem_unitaryGroup_isUpperTriangular hU hT'
  have heval : M.charpoly.eval μ = ∏ i : Fin n, (μ - T i i) := by
    rw [hprod, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [star_eq_conjTranspose, ← hT_eq]
  have hchar_det : M.charpoly.eval μ = 0 ↔ (M - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0 := by
    rw [Matrix.eval_charpoly]
    have hneg : Matrix.scalar (Fin n) μ - M = -(M - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hneg, Matrix.det_neg, Fintype.card_fin, mul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)), fun h ↦ Or.inr h⟩
  have hvec : (∃ v : Fin n → ℂ, v ≠ 0 ∧ (M - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ v = 0) ↔
      (∃ v : Fin n → ℂ, v ≠ 0 ∧ M *ᵥ v = μ • v) := by
    refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul, ← hvec,
    Matrix.exists_mulVec_eq_zero_iff, ← hchar_det, heval, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

/-- Spectral uniqueness criterion for the third-order Sylvester tensor equation:
`X ×₃ A + X ×₂ B + X ×₁ C = Y` admits a unique solution `X` for every right-hand side `Y` if
and only if `λ₁ + λ₂ + λ₃ ≠ 0` for all `λ₁ ∈ spectrum ℂ C`, `λ₂ ∈ spectrum ℂ B`, and
`λ₃ ∈ spectrum ℂ A`. -/
theorem sylvesterTensor_existsUnique_iff {n₁ n₂ n₃ : ℕ}
    (A : Matrix (Fin n₃) (Fin n₃) ℂ) (B : Matrix (Fin n₂) (Fin n₂) ℂ)
    (C : Matrix (Fin n₁) (Fin n₁) ℂ) :
    (∀ Y : Tensor3 n₁ n₂ n₃ ℂ, ∃! X : Tensor3 n₁ n₂ n₃ ℂ,
      mode3Prod X A + mode2Prod X B + mode1Prod X C = Y) ↔
      (∀ lam₁ ∈ spectrum ℂ C, ∀ lam₂ ∈ spectrum ℂ B, ∀ lam₃ ∈ spectrum ℂ A,
        lam₁ + lam₂ + lam₃ ≠ 0) := by
  constructor
  · intro huniq lam₁ hlam₁ lam₂ hlam₂ lam₃ hlam₃ hzero
    obtain ⟨u, hu, hCu⟩ := (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hlam₁)
    obtain ⟨v, hv, hBv⟩ := (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hlam₂)
    obtain ⟨w, hw, hAw⟩ := (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hlam₃)
    have hX_ne : outerProd3 u v w ≠ 0 := by
      have hi : ∃ i, u i ≠ 0 := by by_contra! h; exact hu (funext h)
      have hj : ∃ j, v j ≠ 0 := by by_contra! h; exact hv (funext h)
      have hk : ∃ k, w k ≠ 0 := by by_contra! h; exact hw (funext h)
      obtain ⟨i₀, hi₀⟩ := hi
      obtain ⟨j₀, hj₀⟩ := hj
      obtain ⟨k₀, hk₀⟩ := hk
      intro h0
      have h0' := congrFun (congrFun (congrFun h0 i₀) j₀) k₀
      simp only [outerProd3_apply, Pi.zero_apply, mul_eq_zero] at h0'
      rcases h0' with (h | h) | h <;> contradiction
    have hm1 : mode1Prod (outerProd3 u v w) C = lam₁ • outerProd3 u v w := by
      ext i j k
      have hCui := congr_fun hCu i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hCui
      simp only [mode1Prod_apply, outerProd3_apply, Pi.smul_apply, smul_eq_mul]
      calc ∑ r : Fin n₁, C i r * (u r * v j * w k)
          = (∑ r : Fin n₁, C i r * u r) * v j * w k := by
              rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ = (lam₁ * u i) * v j * w k := by rw [hCui]
        _ = lam₁ * (u i * v j * w k) := by ring
    have hm2 : mode2Prod (outerProd3 u v w) B = lam₂ • outerProd3 u v w := by
      ext i j k
      have hBvj := congr_fun hBv j
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hBvj
      simp only [mode2Prod_apply, outerProd3_apply, Pi.smul_apply, smul_eq_mul]
      calc ∑ r : Fin n₂, B j r * (u i * v r * w k)
          = u i * (∑ r : Fin n₂, B j r * v r) * w k := by
              rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ = u i * (lam₂ * v j) * w k := by rw [hBvj]
        _ = lam₂ * (u i * v j * w k) := by ring
    have hm3 : mode3Prod (outerProd3 u v w) A = lam₃ • outerProd3 u v w := by
      ext i j k
      have hAwk := congr_fun hAw k
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hAwk
      simp only [mode3Prod_apply, outerProd3_apply, Pi.smul_apply, smul_eq_mul]
      calc ∑ r : Fin n₃, A k r * (u i * v j * w r)
          = u i * v j * ∑ r : Fin n₃, A k r * w r := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ = u i * v j * (lam₃ * w k) := by rw [hAwk]
        _ = lam₃ * (u i * v j * w k) := by ring
    have hsolX : mode3Prod (outerProd3 u v w) A + mode2Prod (outerProd3 u v w) B +
        mode1Prod (outerProd3 u v w) C = 0 := by
      rw [hm3, hm2, hm1, ← add_smul, ← add_smul,
        show lam₃ + lam₂ + lam₁ = lam₁ + lam₂ + lam₃ by ring, hzero, zero_smul]
    have hsol0 : mode3Prod (0 : Tensor3 n₁ n₂ n₃ ℂ) A +
        mode2Prod (0 : Tensor3 n₁ n₂ n₃ ℂ) B +
        mode1Prod (0 : Tensor3 n₁ n₂ n₃ ℂ) C = 0 := by
      ext i j k; simp
    exact hX_ne ((huniq 0).unique hsolX hsol0)
  · intro hspec Y
    obtain ⟨U₁, hU₁, U₂, hU₂, U₃, hU₃, T₁, T₂, T₃, hT₁, hT₂, hT₃, hC, hB, hA, hsolve⟩ :=
      generalKroneckerSum3_solve_of_schur C B A
    have hsum : ∀ i j k, T₁ i i + T₂ j j + T₃ k k ≠ 0 := fun i j k ↦
      hspec (T₁ i i) ((mem_spectrum_iff_exists_diag_schur hU₁ hT₁ hC (T₁ i i)).mpr ⟨i, rfl⟩)
        (T₂ j j) ((mem_spectrum_iff_exists_diag_schur hU₂ hT₂ hB (T₂ j j)).mpr ⟨j, rfl⟩)
        (T₃ k k) ((mem_spectrum_iff_exists_diag_schur hU₃ hT₃ hA (T₃ k k)).mpr ⟨k, rfl⟩)
    obtain ⟨⟨X₀, hX₀, huniq⟩, _⟩ := hsolve hsum Y
    refine ⟨X₀, (kroneckerSum3_mulVec_vec3_iff_sylvesterTensor A B C X₀ Y).mp hX₀,
      fun X hX ↦ huniq X ((kroneckerSum3_mulVec_vec3_iff_sylvesterTensor A B C X Y).mpr hX)⟩

end GeneralSolver3

/-! ### 2. Two-Factor Schur Solver and Literal Recursion Counterexample -/

section GeneralSolver2

/-- Two-factor recursive sequence `K_j`:
* `K₀ = C ⊙ (U₁ᴴ * Y * U₂)`
* `K_{j+1} = C ⊙ (T̃₁ * K_j + K_j * T̃₂ᵀ)`
where `C i j = (T₁ i i + T₂ j j)⁻¹` and `T̃ᵢ = strictUpperPart Tᵢ`. -/
def generalMatrixK2 {n₁ n₂ : ℕ} {K : Type*} [CommRing K] [StarRing K] [Inv K]
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (T₁ : Matrix (Fin n₁) (Fin n₁) K) (T₂ : Matrix (Fin n₂) (Fin n₂) K)
    (Y : Matrix (Fin n₁) (Fin n₂) K) : ℕ → Matrix (Fin n₁) (Fin n₂) K
  | 0 => (Matrix.of fun i j ↦ (T₁ i i + T₂ j j)⁻¹) ⊙ (U₁ᴴ * Y * U₂)
  | j + 1 =>
      let prev := generalMatrixK2 U₁ U₂ T₁ T₂ Y j
      (Matrix.of fun i j ↦ (T₁ i i + T₂ j j)⁻¹) ⊙
        (strictUpperPart T₁ * prev + prev * (strictUpperPart T₂)ᵀ)

/-- Definitional expansion of `generalMatrixK2` at `0`. -/
@[simp]
theorem generalMatrixK2_zero {n₁ n₂ : ℕ} {K : Type*} [CommRing K] [StarRing K] [Inv K]
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (T₁ : Matrix (Fin n₁) (Fin n₁) K) (T₂ : Matrix (Fin n₂) (Fin n₂) K)
    (Y : Matrix (Fin n₁) (Fin n₂) K) :
    generalMatrixK2 U₁ U₂ T₁ T₂ Y 0 =
      (Matrix.of fun i j ↦ (T₁ i i + T₂ j j)⁻¹) ⊙ (U₁ᴴ * Y * U₂) := by
  rw [generalMatrixK2]

/-- Definitional expansion of `generalMatrixK2` at `j + 1`. -/
@[simp]
theorem generalMatrixK2_succ {n₁ n₂ : ℕ} {K : Type*} [CommRing K] [StarRing K] [Inv K]
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (T₁ : Matrix (Fin n₁) (Fin n₁) K) (T₂ : Matrix (Fin n₂) (Fin n₂) K)
    (Y : Matrix (Fin n₁) (Fin n₂) K) (j : ℕ) :
    generalMatrixK2 U₁ U₂ T₁ T₂ Y (j + 1) =
      (Matrix.of fun i j ↦ (T₁ i i + T₂ j j)⁻¹) ⊙
        (strictUpperPart T₁ * generalMatrixK2 U₁ U₂ T₁ T₂ Y j +
          generalMatrixK2 U₁ U₂ T₁ T₂ Y j * (strictUpperPart T₂)ᵀ) := by
  rw [generalMatrixK2]

/-- Two-factor Schur matrix solver:
`X = U₁ * (∑ j ∈ Finset.range m, (-1)^j • K_j) * U₂ᴴ` (pass `U₂.map star` for `K = ℂ` and `U₂`
directly when `U₂` has real entries). -/
def generalMatrixSolver2 {n₁ n₂ : ℕ} {K : Type*} [CommRing K] [StarRing K] [Inv K]
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (T₁ : Matrix (Fin n₁) (Fin n₁) K) (T₂ : Matrix (Fin n₂) (Fin n₂) K)
    (m : ℕ) (Y : Matrix (Fin n₁) (Fin n₂) K) : Matrix (Fin n₁) (Fin n₂) K :=
  U₁ * (∑ j ∈ Finset.range m, (-1 : K) ^ j • generalMatrixK2 U₁ U₂ T₁ T₂ Y j) * U₂ᴴ

/-- Definitional expansion of `generalMatrixSolver2`. -/
theorem generalMatrixSolver2_def {n₁ n₂ : ℕ} {K : Type*} [CommRing K] [StarRing K] [Inv K]
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (T₁ : Matrix (Fin n₁) (Fin n₁) K) (T₂ : Matrix (Fin n₂) (Fin n₂) K)
    (m : ℕ) (Y : Matrix (Fin n₁) (Fin n₂) K) :
    generalMatrixSolver2 U₁ U₂ T₁ T₂ m Y =
      U₁ * (∑ j ∈ Finset.range m, (-1 : K) ^ j • generalMatrixK2 U₁ U₂ T₁ T₂ Y j) * U₂ᴴ := by
  rfl

private lemma generalMatrixK2_eq_tensor3ToMat {n₁ n₂ : ℕ} {K : Type*} [CommRing K] [StarRing K]
    [Inv K] (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (T₁ : Matrix (Fin n₁) (Fin n₁) K) (T₂ : Matrix (Fin n₂) (Fin n₂) K)
    (Y : Matrix (Fin n₁) (Fin n₂) K) (j : ℕ) :
    generalMatrixK2 U₁ (U₂.map star) T₁ T₂ Y j =
      tensor3ToMat (generalTensorK U₁ U₂ (1 : Matrix (Fin 1) (Fin 1) K)
        T₁ T₂ (0 : Matrix (Fin 1) (Fin 1) K) (matToTensor3 Y) j) := by
  induction j with
  | zero =>
    have h1 : mode1Prod (matToTensor3 Y) U₁ᴴ = matToTensor3 (U₁ᴴ * Y) := by
      ext a b c; fin_cases c; simp only [mode1Prod_apply, matToTensor3_apply, Matrix.mul_apply]
    have h2 : mode2Prod (matToTensor3 (U₁ᴴ * Y)) U₂ᴴ =
        matToTensor3 (U₁ᴴ * Y * U₂.map star) := by
      ext a b c; fin_cases c
      simp only [mode2Prod_apply, matToTensor3_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.map_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    rw [generalMatrixK2_zero, generalTensorK_zero, h1, h2, Matrix.conjTranspose_one, mode3Prod_one]
    ext a b
    simp [Matrix.hadamard_apply]
  | succ j ih =>
    have hT0 : strictUpperPart (0 : Matrix (Fin 1) (Fin 1) K) = 0 := by ext a b; simp
    have hmode3 : mode3Prod (generalTensorK U₁ U₂ (1 : Matrix (Fin 1) (Fin 1) K)
        T₁ T₂ (0 : Matrix (Fin 1) (Fin 1) K) (matToTensor3 Y) j)
        (0 : Matrix (Fin 1) (Fin 1) K) = 0 := by
      ext a b c; simp
    have hmat : generalTensorK U₁ U₂ (1 : Matrix (Fin 1) (Fin 1) K)
        T₁ T₂ (0 : Matrix (Fin 1) (Fin 1) K) (matToTensor3 Y) j =
        matToTensor3 (generalMatrixK2 U₁ (U₂.map star) T₁ T₂ Y j) := by
      rw [ih, matToTensor3_tensor3ToMat]
    rw [generalTensorK_succ, hT0, hmode3, add_zero, hmat, generalMatrixK2_succ]
    ext a b
    simp [Matrix.hadamard_apply, Matrix.mul_apply, mul_comm]

/-- Finite-step vanishing of the two-factor recursion: `generalMatrixK2 U₁ U₂ T₁ T₂ Y j = 0`
whenever `n₁ * n₂ ≤ j`. -/
theorem generalMatrixK2_eq_zero_of_le {n₁ n₂ : ℕ} {K : Type*} [Field K] [StarRing K]
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    {T₁ : Matrix (Fin n₁) (Fin n₁) K} {T₂ : Matrix (Fin n₂) (Fin n₂) K}
    (hT₁ : T₁.IsUpperTriangular) (hT₂ : T₂.IsUpperTriangular)
    (hsum : ∀ i j, T₁ i i + T₂ j j ≠ 0)
    (Y : Matrix (Fin n₁) (Fin n₂) K) {j : ℕ} (hj : n₁ * n₂ ≤ j) :
    generalMatrixK2 U₁ U₂ T₁ T₂ Y j = 0 := by
  let V₂ := U₂.map star
  have hV₂ : V₂.map star = U₂ := by ext a b; simp [V₂]
  have h0T : (0 : Matrix (Fin 1) (Fin 1) K).IsUpperTriangular := by intro a b _; rfl
  have hsum3 : ∀ i a (k : Fin 1), T₁ i i + T₂ a a + (0 : Matrix (Fin 1) (Fin 1) K) k k ≠ 0 :=
    fun i a _ ↦ by simpa using hsum i a
  have hten := generalTensorK_eq_zero_of_le U₁ V₂ (1 : Matrix (Fin 1) (Fin 1) K)
    hT₁ hT₂ h0T hsum3 (matToTensor3 Y) (j := j) (by simpa using hj)
  have hmat := generalMatrixK2_eq_tensor3ToMat U₁ V₂ T₁ T₂ Y j
  rw [hV₂, hten] at hmat
  rw [hmat]
  ext a b; simp

private lemma generalMatrixSolver2_eq_tensor3ToMat {n₁ n₂ : ℕ} {K : Type*} [CommRing K]
    [StarRing K] [Inv K]
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (T₁ : Matrix (Fin n₁) (Fin n₁) K) (T₂ : Matrix (Fin n₂) (Fin n₂) K)
    (m : ℕ) (Y : Matrix (Fin n₁) (Fin n₂) K) :
    tensor3ToMat (generalTensorSolver3 U₁ U₂ (1 : Matrix (Fin 1) (Fin 1) K)
        T₁ T₂ (0 : Matrix (Fin 1) (Fin 1) K) m (matToTensor3 Y)) =
      generalMatrixSolver2 U₁ (U₂.map star) T₁ T₂ m Y := by
  let S := ∑ j ∈ Finset.range m, (-1 : K) ^ j • generalMatrixK2 U₁ (U₂.map star) T₁ T₂ Y j
  have hS : (∑ j ∈ Finset.range m, (-1 : K) ^ j •
      generalTensorK U₁ U₂ (1 : Matrix (Fin 1) (Fin 1) K)
        T₁ T₂ (0 : Matrix (Fin 1) (Fin 1) K) (matToTensor3 Y) j) = matToTensor3 S := by
    ext i j k; fin_cases k
    simp [S, generalMatrixK2_eq_tensor3ToMat, Matrix.sum_apply, Finset.sum_apply]
  rw [generalTensorSolver3_def, hS, mode3Prod_one]
  have hm1 : mode1Prod (matToTensor3 S) U₁ = matToTensor3 (U₁ * S) := by
    ext i j k; fin_cases k
    simp only [mode1Prod_apply, matToTensor3_apply, Matrix.mul_apply]
  rw [hm1, tensor3ToMat_mode2Prod, generalMatrixSolver2_def]
  have hU2T : U₂ᵀ = (U₂.map star)ᴴ := by ext i j; simp
  rw [hU2T, Matrix.mul_assoc]

private lemma kroneckerSum3_zero_eq_kroneckerSum {n₁ n₂ : ℕ} {R : Type*} [CommSemiring R]
    (A₂ : Matrix (Fin n₂) (Fin n₂) R) (A₁ : Matrix (Fin n₁) (Fin n₁) R)
    (X Y : Matrix (Fin n₁) (Fin n₂) R) :
    kroneckerSum3 (0 : Matrix (Fin 1) (Fin 1) R) A₂ A₁ *ᵥ vec3 (matToTensor3 X) =
      vec3 (matToTensor3 Y) ↔ kroneckerSum A₂ A₁ *ᵥ X.vec = Y.vec := by
  rw [kroneckerSum3_mulVec_vec3_iff_sylvesterTensor, kroneckerSum_mulVec_vec_iff_sylvester]
  have hm3 : mode3Prod (matToTensor3 X) (0 : Matrix (Fin 1) (Fin 1) R) = 0 := by ext i j k; simp
  rw [hm3, zero_add]
  have hm2 : tensor3ToMat (mode2Prod (matToTensor3 X) A₂) = X * A₂ᵀ := tensor3ToMat_mode2Prod X A₂
  have hm1 : tensor3ToMat (mode1Prod (matToTensor3 X) A₁) = A₁ * X := tensor3ToMat_mode1Prod X A₁
  constructor
  · intro h
    have h' : tensor3ToMat (mode2Prod (matToTensor3 X) A₂ + mode1Prod (matToTensor3 X) A₁) =
        tensor3ToMat (matToTensor3 Y) := congrArg tensor3ToMat h
    have hadd : tensor3ToMat (mode2Prod (matToTensor3 X) A₂ + mode1Prod (matToTensor3 X) A₁) =
        tensor3ToMat (mode2Prod (matToTensor3 X) A₂) +
          tensor3ToMat (mode1Prod (matToTensor3 X) A₁) := by
      ext i j; simp
    rw [hadd, hm2, hm1, tensor3ToMat_matToTensor3] at h'
    simpa [add_comm] using h'
  · intro h
    ext i j k; fin_cases k
    have h' := congrFun (congrFun h i) j
    have hm2' : mode2Prod (matToTensor3 X) A₂ i j 0 = (X * A₂ᵀ) i j := by
      simpa [tensor3ToMat_apply] using congrFun (congrFun hm2 i) j
    have hm1' : mode1Prod (matToTensor3 X) A₁ i j 0 = (A₁ * X) i j := by
      simpa [tensor3ToMat_apply] using congrFun (congrFun hm1 i) j
    have hsum : (mode2Prod (matToTensor3 X) A₂ + mode1Prod (matToTensor3 X) A₁) i j 0 =
        (X * A₂ᵀ + A₁ * X) i j := by
      change mode2Prod (matToTensor3 X) A₂ i j 0 + mode1Prod (matToTensor3 X) A₁ i j 0 = _
      rw [hm2', hm1']
      rfl
    simpa [hsum] using h'

/-- Two-factor general Kronecker-sum solver equivalence (exact conjugate and transposed recursion):
given unitary Schur decompositions `A₁ = U₁ * T₁ * U₁ᴴ`, `A₂ = U₂ * T₂ * U₂ᴴ` with `T₁, T₂`
upper-triangular and `T₁ i i + T₂ j j ≠ 0`, the system `(A₂ ⊕ A₁) *ᵥ X.vec = Y.vec` holds iff
`X = generalMatrixSolver2 U₁ (U₂.map star) T₁ T₂ (n₁ * n₂) Y`. -/
theorem generalKroneckerSum2_solve_iff {n₁ n₂ : ℕ} {K : Type*} [Field K] [StarRing K]
    (A₁ : Matrix (Fin n₁) (Fin n₁) K) (A₂ : Matrix (Fin n₂) (Fin n₂) K)
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (T₁ : Matrix (Fin n₁) (Fin n₁) K) (T₂ : Matrix (Fin n₂) (Fin n₂) K)
    (hU₁ : U₁ ∈ unitaryGroup (Fin n₁) K) (hU₂ : U₂ ∈ unitaryGroup (Fin n₂) K)
    (hT₁ : T₁.IsUpperTriangular) (hT₂ : T₂.IsUpperTriangular)
    (hA₁ : A₁ = U₁ * T₁ * U₁ᴴ) (hA₂ : A₂ = U₂ * T₂ * U₂ᴴ)
    (hsum : ∀ i j, T₁ i i + T₂ j j ≠ 0)
    (X Y : Matrix (Fin n₁) (Fin n₂) K) :
    kroneckerSum A₂ A₁ *ᵥ X.vec = Y.vec ↔
      X = generalMatrixSolver2 U₁ (U₂.map star) T₁ T₂ (n₁ * n₂) Y := by
  have h1U : (1 : Matrix (Fin 1) (Fin 1) K) ∈ unitaryGroup (Fin 1) K := by
    rw [Matrix.mem_unitaryGroup_iff]; simp
  have h0T : (0 : Matrix (Fin 1) (Fin 1) K).IsUpperTriangular := by intro i j _; rfl
  have hA0 : (0 : Matrix (Fin 1) (Fin 1) K) =
      1 * (0 : Matrix (Fin 1) (Fin 1) K) * (1 : Matrix (Fin 1) (Fin 1) K)ᴴ := by simp
  have hsum3 : ∀ i j (k : Fin 1), T₁ i i + T₂ j j + (0 : Matrix (Fin 1) (Fin 1) K) k k ≠ 0 :=
    fun i j _ ↦ by simpa using hsum i j
  rw [← kroneckerSum3_zero_eq_kroneckerSum A₂ A₁ X Y,
    generalKroneckerSum3_solve_iff A₁ A₂ 0 U₁ U₂ 1 T₁ T₂ 0 hU₁ hU₂ h1U hT₁ hT₂ h0T
      hA₁ hA₂ hA0 hsum3 (matToTensor3 X) (matToTensor3 Y)]
  rw [show n₁ * n₂ * 1 = n₁ * n₂ by ring]
  constructor
  · intro h
    have h' := congrArg tensor3ToMat h
    simpa [generalMatrixSolver2_eq_tensor3ToMat] using h'
  · intro h
    have h' : matToTensor3 X = matToTensor3 (tensor3ToMat
        (generalTensorSolver3 U₁ U₂ 1 T₁ T₂ 0 (n₁ * n₂) (matToTensor3 Y))) := by
      simpa [generalMatrixSolver2_eq_tensor3ToMat] using congrArg matToTensor3 h
    simpa [matToTensor3_tensor3ToMat] using h'

/-- Real specialization of `generalKroneckerSum2_solve_iff`: when `TrivialStar K` holds,
`U₂.map star = U₂` and `U₂ᴴ = U₂ᵀ`, giving
`X = U₁ * (∑ j < n₁ * n₂, (-1)^j • K_j) * U₂ᴴ` with `K_{j+1} = C ⊙ (T̃₁ K_j + K_j T̃₂ᵀ)`. -/
theorem generalKroneckerSum2_solve_real_iff {n₁ n₂ : ℕ} {K : Type*} [Field K] [StarRing K]
    [TrivialStar K]
    (A₁ : Matrix (Fin n₁) (Fin n₁) K) (A₂ : Matrix (Fin n₂) (Fin n₂) K)
    (U₁ : Matrix (Fin n₁) (Fin n₁) K) (U₂ : Matrix (Fin n₂) (Fin n₂) K)
    (T₁ : Matrix (Fin n₁) (Fin n₁) K) (T₂ : Matrix (Fin n₂) (Fin n₂) K)
    (hU₁ : U₁ ∈ unitaryGroup (Fin n₁) K) (hU₂ : U₂ ∈ unitaryGroup (Fin n₂) K)
    (hT₁ : T₁.IsUpperTriangular) (hT₂ : T₂.IsUpperTriangular)
    (hA₁ : A₁ = U₁ * T₁ * U₁ᴴ) (hA₂ : A₂ = U₂ * T₂ * U₂ᴴ)
    (hsum : ∀ i j, T₁ i i + T₂ j j ≠ 0)
    (X Y : Matrix (Fin n₁) (Fin n₂) K) :
    kroneckerSum A₂ A₁ *ᵥ X.vec = Y.vec ↔
      X = generalMatrixSolver2 U₁ U₂ T₁ T₂ (n₁ * n₂) Y := by
  have hst : U₂.map star = U₂ := by ext i j; simp
  simpa [hst] using
    generalKroneckerSum2_solve_iff A₁ A₂ U₁ U₂ T₁ T₂ hU₁ hU₂ hT₁ hT₂ hA₁ hA₂ hsum X Y

/-- Unconditional complex Schur existence and uniqueness form of the two-factor Kronecker-sum
solver for arbitrary matrices `A₁, A₂ : Matrix (Fin nᵢ) (Fin nᵢ) ℂ`. -/
theorem generalKroneckerSum2_solve_of_schur {n₁ n₂ : ℕ}
    (A₁ : Matrix (Fin n₁) (Fin n₁) ℂ) (A₂ : Matrix (Fin n₂) (Fin n₂) ℂ) :
    ∃ U₁ ∈ unitaryGroup (Fin n₁) ℂ, ∃ U₂ ∈ unitaryGroup (Fin n₂) ℂ,
    ∃ T₁ : Matrix (Fin n₁) (Fin n₁) ℂ, ∃ T₂ : Matrix (Fin n₂) (Fin n₂) ℂ,
      T₁.IsUpperTriangular ∧ T₂.IsUpperTriangular ∧
      A₁ = U₁ * T₁ * U₁ᴴ ∧ A₂ = U₂ * T₂ * U₂ᴴ ∧
      ((∀ i j, T₁ i i + T₂ j j ≠ 0) →
        ∀ Y : Matrix (Fin n₁) (Fin n₂) ℂ,
          (∃! X : Matrix (Fin n₁) (Fin n₂) ℂ, kroneckerSum A₂ A₁ *ᵥ X.vec = Y.vec) ∧
            kroneckerSum A₂ A₁ *ᵥ
              (generalMatrixSolver2 U₁ (U₂.map star) T₁ T₂ (n₁ * n₂) Y).vec = Y.vec) := by
  obtain ⟨U₁, hU₁, hT₁⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A₁
  obtain ⟨U₂, hU₂, hT₂⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A₂
  let T₁ := star U₁ * A₁ * U₁
  let T₂ := star U₂ * A₂ * U₂
  have hA₁ : A₁ = U₁ * T₁ * U₁ᴴ := by
    have hu : U₁ * U₁ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU₁
    simp only [T₁, star_eq_conjTranspose, Matrix.mul_assoc, hu, Matrix.mul_one]
    rw [← Matrix.mul_assoc U₁, hu, Matrix.one_mul]
  have hA₂ : A₂ = U₂ * T₂ * U₂ᴴ := by
    have hu : U₂ * U₂ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU₂
    simp only [T₂, star_eq_conjTranspose, Matrix.mul_assoc, hu, Matrix.mul_one]
    rw [← Matrix.mul_assoc U₂, hu, Matrix.one_mul]
  refine ⟨U₁, hU₁, U₂, hU₂, T₁, T₂, hT₁, hT₂, hA₁, hA₂, ?_⟩
  intro hsum Y
  have hsol : kroneckerSum A₂ A₁ *ᵥ
      (generalMatrixSolver2 U₁ (U₂.map star) T₁ T₂ (n₁ * n₂) Y).vec = Y.vec :=
    (generalKroneckerSum2_solve_iff A₁ A₂ U₁ U₂ T₁ T₂
      hU₁ hU₂ hT₁ hT₂ hA₁ hA₂ hsum _ Y).mpr rfl
  refine ⟨⟨generalMatrixSolver2 U₁ (U₂.map star) T₁ T₂ (n₁ * n₂) Y, hsol, fun X hX ↦ ?_⟩, hsol⟩
  exact (generalKroneckerSum2_solve_iff A₁ A₂ U₁ U₂ T₁ T₂
    hU₁ hU₂ hT₁ hT₂ hA₁ hA₂ hsum X Y).mp hX

/-- Spectral uniqueness criterion for the two-factor Sylvester equation:
`X * Aᵀ + B * X = Y` admits a unique solution `X` for every right-hand side `Y` if and only if
`λ₁ + λ₂ ≠ 0` for all `λ₁ ∈ spectrum ℂ B` and `λ₂ ∈ spectrum ℂ A`. -/
theorem sylvester_existsUnique_iff {m n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ) :
    (∀ Y : Matrix (Fin m) (Fin n) ℂ, ∃! X : Matrix (Fin m) (Fin n) ℂ,
      X * Aᵀ + B * X = Y) ↔
      (∀ lam₁ ∈ spectrum ℂ B, ∀ lam₂ ∈ spectrum ℂ A, lam₁ + lam₂ ≠ 0) := by
  constructor
  · intro huniq lam₁ hlam₁ lam₂ hlam₂ hzero
    obtain ⟨u, hu, hBu⟩ := (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hlam₁)
    obtain ⟨v, hv, hAv⟩ := (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hlam₂)
    let X : Matrix (Fin m) (Fin n) ℂ := Matrix.vecMulVec u v
    have hX_ne : X ≠ 0 := by
      have hi : ∃ i, u i ≠ 0 := by by_contra! h; exact hu (funext h)
      have hj : ∃ j, v j ≠ 0 := by by_contra! h; exact hv (funext h)
      obtain ⟨i₀, hi₀⟩ := hi
      obtain ⟨j₀, hj₀⟩ := hj
      intro h0
      have h0' := congrFun (congrFun h0 i₀) j₀
      simp only [X, Matrix.vecMulVec_apply, Matrix.zero_apply, mul_eq_zero] at h0'
      rcases h0' with h | h <;> contradiction
    have hXA : X * Aᵀ = lam₂ • X := by
      ext i j
      have hAvj := congr_fun hAv j
      simp only [X, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
        Matrix.smul_apply, smul_eq_mul]
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hAvj
      calc ∑ k : Fin n, u i * v k * A j k
          = u i * ∑ k : Fin n, A j k * v k := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = u i * (lam₂ * v j) := by rw [hAvj]
        _ = lam₂ * (u i * v j) := by ring
    have hBX : B * X = lam₁ • X := by
      ext i j
      have hBui := congr_fun hBu i
      simp only [X, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hBui
      calc ∑ k : Fin m, B i k * (u k * v j)
          = (∑ k : Fin m, B i k * u k) * v j := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (lam₁ * u i) * v j := by rw [hBui]
        _ = lam₁ * (u i * v j) := by ring
    have hsolX : X * Aᵀ + B * X = 0 := by
      rw [hXA, hBX, ← add_smul, show lam₂ + lam₁ = lam₁ + lam₂ by ring, hzero, zero_smul]
    have hsol0 : (0 : Matrix (Fin m) (Fin n) ℂ) * Aᵀ +
        B * (0 : Matrix (Fin m) (Fin n) ℂ) = 0 := by simp
    exact hX_ne ((huniq 0).unique hsolX hsol0)
  · intro hspec Y
    obtain ⟨U₁, hU₁, U₂, hU₂, T₁, T₂, hT₁, hT₂, hB, hA, hsolve⟩ :=
      generalKroneckerSum2_solve_of_schur B A
    have hsum : ∀ i j, T₁ i i + T₂ j j ≠ 0 := fun i j ↦
      hspec (T₁ i i) ((mem_spectrum_iff_exists_diag_schur hU₁ hT₁ hB (T₁ i i)).mpr ⟨i, rfl⟩)
        (T₂ j j) ((mem_spectrum_iff_exists_diag_schur hU₂ hT₂ hA (T₂ j j)).mpr ⟨j, rfl⟩)
    obtain ⟨⟨X₀, hX₀, huniq⟩, _⟩ := hsolve hsum Y
    refine ⟨X₀, (kroneckerSum_mulVec_vec_iff_sylvester A B X₀ Y).mp hX₀,
      fun X hX ↦ huniq X ((kroneckerSum_mulVec_vec_iff_sylvester A B X Y).mpr hX)⟩

/-- Unrepaired `K_j` recursion using `K_j * T̃₁ᵀ` instead of `K_j * T̃₂ᵀ` in the second term. -/
def literalCo2K {n : ℕ} {K : Type*} [CommRing K] [StarRing K] [Inv K]
    (U₁ U₂ : Matrix (Fin n) (Fin n) K) (T₁ T₂ : Matrix (Fin n) (Fin n) K)
    (Y : Matrix (Fin n) (Fin n) K) : ℕ → Matrix (Fin n) (Fin n) K
  | 0 => (Matrix.of fun i j ↦ (T₁ i i + T₂ j j)⁻¹) ⊙ (U₁ᴴ * Y * U₂)
  | j + 1 =>
      let prev := literalCo2K U₁ U₂ T₁ T₂ Y j
      (Matrix.of fun i j ↦ (T₁ i i + T₂ j j)⁻¹) ⊙
        (strictUpperPart T₁ * prev + prev * (strictUpperPart T₁)ᵀ)

/-- Counterexample showing that the literal recursion `K_{j+1} = C ⊙ (T̃₁ K_j + K_j T̃₁ᵀ)` fails on
a genuine real non-normal upper-triangular `2 × 2` system (`T₁ = 1`, `T₂` upper-triangular Jordan
block with eigenvalue `1`, `U₁ = U₂ = 1`), whereas `generalMatrixSolver2` yields the exact
solution. -/
theorem corollary2_literal_counterexample :
    let U₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let U₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let T₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let T₂ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
    let Y : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let Xexact := generalMatrixSolver2 U₁ U₂ T₁ T₂ 4 Y
    let Xlit := U₁ * (∑ j ∈ Finset.range 4, (-1 : ℝ) ^ j • literalCo2K U₁ U₂ T₁ T₂ Y j) * U₂ᴴ
    U₁ ∈ unitaryGroup (Fin 2) ℝ ∧ U₂ ∈ unitaryGroup (Fin 2) ℝ ∧
      T₁.IsUpperTriangular ∧ T₂.IsUpperTriangular ∧
      (∀ i j, T₁ i i + T₂ j j ≠ 0) ∧
      kroneckerSum T₂ T₁ *ᵥ Xexact.vec = Y.vec ∧
      kroneckerSum T₂ T₁ *ᵥ Xlit.vec ≠ Y.vec := by
  dsimp only
  let T₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let T₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hU : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ unitaryGroup (Fin 2) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff]; simp
  have hT₁ : T₁.IsUpperTriangular := by
    intro i j hji; fin_cases i <;> fin_cases j <;> simp [T₁] at hji ⊢
  have hT₂ : T₂.IsUpperTriangular := by
    intro i j hji; fin_cases i <;> fin_cases j <;> simp [T₂] at hji ⊢
  have hsum : ∀ i j : Fin 2, T₁ i i + T₂ j j ≠ 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [T₁, T₂]
  have hexact := (generalKroneckerSum2_solve_real_iff T₁ T₂ 1 1 T₁ T₂ hU hU hT₁ hT₂
    (by simp) (by simp) hsum (generalMatrixSolver2 1 1 T₁ T₂ 4 Y) Y).mpr rfl
  refine ⟨hU, hU, hT₁, hT₂, hsum, hexact, ?_⟩
  intro hbad
  rw [kroneckerSum_mulVec_vec_iff_sylvester] at hbad
  have hcoord := congrFun (congrFun hbad 0) 0
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_mul,
    Matrix.conjTranspose_one, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    literalCo2K, strictUpperPart_apply, Matrix.hadamard_apply, Matrix.of_apply,
    Matrix.one_apply, Fin.sum_univ_two, Fin.isValue] at hcoord
  norm_num at hcoord

end GeneralSolver2

end Papers.arxiv_2410_04026
