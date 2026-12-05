module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Bressan, Alen Kushova, Gabriele
   Loli, Monica Montardini, Giancarlo Sangalli, Mattia Tani, "Factorizations and fast
   diagonalization for the heat equation", arXiv:2403.07875, https://arxiv.org/abs/2403.07875.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Basic.Real.Basic

/-!
# Kronecker Factorizations and Fast Diagonalization

This module formalizes the space-time Kronecker matrix structure, generalized eigendecomposition
factorizations, diagonalization-in-time (DT) and generic Kronecker factorizations, spectral
condition number bounds for $M$-orthonormal eigenvector matrices, and multi-dimensional fast
diagonalization (FD) for Kronecker sums. All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2403_07875

open scoped Kronecker Matrix

/-! ### Space-time Kronecker operator -/

/-- The discrete space-time Kronecker matrix `A_t ⊗ₖ M_s + M_t ⊗ₖ A_s`. -/
def spaceTimeMatrix {R n_t n_s : Type*} [CommSemiring R]
    (A_t M_t : Matrix n_t n_t R) (A_s M_s : Matrix n_s n_s R) :
    Matrix (n_t × n_s) (n_t × n_s) R :=
  A_t ⊗ₖ M_s + M_t ⊗ₖ A_s

/-- Definitional unfolding of `spaceTimeMatrix`. -/
theorem spaceTimeMatrix_def {R n_t n_s : Type*} [CommSemiring R]
    (A_t M_t : Matrix n_t n_t R) (A_s M_s : Matrix n_s n_s R) :
    spaceTimeMatrix A_t M_t A_s M_s = A_t ⊗ₖ M_s + M_t ⊗ₖ A_s :=
  rfl

/-- Entrywise formula for `spaceTimeMatrix`. -/
@[simp]
theorem spaceTimeMatrix_apply {R n_t n_s : Type*} [CommSemiring R]
    (A_t M_t : Matrix n_t n_t R) (A_s M_s : Matrix n_s n_s R)
    (i : n_t × n_s) (j : n_t × n_s) :
    spaceTimeMatrix A_t M_t A_s M_s i j =
      A_t i.1 j.1 * M_s i.2 j.2 + M_t i.1 j.1 * A_s i.2 j.2 :=
  rfl

/-! ### Generalized eigendecomposition factorizations -/

/-- Simultaneous factorization of a matrix pencil `(A, M)` from a generalized
eigendecomposition `A * U = M * U * diagonal d` with invertible `U` and `M`. -/
theorem genEig_factorization {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {A M U : Matrix n n R} {d : n → R}
    (hAU : A * U = M * U * Matrix.diagonal d) (hU : IsUnit U) (hM : IsUnit M) :
    let U_tilde := (M * U)⁻¹
    IsUnit U_tilde ∧
      U_tilde * A * U = Matrix.diagonal d ∧
      U_tilde * M * U = 1 ∧
      A = U_tilde⁻¹ * Matrix.diagonal d * U⁻¹ ∧
      M = U_tilde⁻¹ * 1 * U⁻¹ := by
  intro U_tilde
  have hMU : IsUnit (M * U) := hM.mul hU
  have hMU_det : IsUnit (M * U).det := (Matrix.isUnit_iff_isUnit_det _).mp hMU
  have hU_det : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have hUt_inv : U_tilde⁻¹ = M * U := Matrix.nonsing_inv_nonsing_inv _ hMU_det
  have hUt_mul : U_tilde * (M * U) = 1 := Matrix.nonsing_inv_mul _ hMU_det
  refine ⟨(Matrix.isUnit_nonsing_inv_iff).mpr hMU, ?_, ?_, ?_, ?_⟩
  · calc
      U_tilde * A * U = U_tilde * (A * U) := by rw [Matrix.mul_assoc]
      _ = U_tilde * (M * U * Matrix.diagonal d) := by rw [hAU]
      _ = U_tilde * (M * U) * Matrix.diagonal d := by rw [← Matrix.mul_assoc]
      _ = Matrix.diagonal d := by rw [hUt_mul, Matrix.one_mul]
  · calc
      U_tilde * M * U = U_tilde * (M * U) := by rw [Matrix.mul_assoc]
      _ = 1 := hUt_mul
  · calc
      A = A * (U * U⁻¹) := by rw [Matrix.mul_nonsing_inv _ hU_det, Matrix.mul_one]
      _ = A * U * U⁻¹ := by rw [← Matrix.mul_assoc]
      _ = M * U * Matrix.diagonal d * U⁻¹ := by rw [hAU]
      _ = U_tilde⁻¹ * Matrix.diagonal d * U⁻¹ := by rw [hUt_inv]
  · calc
      M = M * (U * U⁻¹) := by rw [Matrix.mul_nonsing_inv _ hU_det, Matrix.mul_one]
      _ = M * U * 1 * U⁻¹ := by rw [← Matrix.mul_assoc, Matrix.mul_one]
      _ = U_tilde⁻¹ * 1 * U⁻¹ := by rw [hUt_inv]

/-! ### Kronecker inverse and diagonalization-in-time factorization -/

/-- The Kronecker product of two invertible square matrices over a commutative ring
is invertible. -/
theorem isUnit_kronecker {R m n : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m R} {B : Matrix n n R}
    (hA : IsUnit A) (hB : IsUnit B) : IsUnit (A ⊗ₖ B) := by
  have hAd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hBd : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp hB
  rw [isUnit_iff_exists_inv]
  refine ⟨A⁻¹ ⊗ₖ B⁻¹, ?_⟩
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv _ hAd,
    Matrix.mul_nonsing_inv _ hBd, Matrix.one_kronecker_one]

/-- Generic space-time Kronecker factorization using a spatial diagonalization and a
general transformation in time. -/
theorem generic_kronecker_factorization {R n_t n_s : Type*} [CommRing R]
    [Fintype n_t] [DecidableEq n_t] [Fintype n_s] [DecidableEq n_s]
    {A_t M_t U_t U_tilde_t : Matrix n_t n_t R}
    {A_s M_s U_s U_tilde_s : Matrix n_s n_s R} {Λ_s : n_s → R}
    (hAs : U_tilde_s * A_s * U_s = Matrix.diagonal Λ_s)
    (hMs : U_tilde_s * M_s * U_s = 1)
    (hUt : IsUnit U_t) (hUt_tilde : IsUnit U_tilde_t)
    (hUs : IsUnit U_s) (hUs_tilde : IsUnit U_tilde_s) :
    let T := (U_tilde_t * A_t * U_t) ⊗ₖ 1 +
      (U_tilde_t * M_t * U_t) ⊗ₖ Matrix.diagonal Λ_s
    spaceTimeMatrix A_t M_t A_s M_s =
      (U_tilde_t ⊗ₖ U_tilde_s)⁻¹ * T * (U_t ⊗ₖ U_s)⁻¹ := by
  intro T
  have hL : IsUnit (U_tilde_t ⊗ₖ U_tilde_s).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_kronecker hUt_tilde hUs_tilde)
  have hR : IsUnit (U_t ⊗ₖ U_s).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_kronecker hUt hUs)
  have hT : (U_tilde_t ⊗ₖ U_tilde_s) * spaceTimeMatrix A_t M_t A_s M_s * (U_t ⊗ₖ U_s) = T := by
    rw [spaceTimeMatrix_def, Matrix.mul_add, Matrix.add_mul]
    simp only [← Matrix.mul_kronecker_mul, hMs, hAs, T]
  calc
    spaceTimeMatrix A_t M_t A_s M_s
      = (U_tilde_t ⊗ₖ U_tilde_s)⁻¹ *
          ((U_tilde_t ⊗ₖ U_tilde_s) * spaceTimeMatrix A_t M_t A_s M_s) *
          ((U_t ⊗ₖ U_s) * (U_t ⊗ₖ U_s)⁻¹) := by
          rw [Matrix.nonsing_inv_mul_cancel_left _ _ hL,
            Matrix.mul_nonsing_inv _ hR, Matrix.mul_one]
    _ = (U_tilde_t ⊗ₖ U_tilde_s)⁻¹ * T * (U_t ⊗ₖ U_s)⁻¹ := by
          simp only [Matrix.mul_assoc, ← hT]

/-- Diagonalization-in-time (DT) factorization of the space-time Kronecker matrix from
generalized eigendecompositions in both time and space. -/
theorem dt_kronecker_factorization {R n_t n_s : Type*} [CommRing R]
    [Fintype n_t] [DecidableEq n_t] [Fintype n_s] [DecidableEq n_s]
    {A_t M_t U_t : Matrix n_t n_t R} {Λ_t : n_t → R}
    {A_s M_s U_s : Matrix n_s n_s R} {Λ_s : n_s → R}
    (hAt : A_t * U_t = M_t * U_t * Matrix.diagonal Λ_t)
    (hUt : IsUnit U_t) (hMt : IsUnit M_t)
    (hAs : A_s * U_s = M_s * U_s * Matrix.diagonal Λ_s)
    (hUs : IsUnit U_s) (hMs : IsUnit M_s) :
    let U_tilde_t := (M_t * U_t)⁻¹
    let U_tilde_s := (M_s * U_s)⁻¹
    spaceTimeMatrix A_t M_t A_s M_s =
      (U_tilde_t ⊗ₖ U_tilde_s)⁻¹ *
        (Matrix.diagonal Λ_t ⊗ₖ 1 + 1 ⊗ₖ Matrix.diagonal Λ_s) *
        (U_t ⊗ₖ U_s)⁻¹ := by
  intro U_tilde_t U_tilde_s
  obtain ⟨hUt_tilde, hAt_diag, hMt_one, -, -⟩ := genEig_factorization hAt hUt hMt
  obtain ⟨hUs_tilde, hAs_diag, hMs_one, -, -⟩ := genEig_factorization hAs hUs hMs
  have hgen := generic_kronecker_factorization (A_t := A_t) (M_t := M_t)
    hAs_diag hMs_one hUt hUt_tilde hUs hUs_tilde
  simpa only [hAt_diag, hMt_one] using hgen

/-! ### Generic fast diagonalization solver and invertibility criterion -/

/-- Three-stage application phase of the generic fast diagonalization solver:
forward Kronecker transform, reduced solve with `T⁻¹`, and backward Kronecker transform. -/
noncomputable def genericFastDiagSolve {R n_t n_s : Type*} [CommRing R]
    [Fintype n_t] [DecidableEq n_t] [Fintype n_s] [DecidableEq n_s]
    (U_t U_tilde_t : Matrix n_t n_t R) (U_s U_tilde_s : Matrix n_s n_s R)
    (T : Matrix (n_t × n_s) (n_t × n_s) R) (f : n_t × n_s → R) :
    n_t × n_s → R :=
  let y := (U_tilde_t ⊗ₖ U_tilde_s) *ᵥ f
  let z := T⁻¹ *ᵥ y
  (U_t ⊗ₖ U_s) *ᵥ z

/-- Definitional unfolding of `genericFastDiagSolve`. -/
theorem genericFastDiagSolve_def {R n_t n_s : Type*} [CommRing R]
    [Fintype n_t] [DecidableEq n_t] [Fintype n_s] [DecidableEq n_s]
    (U_t U_tilde_t : Matrix n_t n_t R) (U_s U_tilde_s : Matrix n_s n_s R)
    (T : Matrix (n_t × n_s) (n_t × n_s) R) (f : n_t × n_s → R) :
    genericFastDiagSolve U_t U_tilde_t U_s U_tilde_s T f =
      (U_t ⊗ₖ U_s) *ᵥ (T⁻¹ *ᵥ ((U_tilde_t ⊗ₖ U_tilde_s) *ᵥ f)) :=
  rfl

/-- Entrywise evaluation of `genericFastDiagSolve`. -/
@[simp]
theorem genericFastDiagSolve_apply {R n_t n_s : Type*} [CommRing R]
    [Fintype n_t] [DecidableEq n_t] [Fintype n_s] [DecidableEq n_s]
    (U_t U_tilde_t : Matrix n_t n_t R) (U_s U_tilde_s : Matrix n_s n_s R)
    (T : Matrix (n_t × n_s) (n_t × n_s) R) (f : n_t × n_s → R) (i : n_t × n_s) :
    genericFastDiagSolve U_t U_tilde_t U_s U_tilde_s T f i =
      ((U_t ⊗ₖ U_s) *ᵥ (T⁻¹ *ᵥ ((U_tilde_t ⊗ₖ U_tilde_s) *ᵥ f))) i :=
  rfl

/-- Exactness of `genericFastDiagSolve`: when the reduced matrix `T` is invertible, the
output solves `spaceTimeMatrix A_t M_t A_s M_s *ᵥ u = f` and equals
`(spaceTimeMatrix A_t M_t A_s M_s)⁻¹ *ᵥ f`. -/
theorem genericFastDiagSolve_spec {R n_t n_s : Type*} [CommRing R]
    [Fintype n_t] [DecidableEq n_t] [Fintype n_s] [DecidableEq n_s]
    {A_t M_t U_t U_tilde_t : Matrix n_t n_t R}
    {A_s M_s U_s U_tilde_s : Matrix n_s n_s R} {Λ_s : n_s → R}
    (hAs : U_tilde_s * A_s * U_s = Matrix.diagonal Λ_s)
    (hMs : U_tilde_s * M_s * U_s = 1)
    (hUt : IsUnit U_t) (hUt_tilde : IsUnit U_tilde_t)
    (hUs : IsUnit U_s) (hUs_tilde : IsUnit U_tilde_s)
    (hT : IsUnit ((U_tilde_t * A_t * U_t) ⊗ₖ 1 +
      (U_tilde_t * M_t * U_t) ⊗ₖ Matrix.diagonal Λ_s))
    (f : n_t × n_s → R) :
    let T := (U_tilde_t * A_t * U_t) ⊗ₖ 1 +
      (U_tilde_t * M_t * U_t) ⊗ₖ Matrix.diagonal Λ_s
    let u := genericFastDiagSolve U_t U_tilde_t U_s U_tilde_s T f
    spaceTimeMatrix A_t M_t A_s M_s *ᵥ u = f ∧
      u = (spaceTimeMatrix A_t M_t A_s M_s)⁻¹ *ᵥ f := by
  intro T u
  have hfac := generic_kronecker_factorization (A_t := A_t) (M_t := M_t)
    hAs hMs hUt hUt_tilde hUs hUs_tilde
  have hLd : IsUnit (U_tilde_t ⊗ₖ U_tilde_s).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_kronecker hUt_tilde hUs_tilde)
  have hRd : IsUnit (U_t ⊗ₖ U_s).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_kronecker hUt hUs)
  have hTd : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det _).mp hT
  have hsolve : spaceTimeMatrix A_t M_t A_s M_s *ᵥ u = f := by
    rw [hfac]
    dsimp only [u, T]
    rw [genericFastDiagSolve_def]
    simp only [Matrix.mulVec_mulVec]
    have hmat :
        ((U_tilde_t ⊗ₖ U_tilde_s)⁻¹ * T * (U_t ⊗ₖ U_s)⁻¹) *
          ((U_t ⊗ₖ U_s) * (T⁻¹ * (U_tilde_t ⊗ₖ U_tilde_s))) = 1 := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc ((U_tilde_t ⊗ₖ U_tilde_s)⁻¹ * T),
        Matrix.nonsing_inv_mul _ hRd, Matrix.mul_one,
        Matrix.mul_assoc ((U_tilde_t ⊗ₖ U_tilde_s)⁻¹),
        Matrix.mul_nonsing_inv_cancel_left _ _ hTd,
        Matrix.nonsing_inv_mul _ hLd]
    rw [hmat, Matrix.one_mulVec]
  refine ⟨hsolve, ?_⟩
  have hA_unit : IsUnit (spaceTimeMatrix A_t M_t A_s M_s) := by
    rw [hfac]
    exact ((Matrix.isUnit_nonsing_inv_iff).mpr (isUnit_kronecker hUt_tilde hUs_tilde)).mul
      hT |>.mul ((Matrix.isUnit_nonsing_inv_iff).mpr (isUnit_kronecker hUt hUs))
  have hAd : IsUnit (spaceTimeMatrix A_t M_t A_s M_s).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hA_unit
  calc
    u = 1 *ᵥ u := (Matrix.one_mulVec u).symm
    _ = ((spaceTimeMatrix A_t M_t A_s M_s)⁻¹ * spaceTimeMatrix A_t M_t A_s M_s) *ᵥ u := by
          rw [Matrix.nonsing_inv_mul _ hAd]
    _ = (spaceTimeMatrix A_t M_t A_s M_s)⁻¹ *ᵥ f := by
          rw [← Matrix.mulVec_mulVec, hsolve]

/-- Over a field, the diagonal Kronecker sum `diagonal Λ_t ⊗ₖ 1 + 1 ⊗ₖ diagonal Λ_s`
is invertible if and only if all pairwise eigenvalue sums `Λ_t i + Λ_s j` are nonzero. -/
theorem dt_diagonal_isUnit {K n_t n_s : Type*} [Field K]
    [Fintype n_t] [DecidableEq n_t] [Fintype n_s] [DecidableEq n_s]
    (Λ_t : n_t → K) (Λ_s : n_s → K) :
    IsUnit (Matrix.diagonal Λ_t ⊗ₖ (1 : Matrix n_s n_s K) +
      (1 : Matrix n_t n_t K) ⊗ₖ Matrix.diagonal Λ_s) ↔
      ∀ i j, Λ_t i + Λ_s j ≠ 0 := by
  have hdiag : Matrix.diagonal Λ_t ⊗ₖ (1 : Matrix n_s n_s K) +
      (1 : Matrix n_t n_t K) ⊗ₖ Matrix.diagonal Λ_s =
      Matrix.diagonal fun p : n_t × n_s ↦ Λ_t p.1 + Λ_s p.2 := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_one,
      Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_kronecker_diagonal,
      Matrix.diagonal_add]
    congr 1
    ext ⟨i, j⟩
    simp
  rw [hdiag, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  simp [isUnit_iff_ne_zero, Prod.forall]

/-! ### Spectral condition number of $M$-orthonormal eigenvector matrices -/

section ConditionNumber

open scoped Matrix.Norms.L2Operator ComplexOrder

/-- Spectral ($2$-norm) condition number `‖A‖ * ‖A⁻¹‖` of a square matrix. -/
noncomputable def cond₂ {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) : ℝ :=
  ‖A‖ * ‖A⁻¹‖

private lemma cond₂_def {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) : cond₂ A = ‖A‖ * ‖A⁻¹‖ :=
  rfl

/-- If `M` is positive definite and `U` is `M`-orthonormal (`Uᴴ * M * U = 1`), then `U` is
invertible, `(M * U)⁻¹ = Uᴴ`, `‖U‖ ^ 2 = ‖M⁻¹‖`, `‖U⁻¹‖ ^ 2 = ‖M‖`, and
`cond₂ U = Real.sqrt (cond₂ M)`. -/
theorem mOrthonormal_cond₂ {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {M : Matrix n n 𝕜} (hM : M.PosDef) {U : Matrix n n 𝕜} (hU : Uᴴ * M * U = 1) :
    IsUnit U ∧
      (M * U)⁻¹ = Uᴴ ∧
      ‖U‖ ^ 2 = ‖M⁻¹‖ ∧
      ‖U⁻¹‖ ^ 2 = ‖M‖ ∧
      cond₂ U = Real.sqrt (cond₂ M) := by
  have _ := hM
  have hU_left : (Uᴴ * M) * U = 1 := by simpa only [Matrix.mul_assoc] using hU
  have hU_unit : IsUnit U :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse hU_left)
  have hUd : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det _).mp hU_unit
  have hMU_inv : (M * U)⁻¹ = Uᴴ :=
    Matrix.inv_eq_left_inv (by simpa only [Matrix.mul_assoc] using hU)
  have hM_eq : M = (U⁻¹)ᴴ * U⁻¹ := by
    have h1 : (U⁻¹)ᴴ * Uᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv _ hUd, Matrix.conjTranspose_one]
    calc
      M = 1 * M * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = ((U⁻¹)ᴴ * Uᴴ) * M * (U * U⁻¹) := by rw [h1, Matrix.mul_nonsing_inv _ hUd]
      _ = (U⁻¹)ᴴ * (Uᴴ * M * U) * U⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (U⁻¹)ᴴ * U⁻¹ := by rw [hU, Matrix.mul_one]
  have hMinv_eq : M⁻¹ = U * Uᴴ := by
    refine Matrix.inv_eq_right_inv ?_
    have h2 : Uᴴ * (U⁻¹)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul _ hUd, Matrix.conjTranspose_one]
    calc
      M * (U * Uᴴ) = (U⁻¹)ᴴ * U⁻¹ * (U * Uᴴ) := by rw [hM_eq]
      _ = (U⁻¹)ᴴ * (U⁻¹ * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = (U⁻¹)ᴴ * Uᴴ := by rw [Matrix.nonsing_inv_mul _ hUd, Matrix.mul_one]
      _ = 1 := by
          rw [← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv _ hUd, Matrix.conjTranspose_one]
  have hnorm_U : ‖U‖ ^ 2 = ‖M⁻¹‖ := by
    rw [hMinv_eq, sq]
    simpa only [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] using
      (Matrix.l2_opNorm_conjTranspose_mul_self Uᴴ).symm
  have hnorm_Uinv : ‖U⁻¹‖ ^ 2 = ‖M‖ := by
    rw [hM_eq, sq, Matrix.l2_opNorm_conjTranspose_mul_self]
  have hcond : cond₂ U = Real.sqrt (cond₂ M) := by
    rw [cond₂_def, cond₂_def, ← hnorm_Uinv, ← hnorm_U, mul_comm (‖U⁻¹‖ ^ 2), ← mul_pow,
      Real.sqrt_sq (mul_nonneg (norm_nonneg U) (norm_nonneg U⁻¹))]
  exact ⟨hU_unit, hMU_inv, hnorm_U, hnorm_Uinv, hcond⟩

end ConditionNumber

/-! ### Fast diagonalization for multi-dimensional Kronecker sums -/

/-- Dependent $d$-fold Kronecker product of square matrices indexed by `Fin d`. -/
def kronPi {R : Type*} {d : ℕ} {ι : Fin d → Type*} [CommSemiring R]
    (A : ∀ l, Matrix (ι l) (ι l) R) : Matrix (∀ l, ι l) (∀ l, ι l) R :=
  Matrix.of fun i j ↦ ∏ l, A l (i l) (j l)

/-- Definitional unfolding of `kronPi`. -/
theorem kronPi_def {R : Type*} {d : ℕ} {ι : Fin d → Type*} [CommSemiring R]
    (A : ∀ l, Matrix (ι l) (ι l) R) :
    kronPi A = Matrix.of fun i j ↦ ∏ l, A l (i l) (j l) :=
  rfl

/-- Entrywise formula for `kronPi`. -/
@[simp]
theorem kronPi_apply {R : Type*} {d : ℕ} {ι : Fin d → Type*} [CommSemiring R]
    (A : ∀ l, Matrix (ι l) (ι l) R) (i j : ∀ l, ι l) :
    kronPi A i j = ∏ l, A l (i l) (j l) :=
  rfl

/-- The dependent Kronecker product of identity matrices is the identity matrix. -/
@[simp]
theorem kronPi_one {R : Type*} {d : ℕ} {ι : Fin d → Type*} [∀ l, DecidableEq (ι l)]
    [CommSemiring R] :
    kronPi (fun l ↦ (1 : Matrix (ι l) (ι l) R)) = 1 := by
  ext i j
  simp [kronPi_apply, Matrix.one_apply, Finset.prod_boole, funext_iff]

/-- Mixed-product property for the dependent $d$-fold Kronecker product. -/
theorem kronPi_mul_kronPi {R : Type*} {d : ℕ} {ι : Fin d → Type*} [∀ l, Fintype (ι l)]
    [CommSemiring R] (A B : ∀ l, Matrix (ι l) (ι l) R) :
    kronPi A * kronPi B = kronPi fun l ↦ A l * B l := by
  ext i j
  simp only [Matrix.mul_apply, kronPi_apply]
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun l (x : ι l) ↦ A l (i l) x * B l x (j l)).symm

/-- Conjugate transpose distributes over the dependent $d$-fold Kronecker product. -/
@[simp]
theorem kronPi_conjTranspose {R : Type*} {d : ℕ} {ι : Fin d → Type*}
    [CommSemiring R] [StarRing R] (A : ∀ l, Matrix (ι l) (ι l) R) :
    (kronPi A)ᴴ = kronPi fun l ↦ (A l)ᴴ := by
  ext i j
  simp [kronPi_apply, star_prod]

/-- Linear combination of Kronecker products selecting `A_s l` when `isStiff j l` is true
and `M_s l` otherwise. -/
def fdKroneckerSum {R ι_sum : Type*} {d : ℕ} {ι : Fin d → Type*} [CommSemiring R]
    (s : Finset ι_sum) (c : ι_sum → R) (isStiff : ι_sum → Fin d → Bool)
    (A_s M_s : ∀ l, Matrix (ι l) (ι l) R) :
    Matrix (∀ l, ι l) (∀ l, ι l) R :=
  ∑ j ∈ s, c j • kronPi fun l ↦ if isStiff j l then A_s l else M_s l

/-- Definitional unfolding of `fdKroneckerSum`. -/
theorem fdKroneckerSum_def {R ι_sum : Type*} {d : ℕ} {ι : Fin d → Type*} [CommSemiring R]
    (s : Finset ι_sum) (c : ι_sum → R) (isStiff : ι_sum → Fin d → Bool)
    (A_s M_s : ∀ l, Matrix (ι l) (ι l) R) :
    fdKroneckerSum s c isStiff A_s M_s =
      ∑ j ∈ s, c j • kronPi fun l ↦ if isStiff j l then A_s l else M_s l :=
  rfl

/-- Entrywise formula for `fdKroneckerSum`. -/
@[simp]
theorem fdKroneckerSum_apply {R ι_sum : Type*} {d : ℕ} {ι : Fin d → Type*} [CommSemiring R]
    (s : Finset ι_sum) (c : ι_sum → R) (isStiff : ι_sum → Fin d → Bool)
    (A_s M_s : ∀ l, Matrix (ι l) (ι l) R) (i k : ∀ l, ι l) :
    fdKroneckerSum s c isStiff A_s M_s i k =
      ∑ j ∈ s, c j * ∏ l, (if isStiff j l then A_s l else M_s l) (i l) (k l) := by
  simp [fdKroneckerSum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Diagonal Kronecker sum of generalized eigenvalues corresponding to `fdKroneckerSum`. -/
def fdEigenvalueSum {R ι_sum : Type*} {d : ℕ} {ι : Fin d → Type*}
    [∀ l, DecidableEq (ι l)] [CommSemiring R]
    (s : Finset ι_sum) (c : ι_sum → R) (isStiff : ι_sum → Fin d → Bool)
    (Λ_s : ∀ l, ι l → R) :
    Matrix (∀ l, ι l) (∀ l, ι l) R :=
  ∑ j ∈ s, c j • kronPi fun l ↦ if isStiff j l then Matrix.diagonal (Λ_s l) else 1

/-- Definitional unfolding of `fdEigenvalueSum`. -/
theorem fdEigenvalueSum_def {R ι_sum : Type*} {d : ℕ} {ι : Fin d → Type*}
    [∀ l, DecidableEq (ι l)] [CommSemiring R]
    (s : Finset ι_sum) (c : ι_sum → R) (isStiff : ι_sum → Fin d → Bool)
    (Λ_s : ∀ l, ι l → R) :
    fdEigenvalueSum s c isStiff Λ_s =
      ∑ j ∈ s, c j • kronPi fun l ↦ if isStiff j l then Matrix.diagonal (Λ_s l) else 1 :=
  rfl

/-- Entrywise formula for `fdEigenvalueSum`. -/
@[simp]
theorem fdEigenvalueSum_apply {R ι_sum : Type*} {d : ℕ} {ι : Fin d → Type*}
    [∀ l, DecidableEq (ι l)] [CommSemiring R]
    (s : Finset ι_sum) (c : ι_sum → R) (isStiff : ι_sum → Fin d → Bool)
    (Λ_s : ∀ l, ι l → R) (i k : ∀ l, ι l) :
    fdEigenvalueSum s c isStiff Λ_s i k =
      ∑ j ∈ s, c j * ∏ l, (if isStiff j l then Matrix.diagonal (Λ_s l) else 1) (i l) (k l) := by
  simp [fdEigenvalueSum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Fast diagonalization of a Kronecker sum from one-dimensional generalized
eigendecompositions, together with preservation of `M`-orthonormality under `kronPi`. -/
theorem fastDiagonalization_kroneckerSum {R ι_sum : Type*} {d : ℕ} {ι : Fin d → Type*}
    [∀ l, Fintype (ι l)] [∀ l, DecidableEq (ι l)] [CommSemiring R] [StarRing R]
    (s : Finset ι_sum) (c : ι_sum → R) (isStiff : ι_sum → Fin d → Bool)
    {A_s M_s U_s : ∀ l, Matrix (ι l) (ι l) R} {Λ_s : ∀ l, ι l → R}
    (hEig : ∀ l, A_s l * U_s l = M_s l * U_s l * Matrix.diagonal (Λ_s l)) :
    (fdKroneckerSum s c isStiff A_s M_s * kronPi U_s =
        kronPi M_s * kronPi U_s * fdEigenvalueSum s c isStiff Λ_s) ∧
      ((∀ l, (U_s l)ᴴ * M_s l * U_s l = 1) →
        (kronPi U_s)ᴴ * kronPi M_s * kronPi U_s = 1) := by
  refine ⟨?_, ?_⟩
  · rw [fdKroneckerSum_def, fdEigenvalueSum_def, Finset.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    rw [kronPi_mul_kronPi, kronPi_mul_kronPi, kronPi_mul_kronPi]
    congr 1
    ext l
    cases isStiff j l <;> simp [hEig l]
  · intro hOrtho
    rw [kronPi_conjTranspose, kronPi_mul_kronPi, kronPi_mul_kronPi]
    have h1 : (fun l ↦ (U_s l)ᴴ * M_s l * U_s l) = fun _ ↦ 1 := funext hOrtho
    rw [h1, kronPi_one]

end Papers.arxiv_2403_07875
