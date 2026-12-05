module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningchen Ying, Kwunlun Chu, Shingyu Leung,
   "A Constrained Least-Squares Ghost Sample Points (CLS-GSP) Method for Differential Operators
   on Point Clouds", arXiv:2407.06467, https://arxiv.org/abs/2407.06467. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2407_06467.OperatorSystem

import TauCeti.Analysis.MvPolynomial.Laplacian

/-!
# Exact Reproduction, RBF-FD Reduction, and Primal-Dual Consistency of LS-GSP and CLS-GSP

This module establishes the algebraic normal-equation, dual-consistency, RBF-FD reduction,
monomial-moment, and exact polynomial reproduction theorems for both the unconstrained
Least-Squares Ghost Sample Points (`LS-GSP`) and hard-center-constrained (`CLS-GSP`)
discretizations from Ying, Chu, and Leung (`arXiv:2407.06467`, Sections 2–3).

## Main declarations

* `transpose_pinv_mulVec_of_eq_mulVec`, `mulVec_pinv_eq_of_injective`,
  `transpose_mulVec_transpose_pinv_of_injective`: Moore–Penrose normal-equation lemmas for full
  column-rank saddle-point systems.
* `injective_mulVec_lsSaddleMatrix_of_fromCols`,
  `injective_mulVec_clsSaddleMatrix_of_fromCols`: full-column-rank reduction of saddle-point
  matrices to the sample evaluation block `[Ψ  P]`.
* `lsSaddleMatrix_self_isSymm`, `lsSaddleMatrix_polyharmonic_self_eq`,
  `lsCoeffs_polyharmonic_self_eq`: symmetry and exact reduction of `LS-GSP` to standard `RBF-FD`
  when `d = n` and ghost points coincide with sample points.
* `lsSaddleMatrix_transpose_mulVec_lsOperatorWeights`, `lsCoeffs_eq_of_injective`,
  `lsReconstruct_eq_of_injective`, `lsOperatorApprox_eq_of_injective`,
  `lsReconstruct_eq_of_mem_euclideanPolySubspace`,
  `lsOperatorApprox_eq_of_mem_euclideanPolySubspace`: primal-dual consistency and exact
  reproduction for `LS-GSP`.
* `clsSaddleMatrix_transpose_mulVec_clsOperatorWeights`,
  `clsPolyMatrix_transpose_mulVec_clsWeightsA`, `clsLaplacianWeightsA_poly_moment`: dual
  consistency and exact polynomial-moment identity
  $\mathbf{P}^T \mathbf{w}_A = \Delta \mathbf{P}(0)$ for `CLS-GSP`.
* `laplacian_coord_mul_coord_zero`, `laplacian_euclideanMonomial_zero_eq`,
  `laplacian_centeredMonomial_self_eq`, `clsLaplacianWeightsA_sum_sq_coord`,
  `clsLaplacianWeightsA_two_one_moment`, `laplacian_euclideanMonomial_two_two_basis`: closed-form
  monomial Laplacian formulas and explicit 2D linear/quadratic RHS vectors.
* `clsCoeffs_eq_of_injective`, `clsReconstruct_eq_of_injective`,
  `clsOperatorApprox_eq_of_injective`, `clsLaplacianApprox_eq_of_injective`,
  `clsReconstruct_eq_of_mem_euclideanPolySubspace`,
  `clsLaplacianApprox_eq_of_mem_euclideanPolySubspace`,
  `clsLaplacianApproxAt_eq_of_mem_euclideanPolySubspace`: exact polynomial reproduction around `0`
  and arbitrary centers `x₀`.

## Source correspondence

`yinchuleu24_NoFormat.tex`:
* : `lsSaddleMatrix_self_isSymm`, `lsSaddleMatrix_polyharmonic_self_eq`,
  `lsCoeffs_polyharmonic_self_eq`, `lsSaddleMatrix_transpose_mulVec_lsOperatorWeights`,
  `lsReconstruct_eq_of_injective`, `lsReconstruct_eq_of_mem_euclideanPolySubspace`.
*  and :
  `clsPolyMatrix_transpose_mulVec_clsWeightsA`, `clsLaplacianWeightsA_poly_moment`,
  `clsLaplacianWeightsA_two_one_moment`, `laplacian_euclideanMonomial_two_two_basis`,
  `clsReconstruct_eq_of_mem_euclideanPolySubspace`,
  `clsLaplacianApprox_eq_of_mem_euclideanPolySubspace`,
  `clsLaplacianApproxAt_eq_of_mem_euclideanPolySubspace`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Section 3.2 asymptotic scaling.
-/

public section

open Function Matrix Set Filter Topology InnerProductSpace Laplacian
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2407_06467

/-! ### 1. Moore–Penrose Normal Equations and Full-Column-Rank Reductions -/

section LinearAlgebraHelpers

/-- Over $\mathbb{R}$, any vector `M *ᵥ z` satisfying `Mᵀ *ᵥ (M *ᵥ z) = b` equals the
minimum-norm pseudoinverse solution `Mᵀ.pinv *ᵥ b`. -/
theorem transpose_pinv_mulVec_of_eq_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (z : n → ℝ) (b : n → ℝ) (hb : Mᵀ *ᵥ (M *ᵥ z) = b) :
    Mᵀ.pinv *ᵥ b = M *ᵥ z := by
  classical
  rw [← hb, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hproj : Mᵀ.pinv * Mᵀ = M * M.pinv := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial M, Matrix.pinv_conjTranspose M,
      ← Matrix.conjTranspose_mul, (Matrix.isHermitian_mul_pinv M).eq]
  rw [hproj, Matrix.mul_pinv_mul_self]

/-- If `M.mulVec` is injective and `M *ᵥ v = b`, then `M.pinv *ᵥ b = v`. -/
theorem mulVec_pinv_eq_of_injective {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℝ} (hM : Function.Injective M.mulVec) {v : n → ℝ} {b : m → ℝ}
    (hb : M *ᵥ v = b) : M.pinv *ᵥ b = v := by
  classical
  rw [← hb, Matrix.mulVec_mulVec]
  exact hM (by rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self])

/-- If `M.mulVec` is injective over $\mathbb{R}$, then `Mᵀ * M` has injective `mulVec`. -/
theorem mulVec_transpose_mul_self_injective {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℝ} (hM : Function.Injective M.mulVec) :
    Function.Injective (Mᵀ * M).mulVec := by
  intro v₁ v₂ hv
  suffices h0 : ∀ v : n → ℝ, (Mᵀ * M) *ᵥ v = 0 → v = 0 by
    exact sub_eq_zero.mp (h0 (v₁ - v₂) (by rw [Matrix.mulVec_sub, hv, sub_self]))
  intro v hv0
  have hnorm : (∑ i : m, (M *ᵥ v) i ^ 2) = 0 := by
    have h0 : Mᵀ *ᵥ (M *ᵥ v) = 0 := by simpa only [Matrix.mulVec_mulVec] using hv0
    calc (∑ i : m, (M *ᵥ v) i ^ 2)
        = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by simp [dotProduct, sq]
      _ = ((M *ᵥ v) ᵥ* M) ⬝ᵥ v := Matrix.dotProduct_mulVec (M *ᵥ v) M v
      _ = (Mᵀ *ᵥ (M *ᵥ v)) ⬝ᵥ v := by
        simp only [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
      _ = 0 := by rw [h0, zero_dotProduct]
  have hmv0 : M *ᵥ v = 0 := by
    ext i
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ sq_nonneg ((M *ᵥ v) j))).mp hnorm i (Finset.mem_univ i))
  exact hM (hmv0.trans (Matrix.mulVec_zero M).symm)

/-- When `M.mulVec` is injective over $\mathbb{R}$, `Mᵀ.pinv *ᵥ b` is an exact right-inverse
solution to `Mᵀ *ᵥ w = b`. -/
theorem transpose_mulVec_transpose_pinv_of_injective {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℝ} (hM : Function.Injective M.mulVec) (b : n → ℝ) :
    Mᵀ *ᵥ (Mᵀ.pinv *ᵥ b) = b := by
  classical
  have hK : IsUnit (Mᵀ * M) :=
    (Matrix.mulVec_injective_iff_isUnit).mp (mulVec_transpose_mul_self_injective hM)
  let z : n → ℝ := (Mᵀ * M)⁻¹ *ᵥ b
  have hz : Mᵀ *ᵥ (M *ᵥ z) = b := by
    have h1 : (Mᵀ * M) *ᵥ z = b := by
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hK), Matrix.one_mulVec]
    simpa only [Matrix.mulVec_mulVec] using h1
  rw [transpose_pinv_mulVec_of_eq_mulVec M z b hz, hz]

/-- Full column rank of a two-block column matrix `Matrix.fromCols A B` implies full column
rank of the left block `A`. -/
theorem injective_mulVec_fromCols_left {m n₁ n₂ R : Type*} [Fintype n₁]
    [Fintype n₂] [NonAssocSemiring R] {A : Matrix m n₁ R} {B : Matrix m n₂ R}
    (h : Function.Injective (Matrix.fromCols A B).mulVec) :
    Function.Injective A.mulVec := by
  intro v₁ v₂ hv
  have hv' : Matrix.fromCols A B *ᵥ Sum.elim v₁ (0 : n₂ → R) =
      Matrix.fromCols A B *ᵥ Sum.elim v₂ (0 : n₂ → R) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.fromCols, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Matrix.of_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    exact congrFun hv i
  exact funext fun j ↦ congrFun (h hv') (Sum.inl j)

/-- Full column rank of a two-block column matrix `Matrix.fromCols A B` implies full column
rank of the right block `B`. -/
theorem injective_mulVec_fromCols_right {m n₁ n₂ R : Type*} [Fintype n₁]
    [Fintype n₂] [NonAssocSemiring R] {A : Matrix m n₁ R} {B : Matrix m n₂ R}
    (h : Function.Injective (Matrix.fromCols A B).mulVec) :
    Function.Injective B.mulVec := by
  intro v₁ v₂ hv
  have hv' : Matrix.fromCols A B *ᵥ Sum.elim (0 : n₁ → R) v₁ =
      Matrix.fromCols A B *ᵥ Sum.elim (0 : n₁ → R) v₂ := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.fromCols, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Matrix.of_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    exact congrFun hv i
  exact funext fun j ↦ congrFun (h hv') (Sum.inr j)

/-- If `[Φ  P_full]` has injective `mulVec`, then `lsSaddleMatrix f c k x xHat` has injective
`mulVec`. -/
theorem injective_mulVec_lsSaddleMatrix_of_fromCols {f : ℝ → ℝ} {c : ℝ} {k D : ℕ}
    {ι κ : Type*} [Fintype κ] {x : ι → EuclideanSpace ℝ (Fin D)}
    {xHat : κ → EuclideanSpace ℝ (Fin D)}
    (h : Function.Injective
      (Matrix.fromCols (lsRbfMatrix f c x xHat) (fullPolyMatrix D k x)).mulVec) :
    Function.Injective (lsSaddleMatrix f c k x xHat).mulVec := by
  intro v₁ v₂ hv; apply h; ext i
  have hi := congrFun hv (Sum.inl i)
  simpa [lsSaddleMatrix_def, Matrix.mulVec, dotProduct, Matrix.fromCols] using hi

/-- If `[Ψ  P]` has injective `mulVec`, then `clsSaddleMatrix f c k x xHat` has injective
`mulVec`. -/
theorem injective_mulVec_clsSaddleMatrix_of_fromCols {f : ℝ → ℝ} {c : ℝ} {k D : ℕ}
    {ι κ : Type*} [Fintype κ] {x : ι → EuclideanSpace ℝ (Fin D)}
    {xHat : κ → EuclideanSpace ℝ (Fin D)}
    (h : Function.Injective
      (Matrix.fromCols (clsPsiMatrix f c x xHat) (clsPolyMatrix D k x)).mulVec) :
    Function.Injective (clsSaddleMatrix f c k x xHat).mulVec := by
  intro v₁ v₂ hv; apply h; ext i
  have hi := congrFun hv (Sum.inl i)
  simpa [clsSaddleMatrix_def, Matrix.mulVec, dotProduct, Matrix.fromCols] using hi

end LinearAlgebraHelpers

/-! ### 2. LS-GSP RBF-FD Specialization, Primal-Dual Consistency, and Reproduction -/

section LsGspReproduction

/-- Symmetry of `lsSaddleMatrix f c k x x` when the ghost points coincide with the sample points
($d = n$, $\hat{\mathbf{x}}_i = \mathbf{x}_i$, Section 2.1). -/
theorem lsSaddleMatrix_self_isSymm (f : ℝ → ℝ) (c : ℝ) (k D : ℕ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin D)) :
    (lsSaddleMatrix f c k x x).IsSymm := by
  ext a b
  rcases a with i | α <;> rcases b with j | β
  · simp [lsSaddleMatrix_def, lsRbfMatrix_apply, radialSqKernel_def, norm_sub_rev]
  · simp [lsSaddleMatrix_def]
  · simp [lsSaddleMatrix_def]
  · simp [lsSaddleMatrix_def]

/-- When `d = n`, `xHat = x`, `c = 1`, and `f r = RadialBasis.polyharmonicProfile ℓ (Real.sqrt r)`,
`lsSaddleMatrix f 1 k x x` coincides with the standard polyharmonic RBF-FD saddle-point matrix
`RadialBasis.phsSaddleMatrix D ℓ k x`. -/
theorem lsSaddleMatrix_polyharmonic_self_eq (D ℓ k : ℕ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin D)) :
    lsSaddleMatrix (fun r ↦ RadialBasis.polyharmonicProfile ℓ (Real.sqrt r)) 1 k x x =
      RadialBasis.phsSaddleMatrix D ℓ k x := by
  rw [lsSaddleMatrix_def, RadialBasis.phsSaddleMatrix_def]
  congr 1
  · ext i j
    simp [lsRbfMatrix_apply, radialSqKernel_def, RadialBasis.phsKernelMatrix_apply,
      RadialBasis.polyharmonicKernel_def]
  · exact fullPolyMatrix_def D k x
  · exact congrArg Matrix.transpose (fullPolyMatrix_def D k x)

/-- When `d = n`, `xHat = x`, and `RadialBasis.phsSaddleMatrix D ℓ k x` is invertible, `lsCoeffs`
reduces identically to the standard RBF-FD coefficients `RadialBasis.phsCoeffs D ℓ k x`. -/
theorem lsCoeffs_polyharmonic_self_eq (D ℓ k : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → EuclideanSpace ℝ (Fin D)} (hunit : IsUnit (RadialBasis.phsSaddleMatrix D ℓ k x))
    (u : EuclideanSpace ℝ (Fin D) → ℝ) :
    lsCoeffs (fun r ↦ RadialBasis.polyharmonicProfile ℓ (Real.sqrt r)) 1 k x x u =
      RadialBasis.phsCoeffs D ℓ k x u := by
  rw [lsCoeffs_def, RadialBasis.phsCoeffs_def, lsSaddleMatrix_polyharmonic_self_eq]
  rw [Matrix.IsUnit.pinv_eq_inv hunit]

/-- Under full column rank of `lsSaddleMatrix f c k x xHat`, the operator weight vector
`lsOperatorWeights f c k x xHat Lφ LP` satisfies the underdetermined consistency equation
`(lsSaddleMatrix f c k x xHat)ᵀ *ᵥ w = Sum.elim Lφ LP`. -/
theorem lsSaddleMatrix_transpose_mulVec_lsOperatorWeights {f : ℝ → ℝ} {c : ℝ} {k D : ℕ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {x : ι → EuclideanSpace ℝ (Fin D)} {xHat : κ → EuclideanSpace ℝ (Fin D)}
    (hM : Function.Injective (lsSaddleMatrix f c k x xHat).mulVec)
    (Lφ : κ → ℝ) (LP : MvPolynomial.PrincipalLattice D k → ℝ) :
    (lsSaddleMatrix f c k x xHat)ᵀ *ᵥ lsOperatorWeights f c k x xHat Lφ LP = Sum.elim Lφ LP := by
  rw [lsOperatorWeights_def]
  exact transpose_mulVec_transpose_pinv_of_injective hM (Sum.elim Lφ LP)

/-- Exact coefficient recovery for `LS-GSP` on any function in the constrained RBF + polynomial
trial space satisfying `(fullPolyMatrix D k xHat)ᵀ *ᵥ lam₀ = 0`. -/
theorem lsCoeffs_eq_of_injective {f : ℝ → ℝ} {c : ℝ} {k D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    {x : ι → EuclideanSpace ℝ (Fin D)} {xHat : κ → EuclideanSpace ℝ (Fin D)}
    (hM : Function.Injective (lsSaddleMatrix f c k x xHat).mulVec)
    (lam₀ : κ → ℝ) (mu₀ : MvPolynomial.PrincipalLattice D k → ℝ)
    (hcon : (fullPolyMatrix D k xHat)ᵀ *ᵥ lam₀ = 0)
    (u : EuclideanSpace ℝ (Fin D) → ℝ)
    (hu : ∀ i, u (x i) = ∑ m, lam₀ m * radialSqKernel f c (x i) (xHat m) +
      ∑ α, mu₀ α * RadialBasis.euclideanMonomial D α.1 (x i)) :
    lsCoeffs f c k x xHat u = Sum.elim lam₀ mu₀ := by
  rw [lsCoeffs_def]
  refine mulVec_pinv_eq_of_injective hM ?_
  ext s; cases s with
  | inl i =>
    simp only [lsSaddleMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_inl, Pi.add_apply,
      Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [hu i]
    simp only [Matrix.mulVec, dotProduct, lsRbfMatrix_apply, fullPolyMatrix_apply,
      mul_comm _ (lam₀ _), mul_comm _ (mu₀ _)]
  | inr α =>
    simp only [lsSaddleMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_inr,
      Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, Pi.zero_apply, add_zero]
    exact congrFun hcon α

/-- Exact function reproduction for `LS-GSP` on any function in the constrained RBF + polynomial
trial space. -/
theorem lsReconstruct_eq_of_injective {f : ℝ → ℝ} {c : ℝ} {k D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    {x : ι → EuclideanSpace ℝ (Fin D)} {xHat : κ → EuclideanSpace ℝ (Fin D)}
    (hM : Function.Injective (lsSaddleMatrix f c k x xHat).mulVec)
    (lam₀ : κ → ℝ) (mu₀ : MvPolynomial.PrincipalLattice D k → ℝ)
    (hcon : (fullPolyMatrix D k xHat)ᵀ *ᵥ lam₀ = 0)
    (u : EuclideanSpace ℝ (Fin D) → ℝ)
    (hu : ∀ z, u z = ∑ m, lam₀ m * radialSqKernel f c z (xHat m) +
      ∑ α, mu₀ α * RadialBasis.euclideanMonomial D α.1 z) :
    ∀ z, lsReconstruct f c k x xHat u z = u z := by
  intro z
  rw [lsReconstruct_def, lsCoeffs_eq_of_injective hM lam₀ mu₀ hcon u (fun i ↦ hu (x i))]
  simp only [Sum.elim_inl, Sum.elim_inr]
  exact (hu z).symm

/-- Exact linear-operator reproduction for `LS-GSP` on any function in the constrained trial
space. -/
theorem lsOperatorApprox_eq_of_injective {f : ℝ → ℝ} {c : ℝ} {k D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    {x : ι → EuclideanSpace ℝ (Fin D)} {xHat : κ → EuclideanSpace ℝ (Fin D)}
    (hM : Function.Injective (lsSaddleMatrix f c k x xHat).mulVec)
    (lam₀ : κ → ℝ) (mu₀ : MvPolynomial.PrincipalLattice D k → ℝ)
    (hcon : (fullPolyMatrix D k xHat)ᵀ *ᵥ lam₀ = 0)
    (Lφ : κ → ℝ) (LP : MvPolynomial.PrincipalLattice D k → ℝ)
    (u : EuclideanSpace ℝ (Fin D) → ℝ)
    (hu : ∀ i, u (x i) = ∑ m, lam₀ m * radialSqKernel f c (x i) (xHat m) +
      ∑ α, mu₀ α * RadialBasis.euclideanMonomial D α.1 (x i)) :
    lsOperatorApprox f c k x xHat Lφ LP u = ∑ m, lam₀ m * Lφ m + ∑ α, mu₀ α * LP α := by
  rw [lsOperatorApprox_def, lsCoeffs_eq_of_injective hM lam₀ mu₀ hcon u hu]
  simp only [Sum.elim_inl, Sum.elim_inr]

private lemma euclideanPolySubspace_eq_sum {D k : ℕ} {p : EuclideanSpace ℝ (Fin D) → ℝ}
    (hp : p ∈ RadialBasis.euclideanPolySubspace D k) (z : EuclideanSpace ℝ (Fin D)) :
    p z = ∑ α : MvPolynomial.PrincipalLattice D k,
      (RadialBasis.euclideanPolyBasis D k).repr ⟨p, hp⟩ α *
        RadialBasis.euclideanMonomial D α.1 z := by
  have hsum := congrArg (fun v : RadialBasis.euclideanPolySubspace D k ↦ (v : _ → ℝ) z)
    ((RadialBasis.euclideanPolyBasis D k).sum_repr ⟨p, hp⟩)
  simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    RadialBasis.coe_euclideanPolyBasis] at hsum
  exact hsum.symm

/-- Exact reproduction of every multivariate polynomial `p ∈ euclideanPolySubspace D k` by
`lsReconstruct` whenever `lsSaddleMatrix f c k x xHat` has full column rank. -/
theorem lsReconstruct_eq_of_mem_euclideanPolySubspace {f : ℝ → ℝ} {c : ℝ} {k D : ℕ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {x : ι → EuclideanSpace ℝ (Fin D)} {xHat : κ → EuclideanSpace ℝ (Fin D)}
    (hM : Function.Injective (lsSaddleMatrix f c k x xHat).mulVec)
    {p : EuclideanSpace ℝ (Fin D) → ℝ} (hp : p ∈ RadialBasis.euclideanPolySubspace D k) :
    ∀ z, lsReconstruct f c k x xHat p z = p z :=
  lsReconstruct_eq_of_injective hM 0
    ((RadialBasis.euclideanPolyBasis D k).repr ⟨p, hp⟩) (Matrix.mulVec_zero _) p
    (fun z ↦ by simp [euclideanPolySubspace_eq_sum hp z])

/-- Exact operator reproduction of every polynomial `p ∈ euclideanPolySubspace D k` by
`lsOperatorApprox`. -/
theorem lsOperatorApprox_eq_of_mem_euclideanPolySubspace {f : ℝ → ℝ} {c : ℝ} {k D : ℕ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {x : ι → EuclideanSpace ℝ (Fin D)} {xHat : κ → EuclideanSpace ℝ (Fin D)}
    (hM : Function.Injective (lsSaddleMatrix f c k x xHat).mulVec)
    (Lφ : κ → ℝ) (LP : MvPolynomial.PrincipalLattice D k → ℝ)
    {p : EuclideanSpace ℝ (Fin D) → ℝ} (hp : p ∈ RadialBasis.euclideanPolySubspace D k) :
    lsOperatorApprox f c k x xHat Lφ LP p =
      ∑ α : MvPolynomial.PrincipalLattice D k,
        (RadialBasis.euclideanPolyBasis D k).repr ⟨p, hp⟩ α * LP α := by
  simpa using lsOperatorApprox_eq_of_injective hM 0
    ((RadialBasis.euclideanPolyBasis D k).repr ⟨p, hp⟩) (Matrix.mulVec_zero _) Lφ LP p
    (fun i ↦ by simp [euclideanPolySubspace_eq_sum hp (x i)])

end LsGspReproduction

/-! ### 3. CLS-GSP Lemma 3.1, Monomial Laplacians, and Exact Reproduction -/

section ClsGspReproduction

/-- Under full column rank of `clsSaddleMatrix f c k x xHat`, the operator weight vector
`clsOperatorWeights f c k x xHat Lψ LP` satisfies the underdetermined consistency equation
`(clsSaddleMatrix f c k x xHat)ᵀ *ᵥ w = Sum.elim Lψ LP`. -/
theorem clsSaddleMatrix_transpose_mulVec_clsOperatorWeights {f : ℝ → ℝ} {c : ℝ} {k D : ℕ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {x : ι → EuclideanSpace ℝ (Fin D)} {xHat : κ → EuclideanSpace ℝ (Fin D)}
    (hM : Function.Injective (clsSaddleMatrix f c k x xHat).mulVec)
    (Lψ : κ → ℝ) (LP : NonconstMonomial D k → ℝ) :
    (clsSaddleMatrix f c k x xHat)ᵀ *ᵥ clsOperatorWeights f c k x xHat Lψ LP = Sum.elim Lψ LP := by
  rw [clsOperatorWeights_def]
  exact transpose_mulVec_transpose_pinv_of_injective hM (Sum.elim Lψ LP)

/-- Polynomial-moment identity for general linear-operator weights:
`(clsPolyMatrix D k x)ᵀ *ᵥ clsWeightsA f c k x xHat Lψ LP = LP`. -/
theorem clsPolyMatrix_transpose_mulVec_clsWeightsA {f : ℝ → ℝ} {c : ℝ} {k D : ℕ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {x : ι → EuclideanSpace ℝ (Fin D)} {xHat : κ → EuclideanSpace ℝ (Fin D)}
    (hM : Function.Injective (clsSaddleMatrix f c k x xHat).mulVec)
    (Lψ : κ → ℝ) (LP : NonconstMonomial D k → ℝ) :
    (clsPolyMatrix D k x)ᵀ *ᵥ clsWeightsA f c k x xHat Lψ LP = LP := by
  have h := clsSaddleMatrix_transpose_mulVec_clsOperatorWeights hM Lψ LP
  ext α
  have hα := congrFun h (Sum.inr α)
  have hw : clsWeightsA f c k x xHat Lψ LP =
      clsOperatorWeights f c k x xHat Lψ LP ∘ Sum.inl :=
    funext (clsWeightsA_def f c k x xHat Lψ LP)
  rw [hw]
  rw [clsSaddleMatrix_def, Matrix.fromBlocks_transpose,
    Matrix.transpose_transpose, Matrix.transpose_zero, Matrix.fromBlocks_mulVec, Sum.elim_inr,
    Pi.add_apply, Matrix.zero_mulVec, Pi.zero_apply, add_zero] at hα
  exact hα

/-- **Lemma 3.1 ( — Polynomial-Moment Identity for CLS-GSP)**:
when `clsSaddleMatrix f c k x xHat` has full column rank `d + l`, the sample Laplacian weights
`w_A = clsLaplacianWeightsA f c k x xHat` satisfy
`∑ i, P_α(x_i) w_{A,i} = Δ P_α(0)` for every non-constant monomial `α` of degree `≤ k`. -/
theorem clsLaplacianWeightsA_poly_moment {f : ℝ → ℝ} {c : ℝ} {k D : ℕ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {x : ι → EuclideanSpace ℝ (Fin D)} {xHat : κ → EuclideanSpace ℝ (Fin D)}
    (hM : Function.Injective (clsSaddleMatrix f c k x xHat).mulVec)
    (α : NonconstMonomial D k) :
    ∑ i, clsPolyMatrix D k x i α * clsLaplacianWeightsA f c k x xHat i =
      Δ (RadialBasis.euclideanMonomial D α.1.1) 0 := by
  have h := congrFun (clsPolyMatrix_transpose_mulVec_clsWeightsA hM
    (fun m ↦ Δ (clsGspBasis f c (xHat m)) 0)
    (fun β : NonconstMonomial D k ↦ Δ (RadialBasis.euclideanMonomial D β.1.1) 0)) α
  simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, clsLaplacianWeightsA_def] using h

/-- Closed-form Euclidean Laplacian of a bilinear coordinate product `z ↦ z p * z q` at `0`:
`Δ (fun z ↦ z p * z q) 0 = if p = q then 2 else 0`. -/
theorem laplacian_coord_mul_coord_zero {D : ℕ} (p q : Fin D) :
    Δ (fun z : EuclideanSpace ℝ (Fin D) ↦ z p * z q) 0 = if p = q then 2 else 0 := by
  let b := EuclideanSpace.basisFun (Fin D) ℝ
  let πp := (EuclideanSpace.proj (𝕜 := ℝ) p).toContinuousLinearMap
  let πq := (EuclideanSpace.proj (𝕜 := ℝ) q).toContinuousLinearMap
  have hcd : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin D) ↦ z p * z q) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) p).contDiff (n := 2)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) q).contDiff (n := 2))
  have hf1 : ∀ z : EuclideanSpace ℝ (Fin D),
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin D) ↦ y p * y q) z = z p • πq + z q • πp := fun z ↦
    (((EuclideanSpace.proj (𝕜 := ℝ) p).hasFDerivAt (x := z)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) q).hasFDerivAt (x := z))).fderiv
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
    ((hcd.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))]
  have hterm : ∀ i : Fin D, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin D) ↦
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin D) ↦ z p * z q) y (b i)) 0 (b i) =
      2 * b i p * b i q := fun i ↦ by
    have hfun : (fun y : EuclideanSpace ℝ (Fin D) ↦
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin D) ↦ z p * z q) y (b i)) =
        fun y : EuclideanSpace ℝ (Fin D) ↦ b i q • y p + b i p • y q :=
      funext fun y ↦ by rw [hf1 y]; simp [πp, πq, mul_comm]
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin D) ↦ b i q • y p + b i p • y q)
        (b i q • πp + b i p • πq) 0 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) p).hasFDerivAt (x := 0)).const_smul (b i q) |>.add
        (((EuclideanSpace.proj (𝕜 := ℝ) q).hasFDerivAt (x := 0)).const_smul (b i p))
    rw [hfun, hd.fderiv]; change b i q * b i p + b i p * b i q = 2 * b i p * b i q; ring
  have hb : ∀ i r : Fin D, b i r = if i = r then 1 else 0 := fun i r ↦ by
    simp [b, EuclideanSpace.basisFun_apply, eq_comm]
  simp_rw [hterm, hb]; split_ifs with hpq
  · subst hpq; simp
  · refine Finset.sum_eq_zero fun i _ ↦ ?_; by_cases hip : i = p <;> simp [hip, hpq]

/-- Closed-form Euclidean Laplacian of any multivariate monomial `z ↦ ∏ j, z j ^ α j` at `0`:
equal to `2` if `α` is a pure square `2 e_p`, and `0` otherwise. -/
theorem laplacian_euclideanMonomial_zero_eq {D : ℕ} (α : Fin D → ℕ) :
    Δ (RadialBasis.euclideanMonomial D α) 0 =
      if ∃ p : Fin D, α = fun j ↦ if j = p then 2 else 0 then 2 else 0 := by
  split_ifs with hp
  · obtain ⟨p, rfl⟩ := hp
    have hfun : RadialBasis.euclideanMonomial D (fun j ↦ if j = p then 2 else 0) =
        fun z : EuclideanSpace ℝ (Fin D) ↦ z p * z p := by
      ext z
      rw [RadialBasis.euclideanMonomial_def,
        Finset.prod_eq_single p (fun j _ hj ↦ by simp [hj]) (by simp)]
      simp [sq]
    rw [hfun, laplacian_coord_mul_coord_zero p p]; simp
  · by_cases hsum : ∑ j : Fin D, α j = 2
    · have hne : ∀ j : Fin D, α j ≠ 2 := fun j hj ↦ hp ⟨j, funext fun q ↦ by
        split_ifs with hqj
        · subst hqj; exact hj
        · by_contra hq0
          have h3 : 3 ≤ ∑ r : Fin D, α r := by
            rw [← Finset.add_sum_erase Finset.univ α (Finset.mem_univ j)]
            exact (Nat.add_le_add_left (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_erase.mpr ⟨hqj, Finset.mem_univ q⟩)) _).trans' (by omega)
          omega⟩
      have hle1 : ∀ j : Fin D, α j ≤ 1 := fun j ↦ by
        have := Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        have := hne j; omega
      obtain ⟨p, hp1⟩ : ∃ p : Fin D, α p = 1 := by
        by_contra hall; push Not at hall
        have h0 : ∑ j : Fin D, α j = 0 := Finset.sum_eq_zero fun j _ ↦ by
          have := hle1 j; have := hall j; omega
        omega
      obtain ⟨q, hqp, hq1⟩ : ∃ q : Fin D, q ≠ p ∧ α q = 1 := by
        by_contra hall; push Not at hall
        have h1 : ∑ j : Fin D, α j = 1 := by
          rw [← Finset.add_sum_erase Finset.univ α (Finset.mem_univ p), hp1]
          have hz : (∑ j ∈ Finset.univ.erase p, α j) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have := hle1 j; have := hall j (Finset.mem_erase.mp hj).1; omega
          rw [hz, add_zero]
        omega
      have hother : ∀ r : Fin D, r ≠ p → r ≠ q → α r = 0 := fun r hrp hrq ↦ by
        by_contra hr0
        have h3 : 3 ≤ ∑ j : Fin D, α j := by
          have hs1 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ p)
          have hqm : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩
          have hs2 := Finset.add_sum_erase (Finset.univ.erase p) α hqm
          have hrm : r ∈ (Finset.univ.erase p).erase q :=
            Finset.mem_erase.mpr ⟨hrq, Finset.mem_erase.mpr ⟨hrp, Finset.mem_univ r⟩⟩
          have hrle := Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) hrm
          omega
        omega
      have hfun : RadialBasis.euclideanMonomial D α =
          fun z : EuclideanSpace ℝ (Fin D) ↦ z p * z q := by
        ext z; rw [RadialBasis.euclideanMonomial_def,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p), hp1, pow_one,
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩), hq1, pow_one,
          Finset.prod_eq_one (fun r hr ↦ by
            rw [hother r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
              (Finset.mem_erase.mp hr).1, pow_zero]),
          mul_one]
      rw [hfun, laplacian_coord_mul_coord_zero p q]; simp [hqp.symm]
    · exact RadialBasis.laplacian_euclideanMonomial_zero hsum

/-- Closed-form Euclidean Laplacian of any centered monomial `z ↦ ∏ j, (z j - x₀ j) ^ α j`
at its base point `x₀`. -/
theorem laplacian_centeredMonomial_self_eq {D : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (α : Fin D → ℕ) :
    Δ (RadialBasis.centeredMonomial D x₀ α) x₀ =
      if ∃ p : Fin D, α = fun j ↦ if j = p then 2 else 0 then 2 else 0 := by
  have hfun : RadialBasis.centeredMonomial D x₀ α =
      fun z ↦ RadialBasis.euclideanMonomial D α (z + (-x₀)) := by
    ext z; simp [RadialBasis.centeredMonomial_def, sub_eq_add_neg]
  rw [hfun, congrFun (TauCeti.laplacian_comp_add_right
    (RadialBasis.euclideanMonomial D α) (-x₀)) x₀, add_neg_cancel,
    laplacian_euclideanMonomial_zero_eq]

/-- Pure-square coordinate moment identity: when `clsSaddleMatrix f c k x xHat` has full
column rank and `2 ≤ k`, `∑ i, (x_i p)^2 * clsLaplacianWeightsA f c k x xHat i = 2`. -/
theorem clsLaplacianWeightsA_sum_sq_coord {f : ℝ → ℝ} {c : ℝ} {k D : ℕ} (hk : 2 ≤ k)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {x : ι → EuclideanSpace ℝ (Fin D)} {xHat : κ → EuclideanSpace ℝ (Fin D)}
    (hM : Function.Injective (clsSaddleMatrix f c k x xHat).mulVec) (p : Fin D) :
    ∑ i, (x i p) ^ 2 * clsLaplacianWeightsA f c k x xHat i = 2 := by
  let α : NonconstMonomial D k := ⟨⟨fun j ↦ if j = p then 2 else 0, by simp [hk]⟩, by
    intro h0; have := congrFun h0 p; simp at this⟩
  have hmom := clsLaplacianWeightsA_poly_moment hM α
  rw [laplacian_euclideanMonomial_zero_eq] at hmom
  split_ifs at hmom with h
  · have hsum : (∑ i, clsPolyMatrix D k x i α * clsLaplacianWeightsA f c k x xHat i) =
        ∑ i, (x i p) ^ 2 * clsLaplacianWeightsA f c k x xHat i :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [clsPolyMatrix_apply, RadialBasis.euclideanMonomial_def]; dsimp [α]; simp [sq]
    exact hsum.symm.trans hmom
  · exact False.elim (h ⟨p, rfl⟩)

/-- In 2D with linear polynomial basis (`k = 1`, `l = 2`), every non-constant monomial moment
$\sum_i P_\alpha(\mathbf{x}_i) w_{A, i}$ vanishes (Section 3.1, lines 540–541). -/
theorem clsLaplacianWeightsA_two_one_moment {f : ℝ → ℝ} {c : ℝ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    {x : ι → EuclideanSpace ℝ (Fin 2)} {xHat : κ → EuclideanSpace ℝ (Fin 2)}
    (hM : Function.Injective (clsSaddleMatrix f c 1 x xHat).mulVec)
    (α : NonconstMonomial 2 1) :
    ∑ i, clsPolyMatrix 2 1 x i α * clsLaplacianWeightsA f c 1 x xHat i = 0 := by
  rw [clsLaplacianWeightsA_poly_moment hM α, laplacian_euclideanMonomial_zero_eq]
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    have hdeg := α.1.2
    rw [hp] at hdeg
    fin_cases p <;> simp at hdeg
  · rfl

/-- In 2D with quadratic polynomial basis (`k = 2`, `l = 5`), the origin Laplacians of the five
basis monomials $x, y, x^2, xy, y^2$ equal `0, 0, 2, 0, 2` respectively (Section 3.1,
lines 574–578). -/
theorem laplacian_euclideanMonomial_two_two_basis :
    Δ (RadialBasis.euclideanMonomial 2 ![1, 0]) 0 = 0 ∧
      Δ (RadialBasis.euclideanMonomial 2 ![0, 1]) 0 = 0 ∧
      Δ (RadialBasis.euclideanMonomial 2 ![2, 0]) 0 = 2 ∧
      Δ (RadialBasis.euclideanMonomial 2 ![1, 1]) 0 = 0 ∧
      Δ (RadialBasis.euclideanMonomial 2 ![0, 2]) 0 = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact RadialBasis.laplacian_euclideanMonomial_zero (d := 2) (α := ![1, 0]) (by decide)
  · exact RadialBasis.laplacian_euclideanMonomial_zero (d := 2) (α := ![0, 1]) (by decide)
  · have h : RadialBasis.euclideanMonomial 2 ![2, 0] = fun z : EuclideanSpace ℝ (Fin 2) ↦
        z 0 * z 0 := funext fun z ↦ by simp [RadialBasis.euclideanMonomial_def, sq]
    rw [h, laplacian_coord_mul_coord_zero 0 0]; simp
  · have h : RadialBasis.euclideanMonomial 2 ![1, 1] = fun z : EuclideanSpace ℝ (Fin 2) ↦
        z 0 * z 1 := funext fun z ↦ by simp [RadialBasis.euclideanMonomial_def]
    rw [h, laplacian_coord_mul_coord_zero 0 1]; simp
  · have h : RadialBasis.euclideanMonomial 2 ![0, 2] = fun z : EuclideanSpace ℝ (Fin 2) ↦
        z 1 * z 1 := funext fun z ↦ by simp [RadialBasis.euclideanMonomial_def, sq]
    rw [h, laplacian_coord_mul_coord_zero 1 1]; simp

/-- Exact coefficient recovery for `CLS-GSP` on any function in the constrained modified-RBF +
nonconstant-polynomial trial space satisfying `(clsPolyMatrix D k xHat)ᵀ *ᵥ lam₀ = 0`. -/
theorem clsCoeffs_eq_of_injective {f : ℝ → ℝ} {c : ℝ} {k D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    {x : ι → EuclideanSpace ℝ (Fin D)} {xHat : κ → EuclideanSpace ℝ (Fin D)}
    (hM : Function.Injective (clsSaddleMatrix f c k x xHat).mulVec)
    (lam₀ : κ → ℝ) (mu₀ : NonconstMonomial D k → ℝ)
    (hcon : (clsPolyMatrix D k xHat)ᵀ *ᵥ lam₀ = 0)
    (u : EuclideanSpace ℝ (Fin D) → ℝ)
    (hu : ∀ i, u (x i) - u 0 = ∑ m, lam₀ m * clsGspBasis f c (xHat m) (x i) +
      ∑ α, mu₀ α * RadialBasis.euclideanMonomial D α.1.1 (x i)) :
    clsCoeffs f c k x xHat u = Sum.elim lam₀ mu₀ := by
  rw [clsCoeffs_def]
  refine mulVec_pinv_eq_of_injective hM ?_
  ext s; cases s with
  | inl i =>
    simp only [clsSaddleMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_inl, Pi.add_apply,
      Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [hu i]
    simp only [Matrix.mulVec, dotProduct, clsPsiMatrix_apply, clsPolyMatrix_apply,
      mul_comm _ (lam₀ _), mul_comm _ (mu₀ _)]
  | inr α =>
    simp only [clsSaddleMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_inr,
      Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, Pi.zero_apply, add_zero]
    exact congrFun hcon α

/-- Exact function reproduction for `CLS-GSP` on any function in the constrained modified-RBF +
nonconstant-polynomial trial space. -/
theorem clsReconstruct_eq_of_injective {f : ℝ → ℝ} {c : ℝ} {k D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    {x : ι → EuclideanSpace ℝ (Fin D)} {xHat : κ → EuclideanSpace ℝ (Fin D)}
    (hM : Function.Injective (clsSaddleMatrix f c k x xHat).mulVec)
    (lam₀ : κ → ℝ) (mu₀ : NonconstMonomial D k → ℝ)
    (hcon : (clsPolyMatrix D k xHat)ᵀ *ᵥ lam₀ = 0)
    (u : EuclideanSpace ℝ (Fin D) → ℝ)
    (hu : ∀ z, u z - u 0 = ∑ m, lam₀ m * clsGspBasis f c (xHat m) z +
      ∑ α, mu₀ α * RadialBasis.euclideanMonomial D α.1.1 z) :
    ∀ z, clsReconstruct f c k x xHat u z = u z := by
  intro z
  rw [clsReconstruct_def, clsCoeffs_eq_of_injective hM lam₀ mu₀ hcon u (fun i ↦ hu (x i))]
  simp only [Sum.elim_inl, Sum.elim_inr]
  linarith [hu z]

/-- Exact linear-operator reproduction for `CLS-GSP` on any function in the constrained trial
space. -/
theorem clsOperatorApprox_eq_of_injective {f : ℝ → ℝ} {c : ℝ} {k D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    {x : ι → EuclideanSpace ℝ (Fin D)} {xHat : κ → EuclideanSpace ℝ (Fin D)}
    (hM : Function.Injective (clsSaddleMatrix f c k x xHat).mulVec)
    (lam₀ : κ → ℝ) (mu₀ : NonconstMonomial D k → ℝ)
    (hcon : (clsPolyMatrix D k xHat)ᵀ *ᵥ lam₀ = 0)
    (Lψ : κ → ℝ) (LP : NonconstMonomial D k → ℝ)
    (u : EuclideanSpace ℝ (Fin D) → ℝ)
    (hu : ∀ i, u (x i) - u 0 = ∑ m, lam₀ m * clsGspBasis f c (xHat m) (x i) +
      ∑ α, mu₀ α * RadialBasis.euclideanMonomial D α.1.1 (x i)) :
    clsOperatorApprox f c k x xHat Lψ LP u = ∑ m, lam₀ m * Lψ m + ∑ α, mu₀ α * LP α := by
  rw [clsOperatorApprox_def, clsCoeffs_eq_of_injective hM lam₀ mu₀ hcon u hu]
  simp only [Sum.elim_inl, Sum.elim_inr]

/-- Exact Laplacian reproduction at `0` for `CLS-GSP` on any $C^2$ function in the constrained
modified-RBF + nonconstant-polynomial trial space. -/
theorem clsLaplacianApprox_eq_of_injective {D : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) {c : ℝ} (hc : 0 ≤ c) (k : ℕ) {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    {x : ι → EuclideanSpace ℝ (Fin D)} {xHat : κ → EuclideanSpace ℝ (Fin D)}
    (hM : Function.Injective (clsSaddleMatrix f c k x xHat).mulVec)
    (lam₀ : κ → ℝ) (mu₀ : NonconstMonomial D k → ℝ)
    (hcon : (clsPolyMatrix D k xHat)ᵀ *ᵥ lam₀ = 0)
    (u : EuclideanSpace ℝ (Fin D) → ℝ)
    (hu : ∀ z, u z = u 0 + ∑ m, lam₀ m * clsGspBasis f c (xHat m) z +
      ∑ α, mu₀ α * RadialBasis.euclideanMonomial D α.1.1 z) :
    clsLaplacianApprox f c k x xHat u = Δ u 0 := by
  have hrec : clsReconstruct f c k x xHat u = u :=
    funext (clsReconstruct_eq_of_injective hM lam₀ mu₀ hcon u (fun z ↦ by rw [hu z]; ring))
  rw [clsLaplacianApprox_eq_clsReconstruct_laplacian hf hc k x xHat u, hrec]

private lemma polySubspace_sub_zero_eq {D k : ℕ} {p : EuclideanSpace ℝ (Fin D) → ℝ}
    (hp : p ∈ RadialBasis.euclideanPolySubspace D k) :
    ∃ mu₀ : NonconstMonomial D k → ℝ, ∀ z,
      p z - p 0 = ∑ α : NonconstMonomial D k, mu₀ α * RadialBasis.euclideanMonomial D α.1.1 z := by
  let coeffs : MvPolynomial.PrincipalLattice D k → ℝ :=
    (RadialBasis.euclideanPolyBasis D k).repr ⟨p, hp⟩
  refine ⟨fun α ↦ coeffs α.1, fun z ↦ ?_⟩
  let α₀ : MvPolynomial.PrincipalLattice D k := ⟨0, by simp⟩
  have hsplit : ∀ y, p y = coeffs α₀ * RadialBasis.euclideanMonomial D 0 y +
      ∑ α : NonconstMonomial D k, coeffs α.1 * RadialBasis.euclideanMonomial D α.1.1 y := by
    intro y
    rw [euclideanPolySubspace_eq_sum hp y,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α₀)]
    congr 1
    refine Finset.sum_bij
      (fun α hα ↦ ⟨α, Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hα).1⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ by simpa using Subtype.mk.inj h)
      (fun β _ ↦ ⟨β.1, Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mp β.2, Finset.mem_univ _⟩,
        rfl⟩)
      (fun _ _ ↦ rfl)
  have hsum0 : (∑ α : NonconstMonomial D k,
      coeffs α.1 * RadialBasis.euclideanMonomial D α.1.1 0) = 0 := by
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    obtain ⟨j, hj⟩ := Function.ne_iff.mp α.2
    have hprod : RadialBasis.euclideanMonomial D α.1.1 0 = 0 := by
      rw [RadialBasis.euclideanMonomial_def]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_pow hj])
    rw [hprod, mul_zero]
  have h0 : p 0 = coeffs α₀ := by
    have h := hsplit 0
    rw [hsum0, add_zero] at h
    have h1 : RadialBasis.euclideanMonomial D 0 0 = 1 := by
      simp [RadialBasis.euclideanMonomial_def]
    rwa [h1, mul_one] at h
  rw [hsplit z, h0]
  simp [α₀, RadialBasis.euclideanMonomial_def]

/-- Exact reconstruction of every multivariate polynomial `p ∈ euclideanPolySubspace D k` by
`clsReconstruct` whenever `clsSaddleMatrix f c k x xHat` has full column rank. -/
theorem clsReconstruct_eq_of_mem_euclideanPolySubspace {f : ℝ → ℝ} {c : ℝ} {k D : ℕ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {x : ι → EuclideanSpace ℝ (Fin D)} {xHat : κ → EuclideanSpace ℝ (Fin D)}
    (hM : Function.Injective (clsSaddleMatrix f c k x xHat).mulVec)
    {p : EuclideanSpace ℝ (Fin D) → ℝ} (hp : p ∈ RadialBasis.euclideanPolySubspace D k) :
    ∀ z, clsReconstruct f c k x xHat p z = p z := by
  obtain ⟨mu₀, hmu⟩ := polySubspace_sub_zero_eq hp
  exact clsReconstruct_eq_of_injective hM 0 mu₀ (Matrix.mulVec_zero _) p (fun z ↦ by
    simp [hmu z])

/-- Exact Laplacian reproduction at `0` for every multivariate polynomial
`p ∈ euclideanPolySubspace D k` whenever `clsSaddleMatrix f c k x xHat` has full column rank. -/
theorem clsLaplacianApprox_eq_of_mem_euclideanPolySubspace {D : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) {c : ℝ} (hc : 0 ≤ c) (k : ℕ) {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    {x : ι → EuclideanSpace ℝ (Fin D)} {xHat : κ → EuclideanSpace ℝ (Fin D)}
    (hM : Function.Injective (clsSaddleMatrix f c k x xHat).mulVec)
    {p : EuclideanSpace ℝ (Fin D) → ℝ} (hp : p ∈ RadialBasis.euclideanPolySubspace D k) :
    clsLaplacianApprox f c k x xHat p = Δ p 0 := by
  obtain ⟨mu₀, hmu⟩ := polySubspace_sub_zero_eq hp
  exact clsLaplacianApprox_eq_of_injective hf hc k hM 0 mu₀ (Matrix.mulVec_zero _) p (fun z ↦ by
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    linarith [hmu z])

/-- **General-center exact polynomial Laplacian reproduction**: around any evaluation center `x₀`,
if `clsSaddleMatrixAt f c k x₀ x xHat` has full column rank, then `clsLaplacianApproxAt` reproduces
`Δ p x₀` with zero error for every multivariate polynomial `p` of total degree `≤ k`. -/
theorem clsLaplacianApproxAt_eq_of_mem_euclideanPolySubspace {D : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) {c : ℝ} (hc : 0 ≤ c) (k : ℕ) {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x₀ : EuclideanSpace ℝ (Fin D)) {x : ι → EuclideanSpace ℝ (Fin D)}
    {xHat : κ → EuclideanSpace ℝ (Fin D)}
    (hM : Function.Injective (clsSaddleMatrixAt f c k x₀ x xHat).mulVec)
    {p : EuclideanSpace ℝ (Fin D) → ℝ} (hp : p ∈ RadialBasis.euclideanPolySubspace D k) :
    clsLaplacianApproxAt f c k x₀ x xHat p = Δ p x₀ := by
  rw [clsLaplacianApproxAt_eq_shift]
  have hM' : Function.Injective
      (clsSaddleMatrix f c k (fun i ↦ x i - x₀) (fun m ↦ xHat m - x₀)).mulVec := by
    have heq : clsSaddleMatrixAt f c k x₀ x xHat =
        clsSaddleMatrix f c k (fun i ↦ x i - x₀) (fun m ↦ xHat m - x₀) := by
      have hpsi : clsPsiMatrixAt f c x₀ x xHat =
          clsPsiMatrix f c (fun i ↦ x i - x₀) (fun m ↦ xHat m - x₀) := by
        ext i m
        rw [clsPsiMatrixAt_apply, clsPsiMatrix_apply]
        exact clsGspBasisAt_eq_shift f c x₀ (xHat m) (x i)
      have hp1 : clsPolyMatrixAt D k x₀ x = clsPolyMatrix D k (fun i ↦ x i - x₀) := by
        ext i α; simp [clsPolyMatrixAt_apply, clsPolyMatrix_apply, RadialBasis.centeredMonomial_def]
      have hp2 : clsPolyMatrixAt D k x₀ xHat = clsPolyMatrix D k (fun m ↦ xHat m - x₀) := by
        ext m α; simp [clsPolyMatrixAt_apply, clsPolyMatrix_apply, RadialBasis.centeredMonomial_def]
      rw [clsSaddleMatrixAt_def, clsSaddleMatrix_def, hpsi, hp1, hp2]
    rwa [← heq]
  have hp' : (fun z ↦ p (z + x₀)) ∈ RadialBasis.euclideanPolySubspace D k :=
    RadialBasis.comp_linearMap_add_mem_euclideanPolySubspace hp LinearMap.id x₀
  rw [clsLaplacianApprox_eq_of_mem_euclideanPolySubspace hf hc k hM' hp']
  have htr := congrFun (TauCeti.laplacian_comp_add_right p x₀) 0
  simp only [zero_add] at htr
  exact htr

end ClsGspReproduction

end Papers.arxiv_2407_06467
