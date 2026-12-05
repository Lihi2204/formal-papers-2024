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
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2407_06467.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.MvPolynomial.Laplacian

/-!
# LS-GSP and CLS-GSP Saddle-Point Systems, Reconstructions, and Operator Weights

Saddle-point block matrices, local reconstructions, hard center interpolation, primal-dual operator
weights, and general-center translation invariance for Ying, Chu, and Leung (`arXiv:2407.06467`,
Sections 2 and 3.1).

## Main declarations

* `lsRbfMatrix`, `fullPolyMatrix`, `lsSaddleMatrix`, `lsCoeffs`, `lsReconstruct`,
  `lsOperatorWeights`, `lsOperatorApprox`, `lsOperatorApprox_eq_sum_weights`: unconstrained
  `LS-GSP` system and primal-dual weight equivalence.
* `clsPsiMatrix`, `clsPolyMatrix`, `clsSaddleMatrix`, `clsCoeffs`, `clsReconstruct`,
  `clsReconstruct_zero`, `clsReconstruct_eq_eliminated_lsReconstruct`, `clsOperatorWeights`,
  `clsWeightsA`, `clsWeightsB`, `clsOperatorApprox`, `clsOperatorApprox_eq_sum_weights`,
  `clsLaplacianWeights`, `clsLaplacianWeightsA`, `clsLaplacianWeightsB`, `clsLaplacianApprox`,
  `clsLaplacianApprox_eq_clsReconstruct_laplacian`: constrained `CLS-GSP` system and primal-dual
  Laplacian formulation.
* `clsReconstructAt`, `clsReconstructAt_self`, `clsPsiMatrixAt`, `clsPolyMatrixAt`,
  `clsSaddleMatrixAt`, `clsLaplacianWeightsAt`, `clsLaplacianApproxAt`,
  `clsLaplacianApproxAt_eq_shift`, `clsLaplacianApproxAt_eq_clsReconstructAt_laplacian`:
  general-center `CLS-GSP` discretization around arbitrary `x₀`.

## Source correspondence

`yinchuleu24_NoFormat.tex`:
* : `lsRbfMatrix`, `fullPolyMatrix`,
  `lsSaddleMatrix`, `lsCoeffs`, `lsReconstruct`, `lsOperatorWeights`, `lsOperatorApprox`,
  `lsOperatorApprox_eq_sum_weights`.
* : `clsPsiMatrix`, `clsPolyMatrix`, `clsSaddleMatrix`, `clsCoeffs`,
  `clsReconstruct`, `clsReconstruct_zero`, `clsReconstruct_eq_eliminated_lsReconstruct`,
  `clsOperatorWeights`, `clsOperatorApprox`, `clsOperatorApprox_eq_sum_weights`.
* : `clsLaplacianWeights`,
  `clsLaplacianWeightsA`, `clsLaplacianWeightsB`, `clsLaplacianApprox`,
  `clsLaplacianApprox_eq_clsReconstruct_laplacian`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Section 3.2 asymptotic scaling.
-/

public section

open Function Matrix Set Filter Topology InnerProductSpace Laplacian
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2407_06467

/-! ### 1. LS-GSP Matrices, Reconstruction, and Primal-Dual Operator Weights -/

section LsGsp

private lemma sum_pinv_mulVec_dotProduct {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) ℝ) (u₀ : m₁ → ℝ) (r₁ : n₁ → ℝ) (r₂ : n₂ → ℝ) :
    ∑ j : n₁, (M.pinv *ᵥ Sum.elim u₀ 0) (Sum.inl j) * r₁ j +
      ∑ α : n₂, (M.pinv *ᵥ Sum.elim u₀ 0) (Sum.inr α) * r₂ α =
    ∑ i : m₁, (Mᵀ.pinv *ᵥ Sum.elim r₁ r₂) (Sum.inl i) * u₀ i := by
  classical
  have h1 : ∑ j : n₁, (M.pinv *ᵥ Sum.elim u₀ 0) (Sum.inl j) * r₁ j +
      ∑ α : n₂, (M.pinv *ᵥ Sum.elim u₀ 0) (Sum.inr α) * r₂ α =
      (M.pinv *ᵥ Sum.elim u₀ 0) ⬝ᵥ Sum.elim r₁ r₂ := by simp [dotProduct, Fintype.sum_sum_type]
  have h2 : (M.pinv *ᵥ Sum.elim u₀ 0) ⬝ᵥ Sum.elim r₁ r₂ =
      (Mᵀ.pinv *ᵥ Sum.elim r₁ r₂) ⬝ᵥ Sum.elim u₀ 0 := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hpinv : M.pinvᵀ = Mᵀ.pinv := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.pinv_conjTranspose M).symm
    rw [hpinv]
  have h3 : (Mᵀ.pinv *ᵥ Sum.elim r₁ r₂) ⬝ᵥ Sum.elim u₀ 0 =
      ∑ i : m₁, (Mᵀ.pinv *ᵥ Sum.elim r₁ r₂) (Sum.inl i) * u₀ i := by
    simp [dotProduct, Fintype.sum_sum_type]
  exact h1.trans (h2.trans h3)

/-- The rectangular RBF evaluation matrix
$\Phi_{i, m} = f(c \|\mathbf{x}_i - \hat{\mathbf{x}}_m\|^2)$. -/
noncomputable def lsRbfMatrix (f : ℝ → ℝ) (c : ℝ) {D : ℕ} {ι κ : Type*}
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D)) : Matrix ι κ ℝ :=
  Matrix.of fun i m ↦ radialSqKernel f c (x i) (xHat m)

/-- Definitional formula for `lsRbfMatrix`. -/
theorem lsRbfMatrix_def (f : ℝ → ℝ) (c : ℝ) {D : ℕ} {ι κ : Type*}
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D)) :
    lsRbfMatrix f c x xHat = Matrix.of fun i m ↦ radialSqKernel f c (x i) (xHat m) := by rfl

/-- Entry formula for `lsRbfMatrix`. -/
@[simp, grind =] theorem lsRbfMatrix_apply (f : ℝ → ℝ) (c : ℝ) {D : ℕ} {ι κ : Type*}
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D)) (i : ι) (m : κ) :
    lsRbfMatrix f c x xHat i m = radialSqKernel f c (x i) (xHat m) := by rfl

/-- The full multivariate polynomial evaluation matrix
$P_{\mathrm{full}, i, \alpha} = \mathbf{x}_i^\alpha$ including the constant monomial $1$. -/
def fullPolyMatrix (D k : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin D)) :
    Matrix ι (MvPolynomial.PrincipalLattice D k) ℝ := RadialBasis.polyEvalMatrix D k x

/-- Definitional formula for `fullPolyMatrix`. -/
theorem fullPolyMatrix_def (D k : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin D)) :
    fullPolyMatrix D k x = RadialBasis.polyEvalMatrix D k x := by rfl

/-- Entry formula for `fullPolyMatrix`. -/
@[simp, grind =] theorem fullPolyMatrix_apply (D k : ℕ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin D)) (i : ι) (α : MvPolynomial.PrincipalLattice D k) :
    fullPolyMatrix D k x i α = RadialBasis.euclideanMonomial D α.1 (x i) := by rfl

/-- The unconstrained LS-GSP rectangular saddle-point block matrix. -/
noncomputable def lsSaddleMatrix (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D)) :
    Matrix (ι ⊕ MvPolynomial.PrincipalLattice D k) (κ ⊕ MvPolynomial.PrincipalLattice D k) ℝ :=
  Matrix.fromBlocks (lsRbfMatrix f c x xHat) (fullPolyMatrix D k x) (fullPolyMatrix D k xHat)ᵀ 0

/-- Definitional formula for `lsSaddleMatrix`. -/
theorem lsSaddleMatrix_def (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D)) :
    lsSaddleMatrix f c k x xHat = Matrix.fromBlocks
      (lsRbfMatrix f c x xHat) (fullPolyMatrix D k x) (fullPolyMatrix D k xHat)ᵀ 0 := by rfl

/-- Least-squares coefficient vector $(\boldsymbol{\lambda}, \boldsymbol{\mu})$ for
`lsSaddleMatrix`. -/
noncomputable def lsCoeffs (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (u : EuclideanSpace ℝ (Fin D) → ℝ) : κ ⊕ MvPolynomial.PrincipalLattice D k → ℝ :=
  (lsSaddleMatrix f c k x xHat).pinv *ᵥ Sum.elim (fun i ↦ u (x i)) 0

/-- Definitional formula for `lsCoeffs`. -/
theorem lsCoeffs_def (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (u : EuclideanSpace ℝ (Fin D) → ℝ) : lsCoeffs f c k x xHat u =
      (lsSaddleMatrix f c k x xHat).pinv *ᵥ Sum.elim (fun i ↦ u (x i)) 0 := by rfl

/-- The unconstrained LS-GSP local function reconstruction. -/
noncomputable def lsReconstruct (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (u : EuclideanSpace ℝ (Fin D) → ℝ) (z : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ m, lsCoeffs f c k x xHat u (Sum.inl m) * radialSqKernel f c z (xHat m) +
    ∑ α, lsCoeffs f c k x xHat u (Sum.inr α) * RadialBasis.euclideanMonomial D α.1 z

/-- Definitional formula for `lsReconstruct`. -/
theorem lsReconstruct_def (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (u : EuclideanSpace ℝ (Fin D) → ℝ) (z : EuclideanSpace ℝ (Fin D)) :
    lsReconstruct f c k x xHat u z =
      ∑ m, lsCoeffs f c k x xHat u (Sum.inl m) * radialSqKernel f c z (xHat m) +
        ∑ α, lsCoeffs f c k x xHat u (Sum.inr α) *
          RadialBasis.euclideanMonomial D α.1 z := by rfl

/-- Dual operator weights `(lsSaddleMatrix f c k x xHat)ᵀ.pinv *ᵥ Sum.elim Lφ LP` in
LS-GSP. -/
noncomputable def lsOperatorWeights (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (Lφ : κ → ℝ) (LP : MvPolynomial.PrincipalLattice D k → ℝ) :
    ι ⊕ MvPolynomial.PrincipalLattice D k → ℝ :=
  (lsSaddleMatrix f c k x xHat)ᵀ.pinv *ᵥ Sum.elim Lφ LP

/-- Definitional formula for `lsOperatorWeights`. -/
theorem lsOperatorWeights_def (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (Lφ : κ → ℝ) (LP : MvPolynomial.PrincipalLattice D k → ℝ) :
    lsOperatorWeights f c k x xHat Lφ LP =
      (lsSaddleMatrix f c k x xHat)ᵀ.pinv *ᵥ Sum.elim Lφ LP := by rfl

/-- Primal LS-GSP operator approximation
$\sum_m \lambda_m (L\phi)_m + \sum_\alpha \mu_\alpha (LP)_\alpha$. -/
noncomputable def lsOperatorApprox (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (Lφ : κ → ℝ) (LP : MvPolynomial.PrincipalLattice D k → ℝ)
    (u : EuclideanSpace ℝ (Fin D) → ℝ) : ℝ :=
  ∑ m, lsCoeffs f c k x xHat u (Sum.inl m) * Lφ m +
    ∑ α, lsCoeffs f c k x xHat u (Sum.inr α) * LP α

/-- Definitional formula for `lsOperatorApprox`. -/
theorem lsOperatorApprox_def (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (Lφ : κ → ℝ) (LP : MvPolynomial.PrincipalLattice D k → ℝ)
    (u : EuclideanSpace ℝ (Fin D) → ℝ) : lsOperatorApprox f c k x xHat Lφ LP u =
      ∑ m, lsCoeffs f c k x xHat u (Sum.inl m) * Lφ m +
        ∑ α, lsCoeffs f c k x xHat u (Sum.inr α) * LP α := by rfl

/-- **Primal-dual equivalence for LS-GSP**:
$\sum_m \lambda_m (L\phi)_m + \sum_\alpha \mu_\alpha (LP)_\alpha = \sum_i w_i u(\mathbf{x}_i)$. -/
theorem lsOperatorApprox_eq_sum_weights (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (Lφ : κ → ℝ) (LP : MvPolynomial.PrincipalLattice D k → ℝ)
    (u : EuclideanSpace ℝ (Fin D) → ℝ) : lsOperatorApprox f c k x xHat Lφ LP u =
      ∑ i, lsOperatorWeights f c k x xHat Lφ LP (Sum.inl i) * u (x i) :=
  sum_pinv_mulVec_dotProduct (lsSaddleMatrix f c k x xHat) (fun i ↦ u (x i)) Lφ LP

end LsGsp

/-! ### 2. CLS-GSP Matrices, Hard Center Interpolation, and Laplacian Weights -/

section ClsGsp

/-- The modified CLS-GSP basis matrix $\Psi_{i, m} = \psi_m(\mathbf{x}_i)$ centered at `0`. -/
noncomputable def clsPsiMatrix (f : ℝ → ℝ) (c : ℝ) {D : ℕ} {ι κ : Type*}
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D)) : Matrix ι κ ℝ :=
  Matrix.of fun i m ↦ clsGspBasis f c (xHat m) (x i)

/-- Definitional formula for `clsPsiMatrix`. -/
theorem clsPsiMatrix_def (f : ℝ → ℝ) (c : ℝ) {D : ℕ} {ι κ : Type*}
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D)) :
    clsPsiMatrix f c x xHat = Matrix.of fun i m ↦ clsGspBasis f c (xHat m) (x i) := by rfl

/-- Entry formula for `clsPsiMatrix`. -/
@[simp, grind =] theorem clsPsiMatrix_apply (f : ℝ → ℝ) (c : ℝ) {D : ℕ} {ι κ : Type*}
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D)) (i : ι) (m : κ) :
    clsPsiMatrix f c x xHat i m = clsGspBasis f c (xHat m) (x i) := by rfl

/-- The non-constant multivariate polynomial evaluation matrix
$P_{i, \alpha} = \mathbf{x}_i^\alpha$ for $\alpha : \mathrm{NonconstMonomial}\ D\ k$. -/
def clsPolyMatrix (D k : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin D)) :
    Matrix ι (NonconstMonomial D k) ℝ :=
  Matrix.of fun i α ↦ RadialBasis.euclideanMonomial D α.1.1 (x i)

/-- Definitional formula for `clsPolyMatrix`. -/
theorem clsPolyMatrix_def (D k : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin D)) :
    clsPolyMatrix D k x =
      Matrix.of fun i α ↦ RadialBasis.euclideanMonomial D α.1.1 (x i) := by rfl

/-- Entry formula for `clsPolyMatrix`. -/
@[simp, grind =] theorem clsPolyMatrix_apply (D k : ℕ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin D)) (i : ι) (α : NonconstMonomial D k) :
    clsPolyMatrix D k x i α = RadialBasis.euclideanMonomial D α.1.1 (x i) := by rfl

/-- The constrained CLS-GSP rectangular saddle-point block matrix
$\begin{pmatrix} \boldsymbol{\Psi} & \mathbf{P} \\
\hat{\mathbf{P}}^T & \mathbf{0} \end{pmatrix}$. -/
noncomputable def clsSaddleMatrix (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D)) :
    Matrix (ι ⊕ NonconstMonomial D k) (κ ⊕ NonconstMonomial D k) ℝ :=
  Matrix.fromBlocks (clsPsiMatrix f c x xHat) (clsPolyMatrix D k x) (clsPolyMatrix D k xHat)ᵀ 0

/-- Definitional formula for `clsSaddleMatrix`. -/
theorem clsSaddleMatrix_def (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D)) :
    clsSaddleMatrix f c k x xHat = Matrix.fromBlocks
      (clsPsiMatrix f c x xHat) (clsPolyMatrix D k x) (clsPolyMatrix D k xHat)ᵀ 0 := by rfl

/-- Least-squares coefficient vector $(\boldsymbol{\lambda}, \boldsymbol{\mu})$ in CLS-GSP. -/
noncomputable def clsCoeffs (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (u : EuclideanSpace ℝ (Fin D) → ℝ) : κ ⊕ NonconstMonomial D k → ℝ :=
  (clsSaddleMatrix f c k x xHat).pinv *ᵥ Sum.elim (fun i ↦ u (x i) - u 0) 0

/-- Definitional formula for `clsCoeffs`. -/
theorem clsCoeffs_def (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (u : EuclideanSpace ℝ (Fin D) → ℝ) : clsCoeffs f c k x xHat u =
      (clsSaddleMatrix f c k x xHat).pinv *ᵥ Sum.elim (fun i ↦ u (x i) - u 0) 0 := by rfl

/-- The constrained CLS-GSP local function reconstruction
$u_c(\mathbf{z}) = u(\mathbf{0}) + \sum_m \lambda_m \psi_m(\mathbf{z}) +
\sum_\alpha \mu_\alpha \mathbf{z}^\alpha$. -/
noncomputable def clsReconstruct (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (u : EuclideanSpace ℝ (Fin D) → ℝ) (z : EuclideanSpace ℝ (Fin D)) : ℝ :=
  u 0 + ∑ m, clsCoeffs f c k x xHat u (Sum.inl m) * clsGspBasis f c (xHat m) z +
    ∑ α : NonconstMonomial D k,
      clsCoeffs f c k x xHat u (Sum.inr α) * RadialBasis.euclideanMonomial D α.1.1 z

/-- Definitional formula for `clsReconstruct`. -/
theorem clsReconstruct_def (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (u : EuclideanSpace ℝ (Fin D) → ℝ) (z : EuclideanSpace ℝ (Fin D)) :
    clsReconstruct f c k x xHat u z =
      u 0 + ∑ m, clsCoeffs f c k x xHat u (Sum.inl m) * clsGspBasis f c (xHat m) z +
        ∑ α : NonconstMonomial D k,
          clsCoeffs f c k x xHat u (Sum.inr α) *
            RadialBasis.euclideanMonomial D α.1.1 z := by rfl

/-- **Unconditional hard center interpolation**: `clsReconstruct f c k x xHat u 0 = u 0`. -/
@[simp] theorem clsReconstruct_zero (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (u : EuclideanSpace ℝ (Fin D) → ℝ) :
    clsReconstruct f c k x xHat u 0 = u 0 := by simp [clsReconstruct_def]

/-- **Algebraic elimination of the constant mode $\mu_0$** (Section 2.2):
for any coefficients $\boldsymbol{\lambda}, \boldsymbol{\mu}$, setting
$\mu_0 = u(\mathbf{0}) - \sum_m \lambda_m f(c \|\hat{\mathbf{x}}_m\|^2)$ turns the full
RBF-polynomial expansion into `u(0) + ∑ m, λ m * clsGspBasis f c (xHat m) z + ∑ α, μ α * z^α`. -/
theorem clsReconstruct_eq_eliminated_lsReconstruct (f : ℝ → ℝ) (c : ℝ) (k D : ℕ) {κ : Type*}
    [Fintype κ] (xHat : κ → EuclideanSpace ℝ (Fin D)) (u₀ : ℝ)
    (lam : κ → ℝ) (mu : NonconstMonomial D k → ℝ) (z : EuclideanSpace ℝ (Fin D)) :
    let mu₀ : ℝ := u₀ - ∑ m, lam m * radialSqKernel f c 0 (xHat m)
    (∑ m, lam m * radialSqKernel f c z (xHat m) + mu₀ +
      ∑ α : NonconstMonomial D k, mu α * RadialBasis.euclideanMonomial D α.1.1 z) =
    u₀ + ∑ m, lam m * clsGspBasis f c (xHat m) z +
      ∑ α : NonconstMonomial D k, mu α * RadialBasis.euclideanMonomial D α.1.1 z := by
  intro mu₀
  simp only [mu₀, clsGspBasis_def, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Dual operator weight vector `(clsSaddleMatrix f c k x xHat)ᵀ.pinv *ᵥ Sum.elim Lψ LP`. -/
noncomputable def clsOperatorWeights (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (Lψ : κ → ℝ) (LP : NonconstMonomial D k → ℝ) : ι ⊕ NonconstMonomial D k → ℝ :=
  (clsSaddleMatrix f c k x xHat)ᵀ.pinv *ᵥ Sum.elim Lψ LP

/-- Definitional formula for `clsOperatorWeights`. -/
theorem clsOperatorWeights_def (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (Lψ : κ → ℝ) (LP : NonconstMonomial D k → ℝ) :
    clsOperatorWeights f c k x xHat Lψ LP =
      (clsSaddleMatrix f c k x xHat)ᵀ.pinv *ᵥ Sum.elim Lψ LP := by rfl

/-- Sample-point operator weights $\mathbf{w}_A$ extracted from `clsOperatorWeights`. -/
noncomputable def clsWeightsA (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (Lψ : κ → ℝ) (LP : NonconstMonomial D k → ℝ) (i : ι) : ℝ :=
  clsOperatorWeights f c k x xHat Lψ LP (Sum.inl i)

/-- Definitional formula for `clsWeightsA`. -/
theorem clsWeightsA_def (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (Lψ : κ → ℝ) (LP : NonconstMonomial D k → ℝ) (i : ι) :
    clsWeightsA f c k x xHat Lψ LP i = clsOperatorWeights f c k x xHat Lψ LP (Sum.inl i) := by rfl

/-- Polynomial-block dual multipliers $\mathbf{w}_B$ extracted from `clsOperatorWeights`. -/
noncomputable def clsWeightsB (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (Lψ : κ → ℝ) (LP : NonconstMonomial D k → ℝ) (α : NonconstMonomial D k) : ℝ :=
  clsOperatorWeights f c k x xHat Lψ LP (Sum.inr α)

/-- Definitional formula for `clsWeightsB`. -/
theorem clsWeightsB_def (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (Lψ : κ → ℝ) (LP : NonconstMonomial D k → ℝ) (α : NonconstMonomial D k) :
    clsWeightsB f c k x xHat Lψ LP α = clsOperatorWeights f c k x xHat Lψ LP (Sum.inr α) := by rfl

/-- Primal CLS-GSP operator approximation
$\sum_m \lambda_m (L\psi)_m + \sum_\alpha \mu_\alpha (LP)_\alpha$. -/
noncomputable def clsOperatorApprox (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (Lψ : κ → ℝ) (LP : NonconstMonomial D k → ℝ)
    (u : EuclideanSpace ℝ (Fin D) → ℝ) : ℝ :=
  ∑ m, clsCoeffs f c k x xHat u (Sum.inl m) * Lψ m +
    ∑ α, clsCoeffs f c k x xHat u (Sum.inr α) * LP α

/-- Definitional formula for `clsOperatorApprox`. -/
theorem clsOperatorApprox_def (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (Lψ : κ → ℝ) (LP : NonconstMonomial D k → ℝ)
    (u : EuclideanSpace ℝ (Fin D) → ℝ) : clsOperatorApprox f c k x xHat Lψ LP u =
      ∑ m, clsCoeffs f c k x xHat u (Sum.inl m) * Lψ m +
        ∑ α, clsCoeffs f c k x xHat u (Sum.inr α) * LP α := by rfl

/-- **Primal-dual equivalence for CLS-GSP**:
$\sum_m \lambda_m (L\psi)_m + \sum_\alpha \mu_\alpha (LP)_\alpha =
\sum_i w_{A, i} (u(\mathbf{x}_i) - u(\mathbf{0}))$. -/
theorem clsOperatorApprox_eq_sum_weights (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (Lψ : κ → ℝ) (LP : NonconstMonomial D k → ℝ)
    (u : EuclideanSpace ℝ (Fin D) → ℝ) : clsOperatorApprox f c k x xHat Lψ LP u =
      ∑ i, clsWeightsA f c k x xHat Lψ LP i * (u (x i) - u 0) :=
  sum_pinv_mulVec_dotProduct (clsSaddleMatrix f c k x xHat) (fun i ↦ u (x i) - u 0) Lψ LP

/-- CLS-GSP Laplacian weight vector $\mathbf{w} = (\mathbf{w}_A, \mathbf{w}_B)$ at `0`. -/
noncomputable def clsLaplacianWeights (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D)) :
    ι ⊕ NonconstMonomial D k → ℝ :=
  clsOperatorWeights f c k x xHat (fun m ↦ Δ (clsGspBasis f c (xHat m)) 0)
    (fun α ↦ Δ (RadialBasis.euclideanMonomial D α.1.1) 0)

/-- Definitional formula for `clsLaplacianWeights`. -/
theorem clsLaplacianWeights_def (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D)) :
    clsLaplacianWeights f c k x xHat = clsOperatorWeights f c k x xHat
      (fun m ↦ Δ (clsGspBasis f c (xHat m)) 0)
      (fun α ↦ Δ (RadialBasis.euclideanMonomial D α.1.1) 0) := by rfl

/-- Sample-point Laplacian weights $\mathbf{w}_A$ at `0`. -/
noncomputable def clsLaplacianWeightsA (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D)) (i : ι) : ℝ :=
  clsWeightsA f c k x xHat (fun m ↦ Δ (clsGspBasis f c (xHat m)) 0)
    (fun α ↦ Δ (RadialBasis.euclideanMonomial D α.1.1) 0) i

/-- Definitional formula for `clsLaplacianWeightsA`. -/
theorem clsLaplacianWeightsA_def (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D)) (i : ι) :
    clsLaplacianWeightsA f c k x xHat i = clsWeightsA f c k x xHat
      (fun m ↦ Δ (clsGspBasis f c (xHat m)) 0)
      (fun α ↦ Δ (RadialBasis.euclideanMonomial D α.1.1) 0) i := by rfl

/-- Polynomial-block Laplacian multipliers $\mathbf{w}_B$ at `0`. -/
noncomputable def clsLaplacianWeightsB (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (α : NonconstMonomial D k) : ℝ :=
  clsWeightsB f c k x xHat (fun m ↦ Δ (clsGspBasis f c (xHat m)) 0)
    (fun β ↦ Δ (RadialBasis.euclideanMonomial D β.1.1) 0) α

/-- Definitional formula for `clsLaplacianWeightsB`. -/
theorem clsLaplacianWeightsB_def (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (α : NonconstMonomial D k) :
    clsLaplacianWeightsB f c k x xHat α = clsWeightsB f c k x xHat
      (fun m ↦ Δ (clsGspBasis f c (xHat m)) 0)
      (fun β ↦ Δ (RadialBasis.euclideanMonomial D β.1.1) 0) α := by rfl

/-- The CLS-GSP discrete Laplacian approximation at the origin `0`:
$\Delta_{\mathrm{CLS}} u(\mathbf{0}) =
\sum_{i \in \iota} w_{A, i} (u(\mathbf{x}_i) - u(\mathbf{0}))$. -/
noncomputable def clsLaplacianApprox (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (u : EuclideanSpace ℝ (Fin D) → ℝ) : ℝ :=
  ∑ i, clsLaplacianWeightsA f c k x xHat i * (u (x i) - u 0)

/-- Definitional formula for `clsLaplacianApprox`. -/
theorem clsLaplacianApprox_def (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (u : EuclideanSpace ℝ (Fin D) → ℝ) : clsLaplacianApprox f c k x xHat u =
      ∑ i, clsLaplacianWeightsA f c k x xHat i * (u (x i) - u 0) := by rfl

/-- **Exact consistency with the reconstruction Laplacian**: when `f ∈ C^2[0, ∞)` and `0 ≤ c`,
`clsLaplacianApprox f c k x xHat u = Δ (clsReconstruct f c k x xHat u) 0`. -/
theorem clsLaplacianApprox_eq_clsReconstruct_laplacian {D : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) {c : ℝ} (hc : 0 ≤ c) (k : ℕ) {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (u : EuclideanSpace ℝ (Fin D) → ℝ) :
    clsLaplacianApprox f c k x xHat u = Δ (clsReconstruct f c k x xHat u) 0 := by
  let Lψ : κ → ℝ := fun m ↦ Δ (clsGspBasis f c (xHat m)) 0
  let LP : NonconstMonomial D k → ℝ := fun α ↦ Δ (RadialBasis.euclideanMonomial D α.1.1) 0
  have hprimal : clsLaplacianApprox f c k x xHat u = clsOperatorApprox f c k x xHat Lψ LP u :=
    (clsOperatorApprox_eq_sum_weights f c k x xHat Lψ LP u).symm
  let gRbf : κ → EuclideanSpace ℝ (Fin D) → ℝ :=
    fun m ↦ clsCoeffs f c k x xHat u (Sum.inl m) • clsGspBasis f c (xHat m)
  let gPoly : NonconstMonomial D k → EuclideanSpace ℝ (Fin D) → ℝ :=
    fun α ↦ clsCoeffs f c k x xHat u (Sum.inr α) • RadialBasis.euclideanMonomial D α.1.1
  have hfun : clsReconstruct f c k x xHat u =
      ((fun _ ↦ u 0) + ∑ m : κ, gRbf m) + ∑ α : NonconstMonomial D k, gPoly α := by
    ext z; simp [clsReconstruct_def, gRbf, gPoly, Finset.sum_apply, smul_eq_mul]
  obtain ⟨hS1_cd, hS1_lap⟩ := laplacian_finset_sum Finset.univ gRbf 0 fun m _ ↦
    (contDiff_const.smul (contDiff_clsGspBasis hf hc (xHat m))).contDiffAt
  obtain ⟨hS2_cd, hS2_lap⟩ := laplacian_finset_sum Finset.univ gPoly 0 fun α _ ↦
    (contDiff_const.smul (RadialBasis.contDiff_euclideanMonomial D α.1.1 2)).contDiffAt
  have h0_cd : ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ (Fin D) ↦ u 0) 0 := contDiffAt_const
  have hadd1 : ContDiffAt ℝ 2 ((fun _ : EuclideanSpace ℝ (Fin D) ↦ u 0) + ∑ m : κ, gRbf m) 0 :=
    h0_cd.add hS1_cd
  rw [hprimal, clsOperatorApprox_def, hfun, hadd1.laplacian_add hS2_cd,
    h0_cd.laplacian_add hS1_cd, laplacian_const, Pi.zero_apply, zero_add, hS1_lap, hS2_lap]
  congr 1
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [laplacian_smul _ (contDiff_clsGspBasis hf hc (xHat m)).contDiffAt, smul_eq_mul]
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [laplacian_smul _ (RadialBasis.contDiff_euclideanMonomial D α.1.1 2).contDiffAt, smul_eq_mul]

end ClsGsp

/-! ### 3. General-Center CLS-GSP Reconstruction and Laplacian Discretization -/

section GeneralCenter

/-- The general-center modified CLS-GSP basis matrix around `x₀`. -/
noncomputable def clsPsiMatrixAt (f : ℝ → ℝ) (c : ℝ) {D : ℕ} {ι κ : Type*}
    (x₀ : EuclideanSpace ℝ (Fin D)) (x : ι → EuclideanSpace ℝ (Fin D))
    (xHat : κ → EuclideanSpace ℝ (Fin D)) : Matrix ι κ ℝ :=
  Matrix.of fun i m ↦ clsGspBasisAt f c x₀ (xHat m) (x i)

/-- Definitional formula for `clsPsiMatrixAt`. -/
theorem clsPsiMatrixAt_def (f : ℝ → ℝ) (c : ℝ) {D : ℕ} {ι κ : Type*}
    (x₀ : EuclideanSpace ℝ (Fin D)) (x : ι → EuclideanSpace ℝ (Fin D))
    (xHat : κ → EuclideanSpace ℝ (Fin D)) :
    clsPsiMatrixAt f c x₀ x xHat = Matrix.of fun i m ↦ clsGspBasisAt f c x₀ (xHat m) (x i) := by rfl

/-- Entry formula for `clsPsiMatrixAt`. -/
@[simp, grind =] theorem clsPsiMatrixAt_apply (f : ℝ → ℝ) (c : ℝ) {D : ℕ} {ι κ : Type*}
    (x₀ : EuclideanSpace ℝ (Fin D)) (x : ι → EuclideanSpace ℝ (Fin D))
    (xHat : κ → EuclideanSpace ℝ (Fin D)) (i : ι) (m : κ) :
    clsPsiMatrixAt f c x₀ x xHat i m = clsGspBasisAt f c x₀ (xHat m) (x i) := by rfl

/-- The general-center centered polynomial evaluation matrix around `x₀`. -/
def clsPolyMatrixAt (D k : ℕ) {ι : Type*} (x₀ : EuclideanSpace ℝ (Fin D))
    (x : ι → EuclideanSpace ℝ (Fin D)) : Matrix ι (NonconstMonomial D k) ℝ :=
  Matrix.of fun i α ↦ RadialBasis.centeredMonomial D x₀ α.1.1 (x i)

/-- Definitional formula for `clsPolyMatrixAt`. -/
theorem clsPolyMatrixAt_def (D k : ℕ) {ι : Type*} (x₀ : EuclideanSpace ℝ (Fin D))
    (x : ι → EuclideanSpace ℝ (Fin D)) : clsPolyMatrixAt D k x₀ x =
      Matrix.of fun i α ↦ RadialBasis.centeredMonomial D x₀ α.1.1 (x i) := by rfl

/-- Entry formula for `clsPolyMatrixAt`. -/
@[simp, grind =] theorem clsPolyMatrixAt_apply (D k : ℕ) {ι : Type*}
    (x₀ : EuclideanSpace ℝ (Fin D)) (x : ι → EuclideanSpace ℝ (Fin D))
    (i : ι) (α : NonconstMonomial D k) :
    clsPolyMatrixAt D k x₀ x i α = RadialBasis.centeredMonomial D x₀ α.1.1 (x i) := by rfl

/-- The general-center constrained CLS-GSP rectangular saddle-point block matrix around `x₀`. -/
noncomputable def clsSaddleMatrixAt (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    (x₀ : EuclideanSpace ℝ (Fin D)) (x : ι → EuclideanSpace ℝ (Fin D))
    (xHat : κ → EuclideanSpace ℝ (Fin D)) :
    Matrix (ι ⊕ NonconstMonomial D k) (κ ⊕ NonconstMonomial D k) ℝ :=
  Matrix.fromBlocks (clsPsiMatrixAt f c x₀ x xHat) (clsPolyMatrixAt D k x₀ x)
    (clsPolyMatrixAt D k x₀ xHat)ᵀ 0

/-- Definitional formula for `clsSaddleMatrixAt`. -/
theorem clsSaddleMatrixAt_def (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    (x₀ : EuclideanSpace ℝ (Fin D)) (x : ι → EuclideanSpace ℝ (Fin D))
    (xHat : κ → EuclideanSpace ℝ (Fin D)) :
    clsSaddleMatrixAt f c k x₀ x xHat = Matrix.fromBlocks
      (clsPsiMatrixAt f c x₀ x xHat) (clsPolyMatrixAt D k x₀ x)
      (clsPolyMatrixAt D k x₀ xHat)ᵀ 0 := by rfl

/-- General-center CLS-GSP local function reconstruction around `x₀`. -/
noncomputable def clsReconstructAt (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x₀ : EuclideanSpace ℝ (Fin D)) (x : ι → EuclideanSpace ℝ (Fin D))
    (xHat : κ → EuclideanSpace ℝ (Fin D)) (u : EuclideanSpace ℝ (Fin D) → ℝ)
    (z : EuclideanSpace ℝ (Fin D)) : ℝ :=
  clsReconstruct f c k (fun i ↦ x i - x₀) (fun m ↦ xHat m - x₀) (fun y ↦ u (y + x₀)) (z - x₀)

/-- Definitional formula for `clsReconstructAt`. -/
theorem clsReconstructAt_def (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x₀ : EuclideanSpace ℝ (Fin D)) (x : ι → EuclideanSpace ℝ (Fin D))
    (xHat : κ → EuclideanSpace ℝ (Fin D)) (u : EuclideanSpace ℝ (Fin D) → ℝ)
    (z : EuclideanSpace ℝ (Fin D)) :
    clsReconstructAt f c k x₀ x xHat u z =
      clsReconstruct f c k (fun i ↦ x i - x₀) (fun m ↦ xHat m - x₀)
        (fun y ↦ u (y + x₀)) (z - x₀) := by rfl

/-- **Unconditional hard center interpolation around `x₀`**:
`clsReconstructAt f c k x₀ x xHat u x₀ = u x₀`. -/
@[simp] theorem clsReconstructAt_self (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x₀ : EuclideanSpace ℝ (Fin D)) (x : ι → EuclideanSpace ℝ (Fin D))
    (xHat : κ → EuclideanSpace ℝ (Fin D)) (u : EuclideanSpace ℝ (Fin D) → ℝ) :
    clsReconstructAt f c k x₀ x xHat u x₀ = u x₀ := by
  simp [clsReconstructAt_def]

/-- General-center CLS-GSP Laplacian weight vector at `x₀`. -/
noncomputable def clsLaplacianWeightsAt (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x₀ : EuclideanSpace ℝ (Fin D)) (x : ι → EuclideanSpace ℝ (Fin D))
    (xHat : κ → EuclideanSpace ℝ (Fin D)) : ι ⊕ NonconstMonomial D k → ℝ :=
  (clsSaddleMatrixAt f c k x₀ x xHat)ᵀ.pinv *ᵥ Sum.elim
    (fun m ↦ Δ (clsGspBasisAt f c x₀ (xHat m)) x₀)
    (fun α ↦ Δ (RadialBasis.centeredMonomial D x₀ α.1.1) x₀)

/-- Definitional formula for `clsLaplacianWeightsAt`. -/
theorem clsLaplacianWeightsAt_def (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x₀ : EuclideanSpace ℝ (Fin D)) (x : ι → EuclideanSpace ℝ (Fin D))
    (xHat : κ → EuclideanSpace ℝ (Fin D)) :
    clsLaplacianWeightsAt f c k x₀ x xHat = (clsSaddleMatrixAt f c k x₀ x xHat)ᵀ.pinv *ᵥ
      Sum.elim (fun m ↦ Δ (clsGspBasisAt f c x₀ (xHat m)) x₀)
        (fun α ↦ Δ (RadialBasis.centeredMonomial D x₀ α.1.1) x₀) := by rfl

/-- The general-center CLS-GSP discrete Laplacian approximation at `x₀`:
$\Delta_{\mathrm{CLS}} u(\mathbf{x}_0) =
\sum_{i \in \iota} w_{A, i}(\mathbf{x}_0) (u(\mathbf{x}_i) - u(\mathbf{x}_0))$. -/
noncomputable def clsLaplacianApproxAt (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x₀ : EuclideanSpace ℝ (Fin D)) (x : ι → EuclideanSpace ℝ (Fin D))
    (xHat : κ → EuclideanSpace ℝ (Fin D)) (u : EuclideanSpace ℝ (Fin D) → ℝ) : ℝ :=
  ∑ i, clsLaplacianWeightsAt f c k x₀ x xHat (Sum.inl i) * (u (x i) - u x₀)

/-- Definitional formula for `clsLaplacianApproxAt`. -/
theorem clsLaplacianApproxAt_def (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x₀ : EuclideanSpace ℝ (Fin D)) (x : ι → EuclideanSpace ℝ (Fin D))
    (xHat : κ → EuclideanSpace ℝ (Fin D)) (u : EuclideanSpace ℝ (Fin D) → ℝ) :
    clsLaplacianApproxAt f c k x₀ x xHat u =
      ∑ i, clsLaplacianWeightsAt f c k x₀ x xHat (Sum.inl i) * (u (x i) - u x₀) := by rfl

/-- **Translation invariance of the CLS-GSP Laplacian approximation**: evaluating
`clsLaplacianApproxAt` around `x₀` reduces to `clsLaplacianApprox` at `0`. -/
theorem clsLaplacianApproxAt_eq_shift (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x₀ : EuclideanSpace ℝ (Fin D)) (x : ι → EuclideanSpace ℝ (Fin D))
    (xHat : κ → EuclideanSpace ℝ (Fin D)) (u : EuclideanSpace ℝ (Fin D) → ℝ) :
    clsLaplacianApproxAt f c k x₀ x xHat u =
      clsLaplacianApprox f c k (fun i ↦ x i - x₀) (fun m ↦ xHat m - x₀)
        (fun z ↦ u (z + x₀)) := by
  have hM : clsSaddleMatrixAt f c k x₀ x xHat =
      clsSaddleMatrix f c k (fun i ↦ x i - x₀) (fun m ↦ xHat m - x₀) := by
    rw [clsSaddleMatrixAt_def, clsSaddleMatrix_def]; congr 1; ext i m
    exact clsGspBasisAt_eq_shift f c x₀ (xHat m) (x i)
  have hLψ : (fun m ↦ Δ (clsGspBasisAt f c x₀ (xHat m)) x₀) =
      fun m ↦ Δ (clsGspBasis f c (xHat m - x₀)) 0 := funext fun m ↦ by
    have hfun : clsGspBasisAt f c x₀ (xHat m) = fun z ↦
        clsGspBasis f c (xHat m - x₀) (z + (-x₀)) := funext fun z ↦ by
      simp only [clsGspBasisAt_eq_shift, sub_eq_add_neg]
    rw [hfun, congrFun (TauCeti.laplacian_comp_add_right
      (clsGspBasis f c (xHat m - x₀)) (-x₀)) x₀, add_neg_cancel]
  have hLP : (fun α : NonconstMonomial D k ↦
      Δ (RadialBasis.centeredMonomial D x₀ α.1.1) x₀) = fun α : NonconstMonomial D k ↦
      Δ (RadialBasis.euclideanMonomial D α.1.1) 0 := funext fun α ↦ by
    have hfun : RadialBasis.centeredMonomial D x₀ α.1.1 = fun z ↦
        RadialBasis.euclideanMonomial D α.1.1 (z + (-x₀)) := funext fun z ↦ by
      simp only [RadialBasis.centeredMonomial_def, sub_eq_add_neg]
    rw [hfun, congrFun (TauCeti.laplacian_comp_add_right
      (RadialBasis.euclideanMonomial D α.1.1) (-x₀)) x₀, add_neg_cancel]
  have hw : clsLaplacianWeightsAt f c k x₀ x xHat =
      clsLaplacianWeights f c k (fun i ↦ x i - x₀) (fun m ↦ xHat m - x₀) := by
    rw [clsLaplacianWeightsAt_def, clsLaplacianWeights_def, clsOperatorWeights_def, hM, hLψ, hLP]
  simp only [clsLaplacianApproxAt_def, clsLaplacianApprox_def, clsLaplacianWeightsA_def,
    clsWeightsA_def, ← clsLaplacianWeights_def, hw, sub_add_cancel, zero_add]

/-- **General-center reconstruction Laplacian consistency**: when `f ∈ C^2[0, ∞)` and `0 ≤ c`,
`clsLaplacianApproxAt f c k x₀ x xHat u = Δ (clsReconstructAt f c k x₀ x xHat u) x₀`. -/
theorem clsLaplacianApproxAt_eq_clsReconstructAt_laplacian {D : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) {c : ℝ} (hc : 0 ≤ c) (k : ℕ) {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x₀ : EuclideanSpace ℝ (Fin D)) (x : ι → EuclideanSpace ℝ (Fin D))
    (xHat : κ → EuclideanSpace ℝ (Fin D)) (u : EuclideanSpace ℝ (Fin D) → ℝ) :
    clsLaplacianApproxAt f c k x₀ x xHat u = Δ (clsReconstructAt f c k x₀ x xHat u) x₀ := by
  rw [clsLaplacianApproxAt_eq_shift, clsLaplacianApprox_eq_clsReconstruct_laplacian hf hc]
  have hfun : clsReconstructAt f c k x₀ x xHat u = fun z ↦
      clsReconstruct f c k (fun i ↦ x i - x₀) (fun m ↦ xHat m - x₀)
        (fun y ↦ u (y + x₀)) (z + (-x₀)) := funext fun z ↦ by
    simp only [clsReconstructAt_def, sub_eq_add_neg]
  rw [hfun, congrFun (TauCeti.laplacian_comp_add_right _ (-x₀)) x₀, add_neg_cancel]

end GeneralCenter

end Papers.arxiv_2407_06467
