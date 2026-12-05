module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanhang Lei, Zhen Lei, Lei Shi, Chenyu
   Zeng, "An Efficient Deep Learning Approach for Approximating Parameter-to-Solution Maps of
   PDEs", arXiv:2404.06834, https://arxiv.org/abs/2404.06834. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.HoffmanWielandt

/-!
# RBF-FD Discretization, POD Reduced Basis Method, and Online POD-DNN Prediction

This module formalizes the radial basis function finite difference (RBF-FD) discretization of
linear elliptic boundary value problems, the proper orthogonal decomposition (POD) reduced basis
method (RBM), and the online prediction operator of the POD-DNN algorithm on scattered nodes in
`EuclideanSpace ℝ (Fin d)` under standard Lean axioms:

1. **RBF-FD Discretization**:
   * Polynomial augmentation subspace `psiPolySpace d ℓ` of degree at most `ℓ - 1` and its exact
     dimension `(ℓ + d - 1).choose d` for `1 ≤ ℓ` (`finrank_psiPolySpace`).
   * Scaled radial basis profiles `rbfAt`, symmetric radial kernel `rbfKernel` (`rbfKernel_symm`),
     constrained augmented RBF space `rbfAugmentedSpace`, local Gram and polynomial matrices
     `localRbfMatrix`, `localPolyMatrix`, and symmetric saddle-point matrix `rbfSaddleMatrix`.
   * Unique solvability (`isUnit_rbfSaddleMatrix`, `existsUnique_rbfSaddleMatrix_mulVec`), local
     interpolant `rbfInterpolant`, cardinal basis functions `rbfCardinalBasis`, Kronecker delta
     property (`rbfCardinalBasis_eval`), nodal expansion (`rbfInterpolant_eq_sum_cardinalBasis`),
     differential-operator approximation (`apply_rbfInterpolant_eq_sum`), symmetric saddle-point
     system for stencil weights (`rbfFdWeights_saddleSystem`), exact polynomial reproduction
     (`rbfInterpolant_eq_of_mem_poly`, `sum_rbfFdWeights_mul_poly_eq`), polynomial-free
     specialization (`rbfFdWeights_polyFree_system`), and Dirichlet boundary-eliminated global
     linear system (`rbfFdSystemMatrix_mulVec_append_iff`).
2. **POD-based Reduced Basis Method**:
   * Orthonormal reduced-basis matrices `orthonormalBases N nPOD`, nonemptiness characterization
     `nPOD ≤ N` (`nonempty_orthonormalBases_iff`), Euclidean isometric action
     (`norm_mulVec_of_mem_orthonormalBases`), and orthogonal projection symmetry/idempotence
     (`projMatrix_transpose`, `projMatrix_mul_self`).
   * Snapshot matrix `snapshotMatrix`, singular value decomposition predicate `IsSVD` with
     universal existence (`exists_isSVD`), POD basis `podBasis`, exact projection error formula
     (`pod_projection_error_eq`), and global optimality (`pod_projection_error_le`,
     `isLeast_pod_projection_error`).
   * Energy-tolerance dimension selection `podToleranceDim`, rank bound `podToleranceDim_le`,
     exact minimality (`isLeast_podToleranceDim`), and captured-energy / tail-residual bounds
     (`podToleranceDim_energy_ge`, `podToleranceDim_tail_le`).
   * Reduced system matrix `reducedMatrix`, full-column-rank Moore--Penrose inverse
     `moorePenroseFullColRank` (`moorePenroseFullColRank_eq_pinv`), and unique Euclidean
     least-squares optimality of `parametricCoeff`
     (`isLeastSquaresSol_parametricCoeff`, `existsUnique_isLeastSquaresSol_parametricCoeff`).
3. **Online POD-DNN Prediction**:
   * Batch online prediction matrix `podDnnOnline`, columnwise evaluation (`podDnnOnline_col`),
     and isometric Euclidean reconstruction error identity (`norm_podDnnOnline_sub_eq`).

## Main declarations

* `Papers.arxiv_2404_06834.psiPolySpace`, `Papers.arxiv_2404_06834.finrank_psiPolySpace`
* `Papers.arxiv_2404_06834.rbfAt`, `Papers.arxiv_2404_06834.rbfKernel`,
  `Papers.arxiv_2404_06834.rbfAugmentedSpace`, `Papers.arxiv_2404_06834.localRbfMatrix`,
  `Papers.arxiv_2404_06834.localPolyMatrix`, `Papers.arxiv_2404_06834.rbfSaddleMatrix`
* `Papers.arxiv_2404_06834.isUnit_rbfSaddleMatrix`,
  `Papers.arxiv_2404_06834.rbfInterpolant`, `Papers.arxiv_2404_06834.rbfCardinalBasis`,
  `Papers.arxiv_2404_06834.rbfFdWeights`, `Papers.arxiv_2404_06834.rbfFdWeights_saddleSystem`,
  `Papers.arxiv_2404_06834.sum_rbfFdWeights_mul_poly_eq`,
  `Papers.arxiv_2404_06834.rbfFdSystemMatrix`,
  `Papers.arxiv_2404_06834.rbfFdSystemMatrix_mulVec_append_iff`
* `Papers.arxiv_2404_06834.orthonormalBases`, `Papers.arxiv_2404_06834.snapshotMatrix`,
  `Papers.arxiv_2404_06834.svdDiagMatrix`, `Papers.arxiv_2404_06834.IsSVD`,
  `Papers.arxiv_2404_06834.exists_isSVD`, `Papers.arxiv_2404_06834.podBasis`,
  `Papers.arxiv_2404_06834.podSnapshotError`,
  `Papers.arxiv_2404_06834.pod_projection_error_eq`,
  `Papers.arxiv_2404_06834.pod_projection_error_le`,
  `Papers.arxiv_2404_06834.isLeast_pod_projection_error`,
  `Papers.arxiv_2404_06834.podToleranceDim`
* `Papers.arxiv_2404_06834.reducedMatrix`,
  `Papers.arxiv_2404_06834.moorePenroseFullColRank`,
  `Papers.arxiv_2404_06834.parametricCoeff`,
  `Papers.arxiv_2404_06834.existsUnique_isLeastSquaresSol_parametricCoeff`
* `Papers.arxiv_2404_06834.podDnnOnline`, `Papers.arxiv_2404_06834.norm_podDnnOnline_sub_eq`

## Source correspondence

* Section 2.2 (RBF-FD discretization, Eqs. (2.2)--(2.8)): `psiPolySpace`, `finrank_psiPolySpace`,
  `rbfAt`, `rbfKernel`, `rbfAugmentedSpace`, `localRbfMatrix`, `localPolyMatrix`,
  `rbfSaddleMatrix`, `rbfInterpolant`, `rbfCardinalBasis`, `apply_rbfInterpolant_eq_sum`,
  `rbfFdWeights`, `rbfFdWeights_saddleSystem`, `rbfFdWeights_polyFree_system`,
  `globalStencilMatrix`, `interiorStiffnessMatrix`, `boundaryWeightMatrix`, `tildeF`,
  `rbfFdSystemMatrix`, `rbfFdSystemMatrix_mulVec_append_iff`.
* Section 2.3 (POD-based RBM, Proposition 1, Eqs. (2.9)--(2.12)): `orthonormalBases`,
  `snapshotMatrix`, `svdDiagMatrix`, `IsSVD`, `exists_isSVD`, `podBasis`, `podSnapshotError`,
  `pod_projection_error_eq`, `pod_projection_error_le`, `isLeast_pod_projection_error`,
  `podToleranceDim`, `reducedMatrix`, `moorePenroseFullColRank`, `parametricCoeff`,
  `isLeastSquaresSol_parametricCoeff`, `existsUnique_isLeastSquaresSol_parametricCoeff`.
* Section 3 (Algorithm 1 online phase): `podDnnOnline`, `podDnnOnline_col`,
  `norm_podDnnOnline_sub_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Function
open scoped Matrix ComplexOrder InnerProductSpace

namespace Papers.arxiv_2404_06834

section

variable {d nLoc Q N_I N_B N ns nPOD p n r : ℕ}

/-! ### 1. RBF-FD Discretization -/

/-- Space $\Psi_{\ell - 1}$ of $d$-variate polynomials of total degree at most $\ell - 1$ on
`EuclideanSpace ℝ (Fin d)`. -/
def psiPolySpace (d ℓ : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
  RadialBasis.euclideanPolySubspace d (ℓ - 1)
/-- Definitional formula for `psiPolySpace`. -/
theorem psiPolySpace_def (d ℓ : ℕ) :
    psiPolySpace d ℓ = RadialBasis.euclideanPolySubspace d (ℓ - 1) := rfl
/-- Membership characterization for `psiPolySpace`. -/
@[simp, grind =]
theorem mem_psiPolySpace_iff {ℓ : ℕ} {q : EuclideanSpace ℝ (Fin d) → ℝ} :
    q ∈ psiPolySpace d ℓ ↔ q ∈ RadialBasis.euclideanPolySubspace d (ℓ - 1) := Iff.rfl
/-- Exact dimension formula $\dim \Psi_{\ell - 1} = \binom{\ell + d - 1}{d}$ for $1 \le \ell$. -/
theorem finrank_psiPolySpace (d : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Module.finrank ℝ (psiPolySpace d ℓ) = (ℓ + d - 1).choose d := by
  rw [psiPolySpace_def, RadialBasis.finrank_euclideanPolySubspace]
  have hsum : d + (ℓ - 1) = ℓ + d - 1 := by omega
  rw [hsum, ← Nat.choose_symm (by omega : d ≤ ℓ + d - 1)]
  congr 1; omega
/-- Scaled radial basis function $\varphi_{\varepsilon, y}(x) = \varphi(\varepsilon \|x - y\|)$
centered at $y$ with shape parameter $\varepsilon$. -/
noncomputable def rbfAt (φ : ℝ → ℝ) (ε : ℝ) (y x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  φ (ε * ‖x - y‖)
/-- Definitional formula for `rbfAt`. -/
theorem rbfAt_def (φ : ℝ → ℝ) (ε : ℝ) (y x : EuclideanSpace ℝ (Fin d)) :
    rbfAt φ ε y x = φ (ε * ‖x - y‖) := rfl
/-- Pointwise evaluation of `rbfAt`. -/
@[simp, grind =]
theorem rbfAt_apply (φ : ℝ → ℝ) (ε : ℝ) (y x : EuclideanSpace ℝ (Fin d)) :
    rbfAt φ ε y x = φ (ε * ‖x - y‖) := rfl
/-- Symmetric radial basis kernel $K_{\varphi, \varepsilon}(x, y) = \varphi(\varepsilon \|x - y\|)$
on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def rbfKernel (φ : ℝ → ℝ) (ε : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  φ (ε * ‖x - y‖)
/-- Definitional formula for `rbfKernel`. -/
theorem rbfKernel_def (φ : ℝ → ℝ) (ε : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    rbfKernel φ ε x y = φ (ε * ‖x - y‖) := rfl
/-- Connection between `rbfKernel` and `rbfAt`. -/
@[simp, grind =]
theorem rbfKernel_eq_rbfAt (φ : ℝ → ℝ) (ε : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    rbfKernel φ ε x y = rbfAt φ ε y x := rfl
/-- Symmetry of the radial basis kernel. -/
theorem rbfKernel_symm (φ : ℝ → ℝ) (ε : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    rbfKernel φ ε x y = rbfKernel φ ε y x := by
  rw [rbfKernel_def, rbfKernel_def, norm_sub_rev]
/-- Linear combination $\sum_{j} \lambda_j \varphi_{\varepsilon, x_j}(x) +
\sum_{k} \tilde{\lambda}_k p_k(x)$ of local RBFs and polynomial basis functions. -/
noncomputable def rbfExpansion (φ : ℝ → ℝ) (ε : ℝ)
    (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d))
    (bPoly : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Fin nLoc → ℝ) (lamTilde : Fin Q → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin nLoc, lam j * rbfAt φ ε (xStencil j) x + ∑ k : Fin Q, lamTilde k * bPoly k x
/-- Definitional formula for `rbfExpansion`. -/
theorem rbfExpansion_def (φ : ℝ → ℝ) (ε : ℝ) (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d))
    (bPoly : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Fin nLoc → ℝ) (lamTilde : Fin Q → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rbfExpansion φ ε xStencil bPoly lam lamTilde x =
      ∑ j : Fin nLoc, lam j * rbfAt φ ε (xStencil j) x +
        ∑ k : Fin Q, lamTilde k * bPoly k x := rfl
/-- Constrained polynomial-augmented local RBF space $\mathcal{R}_i$ enforcing discrete moment
orthogonality $\sum_j \lambda_j p_k(x_{i_j}) = 0$ for all $k$. -/
def rbfAugmentedSpace (φ : ℝ → ℝ) (ε : ℝ) (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d))
    (bPoly : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) where
  carrier := {s | ∃ (lam : Fin nLoc → ℝ) (lamTilde : Fin Q → ℝ),
    (∀ k : Fin Q, ∑ j : Fin nLoc, lam j * bPoly k (xStencil j) = 0) ∧
      s = rbfExpansion φ ε xStencil bPoly lam lamTilde}
  zero_mem' := ⟨0, 0, fun _ ↦ by simp, by ext x; simp [rbfExpansion]⟩
  add_mem' := by
    rintro _ _ ⟨l₁, t₁, h₁, rfl⟩ ⟨l₂, t₂, h₂, rfl⟩
    refine ⟨l₁ + l₂, t₁ + t₂, fun k ↦ ?_, ?_⟩
    · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h₁ k, h₂ k, add_zero]
    · ext x; simp [rbfExpansion, add_mul, Finset.sum_add_distrib, add_add_add_comm]
  smul_mem' := by
    rintro c _ ⟨l, t, h, rfl⟩
    refine ⟨c • l, c • t, fun k ↦ ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, h k, mul_zero]
    · ext x; simp [rbfExpansion, mul_assoc, ← Finset.mul_sum, mul_add]
/-- Membership characterization for `rbfAugmentedSpace`. -/
@[simp, grind =]
theorem mem_rbfAugmentedSpace_iff {φ : ℝ → ℝ} {ε : ℝ}
    {xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d)}
    {bPoly : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ} {s : EuclideanSpace ℝ (Fin d) → ℝ} :
    s ∈ rbfAugmentedSpace φ ε xStencil bPoly ↔
      ∃ (lam : Fin nLoc → ℝ) (lamTilde : Fin Q → ℝ),
        (∀ k : Fin Q, ∑ j : Fin nLoc, lam j * bPoly k (xStencil j) = 0) ∧
          s = rbfExpansion φ ε xStencil bPoly lam lamTilde := Iff.rfl
/-- Local RBF evaluation matrix $A^i_{j,k} = \varphi(\varepsilon \|x_{i_j} - x_{i_k}\|)$. -/
noncomputable def localRbfMatrix (φ : ℝ → ℝ) (ε : ℝ)
    (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d)) : Matrix (Fin nLoc) (Fin nLoc) ℝ :=
  Matrix.of fun j k ↦ rbfKernel φ ε (xStencil j) (xStencil k)
/-- Definitional formula for `localRbfMatrix`. -/
theorem localRbfMatrix_def (φ : ℝ → ℝ) (ε : ℝ) (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d)) :
    localRbfMatrix φ ε xStencil =
      Matrix.of fun j k ↦ rbfKernel φ ε (xStencil j) (xStencil k) := rfl
/-- Entrywise evaluation of `localRbfMatrix`. -/
@[simp, grind =]
theorem localRbfMatrix_apply (φ : ℝ → ℝ) (ε : ℝ)
    (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d)) (j k : Fin nLoc) :
    localRbfMatrix φ ε xStencil j k = φ (ε * ‖xStencil j - xStencil k‖) := rfl
/-- The local RBF Gram matrix $A^i$ is symmetric. -/
theorem localRbfMatrix_transpose (φ : ℝ → ℝ) (ε : ℝ)
    (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d)) :
    (localRbfMatrix φ ε xStencil)ᵀ = localRbfMatrix φ ε xStencil := by
  ext j k; simp [norm_sub_rev]
/-- Local polynomial evaluation matrix $P^i_{j,k} = p_k(x_{i_j})$. -/
def localPolyMatrix (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d))
    (bPoly : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ) : Matrix (Fin nLoc) (Fin Q) ℝ :=
  Matrix.of fun j k ↦ bPoly k (xStencil j)
/-- Definitional formula for `localPolyMatrix`. -/
theorem localPolyMatrix_def (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d))
    (bPoly : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ) :
    localPolyMatrix xStencil bPoly = Matrix.of fun j k ↦ bPoly k (xStencil j) := rfl
/-- Entrywise evaluation of `localPolyMatrix`. -/
@[simp, grind =]
theorem localPolyMatrix_apply (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d))
    (bPoly : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin nLoc) (k : Fin Q) :
    localPolyMatrix xStencil bPoly j k = bPoly k (xStencil j) := rfl
/-- Augmented saddle-point matrix
$\widetilde{A}^i = \begin{bmatrix} A^i & P^i \\ (P^i)^T & 0 \end{bmatrix}$. -/
noncomputable def rbfSaddleMatrix (φ : ℝ → ℝ) (ε : ℝ)
    (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d))
    (bPoly : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix (Fin (nLoc + Q)) (Fin (nLoc + Q)) ℝ :=
  (Matrix.fromBlocks (localRbfMatrix φ ε xStencil) (localPolyMatrix xStencil bPoly)
    (localPolyMatrix xStencil bPoly)ᵀ 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
/-- Definitional formula for `rbfSaddleMatrix`. -/
theorem rbfSaddleMatrix_def (φ : ℝ → ℝ) (ε : ℝ) (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d))
    (bPoly : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ) :
    rbfSaddleMatrix φ ε xStencil bPoly =
      (Matrix.fromBlocks (localRbfMatrix φ ε xStencil) (localPolyMatrix xStencil bPoly)
        (localPolyMatrix xStencil bPoly)ᵀ 0).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := rfl
/-- Symmetry of the augmented saddle-point matrix $\widetilde{A}^i$. -/
theorem rbfSaddleMatrix_transpose (φ : ℝ → ℝ) (ε : ℝ)
    (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d))
    (bPoly : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ) :
    (rbfSaddleMatrix φ ε xStencil bPoly)ᵀ = rbfSaddleMatrix φ ε xStencil bPoly := by
  rw [rbfSaddleMatrix_def, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose,
    localRbfMatrix_transpose, Matrix.transpose_transpose, Matrix.transpose_zero]

private lemma finSumFinEquiv_symm_append {m k : ℕ} (u : Fin m → ℝ) (v : Fin k → ℝ)
    (idx : Fin (m + k)) :
    Sum.elim u v (finSumFinEquiv.symm idx) = Fin.append u v idx := by
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
  rw [Equiv.symm_apply_apply]
  cases s with
  | inl j => simp [finSumFinEquiv_apply_left, Fin.append_left]
  | inr l => simp [finSumFinEquiv_apply_right, Fin.append_right]

private lemma append_comp_finSumFinEquiv_inl {m k : ℕ} (u : Fin m → ℝ) (v : Fin k → ℝ) :
    (Fin.append u v ∘ finSumFinEquiv) ∘ Sum.inl = u := by
  ext i; simp [finSumFinEquiv_apply_left, Fin.append_left]

private lemma append_comp_finSumFinEquiv_inr {m k : ℕ} (u : Fin m → ℝ) (v : Fin k → ℝ) :
    (Fin.append u v ∘ finSumFinEquiv) ∘ Sum.inr = v := by
  ext j; simp [finSumFinEquiv_apply_right, Fin.append_right]
/-- Action of `rbfSaddleMatrix` on a block vector `Fin.append lam lamTilde`. -/
theorem rbfSaddleMatrix_mulVec_append (φ : ℝ → ℝ) (ε : ℝ)
    (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d))
    (bPoly : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Fin nLoc → ℝ) (lamTilde : Fin Q → ℝ) :
    rbfSaddleMatrix φ ε xStencil bPoly *ᵥ Fin.append lam lamTilde =
      Fin.append
        (localRbfMatrix φ ε xStencil *ᵥ lam + localPolyMatrix xStencil bPoly *ᵥ lamTilde)
        ((localPolyMatrix xStencil bPoly)ᵀ *ᵥ lam) := by
  ext idx
  rw [rbfSaddleMatrix_def, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm,
    Matrix.fromBlocks_mulVec]
  simp only [Function.comp_apply, Matrix.zero_mulVec, add_zero,
    append_comp_finSumFinEquiv_inl, append_comp_finSumFinEquiv_inr]
  exact finSumFinEquiv_symm_append _ _ idx

private lemma fin_append_eq_iff {m k : ℕ} {u₁ u₂ : Fin m → ℝ} {v₁ v₂ : Fin k → ℝ} :
    Fin.append u₁ v₁ = Fin.append u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  refine ⟨fun h ↦ ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩, fun ⟨hu, hv⟩ ↦ by rw [hu, hv]⟩
  · simpa [Fin.append_left] using congrFun h (Fin.castAdd k i)
  · simpa [Fin.append_right] using congrFun h (Fin.natAdd m j)

private lemma split_fin_add {m k : ℕ} (w : Fin (m + k) → ℝ) :
    w = Fin.append (fun i ↦ w (Fin.castAdd k i)) (fun j ↦ w (Fin.natAdd m j)) := by
  ext idx
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
  cases s with
  | inl i => simp [finSumFinEquiv_apply_left, Fin.append_left]
  | inr j => simp [finSumFinEquiv_apply_right, Fin.append_right]

private lemma mulVec_inv_self {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hU : IsUnit M)
    (v : Fin m → ℝ) : M *ᵥ (M⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU),
    Matrix.one_mulVec]
/-- Equivalence between the block saddle-point equation and its coupled nodal/moment equations. -/
theorem rbfSaddleMatrix_mulVec_append_eq_iff (φ : ℝ → ℝ) (ε : ℝ)
    (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d))
    (bPoly : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam y : Fin nLoc → ℝ) (lamTilde z : Fin Q → ℝ) :
    rbfSaddleMatrix φ ε xStencil bPoly *ᵥ Fin.append lam lamTilde = Fin.append y z ↔
      (∀ k : Fin nLoc,
        ∑ j : Fin nLoc, lam j * rbfKernel φ ε (xStencil k) (xStencil j) +
          ∑ l : Fin Q, lamTilde l * bPoly l (xStencil k) = y k) ∧
      (∀ l : Fin Q, ∑ j : Fin nLoc, lam j * bPoly l (xStencil j) = z l) := by
  rw [rbfSaddleMatrix_mulVec_append, fin_append_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun k ↦ ?_, fun l ↦ ?_⟩
    · have hk := congrFun h1 k
      simpa [Matrix.mulVec, dotProduct, localRbfMatrix_def, localPolyMatrix_def, mul_comm] using hk
    · have hl := congrFun h2 l
      simpa [Matrix.mulVec, dotProduct, localPolyMatrix_def, mul_comm] using hl
  · rintro ⟨h1, h2⟩
    refine ⟨funext fun k ↦ ?_, funext fun l ↦ ?_⟩
    · simpa [Matrix.mulVec, dotProduct, localRbfMatrix_def, localPolyMatrix_def, mul_comm]
        using h1 k
    · simpa [Matrix.mulVec, dotProduct, localPolyMatrix_def, mul_comm] using h2 l
/-- Under strict conditional positive definiteness of `rbfKernel φ ε` relative to `P`,
injectivity of `xStencil`, and `P`-unisolvency of `xStencil`, `rbfSaddleMatrix` is invertible. -/
theorem isUnit_rbfSaddleMatrix {φ : ℝ → ℝ} {ε : ℝ}
    {P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hCPD : Matrix.IsStrictlyCPD P (rbfKernel φ ε)) (b : Module.Basis (Fin Q) ℝ P)
    {xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective xStencil)
    (huni : ∀ q ∈ P, (∀ k : Fin nLoc, q (xStencil k) = 0) → q = 0) :
    IsUnit (rbfSaddleMatrix φ ε xStencil (fun l x ↦ (b l : _ → ℝ) x)) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro w₁ w₂ hw
  have hsub : rbfSaddleMatrix φ ε xStencil (fun l x ↦ (b l : _ → ℝ) x) *ᵥ (w₁ - w₂) = 0 := by
    rw [Matrix.mulVec_sub, hw, sub_self]
  let dVec := w₁ - w₂
  let lam : Fin nLoc → ℝ := fun i ↦ dVec (Fin.castAdd Q i)
  let lamTilde : Fin Q → ℝ := fun j ↦ dVec (Fin.natAdd nLoc j)
  have hd : w₁ - w₂ = Fin.append lam lamTilde := split_fin_add dVec
  have h0 : (0 : Fin (nLoc + Q) → ℝ) = Fin.append 0 0 := by
    ext idx
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
    cases s <;> simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  rw [hd, h0, rbfSaddleMatrix_mulVec_append_eq_iff] at hsub
  obtain ⟨_, _, huniq⟩ := Matrix.existsUnique_cpdSaddlePoint hCPD b hx huni 0
  have hsol : (lam, lamTilde) = (0, 0) :=
    (huniq (lam, lamTilde) hsub).trans (huniq (0, 0) ⟨by simp, by simp⟩).symm
  have hlam : lam = 0 := congrArg Prod.fst hsol
  have hlamT : lamTilde = 0 := congrArg Prod.snd hsol
  have hd0 : w₁ - w₂ = 0 := by rw [hd, hlam, hlamT, ← h0]
  exact sub_eq_zero.mp hd0
/-- Bijective unique solvability of $\widetilde{A}^i w = \mathrm{rhs}$ for any right-hand side. -/
theorem existsUnique_rbfSaddleMatrix_mulVec {φ : ℝ → ℝ} {ε : ℝ}
    {P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hCPD : Matrix.IsStrictlyCPD P (rbfKernel φ ε)) (b : Module.Basis (Fin Q) ℝ P)
    {xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective xStencil)
    (huni : ∀ q ∈ P, (∀ k : Fin nLoc, q (xStencil k) = 0) → q = 0)
    (rhs : Fin (nLoc + Q) → ℝ) :
    ∃! w : Fin (nLoc + Q) → ℝ,
      rbfSaddleMatrix φ ε xStencil (fun l x ↦ (b l : _ → ℝ) x) *ᵥ w = rhs := by
  have hU := isUnit_rbfSaddleMatrix hCPD b hx huni
  let A := rbfSaddleMatrix φ ε xStencil (fun l x ↦ (b l : _ → ℝ) x)
  refine ⟨A⁻¹ *ᵥ rhs, mulVec_inv_self hU rhs, fun w hw ↦ ?_⟩
  calc w = (A⁻¹ * A) *ᵥ w := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU), Matrix.one_mulVec]
    _ = A⁻¹ *ᵥ (A *ᵥ w) := (Matrix.mulVec_mulVec w A⁻¹ A).symm
    _ = A⁻¹ *ᵥ rhs := by rw [hw]
/-- Coefficient vector $[\lambda^i; \tilde{\lambda}^i] = (\widetilde{A}^i)^{-1} [u^i; 0]$. -/
noncomputable def rbfInterpCoeffs (φ : ℝ → ℝ) (ε : ℝ)
    (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d))
    (bPoly : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ) (uVal : Fin nLoc → ℝ) :
    Fin (nLoc + Q) → ℝ :=
  (rbfSaddleMatrix φ ε xStencil bPoly)⁻¹ *ᵥ Fin.append uVal 0
/-- Definitional formula for `rbfInterpCoeffs`. -/
theorem rbfInterpCoeffs_def (φ : ℝ → ℝ) (ε : ℝ) (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d))
    (bPoly : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ) (uVal : Fin nLoc → ℝ) :
    rbfInterpCoeffs φ ε xStencil bPoly uVal =
      (rbfSaddleMatrix φ ε xStencil bPoly)⁻¹ *ᵥ Fin.append uVal 0 := rfl
/-- Local RBF-FD interpolant $s_u \in \mathcal{R}_i$ associated with `u`. -/
noncomputable def rbfInterpolant (φ : ℝ → ℝ) (ε : ℝ)
    (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d))
    (bPoly : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  let coeffs := rbfInterpCoeffs φ ε xStencil bPoly (fun j ↦ u (xStencil j))
  rbfExpansion φ ε xStencil bPoly
    (fun j ↦ coeffs (Fin.castAdd Q j)) (fun k ↦ coeffs (Fin.natAdd nLoc k))
/-- Definitional formula for `rbfInterpolant`. -/
theorem rbfInterpolant_def (φ : ℝ → ℝ) (ε : ℝ) (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d))
    (bPoly : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    rbfInterpolant φ ε xStencil bPoly u =
      let coeffs := rbfInterpCoeffs φ ε xStencil bPoly (fun j ↦ u (xStencil j))
      rbfExpansion φ ε xStencil bPoly
        (fun j ↦ coeffs (Fin.castAdd Q j)) (fun k ↦ coeffs (Fin.natAdd nLoc k)) := rfl
/-- Cardinal basis function $s_j \in \mathcal{R}_i$ satisfying $s_j(x_{i_k}) = \delta_{jk}$. -/
noncomputable def rbfCardinalBasis (φ : ℝ → ℝ) (ε : ℝ)
    (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d))
    (bPoly : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin nLoc) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  let coeffs := rbfInterpCoeffs φ ε xStencil bPoly (Pi.single j 1)
  rbfExpansion φ ε xStencil bPoly
    (fun m ↦ coeffs (Fin.castAdd Q m)) (fun k ↦ coeffs (Fin.natAdd nLoc k))
/-- Definitional formula for `rbfCardinalBasis`. -/
theorem rbfCardinalBasis_def (φ : ℝ → ℝ) (ε : ℝ) (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d))
    (bPoly : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin nLoc) :
    rbfCardinalBasis φ ε xStencil bPoly j =
      let coeffs := rbfInterpCoeffs φ ε xStencil bPoly (Pi.single j 1)
      rbfExpansion φ ε xStencil bPoly
        (fun m ↦ coeffs (Fin.castAdd Q m)) (fun k ↦ coeffs (Fin.natAdd nLoc k)) := rfl

private lemma rbfInterp_from_nodal_mem_and_eval {φ : ℝ → ℝ} {ε : ℝ}
    {xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d)}
    {bPoly : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : IsUnit (rbfSaddleMatrix φ ε xStencil bPoly)) (uVal : Fin nLoc → ℝ) :
    let coeffs := rbfInterpCoeffs φ ε xStencil bPoly uVal
    let s := rbfExpansion φ ε xStencil bPoly
      (fun m ↦ coeffs (Fin.castAdd Q m)) (fun k ↦ coeffs (Fin.natAdd nLoc k))
    s ∈ rbfAugmentedSpace φ ε xStencil bPoly ∧ ∀ k : Fin nLoc, s (xStencil k) = uVal k := by
  intro coeffs s
  have hmul : rbfSaddleMatrix φ ε xStencil bPoly *ᵥ coeffs = Fin.append uVal 0 :=
    mulVec_inv_self hU (Fin.append uVal 0)
  rw [split_fin_add coeffs, rbfSaddleMatrix_mulVec_append_eq_iff] at hmul
  refine ⟨⟨_, _, hmul.2, rfl⟩, fun k ↦ ?_⟩
  simpa [s, rbfExpansion_def, rbfAt_def, rbfKernel_def] using hmul.1 k
/-- Under CPD and unisolvency hypotheses, `rbfInterpolant` belongs to $\mathcal{R}_i$ and matches
`u` at every stencil node. -/
theorem rbfInterpolant_mem_and_eval {φ : ℝ → ℝ} {ε : ℝ}
    {P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hCPD : Matrix.IsStrictlyCPD P (rbfKernel φ ε)) (b : Module.Basis (Fin Q) ℝ P)
    {xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective xStencil)
    (huni : ∀ q ∈ P, (∀ k : Fin nLoc, q (xStencil k) = 0) → q = 0)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    let bPoly := fun l x ↦ (b l : _ → ℝ) x
    rbfInterpolant φ ε xStencil bPoly u ∈ rbfAugmentedSpace φ ε xStencil bPoly ∧
      ∀ k : Fin nLoc, rbfInterpolant φ ε xStencil bPoly u (xStencil k) = u (xStencil k) :=
  rbfInterp_from_nodal_mem_and_eval (isUnit_rbfSaddleMatrix hCPD b hx huni) _
/-- Unique interpolation property in $\mathcal{R}_i$. -/
theorem existsUnique_rbfAugmentedSpace_eval {φ : ℝ → ℝ} {ε : ℝ}
    {P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hCPD : Matrix.IsStrictlyCPD P (rbfKernel φ ε)) (b : Module.Basis (Fin Q) ℝ P)
    {xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective xStencil)
    (huni : ∀ q ∈ P, (∀ k : Fin nLoc, q (xStencil k) = 0) → q = 0)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    let bPoly := fun l x ↦ (b l : _ → ℝ) x
    ∃! s : EuclideanSpace ℝ (Fin d) → ℝ,
      s ∈ rbfAugmentedSpace φ ε xStencil bPoly ∧
        ∀ k : Fin nLoc, s (xStencil k) = u (xStencil k) := by
  intro bPoly
  refine ⟨rbfInterpolant φ ε xStencil bPoly u, rbfInterpolant_mem_and_eval hCPD b hx huni u, ?_⟩
  rintro s ⟨⟨lam, lamTilde, hmom, rfl⟩, heval⟩
  have hU := isUnit_rbfSaddleMatrix hCPD b hx huni
  let uVal : Fin nLoc → ℝ := fun k ↦ u (xStencil k)
  have hsys : rbfSaddleMatrix φ ε xStencil bPoly *ᵥ Fin.append lam lamTilde =
      Fin.append uVal 0 := by
    rw [rbfSaddleMatrix_mulVec_append_eq_iff]
    exact ⟨fun k ↦ by simpa [rbfExpansion_def, rbfAt_def, rbfKernel_def, uVal] using heval k, hmom⟩
  let coeffs := rbfInterpCoeffs φ ε xStencil bPoly uVal
  have hsys_c : rbfSaddleMatrix φ ε xStencil bPoly *ᵥ coeffs = Fin.append uVal 0 :=
    mulVec_inv_self hU (Fin.append uVal 0)
  have heq : Fin.append lam lamTilde = coeffs :=
    ((Matrix.mulVec_injective_iff_isUnit).mpr hU) (hsys.trans hsys_c.symm)
  rw [split_fin_add coeffs, fin_append_eq_iff] at heq
  rw [rbfInterpolant_def, heq.1, heq.2]
/-- Membership and Kronecker delta evaluation of `rbfCardinalBasis`. -/
theorem rbfCardinalBasis_mem_and_eval {φ : ℝ → ℝ} {ε : ℝ}
    {P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hCPD : Matrix.IsStrictlyCPD P (rbfKernel φ ε)) (b : Module.Basis (Fin Q) ℝ P)
    {xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective xStencil)
    (huni : ∀ q ∈ P, (∀ k : Fin nLoc, q (xStencil k) = 0) → q = 0) (j : Fin nLoc) :
    let bPoly := fun l x ↦ (b l : _ → ℝ) x
    rbfCardinalBasis φ ε xStencil bPoly j ∈ rbfAugmentedSpace φ ε xStencil bPoly ∧
      ∀ k : Fin nLoc,
        rbfCardinalBasis φ ε xStencil bPoly j (xStencil k) = if k = j then 1 else 0 := by
  intro bPoly
  obtain ⟨hmem, hev⟩ :=
    rbfInterp_from_nodal_mem_and_eval (isUnit_rbfSaddleMatrix hCPD b hx huni) (Pi.single j 1)
  refine ⟨hmem, fun k ↦ ?_⟩
  rw [rbfCardinalBasis_def]
  simpa [bPoly, Pi.single_apply] using hev k
/-- Kronecker delta evaluation of `rbfCardinalBasis` at stencil nodes. -/
theorem rbfCardinalBasis_eval {φ : ℝ → ℝ} {ε : ℝ}
    {P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hCPD : Matrix.IsStrictlyCPD P (rbfKernel φ ε)) (b : Module.Basis (Fin Q) ℝ P)
    {xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective xStencil)
    (huni : ∀ q ∈ P, (∀ k : Fin nLoc, q (xStencil k) = 0) → q = 0) (j k : Fin nLoc) :
    rbfCardinalBasis φ ε xStencil (fun l x ↦ (b l : _ → ℝ) x) j (xStencil k) =
      if k = j then 1 else 0 :=
  (rbfCardinalBasis_mem_and_eval hCPD b hx huni j).2 k
/-- Cardinal basis representation $s_u = \sum_{j} u(x_{i_j}) s_j$. -/
theorem rbfInterpolant_eq_sum_cardinalBasis (φ : ℝ → ℝ) (ε : ℝ)
    (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d))
    (bPoly : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    rbfInterpolant φ ε xStencil bPoly u =
      ∑ j : Fin nLoc, u (xStencil j) • rbfCardinalBasis φ ε xStencil bPoly j := by
  have happend : Fin.append (fun j : Fin nLoc ↦ u (xStencil j)) (0 : Fin Q → ℝ) =
      ∑ j : Fin nLoc, u (xStencil j) • Fin.append (Pi.single j (1 : ℝ)) (0 : Fin Q → ℝ) := by
    ext idx
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
    cases s with
    | inl m =>
      simp [finSumFinEquiv_apply_left, Fin.append_left, Finset.sum_apply, Pi.smul_apply,
        Pi.single_apply]
    | inr k => simp [finSumFinEquiv_apply_right, Fin.append_right]
  have hcoeffs : rbfInterpCoeffs φ ε xStencil bPoly (fun j ↦ u (xStencil j)) =
      ∑ j : Fin nLoc, u (xStencil j) • rbfInterpCoeffs φ ε xStencil bPoly (Pi.single j 1) := by
    rw [rbfInterpCoeffs_def, happend, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mulVec_smul, rbfInterpCoeffs_def]
  ext x
  simp only [rbfInterpolant_def, rbfCardinalBasis_def, hcoeffs, rbfExpansion_def, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Pointwise cardinal basis expansion $s_u(x) = \sum_{j} u(x_{i_j}) s_j(x)$. -/
theorem rbfInterpolant_apply_eq_sum (φ : ℝ → ℝ) (ε : ℝ)
    (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d))
    (bPoly : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rbfInterpolant φ ε xStencil bPoly u x =
      ∑ j : Fin nLoc, u (xStencil j) * rbfCardinalBasis φ ε xStencil bPoly j x := by
  rw [rbfInterpolant_eq_sum_cardinalBasis]
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
/-- Action of a linear operator $\mathcal{L}$ on the RBF interpolant at a center node $x_i$. -/
theorem apply_rbfInterpolant_eq_sum (φ : ℝ → ℝ) (ε : ℝ)
    (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d))
    (bPoly : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (LOp : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (xi : EuclideanSpace ℝ (Fin d)) :
    LOp (rbfInterpolant φ ε xStencil bPoly u) xi =
      ∑ j : Fin nLoc, u (xStencil j) * LOp (rbfCardinalBasis φ ε xStencil bPoly j) xi := by
  rw [rbfInterpolant_eq_sum_cardinalBasis, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
/-- Local RBF-FD stencil weights $w^i_j = (\mathcal{L} s_j)(x_i)$. -/
noncomputable def rbfFdWeights (φ : ℝ → ℝ) (ε : ℝ)
    (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d))
    (bPoly : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (LOp : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (xi : EuclideanSpace ℝ (Fin d)) : Fin nLoc → ℝ :=
  fun j ↦ LOp (rbfCardinalBasis φ ε xStencil bPoly j) xi
/-- Definitional formula for `rbfFdWeights`. -/
theorem rbfFdWeights_def (φ : ℝ → ℝ) (ε : ℝ) (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d))
    (bPoly : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (LOp : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (xi : EuclideanSpace ℝ (Fin d)) :
    rbfFdWeights φ ε xStencil bPoly LOp xi =
      fun j ↦ LOp (rbfCardinalBasis φ ε xStencil bPoly j) xi := rfl
/-- Pointwise evaluation of `rbfFdWeights`. -/
@[simp, grind =]
theorem rbfFdWeights_apply (φ : ℝ → ℝ) (ε : ℝ) (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d))
    (bPoly : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (LOp : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (xi : EuclideanSpace ℝ (Fin d)) (j : Fin nLoc) :
    rbfFdWeights φ ε xStencil bPoly LOp xi j =
      LOp (rbfCardinalBasis φ ε xStencil bPoly j) xi := rfl
/-- Auxiliary polynomial Lagrange multipliers $\tilde{w}^i \in \mathbb{R}^Q$ in the weight
system. -/
noncomputable def rbfFdAuxWeights (φ : ℝ → ℝ) (ε : ℝ)
    (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d))
    (bPoly : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (LOp : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (xi : EuclideanSpace ℝ (Fin d)) : Fin Q → ℝ :=
  let rhs := Fin.append (fun m : Fin nLoc ↦ LOp (rbfAt φ ε (xStencil m)) xi)
    (fun l : Fin Q ↦ LOp (bPoly l) xi)
  fun k ↦ ((rbfSaddleMatrix φ ε xStencil bPoly)⁻¹ *ᵥ rhs) (Fin.natAdd nLoc k)
/-- Definitional formula for `rbfFdAuxWeights`. -/
theorem rbfFdAuxWeights_def (φ : ℝ → ℝ) (ε : ℝ) (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d))
    (bPoly : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (LOp : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (xi : EuclideanSpace ℝ (Fin d)) :
    rbfFdAuxWeights φ ε xStencil bPoly LOp xi =
      let rhs := Fin.append (fun m : Fin nLoc ↦ LOp (rbfAt φ ε (xStencil m)) xi)
        (fun l : Fin Q ↦ LOp (bPoly l) xi)
      fun k ↦ ((rbfSaddleMatrix φ ε xStencil bPoly)⁻¹ *ᵥ rhs) (Fin.natAdd nLoc k) := rfl
/-- Symmetric saddle-point linear system for the RBF-FD stencil weights:
$\widetilde{A}^i [w^i; \tilde{w}^i] = [\mathcal{L}\Phi^i; \mathcal{L}\mathbf{p}^i]$. -/
theorem rbfFdWeights_saddleSystem {φ : ℝ → ℝ} {ε : ℝ}
    {P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hCPD : Matrix.IsStrictlyCPD P (rbfKernel φ ε)) (b : Module.Basis (Fin Q) ℝ P)
    {xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective xStencil)
    (huni : ∀ q ∈ P, (∀ k : Fin nLoc, q (xStencil k) = 0) → q = 0)
    (LOp : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (xi : EuclideanSpace ℝ (Fin d)) :
    let bPoly := fun l x ↦ (b l : _ → ℝ) x
    let rhs := Fin.append (fun m : Fin nLoc ↦ LOp (rbfAt φ ε (xStencil m)) xi)
      (fun l : Fin Q ↦ LOp (bPoly l) xi)
    rbfSaddleMatrix φ ε xStencil bPoly *ᵥ
      Fin.append (rbfFdWeights φ ε xStencil bPoly LOp xi)
        (rbfFdAuxWeights φ ε xStencil bPoly LOp xi) = rhs := by
  intro bPoly rhs
  have hU := isUnit_rbfSaddleMatrix hCPD b hx huni
  let A := rbfSaddleMatrix φ ε xStencil bPoly
  have hsymm : A⁻¹ᵀ = A⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, rbfSaddleMatrix_transpose]
  have hw_eq : rbfFdWeights φ ε xStencil bPoly LOp xi =
      fun j : Fin nLoc ↦ (A⁻¹ *ᵥ rhs) (Fin.castAdd Q j) := by
    ext j
    rw [rbfFdWeights_apply, rbfCardinalBasis_def]
    let coeffs := rbfInterpCoeffs φ ε xStencil bPoly (Pi.single j 1)
    have hexp : rbfExpansion φ ε xStencil bPoly
        (fun m ↦ coeffs (Fin.castAdd Q m)) (fun k ↦ coeffs (Fin.natAdd nLoc k)) =
        (∑ m : Fin nLoc, coeffs (Fin.castAdd Q m) • rbfAt φ ε (xStencil m)) +
          ∑ k : Fin Q, coeffs (Fin.natAdd nLoc k) • bPoly k := by
      ext x; simp [rbfExpansion_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hexp, map_add, map_sum, map_sum]
    simp only [Pi.add_apply, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    have hdot : (∑ m : Fin nLoc, coeffs (Fin.castAdd Q m) * LOp (rbfAt φ ε (xStencil m)) xi) +
        ∑ k : Fin Q, coeffs (Fin.natAdd nLoc k) * LOp (bPoly k) xi =
        dotProduct coeffs rhs := by
      unfold dotProduct
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ ↦ by
          simp [finSumFinEquiv_apply_left, rhs, Fin.append_left]
      · exact Finset.sum_congr rfl fun _ _ ↦ by
          simp [finSumFinEquiv_apply_right, rhs, Fin.append_right]
    rw [hdot]
    have hcej : coeffs = A⁻¹ *ᵥ Fin.append (Pi.single j 1) 0 := rfl
    have hej : Fin.append (Pi.single j (1 : ℝ)) (0 : Fin Q → ℝ) =
        Pi.single (Fin.castAdd Q j) 1 := by
      ext idx
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
      cases s with
      | inl m =>
        have hinj_eq : (Fin.castAdd Q m = Fin.castAdd Q j) ↔ (m = j) :=
          (Fin.castAdd_injective nLoc Q).eq_iff
        simp [finSumFinEquiv_apply_left, Fin.append_left, Pi.single_apply, hinj_eq]
      | inr k =>
        have hne : Fin.natAdd nLoc k ≠ Fin.castAdd Q j := by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega
        simp [finSumFinEquiv_apply_right, Fin.append_right, hne]
    calc dotProduct coeffs rhs
        = dotProduct (A⁻¹ *ᵥ Pi.single (Fin.castAdd Q j) 1) rhs := by rw [hcej, hej]
      _ = dotProduct (Pi.single (Fin.castAdd Q j) 1) (A⁻¹ᵀ *ᵥ rhs) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = (A⁻¹ *ᵥ rhs) (Fin.castAdd Q j) := by
          rw [hsymm]; simp [dotProduct, Pi.single_apply]
  have happ : Fin.append (rbfFdWeights φ ε xStencil bPoly LOp xi)
      (rbfFdAuxWeights φ ε xStencil bPoly LOp xi) = A⁻¹ *ᵥ rhs := by
    rw [hw_eq, rbfFdAuxWeights_def]
    exact (split_fin_add (A⁻¹ *ᵥ rhs)).symm
  rw [happ]
  exact mulVec_inv_self hU rhs
/-- Exact polynomial reproduction of the local RBF interpolant: $s_q = q$ for every $q \in P$. -/
theorem rbfInterpolant_eq_of_mem_poly {φ : ℝ → ℝ} {ε : ℝ}
    {P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hCPD : Matrix.IsStrictlyCPD P (rbfKernel φ ε)) (b : Module.Basis (Fin Q) ℝ P)
    {xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective xStencil)
    (huni : ∀ q ∈ P, (∀ k : Fin nLoc, q (xStencil k) = 0) → q = 0)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ P) :
    rbfInterpolant φ ε xStencil (fun l x ↦ (b l : _ → ℝ) x) q = q := by
  let bPoly : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ := fun l x ↦ (b l : _ → ℝ) x
  obtain ⟨_, _, huniq⟩ := existsUnique_rbfAugmentedSpace_eval hCPD b hx huni q
  have hq_mem : q ∈ rbfAugmentedSpace φ ε xStencil bPoly := by
    refine ⟨0, fun l ↦ b.repr ⟨q, hq⟩ l, fun _ ↦ by simp, ?_⟩
    have hfun : q = ∑ l : Fin Q, b.repr ⟨q, hq⟩ l • bPoly l := by
      simpa only [Submodule.subtype_apply, map_sum, map_smul, bPoly] using
        congrArg (Submodule.subtype P) (b.sum_repr ⟨q, hq⟩).symm
    ext x; conv_lhs => rw [hfun]
    simp [rbfExpansion_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact (huniq (rbfInterpolant φ ε xStencil bPoly q)
    (rbfInterpolant_mem_and_eval hCPD b hx huni q)).trans
    (huniq q ⟨hq_mem, fun _ ↦ rfl⟩).symm
/-- Exact differential operator reproduction on $P$:
$\sum_{j} w^i_j q(x_{i_j}) = (\mathcal{L} q)(x_i)$ for every $q \in P$. -/
theorem sum_rbfFdWeights_mul_poly_eq {φ : ℝ → ℝ} {ε : ℝ}
    {P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hCPD : Matrix.IsStrictlyCPD P (rbfKernel φ ε)) (b : Module.Basis (Fin Q) ℝ P)
    {xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective xStencil)
    (huni : ∀ q ∈ P, (∀ k : Fin nLoc, q (xStencil k) = 0) → q = 0)
    (LOp : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (xi : EuclideanSpace ℝ (Fin d)) {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ P) :
    let bPoly := fun l x ↦ (b l : _ → ℝ) x
    ∑ j : Fin nLoc, rbfFdWeights φ ε xStencil bPoly LOp xi j * q (xStencil j) = LOp q xi := by
  intro bPoly
  have h1 := apply_rbfInterpolant_eq_sum φ ε xStencil bPoly LOp q xi
  rw [rbfInterpolant_eq_of_mem_poly hCPD b hx huni hq] at h1
  rw [h1]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [rbfFdWeights_apply, mul_comm]
/-- Without polynomial augmentation ($Q = 0$, $P = \bot$), the stencil weight system reduces to
$A^i w^i = \mathcal{L}\Phi^i$. -/
theorem rbfFdWeights_polyFree_system {φ : ℝ → ℝ} {ε : ℝ}
    (hCPD : Matrix.IsStrictlyCPD (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) (rbfKernel φ ε))
    {xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective xStencil)
    (LOp : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (xi : EuclideanSpace ℝ (Fin d)) :
    localRbfMatrix φ ε xStencil *ᵥ
      rbfFdWeights φ ε xStencil (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin d) → ℝ) LOp xi =
      fun m : Fin nLoc ↦ LOp (rbfAt φ ε (xStencil m)) xi := by
  let b0 : Module.Basis (Fin 0) ℝ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) :=
    Module.Basis.empty _
  have hbPoly : (fun l : Fin 0 ↦ fun x : EuclideanSpace ℝ (Fin d) ↦ (b0 l : _ → ℝ) x) =
      Fin.elim0 := by ext l; exact Fin.elim0 l
  have huni0 : ∀ q ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)),
      (∀ k : Fin nLoc, q (xStencil k) = 0) → q = 0 := fun _ hq _ ↦ (Submodule.mem_bot ℝ).mp hq
  have hsys := rbfFdWeights_saddleSystem hCPD b0 hx huni0 LOp xi
  dsimp only at hsys
  rw [rbfSaddleMatrix_mulVec_append_eq_iff] at hsys
  ext m
  simpa [hbPoly, Matrix.mulVec, dotProduct, localRbfMatrix_def, mul_comm] using hsys.1 m

/-! #### Dirichlet Boundary Value Problem Discretization -/

/-- Global RBF-FD row-wise stencil matrix $L \in \mathbb{R}^{N_I \times (N_I + N_B)}$. -/
def globalStencilMatrix (stencilIdx : Fin N_I → Fin nLoc → Fin (N_I + N_B))
    (w : Fin N_I → Fin nLoc → ℝ) : Matrix (Fin N_I) (Fin (N_I + N_B)) ℝ :=
  Matrix.of fun i k ↦ ∑ j : Fin nLoc, if k = stencilIdx i j then w i j else 0
/-- Definitional formula for `globalStencilMatrix`. -/
theorem globalStencilMatrix_def (stencilIdx : Fin N_I → Fin nLoc → Fin (N_I + N_B))
    (w : Fin N_I → Fin nLoc → ℝ) :
    globalStencilMatrix stencilIdx w =
      Matrix.of fun i k ↦ ∑ j : Fin nLoc, if k = stencilIdx i j then w i j else 0 := rfl
/-- For an injective local stencil map `stencilIdx i`, entry $(i, \mathrm{stencilIdx}\,i\,j)$ of
`globalStencilMatrix` equals $w^i_j$. -/
theorem globalStencilMatrix_apply_stencil {stencilIdx : Fin N_I → Fin nLoc → Fin (N_I + N_B)}
    (w : Fin N_I → Fin nLoc → ℝ) {i : Fin N_I} (hinj : Function.Injective (stencilIdx i))
    (j : Fin nLoc) : globalStencilMatrix stencilIdx w i (stencilIdx i j) = w i j := by
  simp [globalStencilMatrix_def, hinj.eq_iff]
/-- Action of `globalStencilMatrix` on any global nodal vector $u \in \mathbb{R}^{N_I + N_B}$. -/
@[simp, grind =]
theorem globalStencilMatrix_mulVec_apply (stencilIdx : Fin N_I → Fin nLoc → Fin (N_I + N_B))
    (w : Fin N_I → Fin nLoc → ℝ) (u : Fin (N_I + N_B) → ℝ) (i : Fin N_I) :
    (globalStencilMatrix stencilIdx w *ᵥ u) i = ∑ j : Fin nLoc, w i j * u (stencilIdx i j) := by
  simp only [Matrix.mulVec, dotProduct, globalStencilMatrix_def, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp
/-- Interior stiffness submatrix $L^I \in \mathbb{R}^{N_I \times N_I}$. -/
def interiorStiffnessMatrix (L : Matrix (Fin N_I) (Fin (N_I + N_B)) ℝ) :
    Matrix (Fin N_I) (Fin N_I) ℝ :=
  Matrix.of fun i k ↦ L i (Fin.castAdd N_B k)
/-- Definitional formula for `interiorStiffnessMatrix`. -/
theorem interiorStiffnessMatrix_def (L : Matrix (Fin N_I) (Fin (N_I + N_B)) ℝ) :
    interiorStiffnessMatrix L = Matrix.of fun i k ↦ L i (Fin.castAdd N_B k) := rfl
/-- Entrywise evaluation of `interiorStiffnessMatrix`. -/
@[simp, grind =]
theorem interiorStiffnessMatrix_apply (L : Matrix (Fin N_I) (Fin (N_I + N_B)) ℝ)
    (i k : Fin N_I) : interiorStiffnessMatrix L i k = L i (Fin.castAdd N_B k) := rfl
/-- Boundary stencil weight submatrix $L^B \in \mathbb{R}^{N_I \times N_B}$. -/
def boundaryWeightMatrix (L : Matrix (Fin N_I) (Fin (N_I + N_B)) ℝ) :
    Matrix (Fin N_I) (Fin N_B) ℝ :=
  Matrix.of fun i k ↦ L i (Fin.natAdd N_I k)
/-- Definitional formula for `boundaryWeightMatrix`. -/
theorem boundaryWeightMatrix_def (L : Matrix (Fin N_I) (Fin (N_I + N_B)) ℝ) :
    boundaryWeightMatrix L = Matrix.of fun i k ↦ L i (Fin.natAdd N_I k) := rfl
/-- Entrywise evaluation of `boundaryWeightMatrix`. -/
@[simp, grind =]
theorem boundaryWeightMatrix_apply (L : Matrix (Fin N_I) (Fin (N_I + N_B)) ℝ)
    (i : Fin N_I) (k : Fin N_B) : boundaryWeightMatrix L i k = L i (Fin.natAdd N_I k) := rfl
/-- Decomposition of $L [u_I; u_B]$ into $L^I u_I + L^B u_B$. -/
theorem globalStencil_mulVec_append (L : Matrix (Fin N_I) (Fin (N_I + N_B)) ℝ)
    (uI : Fin N_I → ℝ) (uB : Fin N_B → ℝ) :
    L *ᵥ Fin.append uI uB = interiorStiffnessMatrix L *ᵥ uI + boundaryWeightMatrix L *ᵥ uB := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, interiorStiffnessMatrix_apply,
    boundaryWeightMatrix_apply]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by simp [finSumFinEquiv_apply_left, Fin.append_left]
  · exact Finset.sum_congr rfl fun _ _ ↦ by simp [finSumFinEquiv_apply_right, Fin.append_right]
/-- Boundary-eliminated interior right-hand side
$\tilde{\mathbf{f}} = \mathbf{f} - L^B \mathbf{g}$. -/
def tildeF (L : Matrix (Fin N_I) (Fin (N_I + N_B)) ℝ) (f : Fin N_I → ℝ) (g : Fin N_B → ℝ) :
    Fin N_I → ℝ :=
  f - boundaryWeightMatrix L *ᵥ g
/-- Definitional formula for `tildeF`. -/
theorem tildeF_def (L : Matrix (Fin N_I) (Fin (N_I + N_B)) ℝ) (f : Fin N_I → ℝ)
    (g : Fin N_B → ℝ) : tildeF L f g = f - boundaryWeightMatrix L *ᵥ g := rfl
/-- Entrywise evaluation of `tildeF`. -/
@[simp, grind =]
theorem tildeF_apply (L : Matrix (Fin N_I) (Fin (N_I + N_B)) ℝ) (f : Fin N_I → ℝ)
    (g : Fin N_B → ℝ) (i : Fin N_I) :
    tildeF L f g i = f i - (boundaryWeightMatrix L *ᵥ g) i := rfl
/-- Full compact RBF-FD Dirichlet discretization matrix
$\begin{bmatrix} L^I & L^B \\ 0 & I_{N_B} \end{bmatrix}$. -/
def rbfFdSystemMatrix (L : Matrix (Fin N_I) (Fin (N_I + N_B)) ℝ) :
    Matrix (Fin (N_I + N_B)) (Fin (N_I + N_B)) ℝ :=
  (Matrix.fromBlocks (interiorStiffnessMatrix L) (boundaryWeightMatrix L) 0 1).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm
/-- Definitional formula for `rbfFdSystemMatrix`. -/
theorem rbfFdSystemMatrix_def (L : Matrix (Fin N_I) (Fin (N_I + N_B)) ℝ) :
    rbfFdSystemMatrix L =
      (Matrix.fromBlocks (interiorStiffnessMatrix L) (boundaryWeightMatrix L) 0 1).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := rfl
/-- Action of `rbfFdSystemMatrix L` on a partitioned vector `Fin.append uI uB`. -/
theorem rbfFdSystemMatrix_mulVec_append (L : Matrix (Fin N_I) (Fin (N_I + N_B)) ℝ)
    (uI : Fin N_I → ℝ) (uB : Fin N_B → ℝ) :
    rbfFdSystemMatrix L *ᵥ Fin.append uI uB = Fin.append (L *ᵥ Fin.append uI uB) uB := by
  ext idx
  rw [rbfFdSystemMatrix_def, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm,
    Matrix.fromBlocks_mulVec]
  simp only [Function.comp_apply, Matrix.zero_mulVec, Matrix.one_mulVec, zero_add,
    append_comp_finSumFinEquiv_inl, append_comp_finSumFinEquiv_inr]
  rw [← globalStencil_mulVec_append L uI uB]
  exact finSumFinEquiv_symm_append (L *ᵥ Fin.append uI uB) uB idx
/-- Equivalence between the full compact RBF-FD system and the boundary-eliminated interior
stiffness system $L^I \mathbf{u}_I = \tilde{\mathbf{f}}$ with $\mathbf{u}_B = \mathbf{g}$. -/
theorem rbfFdSystemMatrix_mulVec_append_iff (L : Matrix (Fin N_I) (Fin (N_I + N_B)) ℝ)
    (uI f : Fin N_I → ℝ) (uB g : Fin N_B → ℝ) :
    rbfFdSystemMatrix L *ᵥ Fin.append uI uB = Fin.append f g ↔
      uB = g ∧ interiorStiffnessMatrix L *ᵥ uI = tildeF L f g := by
  rw [rbfFdSystemMatrix_mulVec_append, fin_append_eq_iff, globalStencil_mulVec_append, tildeF_def]
  exact ⟨fun ⟨hI, hB⟩ ↦ ⟨hB, hB ▸ eq_sub_iff_add_eq.mpr hI⟩,
    fun ⟨hB, hI⟩ ↦ ⟨hB ▸ eq_sub_iff_add_eq.mp hI, hB⟩⟩

/-! ### 2. POD-based Reduced Basis Method -/

/-- Set $\mathcal{W}_{n_{\mathrm{POD}}} = \{W \in \mathbb{R}^{N \times n_{\mathrm{POD}}} :
W^T W = I_{n_{\mathrm{POD}}}\}$ of all $n_{\mathrm{POD}}$-dimensional orthonormal basis matrices. -/
def orthonormalBases (N nPOD : ℕ) : Set (Matrix (Fin N) (Fin nPOD) ℝ) :=
  {W | Wᵀ * W = 1}
/-- Definitional formula for `orthonormalBases`. -/
theorem orthonormalBases_def (N nPOD : ℕ) : orthonormalBases N nPOD = {W | Wᵀ * W = 1} := rfl
/-- Membership characterization for `orthonormalBases`. -/
@[simp, grind =]
theorem mem_orthonormalBases_iff {W : Matrix (Fin N) (Fin nPOD) ℝ} :
    W ∈ orthonormalBases N nPOD ↔ Wᵀ * W = 1 := Iff.rfl
/-- `orthonormalBases N nPOD` is nonempty if and only if $n_{\mathrm{POD}} \le N$. -/
theorem nonempty_orthonormalBases_iff : (orthonormalBases N nPOD).Nonempty ↔ nPOD ≤ N := by
  constructor
  · rintro ⟨W, hW⟩
    rw [mem_orthonormalBases_iff] at hW
    have hcard : Fintype.card (Fin nPOD) = (1 : Matrix (Fin nPOD) (Fin nPOD) ℝ).rank := by simp
    calc nPOD = Fintype.card (Fin nPOD) := (Fintype.card_fin nPOD).symm
      _ = (Wᵀ * W).rank := by rw [hW, hcard]
      _ ≤ W.rank := Matrix.rank_mul_le_right Wᵀ W
      _ ≤ Fintype.card (Fin N) := W.rank_le_card_height
      _ = N := Fintype.card_fin N
  · intro hn
    refine ⟨Matrix.of fun i j ↦ if i.val = j.val then 1 else 0, ?_⟩
    rw [mem_orthonormalBases_iff]
    ext j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rcases eq_or_ne j k with rfl | hjk
    · rw [Finset.sum_eq_single (Fin.castLE hn j)]
      · simp
      · intro i _ hi; simp [show i.val ≠ j.val from fun hv ↦ hi (Fin.ext hv)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine (Finset.sum_eq_zero fun i _ ↦ ?_).trans (by simp [hjk])
      by_cases hij : i.val = j.val
      · simp [hij, Fin.val_ne_of_ne hjk]
      · simp [hij]
/-- Isometric Euclidean norm preservation for $W \in \mathcal{W}_{n_{\mathrm{POD}}}$:
$\|W c\|_2 = \|c\|_2$. -/
theorem norm_mulVec_of_mem_orthonormalBases {W : Matrix (Fin N) (Fin nPOD) ℝ}
    (hW : W ∈ orthonormalBases N nPOD) (c : EuclideanSpace ℝ (Fin nPOD)) :
    ‖WithLp.toLp 2 (W *ᵥ c.ofLp)‖ = ‖c‖ := by
  have hWc : WithLp.toLp 2 (W *ᵥ c.ofLp) = W.toEuclideanLin c := rfl
  rw [hWc, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  have hquad := W.inner_toEuclideanLin_toEuclideanLin (1 : Matrix (Fin N) (Fin N) ℝ) c
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
    Matrix.conjTranspose_eq_transpose_of_trivial, mem_orthonormalBases_iff.mp hW] using hquad
/-- Symmetry of the orthogonal projection matrix $W W^T$. -/
theorem projMatrix_transpose (N nPOD : ℕ) (W : Matrix (Fin N) (Fin nPOD) ℝ) :
    (W * Wᵀ)ᵀ = W * Wᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
/-- Idempotence of the orthogonal projection matrix $W W^T$ when
$W \in \mathcal{W}_{n_{\mathrm{POD}}}$. -/
theorem projMatrix_mul_self {W : Matrix (Fin N) (Fin nPOD) ℝ}
    (hW : W ∈ orthonormalBases N nPOD) : (W * Wᵀ) * (W * Wᵀ) = W * Wᵀ := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ W Wᵀ, mem_orthonormalBases_iff.mp hW, Matrix.one_mul]
/-- Snapshot matrix $S \in \mathbb{R}^{N \times n_s}$ whose $j$-th column is `u j`. -/
def snapshotMatrix (u : Fin ns → EuclideanSpace ℝ (Fin N)) : Matrix (Fin N) (Fin ns) ℝ :=
  Matrix.of fun i j ↦ u j i
/-- Definitional formula for `snapshotMatrix`. -/
theorem snapshotMatrix_def (u : Fin ns → EuclideanSpace ℝ (Fin N)) :
    snapshotMatrix u = Matrix.of fun i j ↦ u j i := rfl
/-- Entrywise evaluation of `snapshotMatrix`. -/
@[simp, grind =]
theorem snapshotMatrix_apply (u : Fin ns → EuclideanSpace ℝ (Fin N)) (i : Fin N) (j : Fin ns) :
    snapshotMatrix u i j = u j i := rfl
/-- Rectangular diagonal singular-value matrix $\Sigma = \mathrm{diag}(\sigma_1, \dots, \sigma_r)
\in \mathbb{R}^{N \times n_s}$. -/
def svdDiagMatrix (N ns r : ℕ) (σ : Fin r → ℝ) : Matrix (Fin N) (Fin ns) ℝ :=
  Matrix.of fun i j ↦ if h : i.val = j.val ∧ i.val < r then σ ⟨i.val, h.2⟩ else 0
/-- Definitional formula for `svdDiagMatrix`. -/
theorem svdDiagMatrix_def (N ns r : ℕ) (σ : Fin r → ℝ) :
    svdDiagMatrix N ns r σ =
      Matrix.of fun i j ↦ if h : i.val = j.val ∧ i.val < r then σ ⟨i.val, h.2⟩ else 0 := rfl
/-- Entrywise evaluation of `svdDiagMatrix`. -/
@[simp, grind =]
theorem svdDiagMatrix_apply (N ns r : ℕ) (σ : Fin r → ℝ) (i : Fin N) (j : Fin ns) :
    svdDiagMatrix N ns r σ i j =
      if h : i.val = j.val ∧ i.val < r then σ ⟨i.val, h.2⟩ else 0 := rfl
/-- Full singular value decomposition predicate $S = U \Sigma Z^T$ with rank
$r \le \min(N, n_s)$, orthogonal $U, Z$, and decreasing positive singular values. -/
structure IsSVD (S : Matrix (Fin N) (Fin ns) ℝ) (r : ℕ)
    (U : Matrix (Fin N) (Fin N) ℝ) (σ : Fin r → ℝ) (Z : Matrix (Fin ns) (Fin ns) ℝ) : Prop where
  rank_le : r ≤ min N ns
  orth_left : Uᵀ * U = 1
  orth_right : Zᵀ * Z = 1
  antitone_sigma : Antitone σ
  pos_sigma : ∀ k : Fin r, 0 < σ k
  eq_mul : S = U * svdDiagMatrix N ns r σ * Zᵀ
/-- Definitional characterization of `IsSVD`. -/
theorem isSVD_iff {S : Matrix (Fin N) (Fin ns) ℝ} {U : Matrix (Fin N) (Fin N) ℝ}
    {σ : Fin r → ℝ} {Z : Matrix (Fin ns) (Fin ns) ℝ} :
    IsSVD S r U σ Z ↔
      r ≤ min N ns ∧ Uᵀ * U = 1 ∧ Zᵀ * Z = 1 ∧ Antitone σ ∧ (∀ k : Fin r, 0 < σ k) ∧
        S = U * svdDiagMatrix N ns r σ * Zᵀ :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩
/-- Every real matrix $S \in \mathbb{R}^{N \times n_s}$ admits a singular value decomposition
satisfying `IsSVD`. -/
theorem exists_isSVD (S : Matrix (Fin N) (Fin ns) ℝ) :
    ∃ (rk : ℕ) (U : Matrix (Fin N) (Fin N) ℝ) (σ : Fin rk → ℝ) (Z : Matrix (Fin ns) (Fin ns) ℝ),
      IsSVD S rk U σ Z := by
  let A := S.toEuclideanLin
  let e := EuclideanSpace.basisFun (Fin ns) ℝ
  let f := EuclideanSpace.basisFun (Fin N) ℝ
  obtain ⟨U_op, V_op, hfact⟩ := A.exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  let rk := Module.finrank ℝ (LinearMap.range A)
  have hr_ns : rk ≤ ns := by simpa [rk, finrank_euclideanSpace] using A.finrank_range_le
  have hr_N : rk ≤ N := by simpa [rk, finrank_euclideanSpace] using Submodule.finrank_le A.range
  let σ : Fin rk → ℝ := fun k ↦ A.singularValues k.val
  have hσ_pos : ∀ k : Fin rk, 0 < σ k := fun k ↦ by
    refine lt_of_le_of_ne (A.singularValues_nonneg k.val) fun hz ↦ ?_
    exact absurd ((A.singularValues_eq_zero_iff_le_finrank_range).mp hz.symm)
      (not_le_of_gt k.isLt)
  let U_clm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    U_op.toContinuousLinearEquiv.toContinuousLinearMap
  let V_clm : EuclideanSpace ℝ (Fin ns) →L[ℝ] EuclideanSpace ℝ (Fin ns) :=
    V_op.toContinuousLinearEquiv.toContinuousLinearMap
  let U_mat : Matrix (Fin N) (Fin N) ℝ := (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ)).symm U_clm
  let Vt_mat : Matrix (Fin ns) (Fin ns) ℝ :=
    (Matrix.toEuclideanCLM (n := Fin ns) (𝕜 := ℝ)).symm V_clm
  let Z_mat : Matrix (Fin ns) (Fin ns) ℝ := Vt_matᵀ
  have hU_unit : U_mat ∈ Matrix.unitaryGroup (Fin N) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM]; intro x y; simp [U_mat, U_clm]
  have hVt_unit : Vt_mat ∈ Matrix.unitaryGroup (Fin ns) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM]; intro x y; simp [Vt_mat, V_clm]
  have hU_orth : U_matᵀ * U_mat = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU_unit)
  have hZ_orth : Z_matᵀ * Z_mat = 1 := by
    have hVVt : Vt_mat * Vt_matᵀ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hVt_unit)
    simpa [Z_mat] using hVVt
  have hD_eq : (Matrix.of fun (j : Fin N) (i : Fin ns) ↦
      if (j : ℕ) = (i : ℕ) then algebraMap ℝ ℝ (A.singularValues (i : ℕ)) else 0) =
      svdDiagMatrix N ns rk σ := by
    ext j i
    rw [Matrix.of_apply, svdDiagMatrix_apply]
    split_ifs with h1 h2 h2
    · simp [σ, h1]
    · have hnot : ¬ (j : ℕ) < rk := fun hjr ↦ h2 ⟨h1, hjr⟩
      simp [(A.singularValues_eq_zero_iff_le_finrank_range).mpr (by omega : rk ≤ (i : ℕ))]
    · exact absurd h2.1 h1
    · rfl
  have hS_eq : S = U_mat * svdDiagMatrix N ns rk σ * Z_matᵀ := by
    refine Matrix.toEuclideanLin.injective ?_
    have hU_lin : (U_op : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) =
        U_mat.toEuclideanLin := by
      rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]; simp [U_mat, U_clm]
    have hV_lin : (V_op : EuclideanSpace ℝ (Fin ns) →ₗ[ℝ] EuclideanSpace ℝ (Fin ns)) =
        Vt_mat.toEuclideanLin := by
      rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]; simp [Vt_mat, V_clm]
    rw [show Z_matᵀ = Vt_mat from Matrix.transpose_transpose Vt_mat]
    change A = _
    rw [hfact, hD_eq, ← Matrix.toEuclideanLin_eq_toLin_orthonormal, hU_lin, hV_lin]
    ext x; simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.mul_assoc]
  exact ⟨rk, U_mat, σ, Z_mat, le_min hr_N hr_ns, hU_orth, hZ_orth,
    fun _ _ hab ↦ A.singularValues_antitone hab, hσ_pos, hS_eq⟩
/-- POD reduced basis $V \in \mathbb{R}^{N \times n_{\mathrm{POD}}}$ formed by the first
$n_{\mathrm{POD}}$ columns of $U$. -/
def podBasis (U : Matrix (Fin N) (Fin N) ℝ) (nPOD : ℕ) (hn : nPOD ≤ N) :
    Matrix (Fin N) (Fin nPOD) ℝ :=
  Matrix.of fun i j ↦ U i (Fin.castLE hn j)
/-- Definitional formula for `podBasis`. -/
theorem podBasis_def (U : Matrix (Fin N) (Fin N) ℝ) (nPOD : ℕ) (hn : nPOD ≤ N) :
    podBasis U nPOD hn = Matrix.of fun i j ↦ U i (Fin.castLE hn j) := rfl
/-- Entrywise evaluation of `podBasis`. -/
@[simp, grind =]
theorem podBasis_apply (U : Matrix (Fin N) (Fin N) ℝ) (nPOD : ℕ) (hn : nPOD ≤ N)
    (i : Fin N) (j : Fin nPOD) : podBasis U nPOD hn i j = U i (Fin.castLE hn j) := rfl
/-- If $U^T U = I_N$, then `podBasis U nPOD hn` belongs to `orthonormalBases N nPOD`. -/
theorem podBasis_mem_orthonormalBases {U : Matrix (Fin N) (Fin N) ℝ}
    (hU : Uᵀ * U = 1) (nPOD : ℕ) (hn : nPOD ≤ N) :
    podBasis U nPOD hn ∈ orthonormalBases N nPOD := by
  rw [mem_orthonormalBases_iff]
  ext j k
  have hjk := congrArg (fun M ↦ M (Fin.castLE hn j) (Fin.castLE hn k)) hU
  simpa [Matrix.mul_apply, Matrix.one_apply, (Fin.castLE_injective hn).eq_iff] using hjk
/-- Total squared Euclidean projection-recovery error
$\sum_{j=1}^{n_s} \|\mathbf{u}_{\mu^j} - W W^T \mathbf{u}_{\mu^j}\|_2^2$. -/
noncomputable def podSnapshotError (u : Fin ns → EuclideanSpace ℝ (Fin N))
    (W : Matrix (Fin N) (Fin nPOD) ℝ) : ℝ :=
  ∑ j : Fin ns, ‖u j - WithLp.toLp 2 ((W * Wᵀ) *ᵥ (u j).ofLp)‖ ^ 2
/-- Definitional formula for `podSnapshotError`. -/
theorem podSnapshotError_def (u : Fin ns → EuclideanSpace ℝ (Fin N))
    (W : Matrix (Fin N) (Fin nPOD) ℝ) :
    podSnapshotError u W =
      ∑ j : Fin ns, ‖u j - WithLp.toLp 2 ((W * Wᵀ) *ᵥ (u j).ofLp)‖ ^ 2 := rfl

private lemma frobenius_norm_sq_eq {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    open scoped Matrix.Norms.Frobenius in
    ‖M‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin k, (M i j) ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma podSnapshotError_eq_frobenius_sq (u : Fin ns → EuclideanSpace ℝ (Fin N))
    (W : Matrix (Fin N) (Fin nPOD) ℝ) :
    open scoped Matrix.Norms.Frobenius in
    podSnapshotError u W = ‖snapshotMatrix u - W * Wᵀ * snapshotMatrix u‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [podSnapshotError_def, frobenius_norm_sq_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcol : ((W * Wᵀ) *ᵥ (u j).ofLp) i = (W * Wᵀ * snapshotMatrix u) i j := by
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, snapshotMatrix_apply]
  change ‖(u j).ofLp i - ((W * Wᵀ) *ᵥ (u j).ofLp) i‖ ^ 2 =
    (snapshotMatrix u i j - (W * Wᵀ * snapshotMatrix u) i j) ^ 2
  rw [hcol, Real.norm_eq_abs, sq_abs, snapshotMatrix_apply]

private lemma singularValues_of_isSVD {S : Matrix (Fin N) (Fin ns) ℝ}
    {U : Matrix (Fin N) (Fin N) ℝ} {σ : Fin r → ℝ} {Z : Matrix (Fin ns) (Fin ns) ℝ}
    (hSVD : IsSVD S r U σ Z) (i : ℕ) :
    S.toEuclideanLin.singularValues i = if h : i < r then σ ⟨i, h⟩ else 0 := by
  have hU_unit : U ∈ Matrix.unitaryGroup (Fin N) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff']
    simpa [Matrix.star_eq_conjTranspose] using hSVD.orth_left
  have hZt_unit : Zᵀ ∈ Matrix.unitaryGroup (Fin ns) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa [Matrix.star_eq_conjTranspose] using hSVD.orth_right
  let U_iso := Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨U, hU_unit⟩
  let Zt_iso := Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨Zᵀ, hZt_unit⟩
  let D := svdDiagMatrix N ns r σ
  have hlin : S.toEuclideanLin =
      (U_iso : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) ∘ₗ
        D.toEuclideanLin ∘ₗ
          (Zt_iso : EuclideanSpace ℝ (Fin ns) →ₗ[ℝ] EuclideanSpace ℝ (Fin ns)) := by
    ext x; rw [hSVD.eq_mul]
    simp [U_iso, Zt_iso, D, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.mul_assoc]
  have hsv_eq : S.toEuclideanLin.singularValues = D.toEuclideanLin.singularValues := by
    rw [hlin, LinearMap.singularValues_linearIsometryEquiv_comp,
      LinearMap.singularValues_comp_linearIsometryEquiv]
  rw [hsv_eq]
  let e := EuclideanSpace.basisFun (Fin ns) ℝ
  let μ : Fin ns → ℝ := fun k ↦ (if h : k.val < r then σ ⟨k.val, h⟩ else 0) ^ 2
  have hμ_anti : Antitone μ := by
    intro a b hab
    have hab_val : a.val ≤ b.val := hab
    dsimp only [μ]
    refine pow_le_pow_left₀ ?_ ?_ 2
    · split_ifs with hb
      · exact (hSVD.pos_sigma _).le
      · exact le_rfl
    · split_ifs with hbr har har
      · exact hSVD.antitone_sigma (Fin.mk_le_mk.mpr hab_val)
      · exact absurd (lt_of_le_of_lt hab_val hbr) har
      · exact (hSVD.pos_sigma _).le
      · exact le_rfl
  have hDtD : Dᵀ * D = Matrix.diagonal μ := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, D, svdDiagMatrix_apply,
      Matrix.diagonal_apply, μ]
    rcases eq_or_ne a b with rfl | hab
    · simp only [↓reduceIte]
      by_cases har : a.val < r
      · have haN : a.val < N := lt_of_lt_of_le har (le_trans hSVD.rank_le (min_le_left _ _))
        rw [Finset.sum_eq_single ⟨a.val, haN⟩]
        · simp [har, sq]
        · intro m _ hm; simp [show m.val ≠ a.val from fun hv ↦ hm (Fin.ext hv)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero]
        · simp [har]
        · intro m _; by_cases hma : m.val = a.val <;> simp [hma, har]
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hma : m.val = a.val
      · simp [hma, Fin.val_ne_of_ne hab]
      · simp [hma]
  have heigen : ∀ k : Fin ns,
      (LinearMap.adjoint D.toEuclideanLin ∘ₗ D.toEuclideanLin) (e k) = μ k • e k := by
    intro k
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    have hcomp : Dᵀ.toEuclideanLin (D.toEuclideanLin (e k)) = (Dᵀ * D).toEuclideanLin (e k) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [LinearMap.comp_apply, hcomp, hDtD, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_diagonal_apply_self e μ k
  rcases lt_or_ge i ns with hins | hins
  · have hsq := D.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ_anti
      heigen ⟨i, hins⟩
    have hnn : 0 ≤ (if h : i < r then σ ⟨i, h⟩ else 0) := by
      split_ifs with h
      · exact (hSVD.pos_sigma _).le
      · exact le_rfl
    exact (sq_eq_sq₀ (D.toEuclideanLin.singularValues_nonneg i) hnn).mp hsq
  · have hr_le : r ≤ i := le_trans (le_trans hSVD.rank_le (min_le_right N ns)) hins
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin ns)) ≤ i := by
      simpa [finrank_euclideanSpace] using hins
    rw [D.toEuclideanLin.singularValues_of_finrank_le hfin]
    split_ifs with hi
    · omega
    · rfl
/-- **Exact POD projection error formula**: for an SVD $S = U \Sigma Z^T$ of `snapshotMatrix u` and
$n_{\mathrm{POD}} \le N$, the projection error of `podBasis U nPOD hn` equals the tail sum
$\sum_{i = n_{\mathrm{POD}} + 1}^r \sigma_i^2$. -/
theorem pod_projection_error_eq {u : Fin ns → EuclideanSpace ℝ (Fin N)}
    {U : Matrix (Fin N) (Fin N) ℝ} {σ : Fin r → ℝ} {Z : Matrix (Fin ns) (Fin ns) ℝ}
    (hSVD : IsSVD (snapshotMatrix u) r U σ Z) (hn : nPOD ≤ N) :
    podSnapshotError u (podBasis U nPOD hn) =
      ∑ k : Fin r, if nPOD ≤ k.val then (σ k) ^ 2 else 0 := by
  open scoped Matrix.Norms.Frobenius in
  rw [podSnapshotError_eq_frobenius_sq]
  let V := podBasis U nPOD hn
  let D := svdDiagMatrix N ns r σ
  let Pdiag : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.diagonal fun i : Fin N ↦ if i.val < nPOD then (1 : ℝ) else 0
  have hUP : U * Pdiag = Matrix.of fun x y : Fin N ↦ if y.val < nPOD then U x y else 0 := by
    ext x y; rw [Matrix.mul_diagonal]; simp [mul_ite]
  have hVVt : V * Vᵀ = U * Pdiag * Uᵀ := by
    ext a b
    rw [hUP]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, V, podBasis_apply, Matrix.of_apply]
    symm
    calc ∑ m : Fin N, (if m.val < nPOD then U a m else 0) * U b m
        = ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m.val < nPOD), U a m * U b m := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          split_ifs <;> ring
      _ = ∑ j : Fin nPOD, U a (Fin.castLE hn j) * U b (Fin.castLE hn j) := by
          refine Finset.sum_bij
            (fun (m : Fin N) (hm : m ∈ Finset.univ.filter (fun m : Fin N ↦ m.val < nPOD)) ↦
              (⟨m.val, (Finset.mem_filter.mp hm).2⟩ : Fin nPOD)) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro m₁ _ m₂ _ h
            exact Fin.ext (congrArg (Fin.val : Fin nPOD → ℕ) h)
          · intro j _
            exact ⟨Fin.castLE hn j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
          · intro _ _; rfl
  have hdiff : snapshotMatrix u - V * Vᵀ * snapshotMatrix u =
      U * ((1 - Pdiag) * D) * Zᵀ := by
    rw [hSVD.eq_mul, hVVt]
    calc U * D * Zᵀ - U * Pdiag * Uᵀ * (U * D * Zᵀ)
        = U * D * Zᵀ - U * Pdiag * (Uᵀ * U) * D * Zᵀ := by simp only [Matrix.mul_assoc]
      _ = U * D * Zᵀ - U * Pdiag * D * Zᵀ := by rw [hSVD.orth_left, Matrix.mul_one]
      _ = U * ((1 - Pdiag) * D) * Zᵀ := by
          simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]
  have hU_unit : U ∈ Matrix.unitaryGroup (Fin N) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff']
    simpa [Matrix.star_eq_conjTranspose] using hSVD.orth_left
  have hZt_unit : Zᵀ ∈ Matrix.unitaryGroup (Fin ns) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa [Matrix.star_eq_conjTranspose] using hSVD.orth_right
  let U_iso := Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨U, hU_unit⟩
  let Zt_iso := Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨Zᵀ, hZt_unit⟩
  let M : Matrix (Fin N) (Fin ns) ℝ := (1 - Pdiag) * D
  have hfrob_iso : ‖U * M * Zᵀ‖ = ‖M‖ := by
    let e := EuclideanSpace.basisFun (Fin ns) ℝ
    let f := EuclideanSpace.basisFun (Fin N) ℝ
    have h1 : ‖U * M * Zᵀ‖ = TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
        (EuclideanSpace ℝ (Fin ns)) (EuclideanSpace ℝ (Fin N)) (U * M * Zᵀ).toEuclideanLin := by
      rw [← LinearMap.frobenius_norm_toMatrix _ e f, Matrix.toEuclideanLin_eq_toLin_orthonormal,
        LinearMap.toMatrix_toLin]
    have h2 : ‖M‖ = TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
        (EuclideanSpace ℝ (Fin ns)) (EuclideanSpace ℝ (Fin N)) M.toEuclideanLin := by
      rw [← LinearMap.frobenius_norm_toMatrix _ e f, Matrix.toEuclideanLin_eq_toLin_orthonormal,
        LinearMap.toMatrix_toLin]
    have hlin : (U * M * Zᵀ).toEuclideanLin =
        (U_iso : _ →ₗ[ℝ] _) ∘ₗ M.toEuclideanLin ∘ₗ (Zt_iso : _ →ₗ[ℝ] _) := by
      ext x; simp [U_iso, Zt_iso, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.mul_assoc]
    rw [h1, h2, hlin, TauCeti.UnitarilyInvariantSeminorm.map_linearIsometryEquiv_comp_comp]
  rw [hdiff, hfrob_iso, frobenius_norm_sq_eq]
  have h1P : (1 - Pdiag) =
      Matrix.diagonal (fun m : Fin N ↦ if nPOD ≤ m.val then (1 : ℝ) else 0) := by
    ext a b
    rcases eq_or_ne a b with rfl | hab
    · simp only [Matrix.sub_apply, Matrix.one_apply_eq, Pdiag, Matrix.diagonal_apply_eq]
      by_cases ha : a.val < nPOD
      · simp [ha, not_le_of_gt ha]
      · simp [ha, le_of_not_gt ha]
    · simp [hab, Pdiag]
  have hM_entry : ∀ (i : Fin N) (j : Fin ns),
      M i j = if h : i.val = j.val ∧ i.val < r ∧ nPOD ≤ i.val then σ ⟨i.val, h.2.1⟩ else 0 := by
    intro i j
    have hm : M = Matrix.diagonal (fun m : Fin N ↦ if nPOD ≤ m.val then (1 : ℝ) else 0) * D := by
      rw [← h1P]
    rw [hm, Matrix.diagonal_mul]
    simp only [D, svdDiagMatrix_apply]
    by_cases h1 : nPOD ≤ i.val
    · by_cases h2 : i.val = j.val ∧ i.val < r
      · have h1j : nPOD ≤ j.val := h2.1 ▸ h1
        have hrj : j.val < r := h2.1 ▸ h2.2
        simp [h1j, hrj, h2.1]
      · simp [h1, h2]
    · simp [h1]
  calc ∑ i : Fin N, ∑ j : Fin ns, (M i j) ^ 2
      = ∑ i : Fin N, ∑ j : Fin ns,
          if h : i.val = j.val ∧ i.val < r ∧ nPOD ≤ i.val then (σ ⟨i.val, h.2.1⟩) ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hM_entry i j]; split_ifs <;> simp
    _ = ∑ i : Fin N, if h : i.val < r ∧ nPOD ≤ i.val then (σ ⟨i.val, h.1⟩) ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hir : i.val < r
        · have hins : i.val < ns := lt_of_lt_of_le hir (le_trans hSVD.rank_le (min_le_right _ _))
          rw [Finset.sum_eq_single ⟨i.val, hins⟩]
          · simp [hir]
          · intro j _ hj; simp [show i.val ≠ j.val from fun hv ↦ hj (Fin.ext hv.symm)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero]
          · simp [hir]
          · intro j _; simp [hir]
    _ = ∑ k : Fin r, if nPOD ≤ k.val then (σ k) ^ 2 else 0 := by
        have hrN : r ≤ N := le_trans hSVD.rank_le (min_le_left _ _)
        symm
        refine Finset.sum_bij_ne_zero (fun k _ _ ↦ Fin.castLE hrN k) ?_ ?_ ?_ ?_
        · intro _ _ _; exact Finset.mem_univ _
        · intro _ _ _ _ _ _ h; exact Fin.castLE_injective hrN h
        · intro i _ hne
          by_cases hir : i.val < r
          · refine ⟨⟨i.val, hir⟩, Finset.mem_univ _, ?_, by ext; rfl⟩
            intro hzero; apply hne
            by_cases hin : nPOD ≤ i.val
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hin h] at hzero
              simp only [hir, hin, and_self, ↓reduceDIte]
              exact hzero
            · simp [hin]
          · simp [hir] at hne
        · intro k _ _; simp [k.isLt]
/-- **POD projection optimality**: for every $W \in \mathbb{R}^{N \times n_{\mathrm{POD}}}$,
`podSnapshotError u (podBasis U nPOD hn) ≤ podSnapshotError u W`. -/
theorem pod_projection_error_le {u : Fin ns → EuclideanSpace ℝ (Fin N)}
    {U : Matrix (Fin N) (Fin N) ℝ} {σ : Fin r → ℝ} {Z : Matrix (Fin ns) (Fin ns) ℝ}
    (hSVD : IsSVD (snapshotMatrix u) r U σ Z) (hn : nPOD ≤ N)
    (W : Matrix (Fin N) (Fin nPOD) ℝ) :
    podSnapshotError u (podBasis U nPOD hn) ≤ podSnapshotError u W := by
  open scoped Matrix.Norms.Frobenius in
  rw [pod_projection_error_eq hSVD hn, podSnapshotError_eq_frobenius_sq]
  let B := W * Wᵀ * snapshotMatrix u
  have hrank : B.rank ≤ nPOD := by
    calc (W * Wᵀ * snapshotMatrix u).rank
        ≤ (W * Wᵀ).rank := Matrix.rank_mul_le_left (W * Wᵀ) (snapshotMatrix u)
      _ ≤ W.rank := Matrix.rank_mul_le_left W Wᵀ
      _ ≤ Fintype.card (Fin nPOD) := W.rank_le_card_width
      _ = nPOD := Fintype.card_fin nPOD
  have hmey := Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le
    (snapshotMatrix u) hrank
  refine le_trans ?_ hmey
  rw [← Finset.sum_filter]
  have hr_card : r ≤ min (Fintype.card (Fin ns)) (Fintype.card (Fin N)) := by
    rw [Fintype.card_fin, Fintype.card_fin, min_comm]; exact hSVD.rank_le
  have hsum_eq :
      (∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ nPOD ≤ k.val), (σ k) ^ 2) =
        ∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card (Fin ns)) (Fintype.card (Fin N))) ↦ nPOD ≤ j.val),
          ((snapshotMatrix u).toEuclideanLin.singularValues j) ^ 2 := by
    refine Finset.sum_bij_ne_zero (fun k _ _ ↦ Fin.castLE hr_card k) ?_ ?_ ?_ ?_
    · intro k hk _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE] at hk ⊢; exact hk
    · intro _ _ _ _ _ _ h; exact Fin.castLE_injective hr_card h
    · intro j hj hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [singularValues_of_isSVD hSVD j.val] at hne
      by_cases hjr : j.val < r
      · refine ⟨⟨j.val, hjr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, ?_, by ext; rfl⟩
        simpa [hjr] using hne
      · simp [hjr] at hne
    · intro k _ _
      rw [Fin.val_castLE, singularValues_of_isSVD hSVD k.val]; simp [k.isLt]
  rw [hsum_eq]
/-- Variational `IsLeast` formulation of POD projection error optimality. -/
theorem isLeast_pod_projection_error {u : Fin ns → EuclideanSpace ℝ (Fin N)}
    {U : Matrix (Fin N) (Fin N) ℝ} {σ : Fin r → ℝ} {Z : Matrix (Fin ns) (Fin ns) ℝ}
    (hSVD : IsSVD (snapshotMatrix u) r U σ Z) (hn : nPOD ≤ N) :
    IsLeast (podSnapshotError u '' orthonormalBases N nPOD)
      (∑ k : Fin r, if nPOD ≤ k.val then (σ k) ^ 2 else 0) := by
  refine ⟨⟨podBasis U nPOD hn, podBasis_mem_orthonormalBases hSVD.orth_left nPOD hn,
    pod_projection_error_eq hSVD hn⟩, ?_⟩
  rintro _ ⟨W, _hW, rfl⟩
  rw [← pod_projection_error_eq hSVD hn]
  exact pod_projection_error_le hSVD hn W
/-- Smallest reduced dimension $n_{\mathrm{POD}} \le r$ whose captured singular-value energy ratio
is at least $1 - \varepsilon_{\mathrm{POD}}^2$ (returning `0` when all singular values vanish). -/
noncomputable def podToleranceDim (σ : Fin r → ℝ) (εPOD : ℝ) : ℕ :=
  sInf {m : ℕ | m ≤ r ∧
    (∑ k : Fin r, (σ k) ^ 2) * (1 - εPOD ^ 2) ≤
      ∑ k : Fin r, if k.val < m then (σ k) ^ 2 else 0}
/-- Definitional formula for `podToleranceDim`. -/
theorem podToleranceDim_def (σ : Fin r → ℝ) (εPOD : ℝ) :
    podToleranceDim σ εPOD =
      sInf {m : ℕ | m ≤ r ∧
        (∑ k : Fin r, (σ k) ^ 2) * (1 - εPOD ^ 2) ≤
          ∑ k : Fin r, if k.val < m then (σ k) ^ 2 else 0} := rfl

private lemma podToleranceSet_nonempty (σ : Fin r → ℝ) (εPOD : ℝ) :
    {m : ℕ | m ≤ r ∧
      (∑ k : Fin r, (σ k) ^ 2) * (1 - εPOD ^ 2) ≤
        ∑ k : Fin r, if k.val < m then (σ k) ^ 2 else 0}.Nonempty := by
  refine ⟨r, le_rfl, ?_⟩
  have hsum : (∑ k : Fin r, if k.val < r then (σ k) ^ 2 else 0) = ∑ k : Fin r, (σ k) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd k.isLt h
  rw [hsum]
  have htot : 0 ≤ ∑ k : Fin r, (σ k) ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg (σ k)
  nlinarith [sq_nonneg εPOD]
/-- `podToleranceDim σ εPOD` is always bounded above by the rank `r`. -/
theorem podToleranceDim_le (σ : Fin r → ℝ) (εPOD : ℝ) : podToleranceDim σ εPOD ≤ r :=
  (Nat.sInf_mem (podToleranceSet_nonempty σ εPOD)).1

private lemma sum_sq_sigma_pos (hr : 0 < r) {σ : Fin r → ℝ} (hσ : ∀ k : Fin r, 0 < σ k) :
    0 < ∑ k : Fin r, (σ k) ^ 2 :=
  Finset.sum_pos' (fun k _ ↦ sq_nonneg (σ k))
    ⟨⟨0, hr⟩, Finset.mem_univ _, sq_pos_of_pos (hσ ⟨0, hr⟩)⟩
/-- Exact minimality of `podToleranceDim` as the least natural number capturing at least a fraction
$1 - \varepsilon_{\mathrm{POD}}^2$ of total singular-value energy. -/
theorem isLeast_podToleranceDim (hr : 0 < r) {σ : Fin r → ℝ}
    (hσ : ∀ k : Fin r, 0 < σ k) (εPOD : ℝ) :
    IsLeast {m : ℕ |
      (∑ k : Fin r, if k.val < m then (σ k) ^ 2 else 0) / (∑ k : Fin r, (σ k) ^ 2) ≥
        1 - εPOD ^ 2} (podToleranceDim σ εPOD) := by
  have htot : 0 < ∑ k : Fin r, (σ k) ^ 2 := sum_sq_sigma_pos hr hσ
  have hmem := Nat.sInf_mem (podToleranceSet_nonempty σ εPOD)
  refine ⟨?_, fun m hm ↦ ?_⟩
  · change 1 - εPOD ^ 2 ≤ _
    rw [le_div_iff₀ htot, mul_comm]; exact hmem.2
  · by_cases hmr : m ≤ r
    · refine Nat.sInf_le ⟨hmr, ?_⟩
      have hm' : 1 - εPOD ^ 2 ≤
          (∑ k : Fin r, if k.val < m then (σ k) ^ 2 else 0) / (∑ k : Fin r, (σ k) ^ 2) := hm
      rw [le_div_iff₀ htot, mul_comm] at hm'; exact hm'
    · exact le_trans (podToleranceDim_le σ εPOD) (by omega)
/-- Captured relative energy lower bound for `podToleranceDim`. -/
theorem podToleranceDim_energy_ge (hr : 0 < r) {σ : Fin r → ℝ}
    (hσ : ∀ k : Fin r, 0 < σ k) (εPOD : ℝ) :
    (∑ k : Fin r, if k.val < podToleranceDim σ εPOD then (σ k) ^ 2 else 0) /
      (∑ k : Fin r, (σ k) ^ 2) ≥ 1 - εPOD ^ 2 :=
  (isLeast_podToleranceDim hr hσ εPOD).1
/-- Tail singular-value residual upper bound for `podToleranceDim`. -/
theorem podToleranceDim_tail_le (σ : Fin r → ℝ) (εPOD : ℝ) :
    (∑ k : Fin r, if podToleranceDim σ εPOD ≤ k.val then (σ k) ^ 2 else 0) ≤
      εPOD ^ 2 * ∑ k : Fin r, (σ k) ^ 2 := by
  have hmem : (∑ k : Fin r, (σ k) ^ 2) * (1 - εPOD ^ 2) ≤
      ∑ k : Fin r, if k.val < podToleranceDim σ εPOD then (σ k) ^ 2 else 0 :=
    (Nat.sInf_mem (podToleranceSet_nonempty σ εPOD)).2
  have hsplit : (∑ k : Fin r, if k.val < podToleranceDim σ εPOD then (σ k) ^ 2 else 0) +
      (∑ k : Fin r, if podToleranceDim σ εPOD ≤ k.val then (σ k) ^ 2 else 0) =
      ∑ k : Fin r, (σ k) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.val < podToleranceDim σ εPOD
    · simp [hk, not_le_of_gt hk]
    · simp [hk, le_of_not_gt hk]
  linarith

/-! #### Reduced Least-Squares Parametric Map -/

/-- Reduced system matrix $B_\mu = A(\mu) V \in \mathbb{R}^{N \times n_{\mathrm{POD}}}$. -/
def reducedMatrix (A : EuclideanSpace ℝ (Fin p) → Matrix (Fin N) (Fin N) ℝ)
    (V : Matrix (Fin N) (Fin nPOD) ℝ) (μ : EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin N) (Fin nPOD) ℝ :=
  A μ * V
/-- Definitional formula for `reducedMatrix`. -/
theorem reducedMatrix_def (A : EuclideanSpace ℝ (Fin p) → Matrix (Fin N) (Fin N) ℝ)
    (V : Matrix (Fin N) (Fin nPOD) ℝ) (μ : EuclideanSpace ℝ (Fin p)) :
    reducedMatrix A V μ = A μ * V := rfl
/-- Action of `reducedMatrix A V μ` on reduced coordinates $c \in \mathbb{R}^{n_{\mathrm{POD}}}$. -/
@[simp, grind =]
theorem reducedMatrix_mulVec (A : EuclideanSpace ℝ (Fin p) → Matrix (Fin N) (Fin N) ℝ)
    (V : Matrix (Fin N) (Fin nPOD) ℝ) (μ : EuclideanSpace ℝ (Fin p)) (c : Fin nPOD → ℝ) :
    reducedMatrix A V μ *ᵥ c = A μ *ᵥ (V *ᵥ c) := by
  rw [reducedMatrix_def, Matrix.mulVec_mulVec]
/-- Full-column-rank Moore--Penrose pseudoinverse formula $B^\dagger = (B^T B)^{-1} B^T$. -/
noncomputable def moorePenroseFullColRank (B : Matrix (Fin N) (Fin nPOD) ℝ) :
    Matrix (Fin nPOD) (Fin N) ℝ :=
  (Bᵀ * B)⁻¹ * Bᵀ
/-- Definitional formula for `moorePenroseFullColRank`. -/
theorem moorePenroseFullColRank_def (B : Matrix (Fin N) (Fin nPOD) ℝ) :
    moorePenroseFullColRank B = (Bᵀ * B)⁻¹ * Bᵀ := rfl
/-- When $B$ has full column rank, `moorePenroseFullColRank B` equals `B.pinv`. -/
theorem moorePenroseFullColRank_eq_pinv {B : Matrix (Fin N) (Fin nPOD) ℝ}
    (hB : Function.Injective B.mulVec) : moorePenroseFullColRank B = B.pinv := by
  rw [moorePenroseFullColRank_def, Matrix.pinv_eq_of_mulVec_injective hB,
    Matrix.conjTranspose_eq_transpose_of_trivial]
/-- Equivalent `IsUnit (Bᵀ * B)` characterization for `moorePenroseFullColRank B = B.pinv`. -/
theorem moorePenroseFullColRank_eq_pinv_of_isUnit {B : Matrix (Fin N) (Fin nPOD) ℝ}
    (hB : IsUnit (Bᵀ * B)) : moorePenroseFullColRank B = B.pinv := by
  refine moorePenroseFullColRank_eq_pinv ?_
  rw [← Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective B,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hB
/-- Reduced least-squares coefficient vector $\mathbf{c}_\mu = B^\dagger \mathbf{b}$. -/
noncomputable def parametricCoeff (B : Matrix (Fin N) (Fin nPOD) ℝ)
    (rhs : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin nPOD) :=
  WithLp.toLp 2 (moorePenroseFullColRank B *ᵥ rhs.ofLp)
/-- Definitional formula for `parametricCoeff`. -/
theorem parametricCoeff_def (B : Matrix (Fin N) (Fin nPOD) ℝ)
    (rhs : EuclideanSpace ℝ (Fin N)) :
    parametricCoeff B rhs = WithLp.toLp 2 (moorePenroseFullColRank B *ᵥ rhs.ofLp) := rfl
/-- Coordinate evaluation of `parametricCoeff`. -/
@[simp, grind =]
theorem parametricCoeff_ofLp (B : Matrix (Fin N) (Fin nPOD) ℝ)
    (rhs : EuclideanSpace ℝ (Fin N)) :
    (parametricCoeff B rhs).ofLp = moorePenroseFullColRank B *ᵥ rhs.ofLp := rfl
/-- When $B$ has full column rank, `parametricCoeff B rhs` is a Euclidean least-squares minimizer
for `(B, rhs)`. -/
theorem isLeastSquaresSol_parametricCoeff {B : Matrix (Fin N) (Fin nPOD) ℝ}
    (hB : Function.Injective B.mulVec) (rhs : EuclideanSpace ℝ (Fin N)) :
    B.IsLeastSquaresSol rhs (parametricCoeff B rhs) := by
  have heq : parametricCoeff B rhs = B.pinv.toEuclideanLin rhs := by
    rw [parametricCoeff_def, moorePenroseFullColRank_eq_pinv hB]; rfl
  rw [heq]; exact B.isLeastSquaresSol_pinv rhs
/-- **Unique Euclidean least-squares optimality of `parametricCoeff`** under full column rank. -/
theorem existsUnique_isLeastSquaresSol_parametricCoeff {B : Matrix (Fin N) (Fin nPOD) ℝ}
    (hB : Function.Injective B.mulVec) (rhs : EuclideanSpace ℝ (Fin N)) :
    ∃! c : EuclideanSpace ℝ (Fin nPOD), B.IsLeastSquaresSol rhs c := by
  refine ⟨parametricCoeff B rhs, isLeastSquaresSol_parametricCoeff hB rhs, fun c hc ↦ ?_⟩
  have hnorm_c := B.isLeastSquaresSol_iff_normal_mulVec.mp hc
  have hnorm_p := B.isLeastSquaresSol_iff_normal_mulVec.mp
    (isLeastSquaresSol_parametricCoeff hB rhs)
  have hdiff : (Bᴴ * B) *ᵥ (c.ofLp - (parametricCoeff B rhs).ofLp) = 0 := by
    rw [Matrix.mulVec_sub, hnorm_c, hnorm_p, sub_self]
  have hU : IsUnit (Bᴴ * B) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective B).mpr hB
  have hzero : c.ofLp - (parametricCoeff B rhs).ofLp = 0 :=
    ((Matrix.mulVec_injective_iff_isUnit).mpr hU) (hdiff.trans (Matrix.mulVec_zero _).symm)
  exact (WithLp.ofLp_injective 2) (sub_eq_zero.mp hzero)

/-! ### 3. Online POD-DNN Prediction -/

/-- Batch online POD-DNN prediction matrix $V\,\mathbf{NN}([\mu^1 \mid \cdots \mid \mu^n])$. -/
def podDnnOnline (V : Matrix (Fin N) (Fin nPOD) ℝ)
    (nnMap : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin nPOD))
    (μBatch : Fin n → EuclideanSpace ℝ (Fin p)) : Matrix (Fin N) (Fin n) ℝ :=
  V * Matrix.of (fun i j ↦ nnMap (μBatch j) i)
/-- Definitional formula for `podDnnOnline`. -/
theorem podDnnOnline_def (V : Matrix (Fin N) (Fin nPOD) ℝ)
    (nnMap : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin nPOD))
    (μBatch : Fin n → EuclideanSpace ℝ (Fin p)) :
    podDnnOnline V nnMap μBatch = V * Matrix.of (fun i j ↦ nnMap (μBatch j) i) := rfl
/-- Columnwise evaluation of the batch online prediction: column `j` equals
$V\,\mathbf{NN}(\mu^j)$. -/
@[simp, grind =]
theorem podDnnOnline_col (V : Matrix (Fin N) (Fin nPOD) ℝ)
    (nnMap : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin nPOD))
    (μBatch : Fin n → EuclideanSpace ℝ (Fin p)) (j : Fin n) :
    (podDnnOnline V nnMap μBatch).col j = V *ᵥ (nnMap (μBatch j)).ofLp := by
  ext i; simp [podDnnOnline_def, Matrix.mul_apply, Matrix.mulVec, dotProduct]
/-- Isometric online reconstruction error identity: when $V \in \mathcal{W}_{n_{\mathrm{POD}}}$,
$\|V\,\mathbf{NN}(\mu) - V\,\mathbf{c}(\mu)\|_2 = \|\mathbf{NN}(\mu) - \mathbf{c}(\mu)\|_2$. -/
theorem norm_podDnnOnline_sub_eq {V : Matrix (Fin N) (Fin nPOD) ℝ}
    (hV : V ∈ orthonormalBases N nPOD)
    (nnMap c : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin nPOD))
    (μ : EuclideanSpace ℝ (Fin p)) :
    ‖WithLp.toLp 2 (V *ᵥ (nnMap μ).ofLp) - WithLp.toLp 2 (V *ᵥ (c μ).ofLp)‖ =
      ‖nnMap μ - c μ‖ := by
  have hsub : WithLp.toLp 2 (V *ᵥ (nnMap μ).ofLp) - WithLp.toLp 2 (V *ᵥ (c μ).ofLp) =
      WithLp.toLp 2 (V *ᵥ (nnMap μ - c μ).ofLp) := by
    ext i; simp [Matrix.mulVec_sub]
  rw [hsub]
  exact norm_mulVec_of_mem_orthonormalBases hV (nnMap μ - c μ)
/-- Batch columnwise isometric reconstruction error identity for `podDnnOnline`. -/
theorem norm_podDnnOnline_col_sub_eq {V : Matrix (Fin N) (Fin nPOD) ℝ}
    (hV : V ∈ orthonormalBases N nPOD)
    (nnMap c : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin nPOD))
    (μBatch : Fin n → EuclideanSpace ℝ (Fin p)) (j : Fin n) :
    ‖WithLp.toLp 2 ((podDnnOnline V nnMap μBatch).col j) -
        WithLp.toLp 2 (V *ᵥ (c (μBatch j)).ofLp)‖ =
      ‖nnMap (μBatch j) - c (μBatch j)‖ := by
  rw [podDnnOnline_col]
  exact norm_podDnnOnline_sub_eq hV nnMap c (μBatch j)

end

end Papers.arxiv_2404_06834
