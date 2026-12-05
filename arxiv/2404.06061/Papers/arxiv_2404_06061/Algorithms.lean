module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Zhang, Yiyi Luo, "A preconditioned
   iteration method for solving saddle point problems", arXiv:2404.06061,
   https://arxiv.org/abs/2404.06061. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Arnoldi
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES
public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2404_06061.SaddlePointPSLR
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# PSLR Algorithms, Preconditioned GMRES, and Complexity Analysis

This module formalizes Algorithms 1–3, Section 3.2 complexity and triangular-inversion analysis,
and PSLR-preconditioned GMRES convergence from Juan Zhang and Yiyi Luo,
*"A preconditioned iteration method for solving saddle point problems"* (`arXiv:2404.06061`),
under standard Lean axioms.

## Main declarations

- **Algorithm 1 (`\label{al1}`) & Arnoldi–Pinv bridge**:
  `arnoldiQ_transpose_mul_self`, `arnoldiQ_mul_transpose_of_card`,
  `arnoldi_full_dim_eq_mul_mul_transpose`, `pinv_arnoldi_full_dim`,
  `arnoldi_breakdown_mulVec_eq`, and `exists_arnoldi_partial_dim_ne_mul_mul_transpose`.
- **Algorithm 2 (`\label{al2}`) & triangular / Cholesky / ILU(0) factorizations**:
  `inv_mul_of_isUnit`, `inv_lu_eq_inv_mul_inv`, `inv_mul_transpose_self_of_isUnit`,
  `cholesky_inv_eq`, `exists_cholesky_factor_inv_eq`, `ilu0_ata_properties`,
  `schurIterMatrixWith`, `negSchurComplementWith`, `pslrApproxSchurInvWoodbury`,
  `pslrApproxSchurInvWoodbury_eq_inv_of_cholesky`, `pslrApproxSchurInvWoodbury_eq_inv_of_lu`,
  and `exists_cholesky_order_transpose_inv_ne_fin_two`.
- **Algorithm 3 & PSLR preconditioner operator**:
  `pslrApply`, `pslrPrecondInv`, `pslrApply_eq_pslrPrecondInv_mulVec`,
  `posSaddleMatrix_mul_pslrPrecondInv_eq`, `one_sub_posSaddleMatrix_mul_pslrPrecondInv`,
  `pslrApply_eq_inv_mulVec_of_err_eq`, `exists_alg3_step2_sign_counterexample`, and
  `exists_alg3_step5_transpose_counterexample`.
- **PSLR-preconditioned GMRES & Section 3.2 recurrences / operation counts**:
  `pslr_gmres_initial_residual_zero_of_err_eq`, `pslr_gmres_initial_residual_bound`,
  `pslr_gmres_finite_termination`, `pslr_gmres_one_step_of_exact`, `pslr_gmres_contraction`,
  `inv_apply_of_isLowerTriangular_diag`, `inv_apply_of_isLowerTriangular_gt`,
  `inv_apply_of_isUpperTriangular_lt`, `exists_lowerTriangular_inv_lower_nonzero_fin_two`,
  `triSolveOps`, `triInvMultOps`, `arnoldiSingleStepVecOps`, `densePslrOps`, and their closed-form
  / asymptotic `IsBigO` bounds.

## Source correspondence

Corresponds to `main.tex`:
- Section 3.2.1, Algorithm 1 (`\label{al1}`, lines 421–438): `pinv_arnoldi_full_dim`,
  `arnoldi_breakdown_mulVec_eq`, `exists_arnoldi_partial_dim_ne_mul_mul_transpose`.
- Section 2.2 / Section 3.2.1 / Section 4.2.1, Algorithm 2 (`\label{al2}`, lines 293, 442–460,
  684–686): `inv_lu_eq_inv_mul_inv`, `cholesky_inv_eq`, `ilu0_ata_properties`,
  `pslrApproxSchurInvWoodbury`, `exists_cholesky_order_transpose_inv_ne_fin_two`.
- Section 3.2.1, Algorithm 3 (lines 464–478): `pslrApply`, `pslrPrecondInv`,
  `pslrApply_eq_inv_mulVec_of_err_eq`, `exists_alg3_step2_sign_counterexample`,
  `exists_alg3_step5_transpose_counterexample`.
- Section 3.2.2 (lines 480–547): `pslr_gmres_contraction`, `inv_apply_of_isLowerTriangular_gt`,
  `triSolveOps`, `triInvMultOps`, `arnoldiSingleStepVecOps`, `densePslrOps`. (Lines 525–547 cite
  block-partition thresholds involving `f(s)`, `\gamma_{PSLR}`, `\gamma_{GMSLR}`, and
  `\gamma_{MSLR}` from an external reference without defining them in `main.tex`; those unstated
  formulas are omitted here.)

## Formalization notes

1. **Cholesky factor inversion order in Algorithm 3.2 (`arXiv:2404.06061`, line 450 vs line 686)**:
   Algorithm 3.2 step 2 writes `(A^T A)^{-1} = (L_A^T L_A)^{-1}` for lower triangular `L_A`,
   reversing the factorization `A^T A = L L^T` and its inverse `(L L^T)^{-1} = (L^T)^{-1} L^{-1}`
   stated at line 686 (`exists_cholesky_order_transpose_inv_ne_fin_two`).
2. **Sign and missing transpose in Algorithm 3.3 (`arXiv:2404.06061`, lines 469 and 473)**:
   Step 2 writes `y = (g - B (A^T A)^{-1}) f` instead of `y = g + B (A^T A)^{-1} f`
   (`exists_alg3_step2_sign_counterexample`), and Step 5 writes `A^T A x = f - B y` instead of
   `A^T A x = f - B^T y` (`exists_alg3_step5_transpose_counterexample`).
3. **Triangular inverse recurrence and complexity in Section 3.2 (`arXiv:2404.06061`, lines
   506–512)**: for a lower-triangular matrix `L`, the formula displayed for `i < j` vanishes
   trivially as `0 = 0` and omits the nonzero strictly lower triangle `j < i`
   (`inv_apply_of_isLowerTriangular_gt`, `exists_lowerTriangular_inv_lower_nonzero_fin_two`),
   while computing all entries of `L^{-1}` requires `\Theta(n^3)` operations (`triInvMultOps`)
   rather than `O(n^2)` (only a single triangular solve is `O(n^2)`).
-/

@[expose] public section

namespace Papers.arxiv_2404_06061

noncomputable section

open scoped Matrix Polynomial RealInnerProductSpace
open Filter

/-! ### 1. Algorithm 1 and the Arnoldi–Pinv Bridge -/

section AlgorithmOneBridge

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Over `ℝ`, when `j` Arnoldi steps have full Krylov dimension `j`, the Arnoldi basis matrix
`V := Matrix.arnoldiQ E v j` has orthonormal columns: `Vᵀ * V = 1`. -/
theorem arnoldiQ_transpose_mul_self (E : Matrix I I ℝ) (v : EuclideanSpace ℝ I) (j : ℕ)
    (hdim : Module.finrank ℝ (Module.End.krylovSubspace E.toEuclideanLin v j) = j) :
    (Matrix.arnoldiQ E v j)ᵀ * Matrix.arnoldiQ E v j = 1 := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.conjTranspose_arnoldiQ_mul_self hdim

/-- When the Arnoldi dimension `j` equals `Fintype.card I` and the Krylov subspace has full
dimension `j`, `V := Matrix.arnoldiQ E v j` is square-orthogonal and satisfies `V * Vᵀ = 1`. -/
theorem arnoldiQ_mul_transpose_of_card (E : Matrix I I ℝ) (v : EuclideanSpace ℝ I) {j : ℕ}
    (hjcard : j = Fintype.card I)
    (hdim : Module.finrank ℝ (Module.End.krylovSubspace E.toEuclideanLin v j) = j) :
    Matrix.arnoldiQ E v j * (Matrix.arnoldiQ E v j)ᵀ = 1 := by
  let V := Matrix.arnoldiQ E v j
  have hVtV : Vᵀ * V = 1 := arnoldiQ_transpose_mul_self E v j hdim
  let e : Fin j ≃ I := (finCongr hjcard).trans (Fintype.equivFin I).symm
  let W : Matrix I I ℝ := V.submatrix id e.symm
  have hWtW : Wᵀ * W = 1 := by
    ext a b
    have hentry := congrFun₂ hVtV (e.symm a) (e.symm b)
    simpa [W, Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using hentry
  have hWdet : IsUnit W.det :=
    IsUnit.of_mul_eq_one (Wᵀ).det (by rw [mul_comm, ← Matrix.det_mul, hWtW, Matrix.det_one])
  have hWWt : W * Wᵀ = 1 := by
    rw [← Matrix.inv_eq_left_inv hWtW, Matrix.mul_nonsing_inv _ hWdet]
  ext a b
  have hsum : (V * Vᵀ) a b = (W * Wᵀ) a b := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
  rw [hsum, hWWt]

/-- In full dimension `j = Fintype.card I` (`1 ≤ j`) with non-breakdown
`Module.finrank ℝ (Module.End.krylovSubspace E.toEuclideanLin v j) = j`, the constructive MGS
Arnoldi factorization recovers `E = V * H * Vᵀ` exactly. -/
theorem arnoldi_full_dim_eq_mul_mul_transpose (E : Matrix I I ℝ) (v : EuclideanSpace ℝ I)
    {j : ℕ} (hj : 1 ≤ j) (hjcard : j = Fintype.card I)
    (hdim : Module.finrank ℝ (Module.End.krylovSubspace E.toEuclideanLin v j) = j) :
    E = Matrix.arnoldiQ E v j * Matrix.arnoldiH E v j * (Matrix.arnoldiQ E v j)ᵀ := by
  let V := Matrix.arnoldiQ E v j
  let H := Matrix.arnoldiH E v j
  have hgal : Vᵀ * E * V = H := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.conjTranspose_arnoldiQ_mul_mul hj hdim
  have hVVt : V * Vᵀ = 1 := arnoldiQ_mul_transpose_of_card E v hjcard hdim
  calc
    E = (V * Vᵀ) * E * (V * Vᵀ) := by rw [hVVt, Matrix.one_mul, Matrix.mul_one]
    _ = V * (Vᵀ * E * V) * Vᵀ := by simp only [Matrix.mul_assoc]
    _ = V * H * Vᵀ := by rw [hgal]

/-- Full-dimension realization of the Pinv algorithm on `A = 1 - F`: running `j = Fintype.card I`
non-breaking Modified Gram–Schmidt Arnoldi steps on `E := F ^ (k + 1)` from `v` with invertible
`1 - H` produces `Vᵀ * V = 1`, exact low-rank capture `F ^ (k + 1) = V * H * Vᵀ`, invertibility of
`1 - F ^ (k + 1)` and `A`, exact inverse `A⁻¹ = pinvApproxInv F k V H`, and exact linear-system
solution `x = pinvApproxInv F k V H *ᵥ b`. -/
theorem pinv_arnoldi_full_dim {A F : Matrix I I ℝ} (hAF : A = 1 - F) (k : ℕ)
    (v : EuclideanSpace ℝ I) {j : ℕ} (hj : 1 ≤ j) (hjcard : j = Fintype.card I)
    (hdim :
      Module.finrank ℝ (Module.End.krylovSubspace (F ^ (k + 1)).toEuclideanLin v j) = j)
    (hH : IsUnit ((1 : Matrix (Fin j) (Fin j) ℝ) - Matrix.arnoldiH (F ^ (k + 1)) v j)) :
    let V := Matrix.arnoldiQ (F ^ (k + 1)) v j
    let H := Matrix.arnoldiH (F ^ (k + 1)) v j
    Vᵀ * V = 1 ∧ F ^ (k + 1) = V * H * Vᵀ ∧ IsUnit (1 - F ^ (k + 1)) ∧ IsUnit A ∧
      A⁻¹ = pinvApproxInv F k V H ∧ ∀ x b : I → ℝ, A *ᵥ x = b → x = pinvApproxInv F k V H *ᵥ b := by
  intro V H
  have hV : Vᵀ * V = 1 := arnoldiQ_transpose_mul_self (F ^ (k + 1)) v j hdim
  have hFpow : F ^ (k + 1) = V * H * Vᵀ :=
    arnoldi_full_dim_eq_mul_mul_transpose (F ^ (k + 1)) v hj hjcard hdim
  have hunit := pinv_isUnit_of_pow_eq_woodbury hAF k hFpow hV hH
  have hinv := pinv_inv_eq_approxInv hAF k hFpow hV hH
  exact ⟨hV, hFpow, hunit.1, hunit.2.1, hinv, fun x b hx ↦
    pinv_mulVec_eq_solve hAF k hFpow hV hH hx⟩

/-- Invariant-subspace breakdown bridge (`j ≤ Fintype.card I`): when `1 ≤ j`, the first `j`
Arnoldi steps are non-breaking, and `arnoldiSubdiag E v (j - 1) = 0`, we have `E * V = V * H`,
and the compressed operator `V * H * Vᵀ` agrees with `E` on every vector in the Krylov subspace
`Module.End.krylovSubspace E.mulVecLin v.ofLp j`. -/
theorem arnoldi_breakdown_mulVec_eq (E : Matrix I I ℝ) (v : EuclideanSpace ℝ I) {j : ℕ}
    (hj : 1 ≤ j)
    (hdim : Module.finrank ℝ (Module.End.krylovSubspace E.toEuclideanLin v j) = j)
    (hsub : Matrix.arnoldiSubdiag E v (j - 1) = 0) :
    let V := Matrix.arnoldiQ E v j
    let H := Matrix.arnoldiH E v j
    Vᵀ * V = 1 ∧ E * V = V * H ∧
      (∀ u : Fin j → ℝ, E *ᵥ (V *ᵥ u) = (V * H * Vᵀ) *ᵥ (V *ᵥ u)) ∧
      (∀ w ∈ Module.End.krylovSubspace E.mulVecLin v.ofLp j,
        E *ᵥ w = (V * H * Vᵀ) *ᵥ w) := by
  intro V H
  have hVtV : Vᵀ * V = 1 := arnoldiQ_transpose_mul_self E v j hdim
  have hEV : E * V = V * H :=
    (Matrix.arnoldiSubdiag_eq_zero_iff_mul_arnoldiQ_eq hj hdim).mp hsub
  have hcol : ∀ u : Fin j → ℝ, E *ᵥ (V *ᵥ u) = (V * H * Vᵀ) *ᵥ (V *ᵥ u) := fun u ↦ by
    calc
      E *ᵥ (V *ᵥ u) = (E * V) *ᵥ u := Matrix.mulVec_mulVec u E V
      _ = (V * H) *ᵥ u := by rw [hEV]
      _ = (V * H) *ᵥ ((Vᵀ * V) *ᵥ u) := by rw [hVtV, Matrix.one_mulVec]
      _ = (V * H * Vᵀ) *ᵥ (V *ᵥ u) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  refine ⟨hVtV, hEV, hcol, fun w hw ↦ ?_⟩
  rw [← Matrix.span_col_arnoldiQ_eq_krylovSubspace hdim] at hw
  refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
    (fun x y _ _ hx hy ↦ by simp only [Matrix.mulVec_add, hx, hy])
    (fun c x _ hx ↦ by simp only [Matrix.mulVec_smul, hx]) hw
  rcases hy with ⟨r, hr⟩
  rw [← hr]
  have hcolr : (fun r' i ↦ E.arnoldiQ v j i r') r = V *ᵥ Pi.single r 1 := by
    ext i; simp [V, Matrix.mulVec_single]
  rw [hcolr]
  exact hcol (Pi.single r 1)

/-- Concrete `Fin 2` counterexample showing why partial-dimension Arnoldi (`j = 1 < 2`) does not
satisfy `E = V * H * Vᵀ` in general when `E` acts nontrivially on the orthogonal complement of the
Krylov subspace—even when exact invariant-subspace breakdown (`arnoldiSubdiag E v 0 = 0`) holds. -/
theorem exists_arnoldi_partial_dim_ne_mul_mul_transpose :
    let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 2]]
    let E : Matrix (Fin 2) (Fin 2) ℝ := F ^ 1
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    Module.finrank ℝ (Module.End.krylovSubspace E.toEuclideanLin v 1) = 1 ∧
      Matrix.arnoldiSubdiag E v 0 = 0 ∧
      (Matrix.arnoldiQ E v 1)ᵀ * Matrix.arnoldiQ E v 1 = 1 ∧
      E * Matrix.arnoldiQ E v 1 = Matrix.arnoldiQ E v 1 * Matrix.arnoldiH E v 1 ∧
      E ≠ Matrix.arnoldiQ E v 1 * Matrix.arnoldiH E v 1 * (Matrix.arnoldiQ E v 1)ᵀ := by
  intro F E v
  have hv_ne : v ≠ 0 := by
    intro h0
    have h0' := congrFun (congrArg WithLp.ofLp h0) 0
    simp [v, EuclideanSpace.single] at h0'
  have hv_norm : ‖v‖ = 1 := by simp [v]
  have hdim : Module.finrank ℝ (Module.End.krylovSubspace E.toEuclideanLin v 1) = 1 := by
    rw [Module.End.krylovSubspace_one, finrank_span_singleton hv_ne]
  have hq0 : Matrix.arnoldiVec E v 0 = v := by simp [hv_norm]
  have hEv : E.toEuclideanLin v = v := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;>
      simp [E, F, v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]
  have hEv0 : E.toEuclideanLin (Matrix.arnoldiVec E v 0) = v := by rw [hq0, hEv]
  have hres0 : Matrix.arnoldiRes E v 0 = 0 := by
    rw [Matrix.arnoldiRes_def, InnerProductSpace.mgsFinalRes_eq_sub_sum, Fin.sum_univ_one]
    have hcoeff :
        InnerProductSpace.mgsCoeff ℝ (fun s : Fin 1 ↦ Matrix.arnoldiVec E v s) v 0 = 1 := by
      rw [InnerProductSpace.mgsCoeff_def]
      have h0 : (0 : Fin 1).castSucc = 0 := rfl
      rw [h0, InnerProductSpace.mgsRes_zero, Fin.val_zero, hq0, real_inner_self_eq_norm_sq,
        hv_norm, one_pow]
    rw [hEv0, Fin.val_zero, hq0, hcoeff, one_smul, sub_self]
  have hsub0 : Matrix.arnoldiSubdiag E v 0 = 0 :=
    Matrix.arnoldiSubdiag_eq_zero_iff.mpr hres0
  obtain ⟨hVtV, hEV, -, -⟩ := arnoldi_breakdown_mulVec_eq E v le_rfl hdim hsub0
  refine ⟨hdim, hsub0, hVtV, hEV, fun heq ↦ ?_⟩
  have h11 := congrFun₂ heq 1 1
  have hV10 : Matrix.arnoldiQ E v 1 1 0 = 0 := by
    simp [Matrix.arnoldiQ_apply, hq0, v, EuclideanSpace.single]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, hV10, zero_mul] at h11
  have hE11 : E 1 1 = 2 := by simp [E, F]
  linarith

end AlgorithmOneBridge

/-! ### 2. Algorithm 2, Triangular / Cholesky / ILU(0) Inverses, and Factorization Order -/

section AlgorithmTwo

section MatrixInverses

variable {I R K : Type*}

/-- Inverse of a product of two invertible matrices over a commutative ring:
`(A * B)⁻¹ = B⁻¹ * A⁻¹`. -/
theorem inv_mul_of_isUnit [Fintype I] [DecidableEq I] [CommRing R] {A B : Matrix I I R}
    (hA : IsUnit A) (hB : IsUnit B) : (A * B)⁻¹ = B⁻¹ * A⁻¹ := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp hB
  apply Matrix.inv_eq_right_inv
  calc
    (A * B) * (B⁻¹ * A⁻¹) = A * (B * B⁻¹) * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A * 1 * A⁻¹ := by rw [Matrix.mul_nonsing_inv _ hBdet]
    _ = 1 := by rw [Matrix.mul_one, Matrix.mul_nonsing_inv _ hAdet]

/-- Over a field, a lower-triangular matrix with nonzero diagonal is a unit. -/
theorem isUnit_of_isLowerTriangular_of_diag_ne_zero [Fintype I] [LinearOrder I] [Field K]
    {L : Matrix I I K} (hL : L.IsLowerTriangular) (hdiag : ∀ i, L i i ≠ 0) : IsUnit L := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular L hL, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i

/-- Over a field, an upper-triangular matrix with nonzero diagonal is a unit. -/
theorem isUnit_of_isUpperTriangular_of_diag_ne_zero [Fintype I] [LinearOrder I] [Field K]
    {U : Matrix I I K} (hU : U.IsUpperTriangular) (hdiag : ∀ i, U i i ≠ 0) : IsUnit U := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hU, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i

/-- LU inverse formula: if `L` is lower triangular and `U` is upper triangular with nonzero
diagonals over a field, then `L * U` is a unit and `(L * U)⁻¹ = U⁻¹ * L⁻¹`. -/
theorem inv_lu_eq_inv_mul_inv [Fintype I] [LinearOrder I] [Field K] {L U : Matrix I I K}
    (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular)
    (hLdiag : ∀ i, L i i ≠ 0) (hUdiag : ∀ i, U i i ≠ 0) :
    IsUnit (L * U) ∧ (L * U)⁻¹ = U⁻¹ * L⁻¹ := by
  have hLu := isUnit_of_isLowerTriangular_of_diag_ne_zero hL hLdiag
  have hUu := isUnit_of_isUpperTriangular_of_diag_ne_zero hU hUdiag
  exact ⟨hLu.mul hUu, inv_mul_of_isUnit hLu hUu⟩

/-- Cholesky-product inverse formula: if `IsUnit L`, then `L * Lᵀ` is a unit and
`(L * Lᵀ)⁻¹ = (Lᵀ)⁻¹ * L⁻¹`. -/
theorem inv_mul_transpose_self_of_isUnit [Fintype I] [DecidableEq I] [CommRing R]
    {L : Matrix I I R} (hL : IsUnit L) :
    IsUnit (L * Lᵀ) ∧ (L * Lᵀ)⁻¹ = (Lᵀ)⁻¹ * L⁻¹ := by
  have hLt : IsUnit Lᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact hL
  exact ⟨hL.mul hLt, inv_mul_of_isUnit hL hLt⟩

/-- Exact Cholesky inverse formula via `TauCeti.cholesky`: for every `A : TauCeti.PosDefMatrix d`,
its lower-triangular Cholesky factor `L := (TauCeti.cholesky A).1` satisfies `L * Lᵀ = A`,
`IsUnit L`, and `A⁻¹ = (Lᵀ)⁻¹ * L⁻¹`. -/
theorem cholesky_inv_eq {d : ℕ} (A : TauCeti.PosDefMatrix d) :
    let L := (TauCeti.cholesky A).1
    L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ L * Lᵀ = (A.1 : Matrix (Fin d) (Fin d) ℝ) ∧
      IsUnit L ∧ IsUnit (A.1 : Matrix (Fin d) (Fin d) ℝ) ∧
      (A.1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ = (Lᵀ)⁻¹ * L⁻¹ := by
  intro L
  have hLtri : L.IsLowerTriangular := (TauCeti.cholesky A).2.1
  have hLpos : ∀ i, 0 < L i i := (TauCeti.cholesky A).2.2
  have hLLt : L * Lᵀ = (A.1 : Matrix (Fin d) (Fin d) ℝ) := TauCeti.cholesky_mul_transpose A
  have hLu : IsUnit L := isUnit_of_isLowerTriangular_of_diag_ne_zero hLtri fun i ↦ (hLpos i).ne'
  have hinv := inv_mul_transpose_self_of_isUnit hLu
  rw [hLLt] at hinv
  exact ⟨hLtri, hLpos, hLLt, hLu, hinv.1, hinv.2⟩

/-- Existence of a lower-triangular Cholesky factor `L` for any real `PosDef` matrix `T` with
`T = L * Lᵀ` and `T⁻¹ = (Lᵀ)⁻¹ * L⁻¹`. -/
theorem exists_cholesky_factor_inv_eq {d : ℕ} {T : Matrix (Fin d) (Fin d) ℝ} (hT : T.PosDef) :
    ∃ L : Matrix (Fin d) (Fin d) ℝ,
      L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ L * Lᵀ = T ∧ IsUnit L ∧
      T⁻¹ = (Lᵀ)⁻¹ * L⁻¹ := by
  let A : TauCeti.PosDefMatrix d := ⟨⟨T, Matrix.isHermitian_iff_isSelfAdjoint.1 hT.1⟩, hT⟩
  obtain ⟨h1, h2, h3, h4, _, h6⟩ := cholesky_inv_eq A
  exact ⟨(TauCeti.cholesky A).1, h1, h2, h3, h4, h6⟩

/-- Specialization of `Matrix.IsNoFillILU` to `Aᵀ * A`: if `(L, U)` is a zero-fill-in ILU(0)
factorization of `Aᵀ * A` over a field with nonzero pivots `∀ i, U i i ≠ 0`, then `L`, `U`, and
`L * U` are units, `(L * U)⁻¹ = U⁻¹ * L⁻¹`, the defect `Aᵀ * A - L * U` vanishes on every nonzero
entry of `Aᵀ * A`, and `Aᵀ * A = L * U` iff `L * U` produces zero fill-in. -/
theorem ilu0_ata_properties {p n K : Type*} [Fintype p] [Fintype n] [LinearOrder n] [Field K]
    {A : Matrix p n K} {L U : Matrix n n K}
    (hILU : (Aᵀ * A).IsNoFillILU L U) (hUdiag : ∀ i, U i i ≠ 0) :
    IsUnit L ∧ IsUnit U ∧ IsUnit (L * U) ∧ (L * U)⁻¹ = U⁻¹ * L⁻¹ ∧
      (∀ i j, (Aᵀ * A) i j ≠ 0 → (Aᵀ * A - L * U) i j = 0) ∧
      (Aᵀ * A = L * U ↔ ∀ i j, (Aᵀ * A) i j = 0 → (L * U) i j = 0) := by
  have hspec := (Matrix.isNoFillILU_iff).mp hILU
  have hLdiag : ∀ i, L i i ≠ 0 := fun i ↦ by rw [hspec.2.2.1 i]; exact one_ne_zero
  have hLu := isUnit_of_isLowerTriangular_of_diag_ne_zero hspec.1 hLdiag
  have hUu := isUnit_of_isUpperTriangular_of_diag_ne_zero hspec.2.1 hUdiag
  exact ⟨hLu, hUu, hLu.mul hUu, inv_mul_of_isUnit hLu hUu,
    fun _ _ hij ↦ hILU.sub_mul_apply_eq_zero hij, hILU.eq_mul_iff⟩

end MatrixInverses

section AlgorithmTwoSchur

/-- Generalized Schur iteration matrix `M_approx = -C⁻¹ * B * approxATAInv * Bᵀ` formed using an
approximation `approxATAInv` of `(Aᵀ * A)⁻¹`. -/
def schurIterMatrixWith {m n R : Type*} [CommRing R] [Fintype m] [Fintype n] [DecidableEq m]
    (B : Matrix m n R) (C : Matrix m m R) (approxATAInv : Matrix n n R) : Matrix m m R :=
  -C⁻¹ * B * approxATAInv * Bᵀ

/-- Definitional equation for `schurIterMatrixWith`. -/
theorem schurIterMatrixWith_def {m n R : Type*} [CommRing R] [Fintype m] [Fintype n]
    [DecidableEq m] (B : Matrix m n R) (C : Matrix m m R) (approxATAInv : Matrix n n R) :
    schurIterMatrixWith B C approxATAInv = -C⁻¹ * B * approxATAInv * Bᵀ := rfl

/-- When `approxATAInv = (Aᵀ * A)⁻¹`, `schurIterMatrixWith` coincides with `schurIterMatrix`. -/
theorem schurIterMatrixWith_eq_schurIterMatrix {p m n R : Type*} [CommRing R]
    [Fintype p] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix p n R) (B : Matrix m n R) (C : Matrix m m R) :
    schurIterMatrixWith B C (Aᵀ * A)⁻¹ = schurIterMatrix A B C := rfl

/-- Perturbed Schur complement `S_approx = C + B * approxATAInv * Bᵀ`. -/
def negSchurComplementWith {m n R : Type*} [CommRing R] [Fintype n]
    (B : Matrix m n R) (C : Matrix m m R) (approxATAInv : Matrix n n R) : Matrix m m R :=
  C + B * approxATAInv * Bᵀ

/-- Definitional equation for `negSchurComplementWith`. -/
theorem negSchurComplementWith_def {m n R : Type*} [CommRing R] [Fintype n]
    (B : Matrix m n R) (C : Matrix m m R) (approxATAInv : Matrix n n R) :
    negSchurComplementWith B C approxATAInv = C + B * approxATAInv * Bᵀ := rfl

/-- Splitting identity `negSchurComplementWith B C K = C * (1 - schurIterMatrixWith B C K)`
when `IsUnit C`. -/
theorem negSchurComplementWith_eq_mul_one_sub {m n R : Type*} [CommRing R]
    [Fintype m] [Fintype n] [DecidableEq m]
    (B : Matrix m n R) {C : Matrix m m R} (hC : IsUnit C) (approxATAInv : Matrix n n R) :
    negSchurComplementWith B C approxATAInv = C * (1 - schurIterMatrixWith B C approxATAInv) := by
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det _).mp hC
  rw [negSchurComplementWith_def, schurIterMatrixWith_def, Matrix.mul_sub, Matrix.mul_one]
  simp only [Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add, Matrix.mul_assoc,
    ← Matrix.mul_assoc C C⁻¹ (B * _), Matrix.mul_nonsing_inv _ hCdet, Matrix.one_mul]

/-- Exact remainder identity for the perturbed Schur operator `S_approx = C + B * K * Bᵀ`:
`1 - S_approx * pslrApproxSum M_approx C k = pslrError M_approx C k`. -/
theorem one_sub_negSchurComplementWith_mul_pslrApproxSum {m n R : Type*} [CommRing R]
    [Fintype m] [Fintype n] [DecidableEq m]
    (B : Matrix m n R) {C : Matrix m m R} (hC : IsUnit C) (approxATAInv : Matrix n n R) (k : ℕ) :
    let M := schurIterMatrixWith B C approxATAInv
    1 - negSchurComplementWith B C approxATAInv * pslrApproxSum M C k = pslrError M C k := by
  intro M
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det _).mp hC
  have hsum : pslrApproxSum M C k = (∑ i ∈ Finset.range (k + 1), M ^ i) * C⁻¹ := by
    rw [pslrApproxSum_def, Finset.sum_mul]
  rw [negSchurComplementWith_eq_mul_one_sub B hC approxATAInv, hsum, Matrix.mul_assoc C (1 - M),
    ← Matrix.mul_assoc (1 - M) (∑ i ∈ Finset.range (k + 1), M ^ i) C⁻¹,
    one_sub_mul_sum_range, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_nonsing_inv _ hCdet, pslrError_def]
  simp only [Matrix.mul_assoc]
  abel

/-- Woodbury Schur inverse formula `pslrApproxSum M_approx C k * pslrLowRankFactor V H`
constructed from an iteration matrix `M_approx` and low-rank factors `(V, H)`. -/
def pslrApproxSchurInvWoodbury {m rk R : Type*} [CommRing R]
    [Fintype m] [Fintype rk] [DecidableEq m] [DecidableEq rk]
    (M_approx C : Matrix m m R) (k : ℕ) (V : Matrix m rk R) (H : Matrix rk rk R) : Matrix m m R :=
  pslrApproxSum M_approx C k * pslrLowRankFactor V H

/-- Definitional equation for `pslrApproxSchurInvWoodbury`. -/
theorem pslrApproxSchurInvWoodbury_def {m rk R : Type*} [CommRing R]
    [Fintype m] [Fintype rk] [DecidableEq m] [DecidableEq rk]
    (M_approx C : Matrix m m R) (k : ℕ) (V : Matrix m rk R) (H : Matrix rk rk R) :
    pslrApproxSchurInvWoodbury M_approx C k V H =
      pslrApproxSum M_approx C k * pslrLowRankFactor V H := rfl

/-- When `Aᵀ * A = L * Lᵀ` with `IsUnit L` (exact Cholesky factorization) and `V, H` capture
`pslrError` exactly, `pslrApproxSchurInvWoodbury` using `(Lᵀ)⁻¹ * L⁻¹` recovers
`(negSchurComplement A B C)⁻¹`. -/
theorem pslrApproxSchurInvWoodbury_eq_inv_of_cholesky {p m n rk R : Type*} [CommRing R]
    [Fintype p] [Fintype m] [Fintype n] [Fintype rk]
    [DecidableEq m] [DecidableEq n] [DecidableEq rk]
    {A : Matrix p n R} {B : Matrix m n R} {C : Matrix m m R} {L : Matrix n n R}
    (hC : IsUnit C) (hL : IsUnit L) (hATA : Aᵀ * A = L * Lᵀ) {k : ℕ}
    {V : Matrix m rk R} {H : Matrix rk rk R}
    (hE : pslrError (schurIterMatrix A B C) C k = V * H * Vᵀ)
    (hV : Vᵀ * V = 1) (hH : IsUnit ((1 : Matrix rk rk R) - H)) :
    let M_approx := schurIterMatrixWith B C ((Lᵀ)⁻¹ * L⁻¹)
    M_approx = schurIterMatrix A B C ∧
      pslrApproxSchurInvWoodbury M_approx C k V H = pslrApproxSchurInv A B C k V H ∧
      pslrApproxSchurInvWoodbury M_approx C k V H = (negSchurComplement A B C)⁻¹ := by
  intro M_approx
  have hinv : (Lᵀ)⁻¹ * L⁻¹ = (Aᵀ * A)⁻¹ := by
    rw [hATA, (inv_mul_transpose_self_of_isUnit hL).2]
  have hM : M_approx = schurIterMatrix A B C := by
    rw [show M_approx = schurIterMatrixWith B C ((Lᵀ)⁻¹ * L⁻¹) from rfl, hinv]
    rfl
  have hwood : pslrApproxSchurInvWoodbury M_approx C k V H = pslrApproxSchurInv A B C k V H := by
    rw [pslrApproxSchurInvWoodbury_def, hM, ← pslrApproxSchurInv_eq_woodbury A B C k hV hH]
  have hZ : IsUnit (1 - pslrError (schurIterMatrix A B C) C k) := by
    rw [hE]
    exact (isUnit_one_sub_mul_mul_transpose_iff H hV).mpr hH
  have hSinv := (negSchurComplement_inv_eq_pslrApproxSum_mul B hC hZ).2
  refine ⟨hM, hwood, ?_⟩
  rw [hwood, pslrApproxSchurInv_def, hSinv, hE]

/-- When `Aᵀ * A = L * U` with invertible triangular `L, U` over a field and `(V, H)` captures
`pslrError` exactly, `pslrApproxSchurInvWoodbury` using `U⁻¹ * L⁻¹` recovers
`(negSchurComplement A B C)⁻¹`. -/
theorem pslrApproxSchurInvWoodbury_eq_inv_of_lu {p m n rk K : Type*} [Field K]
    [Fintype p] [Fintype m] [Fintype n] [Fintype rk]
    [DecidableEq m] [LinearOrder n] [DecidableEq rk]
    {A : Matrix p n K} {B : Matrix m n K} {C : Matrix m m K} {L U : Matrix n n K}
    (hC : IsUnit C) (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular)
    (hLdiag : ∀ i, L i i ≠ 0) (hUdiag : ∀ i, U i i ≠ 0) (hATA : Aᵀ * A = L * U) {k : ℕ}
    {V : Matrix m rk K} {H : Matrix rk rk K}
    (hE : pslrError (schurIterMatrix A B C) C k = V * H * Vᵀ)
    (hV : Vᵀ * V = 1) (hH : IsUnit ((1 : Matrix rk rk K) - H)) :
    let M_approx := schurIterMatrixWith B C (U⁻¹ * L⁻¹)
    M_approx = schurIterMatrix A B C ∧
      pslrApproxSchurInvWoodbury M_approx C k V H = (negSchurComplement A B C)⁻¹ := by
  intro M_approx
  have hinv : U⁻¹ * L⁻¹ = (Aᵀ * A)⁻¹ := by
    rw [hATA, (inv_lu_eq_inv_mul_inv hL hU hLdiag hUdiag).2]
  have hM : M_approx = schurIterMatrix A B C := by
    rw [show M_approx = schurIterMatrixWith B C (U⁻¹ * L⁻¹) from rfl, hinv]
    rfl
  have hZ : IsUnit (1 - pslrError (schurIterMatrix A B C) C k) := by
    rw [hE]
    exact (isUnit_one_sub_mul_mul_transpose_iff H hV).mpr hH
  have hSinv := (negSchurComplement_inv_eq_pslrApproxSum_mul B hC hZ).2
  refine ⟨hM, ?_⟩
  rw [pslrApproxSchurInvWoodbury_def, hM, ← pslrApproxSchurInv_eq_woodbury A B C k hV hH,
    pslrApproxSchurInv_def, hSinv, hE]

end AlgorithmTwoSchur

/-- Counterexample on `Fin 2` distinguishing `(L * Lᵀ)⁻¹ = (Lᵀ)⁻¹ * L⁻¹` from `(Lᵀ * L)⁻¹`:
for lower-triangular `L = ![![1, 0], ![1, 1]]` and `A = Lᵀ`, `Aᵀ * A = L * Lᵀ`, so
`(Aᵀ * A)⁻¹ = (Lᵀ)⁻¹ * L⁻¹ ≠ (Lᵀ * L)⁻¹`. -/
theorem exists_cholesky_order_transpose_inv_ne_fin_two :
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Lᵀ
    L.IsLowerTriangular ∧ (∀ i : Fin 2, 0 < L i i) ∧ Aᵀ * A = L * Lᵀ ∧
      IsUnit L ∧ (Aᵀ * A)⁻¹ = (Lᵀ)⁻¹ * L⁻¹ ∧ (Lᵀ * L)⁻¹ ≠ (L * Lᵀ)⁻¹ := by
  intro L A
  have hLtri : L.IsLowerTriangular := fun i j hij ↦ by
    change i < j at hij
    fin_cases i <;> fin_cases j <;> simp_all [L]
  have hLpos : ∀ i : Fin 2, 0 < L i i := fun i ↦ by fin_cases i <;> simp [L]
  have hATA : Aᵀ * A = L * Lᵀ := by simp [A]
  have hLu : IsUnit L := isUnit_of_isLowerTriangular_of_diag_ne_zero hLtri fun i ↦ (hLpos i).ne'
  have hinv : (Aᵀ * A)⁻¹ = (Lᵀ)⁻¹ * L⁻¹ := by
    rw [hATA, (inv_mul_transpose_self_of_isUnit hLu).2]
  have hLLt_inv : (L * Lᵀ)⁻¹ = Matrix.of ![![2, -1], ![-1, 1]] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [L, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  have hLtL_inv : (Lᵀ * L)⁻¹ = Matrix.of ![![1, -1], ![-1, 2]] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [L, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  refine ⟨hLtri, hLpos, hATA, hLu, hinv, fun heq ↦ ?_⟩
  have h00 := congrFun₂ heq 0 0
  rw [hLtL_inv, hLLt_inv] at h00
  simp at h00

end AlgorithmTwo

/-! ### 3. Algorithm 3, the PSLR Preconditioner Operator, and Discrepancies -/

section AlgorithmThree

variable {p m n rk R : Type*} [CommRing R] [Fintype p] [Fintype m] [Fintype n] [Fintype rk]
variable [DecidableEq n] [DecidableEq m]

/-- Repaired PSLR preconditioner application `z = PSLR(f; g)`:
1. `y₀ = g + B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ f)`,
2. `y₁ = y₀ + V *ᵥ (G_{r_k} *ᵥ (Vᵀ *ᵥ y₀))`,
3. `y = (∑ i ≤ k, M^i * C⁻¹) *ᵥ y₁`,
4. `x = (Aᵀ * A)⁻¹ *ᵥ (f - Bᵀ *ᵥ y)`,
returning `Sum.elim x y`. -/
def pslrApply [DecidableEq rk] (A : Matrix p n R) (B : Matrix m n R) (C : Matrix m m R) (k : ℕ)
    (V : Matrix m rk R) (H : Matrix rk rk R) (f : n → R) (g : m → R) : n ⊕ m → R :=
  let y₀ : m → R := g + B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ f)
  let y₁ : m → R := y₀ + V *ᵥ (pslrWoodburyCap H *ᵥ (Vᵀ *ᵥ y₀))
  let y : m → R := pslrApproxSum (schurIterMatrix A B C) C k *ᵥ y₁
  let x : n → R := (Aᵀ * A)⁻¹ *ᵥ (f - Bᵀ *ᵥ y)
  Sum.elim x y

/-- Definitional equation for `pslrApply`. -/
theorem pslrApply_def [DecidableEq rk] (A : Matrix p n R) (B : Matrix m n R) (C : Matrix m m R)
    (k : ℕ) (V : Matrix m rk R) (H : Matrix rk rk R) (f : n → R) (g : m → R) :
    pslrApply A B C k V H f g =
      let y₀ : m → R := g + B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ f)
      let y₁ : m → R := y₀ + V *ᵥ (pslrWoodburyCap H *ᵥ (Vᵀ *ᵥ y₀))
      let y : m → R := pslrApproxSum (schurIterMatrix A B C) C k *ᵥ y₁
      let x : n → R := (Aᵀ * A)⁻¹ *ᵥ (f - Bᵀ *ᵥ y)
      Sum.elim x y := rfl

/-- Block-matrix inverse of the PSLR preconditioner:
`pslrRightShear A B * fromBlocks (Aᵀ * A)⁻¹ 0 0 (pslrApproxSchurInv A B C k V H) *
pslrLeftShear A B`. -/
def pslrPrecondInv (A : Matrix p n R) (B : Matrix m n R) (C : Matrix m m R) (k : ℕ)
    (V : Matrix m rk R) (H : Matrix rk rk R) : Matrix (n ⊕ m) (n ⊕ m) R :=
  pslrRightShear A B *
    Matrix.fromBlocks (Aᵀ * A)⁻¹ 0 0 (pslrApproxSchurInv A B C k V H) * pslrLeftShear A B

/-- Definitional equation for `pslrPrecondInv`. -/
theorem pslrPrecondInv_def (A : Matrix p n R) (B : Matrix m n R) (C : Matrix m m R) (k : ℕ)
    (V : Matrix m rk R) (H : Matrix rk rk R) :
    pslrPrecondInv A B C k V H =
      pslrRightShear A B *
        Matrix.fromBlocks (Aᵀ * A)⁻¹ 0 0 (pslrApproxSchurInv A B C k V H) *
        pslrLeftShear A B := rfl

/-- When `Vᵀ * V = 1` and `IsUnit (1 - H)`, the algorithmic vector flow `pslrApply` equals the
matrix-vector product `pslrPrecondInv A B C k V H *ᵥ Sum.elim f g`. -/
theorem pslrApply_eq_pslrPrecondInv_mulVec [DecidableEq rk] (A : Matrix p n R)
    (B : Matrix m n R) (C : Matrix m m R) (k : ℕ) {V : Matrix m rk R} {H : Matrix rk rk R}
    (hV : Vᵀ * V = 1) (hH : IsUnit ((1 : Matrix rk rk R) - H)) (f : n → R) (g : m → R) :
    pslrApply A B C k V H f g = pslrPrecondInv A B C k V H *ᵥ Sum.elim f g := by
  let y₀ : m → R := g + B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ f)
  let y₁ : m → R := y₀ + V *ᵥ (pslrWoodburyCap H *ᵥ (Vᵀ *ᵥ y₀))
  let y : m → R := pslrApproxSum (schurIterMatrix A B C) C k *ᵥ y₁
  have hy₁ : y₁ = pslrLowRankFactor V H *ᵥ y₀ := by
    rw [pslrLowRankFactor_def, Matrix.add_mulVec, Matrix.one_mulVec]
    dsimp only [y₁]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hy : y = pslrApproxSchurInv A B C k V H *ᵥ y₀ := by
    dsimp only [y]
    rw [hy₁, pslrApproxSchurInv_eq_woodbury A B C k hV hH, Matrix.mulVec_mulVec]
  rw [pslrPrecondInv_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pslrLeftShear_mulVec,
    Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [pslrRightShear_def, Matrix.blockUpperShear_def, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
  ext (i | j)
  · simp only [pslrApply_def, Sum.elim_inl, Matrix.one_mulVec, Matrix.neg_mulVec,
      Matrix.mulVec_sub]
    have hy' : pslrApproxSum (schurIterMatrix A B C) C k *ᵥ
        (g + B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ f) +
          V *ᵥ (pslrWoodburyCap H *ᵥ (Vᵀ *ᵥ (g + B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ f))))) =
        pslrApproxSchurInv A B C k V H *ᵥ (g + B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ f)) := hy
    rw [Matrix.mulVec_mulVec, hy', sub_eq_add_neg]
  · simp only [pslrApply_def, Sum.elim_inr, Matrix.one_mulVec]
    exact congrFun hy j

/-- When `IsUnit (Aᵀ * A)`, `pslrPrecondInv` is invertible iff `pslrApproxSchurInv` is. -/
theorem isUnit_pslrPrecondInv_iff {A : Matrix p n R} (B : Matrix m n R) (C : Matrix m m R)
    (k : ℕ) (V : Matrix m rk R) (H : Matrix rk rk R) (hATA : IsUnit (Aᵀ * A)) :
    IsUnit (pslrPrecondInv A B C k V H) ↔ IsUnit (pslrApproxSchurInv A B C k V H) := by
  have hAtAinv : IsUnit (Aᵀ * A)⁻¹ := (Matrix.isUnit_nonsing_inv_iff).mpr hATA
  rw [pslrPrecondInv_def, IsUnit.mul_iff, IsUnit.mul_iff]
  simp only [isUnit_pslrRightShear, isUnit_pslrLeftShear, true_and, and_true,
    Matrix.isUnit_fromBlocks_zero₁₂, hAtAinv]

/-- Right-preconditioned saddle-point operator identity: when `IsUnit (Aᵀ * A)`,
`posSaddleMatrix A B C * pslrPrecondInv A B C k V H` is conjugate by `pslrLeftShear A B` to the
block-diagonal matrix `fromBlocks 1 0 0 (S * S_{app}⁻¹)`. -/
theorem posSaddleMatrix_mul_pslrPrecondInv_eq {A : Matrix p n R} (B : Matrix m n R)
    (C : Matrix m m R) (k : ℕ) (V : Matrix m rk R) (H : Matrix rk rk R)
    (hATA : IsUnit (Aᵀ * A)) :
    posSaddleMatrix A B C * pslrPrecondInv A B C k V H =
      (pslrLeftShear A B)⁻¹ *
        Matrix.fromBlocks 1 0 0 (negSchurComplement A B C * pslrApproxSchurInv A B C k V H) *
        pslrLeftShear A B := by
  let P := pslrLeftShear A B
  let Q := pslrRightShear A B
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_pslrLeftShear A B)
  have hQdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_pslrRightShear A B)
  have hAdet : IsUnit (Aᵀ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hATA
  have hcong := pslrLeftShear_mul_posSaddleMatrix_mul_pslrRightShear B C hATA
  have hMsad : posSaddleMatrix A B C = P⁻¹ * pslrCongruentMatrix A B C * Q⁻¹ := by
    calc
      posSaddleMatrix A B C = (P⁻¹ * P) * posSaddleMatrix A B C * (Q * Q⁻¹) := by
        rw [Matrix.nonsing_inv_mul _ hPdet, Matrix.mul_nonsing_inv _ hQdet,
          Matrix.one_mul, Matrix.mul_one]
      _ = P⁻¹ * (P * posSaddleMatrix A B C * Q) * Q⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P⁻¹ * pslrCongruentMatrix A B C * Q⁻¹ := by rw [hcong]
  have hDmul : pslrCongruentMatrix A B C *
      Matrix.fromBlocks (Aᵀ * A)⁻¹ 0 0 (pslrApproxSchurInv A B C k V H) =
      Matrix.fromBlocks 1 0 0 (negSchurComplement A B C * pslrApproxSchurInv A B C k V H) := by
    rw [pslrCongruentMatrix_def, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_nonsing_inv _ hAdet]
  calc
    posSaddleMatrix A B C * pslrPrecondInv A B C k V H
        = (P⁻¹ * pslrCongruentMatrix A B C * Q⁻¹) *
            (Q * Matrix.fromBlocks (Aᵀ * A)⁻¹ 0 0 (pslrApproxSchurInv A B C k V H) * P) := by
          rw [hMsad, pslrPrecondInv_def]
    _ = P⁻¹ * (pslrCongruentMatrix A B C * ((Q⁻¹ * Q) *
          Matrix.fromBlocks (Aᵀ * A)⁻¹ 0 0 (pslrApproxSchurInv A B C k V H))) * P := by
          simp only [Matrix.mul_assoc]
    _ = P⁻¹ * (pslrCongruentMatrix A B C *
          Matrix.fromBlocks (Aᵀ * A)⁻¹ 0 0 (pslrApproxSchurInv A B C k V H)) * P := by
          rw [Matrix.nonsing_inv_mul _ hQdet, Matrix.one_mul]
    _ = P⁻¹ * Matrix.fromBlocks 1 0 0
          (negSchurComplement A B C * pslrApproxSchurInv A B C k V H) * P := by rw [hDmul]

/-- Exact preconditioned-residual deviation identity: when `IsUnit (Aᵀ * A)`, `IsUnit C`, and
`IsUnit (pslrApproxFilter V H)`,
`1 - posSaddleMatrix A B C * pslrPrecondInv A B C k V H` is conjugate to
`fromBlocks 0 0 0 (pslrErrDiff A B C k V H * (pslrApproxFilter V H)⁻¹)`. -/
theorem one_sub_posSaddleMatrix_mul_pslrPrecondInv {A : Matrix p n R} {B : Matrix m n R}
    {C : Matrix m m R} (hATA : IsUnit (Aᵀ * A)) (hC : IsUnit C) (k : ℕ)
    {V : Matrix m rk R} {H : Matrix rk rk R} (hZ : IsUnit (pslrApproxFilter V H)) :
    1 - posSaddleMatrix A B C * pslrPrecondInv A B C k V H =
      (pslrLeftShear A B)⁻¹ *
        Matrix.fromBlocks 0 0 0 (pslrErrDiff A B C k V H * (pslrApproxFilter V H)⁻¹) *
        pslrLeftShear A B := by
  have hPdet : IsUnit (pslrLeftShear A B).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_pslrLeftShear A B)
  have hZdet : IsUnit (pslrApproxFilter V H).det := (Matrix.isUnit_iff_isUnit_det _).mp hZ
  have hschur : 1 - negSchurComplement A B C * pslrApproxSchurInv A B C k V H =
      pslrErrDiff A B C k V H * (pslrApproxFilter V H)⁻¹ := by
    rw [pslrApproxSchurInv_def, ← Matrix.mul_assoc, negSchurComplement_mul_pslrApproxSum B hC k]
    have hsplit : 1 - pslrError (schurIterMatrix A B C) C k =
        pslrApproxFilter V H - pslrErrDiff A B C k V H := by
      rw [pslrApproxFilter_def, pslrErrDiff_def]; abel
    rw [hsplit, Matrix.sub_mul, ← pslrApproxFilter_def, Matrix.mul_nonsing_inv _ hZdet,
      sub_sub_cancel]
  have h1 : (1 : Matrix (n ⊕ m) (n ⊕ m) R) =
      (pslrLeftShear A B)⁻¹ * Matrix.fromBlocks (1 : Matrix n n R) 0 0 (1 : Matrix m m R) *
        pslrLeftShear A B := by
    rw [Matrix.fromBlocks_one, Matrix.mul_one, Matrix.nonsing_inv_mul _ hPdet]
  rw [posSaddleMatrix_mul_pslrPrecondInv_eq B C k V H hATA]
  nth_rw 1 [h1]
  calc
    (pslrLeftShear A B)⁻¹ * Matrix.fromBlocks (1 : Matrix n n R) 0 0 (1 : Matrix m m R) *
          pslrLeftShear A B -
        (pslrLeftShear A B)⁻¹ *
          Matrix.fromBlocks 1 0 0 (negSchurComplement A B C * pslrApproxSchurInv A B C k V H) *
          pslrLeftShear A B
        = (pslrLeftShear A B)⁻¹ *
            (Matrix.fromBlocks (1 : Matrix n n R) 0 0 (1 : Matrix m m R) -
              Matrix.fromBlocks 1 0 0 (negSchurComplement A B C * pslrApproxSchurInv A B C k V H)) *
            pslrLeftShear A B := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    _ = (pslrLeftShear A B)⁻¹ *
          Matrix.fromBlocks 0 0 0 (pslrErrDiff A B C k V H * (pslrApproxFilter V H)⁻¹) *
          pslrLeftShear A B := by
          have hblk : Matrix.fromBlocks (1 : Matrix n n R) 0 0 (1 : Matrix m m R) -
              Matrix.fromBlocks 1 0 0 (negSchurComplement A B C * pslrApproxSchurInv A B C k V H) =
              Matrix.fromBlocks 0 0 0 (pslrErrDiff A B C k V H * (pslrApproxFilter V H)⁻¹) := by
            ext (i | i) (j | j)
            · simp [Matrix.one_apply]
            · simp
            · simp
            · simp [Matrix.one_apply, ← hschur]
          rw [hblk]

/-- Exact solver theorem for Algorithm 3: when `IsUnit (Aᵀ * A)`, `IsUnit C`,
`pslrError (schurIterMatrix A B C) C k = V * H * Vᵀ`, `Vᵀ * V = 1`, and `IsUnit (1 - H)`,
`posSaddleMatrix A B C` is a unit, `pslrPrecondInv A B C k V H = (posSaddleMatrix A B C)⁻¹`, and
`pslrApply A B C k V H f g` gives the exact solution `(posSaddleMatrix A B C)⁻¹ *ᵥ Sum.elim f g`
to `posSaddleMatrix A B C *ᵥ z = Sum.elim f g`. -/
theorem pslrApply_eq_inv_mulVec_of_err_eq [DecidableEq rk] {A : Matrix p n R} {B : Matrix m n R}
    {C : Matrix m m R} (hATA : IsUnit (Aᵀ * A)) (hC : IsUnit C) {k : ℕ}
    {V : Matrix m rk R} {H : Matrix rk rk R}
    (hE : pslrError (schurIterMatrix A B C) C k = V * H * Vᵀ)
    (hV : Vᵀ * V = 1) (hH : IsUnit ((1 : Matrix rk rk R) - H)) (f : n → R) (g : m → R) :
    IsUnit (posSaddleMatrix A B C) ∧
      pslrPrecondInv A B C k V H = (posSaddleMatrix A B C)⁻¹ ∧
      pslrApply A B C k V H f g = (posSaddleMatrix A B C)⁻¹ *ᵥ Sum.elim f g ∧
      posSaddleMatrix A B C *ᵥ pslrApply A B C k V H f g = Sum.elim f g := by
  have hZ : IsUnit (pslrApproxFilter V H) := by
    rw [pslrApproxFilter_def]
    exact (isUnit_one_sub_mul_mul_transpose_iff H hV).mpr hH
  have hdiff : pslrErrDiff A B C k V H = 0 := by rw [pslrErrDiff_def, hE, sub_self]
  have hprod : posSaddleMatrix A B C * pslrPrecondInv A B C k V H = 1 := by
    have h0 := one_sub_posSaddleMatrix_mul_pslrPrecondInv (B := B) hATA hC k hZ
    rw [hdiff, Matrix.zero_mul, Matrix.fromBlocks_zero, Matrix.mul_zero, Matrix.zero_mul] at h0
    exact (sub_eq_zero.mp h0).symm
  have hunit : IsUnit (posSaddleMatrix A B C) :=
    isUnit_iff_exists_inv.mpr ⟨pslrPrecondInv A B C k V H, hprod⟩
  have hinv : pslrPrecondInv A B C k V H = (posSaddleMatrix A B C)⁻¹ :=
    (Matrix.inv_eq_right_inv hprod).symm
  have happly : pslrApply A B C k V H f g = (posSaddleMatrix A B C)⁻¹ *ᵥ Sum.elim f g := by
    rw [pslrApply_eq_pslrPrecondInv_mulVec A B C k hV hH, hinv]
  have hsol : posSaddleMatrix A B C *ᵥ pslrApply A B C k V H f g = Sum.elim f g := by
    rw [pslrApply_eq_pslrPrecondInv_mulVec A B C k hV hH, Matrix.mulVec_mulVec, hprod,
      Matrix.one_mulVec]
  exact ⟨hunit, hinv, happly, hsol⟩

/-- Counterexample on `Fin 2` for the sign error in Step 2 of Algorithm 3 (`g - B (Aᵀ A)⁻¹ f` vs
`g + B (Aᵀ A)⁻¹ f`): for `A = B = C = 1`, `f = ![1, 0]`, `g = 0`, `k = 0`, `V = 1`,
`H = pslrError M C 0`, `pslrApply` solves the saddle-point system exactly whereas replacing `+` by
`-` in Step 2 yields a vector that fails to satisfy `posSaddleMatrix A B C *ᵥ z' = Sum.elim f g`. -/
theorem exists_alg3_step2_sign_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let f : Fin 2 → ℝ := ![1, 0]
    let g : Fin 2 → ℝ := 0
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    let H : Matrix (Fin 2) (Fin 2) ℝ := pslrError (schurIterMatrix A B C) C 0
    let y₀_bad : Fin 2 → ℝ := g - B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ f)
    let y₁_bad : Fin 2 → ℝ := y₀_bad + V *ᵥ (pslrWoodburyCap H *ᵥ (Vᵀ *ᵥ y₀_bad))
    let y_bad : Fin 2 → ℝ := pslrApproxSum (schurIterMatrix A B C) C 0 *ᵥ y₁_bad
    let x_bad : Fin 2 → ℝ := (Aᵀ * A)⁻¹ *ᵥ (f - Bᵀ *ᵥ y_bad)
    posSaddleMatrix A B C *ᵥ pslrApply A B C 0 V H f g = Sum.elim f g ∧
      posSaddleMatrix A B C *ᵥ Sum.elim x_bad y_bad ≠ Sum.elim f g := by
  intro A B C f g V H y₀_bad y₁_bad y_bad x_bad
  have hATA : IsUnit (Aᵀ * A) := by simp [A]
  have hC : IsUnit C := by simp [C]
  have hV : Vᵀ * V = 1 := by simp [V]
  have hE : pslrError (schurIterMatrix A B C) C 0 = V * H * Vᵀ := by simp [H, V]
  have hHval : (1 : Matrix (Fin 2) (Fin 2) ℝ) - H = (2 : ℝ) • 1 := by
    have hM : schurIterMatrix A B C = -1 := by simp [schurIterMatrix_def, A, B, C]
    rw [show H = pslrError (schurIterMatrix A B C) C 0 from rfl, pslrError_def, hM]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C] <;> norm_num
  have hH : IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) - H) := by
    rw [hHval]
    exact isUnit_iff_exists_inv.mpr ⟨(1 / 2 : ℝ) • 1, by
      ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  have hgood := (pslrApply_eq_inv_mulVec_of_err_eq hATA hC hE hV hH f g).2.2.2
  refine ⟨hgood, fun hbad ↦ ?_⟩
  have hcap : pslrWoodburyCap H = -(1 / 2 : ℝ) • 1 := by
    rw [pslrWoodburyCap_def, hHval]
    have h2inv : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = (1 / 2 : ℝ) • 1 := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [h2inv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hy_val : y_bad = ![-(1 / 2 : ℝ), 0] := by
    ext i
    fin_cases i <;>
      simp [y_bad, y₁_bad, y₀_bad, A, B, C, V, f, g, schurIterMatrix_def, pslrApproxSum_def,
        hcap, Matrix.neg_mulVec, Matrix.smul_mulVec]; norm_num
  have hx_val : x_bad = ![(3 / 2 : ℝ), 0] := by
    ext i
    fin_cases i <;> simp [x_bad, hy_val, A, B, f]; norm_num
  have hrow := congrFun hbad (Sum.inr 0)
  rw [posSaddleMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_inr, hx_val, hy_val] at hrow
  simp [B, C, f, g, Matrix.neg_mulVec] at hrow
  norm_num at hrow

/-- Counterexample on `Fin 2` for the missing transpose in Step 5 of Algorithm 3 (`f - B *ᵥ y` vs
`f - Bᵀ *ᵥ y`): for `A = C = 1`, `B = ![![0, 1], ![0, 0]]`, `f = 0`, `g = ![2, 0]`, the exact
solution `(x, y) = (![0, -1], ![1, 0])` satisfies `x = (Aᵀ * A)⁻¹ *ᵥ (f - Bᵀ *ᵥ y)`, whereas
`(Aᵀ * A)⁻¹ *ᵥ (f - B *ᵥ y) ≠ x` and fails to solve the saddle-point system. -/
theorem exists_alg3_step5_transpose_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x : Fin 2 → ℝ := ![0, -1]
    let y : Fin 2 → ℝ := ![1, 0]
    let f : Fin 2 → ℝ := 0
    let g : Fin 2 → ℝ := ![2, 0]
    let x_bad : Fin 2 → ℝ := (Aᵀ * A)⁻¹ *ᵥ (f - B *ᵥ y)
    posSaddleMatrix A B C *ᵥ Sum.elim x y = Sum.elim f g ∧
      x = (Aᵀ * A)⁻¹ *ᵥ (f - Bᵀ *ᵥ y) ∧
      x_bad ≠ x ∧ posSaddleMatrix A B C *ᵥ Sum.elim x_bad y ≠ Sum.elim f g := by
  intro A B C x y f g x_bad
  have hBy : B *ᵥ y = 0 := by
    ext i; fin_cases i <;> simp [B, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hBTy : Bᵀ *ᵥ y = ![0, 1] := by
    ext i; fin_cases i <;> simp [B, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hBx : B *ᵥ x = ![-1, 0] := by
    ext i; fin_cases i <;> simp [B, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hx_bad_val : x_bad = 0 := by simp [x_bad, A, f, hBy]
  have hsol : posSaddleMatrix A B C *ᵥ Sum.elim x y = Sum.elim f g := by
    rw [posSaddleMatrix_def, Matrix.fromBlocks_mulVec]
    ext (i | j)
    · fin_cases i <;> simp [A, x, f, hBTy]
    · fin_cases j <;> simp [C, y, g, Matrix.neg_mulVec, hBx]; norm_num
  have hx_good : x = (Aᵀ * A)⁻¹ *ᵥ (f - Bᵀ *ᵥ y) := by
    ext i
    fin_cases i <;> simp [A, x, f, hBTy]
  have hx_ne : x_bad ≠ x := by
    intro h
    have h1 := congrFun h 1
    rw [hx_bad_val] at h1
    simp [x] at h1
  refine ⟨hsol, hx_good, hx_ne, fun hbad ↦ ?_⟩
  have h1 := congrFun hbad (Sum.inl 1)
  rw [posSaddleMatrix_def, Matrix.fromBlocks_mulVec, hx_bad_val] at h1
  simp [A, f, hBTy] at h1

end AlgorithmThree

/-! ### 4. PSLR-Preconditioned GMRES Convergence and Section 3.2 Complexity Analysis -/

section PSLRGMRES

open scoped Matrix.Norms.L2Operator

variable {p m n rk : Type*} [Fintype p] [Fintype m] [Fintype n] [Fintype rk]
variable [DecidableEq n] [DecidableEq m]

/-- Zero-step GMRES termination from the PSLR initial guess: under exact low-rank capture
`pslrError ... = V * H * Vᵀ`, `x₀ := WithLp.toLp 2 (pslrApply A B C k V H f g)` already has zero
residual for `posSaddleMatrix A B C`, so `gmresIterate` returns the exact solution at step `0`
(and every `j : ℕ`). -/
theorem pslr_gmres_initial_residual_zero_of_err_eq [DecidableEq rk] {A : Matrix p n ℝ}
    {B : Matrix m n ℝ} {C : Matrix m m ℝ} (hATA : IsUnit (Aᵀ * A)) (hC : IsUnit C) {k : ℕ}
    {V : Matrix m rk ℝ} {H : Matrix rk rk ℝ}
    (hE : pslrError (schurIterMatrix A B C) C k = V * H * Vᵀ)
    (hV : Vᵀ * V = 1) (hH : IsUnit ((1 : Matrix rk rk ℝ) - H)) (f : n → ℝ) (g : m → ℝ) :
    let M_sad := posSaddleMatrix A B C
    let b_vec : EuclideanSpace ℝ (n ⊕ m) := WithLp.toLp 2 (Sum.elim f g)
    let x₀ : EuclideanSpace ℝ (n ⊕ m) := WithLp.toLp 2 (pslrApply A B C k V H f g)
    b_vec - M_sad.toEuclideanLin x₀ = 0 ∧
      ∀ j : ℕ, M_sad.gmresIterate b_vec x₀ j = x₀ ∧
        M_sad.gmresIterate b_vec x₀ j = M_sad⁻¹.toEuclideanLin b_vec := by
  intro M_sad b_vec x₀
  obtain ⟨hunit, -, -, hsol⟩ := pslrApply_eq_inv_mulVec_of_err_eq hATA hC hE hV hH f g
  have hMx : M_sad.toEuclideanLin x₀ = b_vec := WithLp.ofLp_injective 2 hsol
  have hres0 : b_vec - M_sad.toEuclideanLin x₀ = 0 := sub_eq_zero.mpr hMx.symm
  have hx_inv : x₀ = M_sad⁻¹.toEuclideanLin b_vec := by
    have hdet : IsUnit M_sad.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    apply WithLp.ofLp_injective 2
    rw [← hMx]
    change (pslrApply A B C k V H f g) = M_sad⁻¹ *ᵥ (M_sad *ᵥ (pslrApply A B C k V H f g))
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  refine ⟨hres0, fun j ↦ ?_⟩
  have hgm := Matrix.isLeast_norm_sub_gmresIterate hunit b_vec x₀ j
  have hle : ‖b_vec - M_sad.toEuclideanLin (M_sad.gmresIterate b_vec x₀ j)‖ ≤ 0 := by
    have h0 := hgm.2 ⟨x₀, by simp, rfl⟩
    change ‖b_vec - M_sad.toEuclideanLin (M_sad.gmresIterate b_vec x₀ j)‖ ≤
        ‖b_vec - M_sad.toEuclideanLin x₀‖ at h0
    rwa [hres0, norm_zero] at h0
  have hresj : b_vec - M_sad.toEuclideanLin (M_sad.gmresIterate b_vec x₀ j) = 0 :=
    norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  have hMj : M_sad.toEuclideanLin (M_sad.gmresIterate b_vec x₀ j) = b_vec :=
    (sub_eq_zero.mp hresj).symm
  have hdet : IsUnit M_sad.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hj_inv : M_sad.gmresIterate b_vec x₀ j = M_sad⁻¹.toEuclideanLin b_vec := by
    apply WithLp.ofLp_injective 2
    have hMxj : M_sad *ᵥ (M_sad.gmresIterate b_vec x₀ j).ofLp = b_vec.ofLp := by
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrArg WithLp.ofLp hMj
    change (M_sad.gmresIterate b_vec x₀ j).ofLp = M_sad⁻¹ *ᵥ b_vec.ofLp
    rw [← hMxj, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  exact ⟨hj_inv.trans hx_inv.symm, hj_inv⟩

/-- Initial residual identity and `ℓ₂` bound when using `pslrApply` as the GMRES initial guess
`x_pre` (for general low-rank factors `(V, H)`):
`‖b_vec - M_sad x_pre‖ ≤ ‖P⁻¹‖ * ‖X * Z⁻¹‖ * ‖P‖ * ‖b_vec‖`, and GMRES never increases this
residual norm. -/
theorem pslr_gmres_initial_residual_bound [DecidableEq rk] {A : Matrix p n ℝ} {B : Matrix m n ℝ}
    {C : Matrix m m ℝ} (hATA : IsUnit (Aᵀ * A)) (hC : IsUnit C) {k : ℕ}
    {V : Matrix m rk ℝ} {H : Matrix rk rk ℝ} (hV : Vᵀ * V = 1)
    (hH : IsUnit ((1 : Matrix rk rk ℝ) - H)) (hS : IsUnit (negSchurComplement A B C))
    (f : n → ℝ) (g : m → ℝ) :
    let M_sad := posSaddleMatrix A B C
    let b_vec : EuclideanSpace ℝ (n ⊕ m) := WithLp.toLp 2 (Sum.elim f g)
    let x_pre : EuclideanSpace ℝ (n ⊕ m) := WithLp.toLp 2 (pslrApply A B C k V H f g)
    let E_pre := (pslrLeftShear A B)⁻¹ *
      Matrix.fromBlocks 0 0 0 (pslrErrDiff A B C k V H * (pslrApproxFilter V H)⁻¹) *
      pslrLeftShear A B
    b_vec - M_sad.toEuclideanLin x_pre = E_pre.toEuclideanLin b_vec ∧
      ‖b_vec - M_sad.toEuclideanLin x_pre‖ ≤ ‖E_pre‖ * ‖b_vec‖ ∧
      ∀ j : ℕ, ‖b_vec - M_sad.toEuclideanLin (M_sad.gmresIterate b_vec x_pre j)‖ ≤
        ‖E_pre‖ * ‖b_vec‖ := by
  intro M_sad b_vec x_pre E_pre
  have hZ : IsUnit (pslrApproxFilter V H) := by
    rw [pslrApproxFilter_def]
    exact (isUnit_one_sub_mul_mul_transpose_iff H hV).mpr hH
  have hEpre : 1 - M_sad * pslrPrecondInv A B C k V H = E_pre :=
    one_sub_posSaddleMatrix_mul_pslrPrecondInv hATA hC k hZ
  have hres : b_vec - M_sad.toEuclideanLin x_pre = E_pre.toEuclideanLin b_vec := by
    apply WithLp.ofLp_injective 2
    have hx : x_pre.ofLp = pslrPrecondInv A B C k V H *ᵥ b_vec.ofLp :=
      pslrApply_eq_pslrPrecondInv_mulVec A B C k hV hH f g
    change b_vec.ofLp - M_sad *ᵥ x_pre.ofLp = E_pre *ᵥ b_vec.ofLp
    rw [hx, Matrix.mulVec_mulVec, ← hEpre, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hnorm : ‖b_vec - M_sad.toEuclideanLin x_pre‖ ≤ ‖E_pre‖ * ‖b_vec‖ := by
    rw [hres]
    exact E_pre.l2_opNorm_mulVec b_vec
  have hunitSad : IsUnit M_sad := (isUnit_posSaddleMatrix_iff B C hATA).mpr hS
  refine ⟨hres, hnorm, fun j ↦ ?_⟩
  have hle := (Matrix.isLeast_norm_sub_gmresIterate hunitSad b_vec x_pre j).2
    ⟨x_pre, by simp, rfl⟩
  exact hle.trans hnorm

/-- Finite termination of right-preconditioned PSLR-GMRES: whenever `M_sad` and `P_inv` are units
and `Fintype.card n + Fintype.card m ≤ j`, the `j`-th GMRES iterate for `(M_sad * P_inv) y = b`
solves `M_sad (P_inv y_j) = b` exactly. -/
theorem pslr_gmres_finite_termination {A : Matrix p n ℝ} {B : Matrix m n ℝ} {C : Matrix m m ℝ}
    (k : ℕ) (V : Matrix m rk ℝ) (H : Matrix rk rk ℝ)
    (hSad : IsUnit (posSaddleMatrix A B C))
    (hP : IsUnit (pslrPrecondInv A B C k V H))
    (b_vec y₀ : EuclideanSpace ℝ (n ⊕ m)) {j : ℕ}
    (hj : Fintype.card n + Fintype.card m ≤ j) :
    let M_sad := posSaddleMatrix A B C
    let P_inv := pslrPrecondInv A B C k V H
    let y_j := (M_sad * P_inv).gmresIterate b_vec y₀ j
    b_vec - M_sad.toEuclideanLin (P_inv.toEuclideanLin y_j) = 0 ∧
      P_inv.toEuclideanLin y_j = M_sad⁻¹.toEuclideanLin b_vec := by
  intro M_sad P_inv y_j
  have hcard : Fintype.card (n ⊕ m) ≤ j := by simpa [Fintype.card_sum] using hj
  have hres := Matrix.sub_toEuclideanLin_gmresIterate_eq_zero_of_card_le
    (hSad.mul hP) b_vec y₀ hcard
  have hmul : (M_sad * P_inv).toEuclideanLin y_j =
      M_sad.toEuclideanLin (P_inv.toEuclideanLin y_j) :=
    WithLp.ofLp_injective 2 (by
      change (M_sad * P_inv) *ᵥ y_j.ofLp = M_sad *ᵥ (P_inv *ᵥ y_j.ofLp)
      rw [Matrix.mulVec_mulVec])
  have hres' : b_vec - M_sad.toEuclideanLin (P_inv.toEuclideanLin y_j) = 0 := by
    simpa [y_j, hmul] using hres
  have hdet : IsUnit M_sad.det := (Matrix.isUnit_iff_isUnit_det _).mp hSad
  refine ⟨hres', ?_⟩
  apply WithLp.ofLp_injective 2
  have hMx : M_sad *ᵥ (P_inv.toEuclideanLin y_j).ofLp = b_vec.ofLp :=
    (congrArg WithLp.ofLp (sub_eq_zero.mp hres')).symm
  change (P_inv.toEuclideanLin y_j).ofLp = M_sad⁻¹ *ᵥ b_vec.ofLp
  rw [← hMx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Exact one-step termination of right-preconditioned PSLR-GMRES under exact low-rank capture
`pslrError ... = V * H * Vᵀ`: `posSaddleMatrix * pslrPrecondInv = 1`, so `gmresIterate ... 1`
returns the exact solution from any initial guess `y₀`. -/
theorem pslr_gmres_one_step_of_exact [DecidableEq rk] {A : Matrix p n ℝ} {B : Matrix m n ℝ}
    {C : Matrix m m ℝ} (hATA : IsUnit (Aᵀ * A)) (hC : IsUnit C) {k : ℕ}
    {V : Matrix m rk ℝ} {H : Matrix rk rk ℝ}
    (hE : pslrError (schurIterMatrix A B C) C k = V * H * Vᵀ)
    (hV : Vᵀ * V = 1) (hH : IsUnit ((1 : Matrix rk rk ℝ) - H))
    (b_vec y₀ : EuclideanSpace ℝ (n ⊕ m)) :
    let M_sad := posSaddleMatrix A B C
    let P_inv := pslrPrecondInv A B C k V H
    let y₁ := (M_sad * P_inv).gmresIterate b_vec y₀ 1
    M_sad * P_inv = 1 ∧ y₁ = b_vec ∧ P_inv.toEuclideanLin y₁ = M_sad⁻¹.toEuclideanLin b_vec := by
  intro M_sad P_inv y₁
  obtain ⟨hunit, hinv, -, -⟩ := pslrApply_eq_inv_mulVec_of_err_eq hATA hC hE hV hH 0 0
  have hdet : IsUnit M_sad.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hMP : M_sad * P_inv = 1 := by
    change M_sad * pslrPrecondInv A B C k V H = 1
    rw [hinv, Matrix.mul_nonsing_inv _ hdet]
  rcases isEmpty_or_nonempty (n ⊕ m) with _ | _
  · exact ⟨hMP, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · have hdeg : (minpoly ℝ (M_sad * P_inv)).natDegree ≤ 1 := by
      rw [hMP, minpoly.one, show (Polynomial.X - 1 : ℝ[X]) = Polynomial.X - Polynomial.C 1 by simp,
        Polynomial.natDegree_X_sub_C]
    have hgm := Matrix.gmresIterate_eq_inv_toEuclideanLin_of_minpoly_natDegree_le
      (hMP.symm ▸ isUnit_one) hdeg b_vec y₀
    have hy1 : y₁ = b_vec := by
      dsimp only [y₁]
      rw [hgm.2, hMP, inv_one]
      exact WithLp.ofLp_injective 2 (Matrix.one_mulVec b_vec.ofLp)
    refine ⟨hMP, hy1, ?_⟩
    rw [hy1]
    dsimp only [P_inv]
    rw [hinv]

/-- Geometric residual contraction bound for right-preconditioned PSLR-GMRES: if `M_sad` and
`P_inv` are units and `‖1 - M_sad * P_inv‖ ≤ q`, then at every GMRES step `j : ℕ`,
`‖b_vec - M_sad (P_inv y_j)‖ ≤ q ^ j * ‖b_vec - (M_sad * P_inv) y₀‖`; moreover, `M_sad * P_inv`
satisfies the coercivity inequality `(1 - q) * ‖v‖^2 ≤ Re ⟪v, (M_sad * P_inv) v⟫`. -/
theorem pslr_gmres_contraction {A : Matrix p n ℝ} {B : Matrix m n ℝ} {C : Matrix m m ℝ}
    (k : ℕ) (V : Matrix m rk ℝ) (H : Matrix rk rk ℝ)
    (hSad : IsUnit (posSaddleMatrix A B C))
    (hP : IsUnit (pslrPrecondInv A B C k V H))
    {q : ℝ} (hq : ‖(1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) - posSaddleMatrix A B C *
      pslrPrecondInv A B C k V H‖ ≤ q)
    (b_vec y₀ : EuclideanSpace ℝ (n ⊕ m)) (j : ℕ) :
    let M_sad := posSaddleMatrix A B C
    let P_inv := pslrPrecondInv A B C k V H
    let T := M_sad * P_inv
    ‖b_vec - M_sad.toEuclideanLin (P_inv.toEuclideanLin (T.gmresIterate b_vec y₀ j))‖ ≤
      q ^ j * ‖b_vec - T.toEuclideanLin y₀‖ ∧
      (∀ v : EuclideanSpace ℝ (n ⊕ m), (1 - q) * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, T.toEuclideanLin v⟫) := by
  intro M_sad P_inv T
  have hTy : ∀ y : EuclideanSpace ℝ (n ⊕ m),
      T.toEuclideanLin y = M_sad.toEuclideanLin (P_inv.toEuclideanLin y) := fun y ↦
    WithLp.ofLp_injective 2 (by
      change (M_sad * P_inv) *ᵥ y.ofLp = M_sad *ᵥ (P_inv *ᵥ y.ofLp)
      rw [Matrix.mulVec_mulVec])
  have hacc : ∀ v : EuclideanSpace ℝ (n ⊕ m),
      (1 - q) * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, T.toEuclideanLin v⟫ := fun v ↦ by
    have hsub : (1 - T).toEuclideanLin v = v - T.toEuclideanLin v :=
      WithLp.ofLp_injective 2 (by
        change (1 - T) *ᵥ v.ofLp = v.ofLp - T *ᵥ v.ofLp
        rw [Matrix.sub_mulVec, Matrix.one_mulVec])
    have hinner : ⟪v, (1 - T).toEuclideanLin v⟫ = ‖v‖ ^ 2 - ⟪v, T.toEuclideanLin v⟫ := by
      rw [hsub, inner_sub_right, real_inner_self_eq_norm_sq]
    have hbound : ⟪v, (1 - T).toEuclideanLin v⟫ ≤ q * ‖v‖ ^ 2 := by
      calc
        ⟪v, (1 - T).toEuclideanLin v⟫
            ≤ ‖v‖ * ‖(1 - T).toEuclideanLin v‖ := real_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖1 - T‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left ((1 - T).l2_opNorm_mulVec v) (norm_nonneg v)
        _ ≤ ‖v‖ * (q * ‖v‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hq (norm_nonneg v)) (norm_nonneg v)
        _ = q * ‖v‖ ^ 2 := by ring
    rw [hinner] at hbound
    simp only [RCLike.re_to_real]
    linarith
  refine ⟨?_, hacc⟩
  rw [← hTy]
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · let poly : ℝ[X] := (1 - Polynomial.X) ^ j
    have hpoly_mem : poly ∈ Polynomial.residualPolySet ℝ j := by
      refine Polynomial.mem_residualPolySet_iff.mpr
        ⟨Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le
          (Polynomial.natDegree_pow_le.trans ?_)), by simp [poly]⟩
      have h1 : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
      exact (Nat.mul_le_mul_left j h1).trans (Nat.mul_one j).le
    have hpolyT : Polynomial.aeval T poly = (1 - T) ^ j := by
      simp [poly]
    have hmin : ‖b_vec - T.toEuclideanLin (T.gmresIterate b_vec y₀ j)‖ ≤
        ‖(Polynomial.aeval (T.toEuclideanLin :
          Module.End ℝ (EuclideanSpace ℝ (n ⊕ m))) poly) (b_vec - T.toEuclideanLin y₀)‖ :=
      (Matrix.isLeast_residualPolySet_norm_sub_gmresIterate (hSad.mul hP) b_vec y₀ j).2
        ⟨poly, hpoly_mem, rfl⟩
    rw [Matrix.aeval_toEuclideanLin_eq, hpolyT] at hmin
    have hpow_norm : ‖(1 - T) ^ j‖ ≤ q ^ j :=
      (norm_pow_le' (1 - T) (Nat.pos_of_ne_zero hj0)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hq j)
    exact hmin.trans ((((1 - T) ^ j).l2_opNorm_mulVec (b_vec - T.toEuclideanLin y₀)).trans
      (mul_le_mul_of_nonneg_right hpow_norm (norm_nonneg _)))

end PSLRGMRES

section TriangularInversionAndComplexity

/-- Diagonal entries of the inverse of an invertible lower-triangular matrix over a field:
`L⁻¹ i i = (L i i)⁻¹`. -/
theorem inv_apply_of_isLowerTriangular_diag {d : ℕ} {K : Type*} [Field K]
    {L : Matrix (Fin d) (Fin d) K} (hL : L.IsLowerTriangular) (hdiag : ∀ i, L i i ≠ 0)
    (i : Fin d) : L⁻¹ i i = (L i i)⁻¹ := by
  have hLu := isUnit_of_isLowerTriangular_of_diag_ne_zero hL hdiag
  have hdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det _).mp hLu
  let _ : Invertible L := Matrix.invertibleOfIsUnitDet L hdet
  have hLinv : L⁻¹.IsLowerTriangular := Matrix.blockTriangular_inv_of_blockTriangular hL
  have hmul : (L * L⁻¹) i i = 1 := by
    rw [Matrix.mul_nonsing_inv L hdet, Matrix.one_apply_eq]
  rw [Matrix.mul_apply_diag_of_isLowerTriangular hL hLinv i] at hmul
  exact eq_inv_of_mul_eq_one_right hmul

/-- Forward-substitution recurrence for the strictly lower-triangular entries (`j < i`) of `L⁻¹`:
`L⁻¹ i j = -(L i i)⁻¹ * ∑ k with j ≤ k < i, L i k * L⁻¹ k j`. -/
theorem inv_apply_of_isLowerTriangular_gt {d : ℕ} {K : Type*} [Field K]
    {L : Matrix (Fin d) (Fin d) K} (hL : L.IsLowerTriangular) (hdiag : ∀ i, L i i ≠ 0)
    {i j : Fin d} (hij : j < i) :
    L⁻¹ i j = -(L i i)⁻¹ *
      ∑ k : Fin d, if (j : ℕ) ≤ k ∧ (k : ℕ) < i then L i k * L⁻¹ k j else 0 := by
  have hLu := isUnit_of_isLowerTriangular_of_diag_ne_zero hL hdiag
  have hdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det _).mp hLu
  let _ : Invertible L := Matrix.invertibleOfIsUnitDet L hdet
  have hLinv : L⁻¹.IsLowerTriangular := Matrix.blockTriangular_inv_of_blockTriangular hL
  have hmul : (L * L⁻¹) i j = 0 := by
    rw [Matrix.mul_nonsing_inv L hdet, Matrix.one_apply_ne hij.ne']
  rw [Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ (fun k ↦ L i k * L⁻¹ k j)
    (Finset.mem_univ i)] at hmul
  have herase : (∑ k ∈ Finset.univ.erase i, L i k * L⁻¹ k j) =
      ∑ k : Fin d, if (j : ℕ) ≤ k ∧ (k : ℕ) < i then L i k * L⁻¹ k j else 0 := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun k : Fin d ↦ if (j : ℕ) ≤ k ∧ (k : ℕ) < i then L i k * L⁻¹ k j else 0)
      (Finset.mem_univ i)]
    simp only [lt_irrefl, and_false, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki_ne : k ≠ i := Finset.ne_of_mem_erase hk
    rcases lt_or_gt_of_ne hki_ne with hki | hik
    · by_cases hjk : (j : ℕ) ≤ k
      · simp [hjk, hki]
      · have hkj : k < j := Fin.lt_def.mpr (by omega)
        simp [hjk, hLinv hkj]
    · have hnot : ¬ (k : ℕ) < i := by omega
      simp [hnot, hL hik]
  rw [herase] at hmul
  have hisol : L i i * L⁻¹ i j =
      -(∑ k : Fin d, if (j : ℕ) ≤ k ∧ (k : ℕ) < i then L i k * L⁻¹ k j else 0) :=
    eq_neg_of_add_eq_zero_left hmul
  calc
    L⁻¹ i j = (L i i)⁻¹ * (L i i * L⁻¹ i j) := by
      rw [← mul_assoc, inv_mul_cancel₀ (hdiag i), one_mul]
    _ = -(L i i)⁻¹ * ∑ k : Fin d, if (j : ℕ) ≤ k ∧ (k : ℕ) < i then L i k * L⁻¹ k j else 0 := by
      rw [hisol]; ring

/-- Backward-substitution recurrence for the strictly upper-triangular entries (`i < j`) of `U⁻¹`
for an invertible upper-triangular matrix `U`:
`U⁻¹ i j = -(U i i)⁻¹ * ∑ k with i < k ≤ j, U i k * U⁻¹ k j`. -/
theorem inv_apply_of_isUpperTriangular_lt {d : ℕ} {K : Type*} [Field K]
    {U : Matrix (Fin d) (Fin d) K} (hU : U.IsUpperTriangular) (hdiag : ∀ i, U i i ≠ 0)
    {i j : Fin d} (hij : i < j) :
    U⁻¹ i j = -(U i i)⁻¹ *
      ∑ k : Fin d, if (i : ℕ) < k ∧ (k : ℕ) ≤ j then U i k * U⁻¹ k j else 0 := by
  have hUu := isUnit_of_isUpperTriangular_of_diag_ne_zero hU hdiag
  have hdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det _).mp hUu
  let _ : Invertible U := Matrix.invertibleOfIsUnitDet U hdet
  have hUinv : U⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hU
  have hmul : (U * U⁻¹) i j = 0 := by
    rw [Matrix.mul_nonsing_inv U hdet, Matrix.one_apply_ne hij.ne]
  rw [Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ (fun k ↦ U i k * U⁻¹ k j)
    (Finset.mem_univ i)] at hmul
  have herase : (∑ k ∈ Finset.univ.erase i, U i k * U⁻¹ k j) =
      ∑ k : Fin d, if (i : ℕ) < k ∧ (k : ℕ) ≤ j then U i k * U⁻¹ k j else 0 := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun k : Fin d ↦ if (i : ℕ) < k ∧ (k : ℕ) ≤ j then U i k * U⁻¹ k j else 0)
      (Finset.mem_univ i)]
    simp only [lt_irrefl, false_and, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki_ne : k ≠ i := Finset.ne_of_mem_erase hk
    rcases lt_or_gt_of_ne hki_ne with hki | hik
    · have hnot : ¬ (i : ℕ) < k := by omega
      simp [hnot, hU hki]
    · by_cases hkj : (k : ℕ) ≤ j
      · simp [hik, hkj]
      · have hjk : j < k := Fin.lt_def.mpr (by omega)
        simp [hkj, hUinv hjk]
  rw [herase] at hmul
  have hisol : U i i * U⁻¹ i j =
      -(∑ k : Fin d, if (i : ℕ) < k ∧ (k : ℕ) ≤ j then U i k * U⁻¹ k j else 0) :=
    eq_neg_of_add_eq_zero_left hmul
  calc
    U⁻¹ i j = (U i i)⁻¹ * (U i i * U⁻¹ i j) := by
      rw [← mul_assoc, inv_mul_cancel₀ (hdiag i), one_mul]
    _ = -(U i i)⁻¹ * ∑ k : Fin d, if (i : ℕ) < k ∧ (k : ℕ) ≤ j then U i k * U⁻¹ k j else 0 := by
      rw [hisol]; ring

/-- Concrete `Fin 2` witness illustrating the lower-triangular inverse recurrence: for lower
triangular `L = ![![1, 0], ![1, 1]]`, `L⁻¹ 0 1 = 0` while `L⁻¹ 1 0 = -1 ≠ 0` (computed by the
`j < i` forward-substitution formula, whereas the `k > i` upper sum vanishes identically). -/
theorem exists_lowerTriangular_inv_lower_nonzero_fin_two :
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]
    L.IsLowerTriangular ∧ L⁻¹ 0 1 = 0 ∧ L⁻¹ 1 0 = -1 ∧
      -(L 1 1)⁻¹ * (∑ k : Fin 2, if (1 : ℕ) < k then L 1 k * L⁻¹ k 0 else 0) = 0 := by
  intro L
  have hLtri : L.IsLowerTriangular := fun i j hij ↦ by
    change i < j at hij
    fin_cases i <;> fin_cases j <;> simp_all [L]
  have hLinv : L⁻¹ = Matrix.of ![![1, 0], ![-1, 1]] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hLtri, ?_, ?_, ?_⟩
  · rw [hLinv]; simp
  · rw [hLinv]; simp
  · simp [Fin.sum_univ_two]

/-- Scalar multiply-add step count for a single forward/backward triangular solve `L x = b` of
dimension `n`: `∑ i < n, (i + 1)`. -/
def triSolveOps (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, (i + 1)

/-- Closed form `2 * triSolveOps n = n * (n + 1)`. -/
theorem two_mul_triSolveOps (n : ℕ) : 2 * triSolveOps n = n * (n + 1) := by
  induction n with
  | zero => simp [triSolveOps]
  | succ n ih =>
    rw [triSolveOps, Finset.sum_range_succ, mul_add]
    change 2 * triSolveOps n + 2 * (n + 1) = (n + 1) * (n + 1 + 1)
    rw [ih]
    ring

/-- Single-RHS triangular solve complexity is `O(n^2)`. -/
theorem isBigO_triSolveOps :
    (fun n : ℕ ↦ (triSolveOps n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h2 : (2 : ℝ) * triSolveOps n = n * (n + 1) := by exact_mod_cast two_mul_triSolveOps n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : (triSolveOps n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  simpa only [Real.norm_natCast, one_mul, Real.norm_of_nonneg (sq_nonneg (n : ℝ))] using hle

/-- Exact inner-product term count `∑ i < n, ∑ j < i, (i - j)` for computing all strictly lower
entries of the full matrix inverse `L⁻¹`. -/
def triInvMultOps (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, (i - j)

private lemma two_mul_sum_sub (i : ℕ) :
    2 * ∑ j ∈ Finset.range i, (i - j) = i * (i + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hsplit : ∑ j ∈ Finset.range (i + 1), (i + 1 - j) =
        (∑ j ∈ Finset.range i, (i - j)) + (i + 1) := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel_left]
      have hterm : ∑ j ∈ Finset.range i, (i + 1 - j) =
          ∑ j ∈ Finset.range i, ((i - j) + 1) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j < i := Finset.mem_range.mp hj
        omega
      rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_one]
      omega
    rw [hsplit, mul_add, ih]
    ring

/-- Closed form `6 * triInvMultOps n = (n - 1) * n * (n + 1)` (cubic in `n`). -/
theorem six_mul_triInvMultOps (n : ℕ) : 6 * triInvMultOps n = (n - 1) * n * (n + 1) := by
  induction n with
  | zero => simp [triInvMultOps]
  | succ n ih =>
    rw [triInvMultOps, Finset.sum_range_succ, mul_add]
    change 6 * triInvMultOps n + 6 * ∑ j ∈ Finset.range n, (n - j) =
      (n + 1 - 1) * (n + 1) * (n + 1 + 1)
    rw [ih, show 6 * ∑ j ∈ Finset.range n, (n - j) =
      3 * (2 * ∑ j ∈ Finset.range n, (n - j)) by ring, two_mul_sum_sub n]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

/-- Full matrix inversion of a dense lower-triangular `n × n` matrix has cubic `O(n^3)`
complexity (and matching `Ω(n^3)` lower bound). -/
theorem isBigO_triInvMultOps_and_lower :
    (fun n : ℕ ↦ (triInvMultOps n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3) ∧
      (fun n : ℕ ↦ (n : ℝ) ^ 3) =O[atTop] (fun n : ℕ ↦ (triInvMultOps n : ℝ)) := by
  constructor
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h6 : (6 : ℝ) * triInvMultOps n = ((n - 1 : ℕ) : ℝ) * n * (n + 1) := by
      exact_mod_cast six_mul_triInvMultOps n
    have hnsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hnsub] at h6
    have h6_le : (6 : ℝ) * triInvMultOps n ≤ 6 * (n : ℝ) ^ 3 := by
      have h1 : (n : ℝ) - 1 ≤ n := by linarith
      have h2 : (n : ℝ) + 1 ≤ 2 * n := by linarith
      have hnonneg : 0 ≤ ((n : ℝ) - 1) * n := by nlinarith
      have hnn_n : (0 : ℝ) ≤ n := by linarith
      calc
        (6 : ℝ) * triInvMultOps n = ((n : ℝ) - 1) * n * (n + 1) := h6
        _ ≤ ((n : ℝ) - 1) * n * (2 * n) := mul_le_mul_of_nonneg_left h2 hnonneg
        _ ≤ n * n * (2 * n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hnn_n) (by linarith)
        _ = 2 * (n : ℝ) ^ 3 := by ring
        _ ≤ 6 * (n : ℝ) ^ 3 := by nlinarith
    have hle : (triInvMultOps n : ℝ) ≤ (n : ℝ) ^ 3 := by linarith
    simpa only [Real.norm_natCast, one_mul,
      Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) 3)] using hle
  · refine Asymptotics.IsBigO.of_bound 12 ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : 1 ≤ n := by omega
    have h6 : (6 : ℝ) * triInvMultOps n = ((n - 1 : ℕ) : ℝ) * n * (n + 1) := by
      exact_mod_cast six_mul_triInvMultOps n
    have hnsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hnsub] at h6
    have hlow : (n : ℝ) ^ 3 ≤ 12 * (triInvMultOps n : ℝ) := by
      have h1 : (n : ℝ) ≤ 2 * ((n : ℝ) - 1) := by linarith
      have h2 : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
      have hnonneg : 0 ≤ (n : ℝ) - 1 := by linarith
      calc
        (n : ℝ) ^ 3 = n * n * n := by ring
        _ ≤ (2 * ((n : ℝ) - 1)) * n * (n + 1) := by gcongr
        _ = 2 * (((n : ℝ) - 1) * n * (n + 1)) := by ring
        _ = 12 * (triInvMultOps n : ℝ) := by linarith
    simpa only [Real.norm_natCast,
      Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) 3)] using hlow

/-- Vector inner-product/axpy operation count at Arnoldi step `i` on `ℝ^n`: `2 * n * i`. -/
def arnoldiSingleStepVecOps (n i : ℕ) : ℕ := 2 * n * i

/-- Single-step Arnoldi orthogonalization cost at step `i ≤ rk` is bounded by `2 * rk * n` and
is `O(n)` for fixed `rk`, while the cumulative `rk`-step orthogonalization cost is
`n * rk * (rk + 1)`. -/
theorem arnoldiSingleStepVecOps_bounds (rk : ℕ) :
    (∀ n i : ℕ, i ≤ rk → arnoldiSingleStepVecOps n i ≤ 2 * rk * n) ∧
      ((fun n : ℕ ↦ (arnoldiSingleStepVecOps n rk : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ))) ∧
      (∀ n : ℕ, ∑ i ∈ Finset.Icc 1 rk, arnoldiSingleStepVecOps n i = n * rk * (rk + 1)) := by
  refine ⟨fun n i hi ↦ ?_, ?_, fun n ↦ ?_⟩
  · dsimp only [arnoldiSingleStepVecOps]
    calc
      2 * n * i ≤ 2 * n * rk := Nat.mul_le_mul_left (2 * n) hi
      _ = 2 * rk * n := by ring
  · refine Asymptotics.IsBigO.of_bound (2 * (rk : ℝ)) ?_
    filter_upwards with n
    simp only [arnoldiSingleStepVecOps, Nat.cast_mul, Nat.cast_ofNat, Real.norm_natCast]
    rw [Real.norm_of_nonneg (by positivity)]
    exact le_of_eq (by ring)
  · induction rk with
    | zero => simp
    | succ rk ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      dsimp only [arnoldiSingleStepVecOps]
      ring

/-- Dense PSLR-GMRES dominant arithmetic operation count `n^3 + rk * n + n^2 + n^2 * k`. -/
def densePslrOps (n rk k : ℕ) : ℕ := n ^ 3 + rk * n + n ^ 2 + n ^ 2 * k

/-- For fixed `rk, k`, `densePslrOps n rk k` is `O(n^3)` as `n → ∞`. -/
theorem isBigO_densePslrOps (rk k : ℕ) :
    (fun n : ℕ ↦ (densePslrOps n rk k : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3) := by
  refine Asymptotics.IsBigO.of_bound (2 + (rk : ℝ) + (k : ℝ)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
  have hn2sq : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
  have hle : (densePslrOps n rk k : ℝ) ≤ (2 + (rk : ℝ) + (k : ℝ)) * (n : ℝ) ^ 3 := by
    simp only [densePslrOps, Nat.cast_add, Nat.cast_pow, Nat.cast_mul]
    nlinarith [show (rk : ℝ) * (n : ℝ) ≤ (rk : ℝ) * (n : ℝ) ^ 3 from
        mul_le_mul_of_nonneg_left hn2 (Nat.cast_nonneg rk),
      show (n : ℝ) ^ 2 * (k : ℝ) ≤ (k : ℝ) * (n : ℝ) ^ 3 by
        rw [mul_comm ((n : ℝ) ^ 2)]; exact mul_le_mul_of_nonneg_left hn2sq (Nat.cast_nonneg k)]
  simpa only [Real.norm_natCast, Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) 3)] using hle

end TriangularInversionAndComplexity

end

end Papers.arxiv_2404_06061
