module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushun Zhang, Dmitry Rybin, Zhi-Quan Luo,
   "Finite Horizon Optimization: Framework and Applications", arXiv:2412.21068,
   https://arxiv.org/abs/2412.21068. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_21068.Formulation
public import Papers.arxiv_2412_21068.ChebyshevOpt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Spectral Diagonalization of the Primal–Dual Matrix, Block Diagonalization, and Norm Bounds

This module formalizes Section 4.3–4.4 (Lemma 1, Lemma 2, and Step 3 of the finite-horizon rate
proof) of Yushun Zhang, Dmitry Rybin, and Zhi-Quan Luo,
"Finite Horizon Optimization: Framework and Applications" (`arXiv:2412.21068`):

1. Explicit eigendecomposition and diagonalization of `updateM A β` for `m ≤ n`, `σ_i ≥ μ > 0`,
   and `β > 2 / μ`, together with the KKT solution-set nullspace characterization and exact
   orthogonal projection `kktClosestProj` onto `eqKKTSet`.
2. Block-diagonalization of `Γᵀ * Γ` via the involution `omegaMatrix` and the `2 × 2` blocks
   `blockBi`, along with exact trace, determinant, characteristic polynomial, and eigenvalue bounds
   in terms of `gammaConst β μ`.
3. Step 3 `2 × 2` positive-semidefinite Rayleigh-quotient bound and operator/Euclidean norm bound
   `eq_gamma_upper_bound` for vectors orthogonal to `null(updateM A β)` and distances to
   `eqKKTSet`.

## Source correspondence

- `main.tex`:
  - Lemma 1 (`\label{lemma_M}`, `\label{eq_eigen_M}`, `\label{eq_null_M}`, Section 4.4):
    `eigvecPlus`, `eigvecMinus`, `nullvec`, `eigMatrix`, `eigMatrixInv`,
    `eigMatrixInv_mul_updateM_mul_eigMatrix`, `lemma_M`, `updateM_mulVec_eq_zero_iff`,
    `isEqKKTSol_iff_sub_mem_null`, `kktClosestProj`, `euclidDist_eqKKTSet_eq`.
  - Lemma 2 (`\label{lemma_block_diag_gamma}`, `\label{eq_lambda_bi}`, Section 4.4):
    `omegaMatrix`, `updateM_transpose_eq`, `orderedMatProd_sub_smul_updateM_transpose`,
    `deltaProd`, `blockBi`, `omega_gamma_mul_eigMatrix`, `lemma_block_diag_gamma`, `epsBlock`,
    `lambda1BiSq`, `lambda2BiSq`, `charpoly_blockBi_sq`.
  - Step 3 (`\label{eq_gamma_upper_bound}`): `posSemidef_lambda2BiSq_smul_sub`,
    `opNorm_orderedMatProd_blockB_le`, `eq_gamma_upper_bound`, `eq_gamma_upper_bound_interval`,
    `eq_gamma_upper_bound_dist_kkt`.
-/

@[expose] public section

namespace Papers.arxiv_2412_21068

open scoped Matrix Matrix.Norms.L2Operator
open Polynomial

/-! ### 1. Lemma 1: Eigendecomposition of `updateM`, Diagonalization, and KKT Projection -/

section LemmaM

/-- The `i`-th singular value of `D : Matrix.FullSVD m n` when `m ≤ n`. -/
def svdSigma {m n : ℕ} (hm : m ≤ n) (D : Matrix.FullSVD m n) (i : Fin m) : ℝ :=
  D.s (Fin.castLE (le_min le_rfl hm) i)

@[simp, grind =] theorem svdSigma_def {m n : ℕ} (hm : m ≤ n) (D : Matrix.FullSVD m n)
    (i : Fin m) : svdSigma hm D i = D.s (Fin.castLE (le_min le_rfl hm) i) := rfl

/-- The `i`-th active right singular vector `v_i` (column `i` of `D.V` for `i < m ≤ n`). -/
def vCol {m n : ℕ} (hm : m ≤ n) (D : Matrix.FullSVD m n) (i : Fin m) (a : Fin n) : ℝ :=
  D.V a (Fin.castLE hm i)

theorem vCol_def {m n : ℕ} (hm : m ≤ n) (D : Matrix.FullSVD m n) (i : Fin m) (a : Fin n) :
    vCol hm D i a = D.V a (Fin.castLE hm i) := rfl

/-- The `j`-th kernel right singular vector `v_{m+j}` (column `m + j` of `D.V`). -/
def vNullCol {m n : ℕ} (D : Matrix.FullSVD m n) (j : Fin (n - m)) (a : Fin n) : ℝ :=
  D.V a ⟨m + j.1, by omega⟩

theorem vNullCol_def {m n : ℕ} (D : Matrix.FullSVD m n) (j : Fin (n - m)) (a : Fin n) :
    vNullCol D j a = D.V a ⟨m + j.1, by omega⟩ := rfl

/-- Eigenvector of `updateM A β` associated with the larger eigenvalue `eigPlus β (σ i)`. -/
noncomputable def eigvecPlus {m n : ℕ} (hm : m ≤ n) (β : ℝ) (D : Matrix.FullSVD m n)
    (i : Fin m) : Fin n ⊕ Fin m → ℝ :=
  Sum.elim (vCol hm D i) ((-svdSigma hm D i / eigPlus β (svdSigma hm D i)) • fun b ↦ D.U b i)

theorem eigvecPlus_def {m n : ℕ} (hm : m ≤ n) (β : ℝ) (D : Matrix.FullSVD m n) (i : Fin m) :
    eigvecPlus hm β D i = Sum.elim (vCol hm D i)
      ((-svdSigma hm D i / eigPlus β (svdSigma hm D i)) • fun b ↦ D.U b i) := rfl

/-- Eigenvector of `updateM A β` associated with the smaller eigenvalue `eigMinus β (σ i)`. -/
noncomputable def eigvecMinus {m n : ℕ} (hm : m ≤ n) (β : ℝ) (D : Matrix.FullSVD m n)
    (i : Fin m) : Fin n ⊕ Fin m → ℝ :=
  Sum.elim (vCol hm D i) ((-svdSigma hm D i / eigMinus β (svdSigma hm D i)) • fun b ↦ D.U b i)

theorem eigvecMinus_def {m n : ℕ} (hm : m ≤ n) (β : ℝ) (D : Matrix.FullSVD m n) (i : Fin m) :
    eigvecMinus hm β D i = Sum.elim (vCol hm D i)
      ((-svdSigma hm D i / eigMinus β (svdSigma hm D i)) • fun b ↦ D.U b i) := rfl

/-- Nullspace eigenvector `[v_{m+j}; 0]` of `updateM A β`. -/
def nullvec {m n : ℕ} (D : Matrix.FullSVD m n) (j : Fin (n - m)) : Fin n ⊕ Fin m → ℝ :=
  Sum.elim (vNullCol D j) 0

theorem nullvec_def {m n : ℕ} (D : Matrix.FullSVD m n) (j : Fin (n - m)) :
    nullvec D j = Sum.elim (vNullCol D j) 0 := rfl

/-- Right singular vector action `A *ᵥ v_i = σ_i • u_i`. -/
theorem mulVec_vCol {m n : ℕ} (hm : m ≤ n) {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (i : Fin m) :
    A *ᵥ vCol hm D i = svdSigma hm D i • fun b ↦ D.U b i :=
  hD.toOrderedThinSVD.1.mulVec_col_V (Fin.castLE (le_min le_rfl hm) i)

/-- Left singular vector transpose action `Aᵀ *ᵥ u_i = σ_i • v_i`. -/
theorem transpose_mulVec_col_U {m n : ℕ} (hm : m ≤ n) {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (i : Fin m) :
    Aᵀ *ᵥ (fun b ↦ D.U b i) = svdSigma hm D i • vCol hm D i :=
  hD.toOrderedThinSVD.1.transpose_mulVec_col_U (Fin.castLE (le_min le_rfl hm) i)

/-- Gram eigenvector relation `(Aᵀ * A) *ᵥ v_i = σ_i² • v_i`. -/
theorem transpose_mul_self_mulVec_vCol {m n : ℕ} (hm : m ≤ n) {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (i : Fin m) :
    (Aᵀ * A) *ᵥ vCol hm D i = svdSigma hm D i ^ 2 • vCol hm D i :=
  hD.toOrderedThinSVD.1.transpose_mul_self_mulVec_col_V (Fin.castLE (le_min le_rfl hm) i)

/-- Kernel right singular vector action `A *ᵥ v_{m+j} = 0`. -/
theorem mulVec_vNullCol {m n : ℕ} (hm : m ≤ n) {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (j : Fin (n - m)) :
    A *ᵥ vNullCol D j = 0 := by
  have hV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.2.1
  have hVmul : D.Vᵀ *ᵥ vNullCol D j = Pi.single ⟨m + j.1, by omega⟩ 1 := by
    ext k; simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.mulVec,
      dotProduct, vNullCol_def, Pi.single_apply, eq_comm] using
      congrFun (congrFun hV k) ⟨m + j.1, by omega⟩
  have hsig : D.sigmaMatrix *ᵥ Pi.single ⟨m + j.1, by omega⟩ (1 : ℝ) = 0 := by
    ext b; rw [Matrix.mulVec_single]
    simp [Matrix.FullSVD.sigmaMatrix_apply, show b.1 ≠ m + j.1 by omega]
  rw [hD.2.2.2.2, Matrix.FullSVD.eval_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVmul,
    hsig, Matrix.mulVec_zero]

/-- Characterization of `eigvecPlus` via `-(eigPlus β (σ i))⁻¹ • (A *ᵥ vCol hm D i)`. -/
theorem eigvecPlus_eq_mulVec {m n : ℕ} (hm : m ≤ n) (β : ℝ) {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (i : Fin m) :
    eigvecPlus hm β D i =
      Sum.elim (vCol hm D i) (-(eigPlus β (svdSigma hm D i))⁻¹ • (A *ᵥ vCol hm D i)) := by
  rw [eigvecPlus_def, mulVec_vCol hm hD i, smul_smul, neg_div, div_eq_mul_inv, mul_comm, ← neg_mul]

/-- Characterization of `eigvecMinus` via `-(eigMinus β (σ i))⁻¹ • (A *ᵥ vCol hm D i)`. -/
theorem eigvecMinus_eq_mulVec {m n : ℕ} (hm : m ≤ n) (β : ℝ) {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (i : Fin m) :
    eigvecMinus hm β D i =
      Sum.elim (vCol hm D i) (-(eigMinus β (svdSigma hm D i))⁻¹ • (A *ᵥ vCol hm D i)) := by
  rw [eigvecMinus_def, mulVec_vCol hm hD i, smul_smul, neg_div, div_eq_mul_inv, mul_comm, ← neg_mul]

private lemma eigPlus_quad_eq {β σ : ℝ} (hσ : 0 < σ) (hβ : 2 / σ ≤ β) :
    β * σ ^ 2 - (eigPlus β σ)⁻¹ * σ ^ 2 = eigPlus β σ := by
  have hpos := eigPlus_pos_of_le hσ hβ; have hsum := eigPlus_add_eigMinus β σ
  have hprod := eigPlus_mul_eigMinus_of_le hσ hβ; field_simp [hpos.ne']; nlinarith

private lemma eigMinus_quad_eq {β σ : ℝ} (hσ : 0 < σ) (hβ : 2 / σ ≤ β) :
    β * σ ^ 2 - (eigMinus β σ)⁻¹ * σ ^ 2 = eigMinus β σ := by
  have hpos := eigMinus_pos_of_le hσ hβ; have hsum := eigPlus_add_eigMinus β σ
  have hprod := eigPlus_mul_eigMinus_of_le hσ hβ; field_simp [hpos.ne']; nlinarith

private lemma updateM_mulVec_eigvec_of_quad {m n : ℕ} (hm : m ≤ n) {β lam : ℝ}
    {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (i : Fin m)
    (hlam : 0 < lam) (hquad : β * svdSigma hm D i ^ 2 - lam⁻¹ * svdSigma hm D i ^ 2 = lam) :
    updateM A β *ᵥ Sum.elim (vCol hm D i) ((-svdSigma hm D i / lam) • fun b ↦ D.U b i) =
      lam • Sum.elim (vCol hm D i) ((-svdSigma hm D i / lam) • fun b ↦ D.U b i) := by
  have hvec : Sum.elim (vCol hm D i) ((-svdSigma hm D i / lam) • fun b ↦ D.U b i) =
      Sum.elim (vCol hm D i) (-lam⁻¹ • (A *ᵥ vCol hm D i)) := by
    rw [mulVec_vCol hm hD i, smul_smul, neg_div, div_eq_mul_inv, mul_comm, ← neg_mul]
  have hAT : Aᵀ *ᵥ (-lam⁻¹ • (A *ᵥ vCol hm D i)) =
      (-lam⁻¹ * svdSigma hm D i ^ 2) • vCol hm D i := by
    rw [Matrix.mulVec_smul, mulVec_vCol hm hD i, Matrix.mulVec_smul,
      transpose_mulVec_col_U hm hD i, smul_smul, smul_smul, sq, mul_assoc]
  rw [hvec, updateM_def, Matrix.fromBlocks_mulVec]
  have h1 : (Sum.elim (vCol hm D i) (-lam⁻¹ • (A *ᵥ vCol hm D i))) ∘ Sum.inl = vCol hm D i := rfl
  have h2 : (Sum.elim (vCol hm D i) (-lam⁻¹ • (A *ᵥ vCol hm D i))) ∘ Sum.inr =
      -lam⁻¹ • (A *ᵥ vCol hm D i) := rfl
  rw [h1, h2, Matrix.smul_mulVec, transpose_mul_self_mulVec_vCol hm hD i, hAT, Matrix.neg_mulVec,
    Matrix.zero_mulVec, add_zero, mulVec_vCol hm hD i, smul_smul, smul_smul]
  ext (a | b)
  · simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← add_mul, neg_mul, ← sub_eq_add_neg, hquad]
  · simp only [Sum.elim_inr, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hlam.ne']

/-- Eigenvalue equation `M *ᵥ x_{i,1} = λ_{i,1} • x_{i,1}`. -/
theorem updateM_mulVec_eigvecPlus {m n : ℕ} (hm : m ≤ n) {β : ℝ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) {i : Fin m}
    (hσ : 0 < svdSigma hm D i) (hβ : 2 / svdSigma hm D i ≤ β) :
    updateM A β *ᵥ eigvecPlus hm β D i =
      eigPlus β (svdSigma hm D i) • eigvecPlus hm β D i :=
  updateM_mulVec_eigvec_of_quad hm hD i (eigPlus_pos_of_le hσ hβ) (eigPlus_quad_eq hσ hβ)

/-- Eigenvalue equation `M *ᵥ x_{i,2} = λ_{i,2} • x_{i,2}`. -/
theorem updateM_mulVec_eigvecMinus {m n : ℕ} (hm : m ≤ n) {β : ℝ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) {i : Fin m}
    (hσ : 0 < svdSigma hm D i) (hβ : 2 / svdSigma hm D i ≤ β) :
    updateM A β *ᵥ eigvecMinus hm β D i =
      eigMinus β (svdSigma hm D i) • eigvecMinus hm β D i :=
  updateM_mulVec_eigvec_of_quad hm hD i (eigMinus_pos_of_le hσ hβ) (eigMinus_quad_eq hσ hβ)

/-- Nullspace equation `M *ᵥ x_{2m+j} = 0`. -/
theorem updateM_mulVec_nullvec {m n : ℕ} (hm : m ≤ n) (β : ℝ) {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (j : Fin (n - m)) :
    updateM A β *ᵥ nullvec D j = 0 := by
  rw [nullvec_def, updateM_def, Matrix.fromBlocks_mulVec]
  have hcomp : (fun x ↦ Sum.elim (vNullCol D j) (0 : Fin m → ℝ) (Sum.inr x)) = 0 := rfl
  ext (a | b)
  · simp only [Function.comp_def, Sum.elim_inl, hcomp, Matrix.mulVec_zero, add_zero,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, mulVec_vNullCol hm hD j, smul_zero,
      Pi.zero_apply]
  · simp [Function.comp_def, Matrix.neg_mulVec, mulVec_vNullCol hm hD j]

/-- `2 × 2`-plus-identity change-of-basis factor mapping `svdBlockQ` columns to eigenvectors. -/
noncomputable def eigBlockC {m n : ℕ} (hm : m ≤ n) (β : ℝ) (D : Matrix.FullSVD m n) :
    Matrix ((Fin m × Fin 2) ⊕ Fin (n - m)) ((Fin m × Fin 2) ⊕ Fin (n - m)) ℝ :=
  Matrix.fromBlocks
    (blockDiag2x2 fun i ↦ !![1, 1; -svdSigma hm D i / eigPlus β (svdSigma hm D i),
      -svdSigma hm D i / eigMinus β (svdSigma hm D i)])
    0 0 1

/-- Explicit inverse of `eigBlockC`. -/
noncomputable def eigBlockCInv {m n : ℕ} (hm : m ≤ n) (β : ℝ) (D : Matrix.FullSVD m n) :
    Matrix ((Fin m × Fin 2) ⊕ Fin (n - m)) ((Fin m × Fin 2) ⊕ Fin (n - m)) ℝ :=
  Matrix.fromBlocks
    (blockDiag2x2 fun i ↦
      (1 / (eigPlus β (svdSigma hm D i) - eigMinus β (svdSigma hm D i))) •
        !![eigPlus β (svdSigma hm D i), svdSigma hm D i;
          -eigMinus β (svdSigma hm D i), -svdSigma hm D i])
    0 0 1

/-- Eigenvector matrix `X = [x_{1,1}, x_{1,2}, …, x_{m,1}, x_{m,2}, x_{2m+1}, …, x_{n+m}]`. -/
noncomputable def eigMatrix {m n : ℕ} (hm : m ≤ n) (β : ℝ) (D : Matrix.FullSVD m n) :
    Matrix (Fin n ⊕ Fin m) ((Fin m × Fin 2) ⊕ Fin (n - m)) ℝ :=
  svdBlockQ hm D * eigBlockC hm β D

theorem eigMatrix_def {m n : ℕ} (hm : m ≤ n) (β : ℝ) (D : Matrix.FullSVD m n) :
    eigMatrix hm β D = svdBlockQ hm D * eigBlockC hm β D := rfl

/-- Explicit inverse `X⁻¹ = eigBlockCInv * Qᵀ` of `eigMatrix`. -/
noncomputable def eigMatrixInv {m n : ℕ} (hm : m ≤ n) (β : ℝ) (D : Matrix.FullSVD m n) :
    Matrix ((Fin m × Fin 2) ⊕ Fin (n - m)) (Fin n ⊕ Fin m) ℝ :=
  eigBlockCInv hm β D * (svdBlockQ hm D)ᵀ

theorem eigMatrixInv_def {m n : ℕ} (hm : m ≤ n) (β : ℝ) (D : Matrix.FullSVD m n) :
    eigMatrixInv hm β D = eigBlockCInv hm β D * (svdBlockQ hm D)ᵀ := rfl

/-- Diagonal eigenvalue matrix `diag(λ_{1,1}, λ_{1,2}, …, λ_{m,1}, λ_{m,2}, 0, …, 0)`. -/
noncomputable def diagLambda {m n : ℕ} (hm : m ≤ n) (β : ℝ) (D : Matrix.FullSVD m n) :
    Matrix ((Fin m × Fin 2) ⊕ Fin (n - m)) ((Fin m × Fin 2) ⊕ Fin (n - m)) ℝ :=
  Matrix.fromBlocks
    (blockDiag2x2 fun i ↦ !![eigPlus β (svdSigma hm D i), 0; 0, eigMinus β (svdSigma hm D i)])
    0 0 0

theorem diagLambda_def {m n : ℕ} (hm : m ≤ n) (β : ℝ) (D : Matrix.FullSVD m n) :
    diagLambda hm β D =
      Matrix.fromBlocks
        (blockDiag2x2 fun i ↦
          !![eigPlus β (svdSigma hm D i), 0; 0, eigMinus β (svdSigma hm D i)])
        0 0 0 := rfl

private lemma fin_two_cases (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

private lemma eigMatrix_col_inl_aux {m n : ℕ} (hm : m ≤ n) (β : ℝ) (D : Matrix.FullSVD m n)
    (i : Fin m) (a₀ : Fin 2) :
    (eigMatrix hm β D).col (Sum.inl (i, a₀)) =
      Sum.elim (vCol hm D i)
        ((-svdSigma hm D i /
          if a₀ = 0 then eigPlus β (svdSigma hm D i) else eigMinus β (svdSigma hm D i)) •
          fun b ↦ D.U b i) := by
  ext (a | b)
  · simp only [Matrix.col_apply, eigMatrix_def, eigBlockC, Matrix.mul_apply,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
      blockDiag2x2_apply, Sum.elim_inl, vCol_def]
    rw [Finset.sum_eq_single i]
    · rcases fin_two_cases a₀ with rfl | rfl <;> simp [Fin.sum_univ_two]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [Matrix.col_apply, eigMatrix_def, eigBlockC, Matrix.mul_apply,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
      blockDiag2x2_apply, Sum.elim_inr]
    rw [Finset.sum_eq_single i]
    · rcases fin_two_cases a₀ with rfl | rfl <;> simp [Fin.sum_univ_two, mul_comm]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem eigMatrix_col_inl_zero {m n : ℕ} (hm : m ≤ n) (β : ℝ) (D : Matrix.FullSVD m n)
    (i : Fin m) : (eigMatrix hm β D).col (Sum.inl (i, 0)) = eigvecPlus hm β D i :=
  eigMatrix_col_inl_aux hm β D i 0

theorem eigMatrix_col_inl_one {m n : ℕ} (hm : m ≤ n) (β : ℝ) (D : Matrix.FullSVD m n)
    (i : Fin m) : (eigMatrix hm β D).col (Sum.inl (i, 1)) = eigvecMinus hm β D i :=
  eigMatrix_col_inl_aux hm β D i 1

theorem eigMatrix_col_inr {m n : ℕ} (hm : m ≤ n) (β : ℝ) (D : Matrix.FullSVD m n)
    (j : Fin (n - m)) : (eigMatrix hm β D).col (Sum.inr j) = nullvec D j := by
  ext (a | b)
  · simp [Matrix.col_apply, eigMatrix_def, eigBlockC, Matrix.mul_apply, Matrix.one_apply,
      nullvec_def, vNullCol_def]
  · simp [Matrix.col_apply, eigMatrix_def, eigBlockC, Matrix.mul_apply, nullvec_def]

private lemma eigBlock_2x2_mul_inv {β σ : ℝ} (hσ : 0 < σ) (hβ : 2 / σ < β) :
    !![1, 1; -σ / eigPlus β σ, -σ / eigMinus β σ] *
      ((1 / (eigPlus β σ - eigMinus β σ)) •
        !![eigPlus β σ, σ; -eigMinus β σ, -σ]) = 1 := by
  have hp := eigPlus_pos hσ hβ; have hm := eigMinus_pos hσ hβ
  have hdiff : eigPlus β σ - eigMinus β σ ≠ 0 := (sub_pos.mpr (eigMinus_lt_eigPlus hσ hβ)).ne'
  have hprod := eigPlus_mul_eigMinus hσ hβ
  rw [Matrix.mul_smul]; ext a b
  rcases fin_two_cases a with rfl | rfl <;> rcases fin_two_cases b with rfl | rfl <;>
    simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq, smul_eq_mul,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
  · field_simp [hdiff]; ring
  · ring
  · field_simp [hdiff, hp.ne', hm.ne']; ring
  · field_simp [hdiff, hp.ne', hm.ne']; nlinarith [hprod]

private lemma eigBlockC_mul_eigBlockCInv {m n : ℕ} (hm : m ≤ n) {β μ : ℝ}
    (D : Matrix.FullSVD m n) (hμ : 0 < μ) (hσ : ∀ i : Fin m, μ ≤ svdSigma hm D i)
    (hβ : 2 / μ < β) : eigBlockC hm β D * eigBlockCInv hm β D = 1 := by
  rw [eigBlockC, eigBlockCInv, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add, Matrix.mul_one,
    ← blockDiag2x2_mul]
  rw [show (fun i : Fin m ↦
      !![1, 1; -svdSigma hm D i / eigPlus β (svdSigma hm D i),
          -svdSigma hm D i / eigMinus β (svdSigma hm D i)] *
        ((1 / (eigPlus β (svdSigma hm D i) - eigMinus β (svdSigma hm D i))) •
          !![eigPlus β (svdSigma hm D i), svdSigma hm D i;
            -eigMinus β (svdSigma hm D i), -svdSigma hm D i])) = fun _ ↦ 1 from
      funext fun i ↦ eigBlock_2x2_mul_inv (lt_of_lt_of_le hμ (hσ i))
        (lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_two hμ (hσ i)) hβ)]
  simp [Matrix.fromBlocks_one]

private lemma eigBlockCInv_mul_eigBlockC {m n : ℕ} (hm : m ≤ n) {β μ : ℝ}
    (D : Matrix.FullSVD m n) (hμ : 0 < μ) (hσ : ∀ i : Fin m, μ ≤ svdSigma hm D i)
    (hβ : 2 / μ < β) : eigBlockCInv hm β D * eigBlockC hm β D = 1 := by
  rw [mul_eq_one_comm]; exact eigBlockC_mul_eigBlockCInv hm D hμ hσ hβ

/-- Right inverse identity `X * X⁻¹ = 1` under `0 < μ ≤ σ_i` and `2 / μ < β`. -/
theorem eigMatrix_mul_eigMatrixInv {m n : ℕ} (hm : m ≤ n) {β μ : ℝ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (hμ : 0 < μ)
    (hσ : ∀ i : Fin m, μ ≤ svdSigma hm D i) (hβ : 2 / μ < β) :
    eigMatrix hm β D * eigMatrixInv hm β D = 1 := by
  rw [eigMatrix_def, eigMatrixInv_def, Matrix.mul_assoc,
    ← Matrix.mul_assoc (eigBlockC hm β D), eigBlockC_mul_eigBlockCInv hm D hμ hσ hβ,
    Matrix.one_mul, svdBlockQ_mul_transpose hm hD]

/-- Left inverse identity `X⁻¹ * X = 1` under `0 < μ ≤ σ_i` and `2 / μ < β`. -/
theorem eigMatrixInv_mul_eigMatrix {m n : ℕ} (hm : m ≤ n) {β μ : ℝ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (hμ : 0 < μ)
    (hσ : ∀ i : Fin m, μ ≤ svdSigma hm D i) (hβ : 2 / μ < β) :
    eigMatrixInv hm β D * eigMatrix hm β D = 1 := by
  rw [eigMatrix_def, eigMatrixInv_def, Matrix.mul_assoc,
    ← Matrix.mul_assoc (svdBlockQ hm D)ᵀ, svdBlockQ_transpose_mul_self hm hD,
    Matrix.one_mul, eigBlockCInv_mul_eigBlockC hm D hμ hσ hβ]

/-- Bijectivity of `mulVec` for `eigMatrix hm β D` under `0 < μ ≤ σ_i` and `2 / μ < β`. -/
theorem eigMatrix_mulVec_bijective {m n : ℕ} (hm : m ≤ n) {β μ : ℝ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (hμ : 0 < μ)
    (hσ : ∀ i : Fin m, μ ≤ svdSigma hm D i) (hβ : 2 / μ < β) :
    Function.Bijective (eigMatrix hm β D).mulVec := by
  have h1 := eigMatrix_mul_eigMatrixInv hm hD hμ hσ hβ
  have h2 := eigMatrixInv_mul_eigMatrix hm hD hμ hσ hβ
  refine ⟨fun u v h ↦ ?_, fun w ↦ ⟨eigMatrixInv hm β D *ᵥ w, ?_⟩⟩
  · simpa [Matrix.mulVec_mulVec, h2] using congrArg ((eigMatrixInv hm β D).mulVec) h
  · rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]

/-- Canonical index equivalence between `(Fin m × Fin 2) ⊕ Fin (n - m)` and `Fin n ⊕ Fin m`
for `m ≤ n`. -/
def eigIndexEquiv {m n : ℕ} (hm : m ≤ n) :
    ((Fin m × Fin 2) ⊕ Fin (n - m)) ≃ (Fin n ⊕ Fin m) where
  toFun
    | Sum.inl (i, ⟨0, _⟩) => Sum.inl (Fin.castLE hm i)
    | Sum.inl (i, ⟨1, _⟩) => Sum.inr i
    | Sum.inr j => Sum.inl ⟨m + j.1, by omega⟩
  invFun
    | Sum.inl a =>
        if ha : a.1 < m then Sum.inl (⟨a.1, ha⟩, 0)
        else Sum.inr ⟨a.1 - m, by omega⟩
    | Sum.inr b => Sum.inl (b, 1)
  left_inv x := by
    rcases x with ⟨i, a⟩ | j
    · rcases fin_two_cases a with rfl | rfl <;> simp [Fin.eta]
    · simp
  right_inv y := by
    rcases y with a | b
    · by_cases ha : a.1 < m <;> simp [ha, Fin.ext_iff]; omega
    · simp

/-- Invertibility (`IsUnit`) of the square-reindexed eigenvector matrix under `0 < μ ≤ σ_i` and
`2 / μ < β`. -/
theorem isUnit_eigMatrix {m n : ℕ} (hm : m ≤ n) {β μ : ℝ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (hμ : 0 < μ)
    (hσ : ∀ i : Fin m, μ ≤ svdSigma hm D i) (hβ : 2 / μ < β) :
    IsUnit ((eigMatrix hm β D).submatrix id (eigIndexEquiv hm).symm) := by
  let e := eigIndexEquiv hm
  let X := (eigMatrix hm β D).submatrix id e.symm
  let Y := (eigMatrixInv hm β D).submatrix e.symm id
  have hXY : X * Y = 1 := by
    have h1 := eigMatrix_mul_eigMatrixInv hm hD hμ hσ hβ
    ext r₁ r₂
    simpa only [X, Y, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply] using
      (Equiv.sum_comp e.symm (fun c ↦
        eigMatrix hm β D r₁ c * eigMatrixInv hm β D c r₂)).trans (congrFun (congrFun h1 r₁) r₂)
  have hYX : Y * X = 1 := by
    have h2 := eigMatrixInv_mul_eigMatrix hm hD hμ hσ hβ
    ext r₁ r₂
    simpa [X, Y, Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.one_apply,
      e.symm.apply_eq_iff_eq] using congrFun (congrFun h2 (e.symm r₁)) (e.symm r₂)
  exact ⟨⟨X, Y, hXY, hYX⟩, rfl⟩

private lemma blockB_mul_eigBlock_2x2 {β σ : ℝ} (hσ : 0 < σ) (hβ : 2 / σ < β) :
    blockB β σ * !![1, 1; -σ / eigPlus β σ, -σ / eigMinus β σ] =
      !![1, 1; -σ / eigPlus β σ, -σ / eigMinus β σ] * !![eigPlus β σ, 0; 0, eigMinus β σ] := by
  have hp := eigPlus_pos hσ hβ; have hm := eigMinus_pos hσ hβ
  have hsum := eigPlus_add_eigMinus β σ; have hprod := eigPlus_mul_eigMinus hσ hβ
  ext a b
  rcases fin_two_cases a with rfl | rfl <;> rcases fin_two_cases b with rfl | rfl <;>
    simp only [blockB_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · field_simp [hp.ne']; nlinarith [hsum, hprod]
  · field_simp [hm.ne']; nlinarith [hsum, hprod]
  · field_simp [hp.ne']; ring
  · field_simp [hm.ne']; ring

/-- Exact similarity diagonalization `X⁻¹ * M * X = diag(λ_{i,1}, λ_{i,2}, 0)` of `updateM A β`. -/
theorem eigMatrixInv_mul_updateM_mul_eigMatrix {m n : ℕ} (hm : m ≤ n) {β μ : ℝ}
    {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (hμ : 0 < μ)
    (hσ : ∀ i : Fin m, μ ≤ svdSigma hm D i) (hβ : 2 / μ < β) :
    eigMatrixInv hm β D * updateM A β * eigMatrix hm β D = diagLambda hm β D := by
  have hQtQ := svdBlockQ_transpose_mul_self hm hD
  have hC := eigBlockCInv_mul_eigBlockC hm D hμ hσ hβ
  have hBdiag : blockLambda β m n hm D.s * eigBlockC hm β D =
      eigBlockC hm β D * diagLambda hm β D := by
    rw [blockLambda_def, eigBlockC, diagLambda_def, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_one, ← blockDiag2x2_mul]
    congr 1; congr 1; funext i
    exact blockB_mul_eigBlock_2x2 (lt_of_lt_of_le hμ (hσ i))
      (lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_two hμ (hσ i)) hβ)
  rw [eigMatrixInv_def, eigMatrix_def, updateM_eq_svdBlockQ_mul hm β hD]
  calc eigBlockCInv hm β D * (svdBlockQ hm D)ᵀ *
        (svdBlockQ hm D * blockLambda β m n hm D.s * (svdBlockQ hm D)ᵀ) *
        (svdBlockQ hm D * eigBlockC hm β D)
      = eigBlockCInv hm β D * ((svdBlockQ hm D)ᵀ * svdBlockQ hm D) * blockLambda β m n hm D.s *
          ((svdBlockQ hm D)ᵀ * svdBlockQ hm D) * eigBlockC hm β D := by simp only [Matrix.mul_assoc]
    _ = (eigBlockCInv hm β D * eigBlockC hm β D) * diagLambda hm β D := by
        rw [hQtQ, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc, hBdiag, ← Matrix.mul_assoc]
    _ = diagLambda hm β D := by rw [hC, Matrix.one_mul]

/-- Spectral decomposition of `updateM A β` for `m ≤ n`, `0 < μ ≤ σ_i`, and `2 / μ < β`:
eigenpairs, explicit inverse of the eigenvector matrix, and exact diagonalization. -/
theorem lemma_M {m n : ℕ} (hm : m ≤ n) {β μ : ℝ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (hμ : 0 < μ)
    (hσ : ∀ i : Fin m, μ ≤ svdSigma hm D i) (hβ : 2 / μ < β) :
    (∀ i : Fin m,
      updateM A β *ᵥ eigvecPlus hm β D i = eigPlus β (svdSigma hm D i) • eigvecPlus hm β D i ∧
      updateM A β *ᵥ eigvecMinus hm β D i =
        eigMinus β (svdSigma hm D i) • eigvecMinus hm β D i) ∧
    (∀ j : Fin (n - m), updateM A β *ᵥ nullvec D j = 0) ∧
    eigMatrix hm β D * eigMatrixInv hm β D = 1 ∧
    eigMatrixInv hm β D * eigMatrix hm β D = 1 ∧
    eigMatrixInv hm β D * updateM A β * eigMatrix hm β D = diagLambda hm β D :=
  ⟨fun i ↦ ⟨updateM_mulVec_eigvecPlus hm hD (lt_of_lt_of_le hμ (hσ i))
      (lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_two hμ (hσ i)) hβ).le,
    updateM_mulVec_eigvecMinus hm hD (lt_of_lt_of_le hμ (hσ i))
      (lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_two hμ (hσ i)) hβ).le⟩,
    fun j ↦ updateM_mulVec_nullvec hm β hD j, eigMatrix_mul_eigMatrixInv hm hD hμ hσ hβ,
    eigMatrixInv_mul_eigMatrix hm hD hμ hσ hβ,
    eigMatrixInv_mul_updateM_mul_eigMatrix hm hD hμ hσ hβ⟩

/-- Equality-constrained KKT solution set `Z^* = {(x, y) | A x = b ∧ c + Aᵀ y = 0}` embedded in
`Fin n ⊕ Fin m → ℝ`. -/
def eqKKTSet {m n : ℕ} (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Set (Fin n ⊕ Fin m → ℝ) := {w | IsEqKKTSol c A b (w ∘ Sum.inl) (w ∘ Sum.inr)}

theorem eqKKTSet_def {m n : ℕ} (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    eqKKTSet c A b = {w | IsEqKKTSol c A b (w ∘ Sum.inl) (w ∘ Sum.inr)} := rfl

@[simp, grind =]
theorem sum_elim_mem_eqKKTSet_iff {m n : ℕ} {c : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {x : Fin n → ℝ} {y : Fin m → ℝ} :
    Sum.elim x y ∈ eqKKTSet c A b ↔ IsEqKKTSol c A b x y := Iff.rfl

/-- `updateM A β *ᵥ (Sum.elim dx dy) = 0 ↔ A *ᵥ dx = 0 ∧ Aᵀ *ᵥ dy = 0`. -/
theorem updateM_mulVec_eq_zero_iff_blocks {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (β : ℝ)
    (dx : Fin n → ℝ) (dy : Fin m → ℝ) :
    updateM A β *ᵥ Sum.elim dx dy = 0 ↔ A *ᵥ dx = 0 ∧ Aᵀ *ᵥ dy = 0 := by
  constructor
  · intro h
    have h1 := congrArg (· ∘ Sum.inl) h; have h2 := congrArg (· ∘ Sum.inr) h
    simp only [updateM_def, Matrix.fromBlocks_mulVec, Function.comp_def, Sum.elim_inl,
      Sum.elim_inr, Matrix.zero_mulVec, add_zero, Matrix.neg_mulVec, Matrix.smul_mulVec] at h1 h2
    have hAx : A *ᵥ dx = 0 := neg_eq_zero.mp h2
    rw [← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_zero, smul_zero, zero_add] at h1
    exact ⟨hAx, h1⟩
  · rintro ⟨hAx, hATy⟩
    rw [updateM_def, Matrix.fromBlocks_mulVec]
    ext (a | b) <;> simp [Function.comp_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.neg_mulVec, hAx, hATy]

/-- Given a base equality KKT solution `z₀`, another point `w` is an equality KKT solution iff
`w - z₀ ∈ ker(updateM A β)`. -/
theorem isEqKKTSol_iff_sub_mem_null {m n : ℕ} {c : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} (β : ℝ) {z₀ : (Fin n → ℝ) × (Fin m → ℝ)}
    (hkkt₀ : IsEqKKTSol c A b z₀.1 z₀.2) (w : (Fin n → ℝ) × (Fin m → ℝ)) :
    IsEqKKTSol c A b w.1 w.2 ↔
      updateM A β *ᵥ (Sum.elim w.1 w.2 - Sum.elim z₀.1 z₀.2) = 0 := by
  rw [show Sum.elim w.1 w.2 - Sum.elim z₀.1 z₀.2 = Sum.elim (w.1 - z₀.1) (w.2 - z₀.2) by
    ext (a | b) <;> simp]
  rw [updateM_mulVec_eq_zero_iff_blocks, isEqKKTSol_iff, Matrix.mulVec_sub, Matrix.mulVec_sub,
    hkkt₀.1, sub_eq_zero]
  constructor
  · rintro ⟨hw1, hw2⟩
    exact ⟨hw1, by rw [eq_neg_of_add_eq_zero_right hw2, eq_neg_of_add_eq_zero_right hkkt₀.2,
      sub_self]⟩
  · rintro ⟨hw1, hw2⟩; exact ⟨hw1, by rw [sub_eq_zero.mp hw2, hkkt₀.2]⟩

private lemma blockB_mulVec_eq_zero_iff {β σ : ℝ} (hσ : σ ≠ 0) (u : Fin 2 → ℝ) :
    blockB β σ *ᵥ u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1
    simp only [blockB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero,
      Pi.zero_apply] at h0 h1
    have hu0 : u 0 = 0 :=
      (mul_eq_zero.mp (neg_eq_zero.mp (by simpa [neg_mul] using h1))).resolve_left hσ
    rw [hu0, mul_zero, zero_add] at h0
    have hu1 : u 1 = 0 := (mul_eq_zero.mp h0).resolve_left hσ
    ext a; rcases fin_two_cases a with rfl | rfl <;> assumption
  · intro h; simp [h]

/-- Nullspace characterization of `updateM A β` when all `m` singular values are positive:
`M *ᵥ v = 0` iff `v` has zero projection onto the `Fin m × Fin 2` block of `svdBlockQ hm D`,
equivalently iff `v` is orthogonal to every `Fin m × Fin 2` column of `svdBlockQ hm D`. -/
theorem updateM_mulVec_eq_zero_iff {m n : ℕ} (hm : m ≤ n) (β : ℝ) {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A)
    (hσ : ∀ i : Fin m, 0 < svdSigma hm D i) (v : Fin n ⊕ Fin m → ℝ) :
    updateM A β *ᵥ v = 0 ↔
      ∀ p : Fin m × Fin 2, ((svdBlockQ hm D)ᵀ *ᵥ v) (Sum.inl p) = 0 := by
  have hQQt := svdBlockQ_mul_transpose hm hD
  have hQtQ := svdBlockQ_transpose_mul_self hm hD
  set w := (svdBlockQ hm D)ᵀ *ᵥ v
  have hv_eq : v = svdBlockQ hm D *ᵥ w := by
    rw [show w = (svdBlockQ hm D)ᵀ *ᵥ v from rfl, Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec]
  have hact : updateM A β *ᵥ v = svdBlockQ hm D *ᵥ (blockLambda β m n hm D.s *ᵥ w) := by
    rw [updateM_eq_svdBlockQ_mul hm β hD, Matrix.mul_assoc, ← Matrix.mulVec_mulVec v,
      ← Matrix.mulVec_mulVec v]
  have hinj : svdBlockQ hm D *ᵥ (blockLambda β m n hm D.s *ᵥ w) = 0 ↔
      blockLambda β m n hm D.s *ᵥ w = 0 := by
    constructor
    · intro h
      have h' := congrArg ((svdBlockQ hm D)ᵀ *ᵥ ·) h
      rwa [Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec, Matrix.mulVec_zero] at h'
    · intro h; rw [h, Matrix.mulVec_zero]
  rw [hact, hinj, blockLambda_def, Matrix.fromBlocks_mulVec]
  constructor
  · intro h p
    have hblk : blockB β (svdSigma hm D p.1) *ᵥ (fun a ↦ w (Sum.inl (p.1, a))) = 0 := by
      ext a
      have ha := congrFun h (Sum.inl (p.1, a))
      simp only [Function.comp_def, Matrix.zero_mulVec, add_zero, Sum.elim_inl, Pi.zero_apply,
        Matrix.mulVec, dotProduct, blockDiag2x2_apply, Fintype.sum_prod_type] at ha
      rw [Finset.sum_eq_single p.1] at ha
      · simpa [Matrix.mulVec, dotProduct, svdSigma] using ha
      · intro k _ hk; simp [Ne.symm hk]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    exact congrFun ((blockB_mulVec_eq_zero_iff (hσ p.1).ne' _).mp hblk) p.2
  · intro hw
    ext (⟨i, a⟩ | j)
    · simp only [Function.comp_def, Matrix.zero_mulVec, add_zero, Sum.elim_inl, Matrix.mulVec,
        dotProduct, blockDiag2x2_apply, hw, mul_zero, Finset.sum_const_zero, Pi.zero_apply]
    · simp

/-- Column-orthogonality form of `updateM_mulVec_eq_zero_iff`. -/
theorem updateM_mulVec_eq_zero_iff_dotProduct {m n : ℕ} (hm : m ≤ n) (β : ℝ)
    {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A)
    (hσ : ∀ i : Fin m, 0 < svdSigma hm D i) (v : Fin n ⊕ Fin m → ℝ) :
    updateM A β *ᵥ v = 0 ↔
      ∀ p : Fin m × Fin 2, (svdBlockQ hm D).col (Sum.inl p) ⬝ᵥ v = 0 := by
  rw [updateM_mulVec_eq_zero_iff hm β hD hσ v]
  exact forall_congr' fun p ↦ by simp [Matrix.mulVec, dotProduct, Matrix.col_apply]

/-- Nullspace span form: `M *ᵥ v = 0` iff `v = ∑ j, c_j • nullvec D j`. -/
theorem updateM_mulVec_eq_zero_iff_sum_nullvec {m n : ℕ} (hm : m ≤ n) (β : ℝ)
    {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A)
    (hσ : ∀ i : Fin m, 0 < svdSigma hm D i) (v : Fin n ⊕ Fin m → ℝ) :
    updateM A β *ᵥ v = 0 ↔
      v = ∑ j : Fin (n - m), ((svdBlockQ hm D)ᵀ *ᵥ v) (Sum.inr j) • nullvec D j := by
  have hQQt := svdBlockQ_mul_transpose hm hD
  have hQtQ := svdBlockQ_transpose_mul_self hm hD
  have hcol_inr : ∀ j : Fin (n - m), (svdBlockQ hm D).col (Sum.inr j) = nullvec D j := fun j ↦ by
    ext (a | b) <;> simp [Matrix.col_apply, nullvec_def, vNullCol_def]
  constructor
  · intro h
    have hw := (updateM_mulVec_eq_zero_iff hm β hD hσ v).mp h
    set w := (svdBlockQ hm D)ᵀ *ᵥ v
    conv_lhs => rw [show v = svdBlockQ hm D *ᵥ w by
      rw [show w = (svdBlockQ hm D)ᵀ *ᵥ v from rfl, Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec]]
    ext r
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    simp only [show ∀ p, w (Sum.inl p) = 0 from hw, mul_zero, Finset.sum_const_zero, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← hcol_inr j, Matrix.col_apply, mul_comm]
  · intro hv
    rw [updateM_mulVec_eq_zero_iff hm β hD hσ v]; intro p
    rw [hv, Matrix.mulVec_sum]
    simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h0 : ((svdBlockQ hm D)ᵀ *ᵥ nullvec D j) (Sum.inl p) = 0 := by
      rw [← hcol_inr j]
      simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.col_apply] using
        congrFun (congrFun hQtQ (Sum.inl p)) (Sum.inr j)
    rw [h0, mul_zero]

/-- Exact orthogonal projection of `z` onto the equality KKT solution set `Z^*` relative to a
base KKT solution `z₀`. -/
def kktClosestProj {m n : ℕ} (D : Matrix.FullSVD m n)
    (z₀ z : (Fin n → ℝ) × (Fin m → ℝ)) : (Fin n → ℝ) × (Fin m → ℝ) :=
  (z₀.1 + ∑ j : Fin (n - m), (vNullCol D j ⬝ᵥ (z.1 - z₀.1)) • vNullCol D j, z₀.2)

theorem kktClosestProj_def {m n : ℕ} (D : Matrix.FullSVD m n)
    (z₀ z : (Fin n → ℝ) × (Fin m → ℝ)) :
    kktClosestProj D z₀ z =
      (z₀.1 + ∑ j : Fin (n - m), (vNullCol D j ⬝ᵥ (z.1 - z₀.1)) • vNullCol D j, z₀.2) := rfl

/-- `kktClosestProj D z₀ z` lies in the equality KKT solution set. -/
theorem kktClosestProj_isEqKKTSol {m n : ℕ} (hm : m ≤ n) {c : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {D : Matrix.FullSVD m n}
    (hD : D.IsFullSVD A) {z₀ : (Fin n → ℝ) × (Fin m → ℝ)}
    (hkkt₀ : IsEqKKTSol c A b z₀.1 z₀.2) (z : (Fin n → ℝ) × (Fin m → ℝ)) :
    IsEqKKTSol c A b (kktClosestProj D z₀ z).1 (kktClosestProj D z₀ z).2 := by
  refine ⟨?_, hkkt₀.2⟩
  rw [kktClosestProj_def, Matrix.mulVec_add, hkkt₀.1, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, mulVec_vNullCol hm hD, smul_zero, Finset.sum_const_zero, add_zero]

private lemma kktClosestProj_sub_base {m n : ℕ} (hm : m ≤ n) (D : Matrix.FullSVD m n)
    (z₀ z : (Fin n → ℝ) × (Fin m → ℝ)) :
    let proj := kktClosestProj D z₀ z
    Sum.elim proj.1 proj.2 - Sum.elim z₀.1 z₀.2 =
      svdBlockQ hm D *ᵥ Sum.elim 0 (fun j : Fin (n - m) ↦
        ((svdBlockQ hm D)ᵀ *ᵥ (Sum.elim z.1 z.2 - Sum.elim z₀.1 z₀.2)) (Sum.inr j)) := by
  dsimp only
  ext (a | b)
  · simp only [Pi.sub_apply, Sum.elim_inl, kktClosestProj_def, Pi.add_apply, add_sub_cancel_left,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
      Sum.elim_inr]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcoeff : ((svdBlockQ hm D)ᵀ *ᵥ (Sum.elim z.1 z.2 - Sum.elim z₀.1 z₀.2)) (Sum.inr j) =
        vNullCol D j ⬝ᵥ (z.1 - z₀.1) := by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, vNullCol_def]
    rw [hcoeff, svdBlockQ_inl_inr, vNullCol_def, mul_comm]
  · simp [kktClosestProj_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- `z - kktClosestProj D z₀ z` is orthogonal to every `Fin (n - m)` kernel column of
`svdBlockQ hm D`. -/
theorem kktClosestProj_sub_orth_null {m n : ℕ} (hm : m ≤ n) {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A)
    (z₀ z : (Fin n → ℝ) × (Fin m → ℝ)) :
    let proj := kktClosestProj D z₀ z
    ∀ j : Fin (n - m),
      (svdBlockQ hm D).col (Sum.inr j) ⬝ᵥ (Sum.elim z.1 z.2 - Sum.elim proj.1 proj.2) = 0 := by
  dsimp only
  rw [← mem_ker_inr_svdBlockQ_iff]; intro j
  set proj := kktClosestProj D z₀ z
  have hsplit : Sum.elim z.1 z.2 - Sum.elim proj.1 proj.2 =
      (Sum.elim z.1 z.2 - Sum.elim z₀.1 z₀.2) - (Sum.elim proj.1 proj.2 - Sum.elim z₀.1 z₀.2) := by
    abel
  rw [hsplit, Matrix.mulVec_sub, kktClosestProj_sub_base hm D z₀ z, Matrix.mulVec_mulVec,
    svdBlockQ_transpose_mul_self hm hD, Matrix.one_mulVec, Pi.sub_apply, Sum.elim_inr, sub_self]

/-- `z - kktClosestProj D z₀ z` is orthogonal to `ker(updateM A β)` when `σ_i > 0`. -/
theorem kktClosestProj_sub_orth_ker {m n : ℕ} (hm : m ≤ n) (β : ℝ) {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A)
    (hσ : ∀ i : Fin m, 0 < svdSigma hm D i)
    (z₀ z : (Fin n → ℝ) × (Fin m → ℝ)) {v : Fin n ⊕ Fin m → ℝ}
    (hv : updateM A β *ᵥ v = 0) :
    let proj := kktClosestProj D z₀ z
    v ⬝ᵥ (Sum.elim z.1 z.2 - Sum.elim proj.1 proj.2) = 0 := by
  dsimp only
  have hv_sum := (updateM_mulVec_eq_zero_iff_sum_nullvec hm β hD hσ v).mp hv
  have horth := kktClosestProj_sub_orth_null hm hD z₀ z
  conv_lhs => rw [hv_sum]
  rw [sum_dotProduct]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hcol : nullvec D j = (svdBlockQ hm D).col (Sum.inr j) := by
    ext (a | b) <;> simp [Matrix.col_apply, nullvec_def, vNullCol_def]
  rw [smul_dotProduct, hcol, horth j, smul_eq_mul, mul_zero]

/-- Distance to the equality KKT solution set `Z^*` is realized by `kktClosestProj`:
`dist(z, Z^*) = ‖z - kktClosestProj D z₀ z‖₂`. -/
theorem euclidDist_eqKKTSet_eq {m n : ℕ} (hm : m ≤ n) {c : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {D : Matrix.FullSVD m n}
    (hD : D.IsFullSVD A) (hσ : ∀ i : Fin m, 0 < svdSigma hm D i)
    {z₀ : (Fin n → ℝ) × (Fin m → ℝ)} (hkkt₀ : IsEqKKTSol c A b z₀.1 z₀.2)
    (z : (Fin n → ℝ) × (Fin m → ℝ)) :
    let proj := kktClosestProj D z₀ z
    euclidDist (Sum.elim z.1 z.2) (eqKKTSet c A b) =
      euclidNorm (Sum.elim z.1 z.2 - Sum.elim proj.1 proj.2) := by
  dsimp only
  set proj := kktClosestProj D z₀ z
  have hmem : Sum.elim proj.1 proj.2 ∈ eqKKTSet c A b :=
    sum_elim_mem_eqKKTSet_iff.mpr (kktClosestProj_isEqKKTSol hm hD hkkt₀ z)
  refine le_antisymm (euclidDist_le_of_mem hmem) ?_
  refine le_csInf ⟨_, Sum.elim proj.1 proj.2, hmem, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  have hw_kkt : IsEqKKTSol c A b (w ∘ Sum.inl) (w ∘ Sum.inr) := hw
  have hproj_kkt := kktClosestProj_isEqKKTSol hm hD hkkt₀ z
  have hw_eq : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by ext (a | b) <;> rfl
  have hker : updateM A 1 *ᵥ (Sum.elim proj.1 proj.2 - w) = 0 := by
    have hk := (isEqKKTSol_iff_sub_mem_null (β := 1) hproj_kkt (w ∘ Sum.inl, w ∘ Sum.inr)).mp hw_kkt
    rw [show Sum.elim proj.1 proj.2 - w =
        -(Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) - Sum.elim proj.1 proj.2) by
      rw [← hw_eq]; abel, Matrix.mulVec_neg, hk, neg_zero]
  have horth := kktClosestProj_sub_orth_ker hm 1 hD hσ z₀ z hker
  refine (sq_le_sq₀ (euclidNorm_nonneg _) (euclidNorm_nonneg _)).mp ?_
  set u := Sum.elim z.1 z.2 - Sum.elim proj.1 proj.2
  set v := Sum.elim proj.1 proj.2 - w
  rw [show Sum.elim z.1 z.2 - w = u + v by simp [u, v], euclidNorm_sq, euclidNorm_sq,
    dotProduct_add, add_dotProduct, add_dotProduct, horth, dotProduct_comm u v, horth,
    ← euclidNorm_sq, ← euclidNorm_sq]
  linarith [sq_nonneg (euclidNorm v)]

end LemmaM

/-! ### 2. Lemma 2: `Ω`-Symmetry, Block-Diagonalization of `Γᵀ Γ`, and Eigenvalue Bounds -/

section LemmaBlockDiagGamma

/-- The block sign involution `Ω = diag(I_n, -I_m)`. -/
def omegaMatrix (n m : ℕ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 1 0 0 (-1)

theorem omegaMatrix_def (n m : ℕ) :
    omegaMatrix n m = Matrix.fromBlocks 1 0 0 (-1) := rfl

@[simp]
theorem omegaMatrix_sq (n m : ℕ) : omegaMatrix n m * omegaMatrix n m = 1 := by
  rw [omegaMatrix_def, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

@[simp]
theorem omegaMatrix_transpose (n m : ℕ) : (omegaMatrix n m)ᵀ = omegaMatrix n m := by
  rw [omegaMatrix_def, Matrix.fromBlocks_transpose]; simp

/-- `Mᵀ = Ω * M * Ω` for the primal–dual update matrix `updateM A β`. -/
theorem updateM_transpose_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (β : ℝ) :
    (updateM A β)ᵀ = omegaMatrix n m * updateM A β * omegaMatrix n m := by
  rw [updateM_def, omegaMatrix_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp [Matrix.transpose_mul]

/-- Any factor `I - c • M` commutes with the matrix product `orderedMatProd (fun t ↦ I - η_t M)`. -/
theorem orderedMatProd_sub_smul_updateM_comm {T m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (β c : ℝ)
    (η : Fin T → ℝ) :
    Commute (1 - c • updateM A β) (orderedMatProd fun t ↦ 1 - η t • updateM A β) := by
  induction T with
  | zero => simp [orderedMatProd_zero]
  | succ T ih =>
    rw [orderedMatProd_succ]
    have h1 : Commute (1 - c • updateM A β) (1 - η ⟨T, Nat.lt_succ_self T⟩ • updateM A β) := by
      simp only [Commute, SemiconjBy, sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, mul_comm c]; abel
    exact h1.mul_right (ih fun t ↦ η t.castSucc)

/-- Transpose `Ω`-symmetry of `Γ = (I - η_T M) ⋯ (I - η_1 M)`: `Γᵀ = Ω * Γ * Ω`. -/
theorem orderedMatProd_sub_smul_updateM_transpose {T m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (β : ℝ)
    (η : Fin T → ℝ) :
    (orderedMatProd fun t ↦ 1 - η t • updateM A β)ᵀ =
      omegaMatrix n m * (orderedMatProd fun t ↦ 1 - η t • updateM A β) * omegaMatrix n m := by
  induction T with
  | zero => simp [orderedMatProd_zero, omegaMatrix_sq]
  | succ T ih =>
    set M := updateM A β
    set F := 1 - η ⟨T, Nat.lt_succ_self T⟩ • M
    set G := orderedMatProd fun t : Fin T ↦ 1 - η t.castSucc • M
    have hF : Fᵀ = omegaMatrix n m * F * omegaMatrix n m := by
      simp only [F, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
        updateM_transpose_eq A β, M]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, omegaMatrix_sq, Matrix.mul_assoc,
        ← Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.mul_assoc]
    have hcomm : G * F = F * G :=
      (orderedMatProd_sub_smul_updateM_comm A β (η ⟨T, Nat.lt_succ_self T⟩)
        (fun t ↦ η t.castSucc)).symm
    rw [orderedMatProd_succ]
    change (F * G)ᵀ = omegaMatrix n m * (F * G) * omegaMatrix n m
    rw [Matrix.transpose_mul, ih (fun t ↦ η t.castSucc), hF]
    calc omegaMatrix n m * G * omegaMatrix n m * (omegaMatrix n m * F * omegaMatrix n m)
        = omegaMatrix n m * G * (omegaMatrix n m * omegaMatrix n m) * F * omegaMatrix n m := by
          simp only [Matrix.mul_assoc]
      _ = omegaMatrix n m * (F * G) * omegaMatrix n m := by
          rw [omegaMatrix_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc, hcomm]

/-- Scalar polynomial product `δ(η, λ) = ∏_{t=0}^{T-1} (1 - η_t λ)`. -/
def deltaProd {T : ℕ} (η : Fin T → ℝ) (lam : ℝ) : ℝ := ∏ t : Fin T, (1 - η t * lam)

theorem deltaProd_def {T : ℕ} (η : Fin T → ℝ) (lam : ℝ) :
    deltaProd η lam = ∏ t : Fin T, (1 - η t * lam) := rfl

@[simp, grind =]
theorem deltaProd_eq_eval_stepsizeProdPoly {T : ℕ} (η : Fin T → ℝ) (lam : ℝ) :
    deltaProd η lam = (stepsizeProdPoly T η).eval lam := (stepsizeProdPoly_eval T η lam).symm

theorem deltaProd_zero (η : Fin 0 → ℝ) (lam : ℝ) : deltaProd η lam = 1 := by simp
theorem deltaProd_zero_arg {T : ℕ} (η : Fin T → ℝ) : deltaProd η 0 = 1 := by simp

theorem deltaProd_succ {T : ℕ} (η : Fin (T + 1) → ℝ) (lam : ℝ) :
    deltaProd η lam = (1 - η ⟨T, Nat.lt_succ_self T⟩ * lam) *
      deltaProd (fun t ↦ η t.castSucc) lam := by
  rw [deltaProd_def, Fin.prod_univ_castSucc, mul_comm, deltaProd_def]; rfl

private lemma orderedMatProd_sub_smul_mulVec_eigvec {T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (η : Fin T → ℝ) {v : ι → ℝ} {lam : ℝ} (hv : M *ᵥ v = lam • v) :
    orderedMatProd (fun t ↦ 1 - η t • M) *ᵥ v = deltaProd η lam • v := by
  induction T with
  | zero => simp [orderedMatProd_zero]
  | succ T ih =>
    rw [orderedMatProd_succ, ← Matrix.mulVec_mulVec, ih (fun t ↦ η t.castSucc), Matrix.mulVec_smul,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hv, deltaProd_succ]
    ext r; simp; ring

/-- Action of `Γ = ∏ (I - η_t M)` on `eigvecPlus`, `eigvecMinus`, and `nullvec`. -/
theorem orderedMatProd_sub_smul_updateM_mulVec_eigvecPlus {T m n : ℕ} (hm : m ≤ n) {β : ℝ}
    {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (η : Fin T → ℝ)
    {i : Fin m} (hσ : 0 < svdSigma hm D i) (hβ : 2 / svdSigma hm D i ≤ β) :
    orderedMatProd (fun t ↦ 1 - η t • updateM A β) *ᵥ eigvecPlus hm β D i =
      deltaProd η (eigPlus β (svdSigma hm D i)) • eigvecPlus hm β D i :=
  orderedMatProd_sub_smul_mulVec_eigvec (updateM A β) η (updateM_mulVec_eigvecPlus hm hD hσ hβ)

theorem orderedMatProd_sub_smul_updateM_mulVec_eigvecMinus {T m n : ℕ} (hm : m ≤ n) {β : ℝ}
    {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (η : Fin T → ℝ)
    {i : Fin m} (hσ : 0 < svdSigma hm D i) (hβ : 2 / svdSigma hm D i ≤ β) :
    orderedMatProd (fun t ↦ 1 - η t • updateM A β) *ᵥ eigvecMinus hm β D i =
      deltaProd η (eigMinus β (svdSigma hm D i)) • eigvecMinus hm β D i :=
  orderedMatProd_sub_smul_mulVec_eigvec (updateM A β) η (updateM_mulVec_eigvecMinus hm hD hσ hβ)

theorem orderedMatProd_sub_smul_updateM_mulVec_nullvec {T m n : ℕ} (hm : m ≤ n) (β : ℝ)
    {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (η : Fin T → ℝ)
    (j : Fin (n - m)) :
    orderedMatProd (fun t ↦ 1 - η t • updateM A β) *ᵥ nullvec D j = nullvec D j := by
  have hv : updateM A β *ᵥ nullvec D j = (0 : ℝ) • nullvec D j := by
    rw [zero_smul]; exact updateM_mulVec_nullvec hm β hD j
  simpa using orderedMatProd_sub_smul_mulVec_eigvec (updateM A β) η hv

/-- Repaired `2 × 2` block `B_i` whose columns encode `Ω * Γ * x_{i,1}` and `Ω * Γ * x_{i,2}` in
the `{x_{i,1}, x_{i,2}}` basis. -/
noncomputable def blockBi {T : ℕ} (η : Fin T → ℝ) (β σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let δ₁ := deltaProd η (eigPlus β σ)
  let δ₂ := deltaProd η (eigMinus β σ)
  (1 / (eigPlus β σ - eigMinus β σ)) •
    !![δ₁ * (eigPlus β σ + eigMinus β σ), 2 * δ₂ * eigPlus β σ;
      -2 * δ₁ * eigMinus β σ, -δ₂ * (eigPlus β σ + eigMinus β σ)]

theorem blockBi_def {T : ℕ} (η : Fin T → ℝ) (β σ : ℝ) :
    blockBi η β σ =
      let δ₁ := deltaProd η (eigPlus β σ)
      let δ₂ := deltaProd η (eigMinus β σ)
      (1 / (eigPlus β σ - eigMinus β σ)) •
        !![δ₁ * (eigPlus β σ + eigMinus β σ), 2 * δ₂ * eigPlus β σ;
          -2 * δ₁ * eigMinus β σ, -δ₂ * (eigPlus β σ + eigMinus β σ)] := rfl

private lemma omega_mulVec_eigvec_bool {m n : ℕ} (hm : m ≤ n) {β : ℝ} (D : Matrix.FullSVD m n)
    (i : Fin m) (hσ : 0 < svdSigma hm D i) (hβ : 2 / svdSigma hm D i < β) (b : Bool) :
    omegaMatrix n m *ᵥ (if b then eigvecPlus hm β D i else eigvecMinus hm β D i) =
      (if b then
        (eigPlus β (svdSigma hm D i) + eigMinus β (svdSigma hm D i)) /
          (eigPlus β (svdSigma hm D i) - eigMinus β (svdSigma hm D i))
       else
        (2 * eigPlus β (svdSigma hm D i)) /
          (eigPlus β (svdSigma hm D i) - eigMinus β (svdSigma hm D i))) • eigvecPlus hm β D i +
      (if b then
        (-2 * eigMinus β (svdSigma hm D i)) /
          (eigPlus β (svdSigma hm D i) - eigMinus β (svdSigma hm D i))
       else
        (-(eigPlus β (svdSigma hm D i) + eigMinus β (svdSigma hm D i))) /
          (eigPlus β (svdSigma hm D i) - eigMinus β (svdSigma hm D i))) •
        eigvecMinus hm β D i := by
  have hp := eigPlus_pos hσ hβ; have hm' := eigMinus_pos hσ hβ
  have hdiff : eigPlus β (svdSigma hm D i) - eigMinus β (svdSigma hm D i) ≠ 0 :=
    (sub_pos.mpr (eigMinus_lt_eigPlus hσ hβ)).ne'
  cases b <;>
    · simp only [Bool.false_eq_true, ↓reduceIte, omegaMatrix_def, eigvecPlus_def, eigvecMinus_def,
        Matrix.fromBlocks_mulVec]
      ext (a | b') <;> simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr,
        Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, Matrix.neg_mulVec, zero_add,
        Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
        field_simp [hdiff, hp.ne', hm'.ne'] <;> ring

private lemma omega_mulVec_nullvec {m n : ℕ} (D : Matrix.FullSVD m n) (j : Fin (n - m)) :
    omegaMatrix n m *ᵥ nullvec D j = nullvec D j := by
  rw [omegaMatrix_def, nullvec_def, Matrix.fromBlocks_mulVec]
  ext (a | b) <;> simp [Function.comp_def, Matrix.mulVec, dotProduct]

private lemma col_mul_eq_mulVec_col {α β γ : Type*} [Fintype β] (X : Matrix α β ℝ)
    (Y : Matrix β γ ℝ) (c : γ) : (X * Y).col c = X *ᵥ Y.col c := rfl

/-- Intertwining identity `Ω * Γ * X = X * diag(B_1, …, B_m, I_{n-m})`. -/
theorem omega_gamma_mul_eigMatrix {T m n : ℕ} (hm : m ≤ n) {β μ : ℝ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (hμ : 0 < μ)
    (hσ : ∀ i : Fin m, μ ≤ svdSigma hm D i) (hβ : 2 / μ < β) (η : Fin T → ℝ) :
    omegaMatrix n m * (orderedMatProd fun t ↦ 1 - η t • updateM A β) * eigMatrix hm β D =
      eigMatrix hm β D *
        Matrix.fromBlocks (blockDiag2x2 fun i ↦ blockBi η β (svdSigma hm D i)) 0 0 1 := by
  set Γ := orderedMatProd fun t : Fin T ↦ 1 - η t • updateM A β
  let Mblk : Matrix ((Fin m × Fin 2) ⊕ Fin (n - m)) ((Fin m × Fin 2) ⊕ Fin (n - m)) ℝ :=
    Matrix.fromBlocks (blockDiag2x2 fun i ↦ blockBi η β (svdSigma hm D i)) 0 0 1
  have hcol : ∀ c, (omegaMatrix n m * Γ * eigMatrix hm β D).col c =
      (eigMatrix hm β D * Mblk).col c := by
    intro c
    rw [Matrix.mul_assoc, col_mul_eq_mulVec_col, col_mul_eq_mulVec_col, col_mul_eq_mulVec_col]
    rcases c with ⟨i, a⟩ | j
    · have hσi : 0 < svdSigma hm D i := lt_of_lt_of_le hμ (hσ i)
      have hβi : 2 / svdSigma hm D i < β :=
        lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_two hμ (hσ i)) hβ
      have hMcol : Mblk.col (Sum.inl (i, a)) =
          blockBi η β (svdSigma hm D i) 0 a • Pi.single (Sum.inl (i, 0)) 1 +
            blockBi η β (svdSigma hm D i) 1 a • Pi.single (Sum.inl (i, 1)) 1 := by
        ext (⟨i', b'⟩ | j')
        · simp only [Mblk, Matrix.col_apply, Matrix.fromBlocks_apply₁₁, blockDiag2x2_apply,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Sum.inl.injEq, Prod.mk.injEq]
          by_cases hi : i' = i
          · subst hi; rcases fin_two_cases b' with rfl | rfl <;> simp
          · simp [hi]
        · simp [Mblk, Matrix.col_apply]
      rw [hMcol, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_single_one, Matrix.mulVec_single_one,
        eigMatrix_col_inl_zero, eigMatrix_col_inl_one]
      rcases fin_two_cases a with rfl | rfl
      · have hPlus := omega_mulVec_eigvec_bool hm D i hσi hβi true
        simp only [↓reduceIte] at hPlus
        rw [eigMatrix_col_inl_zero,
          orderedMatProd_sub_smul_updateM_mulVec_eigvecPlus hm hD η hσi hβi.le,
          Matrix.mulVec_smul, hPlus, smul_add, smul_smul, smul_smul]
        congr 1 <;> congr 1 <;> · simp [blockBi_def, div_eq_mul_inv]; ring
      · have hMinus := omega_mulVec_eigvec_bool hm D i hσi hβi false
        simp only [Bool.false_eq_true, ↓reduceIte] at hMinus
        rw [eigMatrix_col_inl_one,
          orderedMatProd_sub_smul_updateM_mulVec_eigvecMinus hm hD η hσi hβi.le,
          Matrix.mulVec_smul, hMinus, smul_add, smul_smul, smul_smul]
        congr 1 <;> congr 1 <;> · simp [blockBi_def, div_eq_mul_inv]; ring
    · have hMcol : Mblk.col (Sum.inr j) = Pi.single (Sum.inr j) 1 := by
        ext (p | j') <;> simp [Mblk, Matrix.col_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
      rw [hMcol, Matrix.mulVec_single_one, eigMatrix_col_inr,
        orderedMatProd_sub_smul_updateM_mulVec_nullvec hm β hD η j, omega_mulVec_nullvec]
  ext r c; exact congrFun (hcol c) r

/-- Block-diagonalization of `Γᵀ * Γ` via `eigMatrix`:
`X⁻¹ * (Γᵀ * Γ) * X = diag(B_1², …, B_m², I_{n-m})`. -/
theorem lemma_block_diag_gamma_mul {T m n : ℕ} (hm : m ≤ n) {β μ : ℝ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (hμ : 0 < μ)
    (hσ : ∀ i : Fin m, μ ≤ svdSigma hm D i) (hβ : 2 / μ < β) (η : Fin T → ℝ) :
    let Γ := orderedMatProd fun t : Fin T ↦ 1 - η t • updateM A β
    eigMatrixInv hm β D * (Γᵀ * Γ) * eigMatrix hm β D =
      Matrix.fromBlocks (blockDiag2x2 fun i ↦ blockBi η β (svdSigma hm D i) ^ 2) 0 0 1 := by
  dsimp only
  set Γ := orderedMatProd fun t : Fin T ↦ 1 - η t • updateM A β
  let Mblk : Matrix ((Fin m × Fin 2) ⊕ Fin (n - m)) ((Fin m × Fin 2) ⊕ Fin (n - m)) ℝ :=
    Matrix.fromBlocks (blockDiag2x2 fun i ↦ blockBi η β (svdSigma hm D i)) 0 0 1
  have hGtG : Γᵀ * Γ = (omegaMatrix n m * Γ) * (omegaMatrix n m * Γ) := by
    have ht : Γᵀ = omegaMatrix n m * Γ * omegaMatrix n m :=
      orderedMatProd_sub_smul_updateM_transpose A β η
    rw [ht]; simp only [Matrix.mul_assoc]
  have hinter := omega_gamma_mul_eigMatrix hm hD hμ hσ hβ η
  have hXinv := eigMatrixInv_mul_eigMatrix hm hD hμ hσ hβ
  have hMblk_sq : Mblk * Mblk =
      Matrix.fromBlocks (blockDiag2x2 fun i ↦ blockBi η β (svdSigma hm D i) ^ 2) 0 0 1 := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add, Matrix.mul_one,
      ← blockDiag2x2_mul]
    simp_rw [← sq]
  have h1 : omegaMatrix n m * Γ * (omegaMatrix n m * Γ * eigMatrix hm β D) =
      eigMatrix hm β D * (Mblk * Mblk) := by
    rw [hinter, ← Matrix.mul_assoc (omegaMatrix n m * Γ) (eigMatrix hm β D) Mblk, hinter,
      Matrix.mul_assoc]
  rw [hGtG, Matrix.mul_assoc (eigMatrixInv hm β D), Matrix.mul_assoc (omegaMatrix n m * Γ), h1,
    ← Matrix.mul_assoc (eigMatrixInv hm β D), hXinv, Matrix.one_mul, hMblk_sq]

/-- Error coupling term `ε_i = 4 / (β² σ² - 4) * (δ₁ - δ₂)²` in the trace of `B_i²`. -/
noncomputable def epsBlock {T : ℕ} (η : Fin T → ℝ) (β σ : ℝ) : ℝ :=
  4 / (β ^ 2 * σ ^ 2 - 4) * (deltaProd η (eigPlus β σ) - deltaProd η (eigMinus β σ)) ^ 2

theorem epsBlock_def {T : ℕ} (η : Fin T → ℝ) (β σ : ℝ) :
    epsBlock η β σ =
      4 / (β ^ 2 * σ ^ 2 - 4) * (deltaProd η (eigPlus β σ) - deltaProd η (eigMinus β σ)) ^ 2 := rfl

/-- Smaller eigenvalue `λ₁(B_i²)` of `blockBi η β σ ^ 2`. -/
noncomputable def lambda1BiSq {T : ℕ} (η : Fin T → ℝ) (β σ : ℝ) : ℝ :=
  let δ₁ := deltaProd η (eigPlus β σ)
  let δ₂ := deltaProd η (eigMinus β σ)
  let ε := epsBlock η β σ
  ((δ₁ ^ 2 + δ₂ ^ 2 + ε) -
    Real.sqrt ((δ₁ ^ 2 - δ₂ ^ 2) ^ 2 + 2 * ε * (δ₁ ^ 2 + δ₂ ^ 2) + ε ^ 2)) / 2

/-- Larger eigenvalue `λ₂(B_i²)` of `blockBi η β σ ^ 2`. -/
noncomputable def lambda2BiSq {T : ℕ} (η : Fin T → ℝ) (β σ : ℝ) : ℝ :=
  let δ₁ := deltaProd η (eigPlus β σ)
  let δ₂ := deltaProd η (eigMinus β σ)
  let ε := epsBlock η β σ
  ((δ₁ ^ 2 + δ₂ ^ 2 + ε) +
    Real.sqrt ((δ₁ ^ 2 - δ₂ ^ 2) ^ 2 + 2 * ε * (δ₁ ^ 2 + δ₂ ^ 2) + ε ^ 2)) / 2

theorem lambda1BiSq_def {T : ℕ} (η : Fin T → ℝ) (β σ : ℝ) :
    lambda1BiSq η β σ =
      let δ₁ := deltaProd η (eigPlus β σ)
      let δ₂ := deltaProd η (eigMinus β σ)
      let ε := epsBlock η β σ
      ((δ₁ ^ 2 + δ₂ ^ 2 + ε) -
        Real.sqrt ((δ₁ ^ 2 - δ₂ ^ 2) ^ 2 + 2 * ε * (δ₁ ^ 2 + δ₂ ^ 2) + ε ^ 2)) / 2 := rfl

theorem lambda2BiSq_def {T : ℕ} (η : Fin T → ℝ) (β σ : ℝ) :
    lambda2BiSq η β σ =
      let δ₁ := deltaProd η (eigPlus β σ)
      let δ₂ := deltaProd η (eigMinus β σ)
      let ε := epsBlock η β σ
      ((δ₁ ^ 2 + δ₂ ^ 2 + ε) +
        Real.sqrt ((δ₁ ^ 2 - δ₂ ^ 2) ^ 2 + 2 * ε * (δ₁ ^ 2 + δ₂ ^ 2) + ε ^ 2)) / 2 := rfl

private lemma trace_sq_fin_two (B : Matrix (Fin 2) (Fin 2) ℝ) :
    (B ^ 2).trace = B.trace ^ 2 - 2 * B.det := by
  simp only [sq, Matrix.trace, Matrix.det_fin_two, Matrix.diag_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.isValue]; ring

theorem charpoly_fin_two (B : Matrix (Fin 2) (Fin 2) ℝ) :
    B.charpoly = X ^ 2 - C B.trace * X + C B.det := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [Matrix.charpoly, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne _ _ _ h01,
    Matrix.charmatrix_apply_ne _ _ _ h10, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    Fin.isValue, map_add, map_sub, map_mul]; ring

private lemma disc_sq_nonneg {σ β : ℝ} (hσ : 0 < σ) (hβ : 2 / σ < β) :
    0 < β ^ 2 * σ ^ 2 - 4 := by have := (div_lt_iff₀ hσ).mp hβ; nlinarith

theorem epsBlock_nonneg {T : ℕ} (η : Fin T → ℝ) {β σ : ℝ} (hσ : 0 < σ) (hβ : 2 / σ < β) :
    0 ≤ epsBlock η β σ :=
  mul_nonneg (div_nonneg (by norm_num) (disc_sq_nonneg hσ hβ).le) (sq_nonneg _)

theorem det_blockBi {T : ℕ} (η : Fin T → ℝ) {β σ : ℝ} (hσ : 0 < σ) (hβ : 2 / σ < β) :
    (blockBi η β σ).det = -(deltaProd η (eigPlus β σ) * deltaProd η (eigMinus β σ)) := by
  have hdiff : eigPlus β σ - eigMinus β σ ≠ 0 := (sub_pos.mpr (eigMinus_lt_eigPlus hσ hβ)).ne'
  rw [blockBi_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hdiff]; ring

theorem det_blockBi_sq {T : ℕ} (η : Fin T → ℝ) {β σ : ℝ} (hσ : 0 < σ) (hβ : 2 / σ < β) :
    (blockBi η β σ ^ 2).det = (deltaProd η (eigPlus β σ) * deltaProd η (eigMinus β σ)) ^ 2 := by
  rw [sq, Matrix.det_mul, det_blockBi η hσ hβ]; ring

theorem trace_blockBi_sq {T : ℕ} (η : Fin T → ℝ) {β σ : ℝ} (hσ : 0 < σ) (hβ : 2 / σ < β) :
    (blockBi η β σ ^ 2).trace =
      deltaProd η (eigPlus β σ) ^ 2 + deltaProd η (eigMinus β σ) ^ 2 + epsBlock η β σ := by
  have hdiff : eigPlus β σ - eigMinus β σ ≠ 0 := (sub_pos.mpr (eigMinus_lt_eigPlus hσ hβ)).ne'
  have hdisc : β ^ 2 * σ ^ 2 - 4 ≠ 0 := (disc_sq_nonneg hσ hβ).ne'
  have hsum := eigPlus_add_eigMinus β σ
  have hprod := eigPlus_mul_eigMinus hσ hβ
  have hd_sq : (eigPlus β σ - eigMinus β σ) ^ 2 = σ ^ 2 * (β ^ 2 * σ ^ 2 - 4) := by
    calc (eigPlus β σ - eigMinus β σ) ^ 2
        = (eigPlus β σ + eigMinus β σ) ^ 2 - 4 * (eigPlus β σ * eigMinus β σ) := by ring
      _ = σ ^ 2 * (β ^ 2 * σ ^ 2 - 4) := by rw [hsum, hprod]; ring
  have hs_sq : (eigPlus β σ + eigMinus β σ) ^ 2 =
      (eigPlus β σ - eigMinus β σ) ^ 2 + 4 * σ ^ 2 := by nlinarith [hprod]
  have hratio : (eigPlus β σ + eigMinus β σ) ^ 2 / (eigPlus β σ - eigMinus β σ) ^ 2 =
      1 + 4 / (β ^ 2 * σ ^ 2 - 4) := by
    field_simp [hdiff, hdisc]
    rw [hs_sq, add_mul, show 4 * σ ^ 2 * (β ^ 2 * σ ^ 2 - 4) =
      4 * (eigPlus β σ - eigMinus β σ) ^ 2 by rw [hd_sq]; ring]; ring
  have htr : (blockBi η β σ).trace =
      (deltaProd η (eigPlus β σ) - deltaProd η (eigMinus β σ)) *
        (eigPlus β σ + eigMinus β σ) / (eigPlus β σ - eigMinus β σ) := by
    simp only [blockBi_def, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    field_simp [hdiff]; ring
  rw [trace_sq_fin_two, htr, det_blockBi η hσ hβ, epsBlock_def, div_pow, mul_pow, mul_div_assoc,
    hratio]; ring

private lemma disc_blockBi_sq_nonneg {T : ℕ} (η : Fin T → ℝ) {β σ : ℝ} (hσ : 0 < σ)
    (hβ : 2 / σ < β) :
    let δ₁ := deltaProd η (eigPlus β σ)
    let δ₂ := deltaProd η (eigMinus β σ)
    let ε := epsBlock η β σ
    0 ≤ (δ₁ ^ 2 - δ₂ ^ 2) ^ 2 + 2 * ε * (δ₁ ^ 2 + δ₂ ^ 2) + ε ^ 2 := by
  have := epsBlock_nonneg η hσ hβ; positivity

theorem lambda1BiSq_add_lambda2BiSq {T : ℕ} (η : Fin T → ℝ) (β σ : ℝ) :
    lambda1BiSq η β σ + lambda2BiSq η β σ =
      deltaProd η (eigPlus β σ) ^ 2 + deltaProd η (eigMinus β σ) ^ 2 + epsBlock η β σ := by
  rw [lambda1BiSq_def, lambda2BiSq_def]; ring

theorem lambda1BiSq_mul_lambda2BiSq {T : ℕ} (η : Fin T → ℝ) {β σ : ℝ} (hσ : 0 < σ)
    (hβ : 2 / σ < β) :
    lambda1BiSq η β σ * lambda2BiSq η β σ =
      (deltaProd η (eigPlus β σ) * deltaProd η (eigMinus β σ)) ^ 2 := by
  rw [lambda1BiSq_def, lambda2BiSq_def]
  set δ₁ := deltaProd η (eigPlus β σ)
  set δ₂ := deltaProd η (eigMinus β σ)
  set ε := epsBlock η β σ
  have hsq := Real.sq_sqrt (disc_blockBi_sq_nonneg η hσ hβ)
  nlinarith [show ((δ₁ ^ 2 + δ₂ ^ 2 + ε -
      Real.sqrt ((δ₁ ^ 2 - δ₂ ^ 2) ^ 2 + 2 * ε * (δ₁ ^ 2 + δ₂ ^ 2) + ε ^ 2)) / 2) *
      ((δ₁ ^ 2 + δ₂ ^ 2 + ε +
        Real.sqrt ((δ₁ ^ 2 - δ₂ ^ 2) ^ 2 + 2 * ε * (δ₁ ^ 2 + δ₂ ^ 2) + ε ^ 2)) / 2) =
      ((δ₁ ^ 2 + δ₂ ^ 2 + ε) ^ 2 -
        Real.sqrt ((δ₁ ^ 2 - δ₂ ^ 2) ^ 2 + 2 * ε * (δ₁ ^ 2 + δ₂ ^ 2) + ε ^ 2) ^ 2) / 4 from
    by ring]

/-- Exact characteristic polynomial of `(blockBi η β σ) ^ 2`. -/
theorem charpoly_blockBi_sq {T : ℕ} (η : Fin T → ℝ) {β σ : ℝ} (hσ : 0 < σ) (hβ : 2 / σ < β) :
    (blockBi η β σ ^ 2).charpoly =
      (X - C (lambda1BiSq η β σ)) * (X - C (lambda2BiSq η β σ)) := by
  rw [charpoly_fin_two, trace_blockBi_sq η hσ hβ, det_blockBi_sq η hσ hβ,
    ← lambda1BiSq_add_lambda2BiSq η β σ, ← lambda1BiSq_mul_lambda2BiSq η hσ hβ]
  simp only [map_add, map_mul]; ring

theorem lambda1BiSq_nonneg {T : ℕ} (η : Fin T → ℝ) {β σ : ℝ} (hσ : 0 < σ) (hβ : 2 / σ < β) :
    0 ≤ lambda1BiSq η β σ := by
  have hε := epsBlock_nonneg η hσ hβ
  have hsum : 0 ≤ deltaProd η (eigPlus β σ) ^ 2 + deltaProd η (eigMinus β σ) ^ 2 +
      epsBlock η β σ := by positivity
  rw [lambda1BiSq_def]
  have hle : Real.sqrt ((deltaProd η (eigPlus β σ) ^ 2 - deltaProd η (eigMinus β σ) ^ 2) ^ 2 +
      2 * epsBlock η β σ * (deltaProd η (eigPlus β σ) ^ 2 + deltaProd η (eigMinus β σ) ^ 2) +
      epsBlock η β σ ^ 2) ≤
      deltaProd η (eigPlus β σ) ^ 2 + deltaProd η (eigMinus β σ) ^ 2 + epsBlock η β σ := by
    refine Real.sqrt_le_iff.mpr ⟨hsum, ?_⟩
    have h4 : 0 ≤ 4 * (deltaProd η (eigPlus β σ) * deltaProd η (eigMinus β σ)) ^ 2 := by positivity
    linarith
  linarith

theorem lambda1BiSq_le_lambda2BiSq {T : ℕ} (η : Fin T → ℝ) (β σ : ℝ) :
    lambda1BiSq η β σ ≤ lambda2BiSq η β σ := by
  rw [lambda1BiSq_def, lambda2BiSq_def]
  linarith [Real.sqrt_nonneg ((deltaProd η (eigPlus β σ) ^ 2 - deltaProd η (eigMinus β σ) ^ 2) ^ 2 +
    2 * epsBlock η β σ * (deltaProd η (eigPlus β σ) ^ 2 + deltaProd η (eigMinus β σ) ^ 2) +
    epsBlock η β σ ^ 2)]

theorem lambda2BiSq_le_gammaConst {T : ℕ} (η : Fin T → ℝ) {β μ σ : ℝ} (hμ : 0 < μ)
    (hμσ : μ ≤ σ) (hβ : 2 / μ < β) :
    lambda2BiSq η β σ ≤
      (2 + 4 * gammaConst β μ) *
        max (deltaProd η (eigPlus β σ) ^ 2) (deltaProd η (eigMinus β σ) ^ 2) := by
  have hσ : 0 < σ := lt_of_lt_of_le hμ hμσ
  have hβσ : 2 / σ < β := lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_two hμ hμσ) hβ
  have h1 := lambda1BiSq_nonneg η hσ hβσ
  have hsum := lambda1BiSq_add_lambda2BiSq η β σ
  have hμ_disc := disc_sq_nonneg hμ hβ
  have hσ_disc : β ^ 2 * μ ^ 2 - 4 ≤ β ^ 2 * σ ^ 2 - 4 := by
    have : μ ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ hμ.le hμσ 2
    nlinarith [sq_nonneg β]
  have hdiv : 4 / (β ^ 2 * σ ^ 2 - 4) ≤ gammaConst β μ := by
    rw [gammaConst_def]; exact div_le_div_of_nonneg_left (by norm_num) hμ_disc hσ_disc
  have hγ_nn : 0 ≤ gammaConst β μ := by
    rw [gammaConst_def]; exact div_nonneg (by norm_num) hμ_disc.le
  set δ₁ := deltaProd η (eigPlus β σ); set δ₂ := deltaProd η (eigMinus β σ)
  have hdiff_sq : (δ₁ - δ₂) ^ 2 ≤ 2 * (δ₁ ^ 2 + δ₂ ^ 2) := by nlinarith [sq_nonneg (δ₁ + δ₂)]
  have heps : epsBlock η β σ ≤ 2 * gammaConst β μ * (δ₁ ^ 2 + δ₂ ^ 2) := by
    rw [epsBlock_def]
    exact (mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left hdiff_sq hγ_nn).trans_eq (by ring))
  have hmax : δ₁ ^ 2 + δ₂ ^ 2 ≤ 2 * max (δ₁ ^ 2) (δ₂ ^ 2) := by
    linarith [le_max_left (δ₁ ^ 2) (δ₂ ^ 2), le_max_right (δ₁ ^ 2) (δ₂ ^ 2)]
  calc lambda2BiSq η β σ ≤ (1 + 2 * gammaConst β μ) * (δ₁ ^ 2 + δ₂ ^ 2) := by linarith
    _ ≤ (1 + 2 * gammaConst β μ) * (2 * max (δ₁ ^ 2) (δ₂ ^ 2)) :=
        mul_le_mul_of_nonneg_left hmax (by linarith)
    _ = (2 + 4 * gammaConst β μ) * max (δ₁ ^ 2) (δ₂ ^ 2) := by ring

/-- Block-diagonalization of `Γᵀ Γ` via `eigMatrix`, exact characteristic polynomial of each `2 × 2`
block `B_i²`, nonnegativity and ordering of eigenvalues, and `gammaConst β μ` upper bound. -/
theorem lemma_block_diag_gamma {T m n : ℕ} (hm : m ≤ n) {β μ : ℝ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (hμ : 0 < μ)
    (hσ : ∀ i : Fin m, μ ≤ svdSigma hm D i) (hβ : 2 / μ < β) (η : Fin T → ℝ) :
    let Γ := orderedMatProd fun t : Fin T ↦ 1 - η t • updateM A β
    eigMatrixInv hm β D * (Γᵀ * Γ) * eigMatrix hm β D =
      Matrix.fromBlocks (blockDiag2x2 fun i ↦ blockBi η β (svdSigma hm D i) ^ 2) 0 0 1 ∧
    (∀ i : Fin m,
      (blockBi η β (svdSigma hm D i) ^ 2).charpoly =
        (X - C (lambda1BiSq η β (svdSigma hm D i))) *
          (X - C (lambda2BiSq η β (svdSigma hm D i))) ∧
      0 ≤ lambda1BiSq η β (svdSigma hm D i) ∧
      lambda1BiSq η β (svdSigma hm D i) ≤ lambda2BiSq η β (svdSigma hm D i) ∧
      lambda2BiSq η β (svdSigma hm D i) ≤
        (2 + 4 * gammaConst β μ) *
          max (deltaProd η (eigPlus β (svdSigma hm D i)) ^ 2)
            (deltaProd η (eigMinus β (svdSigma hm D i)) ^ 2)) := by
  refine ⟨lemma_block_diag_gamma_mul hm hD hμ hσ hβ η, fun i ↦ ?_⟩
  have hσi : 0 < svdSigma hm D i := lt_of_lt_of_le hμ (hσ i)
  have hβi : 2 / svdSigma hm D i < β :=
    lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_two hμ (hσ i)) hβ
  exact ⟨charpoly_blockBi_sq η hσi hβi, lambda1BiSq_nonneg η hσi hβi,
    lambda1BiSq_le_lambda2BiSq η β (svdSigma hm D i),
    lambda2BiSq_le_gammaConst η hμ (hσ i) hβ⟩

end LemmaBlockDiagGamma

/-! ### 3. Operator-Norm Upper Bound for Equality-Constrained PDHG (`eq_gamma_upper_bound`) -/

section GammaNormBound

/-- A real symmetric `2 × 2` matrix with nonnegative trace and nonnegative determinant is positive
semidefinite. -/
theorem posSemidef_of_trace_nonneg_det_nonneg (S : Matrix (Fin 2) (Fin 2) ℝ)
    (hHerm : S.IsHermitian) (htr : 0 ≤ S.trace) (hdet : 0 ≤ S.det) : S.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun x ↦ ?_⟩
  have hsym : S 1 0 = S 0 1 := by simpa using congrFun (congrFun hHerm.eq 0) 1
  have htr' : 0 ≤ S 0 0 + S 1 1 := by
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using htr
  have hdet' : 0 ≤ S 0 0 * S 1 1 - S 0 1 ^ 2 := by
    simpa [Matrix.det_fin_two, hsym, sq] using hdet
  have hS00 : 0 ≤ S 0 0 := by
    by_contra hlt; have := lt_of_not_ge hlt; nlinarith [sq_nonneg (S 0 1)]
  have hS11 : 0 ≤ S 1 1 := by
    by_contra hlt; have := lt_of_not_ge hlt; nlinarith [sq_nonneg (S 0 1)]
  have hquad : star x ⬝ᵥ S *ᵥ x =
      S 0 0 * x 0 ^ 2 + 2 * S 0 1 * x 0 * x 1 + S 1 1 * x 1 ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, hsym]; ring
  rw [hquad]
  rcases eq_or_lt_of_le hS00 with h0 | hpos
  · have hb : S 0 1 = 0 := by nlinarith [sq_nonneg (S 0 1)]
    rw [← h0, hb]
    simp only [Fin.isValue, zero_mul, mul_zero, add_zero, zero_add]
    exact mul_nonneg hS11 (sq_nonneg _)
  · exact nonneg_of_mul_nonneg_right
      (by nlinarith [sq_nonneg (S 0 0 * x 0 + S 0 1 * x 1), sq_nonneg (x 1)]) hpos

private def svdOneOne (σ : ℝ) : Matrix.FullSVD 1 1 := ⟨1, fun _ ↦ σ, 1⟩

private lemma isFullSVD_svdOneOne {σ : ℝ} (hσ : 0 ≤ σ) :
    (svdOneOne σ).IsFullSVD (!![σ] : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine ⟨one_mem _, one_mem _, fun _ ↦ hσ, antitone_const, ?_⟩
  ext a b; fin_cases a; fin_cases b
  simp [svdOneOne, Matrix.FullSVD.eval_def, Matrix.FullSVD.sigmaMatrix_apply]

private def fin1PairEquivFin2 : (Fin 1 × Fin 2) ⊕ Fin 0 ≃ Fin 2 where
  toFun | Sum.inl (_, a) => a | Sum.inr j => Fin.elim0 j
  invFun a := Sum.inl (0, a)
  left_inv x := by rcases x with ⟨i, a⟩ | j; · { fin_cases i; rfl }; · exact j.elim0
  right_inv _ := rfl

private lemma updateM_one_one_reindex (β σ : ℝ) :
    (updateM (!![σ] : Matrix (Fin 1) (Fin 1) ℝ) β).reindex
        (@finSumFinEquiv 1 1) (@finSumFinEquiv 1 1) =
      blockB β σ := by
  have h0 : (@finSumFinEquiv 1 1).symm 0 = Sum.inl 0 := by rw [Equiv.symm_apply_eq]; rfl
  have h1 : (@finSumFinEquiv 1 1).symm 1 = Sum.inr 0 := by rw [Equiv.symm_apply_eq]; rfl
  ext a b
  rcases fin_two_cases a with rfl | rfl <;> rcases fin_two_cases b with rfl | rfl <;>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, h0, h1, updateM_def, blockB_def,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.neg_apply, Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_one, Fin.isValue, smul_eq_mul, sq]

private lemma orderedMatProd_blockB_eq_reindex {T : ℕ} (η : Fin T → ℝ) (β σ : ℝ) :
    orderedMatProd (fun t ↦ 1 - η t • blockB β σ) =
      (orderedMatProd (fun t ↦ 1 - η t • updateM (!![σ] : Matrix (Fin 1) (Fin 1) ℝ) β)).reindex
        (@finSumFinEquiv 1 1) (@finSumFinEquiv 1 1) := by
  let e := Matrix.reindexAlgEquiv ℝ ℝ (@finSumFinEquiv 1 1)
  induction T with
  | zero => simp [orderedMatProd_zero, Matrix.reindex_apply]
  | succ T ih =>
    rw [orderedMatProd_succ, orderedMatProd_succ, ih (fun t ↦ η t.castSucc),
      ← updateM_one_one_reindex β σ]
    change (1 - η ⟨T, Nat.lt_succ_self T⟩ • e (updateM !![σ] β)) * e _ = e _
    simp only [← map_one e, ← map_smul e, ← map_sub e, ← map_mul e]

/-- Exact trace and determinant of `P(σ)ᵀ * P(σ)` for the `2 × 2` block
`P(σ) = ∏ (I - η_t B(σ))`. -/
theorem trace_det_blockB_prod_transpose_mul_self {T : ℕ} (η : Fin T → ℝ) {β σ : ℝ} (hσ : 0 < σ)
    (hβ : 2 / σ < β) :
    let P := orderedMatProd fun t : Fin T ↦ 1 - η t • blockB β σ
    (Pᵀ * P).trace = lambda1BiSq η β σ + lambda2BiSq η β σ ∧
      (Pᵀ * P).det = lambda1BiSq η β σ * lambda2BiSq η β σ := by
  dsimp only
  set P := orderedMatProd fun t : Fin T ↦ 1 - η t • blockB β σ
  set Γ₁ := orderedMatProd fun t : Fin T ↦ 1 - η t • updateM (!![σ] : Matrix (Fin 1) (Fin 1) ℝ) β
  have hD := isFullSVD_svdOneOne hσ.le
  have hσ_lb : ∀ i : Fin 1, σ ≤ svdSigma (le_refl 1) (svdOneOne σ) i := fun i ↦ by
    fin_cases i; exact le_rfl
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := @finSumFinEquiv 1 1
  let X' := (eigMatrix (le_refl 1) β (svdOneOne σ)).reindex e fin1PairEquivFin2
  let Y' := (eigMatrixInv (le_refl 1) β (svdOneOne σ)).reindex fin1PairEquivFin2 e
  have hP_eq : Pᵀ * P = (Γ₁ᵀ * Γ₁).reindex e e := by
    have hP : P = Γ₁.reindex e e := orderedMatProd_blockB_eq_reindex η β σ
    rw [hP, show (Γ₁.reindex e e)ᵀ = Γ₁ᵀ.reindex e e from rfl]
    simp only [← Matrix.coe_reindexAlgEquiv (R := ℝ) (A := ℝ) e, ← map_mul]
  have hXY : X' * Y' = 1 := by
    simp only [X', Y', Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv, eigMatrix_mul_eigMatrixInv (le_refl 1) hD hσ hσ_lb hβ,
      Matrix.submatrix_one_equiv]
  have hYX_conj : Y' * (Pᵀ * P) * X' = blockBi η β σ ^ 2 := by
    simp only [X', Y', hP_eq, Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    dsimp only [Γ₁]; rw [lemma_block_diag_gamma_mul (le_refl 1) hD hσ hσ_lb hβ η]
    ext a b; rcases fin_two_cases a with rfl | rfl <;> rcases fin_two_cases b with rfl | rfl <;>
      simp [fin1PairEquivFin2, blockDiag2x2_apply, svdSigma_def, svdOneOne]
  have htr_inv : (Pᵀ * P).trace = (Y' * (Pᵀ * P) * X').trace := by
    rw [Matrix.trace_mul_comm (Y' * (Pᵀ * P)) X', ← Matrix.mul_assoc X' Y' (Pᵀ * P), hXY,
      Matrix.one_mul]
  have hdet_inv : (Pᵀ * P).det = (Y' * (Pᵀ * P) * X').det := by
    have hdetXY : X'.det * Y'.det = 1 := by rw [← Matrix.det_mul, hXY, Matrix.det_one]
    calc (Pᵀ * P).det = (X'.det * Y'.det) * (Pᵀ * P).det := by rw [hdetXY, one_mul]
      _ = (Y' * (Pᵀ * P) * X').det := by simp only [Matrix.det_mul]; ring
  rw [htr_inv, hdet_inv, hYX_conj, trace_blockBi_sq η hσ hβ, det_blockBi_sq η hσ hβ,
    lambda1BiSq_add_lambda2BiSq, lambda1BiSq_mul_lambda2BiSq η hσ hβ]
  exact ⟨rfl, rfl⟩

/-- `λ₂(B(σ)²) I₂ - P(σ)ᵀ P(σ)` is positive semidefinite for `0 < σ` and `2 / σ < β`. -/
theorem posSemidef_lambda2BiSq_smul_sub {T : ℕ} (η : Fin T → ℝ) {β σ : ℝ} (hσ : 0 < σ)
    (hβ : 2 / σ < β) :
    let P := orderedMatProd fun t : Fin T ↦ 1 - η t • blockB β σ
    (lambda2BiSq η β σ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Pᵀ * P).PosSemidef := by
  dsimp only
  set P := orderedMatProd fun t : Fin T ↦ 1 - η t • blockB β σ
  obtain ⟨htr_eq, hdet_eq⟩ := trace_det_blockB_prod_transpose_mul_self η hσ hβ
  have hHerm : (lambda2BiSq η β σ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Pᵀ * P).IsHermitian := by
    ext a b; rcases fin_two_cases a with rfl | rfl <;> rcases fin_two_cases b with rfl | rfl <;>
      simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
  have htr : 0 ≤ (lambda2BiSq η β σ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Pᵀ * P).trace := by
    simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, Nat.cast_ofNat]
    change 0 ≤ lambda2BiSq η β σ * 2 - (Pᵀ * P).trace
    rw [htr_eq]; linarith [lambda1BiSq_le_lambda2BiSq η β σ]
  have hdet : 0 ≤ (lambda2BiSq η β σ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Pᵀ * P).det := by
    have hdet_id : ∀ S : Matrix (Fin 2) (Fin 2) ℝ, ∀ r : ℝ,
        (r • (1 : Matrix (Fin 2) (Fin 2) ℝ) - S).det = r ^ 2 - r * S.trace + S.det := by
      intro S r; simp [Matrix.det_fin_two, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; ring
    rw [hdet_id]; change 0 ≤ lambda2BiSq η β σ ^ 2 - lambda2BiSq η β σ * (Pᵀ * P).trace +
      (Pᵀ * P).det
    rw [htr_eq, hdet_eq]
    linarith [show lambda2BiSq η β σ ^ 2 - lambda2BiSq η β σ *
      (lambda1BiSq η β σ + lambda2BiSq η β σ) + lambda1BiSq η β σ * lambda2BiSq η β σ = 0 by ring]
  exact posSemidef_of_trace_nonneg_det_nonneg _ hHerm htr hdet

/-- Spectral operator-norm bound on each `2 × 2` block:
`‖∏ (I - η_t B(σ))‖ ≤ √(2 + 4 γ(β, μ)) * max |δ(η, λ₊(β, σ))| |δ(η, λ₋(β, σ))|`. -/
theorem opNorm_orderedMatProd_blockB_le {T : ℕ} (η : Fin T → ℝ) {β μ σ : ℝ} (hμ : 0 < μ)
    (hμσ : μ ≤ σ) (hβ : 2 / μ < β) :
    ‖orderedMatProd fun t : Fin T ↦ 1 - η t • blockB β σ‖ ≤
      Real.sqrt (2 + 4 * gammaConst β μ) *
        max |deltaProd η (eigPlus β σ)| |deltaProd η (eigMinus β σ)| := by
  have hσ : 0 < σ := lt_of_lt_of_le hμ hμσ
  have hβσ : 2 / σ < β := lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_two hμ hμσ) hβ
  have hlam2_nn : 0 ≤ lambda2BiSq η β σ :=
    (lambda1BiSq_nonneg η hσ hβσ).trans (lambda1BiSq_le_lambda2BiSq η β σ)
  set P := orderedMatProd fun t : Fin T ↦ 1 - η t • blockB β σ
  set s := Real.sqrt (lambda2BiSq η β σ)
  have hschur : (s ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Pᵀ * P).PosSemidef := by
    rw [Real.sq_sqrt hlam2_nn]; exact posSemidef_lambda2BiSq_smul_sub η hσ hβσ
  have hnorm_s : ‖P‖ ≤ s := ((posSemidef_lmi4x4Block_iff_opNorm_le P s).mp
    ((posSemidef_lmi4x4Block_iff_schur P s).mpr ⟨Real.sqrt_nonneg _, hschur⟩)).2
  set M := max |deltaProd η (eigPlus β σ)| |deltaProd η (eigMinus β σ)|
  have hM_nn : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
  have hmax_sq : max (deltaProd η (eigPlus β σ) ^ 2) (deltaProd η (eigMinus β σ) ^ 2) = M ^ 2 := by
    rw [← sq_abs (deltaProd η (eigPlus β σ)), ← sq_abs (deltaProd η (eigMinus β σ))]
    rcases le_total |deltaProd η (eigPlus β σ)| |deltaProd η (eigMinus β σ)| with h | h
    · rw [max_eq_right (pow_le_pow_left₀ (abs_nonneg _) h 2),
        show M = |deltaProd η (eigMinus β σ)| from max_eq_right h]
    · rw [max_eq_left (pow_le_pow_left₀ (abs_nonneg _) h 2),
        show M = |deltaProd η (eigPlus β σ)| from max_eq_left h]
  have hlam2_le : lambda2BiSq η β σ ≤ (2 + 4 * gammaConst β μ) * M ^ 2 := by
    rw [← hmax_sq]; exact lambda2BiSq_le_gammaConst η hμ hμσ hβ
  calc ‖P‖ ≤ Real.sqrt (lambda2BiSq η β σ) := hnorm_s
    _ ≤ Real.sqrt ((2 + 4 * gammaConst β μ) * M ^ 2) := Real.sqrt_le_sqrt hlam2_le
    _ = Real.sqrt (2 + 4 * gammaConst β μ) * M := by
        rw [Real.sqrt_mul (by linarith [gammaConst_pos hμ hβ]), Real.sqrt_sq hM_nn]

/-- Spectral contraction bound `eq_gamma_upper_bound`: for `1 ≤ m ≤ n`, `0 < μ ≤ σ_i`, `2 / μ < β`,
and `v ⊥ ker(M)`,
`‖Γ v‖₂ ≤ √(2 + 4 γ(β, μ)) * sup_i max(|δ(η, λ_{i,1})|, |δ(η, λ_{i,2})|) * ‖v‖₂`. -/
theorem eq_gamma_upper_bound {T m n : ℕ} (hm_pos : 1 ≤ m) (hm : m ≤ n) {β μ : ℝ}
    {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (hμ : 0 < μ)
    (hσ : ∀ i : Fin m, μ ≤ svdSigma hm D i) (hβ : 2 / μ < β) (η : Fin T → ℝ)
    (v : Fin n ⊕ Fin m → ℝ)
    (hv : ∀ j : Fin (n - m), (svdBlockQ hm D).col (Sum.inr j) ⬝ᵥ v = 0) :
    let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    euclidNorm ((orderedMatProd fun t : Fin T ↦ 1 - η t • updateM A β) *ᵥ v) ≤
      Real.sqrt (2 + 4 * gammaConst β μ) *
        (Finset.univ.sup' hne fun i ↦
          max |deltaProd η (eigPlus β (svdSigma hm D i))|
            |deltaProd η (eigMinus β (svdSigma hm D i))|) * euclidNorm v := by
  dsimp only
  let _ : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ ‖orderedMatProd fun t : Fin T ↦
        1 - η t • blockB β (D.s (Fin.castLE (le_min le_rfl hm) i))‖) ≤
      Real.sqrt (2 + 4 * gammaConst β μ) * (Finset.univ.sup' Finset.univ_nonempty fun j ↦
          max |deltaProd η (eigPlus β (svdSigma hm D j))|
            |deltaProd η (eigMinus β (svdSigma hm D j))|) :=
    Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
      (opNorm_orderedMatProd_blockB_le η hμ (hσ i) hβ).trans
        (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j : Fin m ↦
          max |deltaProd η (eigPlus β (svdSigma hm D j))|
            |deltaProd η (eigMinus β (svdSigma hm D j))|) (Finset.mem_univ i))
          (Real.sqrt_nonneg _))
  exact (orderedMatProd_sub_smul_updateM_mulVec_norm_le hm β hD η v hv).trans
    (mul_le_mul_of_nonneg_right hsup (euclidNorm_nonneg v))

/-- Interval supremum form of `eq_gamma_upper_bound` for `σ_i ∈ [μ, L]`:
`‖Γ v‖₂ ≤ √(2 + 4 γ(β, μ)) * sup_{λ ∈ [λ₋(β, L), λ₊(β, L)]} |∏ (1 - η_t λ)| * ‖v‖₂`. -/
theorem eq_gamma_upper_bound_interval {T m n : ℕ} (hm_pos : 1 ≤ m) (hm : m ≤ n) {β μ L : ℝ}
    {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (hμ : 0 < μ)
    (hσ : ∀ i : Fin m, svdSigma hm D i ∈ Set.Icc μ L) (hβ : 2 / μ < β) (η : Fin T → ℝ)
    (v : Fin n ⊕ Fin m → ℝ)
    (hv : ∀ j : Fin (n - m), (svdBlockQ hm D).col (Sum.inr j) ⬝ᵥ v = 0) :
    euclidNorm ((orderedMatProd fun t : Fin T ↦ 1 - η t • updateM A β) *ᵥ v) ≤
      Real.sqrt (2 + 4 * gammaConst β μ) *
        (sSup ((fun lam ↦ |deltaProd η lam|) '' Set.Icc (eigMinus β L) (eigPlus β L))) *
        euclidNorm v := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  have hbdd : BddAbove ((fun lam ↦ |deltaProd η lam|) '' Set.Icc (eigMinus β L) (eigPlus β L)) := by
    have hcont : Continuous (fun lam : ℝ ↦ |deltaProd η lam|) := by
      simp_rw [deltaProd_eq_eval_stepsizeProdPoly]
      exact continuous_abs.comp (stepsizeProdPoly T η).continuous
    exact (isCompact_Icc.image hcont).bddAbove
  have hsup_le : (Finset.univ.sup' hne fun i ↦ max |deltaProd η (eigPlus β (svdSigma hm D i))|
        |deltaProd η (eigMinus β (svdSigma hm D i))|) ≤
      sSup ((fun lam ↦ |deltaProd η lam|) '' Set.Icc (eigMinus β L) (eigPlus β L)) := by
    refine Finset.sup'_le hne _ fun i _ ↦ ?_
    have hσi : 0 < svdSigma hm D i := lt_of_lt_of_le hμ (hσ i).1
    have hβi : 2 / svdSigma hm D i < β :=
      lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_two hμ (hσ i).1) hβ
    have hpm := (eigMinus_lt_eigPlus hσi hβi).le
    exact max_le (le_csSup hbdd ⟨_, ⟨(eigMinus_le_of_mem_Icc hμ hβ (hσ i)).trans hpm,
        eigPlus_le_of_mem_Icc hμ hβ (hσ i)⟩, rfl⟩)
      (le_csSup hbdd ⟨_, ⟨eigMinus_le_of_mem_Icc hμ hβ (hσ i),
        hpm.trans (eigPlus_le_of_mem_Icc hμ hβ (hσ i))⟩, rfl⟩)
  exact (eq_gamma_upper_bound hm_pos hm hD hμ (fun i ↦ (hσ i).1) hβ η v hv).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsup_le (Real.sqrt_nonneg _))
      (euclidNorm_nonneg v))

/-- Distance-to-KKT-set corollary (`dist(z^T, Z^*) ≤ √(2 + 4 γ(β, μ)) * sup |δ| * dist(z^0, Z^*)`)
when `z^T - z^* = Γ *ᵥ (z^0 - z^*)` where `z^* = kktClosestProj D z₀ z^0`. -/
theorem eq_gamma_upper_bound_dist_kkt {T m n : ℕ} (hm_pos : 1 ≤ m) (hm : m ≤ n) {β μ L : ℝ}
    {c : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {D : Matrix.FullSVD m n}
    (hD : D.IsFullSVD A) (hμ : 0 < μ) (hσ : ∀ i : Fin m, svdSigma hm D i ∈ Set.Icc μ L)
    (hβ : 2 / μ < β) (η : Fin T → ℝ) {z₀ z_init : (Fin n → ℝ) × (Fin m → ℝ)}
    (hkkt₀ : IsEqKKTSol c A b z₀.1 z₀.2) :
    let z_star := kktClosestProj D z₀ z_init
    let z_end := (orderedMatProd fun t : Fin T ↦ 1 - η t • updateM A β) *ᵥ
      (Sum.elim z_init.1 z_init.2 - Sum.elim z_star.1 z_star.2) + Sum.elim z_star.1 z_star.2
    euclidDist z_end (eqKKTSet c A b) ≤
      Real.sqrt (2 + 4 * gammaConst β μ) *
        (sSup ((fun lam ↦ |deltaProd η lam|) '' Set.Icc (eigMinus β L) (eigPlus β L))) *
        euclidDist (Sum.elim z_init.1 z_init.2) (eqKKTSet c A b) := by
  dsimp only
  set z_star := kktClosestProj D z₀ z_init
  set Γ := orderedMatProd fun t : Fin T ↦ 1 - η t • updateM A β
  set v := Sum.elim z_init.1 z_init.2 - Sum.elim z_star.1 z_star.2
  have hmem : Sum.elim z_star.1 z_star.2 ∈ eqKKTSet c A b :=
    sum_elim_mem_eqKKTSet_iff.mpr (kktClosestProj_isEqKKTSol hm hD hkkt₀ z_init)
  have hdist_end : euclidDist (Γ *ᵥ v + Sum.elim z_star.1 z_star.2) (eqKKTSet c A b) ≤
      euclidNorm (Γ *ᵥ v) := by
    simpa [add_sub_cancel_right] using
      euclidDist_le_of_mem (z := Γ *ᵥ v + Sum.elim z_star.1 z_star.2) hmem
  rw [euclidDist_eqKKTSet_eq hm hD (fun i ↦ lt_of_lt_of_le hμ (hσ i).1) hkkt₀ z_init]
  exact hdist_end.trans (eq_gamma_upper_bound_interval hm_pos hm hD hμ hσ hβ η v
    (kktClosestProj_sub_orth_null hm hD z₀ z_init))

end GammaNormBound

end Papers.arxiv_2412_21068
