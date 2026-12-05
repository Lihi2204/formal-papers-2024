module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camille Castera, Peter Ochs, "From Learning
   to Optimize to Learning Optimization Algorithms", arXiv:2405.18222 (v1),
   https://arxiv.org/abs/2405.18222v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Variational Derivation and Equivariance of the Generalized BFGS Update

This module formalizes the variational derivation and equivariance properties of the
generalized quasi-Newton inverse-Hessian update used in the learned BFGS algorithm of
Castera and Ochs (arXiv:2405.18222v1).

## Main declarations

* `Papers.arxiv_2405_18222.weightedFrobNormSq`: squared weighted Frobenius norm
  `‖CFC.sqrt W * A * CFC.sqrt W‖ ^ 2` (`_def`, `_nonneg`, `_eq_zero_iff`,
  `_pos_of_ne_zero`, `_eq_trace_mul`, `_eq_trace_mul_of_isSymm`).
* `Papers.arxiv_2405_18222.genBFGSResidual`, `Papers.arxiv_2405_18222.genBFGSUpdate`:
  secant residual `d - Bprev *ᵥ dg` and rank-two generalized BFGS update (`_def`,
  `@[simp, grind =]` `_apply`).
* Symmetry, secant equation, and specialization to standard inverse BFGS:
  `isSymm_genBFGSUpdate`, `genBFGSUpdate_mulVec_eq`, `genBFGSUpdate_mulVec`,
  `genBFGSUpdate_eq_bfgsInvUpdate`.
* Orthogonal, permutation, geometric-scaling, and function-scaling equivariance identities:
  `dotProduct_orth_mulVec`, `permMatrix_mem_orthogonalGroup`, `genBFGSResidual_orth_conj`,
  `genBFGSResidual_perm_conj`, `genBFGSResidual_smul_geom`, `genBFGSResidual_smul_func`,
  `genBFGSUpdate_orth_conj`, `genBFGSUpdate_perm_conj`, `genBFGSUpdate_smul_geom`,
  `genBFGSUpdate_smul_func`.
* Variational optimality and uniqueness: `variational_genBFGSUpdate_pythagoras`,
  `variational_genBFGSUpdate_minimal`, `variational_genBFGSUpdate_unique`, and the concrete
  `Fin 2` non-vacuity witness `exists_finTwo_variational_genBFGSUpdate_witness`.

## Source correspondence

Anchored to `arxiv.tex`:
* `sec::variational` and `eq::BFGSprob`: `weightedFrobNormSq`,
  `variational_genBFGSUpdate_pythagoras`, `variational_genBFGSUpdate_minimal`,
  `variational_genBFGSUpdate_unique`.
* `eq::genBFGSupdate`: `genBFGSResidual`, `genBFGSUpdate`, `isSymm_genBFGSUpdate`,
  `genBFGSUpdate_mulVec`, `genBFGSUpdate_eq_bfgsInvUpdate`.
* `app:proofPrinc`: `dotProduct_orth_mulVec`, `permMatrix_mem_orthogonalGroup`,
  `genBFGSResidual_orth_conj`, `genBFGSResidual_perm_conj`, `genBFGSResidual_smul_geom`,
  `genBFGSResidual_smul_func`, `genBFGSUpdate_orth_conj`, `genBFGSUpdate_perm_conj`,
  `genBFGSUpdate_smul_geom`, `genBFGSUpdate_smul_func`.
-/

@[expose] public section

namespace Papers.arxiv_2405_18222

open Matrix

/-! ### Weighted Frobenius Norm Squared -/

section WeightedFrobenius

open scoped MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

/-- Squared `W`-weighted Frobenius norm `‖W^{1/2} A W^{1/2}‖_F^2`, defined via the continuous
functional calculus square root `CFC.sqrt W` and the matrix Frobenius norm. -/
noncomputable def weightedFrobNormSq {n : ℕ} (W A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖CFC.sqrt W * A * CFC.sqrt W‖ ^ 2

/-- Definitional unfolding of `weightedFrobNormSq`. -/
theorem weightedFrobNormSq_def {n : ℕ} (W A : Matrix (Fin n) (Fin n) ℝ) :
    weightedFrobNormSq W A = ‖CFC.sqrt W * A * CFC.sqrt W‖ ^ 2 := rfl

/-- Nonnegativity of `weightedFrobNormSq`. -/
theorem weightedFrobNormSq_nonneg {n : ℕ} (W A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ weightedFrobNormSq W A :=
  sq_nonneg _

private lemma cfc_sqrt_isSymm {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    (CFC.sqrt W).IsSymm := by
  have hh : (CFC.sqrt W).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg W)).isHermitian
  exact hh.isSymm

private lemma cfc_sqrt_det_ne_zero {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosDef) :
    (CFC.sqrt W).det ≠ 0 := by
  have hsq : CFC.sqrt W * CFC.sqrt W = W := CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg
  intro h0
  have hpos := hW.det_pos
  rw [← hsq, Matrix.det_mul, h0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma cfc_sqrt_mul_inv {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosDef) :
    CFC.sqrt W * (CFC.sqrt W)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv (CFC.sqrt W) (isUnit_iff_ne_zero.mpr (cfc_sqrt_det_ne_zero hW))

private lemma cfc_sqrt_inv_mul {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosDef) :
    (CFC.sqrt W)⁻¹ * CFC.sqrt W = 1 :=
  Matrix.nonsing_inv_mul (CFC.sqrt W) (isUnit_iff_ne_zero.mpr (cfc_sqrt_det_ne_zero hW))

private lemma cfc_sqrt_inv_mul_inv {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosDef) :
    (CFC.sqrt W)⁻¹ * (CFC.sqrt W)⁻¹ = W⁻¹ := by
  rw [hW.posSemidef.inv_sqrt, CFC.sqrt_mul_sqrt_self W⁻¹ hW.inv.posSemidef.nonneg]

/-- Definiteness of `weightedFrobNormSq` when `W` is positive definite. -/
theorem weightedFrobNormSq_eq_zero_iff {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosDef) (A : Matrix (Fin n) (Fin n) ℝ) :
    weightedFrobNormSq W A = 0 ↔ A = 0 := by
  rw [weightedFrobNormSq_def, sq_eq_zero_iff, norm_eq_zero]
  constructor
  · intro h
    have hinv := congrArg (fun M ↦ (CFC.sqrt W)⁻¹ * M * (CFC.sqrt W)⁻¹) h
    simp only [Matrix.mul_zero, Matrix.zero_mul] at hinv
    have h1 : (CFC.sqrt W)⁻¹ * (CFC.sqrt W * A * CFC.sqrt W) * (CFC.sqrt W)⁻¹ = A := by
      calc (CFC.sqrt W)⁻¹ * (CFC.sqrt W * A * CFC.sqrt W) * (CFC.sqrt W)⁻¹
          = ((CFC.sqrt W)⁻¹ * CFC.sqrt W) * A * (CFC.sqrt W * (CFC.sqrt W)⁻¹) := by
              simp only [Matrix.mul_assoc]
        _ = 1 * A * 1 := by rw [cfc_sqrt_inv_mul hW, cfc_sqrt_mul_inv hW]
        _ = A := by rw [Matrix.one_mul, Matrix.mul_one]
    rwa [h1] at hinv
  · rintro rfl
    simp

/-- Strict positivity of `weightedFrobNormSq` for nonzero matrices when `W` is positive definite. -/
theorem weightedFrobNormSq_pos_of_ne_zero {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosDef) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ≠ 0) :
    0 < weightedFrobNormSq W A :=
  lt_of_le_of_ne (weightedFrobNormSq_nonneg W A)
    (fun h ↦ hA ((weightedFrobNormSq_eq_zero_iff hW A).mp h.symm))

/-- Trace identity for `weightedFrobNormSq` when `W` is positive semidefinite:
`weightedFrobNormSq W A = (W * Aᵀ * W * A).trace`. -/
theorem weightedFrobNormSq_eq_trace_mul {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosSemidef) (A : Matrix (Fin n) (Fin n) ℝ) :
    weightedFrobNormSq W A = (W * Aᵀ * W * A).trace := by
  set S := CFC.sqrt W
  have hS_sym : Sᵀ = S := (cfc_sqrt_isSymm W).eq
  have hS_sq : S * S = W := CFC.sqrt_mul_sqrt_self W hW.nonneg
  rw [weightedFrobNormSq_def, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hmul : (S * A * S)ᵀ * (S * A * S) = S * (Aᵀ * (S * S) * A) * S := by
    simp only [Matrix.transpose_mul, hS_sym, Matrix.mul_assoc]
  rw [hmul, hS_sq, Matrix.trace_mul_cycle, hS_sq]
  simp only [Matrix.mul_assoc]

/-- Trace identity for `weightedFrobNormSq` when `W` is positive semidefinite and `A` is
symmetric: `weightedFrobNormSq W A = (W * A * W * A).trace`. -/
theorem weightedFrobNormSq_eq_trace_mul_of_isSymm {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosSemidef) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    weightedFrobNormSq W A = (W * A * W * A).trace := by
  rw [weightedFrobNormSq_eq_trace_mul hW A, hA.eq]

end WeightedFrobenius

/-! ### Generalized Variational BFGS Update -/

section GenBFGS

/-- Secant residual `d - Bprev *ᵥ dg` for a previous inverse-Hessian approximation `Bprev`,
gradient difference `dg`, and step `d`. -/
noncomputable def genBFGSResidual {n : ℕ} (Bprev : Matrix (Fin n) (Fin n) ℝ)
    (dg d : Fin n → ℝ) : Fin n → ℝ :=
  d - Bprev *ᵥ dg

/-- Definitional unfolding of `genBFGSResidual`. -/
theorem genBFGSResidual_def {n : ℕ} (Bprev : Matrix (Fin n) (Fin n) ℝ)
    (dg d : Fin n → ℝ) :
    genBFGSResidual Bprev dg d = d - Bprev *ᵥ dg := rfl

@[simp, grind =]
theorem genBFGSResidual_apply {n : ℕ} (Bprev : Matrix (Fin n) (Fin n) ℝ)
    (dg d : Fin n → ℝ) (i : Fin n) :
    genBFGSResidual Bprev dg d i = d i - (Bprev *ᵥ dg) i := rfl

/-- Generalized variational BFGS rank-two update:
`Bprev + ρ • (r ⊗ y + y ⊗ r - α • (y ⊗ y))`, where `r = d - Bprev *ᵥ dg`,
`ρ = 1 / (dg ⬝ᵥ y)`, and `α = (dg ⬝ᵥ r) / (dg ⬝ᵥ y)`. -/
noncomputable def genBFGSUpdate {n : ℕ} (Bprev : Matrix (Fin n) (Fin n) ℝ)
    (dg d y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let r := genBFGSResidual Bprev dg d
  let ρ := 1 / (dg ⬝ᵥ y)
  let α := (dg ⬝ᵥ r) / (dg ⬝ᵥ y)
  Bprev + ρ • (Matrix.vecMulVec r y + Matrix.vecMulVec y r - α • Matrix.vecMulVec y y)

/-- Definitional unfolding of `genBFGSUpdate`. -/
theorem genBFGSUpdate_def {n : ℕ} (Bprev : Matrix (Fin n) (Fin n) ℝ)
    (dg d y : Fin n → ℝ) :
    genBFGSUpdate Bprev dg d y =
      let r := genBFGSResidual Bprev dg d
      let ρ := 1 / (dg ⬝ᵥ y)
      let α := (dg ⬝ᵥ r) / (dg ⬝ᵥ y)
      Bprev + ρ • (Matrix.vecMulVec r y + Matrix.vecMulVec y r - α • Matrix.vecMulVec y y) := rfl

@[simp, grind =]
theorem genBFGSUpdate_apply {n : ℕ} (Bprev : Matrix (Fin n) (Fin n) ℝ)
    (dg d y : Fin n → ℝ) (i j : Fin n) :
    genBFGSUpdate Bprev dg d y i j =
      Bprev i j + (1 / (dg ⬝ᵥ y)) *
        ((d i - (Bprev *ᵥ dg) i) * y j + y i * (d j - (Bprev *ᵥ dg) j) -
          ((dg ⬝ᵥ (d - Bprev *ᵥ dg)) / (dg ⬝ᵥ y)) * (y i * y j)) := rfl

/-- Symmetry preservation of `genBFGSUpdate`. -/
theorem isSymm_genBFGSUpdate {n : ℕ} {Bprev : Matrix (Fin n) (Fin n) ℝ}
    (hBprev : Bprev.IsSymm) (dg d y : Fin n → ℝ) :
    (genBFGSUpdate Bprev dg d y).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by
    simp only [genBFGSUpdate_apply, hBprev.apply]
    ring

/-- Matrix-vector action of `genBFGSUpdate`. -/
theorem genBFGSUpdate_mulVec_eq {n : ℕ} (Bprev : Matrix (Fin n) (Fin n) ℝ)
    (dg d y v : Fin n → ℝ) :
    genBFGSUpdate Bprev dg d y *ᵥ v =
      Bprev *ᵥ v + ((y ⬝ᵥ v) / (dg ⬝ᵥ y)) • genBFGSResidual Bprev dg d +
        (((genBFGSResidual Bprev dg d ⬝ᵥ v) -
          ((dg ⬝ᵥ genBFGSResidual Bprev dg d) * (y ⬝ᵥ v)) / (dg ⬝ᵥ y)) /
          (dg ⬝ᵥ y)) • y := by
  rw [genBFGSUpdate_def]
  set r := genBFGSResidual Bprev dg d
  set ρ := 1 / (dg ⬝ᵥ y)
  set α := (dg ⬝ᵥ r) / (dg ⬝ᵥ y)
  rw [add_mulVec, smul_mulVec, sub_mulVec, add_mulVec, smul_mulVec,
    vecMulVec_mulVec, vecMulVec_mulVec, vecMulVec_mulVec,
    op_smul_eq_smul, op_smul_eq_smul, op_smul_eq_smul,
    smul_sub, smul_add, smul_smul, smul_smul, smul_smul]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ρ, one_div]
  ring

/-- Secant equation for `genBFGSUpdate`: when `dg ⬝ᵥ y ≠ 0`,
`genBFGSUpdate Bprev dg d y *ᵥ dg = d`. -/
theorem genBFGSUpdate_mulVec {n : ℕ} {Bprev : Matrix (Fin n) (Fin n) ℝ}
    {dg d y : Fin n → ℝ} (hdgy : dg ⬝ᵥ y ≠ 0) :
    genBFGSUpdate Bprev dg d y *ᵥ dg = d := by
  rw [genBFGSUpdate_mulVec_eq, dotProduct_comm y dg, div_self hdgy, one_smul,
    dotProduct_comm (genBFGSResidual Bprev dg d) dg,
    mul_div_cancel_right₀ _ hdgy, sub_self, zero_div, zero_smul, add_zero,
    genBFGSResidual_def, add_sub_cancel]

/-- Bridge between the generalized variational BFGS update with `y = d` and the standard inverse
BFGS update `Optimization.bfgsInvUpdate` for symmetric `Bprev`. -/
theorem genBFGSUpdate_eq_bfgsInvUpdate {n : ℕ} {Bprev : Matrix (Fin n) (Fin n) ℝ}
    (hBprev : Bprev.IsSymm) (dg d : Fin n → ℝ) :
    genBFGSUpdate Bprev dg d d = Optimization.bfgsInvUpdate Bprev d dg := by
  have hvecMul : dg ᵥ* Bprev = Bprev *ᵥ dg := by
    rw [← Matrix.mulVec_transpose, hBprev.eq]
  ext i j
  simp only [genBFGSUpdate_apply, Optimization.bfgsInvUpdate_apply, hvecMul]
  by_cases hs : dg ⬝ᵥ d = 0
  · simp [hs]
  · rw [dotProduct_sub]
    field_simp [hs]
    ring

end GenBFGS

/-! ### Equivariance and Scaling Identities -/

section Equivariance

/-- Inner product invariance under an orthogonal matrix `P ∈ orthogonalGroup (Fin n) ℝ`. -/
theorem dotProduct_orth_mulVec {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) (u v : Fin n → ℝ) :
    (P *ᵥ u) ⬝ᵥ (P *ᵥ v) = u ⬝ᵥ v := by
  have hPtP : Pᵀ * P = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hP
  calc (P *ᵥ u) ⬝ᵥ (P *ᵥ v)
      = (u ᵥ* Pᵀ) ⬝ᵥ (P *ᵥ v) := by rw [Matrix.vecMul_transpose]
    _ = u ⬝ᵥ (Pᵀ *ᵥ (P *ᵥ v)) := (Matrix.dotProduct_mulVec u Pᵀ (P *ᵥ v)).symm
    _ = u ⬝ᵥ ((Pᵀ * P) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
    _ = u ⬝ᵥ v := by rw [hPtP, Matrix.one_mulVec]

/-- Rank-one outer product transformation under an orthogonal matrix `P`. -/
private lemma vecMulVec_orth_mulVec {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    Matrix.vecMulVec (P *ᵥ u) (P *ᵥ v) = P * Matrix.vecMulVec u v * Pᵀ := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

/-- Conjugation by an orthogonal matrix preserves `genBFGSResidual` equivariantly. -/
theorem genBFGSResidual_orth_conj {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (Bprev : Matrix (Fin n) (Fin n) ℝ) (dg d : Fin n → ℝ) :
    genBFGSResidual (P * Bprev * Pᵀ) (P *ᵥ dg) (P *ᵥ d) =
      P *ᵥ genBFGSResidual Bprev dg d := by
  have hPtP : Pᵀ * P = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hP
  rw [genBFGSResidual_def, genBFGSResidual_def, Matrix.mulVec_mulVec,
    Matrix.mul_assoc (P * Bprev) Pᵀ P, hPtP, Matrix.mul_one, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_sub]

/-- Every permutation matrix belongs to the real orthogonal group. -/
theorem permMatrix_mem_orthogonalGroup {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.permMatrix ℝ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul,
    inv_mul_cancel, Matrix.permMatrix_one]

/-- Conjugation by a permutation matrix preserves `genBFGSResidual` equivariantly. -/
theorem genBFGSResidual_perm_conj {n : ℕ} (σ : Equiv.Perm (Fin n))
    (Bprev : Matrix (Fin n) (Fin n) ℝ) (dg d : Fin n → ℝ) :
    genBFGSResidual (σ.permMatrix ℝ * Bprev * (σ.permMatrix ℝ)ᵀ)
      (σ.permMatrix ℝ *ᵥ dg) (σ.permMatrix ℝ *ᵥ d) =
      σ.permMatrix ℝ *ᵥ genBFGSResidual Bprev dg d :=
  genBFGSResidual_orth_conj (permMatrix_mem_orthogonalGroup σ) Bprev dg d

/-- Geometric rescaling equivariance of `genBFGSResidual`. -/
theorem genBFGSResidual_smul_geom {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (Bprev : Matrix (Fin n) (Fin n) ℝ) (dg d : Fin n → ℝ) :
    genBFGSResidual (c ^ 2 • Bprev) (c⁻¹ • dg) (c • d) =
      c • genBFGSResidual Bprev dg d := by
  simp only [genBFGSResidual_def, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]
  rw [show c⁻¹ * c ^ 2 = c by field_simp [hc], smul_sub]

/-- Function rescaling invariance of `genBFGSResidual`. -/
theorem genBFGSResidual_smul_func {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (Bprev : Matrix (Fin n) (Fin n) ℝ) (dg d : Fin n → ℝ) :
    genBFGSResidual (c⁻¹ • Bprev) (c • dg) d = genBFGSResidual Bprev dg d := by
  simp only [genBFGSResidual_def, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
    mul_inv_cancel₀ hc, one_smul]

/-- Orthogonal equivariance of `genBFGSUpdate`. -/
theorem genBFGSUpdate_orth_conj {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (Bprev : Matrix (Fin n) (Fin n) ℝ) (dg d y : Fin n → ℝ) :
    genBFGSUpdate (P * Bprev * Pᵀ) (P *ᵥ dg) (P *ᵥ d) (P *ᵥ y) =
      P * genBFGSUpdate Bprev dg d y * Pᵀ := by
  rw [genBFGSUpdate_def, genBFGSUpdate_def]
  dsimp only
  rw [genBFGSResidual_orth_conj hP Bprev dg d,
    dotProduct_orth_mulVec hP dg y,
    dotProduct_orth_mulVec hP dg (genBFGSResidual Bprev dg d),
    vecMulVec_orth_mulVec P (genBFGSResidual Bprev dg d) y,
    vecMulVec_orth_mulVec P y (genBFGSResidual Bprev dg d),
    vecMulVec_orth_mulVec P y y]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Permutation equivariance of `genBFGSUpdate`. -/
theorem genBFGSUpdate_perm_conj {n : ℕ} (σ : Equiv.Perm (Fin n))
    (Bprev : Matrix (Fin n) (Fin n) ℝ) (dg d y : Fin n → ℝ) :
    genBFGSUpdate (σ.permMatrix ℝ * Bprev * (σ.permMatrix ℝ)ᵀ)
      (σ.permMatrix ℝ *ᵥ dg) (σ.permMatrix ℝ *ᵥ d) (σ.permMatrix ℝ *ᵥ y) =
      σ.permMatrix ℝ * genBFGSUpdate Bprev dg d y * (σ.permMatrix ℝ)ᵀ :=
  genBFGSUpdate_orth_conj (permMatrix_mem_orthogonalGroup σ) Bprev dg d y

/-- Geometric rescaling equivariance of `genBFGSUpdate`. -/
theorem genBFGSUpdate_smul_geom {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (Bprev : Matrix (Fin n) (Fin n) ℝ) (dg d y : Fin n → ℝ) :
    genBFGSUpdate (c ^ 2 • Bprev) (c⁻¹ • dg) (c • d) (c • y) =
      c ^ 2 • genBFGSUpdate Bprev dg d y := by
  rw [genBFGSUpdate_def, genBFGSUpdate_def]
  dsimp only
  rw [genBFGSResidual_smul_geom hc Bprev dg d]
  have hdot1 : (c⁻¹ • dg) ⬝ᵥ (c • y) = dg ⬝ᵥ y := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hc, one_mul]
  have hdot2 : (c⁻¹ • dg) ⬝ᵥ (c • genBFGSResidual Bprev dg d) =
      dg ⬝ᵥ genBFGSResidual Bprev dg d := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hc, one_mul]
  rw [hdot1, hdot2,
    Matrix.smul_vecMulVec, Matrix.vecMulVec_smul,
    Matrix.smul_vecMulVec, Matrix.vecMulVec_smul,
    Matrix.smul_vecMulVec, Matrix.vecMulVec_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  ring

/-- Function rescaling equivariance of `genBFGSUpdate`. -/
theorem genBFGSUpdate_smul_func {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (Bprev : Matrix (Fin n) (Fin n) ℝ) (dg d y : Fin n → ℝ) :
    genBFGSUpdate (c⁻¹ • Bprev) (c • dg) d y =
      c⁻¹ • genBFGSUpdate Bprev dg d y := by
  rw [genBFGSUpdate_def, genBFGSUpdate_def]
  dsimp only
  rw [genBFGSResidual_smul_func hc Bprev dg d]
  set r := genBFGSResidual Bprev dg d
  by_cases hdy : dg ⬝ᵥ y = 0
  · have hcdy : (c • dg) ⬝ᵥ y = 0 := by rw [smul_dotProduct, smul_eq_mul, hdy, mul_zero]
    simp only [hdy, hcdy, div_zero, zero_smul, add_zero]
  · have hcdy : (c • dg) ⬝ᵥ y ≠ 0 := by
      rw [smul_dotProduct, smul_eq_mul]
      exact mul_ne_zero hc hdy
    have hρ : 1 / ((c • dg) ⬝ᵥ y) = c⁻¹ * (1 / (dg ⬝ᵥ y)) := by
      rw [smul_dotProduct, smul_eq_mul]
      field_simp [hc, hdy]
    have hα : ((c • dg) ⬝ᵥ r) / ((c • dg) ⬝ᵥ y) = (dg ⬝ᵥ r) / (dg ⬝ᵥ y) := by
      rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      field_simp [hc, hdy]
    rw [hρ, hα, ← smul_smul, smul_add]

end Equivariance

/-! ### Variational Optimality and Uniqueness -/

section Variational

open scoped MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

private lemma frobenius_real_inner_vecMulVec {n : ℕ} (a b : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    ⟪Matrix.vecMulVec a b, M⟫_ℝ = a ⬝ᵥ (M *ᵥ b) := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Variational Pythagorean identity** for `genBFGSUpdate`:
for `W.PosDef`, `Bprev.IsSymm`, `dg ≠ 0`, `y := W⁻¹ *ᵥ dg`, and
`Bstar := genBFGSUpdate Bprev dg d y`, every symmetric matrix `B` satisfying `B *ᵥ dg = d`
obeys `‖B - Bprev‖_W² = ‖Bstar - Bprev‖_W² + ‖B - Bstar‖_W²`. -/
theorem variational_genBFGSUpdate_pythagoras {n : ℕ}
    {W Bprev : Matrix (Fin n) (Fin n) ℝ} {dg d : Fin n → ℝ}
    (hW : W.PosDef) (hBprev : Bprev.IsSymm) (hdg : dg ≠ 0)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) (hBsec : B *ᵥ dg = d) :
    let y := W⁻¹ *ᵥ dg
    let Bstar := genBFGSUpdate Bprev dg d y
    weightedFrobNormSq W (B - Bprev) =
      weightedFrobNormSq W (Bstar - Bprev) + weightedFrobNormSq W (B - Bstar) := by
  intro y Bstar
  set S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt W
  have hS_symm : S.IsSymm := cfc_sqrt_isSymm W
  have hS_mul_inv : S * S⁻¹ = 1 := cfc_sqrt_mul_inv hW
  have hS_inv_mul_inv : S⁻¹ * S⁻¹ = W⁻¹ := cfc_sqrt_inv_mul_inv hW
  have hy_pos : 0 < dg ⬝ᵥ y := by
    simpa only [star_trivial] using hW.inv.dotProduct_mulVec_pos hdg
  have hBstar_symm : Bstar.IsSymm := isSymm_genBFGSUpdate hBprev dg d y
  have hBstar_sec : Bstar *ᵥ dg = d := genBFGSUpdate_mulVec hy_pos.ne'
  set u : Fin n → ℝ := S⁻¹ *ᵥ dg
  set r : Fin n → ℝ := genBFGSResidual Bprev dg d
  set r0 : Fin n → ℝ := S *ᵥ r
  set E : Matrix (Fin n) (Fin n) ℝ := S * (B - Bprev) * S
  set Estar : Matrix (Fin n) (Fin n) ℝ := S * (Bstar - Bprev) * S
  set ΔE : Matrix (Fin n) (Fin n) ℝ := S * (B - Bstar) * S
  have hE_eq : E = Estar + ΔE := by
    simp only [E, Estar, ΔE, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hSu : S *ᵥ u = dg := by
    rw [show S *ᵥ u = (S * S⁻¹) *ᵥ dg by simp only [u, Matrix.mulVec_mulVec],
      hS_mul_inv, Matrix.one_mulVec]
  have hSy : S *ᵥ y = u := by
    rw [show S *ᵥ y = (S * S⁻¹) *ᵥ (S⁻¹ *ᵥ dg) by
      simp only [y, ← hS_inv_mul_inv, Matrix.mulVec_mulVec, Matrix.mul_assoc],
      hS_mul_inv, Matrix.one_mulVec]
  have hΔE_symm : ΔE.IsSymm := by
    refine Matrix.IsSymm.ext fun i j ↦ ?_
    have h1 : ΔEᵀ = ΔE := by
      simp only [ΔE, Matrix.transpose_mul, Matrix.transpose_sub, hS_symm.eq, hB.eq, hBstar_symm.eq,
        Matrix.mul_assoc]
    rw [← Matrix.transpose_apply ΔE i j, h1]
  have hΔE_u : ΔE *ᵥ u = 0 := by
    calc ΔE *ᵥ u
        = S *ᵥ ((B - Bstar) *ᵥ (S *ᵥ u)) := by
            simp only [ΔE, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = S *ᵥ ((B - Bstar) *ᵥ dg) := by rw [hSu]
      _ = S *ᵥ (B *ᵥ dg - Bstar *ᵥ dg) := by rw [Matrix.sub_mulVec]
      _ = S *ᵥ (d - d) := by rw [hBsec, hBstar_sec]
      _ = 0 := by rw [sub_self, Matrix.mulVec_zero]
  have hS_vec : ∀ a b : Fin n → ℝ, S * Matrix.vecMulVec a b * S =
      Matrix.vecMulVec (S *ᵥ a) (S *ᵥ b) := fun a b ↦ by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, hS_symm.eq]
  have hEstar_eq : Estar =
      (1 / (dg ⬝ᵥ y)) • (Matrix.vecMulVec r0 u + Matrix.vecMulVec u r0 -
        ((dg ⬝ᵥ r) / (dg ⬝ᵥ y)) • Matrix.vecMulVec u u) := by
    simp only [Estar, Bstar, genBFGSUpdate_def, add_sub_cancel_left]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      hS_vec r y, hS_vec y r, hS_vec y y, hSy]
  have hinner_zero : ⟪Estar, ΔE⟫_ℝ = 0 := by
    rw [hEstar_eq, Matrix.frobenius_inner_smul_left, inner_sub_left, inner_add_left,
      Matrix.frobenius_inner_smul_left, frobenius_real_inner_vecMulVec,
      frobenius_real_inner_vecMulVec, frobenius_real_inner_vecMulVec]
    have hsym_dot : u ⬝ᵥ (ΔE *ᵥ r0) = r0 ⬝ᵥ (ΔE *ᵥ u) := by
      rw [dotProduct_comm, ← hΔE_symm.dotProduct_mulVec_comm, dotProduct_comm]
    rw [hsym_dot, hΔE_u]
    simp only [dotProduct_zero, starRingEnd_apply, star_trivial, add_zero, mul_zero, sub_self]
  have hinner_zero' : ⟪ΔE, Estar⟫_ℝ = 0 := by
    rw [real_inner_comm, hinner_zero]
  rw [weightedFrobNormSq_def, weightedFrobNormSq_def, weightedFrobNormSq_def]
  change ‖E‖ ^ 2 = ‖Estar‖ ^ 2 + ‖ΔE‖ ^ 2
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    hE_eq, inner_add_left, inner_add_right, inner_add_right,
    hinner_zero, hinner_zero', add_zero, zero_add]

/-- **Variational optimality** of `genBFGSUpdate`:
for `W.PosDef`, `Bprev.IsSymm`, `dg ≠ 0`, `y := W⁻¹ *ᵥ dg`, and
`Bstar := genBFGSUpdate Bprev dg d y`, we have `0 < dg ⬝ᵥ y`, `Bstar` is symmetric and
satisfies the secant equation `Bstar *ᵥ dg = d`, and `Bstar` minimizes
`weightedFrobNormSq W (B - Bprev)` among all symmetric matrices `B` satisfying `B *ᵥ dg = d`. -/
theorem variational_genBFGSUpdate_minimal {n : ℕ}
    {W Bprev : Matrix (Fin n) (Fin n) ℝ} {dg d : Fin n → ℝ}
    (hW : W.PosDef) (hBprev : Bprev.IsSymm) (hdg : dg ≠ 0) :
    let y := W⁻¹ *ᵥ dg
    let Bstar := genBFGSUpdate Bprev dg d y
    0 < dg ⬝ᵥ y ∧ Bstar.IsSymm ∧ Bstar *ᵥ dg = d ∧
      ∀ B : Matrix (Fin n) (Fin n) ℝ, B.IsSymm → B *ᵥ dg = d →
        weightedFrobNormSq W (Bstar - Bprev) ≤ weightedFrobNormSq W (B - Bprev) := by
  intro y Bstar
  have hy_pos : 0 < dg ⬝ᵥ y := by
    simpa only [star_trivial] using hW.inv.dotProduct_mulVec_pos hdg
  refine ⟨hy_pos, isSymm_genBFGSUpdate hBprev dg d y, genBFGSUpdate_mulVec hy_pos.ne', ?_⟩
  intro B hB hBsec
  have hpyth := variational_genBFGSUpdate_pythagoras hW hBprev hdg hB hBsec
  linarith [weightedFrobNormSq_nonneg W (B - Bstar)]

/-- **Variational uniqueness** of `genBFGSUpdate`:
any symmetric matrix `B` satisfying `B *ᵥ dg = d` that achieves the same weighted Frobenius
distance from `Bprev` as `genBFGSUpdate Bprev dg d (W⁻¹ *ᵥ dg)` coincides with it. -/
theorem variational_genBFGSUpdate_unique {n : ℕ}
    {W Bprev : Matrix (Fin n) (Fin n) ℝ} {dg d : Fin n → ℝ}
    (hW : W.PosDef) (hBprev : Bprev.IsSymm) (hdg : dg ≠ 0)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) (hBsec : B *ᵥ dg = d)
    (hmin : weightedFrobNormSq W (B - Bprev) =
      weightedFrobNormSq W (genBFGSUpdate Bprev dg d (W⁻¹ *ᵥ dg) - Bprev)) :
    B = genBFGSUpdate Bprev dg d (W⁻¹ *ᵥ dg) := by
  have hpyth := variational_genBFGSUpdate_pythagoras hW hBprev hdg hB hBsec
  have hzero : weightedFrobNormSq W (B - genBFGSUpdate Bprev dg d (W⁻¹ *ᵥ dg)) = 0 := by
    linarith
  exact sub_eq_zero.mp ((weightedFrobNormSq_eq_zero_iff hW _).mp hzero)

end Variational

/-! ### Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete `Fin 2` non-vacuity witness with a non-diagonal positive definite weight matrix
`W = [[2, 1], [1, 2]]`, non-diagonal symmetric `Bprev = [[1, 1], [1, 3]]`, `dg = [1, 2]`,
`d = [5, 3]`, explicit `y = W⁻¹ *ᵥ dg = [0, 1]`, optimal update `Bstar = [[1, 2], [2, 1/2]]`,
and a distinct feasible symmetric competitor `B = [[3, 1], [1, 1]]` strictly further
from `Bprev`. -/
theorem exists_finTwo_variational_genBFGSUpdate_witness :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![ ![2, 1], ![1, 2] ]
    let Bprev : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![ ![1, 1], ![1, 3] ]
    let dg : Fin 2 → ℝ := ![1, 2]
    let d : Fin 2 → ℝ := ![5, 3]
    let y : Fin 2 → ℝ := W⁻¹ *ᵥ dg
    let Bstar : Matrix (Fin 2) (Fin 2) ℝ := genBFGSUpdate Bprev dg d y
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![ ![3, 1], ![1, 1] ]
    W 0 1 ≠ 0 ∧ W.PosDef ∧ Bprev.IsSymm ∧ dg ≠ 0 ∧
      y = ![0, 1] ∧ 0 < dg ⬝ᵥ y ∧
      Bstar = Matrix.of ![ ![1, 2], ![2, 1 / 2] ] ∧
      Bstar.IsSymm ∧ Bstar *ᵥ dg = d ∧
      B.IsSymm ∧ B *ᵥ dg = d ∧ B ≠ Bstar ∧
      weightedFrobNormSq W (B - Bprev) =
        weightedFrobNormSq W (Bstar - Bprev) + weightedFrobNormSq W (B - Bstar) ∧
      weightedFrobNormSq W (Bstar - Bprev) < weightedFrobNormSq W (B - Bprev) := by
  intro W Bprev dg d y Bstar B
  have hW_off : W 0 1 ≠ 0 := by simp [W]
  have hW_sym : W.IsSymm :=
    Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [W]
  have hW_pd : W.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hW_sym)
      fun x hx ↦ ?_
    have hquad : star x ⬝ᵥ (W *ᵥ x) = (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, W, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hquad]
    have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h])
    rcases hx01 with h0 | h1
    · positivity
    · positivity
  have hBprev_sym : Bprev.IsSymm :=
    Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Bprev]
  have hdg_ne : dg ≠ 0 := fun h ↦ by have h0 := congr_fun h 0; simp [dg] at h0
  have hy_eq : y = ![0, 1] := by
    have hWy : W *ᵥ ![0, 1] = dg := by
      ext i
      fin_cases i <;> simp [W, dg, mulVec, dotProduct, Fin.sum_univ_two]
    have hU : IsUnit W.det := isUnit_iff_ne_zero.mpr hW_pd.det_pos.ne'
    calc y = W⁻¹ *ᵥ (W *ᵥ ![0, 1]) := by rw [hWy]
      _ = (W⁻¹ * W) *ᵥ ![0, 1] := by rw [Matrix.mulVec_mulVec]
      _ = ![0, 1] := by rw [Matrix.nonsing_inv_mul W hU, Matrix.one_mulVec]
  have hdy_pos : 0 < dg ⬝ᵥ y := by
    rw [hy_eq]
    norm_num [dg, dotProduct, Fin.sum_univ_two]
  have hBstar_eq : Bstar = Matrix.of ![ ![1, 2], ![2, 1 / 2] ] := by
    change genBFGSUpdate Bprev dg d y = _
    rw [hy_eq]
    ext i j
    simp only [genBFGSUpdate_apply, dotProduct, mulVec, Fin.sum_univ_two,
      Bprev, dg, d, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    fin_cases i <;> fin_cases j <;> norm_num
  have hB_sym : B.IsSymm :=
    Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [B]
  have hB_sec : B *ᵥ dg = d := by
    ext i
    fin_cases i <;> norm_num [B, dg, d, mulVec, dotProduct, Fin.sum_univ_two]
  have hB_ne : B ≠ Bstar := by
    intro h
    have h00 := congr_arg (fun M ↦ M 0 0) h
    rw [hBstar_eq] at h00
    norm_num [B] at h00
  have hpyth := variational_genBFGSUpdate_pythagoras hW_pd hBprev_sym hdg_ne hB_sym hB_sec
  have hstrict : weightedFrobNormSq W (Bstar - Bprev) < weightedFrobNormSq W (B - Bprev) := by
    have hdiff_pos : 0 < weightedFrobNormSq W (B - Bstar) :=
      weightedFrobNormSq_pos_of_ne_zero hW_pd (sub_ne_zero.mpr hB_ne)
    linarith
  exact ⟨hW_off, hW_pd, hBprev_sym, hdg_ne, hy_eq, hdy_pos, hBstar_eq,
    isSymm_genBFGSUpdate hBprev_sym dg d y, genBFGSUpdate_mulVec hdy_pos.ne',
    hB_sym, hB_sec, hB_ne, hpyth, hstrict⟩

end Witness

end Papers.arxiv_2405_18222
