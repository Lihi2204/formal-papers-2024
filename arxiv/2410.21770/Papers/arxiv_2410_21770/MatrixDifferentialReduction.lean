module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brij Nandan Tripathi, Hanumant Singh
   Shekhawat, Seip Weiland, "Tensor-based empirical interpolation method and its application in
   model reduction", arXiv:2410.21770, https://arxiv.org/abs/2410.21770. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.LogLipschitz
public import Papers.arxiv_2410_21770.TensorProjectionError

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# TEIM Model Reduction for Semi-Linear Matrix and Vector Differential Equations

Formalization of Sections 4.2 and 4.3 of
Tripathi, Shekhawat, and Weiland,
*"Tensor-based empirical interpolation method and its application in model reduction"*
(`arXiv:2410.21770`):

1. **Semi-linear matrix differential equation, Galerkin projection, and TEIM reduction**:
   `fomMatrixRhs`, `galerkinMatrixRhs`, `galerkinMatrixRhs_eq_proj`, `teimReducedMatrixRhs`,
   `teimReducedMatrixRhs_eq_galerkin_teim`, `teimReducedMatrixRhs_exact_on_subspace`, and the
   continuous-time a priori Frobenius trajectory error bound
   `teim_matrix_ode_frobenius_error_bound`.
2. **Kronecker-sum vector differential equation and vectorized/matrix equivalence**:
   `kroneckerSystemMatrix`, `kroneckerSystemMatrix_mulVec_vec`, `vec_fomMatrixRhs`,
   `hasDerivAt_vec_fomMatrixSol`, `teimReducedVecRhs`, `kronecker_teimInterp_mulVec_vec`,
   `teimReducedVecRhs_eq_vec_teimReducedMatrixRhs`, and `hasDerivAt_vec_teimReducedMatrixSol`.

## Source correspondence

* Section 4.2, eqs. `\label{eq41}` & `\label{eqn5667}`:
  `fomMatrixRhs`, `galerkinMatrixRhs`, `galerkinMatrixRhs_eq_proj`, `teimReducedMatrixRhs`,
  `teimReducedMatrixRhs_eq_galerkin_teim`, `teimReducedMatrixRhs_exact_on_subspace`,
  `teim_matrix_ode_frobenius_error_bound`.
* Section 4.3, eqs. `\label{eq42}` & `\label{eq3}`:
  `kroneckerSystemMatrix`, `kroneckerSystemMatrix_mulVec_vec`, `vec_fomMatrixRhs`,
  `hasDerivAt_vec_fomMatrixSol`, `teimReducedVecRhs`, `kronecker_teimInterp_mulVec_vec`,
  `teimReducedVecRhs_eq_vec_teimReducedMatrixRhs`, `hasDerivAt_vec_teimReducedMatrixSol`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix
open scoped Kronecker Matrix

namespace Papers.arxiv_2410_21770

/-! ### 1. Semi-Linear Matrix ODE, Galerkin Projection, and TEIM-Reduced Matrix ODE -/

section MatrixODE

variable {nx ny k₁ k₂ m₁ m₂ : ℕ}

/-- Full-order semi-linear matrix differential equation right-hand side
`F_full(X, t) = A * X + X * B + F X t` (Section 4.2, eq. `\label{eq41}`).
-/
def fomMatrixRhs (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin ny) (Fin ny) ℝ)
    (F : Matrix (Fin nx) (Fin ny) ℝ → ℝ → Matrix (Fin nx) (Fin ny) ℝ)
    (X : Matrix (Fin nx) (Fin ny) ℝ) (t : ℝ) : Matrix (Fin nx) (Fin ny) ℝ :=
  A * X + X * B + F X t

/-- Definitional expansion of `fomMatrixRhs`. -/
theorem fomMatrixRhs_def (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin ny) (Fin ny) ℝ)
    (F : Matrix (Fin nx) (Fin ny) ℝ → ℝ → Matrix (Fin nx) (Fin ny) ℝ)
    (X : Matrix (Fin nx) (Fin ny) ℝ) (t : ℝ) :
    fomMatrixRhs A B F X t = A * X + X * B + F X t := rfl

/-- Entrywise evaluation of `fomMatrixRhs`. -/
@[simp, grind =]
theorem fomMatrixRhs_apply (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin ny) (Fin ny) ℝ)
    (F : Matrix (Fin nx) (Fin ny) ℝ → ℝ → Matrix (Fin nx) (Fin ny) ℝ)
    (X : Matrix (Fin nx) (Fin ny) ℝ) (t : ℝ) (i : Fin nx) (j : Fin ny) :
    fomMatrixRhs A B F X t i j = (A * X) i j + (X * B) i j + F X t i j := rfl

/-- Galerkin-projected matrix differential equation right-hand side on `Matrix (Fin k₁) (Fin k₂) ℝ`
(Section 4.2). -/
def galerkinMatrixRhs (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin ny) (Fin ny) ℝ)
    (F : Matrix (Fin nx) (Fin ny) ℝ → ℝ → Matrix (Fin nx) (Fin ny) ℝ)
    (V₁ : Matrix (Fin nx) (Fin k₁) ℝ) (V₂ : Matrix (Fin ny) (Fin k₂) ℝ)
    (Xr : Matrix (Fin k₁) (Fin k₂) ℝ) (t : ℝ) : Matrix (Fin k₁) (Fin k₂) ℝ :=
  (V₁ᵀ * A * V₁) * Xr + Xr * (V₂ᵀ * B * V₂) + V₁ᵀ * F (V₁ * Xr * V₂ᵀ) t * V₂

/-- Definitional expansion of `galerkinMatrixRhs`. -/
theorem galerkinMatrixRhs_def (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin ny) (Fin ny) ℝ)
    (F : Matrix (Fin nx) (Fin ny) ℝ → ℝ → Matrix (Fin nx) (Fin ny) ℝ)
    (V₁ : Matrix (Fin nx) (Fin k₁) ℝ) (V₂ : Matrix (Fin ny) (Fin k₂) ℝ)
    (Xr : Matrix (Fin k₁) (Fin k₂) ℝ) (t : ℝ) :
    galerkinMatrixRhs A B F V₁ V₂ Xr t =
      (V₁ᵀ * A * V₁) * Xr + Xr * (V₂ᵀ * B * V₂) + V₁ᵀ * F (V₁ * Xr * V₂ᵀ) t * V₂ := rfl

/-- **Galerkin projection derivation**: when `V₁ᵀ * V₁ = 1` and `V₂ᵀ * V₂ = 1`, left-right
projection `V₁ᵀ * F_full(V₁ X_r V₂ᵀ, t) * V₂` equals `galerkinMatrixRhs A B F V₁ V₂ Xr t`. -/
theorem galerkinMatrixRhs_eq_proj (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin ny) (Fin ny) ℝ)
    (F : Matrix (Fin nx) (Fin ny) ℝ → ℝ → Matrix (Fin nx) (Fin ny) ℝ)
    {V₁ : Matrix (Fin nx) (Fin k₁) ℝ} {V₂ : Matrix (Fin ny) (Fin k₂) ℝ}
    (hV₁ : V₁ᵀ * V₁ = 1) (hV₂ : V₂ᵀ * V₂ = 1)
    (Xr : Matrix (Fin k₁) (Fin k₂) ℝ) (t : ℝ) :
    V₁ᵀ * fomMatrixRhs A B F (V₁ * Xr * V₂ᵀ) t * V₂ =
      galerkinMatrixRhs A B F V₁ V₂ Xr t := by
  rw [fomMatrixRhs_def, galerkinMatrixRhs_def, Matrix.mul_add, Matrix.mul_add,
    Matrix.add_mul, Matrix.add_mul]
  have hA : V₁ᵀ * (A * (V₁ * Xr * V₂ᵀ)) * V₂ = (V₁ᵀ * A * V₁) * Xr := by
    calc V₁ᵀ * (A * (V₁ * Xr * V₂ᵀ)) * V₂
        = (V₁ᵀ * A * V₁) * Xr * (V₂ᵀ * V₂) := by simp only [Matrix.mul_assoc]
      _ = (V₁ᵀ * A * V₁) * Xr := by rw [hV₂, Matrix.mul_one]
  have hB : V₁ᵀ * (V₁ * Xr * V₂ᵀ * B) * V₂ = Xr * (V₂ᵀ * B * V₂) := by
    calc V₁ᵀ * (V₁ * Xr * V₂ᵀ * B) * V₂
        = (V₁ᵀ * V₁) * Xr * (V₂ᵀ * B * V₂) := by simp only [Matrix.mul_assoc]
      _ = Xr * (V₂ᵀ * B * V₂) := by rw [hV₁, Matrix.one_mul]
  rw [hA, hB]

/-- **TEIM-reduced semi-linear matrix differential equation right-hand side**
(Section 4.2, eq. `\label{eqn5667}`):
`A_r X_r + X_r B_r + (V₁ᵀ U₁ (P₃ U₁)⁻¹) * (P₃ F(V₁ X_r V₂ᵀ, t) P₄ᵀ) * (V₂ᵀ U₂ (P₄ U₂)⁻¹)ᵀ`. -/
noncomputable def teimReducedMatrixRhs [NeZero nx] [NeZero ny]
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin ny) (Fin ny) ℝ)
    (F : Matrix (Fin nx) (Fin ny) ℝ → ℝ → Matrix (Fin nx) (Fin ny) ℝ)
    (V₁ : Matrix (Fin nx) (Fin k₁) ℝ) (V₂ : Matrix (Fin ny) (Fin k₂) ℝ)
    (U₁ : Matrix (Fin nx) (Fin m₁) ℝ) (U₂ : Matrix (Fin ny) (Fin m₂) ℝ)
    (Xr : Matrix (Fin k₁) (Fin k₂) ℝ) (t : ℝ) : Matrix (Fin k₁) (Fin k₂) ℝ :=
  let Ar := V₁ᵀ * A * V₁
  let Br := V₂ᵀ * B * V₂
  let P₃ := twoDimDeimRowSelector U₁
  let P₄ := twoDimDeimColSelector U₂
  let L₁ := V₁ᵀ * U₁ * (P₃ * U₁)⁻¹
  let L₂ := V₂ᵀ * U₂ * (P₄ * U₂)⁻¹
  Ar * Xr + Xr * Br + L₁ * (P₃ * F (V₁ * Xr * V₂ᵀ) t * P₄ᵀ) * L₂ᵀ

/-- Definitional expansion of `teimReducedMatrixRhs`. -/
theorem teimReducedMatrixRhs_def [NeZero nx] [NeZero ny]
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin ny) (Fin ny) ℝ)
    (F : Matrix (Fin nx) (Fin ny) ℝ → ℝ → Matrix (Fin nx) (Fin ny) ℝ)
    (V₁ : Matrix (Fin nx) (Fin k₁) ℝ) (V₂ : Matrix (Fin ny) (Fin k₂) ℝ)
    (U₁ : Matrix (Fin nx) (Fin m₁) ℝ) (U₂ : Matrix (Fin ny) (Fin m₂) ℝ)
    (Xr : Matrix (Fin k₁) (Fin k₂) ℝ) (t : ℝ) :
    teimReducedMatrixRhs A B F V₁ V₂ U₁ U₂ Xr t =
      (V₁ᵀ * A * V₁) * Xr + Xr * (V₂ᵀ * B * V₂) +
        (V₁ᵀ * U₁ * (twoDimDeimRowSelector U₁ * U₁)⁻¹) *
          (twoDimDeimRowSelector U₁ * F (V₁ * Xr * V₂ᵀ) t * (twoDimDeimColSelector U₂)ᵀ) *
          (V₂ᵀ * U₂ * (twoDimDeimColSelector U₂ * U₂)⁻¹)ᵀ := rfl

/-- **Hyper-reduction equivalence**: the precomputed online operator `teimReducedMatrixRhs`
coincides identically with Galerkin projection applied to the fast TEIM approximation
`teimMatrixApprox U₁ U₂ (F (V₁ * Xr * V₂ᵀ) t)`. -/
theorem teimReducedMatrixRhs_eq_galerkin_teim [NeZero nx] [NeZero ny]
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin ny) (Fin ny) ℝ)
    (F : Matrix (Fin nx) (Fin ny) ℝ → ℝ → Matrix (Fin nx) (Fin ny) ℝ)
    (V₁ : Matrix (Fin nx) (Fin k₁) ℝ) (V₂ : Matrix (Fin ny) (Fin k₂) ℝ)
    (U₁ : Matrix (Fin nx) (Fin m₁) ℝ) (U₂ : Matrix (Fin ny) (Fin m₂) ℝ)
    (Xr : Matrix (Fin k₁) (Fin k₂) ℝ) (t : ℝ) :
    teimReducedMatrixRhs A B F V₁ V₂ U₁ U₂ Xr t =
      (V₁ᵀ * A * V₁) * Xr + Xr * (V₂ᵀ * B * V₂) +
        V₁ᵀ * teimMatrixApprox U₁ U₂ (F (V₁ * Xr * V₂ᵀ) t) * V₂ := by
  rw [teimReducedMatrixRhs_def, teimMatrixApprox_def]
  congr 1
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- Exact subspace reproduction of `teimReducedMatrixRhs`: whenever `F (V₁ * Xr * V₂ᵀ) t` lies
in the column-row tensor subspace spanned by `U₁` and `U₂`, `teimReducedMatrixRhs` agrees
identically with the unreduced Galerkin right-hand side `galerkinMatrixRhs`. -/
theorem teimReducedMatrixRhs_exact_on_subspace [NeZero nx] [NeZero ny]
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin ny) (Fin ny) ℝ)
    (F : Matrix (Fin nx) (Fin ny) ℝ → ℝ → Matrix (Fin nx) (Fin ny) ℝ)
    (V₁ : Matrix (Fin nx) (Fin k₁) ℝ) (V₂ : Matrix (Fin ny) (Fin k₂) ℝ)
    {U₁ : Matrix (Fin nx) (Fin m₁) ℝ} {U₂ : Matrix (Fin ny) (Fin m₂) ℝ}
    (hU₁ : LinearIndependent ℝ U₁.col) (hU₂ : LinearIndependent ℝ U₂.col)
    (Xr : Matrix (Fin k₁) (Fin k₂) ℝ) (t : ℝ)
    (hsub : ∃ C : Matrix (Fin m₁) (Fin m₂) ℝ,
      F (V₁ * Xr * V₂ᵀ) t = tensorPodSynthesisOp U₁ U₂ C) :
    teimReducedMatrixRhs A B F V₁ V₂ U₁ U₂ Xr t =
      galerkinMatrixRhs A B F V₁ V₂ Xr t := by
  obtain ⟨C, hC⟩ := hsub
  rw [teimReducedMatrixRhs_eq_galerkin_teim, galerkinMatrixRhs_def, hC,
    teimMatrixApprox_reproduces hU₁ hU₂ C]

private lemma dotProduct_vec_eq_matFrobeniusInner {nx ny : ℕ}
    (M N : Matrix (Fin nx) (Fin ny) ℝ) :
    dotProduct M.vec N.vec = Matrix.matFrobeniusInner M N := by
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm, Matrix.matFrobeniusInner_def]
  rfl

private lemma qNormSq_one_vec_eq {nx ny : ℕ} (M : Matrix (Fin nx) (Fin ny) ℝ) :
    Matrix.qNormSq (1 : Matrix (Fin ny × Fin nx) (Fin ny × Fin nx) ℝ) M.vec =
      Matrix.weightedFrobeniusNormSq (1 : Matrix (Fin nx) (Fin nx) ℝ)
        (1 : Matrix (Fin ny) (Fin ny) ℝ) M := by
  rw [Matrix.qNormSq_one, dotProduct_vec_eq_matFrobeniusInner,
    Matrix.matFrobeniusInner_eq_weightedFrobeniusInner_one, Matrix.weightedFrobeniusNormSq_def]

private lemma qNorm_one_vec_eq {nx ny : ℕ} (M : Matrix (Fin nx) (Fin ny) ℝ) :
    Matrix.qNorm (1 : Matrix (Fin ny × Fin nx) (Fin ny × Fin nx) ℝ) M.vec =
      Matrix.weightedFrobeniusNorm (1 : Matrix (Fin nx) (Fin nx) ℝ)
        (1 : Matrix (Fin ny) (Fin ny) ℝ) M := by
  rw [Matrix.qNorm_def, qNormSq_one_vec_eq, Matrix.weightedFrobeniusNorm_def]

private lemma weightedFrobeniusNorm_tensorOrthProj_le {nx ny k₁ k₂ : ℕ}
    {V₁ : Matrix (Fin nx) (Fin k₁) ℝ} {V₂ : Matrix (Fin ny) (Fin k₂) ℝ}
    (hV₁ : V₁ᵀ * V₁ = 1) (hV₂ : V₂ᵀ * V₂ = 1)
    (R : Matrix (Fin nx) (Fin ny) ℝ) :
    Matrix.weightedFrobeniusNorm (1 : Matrix (Fin nx) (Fin nx) ℝ)
        (1 : Matrix (Fin ny) (Fin ny) ℝ) (Matrix.tensorOrthProj V₁ V₂ R) ≤
      Matrix.weightedFrobeniusNorm (1 : Matrix (Fin nx) (Fin nx) ℝ)
        (1 : Matrix (Fin ny) (Fin ny) ℝ) R := by
  have hqV₁ : Matrix.IsQOrthonormal (1 : Matrix (Fin nx) (Fin nx) ℝ) V₁ := by
    rwa [Matrix.isQOrthonormal_def, Matrix.mul_one]
  have hqV₂ : Matrix.IsQOrthonormal (1 : Matrix (Fin ny) (Fin ny) ℝ) V₂ := by
    rwa [Matrix.isQOrthonormal_def, Matrix.mul_one]
  have hpyth := Matrix.weightedFrobeniusNormSq_sub_tensorSynthesisOp_eq hqV₁ hqV₂ R 0
  rw [Matrix.tensorSynthesisOp_def, Matrix.mul_zero, Matrix.zero_mul, sub_zero, sub_zero] at hpyth
  have hnorm_eq : Matrix.weightedFrobeniusNormSq (1 : Matrix (Fin nx) (Fin nx) ℝ)
      (1 : Matrix (Fin ny) (Fin ny) ℝ) (Matrix.tensorOrthProj V₁ V₂ R) =
      Matrix.weightedFrobeniusNormSq (1 : Matrix (Fin k₁) (Fin k₁) ℝ)
        (1 : Matrix (Fin k₂) (Fin k₂) ℝ) (V₁ᵀ * R * V₂) := by
    rw [Matrix.weightedFrobeniusNormSq_def, Matrix.weightedFrobeniusNormSq_def,
      Matrix.tensorOrthProj_def, ← Matrix.matFrobeniusInner_eq_weightedFrobeniusInner_one,
      Matrix.matFrobeniusInner_apply,
      ← Matrix.weightedFrobeniusInner_eq_sum_of_transpose_mul_self hV₁ hV₂]
  have hrem_nn : 0 ≤ Matrix.weightedFrobeniusNormSq (1 : Matrix (Fin nx) (Fin nx) ℝ)
      (1 : Matrix (Fin ny) (Fin ny) ℝ) (R - Matrix.tensorOrthProj V₁ V₂ R) :=
    Matrix.weightedFrobeniusInner_self_nonneg
      (Matrix.PosDef.one (n := Fin nx) (R := ℝ)).posSemidef
      (Matrix.PosDef.one (n := Fin ny) (R := ℝ)).posSemidef _
  rw [Matrix.weightedFrobeniusNorm_def, Matrix.weightedFrobeniusNorm_def]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma lift_teimReducedMatrixRhs_eq [NeZero nx] [NeZero ny]
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin ny) (Fin ny) ℝ)
    (F : Matrix (Fin nx) (Fin ny) ℝ → ℝ → Matrix (Fin nx) (Fin ny) ℝ)
    {V₁ : Matrix (Fin nx) (Fin k₁) ℝ} {V₂ : Matrix (Fin ny) (Fin k₂) ℝ}
    (hV₁ : V₁ᵀ * V₁ = 1) (hV₂ : V₂ᵀ * V₂ = 1)
    (U₁ : Matrix (Fin nx) (Fin m₁) ℝ) (U₂ : Matrix (Fin ny) (Fin m₂) ℝ)
    (Xr : Matrix (Fin k₁) (Fin k₂) ℝ) (t : ℝ) :
    let Xhat := V₁ * Xr * V₂ᵀ
    V₁ * teimReducedMatrixRhs A B F V₁ V₂ U₁ U₂ Xr t * V₂ᵀ =
      Matrix.tensorOrthProj V₁ V₂ (fomMatrixRhs A B F Xhat t) -
        Matrix.tensorOrthProj V₁ V₂ (F Xhat t - teimMatrixApprox U₁ U₂ (F Xhat t)) := by
  intro Xhat
  rw [teimReducedMatrixRhs_eq_galerkin_teim, Matrix.mul_add, Matrix.mul_add,
    Matrix.add_mul, Matrix.add_mul]
  have h1 : V₁ * ((V₁ᵀ * A * V₁) * Xr) * V₂ᵀ = Matrix.tensorOrthProj V₁ V₂ (A * Xhat) := by
    calc V₁ * ((V₁ᵀ * A * V₁) * Xr) * V₂ᵀ
        = V₁ * (V₁ᵀ * A * V₁ * Xr * (V₂ᵀ * V₂)) * V₂ᵀ := by
          rw [hV₂, Matrix.mul_one]
      _ = Matrix.tensorOrthProj V₁ V₂ (A * Xhat) := by
          rw [Matrix.tensorOrthProj_def]
          simp only [Xhat, Matrix.mul_assoc]
  have h2 : V₁ * (Xr * (V₂ᵀ * B * V₂)) * V₂ᵀ = Matrix.tensorOrthProj V₁ V₂ (Xhat * B) := by
    calc V₁ * (Xr * (V₂ᵀ * B * V₂)) * V₂ᵀ
        = V₁ * ((V₁ᵀ * V₁) * Xr * (V₂ᵀ * B * V₂)) * V₂ᵀ := by
          rw [hV₁, Matrix.one_mul]
      _ = Matrix.tensorOrthProj V₁ V₂ (Xhat * B) := by
          rw [Matrix.tensorOrthProj_def]
          simp only [Xhat, Matrix.mul_assoc]
  have h3 : V₁ * (V₁ᵀ * teimMatrixApprox U₁ U₂ (F Xhat t) * V₂) * V₂ᵀ =
      Matrix.tensorOrthProj V₁ V₂ (teimMatrixApprox U₁ U₂ (F Xhat t)) := by
    rw [Matrix.tensorOrthProj_def]
  rw [h1, h2, h3, fomMatrixRhs_def]
  simp only [Matrix.tensorOrthProj_def, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sub, Matrix.sub_mul]
  abel

private lemma hasDerivAt_vec_of_hasDerivAt {nx ny : ℕ}
    {M : ℝ → Matrix (Fin nx) (Fin ny) ℝ} {M' : Matrix (Fin nx) (Fin ny) ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) :
    HasDerivAt (fun s ↦ (M s).vec) M'.vec t :=
  hasDerivAt_pi.2 fun p ↦ hasDerivAt_pi.1 (hasDerivAt_pi.1 hM p.2) p.1

private lemma hasDerivAt_lift {nx ny k₁ k₂ : ℕ}
    (V₁ : Matrix (Fin nx) (Fin k₁) ℝ) (V₂ : Matrix (Fin ny) (Fin k₂) ℝ)
    {Xr : ℝ → Matrix (Fin k₁) (Fin k₂) ℝ} {Xr' : Matrix (Fin k₁) (Fin k₂) ℝ} {t : ℝ}
    (hXr : HasDerivAt Xr Xr' t) :
    HasDerivAt (fun s ↦ V₁ * Xr s * V₂ᵀ) (V₁ * Xr' * V₂ᵀ) t := by
  refine hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine HasDerivAt.fun_sum fun a _ ↦ ?_
  have h1 : ∀ b, HasDerivAt (fun s ↦ V₁ i b * Xr s b a) (V₁ i b * Xr' b a) t := fun b ↦ by
    simpa only [zero_mul, zero_add] using
      HasDerivAt.fun_mul (hasDerivAt_const t (V₁ i b)) (hasDerivAt_pi.1 (hasDerivAt_pi.1 hXr b) a)
  simpa only [mul_zero, add_zero] using
    HasDerivAt.fun_mul (HasDerivAt.fun_sum fun b _ ↦ h1 b) (hasDerivAt_const t (V₂ j a))

private lemma hasDerivAt_sub_matrix {nx ny : ℕ}
    {M N : ℝ → Matrix (Fin nx) (Fin ny) ℝ} {M' N' : Matrix (Fin nx) (Fin ny) ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) (hN : HasDerivAt N N' t) :
    HasDerivAt (fun s ↦ M s - N s) (M' - N') t :=
  hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦
    HasDerivAt.sub (hasDerivAt_pi.1 (hasDerivAt_pi.1 hM i) j)
      (hasDerivAt_pi.1 (hasDerivAt_pi.1 hN i) j)

/-- **Continuous-time a priori Frobenius trajectory error bound for TEIM-reduced matrix ODEs**:
comparing a full-order solution `X(t)` of eq. `\label{eq41}` and the lifted TEIM-reduced
solution `X̂(t) = V₁ X_r(t) V₂ᵀ` of eq. `\label{eqn5667}` over `[0, T]` under a one-sided
Frobenius Lipschitz constant `α`,
`‖X(T) - V₁ X_r(T) V₂ᵀ‖_F ≤ exp(α T) ‖X(0) - V₁ X_r(0) V₂ᵀ‖_F + ∫₀ᵀ exp(α(T - t)) b(t) dt`,
where `b(t)` sums the Galerkin orthogonal-projection residual and the TEIM interpolation error. -/
theorem teim_matrix_ode_frobenius_error_bound [NeZero nx] [NeZero ny]
    {A : Matrix (Fin nx) (Fin nx) ℝ} {B : Matrix (Fin ny) (Fin ny) ℝ}
    {F : Matrix (Fin nx) (Fin ny) ℝ → ℝ → Matrix (Fin nx) (Fin ny) ℝ}
    {V₁ : Matrix (Fin nx) (Fin k₁) ℝ} {V₂ : Matrix (Fin ny) (Fin k₂) ℝ}
    (hV₁ : V₁ᵀ * V₁ = 1) (hV₂ : V₂ᵀ * V₂ = 1)
    (U₁ : Matrix (Fin nx) (Fin m₁) ℝ) (U₂ : Matrix (Fin ny) (Fin m₂) ℝ)
    {X : ℝ → Matrix (Fin nx) (Fin ny) ℝ} {Xr : ℝ → Matrix (Fin k₁) (Fin k₂) ℝ}
    {α T : ℝ} (hT : 0 ≤ T)
    (hX : ∀ t ∈ Set.Icc 0 T, HasDerivAt X (fomMatrixRhs A B F (X t) t) t)
    (hXr : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt Xr (teimReducedMatrixRhs A B F V₁ V₂ U₁ U₂ (Xr t) t) t)
    (hLip : ∀ t ∈ Set.Icc 0 T,
      let Xhat := V₁ * Xr t * V₂ᵀ
      Matrix.matFrobeniusInner (X t - Xhat)
          (fomMatrixRhs A B F (X t) t - fomMatrixRhs A B F Xhat t) ≤
        α * Matrix.weightedFrobeniusNormSq (1 : Matrix (Fin nx) (Fin nx) ℝ)
          (1 : Matrix (Fin ny) (Fin ny) ℝ) (X t - Xhat))
    (hb_cont : ContinuousOn (fun t ↦
      let Xhat := V₁ * Xr t * V₂ᵀ
      Matrix.weightedFrobeniusNorm (1 : Matrix (Fin nx) (Fin nx) ℝ)
          (1 : Matrix (Fin ny) (Fin ny) ℝ)
          (fomMatrixRhs A B F Xhat t - Matrix.tensorOrthProj V₁ V₂ (fomMatrixRhs A B F Xhat t)) +
        Matrix.weightedFrobeniusNorm (1 : Matrix (Fin nx) (Fin nx) ℝ)
          (1 : Matrix (Fin ny) (Fin ny) ℝ)
          (F Xhat t - teimMatrixApprox U₁ U₂ (F Xhat t))) (Set.Icc 0 T)) :
    let b := fun t ↦
      let Xhat := V₁ * Xr t * V₂ᵀ
      Matrix.weightedFrobeniusNorm (1 : Matrix (Fin nx) (Fin nx) ℝ)
          (1 : Matrix (Fin ny) (Fin ny) ℝ)
          (fomMatrixRhs A B F Xhat t - Matrix.tensorOrthProj V₁ V₂ (fomMatrixRhs A B F Xhat t)) +
        Matrix.weightedFrobeniusNorm (1 : Matrix (Fin nx) (Fin nx) ℝ)
          (1 : Matrix (Fin ny) (Fin ny) ℝ)
          (F Xhat t - teimMatrixApprox U₁ U₂ (F Xhat t))
    Matrix.weightedFrobeniusNorm (1 : Matrix (Fin nx) (Fin nx) ℝ)
        (1 : Matrix (Fin ny) (Fin ny) ℝ) (X T - V₁ * Xr T * V₂ᵀ) ≤
      Real.exp (α * T) *
        Matrix.weightedFrobeniusNorm (1 : Matrix (Fin nx) (Fin nx) ℝ)
          (1 : Matrix (Fin ny) (Fin ny) ℝ) (X 0 - V₁ * Xr 0 * V₂ᵀ) +
      ∫ t in (0 : ℝ)..T, Real.exp (α * (T - t)) * b t := by
  intro b
  let eMat : ℝ → Matrix (Fin nx) (Fin ny) ℝ := fun t ↦ X t - V₁ * Xr t * V₂ᵀ
  let eMat' : ℝ → Matrix (Fin nx) (Fin ny) ℝ := fun t ↦
    fomMatrixRhs A B F (X t) t - V₁ * teimReducedMatrixRhs A B F V₁ V₂ U₁ U₂ (Xr t) t * V₂ᵀ
  have heMat : ∀ t ∈ Set.Icc 0 T, HasDerivAt eMat (eMat' t) t := fun t ht ↦
    hasDerivAt_sub_matrix (hX t ht) (hasDerivAt_lift V₁ V₂ (hXr t ht))
  have hb_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ b t := fun t _ ↦
    add_nonneg (Matrix.weightedFrobeniusNorm_nonneg _ _ _)
      (Matrix.weightedFrobeniusNorm_nonneg _ _ _)
  have hdiff : ∀ t ∈ Set.Icc 0 T,
      dotProduct (eMat t).vec (eMat' t).vec ≤
        α * Matrix.qNormSq (1 : Matrix (Fin ny × Fin nx) (Fin ny × Fin nx) ℝ) (eMat t).vec +
        Matrix.qNorm (1 : Matrix (Fin ny × Fin nx) (Fin ny × Fin nx) ℝ) (eMat t).vec * b t := by
    intro t ht
    let Xhat := V₁ * Xr t * V₂ᵀ
    let R₁ := fomMatrixRhs A B F Xhat t - Matrix.tensorOrthProj V₁ V₂ (fomMatrixRhs A B F Xhat t)
    let R₂ := F Xhat t - teimMatrixApprox U₁ U₂ (F Xhat t)
    have hsplit : eMat' t = (fomMatrixRhs A B F (X t) t - fomMatrixRhs A B F Xhat t) +
        (R₁ + Matrix.tensorOrthProj V₁ V₂ R₂) := by
      dsimp only [eMat', R₁, R₂, Xhat]
      rw [lift_teimReducedMatrixRhs_eq A B F hV₁ hV₂ U₁ U₂ (Xr t) t]
      abel
    have hinner_split : Matrix.matFrobeniusInner (eMat t) (eMat' t) =
        Matrix.matFrobeniusInner (eMat t) (fomMatrixRhs A B F (X t) t - fomMatrixRhs A B F Xhat t) +
        Matrix.matFrobeniusInner (eMat t) R₁ +
        Matrix.matFrobeniusInner (eMat t) (Matrix.tensorOrthProj V₁ V₂ R₂) := by
      rw [hsplit]
      simp only [Matrix.matFrobeniusInner_def, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      ring
    have hcs1 : Matrix.matFrobeniusInner (eMat t) R₁ ≤
        Matrix.weightedFrobeniusNorm (1 : Matrix (Fin nx) (Fin nx) ℝ)
          (1 : Matrix (Fin ny) (Fin ny) ℝ) (eMat t) *
        Matrix.weightedFrobeniusNorm (1 : Matrix (Fin nx) (Fin nx) ℝ)
          (1 : Matrix (Fin ny) (Fin ny) ℝ) R₁ := by
      rw [← dotProduct_vec_eq_matFrobeniusInner, ← Matrix.qInner_one, ← qNorm_one_vec_eq,
        ← qNorm_one_vec_eq]
      exact (le_abs_self _).trans
        (Matrix.abs_qInner_le_qNorm_mul_qNorm
          (Matrix.PosDef.one (n := Fin ny × Fin nx) (R := ℝ)).posSemidef _ _)
    have hcs2 : Matrix.matFrobeniusInner (eMat t) (Matrix.tensorOrthProj V₁ V₂ R₂) ≤
        Matrix.weightedFrobeniusNorm (1 : Matrix (Fin nx) (Fin nx) ℝ)
          (1 : Matrix (Fin ny) (Fin ny) ℝ) (eMat t) *
        Matrix.weightedFrobeniusNorm (1 : Matrix (Fin nx) (Fin nx) ℝ)
          (1 : Matrix (Fin ny) (Fin ny) ℝ) (Matrix.tensorOrthProj V₁ V₂ R₂) := by
      rw [← dotProduct_vec_eq_matFrobeniusInner, ← Matrix.qInner_one, ← qNorm_one_vec_eq,
        ← qNorm_one_vec_eq]
      exact (le_abs_self _).trans
        (Matrix.abs_qInner_le_qNorm_mul_qNorm
          (Matrix.PosDef.one (n := Fin ny × Fin nx) (R := ℝ)).posSemidef _ _)
    have hproj : Matrix.weightedFrobeniusNorm (1 : Matrix (Fin nx) (Fin nx) ℝ)
        (1 : Matrix (Fin ny) (Fin ny) ℝ) (Matrix.tensorOrthProj V₁ V₂ R₂) ≤
        Matrix.weightedFrobeniusNorm (1 : Matrix (Fin nx) (Fin nx) ℝ)
          (1 : Matrix (Fin ny) (Fin ny) ℝ) R₂ :=
      weightedFrobeniusNorm_tensorOrthProj_le hV₁ hV₂ R₂
    have hcs2' : Matrix.matFrobeniusInner (eMat t) (Matrix.tensorOrthProj V₁ V₂ R₂) ≤
        Matrix.weightedFrobeniusNorm (1 : Matrix (Fin nx) (Fin nx) ℝ)
          (1 : Matrix (Fin ny) (Fin ny) ℝ) (eMat t) *
        Matrix.weightedFrobeniusNorm (1 : Matrix (Fin nx) (Fin nx) ℝ)
          (1 : Matrix (Fin ny) (Fin ny) ℝ) R₂ :=
      hcs2.trans (mul_le_mul_of_nonneg_left hproj (Matrix.weightedFrobeniusNorm_nonneg _ _ _))
    rw [dotProduct_vec_eq_matFrobeniusInner, qNormSq_one_vec_eq, qNorm_one_vec_eq, hinner_split]
    have hl := hLip t ht
    dsimp only [eMat, Xhat, b, R₁, R₂] at *
    nlinarith
  have hgron := Matrix.qNorm_one_le_gronwall_of_dotProduct_deriv_le hT
    (fun t ht ↦ hasDerivAt_vec_of_hasDerivAt (heMat t ht)) hb_cont hb_nn hdiff
  simpa only [qNorm_one_vec_eq] using hgron

end MatrixODE

/-! ### 2. Kronecker-Sum Vector ODE and Vectorized TEIM-Reduced ODE Equivalence -/

section VectorODE

variable {nx ny k₁ k₂ m₁ m₂ : ℕ}

/-- Kronecker-sum state matrix `A₁ = I_{ny} ⊗_k A + Bᵀ ⊗_k I_{nx}` for the vectorized
semi-linear differential equation `vec(Ẋ) = A₁ vec(X) + vec(F(X, t))`
(Section 4.3, eq. `\label{eq42}`). -/
def kroneckerSystemMatrix (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin ny) (Fin ny) ℝ) :
    Matrix (Fin ny × Fin nx) (Fin ny × Fin nx) ℝ :=
  (1 : Matrix (Fin ny) (Fin ny) ℝ) ⊗ₖ A + Bᵀ ⊗ₖ (1 : Matrix (Fin nx) (Fin nx) ℝ)

/-- Definitional expansion of `kroneckerSystemMatrix`. -/
theorem kroneckerSystemMatrix_def (A : Matrix (Fin nx) (Fin nx) ℝ)
    (B : Matrix (Fin ny) (Fin ny) ℝ) :
    kroneckerSystemMatrix A B =
      (1 : Matrix (Fin ny) (Fin ny) ℝ) ⊗ₖ A + Bᵀ ⊗ₖ (1 : Matrix (Fin nx) (Fin nx) ℝ) := rfl

/-- Kronecker action on vectorized matrices: `(I_{ny} ⊗_k A + Bᵀ ⊗_k I_{nx}) *ᵥ X.vec =
(A * X + X * B).vec` (eq. `\label{eq42}`). -/
theorem kroneckerSystemMatrix_mulVec_vec (A : Matrix (Fin nx) (Fin nx) ℝ)
    (B : Matrix (Fin ny) (Fin ny) ℝ) (X : Matrix (Fin nx) (Fin ny) ℝ) :
    kroneckerSystemMatrix A B *ᵥ X.vec = (A * X + X * B).vec := by
  rw [kroneckerSystemMatrix_def, Matrix.add_mulVec, Matrix.kronecker_mulVec_vec,
    Matrix.kronecker_mulVec_vec, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul,
    Matrix.transpose_transpose]
  rfl

/-- Exact vectorization of the full-order matrix ODE right-hand side (eq. `\label{eq42}`):
`(fomMatrixRhs A B F X t).vec = kroneckerSystemMatrix A B *ᵥ X.vec + (F X t).vec`. -/
theorem vec_fomMatrixRhs (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin ny) (Fin ny) ℝ)
    (F : Matrix (Fin nx) (Fin ny) ℝ → ℝ → Matrix (Fin nx) (Fin ny) ℝ)
    (X : Matrix (Fin nx) (Fin ny) ℝ) (t : ℝ) :
    (fomMatrixRhs A B F X t).vec =
      kroneckerSystemMatrix A B *ᵥ X.vec + (F X t).vec := by
  rw [fomMatrixRhs_def, kroneckerSystemMatrix_mulVec_vec]
  rfl

/-- Vectorized solution derivative law (eq. `\label{eq42}`): any solution `X(t)` of the matrix
ODE `Ẋ = A X + X B + F(X, t)` satisfies `d/dt vec(X(t)) = A₁ vec(X(t)) + vec(F(X(t), t))`. -/
theorem hasDerivAt_vec_fomMatrixSol {A : Matrix (Fin nx) (Fin nx) ℝ}
    {B : Matrix (Fin ny) (Fin ny) ℝ}
    {F : Matrix (Fin nx) (Fin ny) ℝ → ℝ → Matrix (Fin nx) (Fin ny) ℝ}
    {X : ℝ → Matrix (Fin nx) (Fin ny) ℝ} {t : ℝ}
    (hX : HasDerivAt X (fomMatrixRhs A B F (X t) t) t) :
    HasDerivAt (fun s ↦ (X s).vec)
      (kroneckerSystemMatrix A B *ᵥ (X t).vec + (F (X t) t).vec) t := by
  rw [← vec_fomMatrixRhs]
  exact hasDerivAt_vec_of_hasDerivAt hX

/-- Vectorized TEIM-reduced ODE right-hand side on `Fin k → ℝ`
(Section 4.3):
`Vᵀ A₁ V x_r + Vᵀ ((U₂ (P₄ U₂)⁻¹) ⊗_k (U₁ (P₃ U₁)⁻¹)) (P₄ ⊗_k P₃) F_vec(V x_r, t)`. -/
noncomputable def teimReducedVecRhs [NeZero nx] [NeZero ny] {k : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin ny) (Fin ny) ℝ)
    (Fvec : (Fin ny × Fin nx → ℝ) → ℝ → (Fin ny × Fin nx → ℝ))
    (V : Matrix (Fin ny × Fin nx) (Fin k) ℝ)
    (U₁ : Matrix (Fin nx) (Fin m₁) ℝ) (U₂ : Matrix (Fin ny) (Fin m₂) ℝ)
    (xr : Fin k → ℝ) (t : ℝ) : Fin k → ℝ :=
  let A₁ := kroneckerSystemMatrix A B
  let P₃ := twoDimDeimRowSelector U₁
  let P₄ := twoDimDeimColSelector U₂
  let W₁ := U₁ * (P₃ * U₁)⁻¹
  let W₂ := U₂ * (P₄ * U₂)⁻¹
  (Vᵀ * A₁ * V) *ᵥ xr + Vᵀ *ᵥ ((W₂ ⊗ₖ W₁) *ᵥ ((P₄ ⊗ₖ P₃) *ᵥ Fvec (V *ᵥ xr) t))

/-- Definitional expansion of `teimReducedVecRhs`. -/
theorem teimReducedVecRhs_def [NeZero nx] [NeZero ny] {k : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin ny) (Fin ny) ℝ)
    (Fvec : (Fin ny × Fin nx → ℝ) → ℝ → (Fin ny × Fin nx → ℝ))
    (V : Matrix (Fin ny × Fin nx) (Fin k) ℝ)
    (U₁ : Matrix (Fin nx) (Fin m₁) ℝ) (U₂ : Matrix (Fin ny) (Fin m₂) ℝ)
    (xr : Fin k → ℝ) (t : ℝ) :
    teimReducedVecRhs A B Fvec V U₁ U₂ xr t =
      (Vᵀ * kroneckerSystemMatrix A B * V) *ᵥ xr +
        Vᵀ *ᵥ (((U₂ * (twoDimDeimColSelector U₂ * U₂)⁻¹) ⊗ₖ
          (U₁ * (twoDimDeimRowSelector U₁ * U₁)⁻¹)) *ᵥ
            ((twoDimDeimColSelector U₂ ⊗ₖ twoDimDeimRowSelector U₁) *ᵥ Fvec (V *ᵥ xr) t)) := rfl

/-- Kronecker operator representation of fast matrix TEIM interpolation:
`((U₂ (P₄ U₂)⁻¹) ⊗_k (U₁ (P₃ U₁)⁻¹)) *ᵥ ((P₄ ⊗_k P₃) *ᵥ M.vec) = (teimMatrixApprox U₁ U₂ M).vec`. -/
theorem kronecker_teimInterp_mulVec_vec [NeZero nx] [NeZero ny]
    (U₁ : Matrix (Fin nx) (Fin m₁) ℝ) (U₂ : Matrix (Fin ny) (Fin m₂) ℝ)
    (M : Matrix (Fin nx) (Fin ny) ℝ) :
    let P₃ := twoDimDeimRowSelector U₁
    let P₄ := twoDimDeimColSelector U₂
    ((U₂ * (P₄ * U₂)⁻¹) ⊗ₖ (U₁ * (P₃ * U₁)⁻¹)) *ᵥ ((P₄ ⊗ₖ P₃) *ᵥ M.vec) =
      (teimMatrixApprox U₁ U₂ M).vec := by
  dsimp only
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.kronecker_mulVec_vec,
    Matrix.transpose_mul, teimMatrixApprox_def]
  simp only [Matrix.mul_assoc]

/-- **Equivalence between vectorized and matrix TEIM-reduced ODEs** (Section 4.3): when the
vector state basis is the Kronecker product `V = V₂ ⊗_k V₁`
with orthonormal factors `V₁ᵀ * V₁ = 1` and `V₂ᵀ * V₂ = 1`, `teimReducedVecRhs` on `Xr.vec`
equals `(teimReducedMatrixRhs A B F V₁ V₂ U₁ U₂ Xr t).vec`. -/
theorem teimReducedVecRhs_eq_vec_teimReducedMatrixRhs [NeZero nx] [NeZero ny]
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin ny) (Fin ny) ℝ)
    (F : Matrix (Fin nx) (Fin ny) ℝ → ℝ → Matrix (Fin nx) (Fin ny) ℝ)
    {V₁ : Matrix (Fin nx) (Fin k₁) ℝ} {V₂ : Matrix (Fin ny) (Fin k₂) ℝ}
    (hV₁ : V₁ᵀ * V₁ = 1) (hV₂ : V₂ᵀ * V₂ = 1)
    (U₁ : Matrix (Fin nx) (Fin m₁) ℝ) (U₂ : Matrix (Fin ny) (Fin m₂) ℝ)
    (Xr : Matrix (Fin k₁) (Fin k₂) ℝ) (t : ℝ) :
    let V : Matrix (Fin ny × Fin nx) (Fin (k₂ * k₁)) ℝ :=
      (V₂ ⊗ₖ V₁).submatrix id finProdFinEquiv.symm
    let Fvec : (Fin ny × Fin nx → ℝ) → ℝ → (Fin ny × Fin nx → ℝ) :=
      fun v s ↦ (F (Matrix.of fun i j ↦ v (j, i)) s).vec
    teimReducedVecRhs A B Fvec V U₁ U₂ (Xr.vec ∘ finProdFinEquiv.symm) t =
      (teimReducedMatrixRhs A B F V₁ V₂ U₁ U₂ Xr t).vec ∘ finProdFinEquiv.symm := by
  dsimp only
  let V : Matrix (Fin ny × Fin nx) (Fin (k₂ * k₁)) ℝ :=
    (V₂ ⊗ₖ V₁).submatrix id finProdFinEquiv.symm
  have hVX : V *ᵥ (Xr.vec ∘ finProdFinEquiv.symm) = (V₁ * Xr * V₂ᵀ).vec := by
    ext ⟨j, i⟩
    simp only [V, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
    rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun lk ↦ (V₂ ⊗ₖ V₁) (j, i) lk * Xr.vec lk)
      fun _ ↦ rfl]
    exact congrFun (Matrix.kronecker_mulVec_vec V₁ Xr V₂) (j, i)
  have hVT : ∀ M : Matrix (Fin nx) (Fin ny) ℝ,
      Vᵀ *ᵥ M.vec = (V₁ᵀ * M * V₂).vec ∘ finProdFinEquiv.symm := by
    intro M
    ext s
    have h := congrFun (Matrix.kronecker_mulVec_vec V₁ᵀ M V₂ᵀ) (finProdFinEquiv.symm s)
    rw [Matrix.transpose_transpose] at h
    simpa only [V, Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq, Matrix.kroneckerMap_apply] using h
  have hlin : (Vᵀ * kroneckerSystemMatrix A B * V) *ᵥ (Xr.vec ∘ finProdFinEquiv.symm) =
      ((V₁ᵀ * A * V₁) * Xr + Xr * (V₂ᵀ * B * V₂)).vec ∘ finProdFinEquiv.symm := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVX,
      kroneckerSystemMatrix_mulVec_vec, hVT]
    congr 1
    exact congrArg Matrix.vec (calc
      V₁ᵀ * (A * (V₁ * Xr * V₂ᵀ) + V₁ * Xr * V₂ᵀ * B) * V₂
          = (V₁ᵀ * A * V₁) * Xr * (V₂ᵀ * V₂) + (V₁ᵀ * V₁) * Xr * (V₂ᵀ * B * V₂) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = (V₁ᵀ * A * V₁) * Xr + Xr * (V₂ᵀ * B * V₂) := by
            rw [hV₁, hV₂, Matrix.mul_one, Matrix.one_mul])
  have hFvec : (F (Matrix.of fun i j ↦ (V *ᵥ (Xr.vec ∘ finProdFinEquiv.symm)) (j, i)) t).vec =
      (F (V₁ * Xr * V₂ᵀ) t).vec := by
    rw [hVX]
    rfl
  rw [teimReducedVecRhs_def, hlin, hFvec, kronecker_teimInterp_mulVec_vec, hVT,
    teimReducedMatrixRhs_eq_galerkin_teim]
  rfl

/-- **Trajectory derivative equivalence between matrix and vector TEIM-reduced ODEs**: any
solution `X_r(t)` of eq. `\label{eqn5667}` has vectorized derivative governed by
`teimReducedVecRhs` under `V = V₂ ⊗_k V₁` (Section 4.3). -/
theorem hasDerivAt_vec_teimReducedMatrixSol [NeZero nx] [NeZero ny]
    {A : Matrix (Fin nx) (Fin nx) ℝ} {B : Matrix (Fin ny) (Fin ny) ℝ}
    {F : Matrix (Fin nx) (Fin ny) ℝ → ℝ → Matrix (Fin nx) (Fin ny) ℝ}
    {V₁ : Matrix (Fin nx) (Fin k₁) ℝ} {V₂ : Matrix (Fin ny) (Fin k₂) ℝ}
    (hV₁ : V₁ᵀ * V₁ = 1) (hV₂ : V₂ᵀ * V₂ = 1)
    (U₁ : Matrix (Fin nx) (Fin m₁) ℝ) (U₂ : Matrix (Fin ny) (Fin m₂) ℝ)
    {Xr : ℝ → Matrix (Fin k₁) (Fin k₂) ℝ} {t : ℝ}
    (hXr : HasDerivAt Xr (teimReducedMatrixRhs A B F V₁ V₂ U₁ U₂ (Xr t) t) t) :
    let V : Matrix (Fin ny × Fin nx) (Fin (k₂ * k₁)) ℝ :=
      (V₂ ⊗ₖ V₁).submatrix id finProdFinEquiv.symm
    let Fvec : (Fin ny × Fin nx → ℝ) → ℝ → (Fin ny × Fin nx → ℝ) :=
      fun v s ↦ (F (Matrix.of fun i j ↦ v (j, i)) s).vec
    HasDerivAt (fun s ↦ (Xr s).vec ∘ finProdFinEquiv.symm)
      (teimReducedVecRhs A B Fvec V U₁ U₂ ((Xr t).vec ∘ finProdFinEquiv.symm) t) t := by
  dsimp only
  rw [teimReducedVecRhs_eq_vec_teimReducedMatrixRhs A B F hV₁ hV₂ U₁ U₂ (Xr t) t]
  exact hasDerivAt_pi.2 fun s ↦
    hasDerivAt_pi.1 (hasDerivAt_pi.1 hXr (finProdFinEquiv.symm s).2) (finProdFinEquiv.symm s).1

end VectorODE

end Papers.arxiv_2410_21770
