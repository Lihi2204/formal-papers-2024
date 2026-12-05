module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harbir Antil, Sergey Dolgov, Akwum Onwunta,
   "Tensor train solution to uncertain optimization problems with shared sparsity penalty",
   arXiv:2411.03989, https://arxiv.org/abs/2411.03989. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03989.ApproxNewton
public import Papers.arxiv_2411_03989.BlockTensorTrain

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Positivity

/-!
# Exact Tensor-Train Rank Bound for the 1D Uncertain Elliptic PDE KKT System

Formalization of the parametric Gauss–Newton / IRLS KKT system, 4-way state splitting, Schur
complement invertibility, and exact rank-`≤ 7` Block TT solution from Section 4.1 and Appendix A
of Harbir Antil, Sergey Dolgov, and Akwum Onwunta, *Tensor train solution to uncertain optimization
problems with shared sparsity penalty* (`arXiv:2411.03989`, `2025-09-17` staged revision), proved
under standard Lean axioms.

## Main declarations

- **Parametric KKT system & IRLS control matrix**: `ellipticKKTMat`, `ellipticKKTRhs`,
  `irlsControlMat`, `posDef_irlsControlMat`, `lqGrad_eq_zero_iff_forall_ellipticKKTMat`.
- **4-way state splitting & Schur complement**: `ellipticYg`, `ellipticY3`, `ellipticY4`,
  `ellipticSchur`, `isUnit_ellipticSchur`, `ellipticQ`, `ellipticLam`, `ellipticU`, `ellipticYu`,
  `ellipticY`, `ellipticKKTMat_mulVec_solution`, `isUnit_ellipticKKTMat`,
  `existsUnique_ellipticKKTMat_solution`.
- **Rank-`≤ 4` and rank-`≤ 7` Block TT constructions**: `ellipticLamRank`, `ellipticSolRank`,
  `ellipticLamTT`, `ellipticUTT`, `ellipticYuTT`, `ellipticStackedTT`,
  `ellipticStackedTT_rank_le_seven_and_solves_kkt`, `ellipticSampledBlockTT_rank_le_seven`,
  `approxNewtonStep_elliptic_rank_le_seven`.

## Source correspondence

- `sparsity2.tex` (`arXiv:2411.03989`, `2025-09-17` staged revision)
  lines 520–526 and 1497–1520 (`\eqref{eq:kkt_app}`): `ellipticKKTMat`, `ellipticKKTRhs`,
  `irlsControlMat`, `posDef_irlsControlMat`, `lqGrad_eq_zero_iff_forall_ellipticKKTMat`.
- `sparsity2.tex` lines 1521–1550 (`\eqref{eq:yu_app}`): `ellipticYg`, `ellipticY3`, `ellipticY4`,
  `ellipticSchur`, `isUnit_ellipticSchur`, `ellipticQ`, `ellipticLam`, `ellipticU`, `ellipticYu`,
  `ellipticY`, `existsUnique_ellipticKKTMat_solution`.
- `sparsity2.tex` lines 831–844 (Proposition 3) and 1551–1591:
  `ellipticLamTT`, `ellipticUTT`, `ellipticYuTT`, `ellipticStackedTT`,
  `ellipticStackedTT_rank_le_seven_and_solves_kkt`, `ellipticSampledBlockTT_rank_le_seven`,
  `approxNewtonStep_elliptic_rank_le_seven`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2411_03989

open Matrix TensorTrain

/-! ### 1. Appendix A Gauss–Newton / IRLS KKT System (`\eqref{eq:kkt_app}`, lines 1497–1520) -/

section KKTSystem
variable {n_x : ℕ} {X : Fin 4 → Type*}

section BasicKKT
variable (M_y M_u B : Matrix (Fin n_x) (Fin n_x) ℝ) (A : X 0 → Matrix (Fin n_x) (Fin n_x) ℝ)
  (y_d : Fin n_x → ℝ) (g : X 1 → Fin n_x → ℝ) (b₃ : X 2 → Fin n_x → ℝ) (b₄ : X 3 → Fin n_x → ℝ)

/-- Per-parameter `3 × 3` block Gauss–Newton / IRLS KKT matrix
`[M_y, 0, A; 0, M_u, -Bᵀ; A, -B, 0]`. -/
def ellipticKKTMat (x₀ : X 0) :
    Matrix ((Fin n_x ⊕ Fin n_x) ⊕ Fin n_x) ((Fin n_x ⊕ Fin n_x) ⊕ Fin n_x) ℝ :=
  Matrix.fromBlocks3 M_y 0 (A x₀) 0 M_u (-Bᵀ) (A x₀) (-B) 0
theorem ellipticKKTMat_def (x₀ : X 0) : ellipticKKTMat M_y M_u B A x₀ =
    Matrix.fromBlocks3 M_y 0 (A x₀) 0 M_u (-Bᵀ) (A x₀) (-B) 0 := by rfl

/-- Block matrix-vector product of `ellipticKKTMat` on `Matrix.vec3 y u lam`. -/
@[simp, grind =] theorem ellipticKKTMat_mulVec_vec3 (x₀ : X 0) (y u lam : Fin n_x → ℝ) :
    ellipticKKTMat M_y M_u B A x₀ *ᵥ Matrix.vec3 y u lam =
      Matrix.vec3 (M_y *ᵥ y + A x₀ *ᵥ lam) (M_u *ᵥ u - Bᵀ *ᵥ lam) (A x₀ *ᵥ y - B *ᵥ u) := by
  rw [ellipticKKTMat_def, Matrix.fromBlocks3_mulVec_vec3]; simp [sub_eq_add_neg, Matrix.neg_mulVec]

/-- Right-hand side `[M_y y_d, 0, -g(ξ_1) - b_3(ξ_2) - b_4(ξ_3)]` of the elliptic KKT system. -/
def ellipticKKTRhs (ξ : (p : Fin 4) → X p) : (Fin n_x ⊕ Fin n_x) ⊕ Fin n_x → ℝ :=
  Matrix.vec3 (M_y *ᵥ y_d) 0 (-g (ξ 1) - b₃ (ξ 2) - b₄ (ξ 3))
theorem ellipticKKTRhs_def (ξ : (p : Fin 4) → X p) : ellipticKKTRhs M_y y_d g b₃ b₄ ξ =
    Matrix.vec3 (M_y *ᵥ y_d) 0 (-g (ξ 1) - b₃ (ξ 2) - b₄ (ξ 3)) := by rfl

/-- Block-by-block characterization of the elliptic KKT linear system. -/
theorem ellipticKKTMat_mulVec_eq_rhs_iff (ξ : (p : Fin 4) → X p) (y u lam : Fin n_x → ℝ) :
    ellipticKKTMat M_y M_u B A (ξ 0) *ᵥ Matrix.vec3 y u lam = ellipticKKTRhs M_y y_d g b₃ b₄ ξ ↔
      M_y *ᵥ y + A (ξ 0) *ᵥ lam = M_y *ᵥ y_d ∧ M_u *ᵥ u - Bᵀ *ᵥ lam = 0 ∧
        A (ξ 0) *ᵥ y - B *ᵥ u = -g (ξ 1) - b₃ (ξ 2) - b₄ (ξ 3) := by
  rw [ellipticKKTMat_mulVec_vec3, ellipticKKTRhs_def, Matrix.vec3_ext_iff]

/-- Equivalence between `ellipticKKTMat` and the saddle-point sign convention
`fromBlocks3 M_y 0 (-(A x₀)ᵀ) 0 M_u Bᵀ (-A x₀) B 0 *ᵥ vec3 y u (-lam)` for symmetric `A (ξ 0)`. -/
theorem ellipticKKTMat_mulVec_eq_rhs_iff_saddlePoint (ξ : (p : Fin 4) → X p)
    (hAsymm : (A (ξ 0)).IsSymm) (y u lam : Fin n_x → ℝ) :
    ellipticKKTMat M_y M_u B A (ξ 0) *ᵥ Matrix.vec3 y u lam = ellipticKKTRhs M_y y_d g b₃ b₄ ξ ↔
      Matrix.fromBlocks3 M_y 0 (-(A (ξ 0))ᵀ) 0 M_u Bᵀ (-A (ξ 0)) B 0 *ᵥ Matrix.vec3 y u (-lam) =
        Matrix.vec3 (M_y *ᵥ y_d) 0 (g (ξ 1) + b₃ (ξ 2) + b₄ (ξ 3)) := by
  rw [ellipticKKTMat_mulVec_eq_rhs_iff, Matrix.fromBlocks3_mulVec_vec3, Matrix.vec3_ext_iff,
    hAsymm.eq]
  simp only [Matrix.zero_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_zero, add_zero,
    zero_add, neg_neg, sub_eq_add_neg]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    { ext i; have hi := congr_fun h i; simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢; linarith }
end BasicKKT

/-- Symmetry of `ellipticKKTMat` when `M_y`, `M_u`, and `A x₀` are symmetric. -/
theorem isSymm_ellipticKKTMat {M_y M_u : Matrix (Fin n_x) (Fin n_x) ℝ}
    (B : Matrix (Fin n_x) (Fin n_x) ℝ) {A : X 0 → Matrix (Fin n_x) (Fin n_x) ℝ} {x₀ : X 0}
    (hMy : M_y.IsSymm) (hMu : M_u.IsSymm) (hA : (A x₀).IsSymm) :
    (ellipticKKTMat M_y M_u B A x₀).IsSymm := by
  rw [Matrix.IsSymm, ellipticKKTMat_def, Matrix.fromBlocks3_transpose]; simp [hMy.eq, hMu.eq, hA.eq]

/-- Deterministic control Hessian block `α • M_u0 + diag(β w_x / √(‖u_prev‖²_{w_ξ} + ε²))`
arising from the shared-sparsity approximate Hessian (independent of the stochastic sample). -/
def irlsControlMat {κ : Type*} [Fintype κ] (M_u0 : Matrix (Fin n_x) (Fin n_x) ℝ)
    (w_x : Fin n_x → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ) (u_prev : κ × Fin n_x → ℝ) :
    Matrix (Fin n_x) (Fin n_x) ℝ :=
  α • M_u0 + Matrix.diagonal fun i ↦ β * w_x i / Real.sqrt (lqSpatialNormSq w_ξ u_prev i + ε ^ 2)
theorem irlsControlMat_def {κ : Type*} [Fintype κ] (M_u0 : Matrix (Fin n_x) (Fin n_x) ℝ)
    (w_x : Fin n_x → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ) (u_prev : κ × Fin n_x → ℝ) :
    irlsControlMat M_u0 w_x w_ξ α β ε u_prev = α • M_u0 +
      Matrix.diagonal fun i ↦ β * w_x i / Real.sqrt (lqSpatialNormSq w_ξ u_prev i + ε ^ 2) := by rfl

/-- Positive definiteness of `irlsControlMat` when `M_u0` is SPD, `0 < α`, `0 ≤ β`, `0 ≤ w_x`,
`0 ≤ w_ξ`, and `ε ≠ 0`. -/
theorem posDef_irlsControlMat {κ : Type*} [Fintype κ] {M_u0 : Matrix (Fin n_x) (Fin n_x) ℝ}
    {w_x : Fin n_x → ℝ} {w_ξ : κ → ℝ} {α β ε : ℝ} (hMu0 : M_u0.PosDef) (hα : 0 < α)
    (hβ : 0 ≤ β) (hw_x : ∀ i, 0 ≤ w_x i) (hw_ξ : ∀ j, 0 ≤ w_ξ j) (hε : ε ≠ 0)
    (u_prev : κ × Fin n_x → ℝ) :
    (irlsControlMat M_u0 w_x w_ξ α β ε u_prev).PosDef :=
  (hMu0.smul hα).add_posSemidef <| Matrix.posSemidef_diagonal_iff.mpr fun i ↦
    div_nonneg (mul_nonneg hβ (hw_x i)) (Real.sqrt_pos.mpr
      (add_pos_of_nonneg_of_pos (lqSpatialNormSq_nonneg hw_ξ u_prev i)
        (sq_pos_of_ne_zero hε))).le

/-- At any stationary point `lqGrad ... (vec3 y u (-lam)) = 0` with positive quadrature weights and
nonzero smoothing `ε ≠ 0`, every sample slice `(y_j, u_j, lam_j)` solves `ellipticKKTMat` with
`M_u = irlsControlMat ... u`. -/
theorem lqGrad_eq_zero_iff_forall_ellipticKKTMat {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M_y M_u0 B : Matrix (Fin n_x) (Fin n_x) ℝ) (A : X 0 → Matrix (Fin n_x) (Fin n_x) ℝ)
    (y_d : Fin n_x → ℝ) (g : X 1 → Fin n_x → ℝ) (b₃ : X 2 → Fin n_x → ℝ)
    (b₄ : X 3 → Fin n_x → ℝ) (ξ_of : κ → (p : Fin 4) → X p) (w_x : Fin n_x → ℝ) {w_ξ : κ → ℝ}
    (hw_ξ : ∀ j, 0 < w_ξ j) (hAsymm : ∀ j, (A (ξ_of j 0)).IsSymm) (α β : ℝ) {ε : ℝ}
    (hε : ε ≠ 0) (y u lam : κ × Fin n_x → ℝ) :
    lqGrad M_y M_u0 (fun j ↦ A (ξ_of j 0)) (fun _ ↦ B) (fun ⟨_, i⟩ ↦ (M_y *ᵥ y_d) i)
        (fun ⟨j, i⟩ ↦ (-g (ξ_of j 1) - b₃ (ξ_of j 2) - b₄ (ξ_of j 3)) i) w_x w_ξ α β ε
        (Matrix.vec3 y u (-lam)) = 0 ↔
      ∀ j : κ, ellipticKKTMat M_y (irlsControlMat M_u0 w_x w_ξ α β ε u) B A (ξ_of j 0) *ᵥ
          Matrix.vec3 (fun i ↦ y (j, i)) (fun i ↦ u (j, i)) (fun i ↦ lam (j, i)) =
        ellipticKKTRhs M_y y_d g b₃ b₄ (ξ_of j) := by
  rw [lqGrad_eq_zero_iff, blockY_vec3, blockU_vec3, blockLam_vec3]
  simp_rw [ellipticKKTMat_mulVec_eq_rhs_iff]; simp only [funext_iff, Prod.forall, Pi.zero_apply]
  have hY (j : κ) (i : Fin n_x) :
      lqGradY M_y (fun j ↦ A (ξ_of j 0)) (fun ⟨_, i⟩ ↦ (M_y *ᵥ y_d) i) w_ξ y (-lam) (j, i) = 0 ↔
        (M_y *ᵥ (fun i' ↦ y (j, i')) + A (ξ_of j 0) *ᵥ fun i' ↦ lam (j, i')) i =
          (M_y *ᵥ y_d) i := by
    rw [lqGradY_def, weightKronecker_mulVec, mul_eq_zero, or_iff_right (hw_ξ j).ne']
    simp only [Pi.sub_apply, Pi.add_apply, one_kronecker_eq_blockDiagMatrix,
      blockDiagMatrix_transpose, blockDiagMatrix_mulVec, (hAsymm j).eq, Matrix.mulVec_neg,
      Pi.neg_apply]; constructor <;> intro h <;> linarith
  have hU (j : κ) (i : Fin n_x) : lqGradU M_u0 (fun _ ↦ B) w_x w_ξ α β ε u (-lam) (j, i) = 0 ↔
      (irlsControlMat M_u0 w_x w_ξ α β ε u *ᵥ (fun i' ↦ u (j, i')) -
        Bᵀ *ᵥ fun i' ↦ lam (j, i')) i = 0 := by
    have hr : Real.sqrt (lqSpatialNormSq w_ξ u i + ε ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos
        (lqSpatialNormSq_nonneg (fun j' ↦ (hw_ξ j').le) u i) (sq_pos_of_ne_zero hε))).ne'
    have hdiv : β * w_x i * u (j, i) / Real.sqrt (lqSpatialNormSq w_ξ u i + ε ^ 2) =
        (β * w_x i / Real.sqrt (lqSpatialNormSq w_ξ u i + ε ^ 2)) * u (j, i) :=
      (div_eq_iff hr).mpr (by rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hr])
    rw [lqGradU_def, weightKronecker_mulVec, mul_eq_zero, or_iff_right (hw_ξ j).ne',
      irlsControlMat_def]
    simp only [Pi.sub_apply, Matrix.add_mulVec, Pi.add_apply, Matrix.smul_mulVec, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec_diagonal, one_kronecker_eq_blockDiagMatrix,
      blockDiagMatrix_transpose, blockDiagMatrix_mulVec, Matrix.mulVec_neg, Pi.neg_apply,
      lqUnweightedPenaltyGrad_apply, ← lqSpatialNormSq_apply]
    rw [hdiv]
    constructor <;> intro h <;> linarith
  have hL (j : κ) (i : Fin n_x) :
      lqGradLam (fun j ↦ A (ξ_of j 0)) (fun _ ↦ B)
          (fun ⟨j, i⟩ ↦ (-g (ξ_of j 1) - b₃ (ξ_of j 2) - b₄ (ξ_of j 3)) i) w_ξ y u (j, i) = 0 ↔
        (A (ξ_of j 0) *ᵥ (fun i' ↦ y (j, i')) - B *ᵥ fun i' ↦ u (j, i')) i =
          (-g (ξ_of j 1) - b₃ (ξ_of j 2) - b₄ (ξ_of j 3)) i := by
    rw [lqGradLam_def, weightKronecker_mulVec, mul_eq_zero, or_iff_right (hw_ξ j).ne']
    simp only [Pi.add_apply, Pi.sub_apply, Matrix.neg_mulVec, Pi.neg_apply, blockDiagMatrix_mulVec]
    constructor <;> intro h <;> linarith
  simp_rw [hY, hU, hL]; exact ⟨fun ⟨hy, hu, hl⟩ j ↦ ⟨hy j, hu j, hl j⟩,
    fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2.1, fun j ↦ (h j).2.2⟩⟩
end KKTSystem

/-! ### 2. 4-Way State Splitting & Schur Complement (`\eqref{eq:yu_app}`, lines 1521–1550) -/

section SchurSolution
variable {n_x : ℕ} {X : Fin 4 → Type*}

private lemma mul_inv_of_isUnit {M : Matrix (Fin n_x) (Fin n_x) ℝ} (hM : IsUnit M) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M (by simpa using hM.map Matrix.detMonoidHom)
private lemma inv_mul_of_isUnit {M : Matrix (Fin n_x) (Fin n_x) ℝ} (hM : IsUnit M) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M (by simpa using hM.map Matrix.detMonoidHom)
private lemma isUnit_of_mulVec_eq_zero {γ : Type*} [Fintype γ] [DecidableEq γ] {M : Matrix γ γ ℝ}
    (h : ∀ v, M *ᵥ v = 0 → v = 0) : IsUnit M :=
  Matrix.mulVec_injective_iff_isUnit.mp fun u₁ u₂ heq ↦
    sub_eq_zero.mp (h (u₁ - u₂) (by rw [Matrix.mulVec_sub, heq, sub_self]))
private lemma mulVec_neg_inv {M : Matrix (Fin n_x) (Fin n_x) ℝ} (hM : IsUnit M) (v : Fin n_x → ℝ) :
    M *ᵥ (-M⁻¹ *ᵥ v) = -v := by
  rw [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec, mul_inv_of_isUnit hM,
    Matrix.one_mulVec]

section StateSplit
variable (A : X 0 → Matrix (Fin n_x) (Fin n_x) ℝ) (g : X 1 → Fin n_x → ℝ)
  (b₃ : X 2 → Fin n_x → ℝ) (b₄ : X 3 → Fin n_x → ℝ) (ξ : (p : Fin 4) → X p)

/-- Source-term state component `y_g(ξ) = -A(ξ_0)⁻¹ g(ξ_1)`. -/
def ellipticYg : Fin n_x → ℝ := -(A (ξ 0))⁻¹ *ᵥ g (ξ 1)
theorem ellipticYg_def : ellipticYg A g ξ = -(A (ξ 0))⁻¹ *ᵥ g (ξ 1) := by rfl
@[simp, grind =] theorem ellipticYg_apply (i : Fin n_x) :
    ellipticYg A g ξ i = (-(A (ξ 0))⁻¹ *ᵥ g (ξ 1)) i := by rfl
/-- Left-boundary state component `y_3(ξ) = -A(ξ_0)⁻¹ b_3(ξ_2)`. -/
def ellipticY3 : Fin n_x → ℝ := -(A (ξ 0))⁻¹ *ᵥ b₃ (ξ 2)
theorem ellipticY3_def : ellipticY3 A b₃ ξ = -(A (ξ 0))⁻¹ *ᵥ b₃ (ξ 2) := by rfl
@[simp, grind =] theorem ellipticY3_apply (i : Fin n_x) :
    ellipticY3 A b₃ ξ i = (-(A (ξ 0))⁻¹ *ᵥ b₃ (ξ 2)) i := by rfl
/-- Right-boundary state component `y_4(ξ) = -A(ξ_0)⁻¹ b_4(ξ_3)`. -/
def ellipticY4 : Fin n_x → ℝ := -(A (ξ 0))⁻¹ *ᵥ b₄ (ξ 3)
theorem ellipticY4_def : ellipticY4 A b₄ ξ = -(A (ξ 0))⁻¹ *ᵥ b₄ (ξ 3) := by rfl
@[simp, grind =] theorem ellipticY4_apply (i : Fin n_x) :
    ellipticY4 A b₄ ξ i = (-(A (ξ 0))⁻¹ *ᵥ b₄ (ξ 3)) i := by rfl
end StateSplit

/-- `y_g(ξ)` solves `A(ξ_0) y_g(ξ) = -g(ξ_1)` whenever `A(ξ_0)` is invertible. -/
theorem mulVec_ellipticYg {A : X 0 → Matrix (Fin n_x) (Fin n_x) ℝ} (g : X 1 → Fin n_x → ℝ)
    {ξ : (p : Fin 4) → X p} (hA : IsUnit (A (ξ 0))) : A (ξ 0) *ᵥ ellipticYg A g ξ = -g (ξ 1) :=
  mulVec_neg_inv hA (g (ξ 1))
/-- `y_3(ξ)` solves `A(ξ_0) y_3(ξ) = -b_3(ξ_2)` whenever `A(ξ_0)` is invertible. -/
theorem mulVec_ellipticY3 {A : X 0 → Matrix (Fin n_x) (Fin n_x) ℝ} (b₃ : X 2 → Fin n_x → ℝ)
    {ξ : (p : Fin 4) → X p} (hA : IsUnit (A (ξ 0))) : A (ξ 0) *ᵥ ellipticY3 A b₃ ξ = -b₃ (ξ 2) :=
  mulVec_neg_inv hA (b₃ (ξ 2))
/-- `y_4(ξ)` solves `A(ξ_0) y_4(ξ) = -b_4(ξ_3)` whenever `A(ξ_0)` is invertible. -/
theorem mulVec_ellipticY4 {A : X 0 → Matrix (Fin n_x) (Fin n_x) ℝ} (b₄ : X 3 → Fin n_x → ℝ)
    {ξ : (p : Fin 4) → X p} (hA : IsUnit (A (ξ 0))) : A (ξ 0) *ᵥ ellipticY4 A b₄ ξ = -b₄ (ξ 3) :=
  mulVec_neg_inv hA (b₄ (ξ 3))

/-- Schur complement matrix `S(x₀) = I + A(x₀)⁻¹ M_y A(x₀)⁻¹ B M_u⁻¹ Bᵀ` depending only on `x₀`. -/
def ellipticSchur (M_y M_u B : Matrix (Fin n_x) (Fin n_x) ℝ)
    (A : X 0 → Matrix (Fin n_x) (Fin n_x) ℝ) (x₀ : X 0) : Matrix (Fin n_x) (Fin n_x) ℝ :=
  1 + (A x₀)⁻¹ * M_y * (A x₀)⁻¹ * B * M_u⁻¹ * Bᵀ
theorem ellipticSchur_def (M_y M_u B : Matrix (Fin n_x) (Fin n_x) ℝ)
    (A : X 0 → Matrix (Fin n_x) (Fin n_x) ℝ) (x₀ : X 0) :
    ellipticSchur M_y M_u B A x₀ = 1 + (A x₀)⁻¹ * M_y * (A x₀)⁻¹ * B * M_u⁻¹ * Bᵀ := by rfl
/-- Invertibility of `ellipticSchur`: for symmetric invertible `A x₀`, positive semidefinite `M_y`,
and symmetric positive definite `M_u`, `ellipticSchur M_y M_u B A x₀` is a unit. -/
theorem isUnit_ellipticSchur {M_y M_u : Matrix (Fin n_x) (Fin n_x) ℝ}
    (B : Matrix (Fin n_x) (Fin n_x) ℝ) {A : X 0 → Matrix (Fin n_x) (Fin n_x) ℝ} {x₀ : X 0}
    (hAsymm : (A x₀).IsSymm) (hA : IsUnit (A x₀)) (hMy : M_y.PosSemidef) (hMu : M_u.PosDef) :
    IsUnit (ellipticSchur M_y M_u B A x₀) := by
  let G : Matrix (Fin n_x) (Fin n_x) ℝ := (A x₀)⁻¹ * M_y * (A x₀)⁻¹
  let K : Matrix (Fin n_x) (Fin n_x) ℝ := B * M_u⁻¹ * Bᵀ
  have hS : ellipticSchur M_y M_u B A x₀ = 1 + G * K := by
    simp only [ellipticSchur_def, G, K, Matrix.mul_assoc]
  rw [hS]; refine isUnit_of_mulVec_eq_zero fun v hv ↦ ?_
  have hv_eq : v = -(G *ᵥ (K *ᵥ v)) := eq_neg_of_add_eq_zero_left
    (by rwa [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at hv)
  have hAinvT : ((A x₀)⁻¹)ᵀ = (A x₀)⁻¹ := by
    have hmul : ((A x₀)⁻¹)ᵀ * A x₀ = 1 := by
      calc ((A x₀)⁻¹)ᵀ * A x₀ = ((A x₀)⁻¹)ᵀ * (A x₀)ᵀ := by rw [hAsymm.eq]
        _ = (A x₀ * (A x₀)⁻¹)ᵀ := (Matrix.transpose_mul (A x₀) (A x₀)⁻¹).symm
        _ = 1 := by rw [mul_inv_of_isUnit hA, Matrix.transpose_one]
    calc ((A x₀)⁻¹)ᵀ = (((A x₀)⁻¹)ᵀ * A x₀) * (A x₀)⁻¹ := by
            rw [Matrix.mul_assoc, mul_inv_of_isUnit hA, Matrix.mul_one]
      _ = (A x₀)⁻¹ := by rw [hmul, Matrix.one_mul]
  have hG_nonneg : 0 ≤ (K *ᵥ v) ⬝ᵥ (G *ᵥ (K *ᵥ v)) := by
    have hpos := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hMy).2 ((A x₀)⁻¹ *ᵥ (K *ᵥ v))
    simpa only [star_trivial, G, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hAinvT] using hpos
  let z : Fin n_x → ℝ := M_u⁻¹ *ᵥ (Bᵀ *ᵥ v)
  have hKv_eq : K *ᵥ v = B *ᵥ z := by simp only [K, z, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hz_dot : z ⬝ᵥ (M_u *ᵥ z) = (K *ᵥ v) ⬝ᵥ v := by
    have hMuz : M_u *ᵥ z = Bᵀ *ᵥ v := by
      dsimp only [z]; rw [Matrix.mulVec_mulVec, mul_inv_of_isUnit hMu.isUnit, Matrix.one_mulVec]
    rw [hMuz, hKv_eq, dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  have hz0 : z = 0 := by
    by_contra hzne; have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hMu).2 hzne
    simp only [star_trivial] at hpos
    have hv_dot : (K *ᵥ v) ⬝ᵥ v = -((K *ᵥ v) ⬝ᵥ (G *ᵥ (K *ᵥ v))) := by
      conv_lhs => rhs; rw [hv_eq]
      exact dotProduct_neg _ _
    rw [hz_dot, hv_dot] at hpos; linarith
  rw [hv_eq, hKv_eq, hz0, Matrix.mulVec_zero, Matrix.mulVec_zero, neg_zero]

section ExplicitDefs
variable (M_y M_u B : Matrix (Fin n_x) (Fin n_x) ℝ) (A : X 0 → Matrix (Fin n_x) (Fin n_x) ℝ)
  (y_d : Fin n_x → ℝ) (g : X 1 → Fin n_x → ℝ) (b₃ : X 2 → Fin n_x → ℝ) (b₄ : X 3 → Fin n_x → ℝ)
  (ξ : (p : Fin 4) → X p)
/-- Multiplier operator `Q(x₀) = S(x₀)⁻¹ A(x₀)⁻¹ M_y` depending only on `x₀`. -/
def ellipticQ (x₀ : X 0) : Matrix (Fin n_x) (Fin n_x) ℝ :=
  (ellipticSchur M_y M_u B A x₀)⁻¹ * (A x₀)⁻¹ * M_y
theorem ellipticQ_def (x₀ : X 0) :
    ellipticQ M_y M_u B A x₀ = (ellipticSchur M_y M_u B A x₀)⁻¹ * (A x₀)⁻¹ * M_y := by rfl
/-- Explicit Lagrange multiplier `λ(ξ) = Q(ξ_0) (y_d - y_g(ξ) - y_3(ξ) - y_4(ξ))`. -/
def ellipticLam : Fin n_x → ℝ :=
  ellipticQ M_y M_u B A (ξ 0) *ᵥ (y_d - ellipticYg A g ξ - ellipticY3 A b₃ ξ - ellipticY4 A b₄ ξ)
theorem ellipticLam_def : ellipticLam M_y M_u B A y_d g b₃ b₄ ξ =
    ellipticQ M_y M_u B A (ξ 0) *ᵥ
      (y_d - ellipticYg A g ξ - ellipticY3 A b₃ ξ - ellipticY4 A b₄ ξ) := by rfl
/-- Explicit control solution `u(ξ) = M_u⁻¹ Bᵀ λ(ξ)`. -/
def ellipticU : Fin n_x → ℝ := (M_u⁻¹ * Bᵀ) *ᵥ ellipticLam M_y M_u B A y_d g b₃ b₄ ξ
theorem ellipticU_def : ellipticU M_y M_u B A y_d g b₃ b₄ ξ =
    (M_u⁻¹ * Bᵀ) *ᵥ ellipticLam M_y M_u B A y_d g b₃ b₄ ξ := by rfl
/-- Control-induced state component `y_u(ξ) = A(ξ_0)⁻¹ B u(ξ)`. -/
def ellipticYu : Fin n_x → ℝ := ((A (ξ 0))⁻¹ * B) *ᵥ ellipticU M_y M_u B A y_d g b₃ b₄ ξ
theorem ellipticYu_def : ellipticYu M_y M_u B A y_d g b₃ b₄ ξ =
    ((A (ξ 0))⁻¹ * B) *ᵥ ellipticU M_y M_u B A y_d g b₃ b₄ ξ := by rfl
/-- Direct representation `y_u(ξ) = (A(ξ_0)⁻¹ B M_u⁻¹ Bᵀ) λ(ξ)`. -/
theorem ellipticYu_eq_mul_ellipticLam : ellipticYu M_y M_u B A y_d g b₃ b₄ ξ =
    ((A (ξ 0))⁻¹ * B * M_u⁻¹ * Bᵀ) *ᵥ ellipticLam M_y M_u B A y_d g b₃ b₄ ξ := by
  rw [ellipticYu_def, ellipticU_def, Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
/-- Full 4-way split state `y(ξ) = y_u(ξ) + y_g(ξ) + y_3(ξ) + y_4(ξ)`. -/
def ellipticY : Fin n_x → ℝ :=
  ellipticYu M_y M_u B A y_d g b₃ b₄ ξ + ellipticYg A g ξ + ellipticY3 A b₃ ξ + ellipticY4 A b₄ ξ
theorem ellipticY_def : ellipticY M_y M_u B A y_d g b₃ b₄ ξ =
    ellipticYu M_y M_u B A y_d g b₃ b₄ ξ + ellipticYg A g ξ + ellipticY3 A b₃ ξ +
      ellipticY4 A b₄ ξ := by rfl
end ExplicitDefs

section SolutionTheorems
variable {M_y M_u : Matrix (Fin n_x) (Fin n_x) ℝ} (B : Matrix (Fin n_x) (Fin n_x) ℝ)
  {A : X 0 → Matrix (Fin n_x) (Fin n_x) ℝ} (y_d : Fin n_x → ℝ) (g : X 1 → Fin n_x → ℝ)
  (b₃ : X 2 → Fin n_x → ℝ) (b₄ : X 3 → Fin n_x → ℝ)
/-- `y_u(ξ)` solves `A(ξ_0) y_u(ξ) = B u(ξ)` whenever `A(ξ_0)` is invertible. -/
theorem mulVec_ellipticYu (M_y M_u : Matrix (Fin n_x) (Fin n_x) ℝ) {ξ : (p : Fin 4) → X p}
    (hA : IsUnit (A (ξ 0))) : A (ξ 0) *ᵥ ellipticYu M_y M_u B A y_d g b₃ b₄ ξ =
      B *ᵥ ellipticU M_y M_u B A y_d g b₃ b₄ ξ := by
  rw [ellipticYu_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, mul_inv_of_isUnit hA,
    Matrix.one_mul]
/-- Schur-complement equation `S(ξ_0) λ(ξ) = A(ξ_0)⁻¹ M_y (y_d - y_g(ξ) - y_3(ξ) - y_4(ξ))`. -/
theorem ellipticSchur_mulVec_ellipticLam {ξ : (p : Fin 4) → X p} (hAsymm : (A (ξ 0)).IsSymm)
    (hA : IsUnit (A (ξ 0))) (hMy : M_y.PosSemidef) (hMu : M_u.PosDef) :
    ellipticSchur M_y M_u B A (ξ 0) *ᵥ ellipticLam M_y M_u B A y_d g b₃ b₄ ξ =
      ((A (ξ 0))⁻¹ * M_y) *ᵥ (y_d - ellipticYg A g ξ - ellipticY3 A b₃ ξ - ellipticY4 A b₄ ξ) := by
  rw [ellipticLam_def, ellipticQ_def, Matrix.mulVec_mulVec]
  simp only [← Matrix.mul_assoc, mul_inv_of_isUnit (isUnit_ellipticSchur B hAsymm hA hMy hMu),
    Matrix.one_mul]

/-- Exact KKT solution theorem: `[ellipticY, ellipticU, ellipticLam]` solves `ellipticKKTMat`. -/
theorem ellipticKKTMat_mulVec_solution {ξ : (p : Fin 4) → X p} (hAsymm : (A (ξ 0)).IsSymm)
    (hA : IsUnit (A (ξ 0))) (hMy : M_y.PosSemidef) (hMu : M_u.PosDef) :
    ellipticKKTMat M_y M_u B A (ξ 0) *ᵥ
        Matrix.vec3 (ellipticY M_y M_u B A y_d g b₃ b₄ ξ)
          (ellipticU M_y M_u B A y_d g b₃ b₄ ξ) (ellipticLam M_y M_u B A y_d g b₃ b₄ ξ) =
      ellipticKKTRhs M_y y_d g b₃ b₄ ξ := by
  rw [ellipticKKTMat_mulVec_eq_rhs_iff]; refine ⟨?_, ?_, ?_⟩
  · have hschur := congr_arg (A (ξ 0) *ᵥ ·)
      (ellipticSchur_mulVec_ellipticLam B y_d g b₃ b₄ hAsymm hA hMy hMu)
    rw [ellipticSchur_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hschur
    simp only [← Matrix.mul_assoc, mul_inv_of_isUnit hA, Matrix.one_mul] at hschur
    have hyu : (M_y * (A (ξ 0))⁻¹ * B * M_u⁻¹ * Bᵀ) *ᵥ ellipticLam M_y M_u B A y_d g b₃ b₄ ξ =
        M_y *ᵥ ellipticYu M_y M_u B A y_d g b₃ b₄ ξ := by
      rw [ellipticYu_eq_mul_ellipticLam, Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
    rw [hyu, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_sub] at hschur
    rw [ellipticY_def, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add]
    ext i; have hi := congr_fun hschur i; simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith
  · rw [ellipticU_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, mul_inv_of_isUnit hMu.isUnit,
      Matrix.one_mul, sub_self]
  · rw [ellipticY_def, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add,
      mulVec_ellipticYu B y_d g b₃ b₄ M_y M_u hA, mulVec_ellipticYg g hA,
      mulVec_ellipticY3 b₃ hA, mulVec_ellipticY4 b₄ hA]
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring

/-- Nonsingularity of `ellipticKKTMat` when `A x₀` is symmetric invertible, `M_y` is PSD, and
`M_u` is SPD. -/
theorem isUnit_ellipticKKTMat {x₀ : X 0} (hAsymm : (A x₀).IsSymm) (hA : IsUnit (A x₀))
    (hMy : M_y.PosSemidef) (hMu : M_u.PosDef) : IsUnit (ellipticKKTMat M_y M_u B A x₀) := by
  refine isUnit_of_mulVec_eq_zero fun s hs ↦ ?_; rw [← Matrix.vec3_surjective s] at hs ⊢
  set y : Fin n_x → ℝ := fun i ↦ s (Sum.inl (Sum.inl i))
  set u : Fin n_x → ℝ := fun i ↦ s (Sum.inl (Sum.inr i))
  set lam : Fin n_x → ℝ := fun i ↦ s (Sum.inr i)
  rw [ellipticKKTMat_mulVec_vec3, Matrix.vec3_eq_zero_iff] at hs; rcases hs with ⟨h1, h2, h3⟩
  have hu : u = (M_u⁻¹ * Bᵀ) *ᵥ lam := by
    rw [← Matrix.one_mulVec u, ← inv_mul_of_isUnit hMu.isUnit, ← Matrix.mulVec_mulVec,
      sub_eq_zero.mp h2, Matrix.mulVec_mulVec]
  have hy : y = ((A x₀)⁻¹ * B * M_u⁻¹ * Bᵀ) *ᵥ lam := by
    rw [← Matrix.one_mulVec y, ← inv_mul_of_isUnit hA, ← Matrix.mulVec_mulVec, sub_eq_zero.mp h3,
      hu, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
  have hS_lam : ellipticSchur M_y M_u B A x₀ *ᵥ lam = 0 := by
    have hAinv1 := congr_arg ((A x₀)⁻¹ *ᵥ ·) h1
    rw [Matrix.mulVec_zero, Matrix.mulVec_add, hy, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, inv_mul_of_isUnit hA, Matrix.one_mulVec] at hAinv1
    rw [ellipticSchur_def, Matrix.add_mulVec, Matrix.one_mulVec]
    simp only [← Matrix.mul_assoc] at hAinv1 ⊢; rwa [add_comm] at hAinv1
  have hlam0 : lam = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr
    (isUnit_ellipticSchur B hAsymm hA hMy hMu)) (by rw [hS_lam, Matrix.mulVec_zero])
  rw [hlam0, hu, hy, hlam0, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.vec3_zero]
/-- Unique characterization of the solution to `ellipticKKTMat *ᵥ s = ellipticKKTRhs`. -/
theorem ellipticKKTMat_mulVec_eq_rhs_iff_eq_solution {ξ : (p : Fin 4) → X p}
    (hAsymm : (A (ξ 0)).IsSymm) (hA : IsUnit (A (ξ 0))) (hMy : M_y.PosSemidef) (hMu : M_u.PosDef)
    (s : (Fin n_x ⊕ Fin n_x) ⊕ Fin n_x → ℝ) :
    ellipticKKTMat M_y M_u B A (ξ 0) *ᵥ s = ellipticKKTRhs M_y y_d g b₃ b₄ ξ ↔
      s = Matrix.vec3 (ellipticY M_y M_u B A y_d g b₃ b₄ ξ)
        (ellipticU M_y M_u B A y_d g b₃ b₄ ξ) (ellipticLam M_y M_u B A y_d g b₃ b₄ ξ) := by
  have hsol := ellipticKKTMat_mulVec_solution B y_d g b₃ b₄ hAsymm hA hMy hMu
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_ellipticKKTMat B hAsymm hA hMy hMu)
  exact ⟨fun hs ↦ hinj (hs.trans hsol.symm), fun hs ↦ hs ▸ hsol⟩
/-- Existence and uniqueness of the KKT solution `[y(ξ), u(ξ), λ(ξ)]`. -/
theorem existsUnique_ellipticKKTMat_solution {ξ : (p : Fin 4) → X p} (hAsymm : (A (ξ 0)).IsSymm)
    (hA : IsUnit (A (ξ 0))) (hMy : M_y.PosSemidef) (hMu : M_u.PosDef) :
    ∃! s : (Fin n_x ⊕ Fin n_x) ⊕ Fin n_x → ℝ,
      ellipticKKTMat M_y M_u B A (ξ 0) *ᵥ s = ellipticKKTRhs M_y y_d g b₃ b₄ ξ :=
  ⟨_, ellipticKKTMat_mulVec_solution B y_d g b₃ b₄ hAsymm hA hMy hMu, fun s hs ↦
    (ellipticKKTMat_mulVec_eq_rhs_iff_eq_solution B y_d g b₃ b₄ hAsymm hA hMy hMu s).mp hs⟩
end SolutionTheorems
end SchurSolution

/-! ### 3. Proposition 3: Rank `≤ 4` & Rank `≤ 7` Block TT (lines 831–844, 1551–1591) -/
section RankBound
variable {n_x : ℕ} {X : Fin 4 → Type*}
/-- Scalar factor on `Fin 4` equal to `φ x_p` at mode `q` and `1` at all other modes `p ≠ q`. -/
def ellipticModeFactor (q : Fin 4) (φ : X q → ℝ) (p : Fin 4) (x_p : X p) : ℝ :=
  if h : p = q then φ (h ▸ x_p) else 1
theorem ellipticModeFactor_def (q : Fin 4) (φ : X q → ℝ) (p : Fin 4) (x_p : X p) :
    ellipticModeFactor q φ p x_p = if h : p = q then φ (h ▸ x_p) else 1 := by rfl
@[simp, grind =] theorem ellipticModeFactor_self (q : Fin 4) (φ : X q → ℝ) (x_q : X q) :
    ellipticModeFactor q φ q x_q = φ x_q := by simp [ellipticModeFactor_def]
@[simp, grind =] theorem ellipticModeFactor_ne {q p : Fin 4} (hpq : p ≠ q) (φ : X q → ℝ)
    (x_p : X p) : ellipticModeFactor q φ p x_p = 1 := by simp [ellipticModeFactor_def, hpq]
private lemma eval_ofRankOne_const {m : ℕ} (v : X 0 → Fin m → ℝ) (ξ : (p : Fin 4) → X p) :
    (SemiDiscreteBlockTT.ofRankOne v (fun _ _ ↦ (1 : ℝ))).eval ξ = v (ξ 0) := by
  rw [SemiDiscreteBlockTT.eval_ofRankOne, Finset.prod_const_one, one_smul]; rfl
private lemma eval_ofRankOne_modeFactor {m : ℕ} (v : X 0 → Fin m → ℝ) {q : Fin 4} (hq0 : q ≠ 0)
    (φ : X q → ℝ) (ξ : (p : Fin 4) → X p) :
    (SemiDiscreteBlockTT.ofRankOne v (ellipticModeFactor q φ)).eval ξ = φ (ξ q) • v (ξ 0) := by
  rw [SemiDiscreteBlockTT.eval_ofRankOne]
  change (∏ p ∈ Finset.univ.erase (0 : Fin 4), ellipticModeFactor q φ p (ξ p)) • v (ξ 0) = _
  rw [Finset.prod_eq_single q (fun p _ hpq ↦ ellipticModeFactor_ne hpq φ (ξ p))
    (fun hq ↦ absurd (Finset.mem_erase.mpr ⟨hq0, Finset.mem_univ q⟩) hq), ellipticModeFactor_self]

section RankOneStates
variable (A : X 0 → Matrix (Fin n_x) (Fin n_x) ℝ)
/-- Rank-1 semi-discrete Block TT for `y_g(ξ) = -A(ξ_0)⁻¹ (φ_g(ξ_1) • g₀)`. -/
def ellipticYgTT (g₀ : Fin n_x → ℝ) (φ_g : X 1 → ℝ) : SemiDiscreteBlockTT 4 n_x X (fun _ ↦ 1) ℝ :=
  SemiDiscreteBlockTT.ofRankOne (fun x₀ ↦ -(A x₀)⁻¹ *ᵥ g₀) (ellipticModeFactor 1 φ_g)
theorem ellipticYgTT_def (g₀ : Fin n_x → ℝ) (φ_g : X 1 → ℝ) : ellipticYgTT A g₀ φ_g =
    SemiDiscreteBlockTT.ofRankOne (fun x₀ ↦ -(A x₀)⁻¹ *ᵥ g₀) (ellipticModeFactor 1 φ_g) := by rfl
@[simp, grind =] theorem eval_ellipticYgTT (g₀ : Fin n_x → ℝ) (φ_g : X 1 → ℝ)
    (ξ : (p : Fin 4) → X p) :
    (ellipticYgTT A g₀ φ_g).eval ξ = ellipticYg A (fun x₁ ↦ φ_g x₁ • g₀) ξ := by
  rw [ellipticYgTT_def, eval_ofRankOne_modeFactor _ (by decide) φ_g ξ, ellipticYg_def,
    Matrix.mulVec_smul]
/-- Rank-1 semi-discrete Block TT for `y_3(ξ) = -A(ξ_0)⁻¹ (φ_3(ξ_2) • b₃₀)`. -/
def ellipticY3TT (b₃₀ : Fin n_x → ℝ) (φ₃ : X 2 → ℝ) : SemiDiscreteBlockTT 4 n_x X (fun _ ↦ 1) ℝ :=
  SemiDiscreteBlockTT.ofRankOne (fun x₀ ↦ -(A x₀)⁻¹ *ᵥ b₃₀) (ellipticModeFactor 2 φ₃)
theorem ellipticY3TT_def (b₃₀ : Fin n_x → ℝ) (φ₃ : X 2 → ℝ) : ellipticY3TT A b₃₀ φ₃ =
    SemiDiscreteBlockTT.ofRankOne (fun x₀ ↦ -(A x₀)⁻¹ *ᵥ b₃₀) (ellipticModeFactor 2 φ₃) := by rfl
@[simp, grind =] theorem eval_ellipticY3TT (b₃₀ : Fin n_x → ℝ) (φ₃ : X 2 → ℝ)
    (ξ : (p : Fin 4) → X p) :
    (ellipticY3TT A b₃₀ φ₃).eval ξ = ellipticY3 A (fun x₂ ↦ φ₃ x₂ • b₃₀) ξ := by
  rw [ellipticY3TT_def, eval_ofRankOne_modeFactor _ (by decide) φ₃ ξ, ellipticY3_def,
    Matrix.mulVec_smul]
/-- Rank-1 semi-discrete Block TT for `y_4(ξ) = -A(ξ_0)⁻¹ (φ_4(ξ_3) • b₄₀)`. -/
def ellipticY4TT (b₄₀ : Fin n_x → ℝ) (φ₄ : X 3 → ℝ) : SemiDiscreteBlockTT 4 n_x X (fun _ ↦ 1) ℝ :=
  SemiDiscreteBlockTT.ofRankOne (fun x₀ ↦ -(A x₀)⁻¹ *ᵥ b₄₀) (ellipticModeFactor 3 φ₄)
theorem ellipticY4TT_def (b₄₀ : Fin n_x → ℝ) (φ₄ : X 3 → ℝ) : ellipticY4TT A b₄₀ φ₄ =
    SemiDiscreteBlockTT.ofRankOne (fun x₀ ↦ -(A x₀)⁻¹ *ᵥ b₄₀) (ellipticModeFactor 3 φ₄) := by rfl
@[simp, grind =] theorem eval_ellipticY4TT (b₄₀ : Fin n_x → ℝ) (φ₄ : X 3 → ℝ)
    (ξ : (p : Fin 4) → X p) :
    (ellipticY4TT A b₄₀ φ₄).eval ξ = ellipticY4 A (fun x₃ ↦ φ₄ x₃ • b₄₀) ξ := by
  rw [ellipticY4TT_def, eval_ofRankOne_modeFactor _ (by decide) φ₄ ξ, ellipticY4_def,
    Matrix.mulVec_smul]
end RankOneStates

/-- TT rank vector `![1, 4, 4, 4, 1]` for the 4-term direct-sum decomposition of `λ`, `u`, `y_u`. -/
def ellipticLamRank : Fin 5 → ℕ :=
  sumRank (sumRank (sumRank (fun _ ↦ 1) (fun _ ↦ 1)) (fun _ ↦ 1)) (fun _ ↦ 1)
theorem ellipticLamRank_def : ellipticLamRank =
    sumRank (sumRank (sumRank (fun _ ↦ 1) (fun _ ↦ 1)) (fun _ ↦ 1)) (fun _ ↦ 1) := by rfl
@[simp, grind =] theorem ellipticLamRank_zero : ellipticLamRank 0 = 1 :=
  by rw [ellipticLamRank_def, sumRank_zero]
@[simp, grind =] theorem ellipticLamRank_last : ellipticLamRank (Fin.last 4) = 1 :=
  by rw [ellipticLamRank_def, sumRank_last]
instance instNeZeroEllipticLamRankZero : NeZero (ellipticLamRank 0) :=
  ⟨by rw [ellipticLamRank_zero]; exact one_ne_zero⟩
instance instNeZeroEllipticLamRankLast : NeZero (ellipticLamRank (Fin.last 4)) :=
  ⟨by rw [ellipticLamRank_last]; exact one_ne_zero⟩
theorem ellipticLamRank_eq_vec : ellipticLamRank = ![1, 4, 4, 4, 1] := by
  ext k; fin_cases k <;> simp [ellipticLamRank_def, sumRank_def]
theorem ellipticLamRank_le_four (k : Fin 5) : ellipticLamRank k ≤ 4 := by
  rw [ellipticLamRank_eq_vec]; fin_cases k <;> decide
/-- TT rank vector `![1, 7, 7, 7, 1]` for the stacked KKT solution `[y(ξ), u(ξ), λ(ξ)]`. -/
def ellipticSolRank : Fin 5 → ℕ :=
  sumRank (sumRank (sumRank ellipticLamRank (fun _ ↦ 1)) (fun _ ↦ 1)) (fun _ ↦ 1)
theorem ellipticSolRank_def : ellipticSolRank =
    sumRank (sumRank (sumRank ellipticLamRank (fun _ ↦ 1)) (fun _ ↦ 1)) (fun _ ↦ 1) := by rfl
@[simp, grind =] theorem ellipticSolRank_zero : ellipticSolRank 0 = 1 :=
  by rw [ellipticSolRank_def, sumRank_zero]
@[simp, grind =] theorem ellipticSolRank_last : ellipticSolRank (Fin.last 4) = 1 :=
  by rw [ellipticSolRank_def, sumRank_last]
instance instNeZeroEllipticSolRankZero : NeZero (ellipticSolRank 0) :=
  ⟨by rw [ellipticSolRank_zero]; exact one_ne_zero⟩
instance instNeZeroEllipticSolRankLast : NeZero (ellipticSolRank (Fin.last 4)) :=
  ⟨by rw [ellipticSolRank_last]; exact one_ne_zero⟩
theorem ellipticSolRank_eq_vec : ellipticSolRank = ![1, 7, 7, 7, 1] := by
  ext k; fin_cases k <;> simp [ellipticSolRank_def, ellipticLamRank_eq_vec, sumRank_def]
theorem ellipticSolRank_le_seven (k : Fin 5) : ellipticSolRank k ≤ 7 := by
  rw [ellipticSolRank_eq_vec]; fin_cases k <;> decide

section TTConstructions
variable (M_y M_u B : Matrix (Fin n_x) (Fin n_x) ℝ) (A : X 0 → Matrix (Fin n_x) (Fin n_x) ℝ)
  (y_d g₀ b₃₀ b₄₀ : Fin n_x → ℝ) (φ_g : X 1 → ℝ) (φ₃ : X 2 → ℝ) (φ₄ : X 3 → ℝ)
/-- Rank-`≤ 4` semi-discrete Block TT decomposition of the Lagrange multiplier `λ(ξ)` built as
the 4-term `SemiDiscreteBlockTT.add` direct sum of rank-1 terms. -/
def ellipticLamTT : SemiDiscreteBlockTT 4 n_x X ellipticLamRank ℝ :=
  let T₁ := SemiDiscreteBlockTT.ofRankOne (fun x₀ ↦ ellipticQ M_y M_u B A x₀ *ᵥ y_d) (fun _ _ ↦ 1)
  let T₂ := SemiDiscreteBlockTT.ofRankOne
    (fun x₀ ↦ ellipticQ M_y M_u B A x₀ *ᵥ ((A x₀)⁻¹ *ᵥ g₀)) (ellipticModeFactor 1 φ_g)
  let T₃ := SemiDiscreteBlockTT.ofRankOne
    (fun x₀ ↦ ellipticQ M_y M_u B A x₀ *ᵥ ((A x₀)⁻¹ *ᵥ b₃₀)) (ellipticModeFactor 2 φ₃)
  let T₄ := SemiDiscreteBlockTT.ofRankOne
    (fun x₀ ↦ ellipticQ M_y M_u B A x₀ *ᵥ ((A x₀)⁻¹ *ᵥ b₄₀)) (ellipticModeFactor 3 φ₄)
  ((T₁.add T₂ rfl rfl).add T₃ (sumRank_last _ _) rfl).add T₄ (sumRank_last _ _) rfl
/-- Evaluating `ellipticLamTT` recovers `ellipticLam` pointwise. -/
@[simp, grind =] theorem eval_ellipticLamTT (ξ : (p : Fin 4) → X p) :
    (ellipticLamTT M_y M_u B A y_d g₀ b₃₀ b₄₀ φ_g φ₃ φ₄).eval ξ =
      ellipticLam M_y M_u B A y_d (fun x₁ ↦ φ_g x₁ • g₀) (fun x₂ ↦ φ₃ x₂ • b₃₀)
        (fun x₃ ↦ φ₄ x₃ • b₄₀) ξ := by
  change ((((SemiDiscreteBlockTT.ofRankOne _ _).add _ rfl rfl).add _ (sumRank_last _ _) rfl).add
    _ (sumRank_last _ _) rfl).eval ξ = _
  rw [SemiDiscreteBlockTT.eval_add, Pi.add_apply, SemiDiscreteBlockTT.eval_add, Pi.add_apply,
    SemiDiscreteBlockTT.eval_add, Pi.add_apply, eval_ofRankOne_const,
    eval_ofRankOne_modeFactor _ (by decide), eval_ofRankOne_modeFactor _ (by decide),
    eval_ofRankOne_modeFactor _ (by decide), ellipticLam_def, ellipticYg_def, ellipticY3_def,
    ellipticY4_def]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.neg_mulVec, Matrix.mulVec_neg, Pi.sub_apply, Pi.neg_apply]; ring
/-- Rank-`≤ 4` semi-discrete Block TT for `u(ξ) = M_u⁻¹ Bᵀ λ(ξ)`, differing from `ellipticLamTT`
only in the first core. -/
def ellipticUTT : SemiDiscreteBlockTT 4 n_x X ellipticLamRank ℝ :=
  (ellipticLamTT M_y M_u B A y_d g₀ b₃₀ b₄₀ φ_g φ₃ φ₄).mapLeft fun _ ↦ M_u⁻¹ * Bᵀ
theorem ellipticUTT_def : ellipticUTT M_y M_u B A y_d g₀ b₃₀ b₄₀ φ_g φ₃ φ₄ =
    (ellipticLamTT M_y M_u B A y_d g₀ b₃₀ b₄₀ φ_g φ₃ φ₄).mapLeft fun _ ↦ M_u⁻¹ * Bᵀ := by rfl
@[simp, grind =] theorem ellipticUTT_tailCores (p : Fin 4) (hp : p.1 ≠ 0) (x_p : X p) :
    (ellipticUTT M_y M_u B A y_d g₀ b₃₀ b₄₀ φ_g φ₃ φ₄).tailCores p hp x_p =
      (ellipticLamTT M_y M_u B A y_d g₀ b₃₀ b₄₀ φ_g φ₃ φ₄).tailCores p hp x_p := by
  rw [ellipticUTT_def, SemiDiscreteBlockTT.mapLeft_tailCores]
@[simp, grind =] theorem eval_ellipticUTT (ξ : (p : Fin 4) → X p) :
    (ellipticUTT M_y M_u B A y_d g₀ b₃₀ b₄₀ φ_g φ₃ φ₄).eval ξ =
      ellipticU M_y M_u B A y_d (fun x₁ ↦ φ_g x₁ • g₀) (fun x₂ ↦ φ₃ x₂ • b₃₀)
        (fun x₃ ↦ φ₄ x₃ • b₄₀) ξ := by
  rw [ellipticUTT_def, SemiDiscreteBlockTT.eval_mapLeft, eval_ellipticLamTT, ellipticU_def]
/-- Rank-`≤ 4` semi-discrete Block TT for `y_u(ξ) = A(ξ_0)⁻¹ B M_u⁻¹ Bᵀ λ(ξ)`, differing from
`ellipticLamTT` only in the first core. -/
def ellipticYuTT : SemiDiscreteBlockTT 4 n_x X ellipticLamRank ℝ :=
  (ellipticLamTT M_y M_u B A y_d g₀ b₃₀ b₄₀ φ_g φ₃ φ₄).mapLeft fun x₀ ↦ (A x₀)⁻¹ * B * M_u⁻¹ * Bᵀ
theorem ellipticYuTT_def : ellipticYuTT M_y M_u B A y_d g₀ b₃₀ b₄₀ φ_g φ₃ φ₄ =
    (ellipticLamTT M_y M_u B A y_d g₀ b₃₀ b₄₀ φ_g φ₃ φ₄).mapLeft
      fun x₀ ↦ (A x₀)⁻¹ * B * M_u⁻¹ * Bᵀ := by rfl
@[simp, grind =] theorem ellipticYuTT_tailCores (p : Fin 4) (hp : p.1 ≠ 0) (x_p : X p) :
    (ellipticYuTT M_y M_u B A y_d g₀ b₃₀ b₄₀ φ_g φ₃ φ₄).tailCores p hp x_p =
      (ellipticLamTT M_y M_u B A y_d g₀ b₃₀ b₄₀ φ_g φ₃ φ₄).tailCores p hp x_p := by
  rw [ellipticYuTT_def, SemiDiscreteBlockTT.mapLeft_tailCores]
@[simp, grind =] theorem eval_ellipticYuTT (ξ : (p : Fin 4) → X p) :
    (ellipticYuTT M_y M_u B A y_d g₀ b₃₀ b₄₀ φ_g φ₃ φ₄).eval ξ =
      ellipticYu M_y M_u B A y_d (fun x₁ ↦ φ_g x₁ • g₀) (fun x₂ ↦ φ₃ x₂ • b₃₀)
        (fun x₃ ↦ φ₄ x₃ • b₄₀) ξ := by
  rw [ellipticYuTT_def, SemiDiscreteBlockTT.eval_mapLeft, eval_ellipticLamTT,
    ellipticYu_eq_mul_ellipticLam]; rfl
/-- Rank-`≤ 7` semi-discrete Block TT for `[y(ξ), u(ξ), λ(ξ)]`, obtained by stacking
`[y_u(ξ), u(ξ), λ(ξ)]` from `ellipticLamTT` and adding `[y_g, 0, 0]`, `[y_3, 0, 0]`, `[y_4, 0, 0]`.
-/
def ellipticStackedTT : SemiDiscreteBlockTT 4 (n_x + n_x + n_x) X ellipticSolRank ℝ :=
  let I : X (⟨0, NeZero.pos 4⟩ : Fin 4) → Matrix (Fin n_x) (Fin n_x) ℝ := fun _ ↦ 1
  let Z : X (⟨0, NeZero.pos 4⟩ : Fin 4) → Matrix (Fin n_x) (Fin n_x) ℝ := fun _ ↦ 0
  let S₀ := (ellipticLamTT M_y M_u B A y_d g₀ b₃₀ b₄₀ φ_g φ₃ φ₄).stack3
    (fun x₀ ↦ (A x₀)⁻¹ * B * M_u⁻¹ * Bᵀ) (fun _ ↦ M_u⁻¹ * Bᵀ) I
  (((S₀.add ((ellipticYgTT A g₀ φ_g).stack3 I Z Z) ellipticLamRank_last rfl).add
      ((ellipticY3TT A b₃₀ φ₃).stack3 I Z Z) (sumRank_last _ _) rfl).add
    ((ellipticY4TT A b₄₀ φ₄).stack3 I Z Z) (sumRank_last _ _) rfl)
private lemma eval_ellipticStackedTT_sum (ξ : (p : Fin 4) → X p) (row : Fin (n_x + n_x + n_x)) :
    (ellipticStackedTT M_y M_u B A y_d g₀ b₃₀ b₄₀ φ_g φ₃ φ₄).eval ξ row =
      ((ellipticLamTT M_y M_u B A y_d g₀ b₃₀ b₄₀ φ_g φ₃ φ₄).stack3
        (fun x₀ ↦ (A x₀)⁻¹ * B * M_u⁻¹ * Bᵀ) (fun _ ↦ M_u⁻¹ * Bᵀ) (fun _ ↦ 1)).eval ξ row +
      ((ellipticYgTT A g₀ φ_g).stack3 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)).eval ξ row +
      ((ellipticY3TT A b₃₀ φ₃).stack3 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)).eval ξ row +
      ((ellipticY4TT A b₄₀ φ₄).stack3 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)).eval ξ row := by
  change ((((SemiDiscreteBlockTT.stack3 _ _ _ _).add _ ellipticLamRank_last rfl).add
    _ (sumRank_last _ _) rfl).add _ (sumRank_last _ _) rfl).eval ξ row = _
  simp only [SemiDiscreteBlockTT.eval_add, Pi.add_apply]
/-- First `n_x` block of `(ellipticStackedTT ...).eval ξ` extracts `ellipticY ... ξ`. -/
@[simp, grind =] theorem eval_ellipticStackedTT_left (ξ : (p : Fin 4) → X p) (i : Fin n_x) :
    (ellipticStackedTT M_y M_u B A y_d g₀ b₃₀ b₄₀ φ_g φ₃ φ₄).eval ξ
        (Fin.castAdd n_x (Fin.castAdd n_x i)) =
      ellipticY M_y M_u B A y_d (fun x₁ ↦ φ_g x₁ • g₀) (fun x₂ ↦ φ₃ x₂ • b₃₀)
        (fun x₃ ↦ φ₄ x₃ • b₄₀) ξ i := by
  rw [eval_ellipticStackedTT_sum]; simp only [SemiDiscreteBlockTT.eval_stack3_left,
    eval_ellipticLamTT, eval_ellipticYgTT, eval_ellipticY3TT, eval_ellipticY4TT, Matrix.one_mulVec]
  change (((A (ξ 0))⁻¹ * B * M_u⁻¹ * Bᵀ) *ᵥ _) i + _ + _ + _ = _
  rw [← ellipticYu_eq_mul_ellipticLam, ellipticY_def]; simp
/-- Middle `n_x` block of `(ellipticStackedTT ...).eval ξ` extracts `ellipticU ... ξ`. -/
@[grind =] theorem eval_ellipticStackedTT_mid (ξ : (p : Fin 4) → X p) (i : Fin n_x) :
    (ellipticStackedTT M_y M_u B A y_d g₀ b₃₀ b₄₀ φ_g φ₃ φ₄).eval ξ
        (Fin.castAdd n_x (Fin.natAdd n_x i)) =
      ellipticU M_y M_u B A y_d (fun x₁ ↦ φ_g x₁ • g₀) (fun x₂ ↦ φ₃ x₂ • b₃₀)
        (fun x₃ ↦ φ₄ x₃ • b₄₀) ξ i := by
  rw [eval_ellipticStackedTT_sum]
  simp only [SemiDiscreteBlockTT.eval_stack3_mid, eval_ellipticLamTT, Matrix.zero_mulVec,
    Pi.zero_apply, add_zero, ellipticU_def]
/-- Simp-normal middle-block extraction via `Fin.addNat`. -/
@[simp, grind =] theorem eval_ellipticStackedTT_mid_addNat (ξ : (p : Fin 4) → X p) (i : Fin n_x) :
    (ellipticStackedTT M_y M_u B A y_d g₀ b₃₀ b₄₀ φ_g φ₃ φ₄).eval ξ
        (Fin.castAdd n_x (i.addNat n_x)) =
      ellipticU M_y M_u B A y_d (fun x₁ ↦ φ_g x₁ • g₀) (fun x₂ ↦ φ₃ x₂ • b₃₀)
        (fun x₃ ↦ φ₄ x₃ • b₄₀) ξ i := by
  rw [← Fin.natAdd_eq_addNat, eval_ellipticStackedTT_mid]
/-- Third `n_x` block of `(ellipticStackedTT ...).eval ξ` extracts `ellipticLam ... ξ`. -/
@[simp, grind =] theorem eval_ellipticStackedTT_right (ξ : (p : Fin 4) → X p) (i : Fin n_x) :
    (ellipticStackedTT M_y M_u B A y_d g₀ b₃₀ b₄₀ φ_g φ₃ φ₄).eval ξ (Fin.natAdd (n_x + n_x) i) =
      ellipticLam M_y M_u B A y_d (fun x₁ ↦ φ_g x₁ • g₀) (fun x₂ ↦ φ₃ x₂ • b₃₀)
        (fun x₃ ↦ φ₄ x₃ • b₄₀) ξ i := by
  rw [eval_ellipticStackedTT_sum]
  simp only [SemiDiscreteBlockTT.eval_stack3_right, eval_ellipticLamTT, Matrix.one_mulVec,
    Matrix.zero_mulVec, Pi.zero_apply, add_zero]
end TTConstructions

/-- Semi-discrete form of the elliptic TT rank-7 theorem: `ellipticStackedTT` has TT bond ranks
`![1, 7, 7, 7, 1]` (`≤ 7`), extracts `[ellipticY, ellipticU, ellipticLam]` on its three `n_x`
blocks, and solves `ellipticKKTMat` uniquely for every parameter vector `ξ`. -/
theorem ellipticStackedTT_rank_le_seven_and_solves_kkt {M_y M_u : Matrix (Fin n_x) (Fin n_x) ℝ}
    (B : Matrix (Fin n_x) (Fin n_x) ℝ) {A : X 0 → Matrix (Fin n_x) (Fin n_x) ℝ}
    (y_d g₀ b₃₀ b₄₀ : Fin n_x → ℝ) (φ_g : X 1 → ℝ) (φ₃ : X 2 → ℝ) (φ₄ : X 3 → ℝ)
    (hAsymm : ∀ x₀, (A x₀).IsSymm) (hA : ∀ x₀, IsUnit (A x₀)) (hMy : M_y.PosSemidef)
    (hMu : M_u.PosDef) :
    let U_sol := ellipticStackedTT M_y M_u B A y_d g₀ b₃₀ b₄₀ φ_g φ₃ φ₄
    let g := fun x₁ ↦ φ_g x₁ • g₀; let b₃ := fun x₂ ↦ φ₃ x₂ • b₃₀; let b₄ := fun x₃ ↦ φ₄ x₃ • b₄₀
    (∀ k : Fin 5, ellipticSolRank k ≤ 7) ∧
      (∀ (ξ : (p : Fin 4) → X p) (i : Fin n_x),
        U_sol.eval ξ (Fin.castAdd n_x (Fin.castAdd n_x i)) = ellipticY M_y M_u B A y_d g b₃ b₄ ξ i ∧
          U_sol.eval ξ (Fin.castAdd n_x (Fin.natAdd n_x i)) =
            ellipticU M_y M_u B A y_d g b₃ b₄ ξ i ∧
          U_sol.eval ξ (Fin.natAdd (n_x + n_x) i) = ellipticLam M_y M_u B A y_d g b₃ b₄ ξ i) ∧
      ∀ ξ : (p : Fin 4) → X p, ellipticKKTMat M_y M_u B A (ξ 0) *ᵥ
          Matrix.vec3 (fun i ↦ U_sol.eval ξ (Fin.castAdd n_x (Fin.castAdd n_x i)))
            (fun i ↦ U_sol.eval ξ (Fin.castAdd n_x (Fin.natAdd n_x i)))
            (fun i ↦ U_sol.eval ξ (Fin.natAdd (n_x + n_x) i)) =
        ellipticKKTRhs M_y y_d g b₃ b₄ ξ := by
  refine ⟨ellipticSolRank_le_seven, fun ξ i ↦ ⟨eval_ellipticStackedTT_left ..,
    eval_ellipticStackedTT_mid .., eval_ellipticStackedTT_right ..⟩, fun ξ ↦ ?_⟩
  simp only [eval_ellipticStackedTT_left, eval_ellipticStackedTT_mid, eval_ellipticStackedTT_right]
  exact ellipticKKTMat_mulVec_solution B y_d _ _ _ (hAsymm (ξ 0)) (hA (ξ 0)) hMy hMu
/-- Grid-sampled `BlockTT` and `AdmitsTTWithRanks` form of the elliptic TT rank-7 theorem:
sampling `ellipticStackedTT` on any Cartesian grid `pts` yields a `BlockTT` whose evaluation
solves `ellipticKKTMat` at every grid point and satisfies `AdmitsTTWithRanks ellipticSolRank`
(`r ≤ 7`) at every spatial/component row `row : Fin (n_x + n_x + n_x)`. -/
theorem ellipticSampledBlockTT_rank_le_seven {n : Fin 4 → ℕ}
    {M_y M_u : Matrix (Fin n_x) (Fin n_x) ℝ} (B : Matrix (Fin n_x) (Fin n_x) ℝ)
    {A : X 0 → Matrix (Fin n_x) (Fin n_x) ℝ} (y_d g₀ b₃₀ b₄₀ : Fin n_x → ℝ)
    (φ_g : X 1 → ℝ) (φ₃ : X 2 → ℝ) (φ₄ : X 3 → ℝ) (pts : (p : Fin 4) → Fin (n p) → X p)
    (hAsymm : ∀ x₀, (A x₀).IsSymm) (hA : ∀ x₀, IsUnit (A x₀)) (hMy : M_y.PosSemidef)
    (hMu : M_u.PosDef) :
    let B_sol := (ellipticStackedTT M_y M_u B A y_d g₀ b₃₀ b₄₀ φ_g φ₃ φ₄).sampleToBlockTT pts
    (∀ k : Fin 5, ellipticSolRank k ≤ 7) ∧
      (∀ idx : (p : Fin 4) → Fin (n p), ellipticKKTMat M_y M_u B A (pts 0 (idx 0)) *ᵥ
          Matrix.vec3 (fun i ↦ B_sol.eval (Fin.castAdd n_x (Fin.castAdd n_x i)) idx)
            (fun i ↦ B_sol.eval (Fin.castAdd n_x (Fin.natAdd n_x i)) idx)
            (fun i ↦ B_sol.eval (Fin.natAdd (n_x + n_x) i) idx) =
        ellipticKKTRhs M_y y_d (fun x₁ ↦ φ_g x₁ • g₀) (fun x₂ ↦ φ₃ x₂ • b₃₀)
          (fun x₃ ↦ φ₄ x₃ • b₄₀) (fun p ↦ pts p (idx p))) ∧
      ∀ row : Fin (n_x + n_x + n_x),
        TensorTrain.AdmitsTTWithRanks ellipticSolRank (B_sol.eval row) := by
  intro B_sol; refine ⟨ellipticSolRank_le_seven, fun idx ↦ ?_, fun row ↦
    B_sol.admitsTTWithRanks_sliceAtSpatial ellipticSolRank_zero ellipticSolRank_last row⟩
  dsimp only [B_sol]; simp only [SemiDiscreteBlockTT.eval_sampleToBlockTT,
    eval_ellipticStackedTT_left, eval_ellipticStackedTT_mid, eval_ellipticStackedTT_right]
  exact ellipticKKTMat_mulVec_solution B y_d _ _ _ (ξ := fun p ↦ pts p (idx p))
    (hAsymm (pts 0 (idx 0))) (hA (pts 0 (idx 0))) hMy hMu
/-- For any iterate `s_prev`, the exact approximate-Newton update `s_next = approxNewtonStep ...`
on a 4D Cartesian parameter grid `pts` coincides block by block with the rank-`≤ 7` `BlockTT`
solution `B_sol` (`M_u = irlsControlMat ...`), hence in particular at any converged fixed point
`approxNewtonStep ... s = s`. -/
theorem approxNewtonStep_elliptic_rank_le_seven {n : Fin 4 → ℕ}
    {M_y M_u0 : Matrix (Fin n_x) (Fin n_x) ℝ} (B : Matrix (Fin n_x) (Fin n_x) ℝ)
    {A : X 0 → Matrix (Fin n_x) (Fin n_x) ℝ} (y_d g₀ b₃₀ b₄₀ : Fin n_x → ℝ)
    (φ_g : X 1 → ℝ) (φ₃ : X 2 → ℝ) (φ₄ : X 3 → ℝ) (pts : (p : Fin 4) → Fin (n p) → X p)
    {w_x : Fin n_x → ℝ} {w_ξ : ((p : Fin 4) → Fin (n p)) → ℝ} {α β ε : ℝ}
    (s_prev : ((((p : Fin 4) → Fin (n p)) × Fin n_x) ⊕ (((p : Fin 4) → Fin (n p)) × Fin n_x)) ⊕
      (((p : Fin 4) → Fin (n p)) × Fin n_x) → ℝ)
    (hAsymm : ∀ x₀, (A x₀).IsSymm) (hA : ∀ x₀, IsUnit (A x₀)) (hMy : M_y.PosSemidef)
    (hMu0 : M_u0.PosDef) (hα : 0 < α) (hβ : 0 ≤ β) (hw_x : ∀ i, 0 ≤ w_x i)
    (hw_ξ : ∀ idx, 0 ≤ w_ξ idx) (hε : ε ≠ 0) :
    let f_grid : ((p : Fin 4) → Fin (n p)) × Fin n_x → ℝ := fun ⟨idx, i⟩ ↦
      (-φ_g (pts 1 (idx 1)) • g₀ - φ₃ (pts 2 (idx 2)) • b₃₀ - φ₄ (pts 3 (idx 3)) • b₄₀) i
    let s_next := approxNewtonStep M_y M_u0 (fun idx ↦ A (pts 0 (idx 0))) (fun _ ↦ B)
      (fun ⟨_, i⟩ ↦ (M_y *ᵥ y_d) i) f_grid w_x w_ξ α β ε s_prev
    let B_sol := (ellipticStackedTT M_y (irlsControlMat M_u0 w_x w_ξ α β ε (blockU s_prev))
      B A y_d g₀ b₃₀ b₄₀ φ_g φ₃ φ₄).sampleToBlockTT pts
    (∀ k : Fin 5, ellipticSolRank k ≤ 7) ∧
      (∀ row : Fin (n_x + n_x + n_x),
        TensorTrain.AdmitsTTWithRanks ellipticSolRank (B_sol.eval row)) ∧
      ∀ (idx : (p : Fin 4) → Fin (n p)) (i : Fin n_x),
        blockY s_next (idx, i) = B_sol.eval (Fin.castAdd n_x (Fin.castAdd n_x i)) idx ∧
          blockU s_next (idx, i) = B_sol.eval (Fin.castAdd n_x (Fin.natAdd n_x i)) idx ∧
          -blockLam s_next (idx, i) = B_sol.eval (Fin.natAdd (n_x + n_x) i) idx := by
  intro f_grid s_next B_sol
  have hMu := posDef_irlsControlMat hMu0 hα hβ hw_x hw_ξ hε (blockU s_prev)
  have hstep := lqUnweightedApproxHess_mulVec_approxNewtonStep (A := fun idx ↦ A (pts 0 (idx 0)))
    (fun _ ↦ B) (fun ⟨_, i⟩ ↦ (M_y *ᵥ y_d) i) f_grid s_prev (fun idx ↦ hA (pts 0 (idx 0)))
    hMy hMu0 hα hβ hw_x hw_ξ hε
  change lqUnweightedApproxHess _ _ _ _ _ _ _ _ _ (blockU s_prev) *ᵥ s_next = _ at hstep
  rw [← vec3_block_eq s_next, approxNewtonUnweighted_iff_forall_j] at hstep
  refine ⟨ellipticSolRank_le_seven, fun row ↦
    B_sol.admitsTTWithRanks_sliceAtSpatial ellipticSolRank_zero ellipticSolRank_last row,
    fun idx i ↦ ?_⟩
  have hj := hstep idx
  have hdec : decoupledKKTMatrix M_y M_u0 (fun idx ↦ A (pts 0 (idx 0))) (fun _ ↦ B) w_x w_ξ α β ε
      (blockU s_prev) idx = Matrix.fromBlocks3 M_y 0 (-(A (pts 0 (idx 0)))ᵀ) 0
        (irlsControlMat M_u0 w_x w_ξ α β ε (blockU s_prev)) Bᵀ (-A (pts 0 (idx 0))) B 0 := by
    rw [decoupledKKTMatrix_def, irlsControlMat_def]; simp only [approxPenaltyDiag_apply]
  have hrhs : (fun i' ↦ -f_grid (idx, i')) =
      φ_g (pts 1 (idx 1)) • g₀ + φ₃ (pts 2 (idx 2)) • b₃₀ + φ₄ (pts 3 (idx 3)) • b₄₀ := by
    ext i'; simp only [f_grid, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
  have hlam_neg : (fun i' ↦ blockLam s_next (idx, i')) = -fun i' ↦ -blockLam s_next (idx, i') := by
    ext i'; simp
  rw [hdec, hrhs, hlam_neg] at hj
  have hkkt := (ellipticKKTMat_mulVec_eq_rhs_iff_saddlePoint M_y
    (irlsControlMat M_u0 w_x w_ξ α β ε (blockU s_prev)) B A y_d (fun x₁ ↦ φ_g x₁ • g₀)
    (fun x₂ ↦ φ₃ x₂ • b₃₀) (fun x₃ ↦ φ₄ x₃ • b₄₀) (fun p ↦ pts p (idx p))
    (hAsymm (pts 0 (idx 0))) _ _ _).mpr hj
  have heq := Matrix.vec3_ext_iff.mp ((ellipticKKTMat_mulVec_eq_rhs_iff_eq_solution B y_d _ _ _
    (ξ := fun p ↦ pts p (idx p)) (hAsymm (pts 0 (idx 0))) (hA (pts 0 (idx 0))) hMy hMu _).mp hkkt)
  dsimp only [B_sol]; simp only [SemiDiscreteBlockTT.eval_sampleToBlockTT,
    eval_ellipticStackedTT_left, eval_ellipticStackedTT_mid, eval_ellipticStackedTT_right]
  exact ⟨congr_fun heq.1 i, congr_fun heq.2.1 i, congr_fun heq.2.2 i⟩
end RankBound

end Papers.arxiv_2411_03989
