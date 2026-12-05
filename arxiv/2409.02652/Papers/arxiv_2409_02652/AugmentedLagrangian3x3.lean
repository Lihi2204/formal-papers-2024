module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Badahmane, A. Ratnani, H. Sadok, "Novel
   Approach for solving the discrete Stokes problems based on Augmented Lagrangian and Global
   Techniques: Application to Saddle-Point Linear Systems from Incompressible flow",
   arXiv:2409.02652, https://arxiv.org/abs/2409.02652. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2409.02652/README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import PaperLib.NumericalAnalysis.SaddlePoint.AugmentedLagrangian
public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
public import Papers.arxiv_2409_02652.StokesDiscretization

/-!
# 3×3 Augmented Lagrangian Preconditioning and Global Conjugate Gradient Strategy

Formalization of Section 2 (`\section{$3\times 3$ Strategy for solving three-by-three linear
system (\ref{saddle})}`, lines 291–440) of A. Badahmane, A. Ratnani, and H. Sadok,
*Novel Approach for solving the discrete Stokes problems based on Augmented Lagrangian and Global
Techniques with applications for Stokes problems* (`arXiv:2409.02652v1`, `CC0 1.0`),
`Novel.tex`.

## Main declarations

* **Grad-div augmented `3×3` system**: `Papers.«arxiv-2409.02652».gradDivSaddle3x3`,
  `Papers.«arxiv-2409.02652».gradDivSaddle3x3Rhs`,
  `Papers.«arxiv-2409.02652».alSaddleMatrix_fromBlocks_fromCols_eq_gradDivSaddle3x3`,
  `Papers.«arxiv-2409.02652».gradDivSaddle3x3_mulVec_iff_saddle3x3_mulVec`,
  `Papers.«arxiv-2409.02652».isUnit_gradDivSaddle3x3`.
* **Directional AL preconditioners (`\eqref{Pgamma}`)**:
  `Papers.«arxiv-2409.02652».alDirBlock`, `Papers.«arxiv-2409.02652».posDef_alDirBlock`,
  `Papers.«arxiv-2409.02652».alPrecond3x3X`, `Papers.«arxiv-2409.02652».alPrecond3x3Y`,
  `Papers.«arxiv-2409.02652».det_alPrecond3x3X`, `Papers.«arxiv-2409.02652».det_alPrecond3x3Y`,
  `Papers.«arxiv-2409.02652».isUnit_alPrecond3x3X`,
  `Papers.«arxiv-2409.02652».isUnit_alPrecond3x3Y`,
  `Papers.«arxiv-2409.02652».leftPrecond3x3X_mulVec_iff`,
  `Papers.«arxiv-2409.02652».leftPrecond3x3Y_mulVec_iff`.
* **Algorithms 1–2 (Approach I, `\label{algo1}`, `\label{algo2}`)**:
  `Papers.«arxiv-2409.02652».applyAlPrecond3x3XInv`,
  `Papers.«arxiv-2409.02652».applyAlPrecond3x3YInv`,
  `Papers.«arxiv-2409.02652».alPrecond3x3X_mulVec_applyAlPrecond3x3XInv`,
  `Papers.«arxiv-2409.02652».alPrecond3x3Y_mulVec_applyAlPrecond3x3YInv`,
  `Papers.«arxiv-2409.02652».applyAlPrecond3x3XInv_eq_inv_mulVec`,
  `Papers.«arxiv-2409.02652».applyAlPrecond3x3YInv_eq_inv_mulVec`.
* **Algorithms 3–4 & Global Conjugate Gradient (`\eqref{PSMR1}`, Approach II)**:
  `Papers.«arxiv-2409.02652».multiRhsBlockRhs3x3X`,
  `Papers.«arxiv-2409.02652».multiRhsBlockRhs3x3Y`,
  `Papers.«arxiv-2409.02652».multiRhsMatrixSolve_iff_cols`,
  `Papers.«arxiv-2409.02652».applyAlPrecond3x3XGlobalInv`,
  `Papers.«arxiv-2409.02652».applyAlPrecond3x3YGlobalInv`,
  `Papers.«arxiv-2409.02652».applyAlPrecond3x3XGlobalInv_eq_applyAlPrecond3x3XInv`,
  `Papers.«arxiv-2409.02652».applyAlPrecond3x3YGlobalInv_eq_applyAlPrecond3x3YInv`,
  `Papers.«arxiv-2409.02652».frobeniusInner`,
  `Papers.«arxiv-2409.02652».frobeniusEnergyInner`,
  `Papers.«arxiv-2409.02652».globalKrylovSubspace`,
  `Papers.«arxiv-2409.02652».mem_globalKrylovSubspace_iff_exists_degreeLT`,
  `Papers.«arxiv-2409.02652».globalCGIterate`,
  `Papers.«arxiv-2409.02652».globalCGIterate_sub_mem_globalKrylovSubspace`,
  `Papers.«arxiv-2409.02652».frobeniusInner_residual_globalCGIterate_eq_zero`,
  `Papers.«arxiv-2409.02652».globalCGIterate_eq_inv_mul_of_card_le`.
* **Source discrepancy counterexamples**:
  `Papers.«arxiv-2409.02652».paperUnaugmentedSaddle3x3`,
  `Papers.«arxiv-2409.02652».paperUnaugmentedSaddle3x3Rhs`,
  `Papers.«arxiv-2409.02652».exists_not_equiv_paperUnaugmentedSaddle3x3`,
  `Papers.«arxiv-2409.02652».paperAlgo1PositiveZ`,
  `Papers.«arxiv-2409.02652».exists_paperAlgo1_not_inv_mulVec`.

## Source correspondence

Corresponds to `Novel.tex`, Section 2 (lines 291–440):
- Grad-div augmented `3×3` system and `\eqref{aug}` (lines 300–318)
- Directional preconditioners `\mathcal{P}_{\gamma, \alpha, x}` (`\eqref{Pgamma}`) and
  `\mathcal{P}_{\gamma, \alpha, y}` (lines 326–344)
- Approach I and Algorithms 1–2 (`\label{algo1}`, `\label{algo2}`, lines 354–390)
- Approach II, multiple-RHS system `\eqref{PSMR1}`, and Algorithms 3–4 (lines 391–440).
  See `README.md` (`## Formalization Notes`) for mathematical discrepancies and counterexamples.
-/

@[expose] public section

namespace Papers.arxiv_2409_02652

open Polynomial
open Matrix (fromBlocks fromCols fromRows fromBlocks3 vec3 alSaddleMatrix)
open scoped Matrix InnerProductSpace MatrixOrder

/-! ### 1. Grad-Div Augmented 3×3 System and Erratum 1 Counterexample -/

section GradDivAugmented3x3

variable {ι ι_p : Type*} [Fintype ι_p] [DecidableEq ι_p]

/-- Full grad-div augmented `3×3` saddle-point matrix
`[[A + γ B_xᵀ Q⁻¹ B_x, γ B_xᵀ Q⁻¹ B_y, B_xᵀ], [γ B_yᵀ Q⁻¹ B_x, A + γ B_yᵀ Q⁻¹ B_y, B_yᵀ],
[B_x, B_y, 0]]` including the off-diagonal grad-div coupling blocks. -/
noncomputable def gradDivSaddle3x3 (A : Matrix ι ι ℝ) (B_x B_y : Matrix ι_p ι ℝ)
    (Q : Matrix ι_p ι_p ℝ) (γ : ℝ) : Matrix ((ι ⊕ ι) ⊕ ι_p) ((ι ⊕ ι) ⊕ ι_p) ℝ :=
  fromBlocks3
    (A + γ • (B_xᵀ * Q⁻¹ * B_x)) (γ • (B_xᵀ * Q⁻¹ * B_y)) B_xᵀ
    (γ • (B_yᵀ * Q⁻¹ * B_x)) (A + γ • (B_yᵀ * Q⁻¹ * B_y)) B_yᵀ
    B_x B_y 0

/-- Definitional unfolding of `gradDivSaddle3x3`. -/
theorem gradDivSaddle3x3_def (A : Matrix ι ι ℝ) (B_x B_y : Matrix ι_p ι ℝ)
    (Q : Matrix ι_p ι_p ℝ) (γ : ℝ) :
    gradDivSaddle3x3 A B_x B_y Q γ =
      fromBlocks3
        (A + γ • (B_xᵀ * Q⁻¹ * B_x)) (γ • (B_xᵀ * Q⁻¹ * B_y)) B_xᵀ
        (γ • (B_yᵀ * Q⁻¹ * B_x)) (A + γ • (B_yᵀ * Q⁻¹ * B_y)) B_yᵀ
        B_x B_y 0 := rfl

/-- Grad-div augmented `3×3` right-hand side vector
`(f_x + γ B_xᵀ Q⁻¹ g; f_y + γ B_yᵀ Q⁻¹ g; g)`. -/
noncomputable def gradDivSaddle3x3Rhs (B_x B_y : Matrix ι_p ι ℝ) (Q : Matrix ι_p ι_p ℝ)
    (γ : ℝ) (f_x f_y : ι → ℝ) (g : ι_p → ℝ) : (ι ⊕ ι) ⊕ ι_p → ℝ :=
  vec3 (f_x + γ • (B_xᵀ *ᵥ (Q⁻¹ *ᵥ g))) (f_y + γ • (B_yᵀ *ᵥ (Q⁻¹ *ᵥ g))) g

/-- Definitional unfolding of `gradDivSaddle3x3Rhs`. -/
theorem gradDivSaddle3x3Rhs_def (B_x B_y : Matrix ι_p ι ℝ) (Q : Matrix ι_p ι_p ℝ)
    (γ : ℝ) (f_x f_y : ι → ℝ) (g : ι_p → ℝ) :
    gradDivSaddle3x3Rhs B_x B_y Q γ f_x f_y g =
      vec3 (f_x + γ • (B_xᵀ *ᵥ (Q⁻¹ *ᵥ g))) (f_y + γ • (B_yᵀ *ᵥ (Q⁻¹ *ᵥ g))) g := rfl

/-- Under `2×2` to `3×3` block re-indexing, `Matrix.alSaddleMatrix (fromBlocks A 0 0 A)
(fromCols B_x B_y) Q γ` coincides identically with `gradDivSaddle3x3 A B_x B_y Q γ`. -/
theorem alSaddleMatrix_fromBlocks_fromCols_eq_gradDivSaddle3x3 (A : Matrix ι ι ℝ)
    (B_x B_y : Matrix ι_p ι ℝ) (Q : Matrix ι_p ι_p ℝ) (γ : ℝ) :
    alSaddleMatrix (fromBlocks A 0 0 A) (fromCols B_x B_y) Q γ =
      gradDivSaddle3x3 A B_x B_y Q γ := by
  ext ((i | i) | k) ((j | j) | l) <;>
    simp [gradDivSaddle3x3_def, Matrix.mul_apply]

/-- Block matrix-vector evaluation for `gradDivSaddle3x3`. -/
theorem gradDivSaddle3x3_mulVec_vec3 [Fintype ι] (A : Matrix ι ι ℝ) (B_x B_y : Matrix ι_p ι ℝ)
    (Q : Matrix ι_p ι_p ℝ) (γ : ℝ) (u_x u_y : ι → ℝ) (p : ι_p → ℝ) :
    gradDivSaddle3x3 A B_x B_y Q γ *ᵥ vec3 u_x u_y p =
      vec3
        ((A *ᵥ u_x + B_xᵀ *ᵥ p) + γ • (B_xᵀ *ᵥ (Q⁻¹ *ᵥ (B_x *ᵥ u_x + B_y *ᵥ u_y))))
        ((A *ᵥ u_y + B_yᵀ *ᵥ p) + γ • (B_yᵀ *ᵥ (Q⁻¹ *ᵥ (B_x *ᵥ u_x + B_y *ᵥ u_y))))
        (B_x *ᵥ u_x + B_y *ᵥ u_y) := by
  rw [gradDivSaddle3x3_def, Matrix.fromBlocks3_mulVec_vec3, Matrix.vec3_ext_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext i
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec_add]
    ring
  · ext i
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec_add]
    ring
  · simp only [Matrix.zero_mulVec, add_zero]

/-- Exact equivalence of the grad-div augmented `3×3` system and the unaugmented `3×3`
saddle-point system:
`gradDivSaddle3x3 A B_x B_y Q γ *ᵥ vec3 u_x u_y p = gradDivSaddle3x3Rhs B_x B_y Q γ f_x f_y g`
holds if and only if `saddle3x3 A B_x B_y *ᵥ vec3 u_x u_y p = vec3 f_x f_y g`. -/
theorem gradDivSaddle3x3_mulVec_iff_saddle3x3_mulVec [Fintype ι] (A : Matrix ι ι ℝ)
    (B_x B_y : Matrix ι_p ι ℝ) (Q : Matrix ι_p ι_p ℝ) (γ : ℝ)
    (u_x u_y f_x f_y : ι → ℝ) (p g : ι_p → ℝ) :
    gradDivSaddle3x3 A B_x B_y Q γ *ᵥ vec3 u_x u_y p =
        gradDivSaddle3x3Rhs B_x B_y Q γ f_x f_y g ↔
      saddle3x3 A B_x B_y *ᵥ vec3 u_x u_y p = vec3 f_x f_y g := by
  rw [gradDivSaddle3x3_mulVec_vec3, gradDivSaddle3x3Rhs_def, saddle3x3_mulVec_vec3,
    Matrix.vec3_ext_iff, Matrix.vec3_ext_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨?_, ?_, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨?_, ?_, h3⟩⟩
  · rw [h3] at h1; exact add_right_cancel h1
  · rw [h3] at h2; exact add_right_cancel h2
  · rw [h1, h3]
  · rw [h2, h3]

/-- Nonsingularity of `gradDivSaddle3x3 A B_x B_y Q γ` when `A` is SPD, `fromCols B_x B_y` has
full row rank, `Q` is SPD, and `γ > 0`. -/
theorem isUnit_gradDivSaddle3x3 [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    {B_x B_y : Matrix ι_p ι ℝ} {Q : Matrix ι_p ι_p ℝ} {γ : ℝ}
    (hA : A.PosDef) (hB : (fromCols B_x B_y).HasFullRowRank) (hQ : Q.PosDef) (hγ : 0 < γ) :
    IsUnit (gradDivSaddle3x3 A B_x B_y Q γ) := by
  rw [← alSaddleMatrix_fromBlocks_fromCols_eq_gradDivSaddle3x3]
  have hAdiag : (fromBlocks A 0 0 A).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (by
        rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
          hA.isHermitian.isSymm.eq])) fun x hx ↦ ?_
    rw [star_trivial]
    have hx' : x = Sum.elim (fun i ↦ x (Sum.inl i)) (fun i ↦ x (Sum.inr i)) := by
      ext (i | i) <;> rfl
    rw [hx', Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
    have hdot : Sum.elim (fun i ↦ x (Sum.inl i)) (fun i ↦ x (Sum.inr i)) ⬝ᵥ
        Sum.elim (A *ᵥ fun i ↦ x (Sum.inl i)) (A *ᵥ fun i ↦ x (Sum.inr i)) =
        (fun i ↦ x (Sum.inl i)) ⬝ᵥ (A *ᵥ fun i ↦ x (Sum.inl i)) +
        (fun i ↦ x (Sum.inr i)) ⬝ᵥ (A *ᵥ fun i ↦ x (Sum.inr i)) := by
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hdot]
    have h1_nn : 0 ≤ (fun i ↦ x (Sum.inl i)) ⬝ᵥ (A *ᵥ fun i ↦ x (Sum.inl i)) := by
      simpa [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg _
    have h2_nn : 0 ≤ (fun i ↦ x (Sum.inr i)) ⬝ᵥ (A *ᵥ fun i ↦ x (Sum.inr i)) := by
      simpa [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg _
    by_cases h1 : (fun i ↦ x (Sum.inl i)) = 0
    · have h2 : (fun i ↦ x (Sum.inr i)) ≠ 0 :=
        fun h2 ↦ hx <| by ext (i | i) <;> [exact congrFun h1 i; exact congrFun h2 i]
      linarith [show 0 < (fun i ↦ x (Sum.inr i)) ⬝ᵥ (A *ᵥ fun i ↦ x (Sum.inr i)) by
        simpa [star_trivial] using hA.dotProduct_mulVec_pos h2]
    · linarith [show 0 < (fun i ↦ x (Sum.inl i)) ⬝ᵥ (A *ᵥ fun i ↦ x (Sum.inl i)) by
        simpa [star_trivial] using hA.dotProduct_mulVec_pos h1]
  exact Matrix.isUnit_alSaddleMatrix hB hAdiag.posSemidef
    (fun x hx _ ↦ hAdiag.mulVec_injective (by simpa using hx)) hQ hγ

/-- Block-diagonal augmented `3×3` matrix omitting the off-diagonal coupling blocks
`\gamma B_x^T Q^{-1} B_y` and `\gamma B_y^T Q^{-1} B_x`. -/
noncomputable def paperUnaugmentedSaddle3x3 (A : Matrix ι ι ℝ) (B_x B_y : Matrix ι_p ι ℝ)
    (Q : Matrix ι_p ι_p ℝ) (γ : ℝ) : Matrix ((ι ⊕ ι) ⊕ ι_p) ((ι ⊕ ι) ⊕ ι_p) ℝ :=
  fromBlocks3
    (A + γ • (B_xᵀ * Q⁻¹ * B_x)) 0 B_xᵀ
    0 (A + γ • (B_yᵀ * Q⁻¹ * B_y)) B_yᵀ
    B_x B_y 0

/-- Right-hand side `(f_x + B_x^T Q^{-1} g; f_y + \gamma B_y^T Q^{-1} g; g)` with `\gamma` omitted
from the first momentum block. -/
noncomputable def paperUnaugmentedSaddle3x3Rhs (B_x B_y : Matrix ι_p ι ℝ)
    (Q : Matrix ι_p ι_p ℝ) (γ : ℝ) (f_x f_y : ι → ℝ) (g : ι_p → ℝ) :
    (ι ⊕ ι) ⊕ ι_p → ℝ :=
  vec3 (f_x + B_xᵀ *ᵥ (Q⁻¹ *ᵥ g)) (f_y + γ • (B_yᵀ *ᵥ (Q⁻¹ *ᵥ g))) g

/-- Counterexample showing non-equivalence without off-diagonal grad-div blocks: on a `1 × 1`
SPD system with `A = B_x = B_y = Q = I_1`, `γ = 1`, `f_x = 1`, `f_y = -1`, `g = 0`, the original
system has solution `(1, -1, 0)` whereas `paperUnaugmentedSaddle3x3` does not. -/
theorem exists_not_equiv_paperUnaugmentedSaddle3x3 :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B_x : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B_y : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let u_x : Fin 1 → ℝ := fun _ ↦ 1
    let u_y : Fin 1 → ℝ := fun _ ↦ -1
    let p : Fin 1 → ℝ := 0
    let f_x : Fin 1 → ℝ := fun _ ↦ 1
    let f_y : Fin 1 → ℝ := fun _ ↦ -1
    let g : Fin 1 → ℝ := 0
    A.PosDef ∧ Q.PosDef ∧ (fromCols B_x B_y).HasFullRowRank ∧
      saddle3x3 A B_x B_y *ᵥ vec3 u_x u_y p = vec3 f_x f_y g ∧
      paperUnaugmentedSaddle3x3 A B_x B_y Q 1 *ᵥ vec3 u_x u_y p ≠
        paperUnaugmentedSaddle3x3Rhs B_x B_y Q 1 f_x f_y g := by
  dsimp only
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).HasFullRowRank := by
    rw [Matrix.hasFullRowRank_def]
    intro y
    exact ⟨y, by simp⟩
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one, h1.fromCols_left _, ?_, ?_⟩
  · rw [saddle3x3_mulVec_vec3, Matrix.vec3_ext_iff]
    refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp
  · intro h
    have h0 := congrFun h (Sum.inl (Sum.inl 0))
    simp [paperUnaugmentedSaddle3x3, paperUnaugmentedSaddle3x3Rhs,
      Matrix.fromBlocks3_mulVec_vec3] at h0
    norm_num at h0

end GradDivAugmented3x3

/-! ### 2. Directional Augmented Lagrangian Preconditioners & Algorithms 1–2 -/

section Preconditioners3x3

variable {ι ι_p : Type*} [Fintype ι_p] [DecidableEq ι_p]

/-- Directional augmented `(1, 1)` SPD block `A + γ B_dirᵀ Q⁻¹ B_dir` used in
`\mathcal{P}_{\gamma,\alpha,x}` and `\mathcal{P}_{\gamma,\alpha,y}`. -/
noncomputable def alDirBlock (A : Matrix ι ι ℝ) (B_dir : Matrix ι_p ι ℝ)
    (Q : Matrix ι_p ι_p ℝ) (γ : ℝ) : Matrix ι ι ℝ :=
  A + γ • (B_dirᵀ * Q⁻¹ * B_dir)

/-- Definitional unfolding of `alDirBlock`. -/
theorem alDirBlock_def (A : Matrix ι ι ℝ) (B_dir : Matrix ι_p ι ℝ)
    (Q : Matrix ι_p ι_p ℝ) (γ : ℝ) :
    alDirBlock A B_dir Q γ = A + γ • (B_dirᵀ * Q⁻¹ * B_dir) := rfl

/-- When `A` and `Q` are symmetric positive definite and `γ ≥ 0`, `alDirBlock A B_dir Q γ` is
symmetric positive definite. -/
theorem posDef_alDirBlock [Finite ι] {A : Matrix ι ι ℝ} {Q : Matrix ι_p ι_p ℝ} {γ : ℝ}
    (hA : A.PosDef) (hQ : Q.PosDef) (hγ : 0 ≤ γ) (B_dir : Matrix ι_p ι ℝ) :
    (alDirBlock A B_dir Q γ).PosDef := by
  let := Fintype.ofFinite ι
  have hB : (B_dirᵀ * Q⁻¹ * B_dir).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hQ.inv.posSemidef.conjTranspose_mul_mul_same B_dir
  rw [alDirBlock_def]
  exact hA.add_posSemidef (hB.smul hγ)

/-- Invertibility of `alDirBlock A B_dir Q γ` for SPD `A`, SPD `Q`, and `γ ≥ 0`. -/
theorem isUnit_alDirBlock [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {Q : Matrix ι_p ι_p ℝ}
    {γ : ℝ} (hA : A.PosDef) (hQ : Q.PosDef) (hγ : 0 ≤ γ) (B_dir : Matrix ι_p ι ℝ) :
    IsUnit (alDirBlock A B_dir Q γ) :=
  (posDef_alDirBlock hA hQ hγ B_dir).isUnit

/-- Directional augmented Lagrangian preconditioner `\mathcal{P}_{\gamma,\alpha,x}` in the
`x`-direction. -/
noncomputable def alPrecond3x3X (A : Matrix ι ι ℝ) (B_x B_y : Matrix ι_p ι ℝ)
    (Q : Matrix ι_p ι_p ℝ) (γ α : ℝ) : Matrix ((ι ⊕ ι) ⊕ ι_p) ((ι ⊕ ι) ⊕ ι_p) ℝ :=
  fromBlocks3
    (alDirBlock A B_x Q γ) 0 B_xᵀ
    0 (alDirBlock A B_x Q γ) ((1 - γ * α⁻¹) • B_yᵀ)
    0 0 (-(α⁻¹) • Q)

/-- Directional augmented Lagrangian preconditioner `\mathcal{P}_{\gamma,\alpha,y}` in the
`y`-direction. -/
noncomputable def alPrecond3x3Y (A : Matrix ι ι ℝ) (B_x B_y : Matrix ι_p ι ℝ)
    (Q : Matrix ι_p ι_p ℝ) (γ α : ℝ) : Matrix ((ι ⊕ ι) ⊕ ι_p) ((ι ⊕ ι) ⊕ ι_p) ℝ :=
  fromBlocks3
    (alDirBlock A B_y Q γ) 0 B_xᵀ
    0 (alDirBlock A B_y Q γ) ((1 - γ * α⁻¹) • B_yᵀ)
    0 0 (-(α⁻¹) • Q)

/-- Determinant formula for `\mathcal{P}_{\gamma,\alpha,x}`. -/
theorem det_alPrecond3x3X [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (B_x B_y : Matrix ι_p ι ℝ)
    (Q : Matrix ι_p ι_p ℝ) (γ α : ℝ) :
    (alPrecond3x3X A B_x B_y Q γ α).det =
      (alDirBlock A B_x Q γ).det ^ 2 * ((-α⁻¹) ^ Fintype.card ι_p * Q.det) := by
  rw [alPrecond3x3X, Matrix.det_fromBlocks3_upperTriangular, Matrix.det_smul, sq]

/-- Determinant formula for `\mathcal{P}_{\gamma,\alpha,y}`. -/
theorem det_alPrecond3x3Y [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (B_x B_y : Matrix ι_p ι ℝ)
    (Q : Matrix ι_p ι_p ℝ) (γ α : ℝ) :
    (alPrecond3x3Y A B_x B_y Q γ α).det =
      (alDirBlock A B_y Q γ).det ^ 2 * ((-α⁻¹) ^ Fintype.card ι_p * Q.det) := by
  rw [alPrecond3x3Y, Matrix.det_fromBlocks3_upperTriangular, Matrix.det_smul, sq]

/-- Nonsingularity of `\mathcal{P}_{\gamma,\alpha,x}` for SPD `A`, SPD `Q`, `γ ≥ 0`, `α ≠ 0`. -/
theorem isUnit_alPrecond3x3X [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {Q : Matrix ι_p ι_p ℝ}
    {γ α : ℝ} (hA : A.PosDef) (hQ : Q.PosDef) (hγ : 0 ≤ γ) (hα : α ≠ 0)
    (B_x B_y : Matrix ι_p ι ℝ) : IsUnit (alPrecond3x3X A B_x B_y Q γ α) := by
  rw [alPrecond3x3X, Matrix.isUnit_fromBlocks3_upperTriangular_iff]
  refine ⟨isUnit_alDirBlock hA hQ hγ B_x, isUnit_alDirBlock hA hQ hγ B_x, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero hα)))
    (isUnit_iff_ne_zero.mp (Q.isUnit_iff_isUnit_det.mp hQ.isUnit))

/-- Nonsingularity of `\mathcal{P}_{\gamma,\alpha,y}` for SPD `A`, SPD `Q`, `γ ≥ 0`, `α ≠ 0`. -/
theorem isUnit_alPrecond3x3Y [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {Q : Matrix ι_p ι_p ℝ}
    {γ α : ℝ} (hA : A.PosDef) (hQ : Q.PosDef) (hγ : 0 ≤ γ) (hα : α ≠ 0)
    (B_x B_y : Matrix ι_p ι ℝ) : IsUnit (alPrecond3x3Y A B_x B_y Q γ α) := by
  rw [alPrecond3x3Y, Matrix.isUnit_fromBlocks3_upperTriangular_iff]
  refine ⟨isUnit_alDirBlock hA hQ hγ B_y, isUnit_alDirBlock hA hQ hγ B_y, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero hα)))
    (isUnit_iff_ne_zero.mp (Q.isUnit_iff_isUnit_det.mp hQ.isUnit))

/-- Left-preconditioned `3×3` system equivalence for `\mathcal{P}_{\gamma,\alpha,x}`. -/
theorem leftPrecond3x3X_mulVec_iff [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    {Q : Matrix ι_p ι_p ℝ} {γ α : ℝ} (hA : A.PosDef) (hQ : Q.PosDef) (hγ : 0 ≤ γ) (hα : α ≠ 0)
    (B_x B_y : Matrix ι_p ι ℝ) (u_x u_y f_x f_y : ι → ℝ) (p g : ι_p → ℝ) :
    ((alPrecond3x3X A B_x B_y Q γ α)⁻¹ * gradDivSaddle3x3 A B_x B_y Q γ) *ᵥ vec3 u_x u_y p =
        (alPrecond3x3X A B_x B_y Q γ α)⁻¹ *ᵥ gradDivSaddle3x3Rhs B_x B_y Q γ f_x f_y g ↔
      saddle3x3 A B_x B_y *ᵥ vec3 u_x u_y p = vec3 f_x f_y g := by
  rw [Matrix.leftPrecond_mulVec_eq_iff (isUnit_alPrecond3x3X hA hQ hγ hα B_x B_y),
    gradDivSaddle3x3_mulVec_iff_saddle3x3_mulVec]

/-- Left-preconditioned `3×3` system equivalence for `\mathcal{P}_{\gamma,\alpha,y}`. -/
theorem leftPrecond3x3Y_mulVec_iff [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    {Q : Matrix ι_p ι_p ℝ} {γ α : ℝ} (hA : A.PosDef) (hQ : Q.PosDef) (hγ : 0 ≤ γ) (hα : α ≠ 0)
    (B_x B_y : Matrix ι_p ι ℝ) (u_x u_y f_x f_y : ι → ℝ) (p g : ι_p → ℝ) :
    ((alPrecond3x3Y A B_x B_y Q γ α)⁻¹ * gradDivSaddle3x3 A B_x B_y Q γ) *ᵥ vec3 u_x u_y p =
        (alPrecond3x3Y A B_x B_y Q γ α)⁻¹ *ᵥ gradDivSaddle3x3Rhs B_x B_y Q γ f_x f_y g ↔
      saddle3x3 A B_x B_y *ᵥ vec3 u_x u_y p = vec3 f_x f_y g := by
  rw [Matrix.leftPrecond_mulVec_eq_iff (isUnit_alPrecond3x3Y hA hQ hγ hα B_x B_y),
    gradDivSaddle3x3_mulVec_iff_saddle3x3_mulVec]

/-- Exact block-triangular application of `\mathcal{P}_{\gamma,\alpha,x}^{-1}` to `(r_1; r_2; r_3)`
via `z = -\alpha Q^{-1} r_3`, `(A + \gamma B_x^T Q^{-1} B_x) x = r_1 - B_x^T z`, and
`(A + \gamma B_x^T Q^{-1} B_x) y = r_2 - (1 - \gamma \alpha^{-1}) B_y^T z`. -/
noncomputable def applyAlPrecond3x3XInv [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (B_x B_y : Matrix ι_p ι ℝ) (Q : Matrix ι_p ι_p ℝ) (γ α : ℝ)
    (r_1 r_2 : ι → ℝ) (r_3 : ι_p → ℝ) : (ι ⊕ ι) ⊕ ι_p → ℝ :=
  let M := alDirBlock A B_x Q γ
  let z := -(α • (Q⁻¹ *ᵥ r_3))
  let x := M⁻¹ *ᵥ (r_1 - B_xᵀ *ᵥ z)
  let y := M⁻¹ *ᵥ (r_2 - (1 - γ * α⁻¹) • (B_yᵀ *ᵥ z))
  vec3 x y z

/-- Exact block-triangular application of `\mathcal{P}_{\gamma,\alpha,y}^{-1}` to `(r_1; r_2; r_3)`
via `z = -\alpha Q^{-1} r_3`, `(A + \gamma B_y^T Q^{-1} B_y) x = r_1 - B_x^T z`, and
`(A + \gamma B_y^T Q^{-1} B_y) y = r_2 - (1 - \gamma \alpha^{-1}) B_y^T z`. -/
noncomputable def applyAlPrecond3x3YInv [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (B_x B_y : Matrix ι_p ι ℝ) (Q : Matrix ι_p ι_p ℝ) (γ α : ℝ)
    (r_1 r_2 : ι → ℝ) (r_3 : ι_p → ℝ) : (ι ⊕ ι) ⊕ ι_p → ℝ :=
  let M := alDirBlock A B_y Q γ
  let z := -(α • (Q⁻¹ *ᵥ r_3))
  let x := M⁻¹ *ᵥ (r_1 - B_xᵀ *ᵥ z)
  let y := M⁻¹ *ᵥ (r_2 - (1 - γ * α⁻¹) • (B_yᵀ *ᵥ z))
  vec3 x y z

/-- Left-inverse property `\mathcal{P}_{\gamma,\alpha,x} *ᵥ applyAlPrecond3x3XInv ... =
vec3 r_1 r_2 r_3`. -/
theorem alPrecond3x3X_mulVec_applyAlPrecond3x3XInv [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    {Q : Matrix ι_p ι_p ℝ} {γ α : ℝ} (hA : A.PosDef) (hQ : Q.PosDef) (hγ : 0 ≤ γ) (hα : α ≠ 0)
    (B_x B_y : Matrix ι_p ι ℝ) (r_1 r_2 : ι → ℝ) (r_3 : ι_p → ℝ) :
    alPrecond3x3X A B_x B_y Q γ α *ᵥ applyAlPrecond3x3XInv A B_x B_y Q γ α r_1 r_2 r_3 =
      vec3 r_1 r_2 r_3 := by
  have hM_det : IsUnit (alDirBlock A B_x Q γ).det :=
    (alDirBlock A B_x Q γ).isUnit_iff_isUnit_det.mp (isUnit_alDirBlock hA hQ hγ B_x)
  have hQ_det : IsUnit Q.det := Q.isUnit_iff_isUnit_det.mp hQ.isUnit
  dsimp only [alPrecond3x3X, applyAlPrecond3x3XInv]
  rw [Matrix.fromBlocks3_mulVec_vec3, Matrix.vec3_ext_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.zero_mul, Matrix.zero_mulVec, add_zero, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hM_det, Matrix.one_mulVec, sub_add_cancel]
  · simp only [Matrix.zero_mul, Matrix.zero_mulVec, zero_add, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hM_det, Matrix.one_mulVec, Matrix.smul_mulVec, sub_add_cancel]
  · simp only [Matrix.zero_mul, Matrix.zero_mulVec, zero_add, Matrix.smul_mul, Matrix.smul_mulVec,
      Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hQ_det, Matrix.one_mulVec, smul_neg, smul_smul, mul_neg,
      mul_inv_cancel₀ hα, neg_one_smul, neg_neg]

/-- Matrix-inverse identity
`applyAlPrecond3x3XInv ... = (alPrecond3x3X A B_x B_y Q γ α)⁻¹ *ᵥ vec3 r_1 r_2 r_3`. -/
theorem applyAlPrecond3x3XInv_eq_inv_mulVec [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    {Q : Matrix ι_p ι_p ℝ} {γ α : ℝ} (hA : A.PosDef) (hQ : Q.PosDef) (hγ : 0 ≤ γ) (hα : α ≠ 0)
    (B_x B_y : Matrix ι_p ι ℝ) (r_1 r_2 : ι → ℝ) (r_3 : ι_p → ℝ) :
    applyAlPrecond3x3XInv A B_x B_y Q γ α r_1 r_2 r_3 =
      (alPrecond3x3X A B_x B_y Q γ α)⁻¹ *ᵥ vec3 r_1 r_2 r_3 := by
  have hP_det : IsUnit (alPrecond3x3X A B_x B_y Q γ α).det :=
    (alPrecond3x3X A B_x B_y Q γ α).isUnit_iff_isUnit_det.mp
      (isUnit_alPrecond3x3X hA hQ hγ hα B_x B_y)
  calc
    applyAlPrecond3x3XInv A B_x B_y Q γ α r_1 r_2 r_3
        = ((alPrecond3x3X A B_x B_y Q γ α)⁻¹ * alPrecond3x3X A B_x B_y Q γ α) *ᵥ
            applyAlPrecond3x3XInv A B_x B_y Q γ α r_1 r_2 r_3 := by
          rw [Matrix.nonsing_inv_mul _ hP_det, Matrix.one_mulVec]
    _ = (alPrecond3x3X A B_x B_y Q γ α)⁻¹ *ᵥ
          (alPrecond3x3X A B_x B_y Q γ α *ᵥ
            applyAlPrecond3x3XInv A B_x B_y Q γ α r_1 r_2 r_3) :=
        (Matrix.mulVec_mulVec _ _ _).symm
    _ = (alPrecond3x3X A B_x B_y Q γ α)⁻¹ *ᵥ vec3 r_1 r_2 r_3 := by
        rw [alPrecond3x3X_mulVec_applyAlPrecond3x3XInv hA hQ hγ hα]

/-- Left-inverse property `\mathcal{P}_{\gamma,\alpha,y} *ᵥ applyAlPrecond3x3YInv ... =
vec3 r_1 r_2 r_3`. -/
theorem alPrecond3x3Y_mulVec_applyAlPrecond3x3YInv [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    {Q : Matrix ι_p ι_p ℝ} {γ α : ℝ} (hA : A.PosDef) (hQ : Q.PosDef) (hγ : 0 ≤ γ) (hα : α ≠ 0)
    (B_x B_y : Matrix ι_p ι ℝ) (r_1 r_2 : ι → ℝ) (r_3 : ι_p → ℝ) :
    alPrecond3x3Y A B_x B_y Q γ α *ᵥ applyAlPrecond3x3YInv A B_x B_y Q γ α r_1 r_2 r_3 =
      vec3 r_1 r_2 r_3 := by
  have hM_det : IsUnit (alDirBlock A B_y Q γ).det :=
    (alDirBlock A B_y Q γ).isUnit_iff_isUnit_det.mp (isUnit_alDirBlock hA hQ hγ B_y)
  have hQ_det : IsUnit Q.det := Q.isUnit_iff_isUnit_det.mp hQ.isUnit
  dsimp only [alPrecond3x3Y, applyAlPrecond3x3YInv]
  rw [Matrix.fromBlocks3_mulVec_vec3, Matrix.vec3_ext_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.zero_mul, Matrix.zero_mulVec, add_zero, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hM_det, Matrix.one_mulVec, sub_add_cancel]
  · simp only [Matrix.zero_mul, Matrix.zero_mulVec, zero_add, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hM_det, Matrix.one_mulVec, Matrix.smul_mulVec, sub_add_cancel]
  · simp only [Matrix.zero_mul, Matrix.zero_mulVec, zero_add, Matrix.smul_mul, Matrix.smul_mulVec,
      Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hQ_det, Matrix.one_mulVec, smul_neg, smul_smul, mul_neg,
      mul_inv_cancel₀ hα, neg_one_smul, neg_neg]

/-- Matrix-inverse identity
`applyAlPrecond3x3YInv ... = (alPrecond3x3Y A B_x B_y Q γ α)⁻¹ *ᵥ vec3 r_1 r_2 r_3`. -/
theorem applyAlPrecond3x3YInv_eq_inv_mulVec [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    {Q : Matrix ι_p ι_p ℝ} {γ α : ℝ} (hA : A.PosDef) (hQ : Q.PosDef) (hγ : 0 ≤ γ) (hα : α ≠ 0)
    (B_x B_y : Matrix ι_p ι ℝ) (r_1 r_2 : ι → ℝ) (r_3 : ι_p → ℝ) :
    applyAlPrecond3x3YInv A B_x B_y Q γ α r_1 r_2 r_3 =
      (alPrecond3x3Y A B_x B_y Q γ α)⁻¹ *ᵥ vec3 r_1 r_2 r_3 := by
  have hP_det : IsUnit (alPrecond3x3Y A B_x B_y Q γ α).det :=
    (alPrecond3x3Y A B_x B_y Q γ α).isUnit_iff_isUnit_det.mp
      (isUnit_alPrecond3x3Y hA hQ hγ hα B_x B_y)
  calc
    applyAlPrecond3x3YInv A B_x B_y Q γ α r_1 r_2 r_3
        = ((alPrecond3x3Y A B_x B_y Q γ α)⁻¹ * alPrecond3x3Y A B_x B_y Q γ α) *ᵥ
            applyAlPrecond3x3YInv A B_x B_y Q γ α r_1 r_2 r_3 := by
          rw [Matrix.nonsing_inv_mul _ hP_det, Matrix.one_mulVec]
    _ = (alPrecond3x3Y A B_x B_y Q γ α)⁻¹ *ᵥ
          (alPrecond3x3Y A B_x B_y Q γ α *ᵥ
            applyAlPrecond3x3YInv A B_x B_y Q γ α r_1 r_2 r_3) :=
        (Matrix.mulVec_mulVec _ _ _).symm
    _ = (alPrecond3x3Y A B_x B_y Q γ α)⁻¹ *ᵥ vec3 r_1 r_2 r_3 := by
        rw [alPrecond3x3Y_mulVec_applyAlPrecond3x3YInv hA hQ hγ hα]

/-- Candidate `x`-directional preconditioner application using the positive-sign pressure step
`z = +\alpha Q^{-1} r_3`. -/
noncomputable def paperAlgo1PositiveZ [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (B_x B_y : Matrix ι_p ι ℝ) (Q : Matrix ι_p ι_p ℝ) (γ α : ℝ)
    (r_1 r_2 : ι → ℝ) (r_3 : ι_p → ℝ) : (ι ⊕ ι) ⊕ ι_p → ℝ :=
  let M := alDirBlock A B_x Q γ
  let z := α • (Q⁻¹ *ᵥ r_3)
  let x := M⁻¹ *ᵥ (r_1 - B_xᵀ *ᵥ z)
  let y := M⁻¹ *ᵥ (r_2 - (1 - γ * α⁻¹) • (B_yᵀ *ᵥ z))
  vec3 x y z

/-- Counterexample for `z = +\alpha Q^{-1} r_3`: applying `\mathcal{P}_{\gamma,\alpha,x}` to
`paperAlgo1PositiveZ` produces `-r_3 \ne r_3` in the third block whenever `r_3 \ne 0`. -/
theorem exists_paperAlgo1_not_inv_mulVec :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B_x : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B_y : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let r_1 : Fin 1 → ℝ := 0
    let r_2 : Fin 1 → ℝ := 0
    let r_3 : Fin 1 → ℝ := fun _ ↦ 1
    alPrecond3x3X A B_x B_y Q 1 1 *ᵥ paperAlgo1PositiveZ A B_x B_y Q 1 1 r_1 r_2 r_3 ≠
      vec3 r_1 r_2 r_3 := by
  classical
  dsimp only
  intro h
  have h3 := congrFun h (Sum.inr 0)
  simp [alPrecond3x3X, paperAlgo1PositiveZ, Matrix.mulVec, dotProduct] at h3
  norm_num at h3

end Preconditioners3x3

/-! ### 3. Approach II: Multiple-RHS Global Conjugate Gradient (`\mathcal{P}GCG`, Algorithms 3–4) -/

section GlobalApproach3x3

variable {ι ι_p : Type*} [Fintype ι] [Fintype ι_p] [DecidableEq ι_p]

/-- Two-column coupled right-hand side matrix `\mathcal{H} \in \mathbb{R}^{n \times 2}` for
`\mathcal{P}_{\gamma,\alpha,x,G}`. -/
noncomputable def multiRhsBlockRhs3x3X (B_x B_y : Matrix ι_p ι ℝ) (Q : Matrix ι_p ι_p ℝ)
    (γ α : ℝ) (r_1 r_2 : ι → ℝ) (r_3 : ι_p → ℝ) : Matrix ι (Fin 2) ℝ :=
  let z := -(α • (Q⁻¹ *ᵥ r_3))
  Matrix.of fun i j ↦
    if j = 0 then (r_1 - B_xᵀ *ᵥ z) i else (r_2 - (1 - γ * α⁻¹) • (B_yᵀ *ᵥ z)) i

/-- Two-column coupled right-hand side matrix `\mathcal{H} \in \mathbb{R}^{n \times 2}` for
`\mathcal{P}_{\gamma,\alpha,y,G}`. -/
noncomputable def multiRhsBlockRhs3x3Y (B_x B_y : Matrix ι_p ι ℝ) (Q : Matrix ι_p ι_p ℝ)
    (γ α : ℝ) (r_1 r_2 : ι → ℝ) (r_3 : ι_p → ℝ) : Matrix ι (Fin 2) ℝ :=
  multiRhsBlockRhs3x3X B_x B_y Q γ α r_1 r_2 r_3

/-- Solving the multiple-RHS matrix equation `M * X = H` (`X, H : Matrix ι (Fin 2) ℝ`) is
equivalent to solving the two decoupled column systems `M *ᵥ X[:, 0] = H[:, 0]` and
`M *ᵥ X[:, 1] = H[:, 1]`. -/
theorem multiRhsMatrixSolve_iff_cols (M : Matrix ι ι ℝ) (X H : Matrix ι (Fin 2) ℝ) :
    M * X = H ↔
      (M *ᵥ (fun i ↦ X i 0) = fun i ↦ H i 0) ∧ (M *ᵥ (fun i ↦ X i 1) = fun i ↦ H i 1) := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  · ext i; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun h i) 0
  · ext i; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun h i) 1
  · ext i j
    fin_cases j
    · simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun h0 i
    · simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun h1 i

/-- Coupled multiple-RHS application `\mathcal{P}_{\gamma,\alpha,x,G}^{-1}` solving
`(A + \gamma B_x^T Q^{-1} B_x) \mathcal{X} = \mathcal{H}` for `\mathcal{X} = [x, y]`. -/
noncomputable def applyAlPrecond3x3XGlobalInv [DecidableEq ι] (A : Matrix ι ι ℝ)
    (B_x B_y : Matrix ι_p ι ℝ) (Q : Matrix ι_p ι_p ℝ) (γ α : ℝ)
    (r_1 r_2 : ι → ℝ) (r_3 : ι_p → ℝ) : (ι ⊕ ι) ⊕ ι_p → ℝ :=
  let M := alDirBlock A B_x Q γ
  let z := -(α • (Q⁻¹ *ᵥ r_3))
  let X := M⁻¹ * multiRhsBlockRhs3x3X B_x B_y Q γ α r_1 r_2 r_3
  vec3 (fun i ↦ X i 0) (fun i ↦ X i 1) z

/-- Coupled multiple-RHS application `\mathcal{P}_{\gamma,\alpha,y,G}^{-1}` solving
`(A + \gamma B_y^T Q^{-1} B_y) \mathcal{X} = \mathcal{H}` for `\mathcal{X} = [x, y]`. -/
noncomputable def applyAlPrecond3x3YGlobalInv [DecidableEq ι] (A : Matrix ι ι ℝ)
    (B_x B_y : Matrix ι_p ι ℝ) (Q : Matrix ι_p ι_p ℝ) (γ α : ℝ)
    (r_1 r_2 : ι → ℝ) (r_3 : ι_p → ℝ) : (ι ⊕ ι) ⊕ ι_p → ℝ :=
  let M := alDirBlock A B_y Q γ
  let z := -(α • (Q⁻¹ *ᵥ r_3))
  let X := M⁻¹ * multiRhsBlockRhs3x3Y B_x B_y Q γ α r_1 r_2 r_3
  vec3 (fun i ↦ X i 0) (fun i ↦ X i 1) z

/-- Exact equivalence of single-RHS and coupled multiple-RHS `x`-directional preconditioner
applications. -/
theorem applyAlPrecond3x3XGlobalInv_eq_applyAlPrecond3x3XInv [DecidableEq ι]
    (A : Matrix ι ι ℝ) (B_x B_y : Matrix ι_p ι ℝ) (Q : Matrix ι_p ι_p ℝ) (γ α : ℝ)
    (r_1 r_2 : ι → ℝ) (r_3 : ι_p → ℝ) :
    applyAlPrecond3x3XGlobalInv A B_x B_y Q γ α r_1 r_2 r_3 =
      applyAlPrecond3x3XInv A B_x B_y Q γ α r_1 r_2 r_3 := by
  dsimp only [applyAlPrecond3x3XGlobalInv, applyAlPrecond3x3XInv, multiRhsBlockRhs3x3X]
  rw [Matrix.vec3_ext_iff]
  refine ⟨?_, ?_, rfl⟩ <;> ext i <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Exact equivalence of single-RHS and coupled multiple-RHS `y`-directional preconditioner
applications. -/
theorem applyAlPrecond3x3YGlobalInv_eq_applyAlPrecond3x3YInv [DecidableEq ι]
    (A : Matrix ι ι ℝ) (B_x B_y : Matrix ι_p ι ℝ) (Q : Matrix ι_p ι_p ℝ) (γ α : ℝ)
    (r_1 r_2 : ι → ℝ) (r_3 : ι_p → ℝ) :
    applyAlPrecond3x3YGlobalInv A B_x B_y Q γ α r_1 r_2 r_3 =
      applyAlPrecond3x3YInv A B_x B_y Q γ α r_1 r_2 r_3 := by
  dsimp only [applyAlPrecond3x3YGlobalInv, applyAlPrecond3x3YInv, multiRhsBlockRhs3x3Y,
    multiRhsBlockRhs3x3X]
  rw [Matrix.vec3_ext_iff]
  refine ⟨?_, ?_, rfl⟩ <;> ext i <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-! ### 4. Global Krylov Subspace and Global Conjugate Gradient (`\mathcal{P}GCG`) -/

section GlobalConjugateGradient

variable {κ : Type*} [Fintype κ]

/-- Frobenius matrix inner product
`\langle X, Y \rangle_F = \mathrm{tr}(X^T Y) = \sum_{i,j} X_{ij} Y_{ij}`
underlying Global Arnoldi and Global Conjugate Gradient (`\mathcal{P}GCG`). -/
def frobeniusInner (X Y : Matrix ι κ ℝ) : ℝ :=
  ∑ i : ι, ∑ j : κ, X i j * Y i j

/-- Definitional unfolding of `frobeniusInner`. -/
theorem frobeniusInner_def (X Y : Matrix ι κ ℝ) :
    frobeniusInner X Y = ∑ i : ι, ∑ j : κ, X i j * Y i j := rfl

/-- Symmetry of the Frobenius inner product. -/
theorem frobeniusInner_comm (X Y : Matrix ι κ ℝ) :
    frobeniusInner X Y = frobeniusInner Y X := by
  simp only [frobeniusInner_def, mul_comm]

/-- Columnwise decomposition of `frobeniusInner X Y` as the sum of column dot products. -/
theorem frobeniusInner_eq_sum_col_dotProduct (X Y : Matrix ι κ ℝ) :
    frobeniusInner X Y = ∑ j : κ, (fun i ↦ X i j) ⬝ᵥ (fun i ↦ Y i j) := by
  rw [frobeniusInner_def, Finset.sum_comm]; rfl

/-- Left linearity of `frobeniusInner` under addition. -/
theorem frobeniusInner_add_left (X₁ X₂ Y : Matrix ι κ ℝ) :
    frobeniusInner (X₁ + X₂) Y = frobeniusInner X₁ Y + frobeniusInner X₂ Y := by
  simp only [frobeniusInner_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Left homogeneity of `frobeniusInner` under scalar multiplication. -/
theorem frobeniusInner_smul_left (c : ℝ) (X Y : Matrix ι κ ℝ) :
    frobeniusInner (c • X) Y = c * frobeniusInner X Y := by
  simp only [frobeniusInner_def, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- `M`-weighted Frobenius energy inner product `\langle X, M Y \rangle_F`. -/
def frobeniusEnergyInner (M : Matrix ι ι ℝ) (X Y : Matrix ι κ ℝ) : ℝ :=
  frobeniusInner X (M * Y)

/-- Definitional unfolding of `frobeniusEnergyInner`. -/
theorem frobeniusEnergyInner_def (M : Matrix ι ι ℝ) (X Y : Matrix ι κ ℝ) :
    frobeniusEnergyInner M X Y = frobeniusInner X (M * Y) := rfl

/-- Strict positivity of `\langle X, M X \rangle_F` for symmetric positive definite `M` and
nonzero `X`. -/
theorem frobeniusEnergyInner_self_pos {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {X : Matrix ι κ ℝ} (hX : X ≠ 0) : 0 < frobeniusEnergyInner M X X := by
  rw [frobeniusEnergyInner_def, frobeniusInner_eq_sum_col_dotProduct]
  have hcol_eq : ∀ j : κ, (fun i ↦ (M * X) i j) = M *ᵥ (fun i ↦ X i j) := fun j ↦ by
    ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  simp_rw [hcol_eq]
  have hnonneg : ∀ j ∈ (Finset.univ : Finset κ),
      0 ≤ (fun i ↦ X i j) ⬝ᵥ (M *ᵥ (fun i ↦ X i j)) := fun j _ ↦ by
    simpa [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ X i j)
  obtain ⟨i₀, j₀, hij⟩ : ∃ i₀ j₀, X i₀ j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hX (Matrix.ext fun i j ↦ hall i j)
  have hcol_ne : (fun i ↦ X i j₀) ≠ 0 := fun h0 ↦ hij (congrFun h0 i₀)
  exact Finset.sum_pos' hnonneg ⟨j₀, Finset.mem_univ j₀, by
    simpa [star_trivial] using hM.dotProduct_mulVec_pos hcol_ne⟩

/-- Order-`k` block (matrix) Krylov subspace
`\mathcal{K}_k^{\square}(M, R_0) = \mathrm{span}_{\mathbb{R}} \{M^j R_0 \mid j < k\}`
for Global Arnoldi / Global Conjugate Gradient (`\mathcal{P}GCG`). -/
def globalKrylovSubspace [DecidableEq ι] (M : Matrix ι ι ℝ) (R₀ : Matrix ι κ ℝ) (k : ℕ) :
    Submodule ℝ (Matrix ι κ ℝ) :=
  Submodule.span ℝ ((fun j : ℕ ↦ M ^ j * R₀) '' Set.Iio k)

end GlobalConjugateGradient

section GlobalKrylovNoFintype

variable {κ : Type*}

/-- Definitional unfolding of `globalKrylovSubspace`. -/
theorem globalKrylovSubspace_def [DecidableEq ι] (M : Matrix ι ι ℝ) (R₀ : Matrix ι κ ℝ) (k : ℕ) :
    globalKrylovSubspace M R₀ k = Submodule.span ℝ ((fun j : ℕ ↦ M ^ j * R₀) '' Set.Iio k) := rfl

/-- Polynomial parameterization of the block Krylov subspace: `Y ∈ globalKrylovSubspace M R₀ k`
if and only if `Y = q(M) * R₀` for some scalar polynomial `q` of degree `< k`. -/
theorem mem_globalKrylovSubspace_iff_exists_degreeLT [DecidableEq ι] (M : Matrix ι ι ℝ)
    (R₀ Y : Matrix ι κ ℝ) (k : ℕ) :
    Y ∈ globalKrylovSubspace M R₀ k ↔ ∃ q ∈ Polynomial.degreeLT ℝ k, aeval M q * R₀ = Y := by
  let φ : ℝ[X] →ₗ[ℝ] Matrix ι κ ℝ :=
    { toFun := fun q ↦ aeval M q * R₀
      map_add' := fun p q ↦ by rw [map_add, Matrix.add_mul]
      map_smul' := fun c p ↦ by rw [map_smul, Matrix.smul_mul, RingHom.id_apply] }
  have himg : (Polynomial.degreeLT ℝ k).map φ = globalKrylovSubspace M R₀ k := by
    rw [Polynomial.degreeLT_eq_span_X_pow, Submodule.map_span, globalKrylovSubspace_def]
    congr 1; ext Z
    simp only [Set.mem_image, Set.mem_Iio, Finset.mem_coe, Finset.mem_image, Finset.mem_range,
      LinearMap.coe_mk, AddHom.coe_mk, φ]
    exact ⟨fun ⟨_, ⟨j, hj, rfl⟩, hZ⟩ ↦ ⟨j, hj, by simpa using hZ⟩,
      fun ⟨j, hj, hZ⟩ ↦ ⟨X ^ j, ⟨j, hj, rfl⟩, by simpa using hZ⟩⟩
  rw [← himg, Submodule.mem_map]
  rfl

/-- Columnwise Krylov containment: if `X - X₀ ∈ globalKrylovSubspace M (H - M * X₀) k`, then each
column `X[:, j]` lies in the affine vector Krylov subspace
`X₀[:, j] + \mathcal{K}_k(M, (H - M X₀)[:, j])`. -/
theorem col_sub_mem_krylovSubspace_of_mem_globalKrylovSubspace [DecidableEq ι]
    (M : Matrix ι ι ℝ) (H X₀ X : Matrix ι κ ℝ) (k : ℕ)
    (hmem : X - X₀ ∈ globalKrylovSubspace M (H - M * X₀) k) (j : κ) :
    (fun i ↦ X i j) - (fun i ↦ X₀ i j) ∈
      Module.End.krylovSubspace M.mulVecLin (fun i ↦ (H - M * X₀) i j) k := by
  have hcol : ∀ q : ℝ[X], (fun i ↦ (aeval M q * (H - M * X₀)) i j) =
      aeval M.mulVecLin q (fun i ↦ (H - M * X₀) i j) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [map_add, Matrix.add_mul, Matrix.add_apply, LinearMap.add_apply]
      ext i; exact congrArg₂ (· + ·) (congrFun hp₁ i) (congrFun hp₂ i)
    | monomial d c =>
      have hpow : ∀ (m : ℕ) (v : ι → ℝ), (M ^ m) *ᵥ v = (M.mulVecLin ^ m) v := by
        intro m
        induction m with
        | zero => intro v; simp
        | succ m ihm =>
          intro v
          rw [pow_succ', ← Matrix.mulVec_mulVec, ihm, pow_succ', mul_apply_eq_comp]
          rfl
      ext i
      simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
        Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, mul_apply_eq_comp,
        LinearMap.smul_apply, Pi.smul_apply, one_apply_eq_self]
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, ← hpow d]
      rfl
  obtain ⟨q, hq, hq_eq⟩ := (mem_globalKrylovSubspace_iff_exists_degreeLT M _ _ k).mp hmem
  rw [Module.End.mem_krylovSubspace_iff_exists_degreeLT]
  refine ⟨q, hq, ?_⟩
  rw [← hcol]
  ext i
  exact congrFun (congrFun hq_eq i) j

end GlobalKrylovNoFintype

section GlobalConjugateGradientHelpers

open scoped Matrix.Norms.L2Operator

variable {κ : Type*} [Fintype κ]

private lemma frobeniusInner_mul_left (S : Matrix ι ι ℝ) (X : Matrix ι κ ℝ) (Y : Matrix ι κ ℝ) :
    frobeniusInner (S * X) Y = frobeniusInner X (Sᵀ * Y) := by
  rw [frobeniusInner_def, frobeniusInner_def]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  have hswap : (∑ i : ι, ∑ j : κ, ∑ k : ι, S i k * X k j * Y i j) =
      ∑ k : ι, ∑ i : ι, ∑ j : κ, S i k * X k j * Y i j := by
    calc
      (∑ i : ι, ∑ j : κ, ∑ k : ι, S i k * X k j * Y i j)
          = ∑ i : ι, ∑ k : ι, ∑ j : κ, S i k * X k j * Y i j :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : ι, ∑ i : ι, ∑ j : κ, S i k * X k j * Y i j := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma frobeniusInner_invSqrtMulSelf_mul [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (X Y : Matrix ι κ ℝ) :
    frobeniusInner ((hM.invSqrt * M) * X) ((hM.invSqrt * M) * Y) =
      frobeniusEnergyInner M X Y := by
  have hM_det : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM.isUnit
  have hgram : (hM.invSqrt * M)ᵀ * (hM.invSqrt * M) = M := by
    calc
      (hM.invSqrt * M)ᵀ * (hM.invSqrt * M)
          = (Mᵀ * hM.invSqrtᵀ) * (hM.invSqrt * M) := by rw [Matrix.transpose_mul]
      _ = (M * hM.invSqrt) * (hM.invSqrt * M) := by
          rw [hM.isHermitian.isSymm.eq, hM.isSymm_invSqrt.eq]
      _ = M * ((hM.invSqrt * hM.invSqrt) * M) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc]
      _ = (M * M⁻¹) * M := by rw [hM.invSqrt_mul_invSqrt, ← Matrix.mul_assoc]
      _ = M := by rw [Matrix.mul_nonsing_inv _ hM_det, Matrix.one_mul]
  rw [frobeniusInner_mul_left, ← Matrix.mul_assoc, hgram, frobeniusEnergyInner_def]

private noncomputable def matToEucl (X : Matrix ι κ ℝ) : EuclideanSpace ℝ (ι × κ) :=
  WithLp.toLp 2 fun p : ι × κ ↦ X p.1 p.2

private def euclToMat (v : EuclideanSpace ℝ (ι × κ)) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ v (i, j)

private noncomputable def matToEuclLin : Matrix ι κ ℝ →ₗ[ℝ] EuclideanSpace ℝ (ι × κ) where
  toFun := matToEucl
  map_add' _ _ := rfl
  map_smul' _ _ := by ext ⟨i, j⟩; rfl

omit [Fintype ι] [Fintype κ] in
private lemma matToEucl_euclToMat (v : EuclideanSpace ℝ (ι × κ)) :
    matToEucl (euclToMat v) = v := by
  ext ⟨i, j⟩; rfl

omit [Fintype ι] [Fintype κ] in
private lemma euclToMat_matToEucl (X : Matrix ι κ ℝ) :
    euclToMat (matToEucl X) = X := by
  ext i j; rfl

private lemma inner_matToEucl (X Y : Matrix ι κ ℝ) :
    ⟪matToEucl X, matToEucl Y⟫_ℝ = frobeniusInner X Y := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, frobeniusInner_def]
  simp [matToEucl, mul_comm]

private noncomputable def leftMulMatLin (M : Matrix ι ι ℝ) :
    EuclideanSpace ℝ (ι × κ) →ₗ[ℝ] EuclideanSpace ℝ (ι × κ) where
  toFun v := matToEucl (M * euclToMat v)
  map_add' u v := by
    have hadd : euclToMat (u + v) = euclToMat u + euclToMat v := by ext i j; rfl
    rw [hadd, Matrix.mul_add]; ext ⟨i, j⟩; rfl
  map_smul' c v := by
    have hsmul : euclToMat (c • v) = c • euclToMat v := by ext i j; rfl
    rw [hsmul, Matrix.mul_smul]; ext ⟨i, j⟩; rfl

omit [Fintype κ] in
private lemma leftMulMatLin_matToEucl (M : Matrix ι ι ℝ) (X : Matrix ι κ ℝ) :
    leftMulMatLin M (matToEucl X) = matToEucl (M * X) := by
  change matToEucl (M * euclToMat (matToEucl X)) = matToEucl (M * X)
  rw [euclToMat_matToEucl]

end GlobalConjugateGradientHelpers

end GlobalApproach3x3

end Papers.arxiv_2409_02652

end

public section

namespace Papers.arxiv_2409_02652

open Polynomial
open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator

section GlobalConjugateGradientNonExposed

variable {ι : Type*} [Fintype ι]

/-- The `k`-th Global Conjugate Gradient (`\mathcal{P}GCG`) iterate
`X_k \in X_0 + \mathcal{K}_k^{\square}(M, H - M X_0)` for `M * X = H`, defined via the
`M`-weighted Frobenius orthogonal projection onto the order-`k` block Krylov subspace. -/
noncomputable def globalCGIterate {κ : Type*} [Fintype κ] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (H X₀ : Matrix ι κ ℝ) (k : ℕ) : Matrix ι κ ℝ := by
  classical
  exact if hM : M.PosDef then
    let R₀ := H - M * X₀
    let S := hM.invSqrt * M
    let W := ((globalKrylovSubspace M R₀ k).map matToEuclLin).map (leftMulMatLin S)
    X₀ + S⁻¹ * euclToMat (W.starProjection (matToEucl (S * (M⁻¹ * H - X₀))))
  else
    X₀

/-- When `M` is positive definite, `globalCGIterate M H X₀ k - X₀` lies in the order-`k` block
Krylov subspace `globalKrylovSubspace M (H - M * X₀) k`. -/
theorem globalCGIterate_sub_mem_globalKrylovSubspace {κ : Type*} [Fintype κ] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (H X₀ : Matrix ι κ ℝ) (k : ℕ) :
    globalCGIterate M H X₀ k - X₀ ∈ globalKrylovSubspace M (H - M * X₀) k := by
  let S := hM.invSqrt * M
  have hS_unit : IsUnit S := hM.isUnit_invSqrt.mul hM.isUnit
  have hS_det : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS_unit
  let W := ((globalKrylovSubspace M (H - M * X₀) k).map matToEuclLin).map (leftMulMatLin S)
  rcases Submodule.mem_map.mp
    (Submodule.starProjection_apply_mem W (matToEucl (S * (M⁻¹ * H - X₀)))) with
    ⟨v, hv, hv_eq⟩
  rcases Submodule.mem_map.mp hv with ⟨D, hD, rfl⟩
  have heq : globalCGIterate M H X₀ k - X₀ = D := by
    simp only [globalCGIterate, hM, ↓reduceDIte, add_sub_cancel_left]
    rw [← hv_eq]
    change S⁻¹ * euclToMat (leftMulMatLin S (matToEucl D)) = D
    rw [leftMulMatLin_matToEucl, euclToMat_matToEucl, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mul]
  exact heq ▸ hD

/-- Global Petrov–Galerkin Frobenius orthogonality: for positive-definite `M`, the matrix
residual `R_k = H - M * X_k` of `globalCGIterate M H X₀ k` is Frobenius-orthogonal to every
matrix `W ∈ globalKrylovSubspace M (H - M * X₀) k`. -/
theorem frobeniusInner_residual_globalCGIterate_eq_zero {κ : Type*} [Fintype κ] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (H X₀ : Matrix ι κ ℝ) (k : ℕ) {W₀ : Matrix ι κ ℝ}
    (hW₀ : W₀ ∈ globalKrylovSubspace M (H - M * X₀) k) :
    frobeniusInner (H - M * globalCGIterate M H X₀ k) W₀ = 0 := by
  let S := hM.invSqrt * M
  have hM_det : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM.isUnit
  have hS_unit : IsUnit S := hM.isUnit_invSqrt.mul hM.isUnit
  have hS_det : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS_unit
  let W := ((globalKrylovSubspace M (H - M * X₀) k).map matToEuclLin).map (leftMulMatLin S)
  let X_star := M⁻¹ * H
  have hproj : matToEucl (S * (globalCGIterate M H X₀ k - X₀)) =
      W.starProjection (matToEucl (S * (X_star - X₀))) := by
    simp only [globalCGIterate, hM, ↓reduceDIte, add_sub_cancel_left]
    change matToEucl (S * (S⁻¹ * euclToMat (W.starProjection (matToEucl (S * (X_star - X₀)))))) = _
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hS_det, Matrix.one_mul, matToEucl_euclToMat]
  have hW₀_mem : matToEucl (S * W₀) ∈ W := by
    rw [← leftMulMatLin_matToEucl]
    exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hW₀)
  have horth := Submodule.starProjection_inner_eq_zero (matToEucl (S * (X_star - X₀)))
    (matToEucl (S * W₀)) hW₀_mem
  have hdiff : matToEucl (S * (X_star - X₀)) -
      W.starProjection (matToEucl (S * (X_star - X₀))) =
      matToEucl (S * (X_star - globalCGIterate M H X₀ k)) := by
    rw [← hproj]
    ext ⟨i, j⟩
    change (S * (X_star - X₀)) i j - (S * (globalCGIterate M H X₀ k - X₀)) i j =
      (S * (X_star - globalCGIterate M H X₀ k)) i j
    rw [← Matrix.sub_apply, ← Matrix.mul_sub]
    abel_nf
  rw [hdiff, inner_matToEucl, frobeniusInner_invSqrtMulSelf_mul hM, frobeniusEnergyInner_def]
    at horth
  have horth' : frobeniusInner (M * (X_star - globalCGIterate M H X₀ k)) W₀ = 0 := by
    rw [frobeniusInner_mul_left, hM.isHermitian.isSymm.eq]
    exact horth
  rwa [Matrix.mul_sub,
    show M * X_star = H by simp [X_star, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hM_det]]
    at horth'

/-- Uniqueness characterization of `globalCGIterate M H X₀ k`: any `X` with
`X - X₀ ∈ globalKrylovSubspace M (H - M * X₀) k` whose residual `H - M * X` is
Frobenius-orthogonal to `globalKrylovSubspace M (H - M * X₀) k` coincides with
`globalCGIterate M H X₀ k`. -/
theorem eq_globalCGIterate_of_orthog {κ : Type*} [Fintype κ] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (H X₀ X : Matrix ι κ ℝ) (k : ℕ)
    (hsub : X - X₀ ∈ globalKrylovSubspace M (H - M * X₀) k)
    (horth : ∀ W₀ ∈ globalKrylovSubspace M (H - M * X₀) k,
      frobeniusInner (H - M * X) W₀ = 0) :
    X = globalCGIterate M H X₀ k := by
  let X_cg := globalCGIterate M H X₀ k
  have hdiff_mem : X - X_cg ∈ globalKrylovSubspace M (H - M * X₀) k := by
    have heq : X - X_cg = (X - X₀) - (X_cg - X₀) := by abel
    rw [heq]
    exact Submodule.sub_mem _ hsub (globalCGIterate_sub_mem_globalKrylovSubspace hM H X₀ k)
  have hzero : frobeniusEnergyInner M (X - X_cg) (X - X_cg) = 0 := by
    have h1 := horth (X - X_cg) hdiff_mem
    have h2 := frobeniusInner_residual_globalCGIterate_eq_zero hM H X₀ k hdiff_mem
    have hres_diff : (H - M * X_cg) - (H - M * X) = M * (X - X_cg) := by
      rw [Matrix.mul_sub]; abel
    rw [frobeniusEnergyInner_def, frobeniusInner_comm, ← hres_diff,
      frobeniusInner_def]
    have hsub_sum : frobeniusInner ((H - M * X_cg) - (H - M * X)) (X - X_cg) =
        frobeniusInner (H - M * X_cg) (X - X_cg) - frobeniusInner (H - M * X) (X - X_cg) := by
      simp only [frobeniusInner_def, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [← frobeniusInner_def, hsub_sum, h2, h1, sub_zero]
  by_contra hne
  have hsub_ne : X - X_cg ≠ 0 := sub_ne_zero.mpr hne
  linarith [frobeniusEnergyInner_self_pos hM hsub_ne]

/-- Exact finite termination of Global Conjugate Gradient (`\mathcal{P}GCG`) in at most
`Fintype.card ι` iterations for any number of right-hand sides `κ`:
`globalCGIterate M H X₀ k = M⁻¹ * H` whenever `Fintype.card ι ≤ k`. -/
theorem globalCGIterate_eq_inv_mul_of_card_le {κ : Type*} [Fintype κ] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (H X₀ : Matrix ι κ ℝ) {k : ℕ}
    (hk : Fintype.card ι ≤ k) :
    globalCGIterate M H X₀ k = M⁻¹ * H := by
  have hM_det : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM.isUnit
  have hp0 : (minpoly ℝ M).eval 0 ≠ 0 := Matrix.minpoly_eval_zero_ne_zero_of_isUnit hM.isUnit
  have hdeg_le : (minpoly ℝ M).natDegree ≤ k := by
    have hdvd : minpoly ℝ M ∣ M.charpoly := minpoly.dvd ℝ M (Matrix.aeval_self_charpoly M)
    exact (Polynomial.natDegree_le_of_dvd hdvd (Matrix.charpoly_monic M).ne_zero).trans
      ((Matrix.charpoly_natDegree_eq_dim M).le.trans hk)
  let p : ℝ[X] := C ((minpoly ℝ M).eval 0)⁻¹ * minpoly ℝ M
  have hp_eval0 : p.eval 0 = 1 := by simp [p, inv_mul_cancel₀ hp0]
  have hp_ann : aeval M p = 0 := by simp [p, minpoly.aeval ℝ M]
  have hp_mem : p ∈ Polynomial.residualPolySet ℝ k :=
    Polynomial.mem_residualPolySet_iff.mpr
      ⟨Polynomial.mem_degreeLE.mpr
        (degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans hdeg_le)), hp_eval0⟩
  obtain ⟨q, hq_deg, hq_eq⟩ := Polynomial.mem_residualPolySet_iff_exists_degreeLT.mp hp_mem
  have hq_mat : 1 - M * aeval M q = 0 := by
    have hev := congrArg (aeval M) hq_eq
    simpa [hp_ann] using hev.symm
  have hM_mul_q : M * aeval M q = 1 := (sub_eq_zero.mp hq_mat).symm
  have hsol : M * (M⁻¹ * H) = H := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hM_det, Matrix.one_mul]
  have hdiff_eq : M⁻¹ * H - X₀ = aeval M q * (H - M * X₀) := by
    calc
      M⁻¹ * H - X₀ = 1 * (M⁻¹ * H - X₀) := (Matrix.one_mul _).symm
      _ = (M * aeval M q) * (M⁻¹ * H - X₀) := by rw [hM_mul_q]
      _ = aeval M q * (M * (M⁻¹ * H - X₀)) := by
          have hcomm : M * aeval M q = aeval M q * M := by
            calc
              M * aeval M q = aeval M X * aeval M q := by rw [aeval_X]
              _ = aeval M (X * q) := (map_mul (aeval M) X q).symm
              _ = aeval M (q * X) := by rw [mul_comm]
              _ = aeval M q * aeval M X := map_mul (aeval M) q X
              _ = aeval M q * M := by rw [aeval_X]
          rw [hcomm, Matrix.mul_assoc]
      _ = aeval M q * (H - M * X₀) := by rw [Matrix.mul_sub, hsol]
  symm
  refine eq_globalCGIterate_of_orthog hM H X₀ (M⁻¹ * H) k ?_ fun W₀ _ ↦ ?_
  · rw [mem_globalKrylovSubspace_iff_exists_degreeLT]
    exact ⟨q, hq_deg, hdiff_eq.symm⟩
  · rw [hsol, sub_self, frobeniusInner_def]
    simp

end GlobalConjugateGradientNonExposed

end Papers.arxiv_2409_02652

end
