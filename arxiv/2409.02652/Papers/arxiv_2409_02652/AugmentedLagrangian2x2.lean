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

public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import PaperLib.NumericalAnalysis.SaddlePoint.AugmentedLagrangian
public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
public import Papers.arxiv_2409_02652.StokesDiscretization

/-!
# 2×2 Augmented Lagrangian Preconditioning and Spectral Analysis

Formalization of Section 3 (`\section{$2\times 2$ Strategy for solving linear system
(\ref{saddle2})}`, lines 445–562) of A. Badahmane, A. Ratnani, and H. Sadok,
*Novel Approach for solving the discrete Stokes problems based on Augmented Lagrangian and Global
Techniques with applications for Stokes problems* (`arXiv:2409.02652v1`, `CC0 1.0`),
`Novel.tex`.

## Main declarations

* **Grad-div augmented `2×2` system & preconditioner `\mathcal{P}_{\gamma,\alpha}`
  (`\eqref{Pgamma}`)**:
  `Papers.«arxiv-2409.02652».gradDivSaddle2x2Rhs`,
  `Papers.«arxiv-2409.02652».gradDivSaddle2x2_mulVec_iff_saddle2x2_mulVec`,
  `Papers.«arxiv-2409.02652».alPrecond2x2`,
  `Papers.«arxiv-2409.02652».det_alPrecond2x2`,
  `Papers.«arxiv-2409.02652».isUnit_alPrecond2x2`,
  `Papers.«arxiv-2409.02652».leftPrecond2x2_mulVec_iff`.
* **Algorithm 5 (`\label{algo2x2}`)**:
  `Papers.«arxiv-2409.02652».applyAlPrecond2x2Inv`,
  `Papers.«arxiv-2409.02652».alPrecond2x2_mulVec_applyAlPrecond2x2Inv`,
  `Papers.«arxiv-2409.02652».applyAlPrecond2x2Inv_eq_inv_mulVec`.
* **Section 3.2 Spectral Analysis & Theorem 3.1 (`\label{theo1}`)**:
  `Papers.«arxiv-2409.02652».genEigSystem2x2_iff`,
  `Papers.«arxiv-2409.02652».alPrecond2x2_inv_mul_alSaddleMatrix_mulVec_one`,
  `Papers.«arxiv-2409.02652».card_sub_card_le_finrank_eigenspace_one`,
  `Papers.«arxiv-2409.02652».eigVec_components_ne_zero_of_ne_one`,
  `Papers.«arxiv-2409.02652».quadEq_of_genEig2x2`,
  `Papers.«arxiv-2409.02652».exists_alPrecond2x2_neg_eigenvalue_and_three_eigvals`.
* **Sign-flipped positive-spectrum variant `\mathcal{P}_{\gamma,\alpha}^{(-)}` & GMRES**:
  `Papers.«arxiv-2409.02652».alPrecond2x2Neg`,
  `Papers.«arxiv-2409.02652».isUnit_alPrecond2x2Neg`,
  `Papers.«arxiv-2409.02652».applyAlPrecond2x2NegInv`,
  `Papers.«arxiv-2409.02652».alPrecond2x2Neg_mulVec_applyAlPrecond2x2NegInv`,
  `Papers.«arxiv-2409.02652».quadEq_of_genEig2x2Neg`,
  `Papers.«arxiv-2409.02652».pos_of_quadEq_alPrecond2x2Neg`,
  `Papers.«arxiv-2409.02652».gmresIterate_alPrecond2x2_eq_inv_of_card_le`.

## Source correspondence

Corresponds to `Novel.tex`, Section 3 (lines 445–562):
- Grad-div augmented `2×2` system `\bar{\mathcal{A}}_{2\times 2}` (lines 448–455)
- Preconditioner `\mathcal{P}_{\gamma,\alpha}` and Algorithm 5 (`\label{algo2x2}`, lines 466–484)
- Spectral analysis and Theorem 3.1 (`\label{theo1}`, lines 494–561).
  See `README.md` (`## Formalization Notes`) for mathematical discrepancies and counterexamples.
-/

@[expose] public section

namespace Papers.arxiv_2409_02652

open Polynomial
open Matrix (fromBlocks alAugMatrix alSaddleMatrix)
open scoped Matrix

/-! ### 1. Grad-Div Augmented 2×2 System, Preconditioner `\mathcal{P}_{\gamma,\alpha}`,
& Algorithm 5 -/

section Preconditioner2x2

variable {ι ι_p : Type*} [Fintype ι_p] [DecidableEq ι_p]

/-- Right-hand side `\bar{\mathbf{b}} = (f + \gamma B^T Q^{-1} g; g)` for the grad-div
augmented `2×2` saddle-point system (at `\gamma = 1` this reduces to `f + B^T Q^{-1} g`). -/
noncomputable def gradDivSaddle2x2Rhs (B : Matrix ι_p ι ℝ) (Q : Matrix ι_p ι_p ℝ)
    (γ : ℝ) (f : ι → ℝ) (g : ι_p → ℝ) : ι ⊕ ι_p → ℝ :=
  Sum.elim (f + γ • (Bᵀ *ᵥ (Q⁻¹ *ᵥ g))) g

/-- Definitional unfolding of `gradDivSaddle2x2Rhs`. -/
theorem gradDivSaddle2x2Rhs_def (B : Matrix ι_p ι ℝ) (Q : Matrix ι_p ι_p ℝ)
    (γ : ℝ) (f : ι → ℝ) (g : ι_p → ℝ) :
    gradDivSaddle2x2Rhs B Q γ f g = Sum.elim (f + γ • (Bᵀ *ᵥ (Q⁻¹ *ᵥ g))) g := rfl

/-- `2×2` augmented Lagrangian preconditioner
`\mathcal{P}_{\gamma,\alpha} = [[A + \gamma B^T Q^{-1} B, (1 - \gamma\alpha^{-1}) B^T],
[0, \alpha^{-1} Q]]`. -/
noncomputable def alPrecond2x2 (A : Matrix ι ι ℝ) (B : Matrix ι_p ι ℝ)
    (Q : Matrix ι_p ι_p ℝ) (γ α : ℝ) : Matrix (ι ⊕ ι_p) (ι ⊕ ι_p) ℝ :=
  fromBlocks (alAugMatrix A B Q γ) ((1 - γ * α⁻¹) • Bᵀ) 0 (α⁻¹ • Q)

/-- Definitional unfolding of `alPrecond2x2`. -/
theorem alPrecond2x2_def (A : Matrix ι ι ℝ) (B : Matrix ι_p ι ℝ)
    (Q : Matrix ι_p ι_p ℝ) (γ α : ℝ) :
    alPrecond2x2 A B Q γ α =
      fromBlocks (alAugMatrix A B Q γ) ((1 - γ * α⁻¹) • Bᵀ) 0 (α⁻¹ • Q) := rfl

variable [Fintype ι]

private lemma sum_elim_eq_iff {α β γ : Type*} {f₁ f₂ : α → γ} {g₁ g₂ : β → γ} :
    Sum.elim f₁ g₁ = Sum.elim f₂ g₂ ↔ f₁ = f₂ ∧ g₁ = g₂ :=
  ⟨fun h ↦ ⟨funext fun a ↦ congrFun h (Sum.inl a), funext fun b ↦ congrFun h (Sum.inr b)⟩,
    fun ⟨hf, hg⟩ ↦ by rw [hf, hg]⟩

/-- Exact equivalence between the grad-div augmented `2×2` linear system
`\bar{\mathcal{A}}_{2\times 2} \bar{u} = \bar{b}` and the unaugmented `2×2` saddle-point
system. -/
theorem gradDivSaddle2x2_mulVec_iff_saddle2x2_mulVec (A : Matrix ι ι ℝ) (B : Matrix ι_p ι ℝ)
    (Q : Matrix ι_p ι_p ℝ) (γ : ℝ) (u f : ι → ℝ) (p g : ι_p → ℝ) :
    alSaddleMatrix A B Q γ *ᵥ Sum.elim u p = gradDivSaddle2x2Rhs B Q γ f g ↔
      saddle2x2 A B *ᵥ Sum.elim u p = Sum.elim f g := by
  simp only [Matrix.alSaddleMatrix_def, saddle2x2_def, Matrix.stabilizedSaddleMatrix_def,
    Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.alAugMatrix_def,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.zero_mulVec, neg_zero, add_zero,
    ← Matrix.mulVec_mulVec, gradDivSaddle2x2Rhs_def, sum_elim_eq_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩⟩
  · rw [h2] at h1
    have h1' : (A *ᵥ u + Bᵀ *ᵥ p) + γ • (Bᵀ *ᵥ (Q⁻¹ *ᵥ g)) = f + γ • (Bᵀ *ᵥ (Q⁻¹ *ᵥ g)) := by
      convert h1 using 1; abel
    exact add_right_cancel h1'
  · rw [h2]
    calc
      A *ᵥ u + γ • (Bᵀ *ᵥ (Q⁻¹ *ᵥ g)) + Bᵀ *ᵥ p
          = (A *ᵥ u + Bᵀ *ᵥ p) + γ • (Bᵀ *ᵥ (Q⁻¹ *ᵥ g)) := by abel
      _ = f + γ • (Bᵀ *ᵥ (Q⁻¹ *ᵥ g)) := by rw [h1]

/-- Determinant formula for `\mathcal{P}_{\gamma,\alpha}`. -/
theorem det_alPrecond2x2 [DecidableEq ι] (A : Matrix ι ι ℝ) (B : Matrix ι_p ι ℝ)
    (Q : Matrix ι_p ι_p ℝ) (γ α : ℝ) :
    (alPrecond2x2 A B Q γ α).det =
      (alAugMatrix A B Q γ).det * (α⁻¹ ^ Fintype.card ι_p * Q.det) := by
  rw [alPrecond2x2_def, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul]

omit [Fintype ι] in
private lemma posDef_alAugMatrix_of_posDef [Finite ι] {A : Matrix ι ι ℝ}
    {Q : Matrix ι_p ι_p ℝ} {γ : ℝ} (hA : A.PosDef) (hQ : Q.PosDef) (hγ : 0 < γ)
    (B : Matrix ι_p ι ℝ) : (alAugMatrix A B Q γ).PosDef := by
  classical
  let := Fintype.ofFinite ι
  exact Matrix.posDef_alAugMatrix hA.posSemidef
    (fun x hx _ ↦ hA.mulVec_injective (by simpa using hx)) hQ hγ

/-- Nonsingularity of `\mathcal{P}_{\gamma,\alpha}` for SPD `A`, SPD `Q`, `γ > 0`, `α ≠ 0`. -/
theorem isUnit_alPrecond2x2 [DecidableEq ι] {A : Matrix ι ι ℝ} {Q : Matrix ι_p ι_p ℝ}
    {γ α : ℝ} (hA : A.PosDef) (hQ : Q.PosDef) (hγ : 0 < γ) (hα : α ≠ 0)
    (B : Matrix ι_p ι ℝ) : IsUnit (alPrecond2x2 A B Q γ α) := by
  have hAug_det : IsUnit (alAugMatrix A B Q γ).det :=
    (alAugMatrix A B Q γ).isUnit_iff_isUnit_det.mp
      (posDef_alAugMatrix_of_posDef hA hQ hγ B).isUnit
  have hQ_det : IsUnit Q.det := Q.isUnit_iff_isUnit_det.mp hQ.isUnit
  rw [Matrix.isUnit_iff_isUnit_det, det_alPrecond2x2]
  exact hAug_det.mul ((IsUnit.mk0 _ (pow_ne_zero _ (inv_ne_zero hα))).mul hQ_det)

/-- Equivalence between the left-preconditioned `2×2` augmented Lagrangian system and the
original `2×2` saddle-point system. -/
theorem leftPrecond2x2_mulVec_iff [DecidableEq ι] {A : Matrix ι ι ℝ} {Q : Matrix ι_p ι_p ℝ}
    {γ α : ℝ} (hA : A.PosDef) (hQ : Q.PosDef) (hγ : 0 < γ) (hα : α ≠ 0)
    (B : Matrix ι_p ι ℝ) (u f : ι → ℝ) (p g : ι_p → ℝ) :
    ((alPrecond2x2 A B Q γ α)⁻¹ * alSaddleMatrix A B Q γ) *ᵥ Sum.elim u p =
        (alPrecond2x2 A B Q γ α)⁻¹ *ᵥ gradDivSaddle2x2Rhs B Q γ f g ↔
      saddle2x2 A B *ᵥ Sum.elim u p = Sum.elim f g := by
  rw [Matrix.leftPrecond_mulVec_eq_iff (isUnit_alPrecond2x2 hA hQ hγ hα B),
    gradDivSaddle2x2_mulVec_iff_saddle2x2_mulVec]

/-- Exact block-triangular application of `\mathcal{P}_{\gamma,\alpha}^{-1}` to `(r_1; r_2)`
via `y = \alpha Q^{-1} r_2` and
`(A + \gamma B^T Q^{-1} B) x = r_1 - (1 - \gamma\alpha^{-1}) B^T y`. -/
noncomputable def applyAlPrecond2x2Inv [DecidableEq ι] (A : Matrix ι ι ℝ) (B : Matrix ι_p ι ℝ)
    (Q : Matrix ι_p ι_p ℝ) (γ α : ℝ) (r_1 : ι → ℝ) (r_2 : ι_p → ℝ) : ι ⊕ ι_p → ℝ :=
  let y := α • (Q⁻¹ *ᵥ r_2)
  let x := (alAugMatrix A B Q γ)⁻¹ *ᵥ (r_1 - (1 - γ * α⁻¹) • (Bᵀ *ᵥ y))
  Sum.elim x y

/-- Left-inverse property `\mathcal{P}_{\gamma,\alpha} *ᵥ applyAlPrecond2x2Inv ... =
Sum.elim r_1 r_2`. -/
theorem alPrecond2x2_mulVec_applyAlPrecond2x2Inv [DecidableEq ι] {A : Matrix ι ι ℝ}
    {Q : Matrix ι_p ι_p ℝ} {γ α : ℝ} (hA : A.PosDef) (hQ : Q.PosDef) (hγ : 0 < γ) (hα : α ≠ 0)
    (B : Matrix ι_p ι ℝ) (r_1 : ι → ℝ) (r_2 : ι_p → ℝ) :
    alPrecond2x2 A B Q γ α *ᵥ applyAlPrecond2x2Inv A B Q γ α r_1 r_2 = Sum.elim r_1 r_2 := by
  have hAug_det : IsUnit (alAugMatrix A B Q γ).det :=
    (alAugMatrix A B Q γ).isUnit_iff_isUnit_det.mp
      (posDef_alAugMatrix_of_posDef hA hQ hγ B).isUnit
  have hQ_det : IsUnit Q.det := Q.isUnit_iff_isUnit_det.mp hQ.isUnit
  dsimp only [alPrecond2x2, applyAlPrecond2x2Inv]
  rw [Matrix.fromBlocks_mulVec, sum_elim_eq_iff]
  refine ⟨?_, ?_⟩
  · simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hAug_det, Matrix.one_mulVec, Matrix.smul_mulVec, sub_add_cancel]
  · simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mul, Matrix.zero_mulVec,
      zero_add, Matrix.smul_mul, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hQ_det, Matrix.one_mulVec, smul_smul, mul_inv_cancel₀ hα, one_smul]

/-- Matrix-inverse identity
`applyAlPrecond2x2Inv ... = (alPrecond2x2 A B Q γ α)⁻¹ *ᵥ Sum.elim r_1 r_2`. -/
theorem applyAlPrecond2x2Inv_eq_inv_mulVec [DecidableEq ι] {A : Matrix ι ι ℝ}
    {Q : Matrix ι_p ι_p ℝ} {γ α : ℝ} (hA : A.PosDef) (hQ : Q.PosDef) (hγ : 0 < γ) (hα : α ≠ 0)
    (B : Matrix ι_p ι ℝ) (r_1 : ι → ℝ) (r_2 : ι_p → ℝ) :
    applyAlPrecond2x2Inv A B Q γ α r_1 r_2 =
      (alPrecond2x2 A B Q γ α)⁻¹ *ᵥ Sum.elim r_1 r_2 := by
  have hP_det : IsUnit (alPrecond2x2 A B Q γ α).det :=
    (alPrecond2x2 A B Q γ α).isUnit_iff_isUnit_det.mp (isUnit_alPrecond2x2 hA hQ hγ hα B)
  calc
    applyAlPrecond2x2Inv A B Q γ α r_1 r_2
        = ((alPrecond2x2 A B Q γ α)⁻¹ * alPrecond2x2 A B Q γ α) *ᵥ
            applyAlPrecond2x2Inv A B Q γ α r_1 r_2 := by
          rw [Matrix.nonsing_inv_mul _ hP_det, Matrix.one_mulVec]
    _ = (alPrecond2x2 A B Q γ α)⁻¹ *ᵥ
          (alPrecond2x2 A B Q γ α *ᵥ applyAlPrecond2x2Inv A B Q γ α r_1 r_2) :=
        (Matrix.mulVec_mulVec _ _ _).symm
    _ = (alPrecond2x2 A B Q γ α)⁻¹ *ᵥ Sum.elim r_1 r_2 := by
        rw [alPrecond2x2_mulVec_applyAlPrecond2x2Inv hA hQ hγ hα]

end Preconditioner2x2

/-! ### 2. Spectral Analysis & Theorem 3.1 (`\label{theo1}`) -/

section SpectralAnalysis2x2

variable {ι ι_p : Type*} [Fintype ι] [Fintype ι_p] [DecidableEq ι_p]

/-- Block generalized eigenvalue reformulation for
`\bar{\mathcal{A}}_{2\times 2} (u; p) = \mu \mathcal{P}_{\gamma,\alpha} (u; p)`:
- Row 1: `(1 - \mu)(A + \gamma B^T Q^{-1} B) u + (1 + \mu(\gamma\alpha^{-1} - 1)) B^T p = 0`,
- Row 2: `B u = \mu \alpha^{-1} Q p`. -/
theorem genEigSystem2x2_iff (A : Matrix ι ι ℝ) (B : Matrix ι_p ι ℝ) (Q : Matrix ι_p ι_p ℝ)
    (γ α μ : ℝ) (u : ι → ℝ) (p : ι_p → ℝ) :
    alSaddleMatrix A B Q γ *ᵥ Sum.elim u p = μ • (alPrecond2x2 A B Q γ α *ᵥ Sum.elim u p) ↔
      ((1 - μ) • (alAugMatrix A B Q γ *ᵥ u) +
          (1 + μ * (γ * α⁻¹ - 1)) • (Bᵀ *ᵥ p) = 0) ∧
        (B *ᵥ u = (μ * α⁻¹) • (Q *ᵥ p)) := by
  simp only [Matrix.alSaddleMatrix_def, Matrix.stabilizedSaddleMatrix_def,
    Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec,
    neg_zero, add_zero, zero_add, alPrecond2x2_def]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · ext i
    have hi := congrFun h (Sum.inl i)
    simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Matrix.smul_mulVec,
      smul_eq_mul] at hi ⊢
    linarith
  · ext j
    have hj := congrFun h (Sum.inr j)
    simp only [Sum.elim_inr, Pi.smul_apply, Matrix.smul_mulVec, smul_eq_mul] at hj ⊢
    linarith
  · ext (i | j)
    · have h1i := congrFun h1 i
      simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Matrix.smul_mulVec,
        smul_eq_mul] at h1i ⊢
      linarith
    · have h2j := congrFun h2 j
      simp only [Sum.elim_inr, Pi.smul_apply, Matrix.smul_mulVec, smul_eq_mul] at h2j ⊢
      linarith

/-- Kernel velocity eigenvectors (`\mu = 1`): for every `u \in \ker(B)`, `(u; 0)` is an
eigenvector of `\mathcal{P}_{\gamma,\alpha}^{-1} \bar{\mathcal{A}}_{2\times 2}` with eigenvalue
`1`. -/
theorem alPrecond2x2_inv_mul_alSaddleMatrix_mulVec_one [DecidableEq ι] {A : Matrix ι ι ℝ}
    {Q : Matrix ι_p ι_p ℝ} {γ α : ℝ} (hA : A.PosDef) (hQ : Q.PosDef) (hγ : 0 < γ) (hα : α ≠ 0)
    (B : Matrix ι_p ι ℝ) {u : ι → ℝ} (hu : B *ᵥ u = 0) :
    ((alPrecond2x2 A B Q γ α)⁻¹ * alSaddleMatrix A B Q γ) *ᵥ Sum.elim u 0 = Sum.elim u 0 := by
  have hP := isUnit_alPrecond2x2 hA hQ hγ hα B
  have hP_det : IsUnit (alPrecond2x2 A B Q γ α).det :=
    (alPrecond2x2 A B Q γ α).isUnit_iff_isUnit_det.mp hP
  have hgen : alSaddleMatrix A B Q γ *ᵥ Sum.elim u 0 =
      (1 : ℝ) • (alPrecond2x2 A B Q γ α *ᵥ Sum.elim u 0) := by
    rw [genEigSystem2x2_iff]
    simp [hu]
  rw [one_smul] at hgen
  calc
    ((alPrecond2x2 A B Q γ α)⁻¹ * alSaddleMatrix A B Q γ) *ᵥ Sum.elim u 0
        = (alPrecond2x2 A B Q γ α)⁻¹ *ᵥ (alSaddleMatrix A B Q γ *ᵥ Sum.elim u 0) :=
          (Matrix.mulVec_mulVec _ _ _).symm
    _ = (alPrecond2x2 A B Q γ α)⁻¹ *ᵥ (alPrecond2x2 A B Q γ α *ᵥ Sum.elim u 0) := by rw [hgen]
    _ = ((alPrecond2x2 A B Q γ α)⁻¹ * alPrecond2x2 A B Q γ α) *ᵥ Sum.elim u 0 :=
          Matrix.mulVec_mulVec _ _ _
    _ = Sum.elim u 0 := by rw [Matrix.nonsing_inv_mul _ hP_det, Matrix.one_mulVec]

/-- Multiplicity lower bound for the unit eigenvalue `\mu = 1`:
`\dim E_1(\mathcal{P}_{\gamma,\alpha}^{-1} \bar{\mathcal{A}}_{2\times 2}) \ge n_u - n_p`. -/
theorem card_sub_card_le_finrank_eigenspace_one [DecidableEq ι] {A : Matrix ι ι ℝ}
    {Q : Matrix ι_p ι_p ℝ} {γ α : ℝ} (hA : A.PosDef) (hQ : Q.PosDef) (hγ : 0 < γ) (hα : α ≠ 0)
    (B : Matrix ι_p ι ℝ) :
    Fintype.card ι - Fintype.card ι_p ≤
      Module.finrank ℝ
        (Module.End.eigenspace
          ((alPrecond2x2 A B Q γ α)⁻¹ * alSaddleMatrix A B Q γ).mulVecLin 1) := by
  let T := ((alPrecond2x2 A B Q γ α)⁻¹ * alSaddleMatrix A B Q γ).mulVecLin
  let ι_map : LinearMap.ker B.mulVecLin →ₗ[ℝ] Module.End.eigenspace T 1 :=
    { toFun := fun u ↦
        ⟨Sum.elim u.1 0, by
          rw [Module.End.mem_eigenspace_iff, one_smul]
          exact alPrecond2x2_inv_mul_alSaddleMatrix_mulVec_one hA hQ hγ hα B u.2⟩
      map_add' := fun u v ↦ by
        ext (i | j) <;> simp
      map_smul' := fun c u ↦ by
        ext (i | j) <;> simp }
  have hinj : Function.Injective ι_map := by
    intro u v huv
    ext i
    exact congrFun (congrArg Subtype.val huv) (Sum.inl i)
  have hker_le : Module.finrank ℝ (LinearMap.ker B.mulVecLin) ≤
      Module.finrank ℝ (Module.End.eigenspace T 1) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  dsimp only [T] at hker_le
  have hrk := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hrng_le : Module.finrank ℝ (LinearMap.range B.mulVecLin) ≤ Fintype.card ι_p := by
    simpa [Module.finrank_pi] using Submodule.finrank_le (LinearMap.range B.mulVecLin)
  rw [Module.finrank_pi] at hrk
  omega

/-- Non-unit eigenvectors (`\mu \ne 1`): when `A` and `Q` are SPD, `B` has full row rank,
`\gamma > 0`, `\alpha \ne 0`, `\mu \ne 1`, and `(u; p) \ne 0`, we have `\mu \ne 0`, `u \ne 0`,
`p \ne 0`, and `p = (\alpha / \mu) Q^{-1} B u`. -/
theorem eigVec_components_ne_zero_of_ne_one {A : Matrix ι ι ℝ}
    {B : Matrix ι_p ι ℝ} {Q : Matrix ι_p ι_p ℝ} {γ α μ : ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hQ : Q.PosDef)
    (hγ : 0 < γ) (hα : α ≠ 0) (hμ : μ ≠ 1) {u : ι → ℝ} {p : ι_p → ℝ}
    (hne : Sum.elim u p ≠ 0)
    (heig : alSaddleMatrix A B Q γ *ᵥ Sum.elim u p =
      μ • (alPrecond2x2 A B Q γ α *ᵥ Sum.elim u p)) :
    μ ≠ 0 ∧ u ≠ 0 ∧ p ≠ 0 ∧ p = (α / μ) • (Q⁻¹ *ᵥ (B *ᵥ u)) := by
  have hAug : (alAugMatrix A B Q γ).PosDef :=
    Matrix.posDef_alAugMatrix hA.posSemidef
      (fun x hx _ ↦ hA.mulVec_injective (by simpa using hx)) hQ hγ
  have hQ_det : IsUnit Q.det := Q.isUnit_iff_isUnit_det.mp hQ.isUnit
  obtain ⟨hrow1, hrow2⟩ := (genEigSystem2x2_iff A B Q γ α μ u p).mp heig
  have hμ0 : μ ≠ 0 := by
    intro h0
    subst h0
    rw [zero_mul, zero_smul] at hrow2
    rw [sub_zero, one_smul, zero_mul, add_zero, one_smul] at hrow1
    have hu0 : u = 0 := by
      by_contra hu
      have hpos : 0 < u ⬝ᵥ (alAugMatrix A B Q γ *ᵥ u) := by
        simpa [star_trivial] using hAug.dotProduct_mulVec_pos hu
      have hdot : u ⬝ᵥ (alAugMatrix A B Q γ *ᵥ u) + u ⬝ᵥ (Bᵀ *ᵥ p) = 0 := by
        rw [← dotProduct_add, hrow1, dotProduct_zero]
      have hperp : u ⬝ᵥ (Bᵀ *ᵥ p) = 0 := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hrow2, zero_dotProduct]
      linarith
    rw [hu0, Matrix.mulVec_zero, zero_add] at hrow1
    have hp0 : p = 0 := hB.transpose_mulVec_eq_zero_iff.mp hrow1
    exact hne (by rw [hu0, hp0]; ext (i | j) <;> rfl)
  have hp_eq : p = (α / μ) • (Q⁻¹ *ᵥ (B *ᵥ u)) := by
    calc
      p = (1 : ℝ) • p := (one_smul _ _).symm
      _ = ((α / μ) * (μ * α⁻¹)) • p := by
          congr 1; field_simp [hμ0, hα]
      _ = (α / μ) • ((μ * α⁻¹) • ((Q⁻¹ * Q) *ᵥ p)) := by
          rw [Matrix.nonsing_inv_mul _ hQ_det, Matrix.one_mulVec, smul_smul]
      _ = (α / μ) • (Q⁻¹ *ᵥ ((μ * α⁻¹) • (Q *ᵥ p))) := by
          rw [← Matrix.mulVec_mulVec, Matrix.mulVec_smul]
      _ = (α / μ) • (Q⁻¹ *ᵥ (B *ᵥ u)) := by rw [← hrow2]
  have hu0 : u ≠ 0 := by
    intro hu
    have hp0 : p = 0 := by rw [hp_eq, hu, Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero]
    exact hne (by rw [hu, hp0]; ext (i | j) <;> rfl)
  have hp0 : p ≠ 0 := by
    intro hp
    rw [hp, Matrix.mulVec_zero, smul_zero, add_zero] at hrow1
    have h1μ : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ.symm
    have hAug_u : alAugMatrix A B Q γ *ᵥ u = 0 :=
      (smul_eq_zero_iff_right h1μ).mp hrow1
    exact hu0 (hAug.mulVec_injective (by simpa using hAug_u))
  exact ⟨hμ0, hu0, hp0, hp_eq⟩

/-- Quadratic eigenvalue equation satisfied by any non-unit eigenvalue `\mu \ne 1` of
`\mathcal{P}_{\gamma,\alpha}^{-1} \bar{\mathcal{A}}_{2\times 2}`:
`(a + \gamma q) \mu^2 - (a + (2\gamma - \alpha)q)\mu - \alpha q = 0`, where
`a = (u^T A u)/(u^T u)` and `q = (u^T B^T Q^{-1} B u)/(u^T u)`. -/
theorem quadEq_of_genEig2x2 {A : Matrix ι ι ℝ} {B : Matrix ι_p ι ℝ}
    {Q : Matrix ι_p ι_p ℝ} {γ α μ : ℝ} (hA : A.PosDef) (hB : B.HasFullRowRank) (hQ : Q.PosDef)
    (hγ : 0 < γ) (hα : α ≠ 0) (hμ : μ ≠ 1) {u : ι → ℝ} {p : ι_p → ℝ}
    (hne : Sum.elim u p ≠ 0)
    (heig : alSaddleMatrix A B Q γ *ᵥ Sum.elim u p =
      μ • (alPrecond2x2 A B Q γ α *ᵥ Sum.elim u p)) :
    let a := (u ⬝ᵥ (A *ᵥ u)) / (u ⬝ᵥ u)
    let q := (u ⬝ᵥ ((Bᵀ * Q⁻¹ * B) *ᵥ u)) / (u ⬝ᵥ u)
    (a + γ * q) * μ ^ 2 - (a + (2 * γ - α) * q) * μ - α * q = 0 := by
  obtain ⟨hμ0, hu0, _, hp_eq⟩ :=
    eigVec_components_ne_zero_of_ne_one hA hB hQ hγ hα hμ hne heig
  obtain ⟨hrow1, _⟩ := (genEigSystem2x2_iff A B Q γ α μ u p).mp heig
  have huu : u ⬝ᵥ u ≠ 0 := fun h0 ↦ hu0 (dotProduct_star_self_eq_zero.mp (by simpa using h0))
  have hBt_p : Bᵀ *ᵥ p = (α / μ) • ((Bᵀ * Q⁻¹ * B) *ᵥ u) := by
    rw [hp_eq, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hvec : (1 - μ) • (A *ᵥ u) +
      ((1 - μ) * γ + (1 + μ * (γ * α⁻¹ - 1)) * (α / μ)) • ((Bᵀ * Q⁻¹ * B) *ᵥ u) = 0 := by
    rw [Matrix.alAugMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, smul_add, hBt_p,
      smul_smul, smul_smul, add_assoc, ← add_smul] at hrow1
    exact hrow1
  have hdot : (1 - μ) * (u ⬝ᵥ (A *ᵥ u)) +
      ((1 - μ) * γ + (1 + μ * (γ * α⁻¹ - 1)) * (α / μ)) *
        (u ⬝ᵥ ((Bᵀ * Q⁻¹ * B) *ᵥ u)) = 0 := by
    have h0 := congrArg (u ⬝ᵥ ·) hvec
    simpa only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero] using h0
  dsimp only
  have hmul : μ * ((1 - μ) * (u ⬝ᵥ (A *ᵥ u)) +
      ((1 - μ) * γ + (1 + μ * (γ * α⁻¹ - 1)) * (α / μ)) *
        (u ⬝ᵥ ((Bᵀ * Q⁻¹ * B) *ᵥ u))) = 0 := by rw [hdot, mul_zero]
  have hid : -((u ⬝ᵥ (A *ᵥ u)) / (u ⬝ᵥ u) +
      γ * ((u ⬝ᵥ ((Bᵀ * Q⁻¹ * B) *ᵥ u)) / (u ⬝ᵥ u))) * μ ^ 2 +
      ((u ⬝ᵥ (A *ᵥ u)) / (u ⬝ᵥ u) +
      (2 * γ - α) * ((u ⬝ᵥ ((Bᵀ * Q⁻¹ * B) *ᵥ u)) / (u ⬝ᵥ u))) * μ +
      α * ((u ⬝ᵥ ((Bᵀ * Q⁻¹ * B) *ᵥ u)) / (u ⬝ᵥ u)) =
      (μ * ((1 - μ) * (u ⬝ᵥ (A *ᵥ u)) +
        ((1 - μ) * γ + (1 + μ * (γ * α⁻¹ - 1)) * (α / μ)) *
          (u ⬝ᵥ ((Bᵀ * Q⁻¹ * B) *ᵥ u)))) / (u ⬝ᵥ u) := by
    field_simp [hμ0, hα, huu]
    ring
  rw [hmul, zero_div] at hid
  linarith

/-- Counterexample for the `+\alpha^{-1} Q` sign convention: on the `3 × 3` SPD system with
`A = I₂`, `B = [1, 0]`, `Q = I₁`, `\gamma = 1`, `\alpha = 1` (`n_u = 2`, `n_p = 1`), the
preconditioned matrix `\mathcal{P}_{\gamma,\alpha}^{-1} \bar{\mathcal{A}}_{2\times 2}` has
`3 > n_p + 1 = 2` distinct real eigenvalues `\{1, (1 - \sqrt{3})/2, (1 + \sqrt{3})/2\}`, and
`(1 - \sqrt{3})/2 < 0` is strictly negative. -/
theorem exists_alPrecond2x2_neg_eigenvalue_and_three_eigvals :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let M := (alPrecond2x2 A B Q 1 1)⁻¹ * alSaddleMatrix A B Q 1
    let μ₁ := (1 - Real.sqrt 3) / 2
    let μ₂ := (1 + Real.sqrt 3) / 2
    A.PosDef ∧ B.HasFullRowRank ∧ Q.PosDef ∧
      μ₁ < 0 ∧
      1 ≠ μ₁ ∧ 1 ≠ μ₂ ∧ μ₁ ≠ μ₂ ∧
      (∃ v₀ : Fin 2 ⊕ Fin 1 → ℝ, v₀ ≠ 0 ∧ M *ᵥ v₀ = (1 : ℝ) • v₀) ∧
      (∃ v₁ : Fin 2 ⊕ Fin 1 → ℝ, v₁ ≠ 0 ∧ M *ᵥ v₁ = μ₁ • v₁) ∧
      (∃ v₂ : Fin 2 ⊕ Fin 1 → ℝ, v₂ ≠ 0 ∧ M *ᵥ v₂ = μ₂ • v₂) := by
  dsimp only
  have hA : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hQ : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hB : (Matrix.of ![![(1 : ℝ), 0]] : Matrix (Fin 1) (Fin 2) ℝ).HasFullRowRank := by
    rw [Matrix.hasFullRowRank_def]
    intro y
    refine ⟨![y 0, 0], ?_⟩
    ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]
  have hP := isUnit_alPrecond2x2 hA hQ zero_lt_one one_ne_zero (Matrix.of ![![1, 0]])
  have hP_det : IsUnit (alPrecond2x2 (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix.of ![![1, 0]]) 1 1 1).det :=
    (alPrecond2x2 _ _ _ _ _).isUnit_iff_isUnit_det.mp hP
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hgt1 : 1 < Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg 3]
  have hEigOfGen : ∀ (μ : ℝ) (v : Fin 2 ⊕ Fin 1 → ℝ),
      alSaddleMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) (Matrix.of ![![1, 0]]) 1 1 *ᵥ v =
        μ • (alPrecond2x2 (1 : Matrix (Fin 2) (Fin 2) ℝ) (Matrix.of ![![1, 0]]) 1 1 1 *ᵥ v) →
      ((alPrecond2x2 (1 : Matrix (Fin 2) (Fin 2) ℝ) (Matrix.of ![![1, 0]]) 1 1 1)⁻¹ *
        alSaddleMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) (Matrix.of ![![1, 0]]) 1 1) *ᵥ v = μ • v := by
    intro μ v hgen
    calc
      ((alPrecond2x2 _ _ _ _ _)⁻¹ * alSaddleMatrix _ _ _ _) *ᵥ v
          = (alPrecond2x2 _ _ _ _ _)⁻¹ *ᵥ (alSaddleMatrix _ _ _ _ *ᵥ v) :=
            (Matrix.mulVec_mulVec _ _ _).symm
      _ = (alPrecond2x2 _ _ _ _ _)⁻¹ *ᵥ (μ • (alPrecond2x2 _ _ _ _ _ *ᵥ v)) := by rw [hgen]
      _ = μ • (((alPrecond2x2 _ _ _ _ _)⁻¹ * alPrecond2x2 _ _ _ _ _) *ᵥ v) := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      _ = μ • v := by rw [Matrix.nonsing_inv_mul _ hP_det, Matrix.one_mulVec]
  refine ⟨hA, hB, hQ, by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · refine ⟨Sum.elim ![0, 1] 0, ?_, ?_⟩
    · intro h0; have := congrFun h0 (Sum.inl 1); simp at this
    · refine hEigOfGen 1 _ ?_
      rw [genEigSystem2x2_iff]
      refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · let μ₁ := (1 - Real.sqrt 3) / 2
    refine ⟨Sum.elim ![μ₁, 0] (fun _ ↦ 1), ?_, ?_⟩
    · intro h0; have := congrFun h0 (Sum.inr 0); simp at this
    · refine hEigOfGen μ₁ _ ?_
      rw [genEigSystem2x2_iff]
      refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
        simp [Matrix.alAugMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.mul_apply, μ₁]; nlinarith
  · let μ₂ := (1 + Real.sqrt 3) / 2
    refine ⟨Sum.elim ![μ₂, 0] (fun _ ↦ 1), ?_, ?_⟩
    · intro h0; have := congrFun h0 (Sum.inr 0); simp at this
    · refine hEigOfGen μ₂ _ ?_
      rw [genEigSystem2x2_iff]
      refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
        simp [Matrix.alAugMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.mul_apply, μ₂]; nlinarith

/-! ### 3. Sign-Flipped Positive-Spectrum Preconditioner `\mathcal{P}_{\gamma,\alpha}^{(-)}`
& GMRES -/

/-- Sign-flipped `2×2` augmented Lagrangian preconditioner `\mathcal{P}_{\gamma,\alpha}^{(-)}`
with `-\alpha^{-1} Q` in the `(2,2)` block, recovering the positive-root quadratic
`(a + \gamma q)\mu^2 - (a + \alpha q)\mu + \alpha q = 0`. -/
noncomputable def alPrecond2x2Neg (A : Matrix ι ι ℝ) (B : Matrix ι_p ι ℝ)
    (Q : Matrix ι_p ι_p ℝ) (γ α : ℝ) : Matrix (ι ⊕ ι_p) (ι ⊕ ι_p) ℝ :=
  fromBlocks (alAugMatrix A B Q γ) ((1 - γ * α⁻¹) • Bᵀ) 0 (-(α⁻¹) • Q)

/-- Nonsingularity of `\mathcal{P}_{\gamma,\alpha}^{(-)}` for SPD `A`, SPD `Q`, `γ > 0`, `α ≠ 0`. -/
theorem isUnit_alPrecond2x2Neg [DecidableEq ι] {A : Matrix ι ι ℝ} {Q : Matrix ι_p ι_p ℝ}
    {γ α : ℝ} (hA : A.PosDef) (hQ : Q.PosDef) (hγ : 0 < γ) (hα : α ≠ 0)
    (B : Matrix ι_p ι ℝ) : IsUnit (alPrecond2x2Neg A B Q γ α) := by
  have hAug_det : IsUnit (alAugMatrix A B Q γ).det :=
    (alAugMatrix A B Q γ).isUnit_iff_isUnit_det.mp
      (posDef_alAugMatrix_of_posDef hA hQ hγ B).isUnit
  have hQ_det : IsUnit Q.det := Q.isUnit_iff_isUnit_det.mp hQ.isUnit
  rw [Matrix.isUnit_iff_isUnit_det, alPrecond2x2Neg, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_smul]
  exact hAug_det.mul
    ((IsUnit.mk0 _ (pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero hα)))).mul hQ_det)

/-- Exact application of `(\mathcal{P}_{\gamma,\alpha}^{(-)})^{-1}` to `(r_1; r_2)` via
`y = -\alpha Q^{-1} r_2` and `(A + \gamma B^T Q^{-1} B) x = r_1 - (1 - \gamma\alpha^{-1}) B^T y`. -/
noncomputable def applyAlPrecond2x2NegInv [DecidableEq ι] (A : Matrix ι ι ℝ) (B : Matrix ι_p ι ℝ)
    (Q : Matrix ι_p ι_p ℝ) (γ α : ℝ) (r_1 : ι → ℝ) (r_2 : ι_p → ℝ) : ι ⊕ ι_p → ℝ :=
  let y := -(α • (Q⁻¹ *ᵥ r_2))
  let x := (alAugMatrix A B Q γ)⁻¹ *ᵥ (r_1 - (1 - γ * α⁻¹) • (Bᵀ *ᵥ y))
  Sum.elim x y

/-- Correctness of `applyAlPrecond2x2NegInv`. -/
theorem alPrecond2x2Neg_mulVec_applyAlPrecond2x2NegInv [DecidableEq ι] {A : Matrix ι ι ℝ}
    {Q : Matrix ι_p ι_p ℝ} {γ α : ℝ} (hA : A.PosDef) (hQ : Q.PosDef) (hγ : 0 < γ) (hα : α ≠ 0)
    (B : Matrix ι_p ι ℝ) (r_1 : ι → ℝ) (r_2 : ι_p → ℝ) :
    alPrecond2x2Neg A B Q γ α *ᵥ applyAlPrecond2x2NegInv A B Q γ α r_1 r_2 = Sum.elim r_1 r_2 := by
  have hAug_det : IsUnit (alAugMatrix A B Q γ).det :=
    (alAugMatrix A B Q γ).isUnit_iff_isUnit_det.mp
      (posDef_alAugMatrix_of_posDef hA hQ hγ B).isUnit
  have hQ_det : IsUnit Q.det := Q.isUnit_iff_isUnit_det.mp hQ.isUnit
  dsimp only [alPrecond2x2Neg, applyAlPrecond2x2NegInv]
  rw [Matrix.fromBlocks_mulVec, sum_elim_eq_iff]
  refine ⟨?_, ?_⟩
  · simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hAug_det, Matrix.one_mulVec, Matrix.smul_mulVec, sub_add_cancel]
  · simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mul, Matrix.zero_mulVec,
      zero_add, Matrix.smul_mul, Matrix.smul_mulVec, Matrix.mulVec_neg, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQ_det, Matrix.one_mulVec, smul_neg,
      smul_smul, mul_neg, mul_inv_cancel₀ hα, neg_one_smul, neg_neg]

/-- Quadratic eigenvalue equation for `\mathcal{P}_{\gamma,\alpha}^{(-)}`: any non-unit
eigenvalue `\mu \ne 1` of
`(\mathcal{P}_{\gamma,\alpha}^{(-)})^{-1} \bar{\mathcal{A}}_{2\times 2}` satisfies
`(a + \gamma q)\mu^2 - (a + \alpha q)\mu + \alpha q = 0`. -/
theorem quadEq_of_genEig2x2Neg {A : Matrix ι ι ℝ} {B : Matrix ι_p ι ℝ}
    {Q : Matrix ι_p ι_p ℝ} {γ α μ : ℝ} (hA : A.PosDef) (hB : B.HasFullRowRank) (hQ : Q.PosDef)
    (hγ : 0 < γ) (hα : α ≠ 0) (hμ : μ ≠ 1) {u : ι → ℝ} {p : ι_p → ℝ}
    (hne : Sum.elim u p ≠ 0)
    (heig : alSaddleMatrix A B Q γ *ᵥ Sum.elim u p =
      μ • (alPrecond2x2Neg A B Q γ α *ᵥ Sum.elim u p)) :
    let a := (u ⬝ᵥ (A *ᵥ u)) / (u ⬝ᵥ u)
    let q := (u ⬝ᵥ ((Bᵀ * Q⁻¹ * B) *ᵥ u)) / (u ⬝ᵥ u)
    (a + γ * q) * μ ^ 2 - (a + α * q) * μ + α * q = 0 := by
  have hAug : (alAugMatrix A B Q γ).PosDef :=
    Matrix.posDef_alAugMatrix hA.posSemidef
      (fun x hx _ ↦ hA.mulVec_injective (by simpa using hx)) hQ hγ
  have hQ_det : IsUnit Q.det := Q.isUnit_iff_isUnit_det.mp hQ.isUnit
  have hrows : ((1 - μ) • (alAugMatrix A B Q γ *ᵥ u) +
      (1 + μ * (γ * α⁻¹ - 1)) • (Bᵀ *ᵥ p) = 0) ∧
      (B *ᵥ u = -(μ * α⁻¹) • (Q *ᵥ p)) := by
    simp only [Matrix.alSaddleMatrix_def, Matrix.stabilizedSaddleMatrix_def,
      Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec,
      neg_zero, add_zero, zero_add, alPrecond2x2Neg] at heig
    refine ⟨?_, ?_⟩
    · ext i
      have hi := congrFun heig (Sum.inl i)
      simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Matrix.smul_mulVec,
        smul_eq_mul] at hi ⊢
      linarith
    · ext j
      have hj := congrFun heig (Sum.inr j)
      simp only [Sum.elim_inr, Pi.smul_apply, Matrix.smul_mulVec, smul_eq_mul] at hj ⊢
      linarith
  obtain ⟨hrow1, hrow2⟩ := hrows
  have hμ0 : μ ≠ 0 := by
    intro h0
    subst h0
    rw [zero_mul, neg_zero, zero_smul] at hrow2
    rw [sub_zero, one_smul, zero_mul, add_zero, one_smul] at hrow1
    have hu0 : u = 0 := by
      by_contra hu
      have hpos : 0 < u ⬝ᵥ (alAugMatrix A B Q γ *ᵥ u) := by
        simpa [star_trivial] using hAug.dotProduct_mulVec_pos hu
      have hdot : u ⬝ᵥ (alAugMatrix A B Q γ *ᵥ u) + u ⬝ᵥ (Bᵀ *ᵥ p) = 0 := by
        rw [← dotProduct_add, hrow1, dotProduct_zero]
      have hperp : u ⬝ᵥ (Bᵀ *ᵥ p) = 0 := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hrow2, zero_dotProduct]
      linarith
    rw [hu0, Matrix.mulVec_zero, zero_add] at hrow1
    exact hne (by rw [hu0, hB.transpose_mulVec_eq_zero_iff.mp hrow1]; ext (i | j) <;> rfl)
  have hp_eq : p = -(α / μ) • (Q⁻¹ *ᵥ (B *ᵥ u)) := by
    calc
      p = (1 : ℝ) • p := (one_smul _ _).symm
      _ = (-(α / μ) * -(μ * α⁻¹)) • p := by
          congr 1; field_simp [hμ0, hα]
      _ = -(α / μ) • (-(μ * α⁻¹) • ((Q⁻¹ * Q) *ᵥ p)) := by
          rw [Matrix.nonsing_inv_mul _ hQ_det, Matrix.one_mulVec, smul_smul]
      _ = -(α / μ) • (Q⁻¹ *ᵥ (-(μ * α⁻¹) • (Q *ᵥ p))) := by
          rw [← Matrix.mulVec_mulVec, Matrix.mulVec_smul]
      _ = -(α / μ) • (Q⁻¹ *ᵥ (B *ᵥ u)) := by rw [← hrow2]
  have hu0 : u ≠ 0 := by
    intro hu
    have hp0 : p = 0 := by rw [hp_eq, hu, Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero]
    exact hne (by rw [hu, hp0]; ext (i | j) <;> rfl)
  have huu : u ⬝ᵥ u ≠ 0 := fun h0 ↦ hu0 (dotProduct_star_self_eq_zero.mp (by simpa using h0))
  have hBt_p : Bᵀ *ᵥ p = -(α / μ) • ((Bᵀ * Q⁻¹ * B) *ᵥ u) := by
    rw [hp_eq, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hvec : (1 - μ) • (A *ᵥ u) +
      ((1 - μ) * γ + (1 + μ * (γ * α⁻¹ - 1)) * -(α / μ)) • ((Bᵀ * Q⁻¹ * B) *ᵥ u) = 0 := by
    rw [Matrix.alAugMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, smul_add, hBt_p,
      smul_smul, smul_smul, add_assoc, ← add_smul] at hrow1
    exact hrow1
  have hdot : (1 - μ) * (u ⬝ᵥ (A *ᵥ u)) +
      ((1 - μ) * γ + (1 + μ * (γ * α⁻¹ - 1)) * -(α / μ)) *
        (u ⬝ᵥ ((Bᵀ * Q⁻¹ * B) *ᵥ u)) = 0 := by
    have h0 := congrArg (u ⬝ᵥ ·) hvec
    simpa only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero] using h0
  dsimp only
  have hmul : μ * ((1 - μ) * (u ⬝ᵥ (A *ᵥ u)) +
      ((1 - μ) * γ + (1 + μ * (γ * α⁻¹ - 1)) * -(α / μ)) *
        (u ⬝ᵥ ((Bᵀ * Q⁻¹ * B) *ᵥ u))) = 0 := by rw [hdot, mul_zero]
  have hid : -((u ⬝ᵥ (A *ᵥ u)) / (u ⬝ᵥ u) +
      γ * ((u ⬝ᵥ ((Bᵀ * Q⁻¹ * B) *ᵥ u)) / (u ⬝ᵥ u))) * μ ^ 2 +
      ((u ⬝ᵥ (A *ᵥ u)) / (u ⬝ᵥ u) +
      α * ((u ⬝ᵥ ((Bᵀ * Q⁻¹ * B) *ᵥ u)) / (u ⬝ᵥ u))) * μ -
      α * ((u ⬝ᵥ ((Bᵀ * Q⁻¹ * B) *ᵥ u)) / (u ⬝ᵥ u)) =
      (μ * ((1 - μ) * (u ⬝ᵥ (A *ᵥ u)) +
        ((1 - μ) * γ + (1 + μ * (γ * α⁻¹ - 1)) * -(α / μ)) *
          (u ⬝ᵥ ((Bᵀ * Q⁻¹ * B) *ᵥ u)))) / (u ⬝ᵥ u) := by
    field_simp [hμ0, hα, huu]
    ring
  rw [hmul, zero_div] at hid
  linarith

/-- Strict positivity of all real roots of
`(a + \gamma q)\mu^2 - (a + \alpha q)\mu + \alpha q = 0` for `\mathcal{P}_{\gamma,\alpha}^{(-)}`
whenever `a > 0`, `q > 0` (the non-unit eigenvector regime `B u ≠ 0`), `\gamma ≥ 0`, and
`\alpha > 0`. -/
theorem pos_of_quadEq_alPrecond2x2Neg {a q γ α μ : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hγ : 0 ≤ γ) (hα : 0 < α)
    (hquad : (a + γ * q) * μ ^ 2 - (a + α * q) * μ + α * q = 0) : 0 < μ := by
  by_contra hle
  push Not at hle
  have hμ_ne : μ ≠ 0 := by
    intro h0
    subst h0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
      zero_add] at hquad
    have hαq : 0 < α * q := mul_pos hα hq
    linarith
  have hμ_neg : μ < 0 := lt_of_le_of_ne hle hμ_ne
  have h1 : 0 < (a + γ * q) * μ ^ 2 := mul_pos (by nlinarith) (sq_pos_of_ne_zero hμ_ne)
  have h2 : 0 < -(a + α * q) * μ := by
    have hpos : 0 < (a + α * q) * (-μ) := mul_pos (by nlinarith) (neg_pos.mpr hμ_neg)
    linarith
  have h3 : 0 < α * q := mul_pos hα hq
  linarith

/-- **Finite termination of preconditioned GMRES** (`\mathcal{P}_{\gamma,\alpha}^{GMRES}`):
for SPD `A`, full-row-rank `B`, SPD `Q`, `0 < γ`, `α ≠ 0`, preconditioned GMRES applied to
`M := (\mathcal{P}_{\gamma,\alpha})^{-1} \bar{\mathcal{A}}_{2\times 2}` terminates with the
exact solution in at most `Fintype.card (ι ⊕ ι_p)` iterations. -/
theorem gmresIterate_alPrecond2x2_eq_inv_of_card_le [DecidableEq ι] {A : Matrix ι ι ℝ}
    {B : Matrix ι_p ι ℝ} {Q : Matrix ι_p ι_p ℝ} {γ α : ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hQ : Q.PosDef)
    (hγ : 0 < γ) (hα : α ≠ 0) (rhs x₀ : ι ⊕ ι_p → ℝ) {k : ℕ}
    (hk : Fintype.card (ι ⊕ ι_p) ≤ k) :
    let M := (alPrecond2x2 A B Q γ α)⁻¹ * alSaddleMatrix A B Q γ
    (Matrix.gmresIterate M (WithLp.toLp 2 rhs) (WithLp.toLp 2 x₀) k).ofLp =
      M⁻¹ *ᵥ rhs := by
  intro M
  have hP_unit : IsUnit (alPrecond2x2 A B Q γ α) := isUnit_alPrecond2x2 hA hQ hγ hα B
  have hP_det : IsUnit (alPrecond2x2 A B Q γ α).det :=
    (alPrecond2x2 _ _ _ _ _).isUnit_iff_isUnit_det.mp hP_unit
  have hP_inv_unit : IsUnit (alPrecond2x2 A B Q γ α)⁻¹ :=
    ((alPrecond2x2 _ _ _ _ _)⁻¹).isUnit_iff_isUnit_det.mpr
      (by rw [Matrix.det_nonsing_inv]; exact IsUnit.ringInverse hP_det)
  have hA_unit : IsUnit (alSaddleMatrix A B Q γ) :=
    Matrix.isUnit_alSaddleMatrix hB hA.posSemidef
      (fun x hx _ ↦ hA.mulVec_injective (by simpa using hx)) hQ hγ
  have hM_unit : IsUnit M := by
    dsimp only [M]
    exact hP_inv_unit.mul hA_unit
  have hp0 : (minpoly ℝ M).eval 0 ≠ 0 := Matrix.minpoly_eval_zero_ne_zero_of_isUnit hM_unit
  have hdeg_le : (minpoly ℝ M).natDegree ≤ k := by
    have hdvd : minpoly ℝ M ∣ M.charpoly := minpoly.dvd ℝ M (Matrix.aeval_self_charpoly M)
    exact (Polynomial.natDegree_le_of_dvd hdvd (Matrix.charpoly_monic M).ne_zero).trans
      ((Matrix.charpoly_natDegree_eq_dim M).le.trans hk)
  exact congrArg WithLp.ofLp
    (Matrix.gmresIterate_eq_inv_toEuclideanLin_of_aeval_eq_zero hM_unit hdeg_le hp0
      (minpoly.aeval ℝ M) (WithLp.toLp 2 rhs) (WithLp.toLp 2 x₀))

end SpectralAnalysis2x2

end Papers.arxiv_2409_02652
