module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Padovan, Blaine Vollmer, Daniel J.
   Bodony, "Data-driven model reduction via non-intrusive optimization of projection operators
   and reduced-order dynamics", arXiv:2401.01290 (v1), https://arxiv.org/abs/2401.01290, DOI:
   https://doi.org/10.1137/24m1628414. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01290.ParameterGradients
public import Papers.arxiv_2401_01290.RiemannianManifold

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Genuine-Carrier Stiefel and Grassmannian Counterexamples for Source Gradient Formulas

This module formalizes the two printed Euclidean gradient formulas in `manuscript.tex`
(`arXiv:2401.01290v1`, Section 2.3, `\label{prop:gradient}`, `\eqref{eq:grad_Phi}` at lines 311–312
and line 313) and proves explicit genuine-carrier counterexamples on
`Matrix.stiefelMatrixSet (Fin 3) (Fin 2)` (`n = 3`, `r = 2`, strictly positive horizon
`t₀ = 0 < 1 = times 0`) under all standing hypotheses of the paper, showing that both printed
formulas disagree with the true directional derivatives of `nitromLagrangian` as well as with the
Riemannian gradients on the Grassmannian horizontal subspace `grassmannHorizontalSubspace Φ` and
Stiefel tangent space `Matrix.stiefelTangentSubspace Ψ` under standard Lean axioms.

## Main declarations

- **Grassmannian horizontal Riesz projection**:
  `grassmannAmbientMetric_grassmannHorizontalProj_left`.
- **Printed formula and counterexample for $\nabla_{\Phi} L$ (`\eqref{eq:grad_Phi}`)**:
  `nitromGradPhiPaperFormula`, `nitromGradPhiPaperFormula_def`,
  `exists_grad_phi_paper_formula_counterexample`.
- **Printed formula and counterexample for $\nabla_{\Psi} L$ (`manuscript.tex`, line 313)**:
  `nitromGradPsiPaperFormula`, `nitromGradPsiPaperFormula_def`,
  `exists_grad_psi_paper_formula_counterexample`.

## Source correspondence

- `manuscript.tex` (`arXiv:2401.01290v1`):
  - `\label{prop:gradient}`, `\eqref{eq:grad_Phi}` (lines 311–313) and Appendix A (lines 885–893).
  - See `README.md#formalization-notes` for details on the two transpose discrepancies and the
    repaired gradients `nitromGradPhi` and `nitromGradPsi`.
-/

public section
open scoped Matrix
namespace Papers.arxiv_2401_01290

section SourceErrataCounterexamples
open Matrix

/-- Riesz gradient representation on `grassmannHorizontalSubspace Φ` at a Stiefel frame
`Φ ∈ Matrix.stiefelMatrixSet n r`. -/
theorem grassmannAmbientMetric_grassmannHorizontalProj_left {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r] {Φ : Matrix n r ℝ} (hΦ : Φ ∈ Matrix.stiefelMatrixSet n r)
    (G : Matrix n r ℝ) {ξ : Matrix n r ℝ} (hξ : ξ ∈ grassmannHorizontalSubspace Φ) :
    grassmannAmbientMetric Φ (grassmannHorizontalProj Φ G) ξ = (Gᵀ * ξ).trace := by
  have hΦ_lin := (linearIndependent_and_rank_of_mem_stiefelMatrixSet hΦ).1
  have hortho := (mem_grassmannHorizontalSubspace_iff_forall_vertical_ortho hΦ_lin).mp hξ
    (G - grassmannHorizontalProj Φ G) (sub_grassmannHorizontalProj_mem_vertical Φ G)
  have hsub : grassmannAmbientMetric Φ ξ (G - grassmannHorizontalProj Φ G) =
      grassmannAmbientMetric Φ ξ G - grassmannAmbientMetric Φ ξ (grassmannHorizontalProj Φ G) := by
    rw [show G - grassmannHorizontalProj Φ G = G + (-1 : ℝ) • grassmannHorizontalProj Φ G by
      simp [sub_eq_add_neg], grassmannAmbientMetric_add_right,
      grassmannAmbientMetric_smul_right]; ring
  rw [hsub, sub_eq_zero] at hortho
  rw [grassmannAmbientMetric_comm, ← hortho, grassmannAmbientMetric_comm,
    grassmannAmbientMetric_of_mem_stiefelMatrixSet hΦ, stiefelMetric_def]

/-- Printed formula for $\nabla_{\Phi} L$ in `\eqref{eq:grad_Phi}` (`manuscript.tex`, lines
311–312) using rightmost $(\Psi^{\mathsf{T}} \Phi)^{-1}$. -/
noncomputable def nitromGradPhiPaperFormula {n r p : Type*} [Fintype n] [Fintype r] [Fintype p]
    [DecidableEq n] [DecidableEq r] (Φ Ψ : Matrix n r ℝ) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ)
    (zHat : ℝ → r → ℝ) {N : ℕ} (times : Fin N → ℝ) (C : Fin N → Matrix p n ℝ) : Matrix n r ℝ :=
  -((2 : ℝ) • ∑ i : Fin N, (1 - Ψ * (Φᵀ * Ψ)⁻¹ * Φᵀ) *
    Matrix.vecMulVec ((C i)ᵀ *ᵥ nitromResidual Φ Ψ h y zHat (times i)) (zHat (times i)) *
    (Ψᵀ * Φ)⁻¹)

/-- Definitional expansion of `nitromGradPhiPaperFormula`. -/
theorem nitromGradPhiPaperFormula_def {n r p : Type*} [Fintype n] [Fintype r] [Fintype p]
    [DecidableEq n] [DecidableEq r] (Φ Ψ : Matrix n r ℝ) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ)
    (zHat : ℝ → r → ℝ) {N : ℕ} (times : Fin N → ℝ) (C : Fin N → Matrix p n ℝ) :
    nitromGradPhiPaperFormula Φ Ψ h y zHat times C =
      -((2 : ℝ) • ∑ i : Fin N, (1 - Ψ * (Φᵀ * Ψ)⁻¹ * Φᵀ) *
        Matrix.vecMulVec ((C i)ᵀ *ᵥ nitromResidual Φ Ψ h y zHat (times i)) (zHat (times i)) *
        (Ψᵀ * Φ)⁻¹) := by rfl

/-- Genuine-carrier counterexample on `Matrix.stiefelMatrixSet (Fin 3) (Fin 2)` (`t₀ < times 0` and
`ξ ∈ grassmannHorizontalSubspace Φ`) showing that `nitromGradPhiPaperFormula` disagrees with both
the directional derivative of `nitromLagrangian` and its Grassmannian Riemannian gradient. -/
theorem exists_grad_phi_paper_formula_counterexample :
    ∃ (Φ Ψ ξ : Matrix (Fin 3) (Fin 2) ℝ) (Ar : Matrix (Fin 2) (Fin 2) ℝ)
      (Hr : Fin 2 → Fin 2 → Fin 2 → ℝ) (Br : Matrix (Fin 2) (Fin 1) ℝ)
      (C : Fin 1 → Matrix (Fin 1) (Fin 3) ℝ) (h : (Fin 3 → ℝ) → (Fin 1 → ℝ))
      (y : ℝ → Fin 1 → ℝ) (u : ℝ → Fin 1 → ℝ) (x₀ : Fin 3 → ℝ)
      (zHat zHatDot : ℝ → Fin 2 → ℝ) (times : Fin 1 → ℝ) (lam : Fin 1 → ℝ → Fin 2 → ℝ) (t₀ : ℝ),
      Φ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) ∧
      Ψ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) ∧
      ξ ∈ grassmannHorizontalSubspace Φ ∧
      IsUnit (Ψᵀ * Φ) ∧ t₀ < times 0 ∧
      (∀ i : Fin 1, HasFDerivAt h (C i).mulVecLin.toContinuousLinearMap
        (petrovGalerkinDecoder Φ Ψ *ᵥ zHat (times i))) ∧
      IsNiTROMTrajectory Ψ (quadReducedDrift Ar Hr Br) zHat u x₀ t₀ (times 0) ∧
      IsAdjointROMTrajectory Φ Ψ Ar Hr (C 0) h y zHat (lam 0) t₀ (times 0) ∧
      HasDerivAt
        (fun s : ℝ ↦ nitromLagrangian (Φ + s • ξ) Ψ Ar Hr Br h y u x₀ zHat zHatDot times lam t₀)
        (((nitromGradPhi Φ Ψ h y zHat times C)ᵀ * ξ).trace) 0 ∧
      ((nitromGradPhi Φ Ψ h y zHat times C)ᵀ * ξ).trace ≠
        ((nitromGradPhiPaperFormula Φ Ψ h y zHat times C)ᵀ * ξ).trace ∧
      grassmannAmbientMetric Φ
          (grassmannHorizontalProj Φ (nitromGradPhi Φ Ψ h y zHat times C)) ξ ≠
        grassmannAmbientMetric Φ
          (grassmannHorizontalProj Φ (nitromGradPhiPaperFormula Φ Ψ h y zHat times C)) ξ := by
  let Φ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  let Ψ : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of ![![3 / 5, -4 / 5], ![12 / 25, 9 / 25], ![16 / 25, 12 / 25]]
  let ξ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 0], ![1, 0]]
  let C₀ : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![0, 0, 1]]
  let z₀ : Fin 2 → ℝ := ![3, -4]
  have hΦ_st : Φ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Φ, Matrix.mul_apply, Fin.sum_univ_three]
  have hΨ_st : Ψ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ψ, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hξ_hor : ξ ∈ grassmannHorizontalSubspace Φ := by
    rw [mem_grassmannHorizontalSubspace_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Φ, ξ, Matrix.mul_apply, Fin.sum_univ_three]
  have hM_eq : Ψᵀ * Φ = Matrix.of ![![3 / 5, 12 / 25], ![-4 / 5, 9 / 25]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ψ, Φ, Matrix.mul_apply, Fin.sum_univ_three]
  have hM_det : (Ψᵀ * Φ).det = 3 / 5 := by rw [hM_eq, Matrix.det_fin_two_of]; norm_num
  have hM : IsUnit (Ψᵀ * Φ) := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hM_det]; norm_num)
  have hMinv : (Ψᵀ * Φ)⁻¹ = Matrix.of ![![3 / 5, -4 / 5], ![4 / 3, 1]] := by
    refine Matrix.inv_eq_right_inv ?_; rw [hM_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hMTinv : (Φᵀ * Ψ)⁻¹ = Matrix.of ![![3 / 5, 4 / 3], ![-4 / 5, 1]] := by
    have hT : Φᵀ * Ψ = (Ψᵀ * Φ)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hT, ← Matrix.transpose_nonsing_inv, hMinv]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hres : nitromResidual Φ Ψ (fun x ↦ C₀ *ᵥ x) (fun _ ↦ ![1]) (fun _ ↦ z₀) 1 = ![1] := by
    ext i; fin_cases i
    simp [nitromResidual_apply, nitromOutput_apply, petrovGalerkinDecoder_def, Φ, C₀,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  have hneq : ((nitromGradPhi (N := 1) Φ Ψ (fun x ↦ C₀ *ᵥ x) (fun _ ↦ ![1]) (fun _ ↦ z₀)
      (fun _ ↦ 1) (fun _ ↦ C₀))ᵀ * ξ).trace ≠
      ((nitromGradPhiPaperFormula (N := 1) Φ Ψ (fun x ↦ C₀ *ᵥ x) (fun _ ↦ ![1])
        (fun _ ↦ z₀) (fun _ ↦ 1) (fun _ ↦ C₀))ᵀ * ξ).trace := by
    have htrue : ((nitromGradPhi (N := 1) Φ Ψ (fun x ↦ C₀ *ᵥ x) (fun _ ↦ ![1]) (fun _ ↦ z₀)
        (fun _ ↦ 1) (fun _ ↦ C₀))ᵀ * ξ).trace = -10 := by
      rw [nitromGradPhi_def, Fin.sum_univ_one, hres, hMTinv]
      simp only [Φ, Ψ, ξ, C₀, z₀, Matrix.trace, Matrix.diag_apply, Matrix.transpose_apply,
        Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, smul_eq_mul,
        Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    have hpaper : ((nitromGradPhiPaperFormula (N := 1) Φ Ψ (fun x ↦ C₀ *ᵥ x) (fun _ ↦ ![1])
        (fun _ ↦ z₀) (fun _ ↦ 1) (fun _ ↦ C₀))ᵀ * ξ).trace = 106 / 15 := by
      rw [nitromGradPhiPaperFormula_def, Fin.sum_univ_one, hres, hMTinv, hMinv]
      simp only [Φ, Ψ, ξ, C₀, z₀, Matrix.trace, Matrix.diag_apply, Matrix.transpose_apply,
        Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, smul_eq_mul,
        Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    rw [htrue, hpaper]; norm_num
  refine ⟨Φ, Ψ, ξ, 0, 0, 0, fun _ ↦ C₀, fun x ↦ C₀ *ᵥ x, fun _ ↦ ![1], 0, ![5, 0, 0],
    fun _ ↦ z₀, 0, fun _ ↦ 1, fun _ _ ↦ 0, 0, hΦ_st, hΨ_st, hξ_hor, hM, zero_lt_one,
    ?_, ?_, ?_, ?_, hneq, ?_⟩
  · intro _; exact C₀.mulVecLin.toContinuousLinearMap.hasFDerivAt
  · rw [isNiTROMTrajectory_def]; refine ⟨?_, fun t _ ↦ ?_⟩
    · ext i; fin_cases i <;> simp [Ψ, z₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · convert hasDerivAt_const t z₀ using 1
      ext i; simp [quadReducedDrift_apply, quadTensorContract_apply]
  · rw [isAdjointROMTrajectory_def]; refine ⟨?_, fun t _ ↦ ?_⟩
    · rw [hres, hMTinv]; ext i; fin_cases i <;>
        simp only [Φ, C₀, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three, Fin.sum_univ_two,
          Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] <;> norm_num
    · convert hasDerivAt_const t (0 : Fin 2 → ℝ) using 1; ext i; simp
  · exact hasDerivAt_nitromLagrangian_phi hM 0 0 0 (fun _ ↦ C₀) (fun x ↦ C₀ *ᵥ x) (fun _ ↦ ![1])
      0 ![5, 0, 0] (fun _ ↦ z₀) 0 (fun _ ↦ 1) (fun _ _ ↦ 0) 0 ξ
      (fun _ ↦ C₀.mulVecLin.toContinuousLinearMap.hasFDerivAt)
  · rwa [grassmannAmbientMetric_grassmannHorizontalProj_left hΦ_st _ hξ_hor,
      grassmannAmbientMetric_grassmannHorizontalProj_left hΦ_st _ hξ_hor]

/-- Printed formula for $\nabla_{\Psi} L$ (`manuscript.tex`, line 313) when `p = n`, using
`(C i)ᵀ` in place of `C i`. -/
noncomputable def nitromGradPsiPaperFormula {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (Φ Ψ : Matrix n r ℝ) (h : (n → ℝ) → (n → ℝ)) (y : ℝ → n → ℝ) (x₀ : n → ℝ)
    (zHat : ℝ → r → ℝ) {N : ℕ} (times : Fin N → ℝ) (C : Fin N → Matrix n n ℝ)
    (lam : Fin N → ℝ → r → ℝ) (t₀ : ℝ) : Matrix n r ℝ :=
  ∑ i : Fin N, ((2 : ℝ) • (Φ * (Ψᵀ * Φ)⁻¹ * Matrix.replicateCol Unit (zHat (times i)) *
      Matrix.replicateRow Unit (nitromResidual Φ Ψ h y zHat (times i)) *
      (C i)ᵀ * Φ * (Ψᵀ * Φ)⁻¹) - Matrix.vecMulVec x₀ (lam i t₀))

/-- Definitional expansion of `nitromGradPsiPaperFormula`. -/
theorem nitromGradPsiPaperFormula_def {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (Φ Ψ : Matrix n r ℝ) (h : (n → ℝ) → (n → ℝ)) (y : ℝ → n → ℝ) (x₀ : n → ℝ)
    (zHat : ℝ → r → ℝ) {N : ℕ} (times : Fin N → ℝ) (C : Fin N → Matrix n n ℝ)
    (lam : Fin N → ℝ → r → ℝ) (t₀ : ℝ) :
    nitromGradPsiPaperFormula Φ Ψ h y x₀ zHat times C lam t₀ =
      ∑ i : Fin N, ((2 : ℝ) • (Φ * (Ψᵀ * Φ)⁻¹ * Matrix.replicateCol Unit (zHat (times i)) *
          Matrix.replicateRow Unit (nitromResidual Φ Ψ h y zHat (times i)) *
          (C i)ᵀ * Φ * (Ψᵀ * Φ)⁻¹) - Matrix.vecMulVec x₀ (lam i t₀)) := by rfl

/-- Genuine-carrier counterexample on `Matrix.stiefelMatrixSet (Fin 3) (Fin 2)` (`p = n = Fin 3`,
`t₀ < times 0`, and `η ∈ Matrix.stiefelTangentSubspace Ψ`) showing that `nitromGradPsiPaperFormula`
disagrees with both the directional derivative of `nitromLagrangian` and its Stiefel Riemannian
gradient. -/
theorem exists_grad_psi_paper_formula_counterexample :
    ∃ (Φ Ψ η : Matrix (Fin 3) (Fin 2) ℝ) (Ar : Matrix (Fin 2) (Fin 2) ℝ)
      (Hr : Fin 2 → Fin 2 → Fin 2 → ℝ) (Br : Matrix (Fin 2) (Fin 1) ℝ)
      (C : Fin 1 → Matrix (Fin 3) (Fin 3) ℝ) (h : (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (y : ℝ → Fin 3 → ℝ) (u : ℝ → Fin 1 → ℝ) (x₀ : Fin 3 → ℝ)
      (zHat zHatDot : ℝ → Fin 2 → ℝ) (times : Fin 1 → ℝ) (lam : Fin 1 → ℝ → Fin 2 → ℝ) (t₀ : ℝ),
      Φ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) ∧
      Ψ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) ∧
      η ∈ Matrix.stiefelTangentSubspace Ψ ∧
      IsUnit (Ψᵀ * Φ) ∧ t₀ < times 0 ∧
      (∀ i : Fin 1, HasFDerivAt h (C i).mulVecLin.toContinuousLinearMap
        (petrovGalerkinDecoder Φ Ψ *ᵥ zHat (times i))) ∧
      IsNiTROMTrajectory Ψ (quadReducedDrift Ar Hr Br) zHat u x₀ t₀ (times 0) ∧
      IsAdjointROMTrajectory Φ Ψ Ar Hr (C 0) h y zHat (lam 0) t₀ (times 0) ∧
      HasDerivAt
        (fun s : ℝ ↦ nitromLagrangian Φ (Ψ + s • η) Ar Hr Br h y u x₀ zHat zHatDot times lam t₀)
        (((nitromGradPsi Φ Ψ h y x₀ zHat times C lam t₀)ᵀ * η).trace) 0 ∧
      ((nitromGradPsi Φ Ψ h y x₀ zHat times C lam t₀)ᵀ * η).trace ≠
        ((nitromGradPsiPaperFormula Φ Ψ h y x₀ zHat times C lam t₀)ᵀ * η).trace ∧
      stiefelMetric
          (Matrix.stiefelTangentProj Ψ (nitromGradPsi Φ Ψ h y x₀ zHat times C lam t₀)) η ≠
        stiefelMetric
          (Matrix.stiefelTangentProj Ψ
            (nitromGradPsiPaperFormula Φ Ψ h y x₀ zHat times C lam t₀)) η := by
  let Φ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  let Ψ : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of ![![3 / 5, -4 / 5], ![12 / 25, 9 / 25], ![16 / 25, 12 / 25]]
  let η : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, 0], ![4 / 5, 0], ![-3 / 5, 0]]
  let C₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, 0], ![0, 0, 0], ![1, 0, 0]]
  let z₀ : Fin 2 → ℝ := ![16, 12]
  let lam₀ : Fin 2 → ℝ := ![6 / 5, -8 / 5]
  have hΦ_st : Φ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Φ, Matrix.mul_apply, Fin.sum_univ_three]
  have hΨ_st : Ψ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ψ, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hη_tan : η ∈ Matrix.stiefelTangentSubspace Ψ := by
    refine mem_stiefelTangentSubspace_of_mem_grassmannHorizontalSubspace ?_
    rw [mem_grassmannHorizontalSubspace_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ψ, η, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hM_eq : Ψᵀ * Φ = Matrix.of ![![3 / 5, 12 / 25], ![-4 / 5, 9 / 25]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ψ, Φ, Matrix.mul_apply, Fin.sum_univ_three]
  have hM_det : (Ψᵀ * Φ).det = 3 / 5 := by rw [hM_eq, Matrix.det_fin_two_of]; norm_num
  have hM : IsUnit (Ψᵀ * Φ) := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hM_det]; norm_num)
  have hMinv : (Ψᵀ * Φ)⁻¹ = Matrix.of ![![3 / 5, -4 / 5], ![4 / 3, 1]] := by
    refine Matrix.inv_eq_right_inv ?_; rw [hM_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hMTinv : (Φᵀ * Ψ)⁻¹ = Matrix.of ![![3 / 5, 4 / 3], ![-4 / 5, 1]] := by
    have hT : Φᵀ * Ψ = (Ψᵀ * Φ)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hT, ← Matrix.transpose_nonsing_inv, hMinv]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hres : nitromResidual Φ Ψ (fun x ↦ C₀ *ᵥ x) (fun _ ↦ ![0, 0, 1]) (fun _ ↦ z₀) 1 =
      ![0, 0, 1] := by
    ext i; fin_cases i <;>
      simp [nitromResidual_apply, nitromOutput_apply, petrovGalerkinDecoder_def, hMinv, Φ, C₀, z₀,
        Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two];
      norm_num
  have hneq : ((nitromGradPsi (N := 1) Φ Ψ (fun x ↦ C₀ *ᵥ x) (fun _ ↦ ![0, 0, 1]) ![0, 0, 25]
      (fun _ ↦ z₀) (fun _ ↦ 1) (fun _ ↦ C₀) (fun _ _ ↦ lam₀) 0)ᵀ * η).trace ≠
      ((nitromGradPsiPaperFormula (N := 1) Φ Ψ (fun x ↦ C₀ *ᵥ x) (fun _ ↦ ![0, 0, 1])
        ![0, 0, 25] (fun _ ↦ z₀) (fun _ ↦ 1) (fun _ ↦ C₀) (fun _ _ ↦ lam₀) 0)ᵀ * η).trace := by
    have htrue : ((nitromGradPsi (N := 1) Φ Ψ (fun x ↦ C₀ *ᵥ x) (fun _ ↦ ![0, 0, 1]) ![0, 0, 25]
        (fun _ ↦ z₀) (fun _ ↦ 1) (fun _ ↦ C₀) (fun _ _ ↦ lam₀) 0)ᵀ * η).trace = 50 := by
      rw [nitromGradPsi_def, Fin.sum_univ_one, hres, petrovGalerkinDecoder_def, hMinv]
      simp only [Φ, η, C₀, z₀, lam₀, Matrix.trace, Matrix.diag_apply, Matrix.transpose_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
        Matrix.mulVec, dotProduct, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_three,
        Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; norm_num
    have hpaper : ((nitromGradPsiPaperFormula (N := 1) Φ Ψ (fun x ↦ C₀ *ᵥ x)
        (fun _ ↦ ![0, 0, 1]) ![0, 0, 25] (fun _ ↦ z₀) (fun _ ↦ 1) (fun _ ↦ C₀)
        (fun _ _ ↦ lam₀) 0)ᵀ * η).trace = 18 := by
      rw [nitromGradPsiPaperFormula_def, Fin.sum_univ_one, hres, hMinv]
      simp only [Φ, η, C₀, z₀, lam₀, Matrix.trace, Matrix.diag_apply, Matrix.transpose_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
        Matrix.replicateCol_apply, Matrix.replicateRow_apply, Matrix.of_apply, smul_eq_mul,
        Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; norm_num
    rw [htrue, hpaper]; norm_num
  refine ⟨Φ, Ψ, η, 0, 0, 0, fun _ ↦ C₀, fun x ↦ C₀ *ᵥ x, fun _ ↦ ![0, 0, 1], 0, ![0, 0, 25],
    fun _ ↦ z₀, 0, fun _ ↦ 1, fun _ _ ↦ lam₀, 0, hΦ_st, hΨ_st, hη_tan, hM, zero_lt_one,
    ?_, ?_, ?_, ?_, hneq, ?_⟩
  · intro _; exact C₀.mulVecLin.toContinuousLinearMap.hasFDerivAt
  · rw [isNiTROMTrajectory_def]; refine ⟨?_, fun t _ ↦ ?_⟩
    · ext i; fin_cases i <;>
        simp [Ψ, z₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · convert hasDerivAt_const t z₀ using 1
      ext i; simp [quadReducedDrift_apply, quadTensorContract_apply]
  · rw [isAdjointROMTrajectory_def]; refine ⟨?_, fun t _ ↦ ?_⟩
    · rw [hres, hMTinv]; ext i; fin_cases i <;>
        simp only [Φ, C₀, lam₀, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three, Fin.sum_univ_two,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] <;> norm_num
    · convert hasDerivAt_const t lam₀ using 1
      ext i; simp [Matrix.mulVec, dotProduct, quadReducedDriftJacobian_apply]
  · exact hasDerivAt_nitromLagrangian_psi hM 0 0 0 (fun _ ↦ C₀) (fun x ↦ C₀ *ᵥ x)
      (fun _ ↦ ![0, 0, 1]) 0 ![0, 0, 25] (fun _ ↦ z₀) 0 (fun _ ↦ 1) (fun _ _ ↦ lam₀) 0 η
      (fun _ ↦ C₀.mulVecLin.toContinuousLinearMap.hasFDerivAt)
  · rwa [stiefelMetric_stiefelTangentProj_left _ hη_tan,
      stiefelMetric_stiefelTangentProj_left _ hη_tan]

end SourceErrataCounterexamples
end Papers.arxiv_2401_01290
