module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Brugnano, Gianmarco Gurioli, Felice
   Iavernaro, "Numerical solution of FDE-IVPs by using Fractional HBVMs: the fhbvm code",
   arXiv:2403.04916 (v1), https://arxiv.org/abs/2403.04916, DOI:
   https://doi.org/10.1007/s11075-024-01884-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Papers.arxiv_2403_04916.JacobiQuadrature

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Blended Iteration and Spectral Amplification Theory for FHBVMs

Formalizes Section 3.4 (Part 2, lines 703–789) of L. Brugnano, G. Gurioli, and F. Iavernaro,
*Numerical solution of FDE-IVPs by using Fractional HBVMs: the `fhbvm` code* (`arXiv:2403.04916v1`):

1. **Nonlinear FHBVM residual, simplified Newton step, and eigenspace decoupling**:
   `fhbvmNonlinearResidual`, `simplifiedNewtonMatrix`, `simplifiedNewtonStep`, and complex
   eigenspace reduction to `(I_s - q X_s^α) Δγ = η`.
2. **Blended linear system, stationary splitting iteration, and `A`- / `L`-convergence**:
   `blendedTheta`, `blendedMatrix`, `blendedRHS`, `blendedSplitN`, `blendedIterMatrix`,
   `blendedLinearStep`, `blendedRho`, and `isLConvergentBlended_iff_isAConvergentBlended`.
3. **Spectral amplification theory (Theorems 3 & 4) and optimal `ξ`**:
   `spectrum_blendedIterMatrix`, `maxAmplificationFactor`, `isGreatest_blendedRho_imagAxis`,
   `isGreatest_amplification_spectrum`, `maxAmplificationFactor_eq_sup_spectrum`,
   `isLConvergentBlended_iff_maxAmplificationFactor_le_one`, `optimalBlendedXi`, and direct
   specializations to `X_s^α = fhbvmXMatrix α k s` for `0 < α` and `s ≤ k`.

## Main declarations

* `Papers.arxiv_2403_04916.fhbvmNonlinearResidual`,
  `Papers.arxiv_2403_04916.simplifiedNewtonMatrix`,
  `Papers.arxiv_2403_04916.simplifiedNewtonStep`,
  `Papers.arxiv_2403_04916.map_simplifiedNewtonMatrix_mulVec_kronecker_of_mulVec_eq_smul`.
* `Papers.arxiv_2403_04916.blendedTheta`, `Papers.arxiv_2403_04916.blendedThetaMatrix`,
  `Papers.arxiv_2403_04916.blendedMatrix`, `Papers.arxiv_2403_04916.blendedRHS`,
  `Papers.arxiv_2403_04916.blendedSplitN`, `Papers.arxiv_2403_04916.blendedIterMatrix`,
  `Papers.arxiv_2403_04916.blendedLinearStep`, `Papers.arxiv_2403_04916.blendedRho`,
  `Papers.arxiv_2403_04916.forall_tendsto_blendedLinearStep_iterate_iff_blendedRho_lt_one`,
  `Papers.arxiv_2403_04916.IsAConvergentBlended`,
  `Papers.arxiv_2403_04916.IsLConvergentBlended`,
  `Papers.arxiv_2403_04916.isLConvergentBlended_iff_isAConvergentBlended`.
* `Papers.arxiv_2403_04916.spectrum_blendedIterMatrix`,
  `Papers.arxiv_2403_04916.maxAmplificationFactor`,
  `Papers.arxiv_2403_04916.isGreatest_blendedRho_imagAxis`,
  `Papers.arxiv_2403_04916.isGreatest_amplification_spectrum`,
  `Papers.arxiv_2403_04916.maxAmplificationFactor_eq_sup_spectrum`,
  `Papers.arxiv_2403_04916.isLConvergentBlended_iff_maxAmplificationFactor_le_one`,
  `Papers.arxiv_2403_04916.isLConvergentBlended_fhbvmXMatrix_iff_maxAmplificationFactor_le_one`,
  `Papers.arxiv_2403_04916.spectrum_blendedIterMatrix_fhbvmXMatrix`,
  `Papers.arxiv_2403_04916.maxAmplificationFactor_fhbvmXMatrix_eq_sup_spectrum`,
  `Papers.arxiv_2403_04916.optimalBlendedXi`, `Papers.arxiv_2403_04916.optimalBlendedXi_pos`,
  `Papers.arxiv_2403_04916.maxAmplificationFactor_optimalBlendedXi_le`.

## Source correspondence

`fhbvm_code1.tex`, Section 3.4:
`\label{Ggam}`–`\label{xi}` (Theorems 3 & 4, lines 703–789).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2403_04916

open Filter Finset Polynomial Set
open scoped ENNReal Kronecker Matrix Matrix.Norms.Operator NNReal Topology

/-! ### 1. Nonlinear Residual, Simplified Newton Step, and Eigenspace Decoupling -/

section SimplifiedNewton

/-- Nonlinear residual `G(γ) = γ - (𝒫_sᵀ Ω ⊗ I_m) f(φ + h ^ α (ℐ_s^α ⊗ I_m) γ)`. -/
def fhbvmNonlinearResidual (α h : ℝ) {k s m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (φ : Fin k × Fin m → ℝ) (γ : Fin s × Fin m → ℝ) : Fin s × Fin m → ℝ :=
  let Y := φ + (h ^ α) • ((fhbvmIntegralMatrix α k s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ γ)
  γ - (((fhbvmBasisMatrix α k s).transpose * fhbvmOmegaMatrix α k) ⊗ₖ
    (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ fun im : Fin k × Fin m ↦ f (fun r ↦ Y (im.1, r)) im.2

/-- Definitional formula for `fhbvmNonlinearResidual`. -/
theorem fhbvmNonlinearResidual_def (α h : ℝ) {k s m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (φ : Fin k × Fin m → ℝ) (γ : Fin s × Fin m → ℝ) : fhbvmNonlinearResidual α h f φ γ =
      let Y := φ + (h ^ α) • ((fhbvmIntegralMatrix α k s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ γ)
      γ - (((fhbvmBasisMatrix α k s).transpose * fhbvmOmegaMatrix α k) ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ
          fun im : Fin k × Fin m ↦ f (fun r ↦ Y (im.1, r)) im.2 := rfl

@[simp, grind =] theorem fhbvmNonlinearResidual_zero_fn (α h : ℝ) {k s m : ℕ}
    (φ : Fin k × Fin m → ℝ) (γ : Fin s × Fin m → ℝ) :
    fhbvmNonlinearResidual α h (0 : (Fin m → ℝ) → (Fin m → ℝ)) φ γ = γ := by
  simp [fhbvmNonlinearResidual_def, show (fun _ : Fin k × Fin m ↦ (0 : ℝ)) = 0 from rfl]

/-- Constant-Jacobian simplified Newton coefficient matrix `I - h ^ α (X_s^α ⊗ J₀)`. -/
def simplifiedNewtonMatrix (α h : ℝ) (k s m : ℕ) (J₀ : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin s × Fin m) (Fin s × Fin m) ℝ :=
  1 - (h ^ α) • Matrix.kroneckerMap (· * ·) (fhbvmXMatrix α k s) J₀

/-- Definitional formula for `simplifiedNewtonMatrix`. -/
theorem simplifiedNewtonMatrix_def (α h : ℝ) (k s m : ℕ) (J₀ : Matrix (Fin m) (Fin m) ℝ) :
    simplifiedNewtonMatrix α h k s m J₀ =
      1 - (h ^ α) • Matrix.kroneckerMap (· * ·) (fhbvmXMatrix α k s) J₀ := rfl

@[simp, grind =] theorem simplifiedNewtonMatrix_zero_right (α h : ℝ) (k s m : ℕ) :
    simplifiedNewtonMatrix α h k s m 0 = 1 := by simp [simplifiedNewtonMatrix_def]

/-- For `y ↦ J₀ *ᵥ y` and `φ = 0`, `fhbvmNonlinearResidual` equals `simplifiedNewtonMatrix *ᵥ γ`. -/
theorem fhbvmNonlinearResidual_linear (α h : ℝ) {k s m : ℕ} (J₀ : Matrix (Fin m) (Fin m) ℝ)
    (γ : Fin s × Fin m → ℝ) :
    fhbvmNonlinearResidual α h (fun y ↦ J₀ *ᵥ y) (0 : Fin k × Fin m → ℝ) γ =
      simplifiedNewtonMatrix α h k s m J₀ *ᵥ γ := by
  have hblock (Y : Fin k × Fin m → ℝ) :
      (fun im : Fin k × Fin m ↦ (J₀ *ᵥ fun r ↦ Y (im.1, r)) im.2) =
        ((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ J₀) *ᵥ Y := by
    ext ⟨i, r⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, Fintype.sum_prod_type]
    exact (Finset.sum_eq_single i (fun j _ h ↦ by simp [h.symm])
      (fun h ↦ absurd (Finset.mem_univ i) h)).trans (by simp) |>.symm
  rw [fhbvmNonlinearResidual_def, simplifiedNewtonMatrix_def]
  dsimp only
  rw [zero_add, hblock,
    show (((fhbvmBasisMatrix α k s)ᵀ * fhbvmOmegaMatrix α k) ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ ((((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ J₀) *ᵥ
        ((h ^ α) • ((fhbvmIntegralMatrix α k s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ γ)))) =
      (h ^ α) • ((fhbvmXMatrix α k s ⊗ₖ J₀) *ᵥ γ) by
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, ← fhbvmXMatrix_def],
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]

/-- One step `γ ↦ γ - (I - h ^ α (X_s^α ⊗ J₀))⁻¹ G(γ)` of the simplified Newton iteration. -/
def simplifiedNewtonStep (α h : ℝ) {k s m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (J₀ : Matrix (Fin m) (Fin m) ℝ) (φ : Fin k × Fin m → ℝ) (γ : Fin s × Fin m → ℝ) :
    Fin s × Fin m → ℝ :=
  γ - (simplifiedNewtonMatrix α h k s m J₀)⁻¹ *ᵥ fhbvmNonlinearResidual α h f φ γ

/-- Definitional formula for `simplifiedNewtonStep`. -/
theorem simplifiedNewtonStep_def (α h : ℝ) {k s m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (J₀ : Matrix (Fin m) (Fin m) ℝ) (φ : Fin k × Fin m → ℝ) (γ : Fin s × Fin m → ℝ) :
    simplifiedNewtonStep α h f J₀ φ γ =
      γ - (simplifiedNewtonMatrix α h k s m J₀)⁻¹ *ᵥ fhbvmNonlinearResidual α h f φ γ := rfl

/-- When `simplifiedNewtonMatrix` is nonsingular, the increment solves the linearized equation. -/
theorem simplifiedNewtonMatrix_mulVec_step_sub {α h : ℝ} {k s m : ℕ}
    (f : (Fin m → ℝ) → (Fin m → ℝ)) {J₀ : Matrix (Fin m) (Fin m) ℝ}
    (hS : IsUnit (simplifiedNewtonMatrix α h k s m J₀))
    (φ : Fin k × Fin m → ℝ) (γ : Fin s × Fin m → ℝ) :
    simplifiedNewtonMatrix α h k s m J₀ *ᵥ (simplifiedNewtonStep α h f J₀ φ γ - γ) =
      -fhbvmNonlinearResidual α h f φ γ := by
  have hdet := (simplifiedNewtonMatrix α h k s m J₀).isUnit_iff_isUnit_det.mp hS
  rw [simplifiedNewtonStep_def, sub_sub_cancel_left, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Fixed points of `simplifiedNewtonStep` coincide with zeros of `fhbvmNonlinearResidual`. -/
theorem simplifiedNewtonStep_eq_self_iff {α h : ℝ} {k s m : ℕ}
    (f : (Fin m → ℝ) → (Fin m → ℝ)) {J₀ : Matrix (Fin m) (Fin m) ℝ}
    (hS : IsUnit (simplifiedNewtonMatrix α h k s m J₀))
    (φ : Fin k × Fin m → ℝ) (γ : Fin s × Fin m → ℝ) :
    simplifiedNewtonStep α h f J₀ φ γ = γ ↔ fhbvmNonlinearResidual α h f φ γ = 0 := by
  refine ⟨fun hfix ↦ ?_, fun hz ↦ by simp [simplifiedNewtonStep_def, hz]⟩
  have h0 := simplifiedNewtonMatrix_mulVec_step_sub f hS φ γ
  rw [hfix, sub_self, Matrix.mulVec_zero, eq_comm, neg_eq_zero] at h0; exact h0

/-- Complex eigenspace decoupling of `simplifiedNewtonMatrix` along an eigenvector `v` of `J₀`. -/
theorem map_simplifiedNewtonMatrix_mulVec_kronecker_of_mulVec_eq_smul
    (α h : ℝ) (k s m : ℕ) {J₀ : Matrix (Fin m) (Fin m) ℝ} {v : Fin m → ℂ} {μ : ℂ}
    (hv : J₀.map Complex.ofReal *ᵥ v = μ • v) (Δγ : Fin s → ℂ) :
    (simplifiedNewtonMatrix α h k s m J₀).map Complex.ofReal *ᵥ
        (fun ij : Fin s × Fin m ↦ Δγ ij.1 * v ij.2) =
      fun ij : Fin s × Fin m ↦
        (((1 - (((h ^ α : ℝ) : ℂ) * μ) • (fhbvmXMatrix α k s).map Complex.ofReal) *ᵥ Δγ) ij.1) *
          v ij.2 := by
  have hmap : (simplifiedNewtonMatrix α h k s m J₀).map Complex.ofReal =
      1 - ((h ^ α : ℝ) : ℂ) •
        ((fhbvmXMatrix α k s).map Complex.ofReal ⊗ₖ J₀.map Complex.ofReal) := by
    ext ⟨i, r⟩ ⟨j, c⟩
    simp only [simplifiedNewtonMatrix_def, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_mul]
    split_ifs <;> simp
  rw [hmap, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.kronecker_mulVec_mul,
    hv]
  ext ⟨i, r⟩
  simp only [Pi.sub_apply, Pi.smul_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, smul_eq_mul]
  ring

/-- Solving the simplified Newton linear system along a nonzero eigenvector `v` of `J₀` reduces to
solving `(1 - (↑(h ^ α) * μ) • X_s^α) *ᵥ Δγ = η`. -/
theorem map_simplifiedNewtonMatrix_mulVec_eq_iff_of_mulVec_eq_smul
    (α h : ℝ) (k s m : ℕ) {J₀ : Matrix (Fin m) (Fin m) ℝ} {v : Fin m → ℂ} {μ : ℂ}
    (hv_ne : v ≠ 0) (hv : J₀.map Complex.ofReal *ᵥ v = μ • v) (Δγ η : Fin s → ℂ) :
    (simplifiedNewtonMatrix α h k s m J₀).map Complex.ofReal *ᵥ
          (fun ij : Fin s × Fin m ↦ Δγ ij.1 * v ij.2) =
        (fun ij : Fin s × Fin m ↦ η ij.1 * v ij.2) ↔
      (1 - (((h ^ α : ℝ) : ℂ) * μ) • (fhbvmXMatrix α k s).map Complex.ofReal) *ᵥ Δγ = η := by
  rw [map_simplifiedNewtonMatrix_mulVec_kronecker_of_mulVec_eq_smul α h k s m hv Δγ]
  obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hv_ne
  exact ⟨fun heq ↦ funext fun i ↦ mul_right_cancel₀ hr₀ (congrFun heq (i, r₀)),
    fun heq ↦ by rw [heq]⟩

end SimplifiedNewton

/-! ### 2. Blended Linear System, Stationary Iteration, and `A`- / `L`-Convergence -/

section BlendedLinearSystem

/-- Scalar blending weight `θ(q) = (1 - ξ * q)⁻¹` in `ℂ`. -/
def blendedTheta (ξ : ℝ) (q : ℂ) : ℂ := (1 - (ξ : ℂ) * q)⁻¹

/-- Definitional formula for `blendedTheta`. -/
theorem blendedTheta_def (ξ : ℝ) (q : ℂ) : blendedTheta ξ q = (1 - (ξ : ℂ) * q)⁻¹ := rfl

@[simp, grind =] theorem blendedTheta_zero_right (ξ : ℝ) : blendedTheta ξ 0 = 1 := by
  simp [blendedTheta_def]

@[simp, grind =] theorem blendedTheta_zero_left (q : ℂ) : blendedTheta 0 q = 1 := by
  simp [blendedTheta_def]

/-- Scalar matrix blending weight `θ(q) • I_s` on `Fin s`. -/
def blendedThetaMatrix (s : ℕ) (ξ : ℝ) (q : ℂ) : Matrix (Fin s) (Fin s) ℂ := blendedTheta ξ q • 1

/-- Definitional formula for `blendedThetaMatrix`. -/
theorem blendedThetaMatrix_def (s : ℕ) (ξ : ℝ) (q : ℂ) :
    blendedThetaMatrix s ξ q = blendedTheta ξ q • 1 := rfl

@[simp, grind =] theorem blendedThetaMatrix_zero_right (s : ℕ) (ξ : ℝ) :
    blendedThetaMatrix s ξ 0 = 1 := by simp [blendedThetaMatrix_def]

@[simp, grind =] theorem blendedThetaMatrix_zero_left (s : ℕ) (q : ℂ) :
    blendedThetaMatrix s 0 q = 1 := by simp [blendedThetaMatrix_def]

/-- For `0 < ξ` and `q.re < 0`, `1 - ξ * q ≠ 0`. -/
theorem one_sub_mul_ne_zero_of_re_lt_zero {ξ : ℝ} {q : ℂ} (hξ : 0 < ξ) (hq : q.re < 0) :
    1 - (ξ : ℂ) * q ≠ 0 := fun hz ↦ by
  have hre : (1 - (ξ : ℂ) * q).re = 0 := by rw [hz, Complex.zero_re]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hre
  nlinarith

/-- On the imaginary axis `q = i * x`, `1 - ξ * (i * x) ≠ 0` for every real `ξ`. -/
theorem one_sub_mul_I_ne_zero (ξ x : ℝ) : 1 - (ξ : ℂ) * (Complex.I * (x : ℂ)) ≠ 0 := fun hz ↦ by
  have hre : (1 - (ξ : ℂ) * (Complex.I * (x : ℂ))).re = 0 := by rw [hz, Complex.zero_re]
  simp at hre

/-- Blended linear system matrix `M(q) = ξ (X⁻¹ - q I) + θ(q) ((I - q X) - ξ (X⁻¹ - q I))`. -/
def blendedMatrix {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ) (ξ : ℝ) (q : ℂ) :
    Matrix (Fin s) (Fin s) ℂ :=
  (ξ : ℂ) • (X⁻¹ - q • 1) + blendedTheta ξ q • ((1 - q • X) - (ξ : ℂ) • (X⁻¹ - q • 1))

/-- Definitional formula for `blendedMatrix`. -/
theorem blendedMatrix_def {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ) (ξ : ℝ) (q : ℂ) :
    blendedMatrix X ξ q =
      (ξ : ℂ) • (X⁻¹ - q • 1) + blendedTheta ξ q • ((1 - q • X) - (ξ : ℂ) • (X⁻¹ - q • 1)) := rfl

@[simp, grind =] theorem blendedMatrix_zero_right {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ)
    (ξ : ℝ) : blendedMatrix X ξ 0 = 1 := by simp [blendedMatrix_def]

/-- Blended right-hand side `η(q) = ξ X⁻¹ η + θ(q) (η - ξ X⁻¹ η)`. -/
def blendedRHS {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ) (ξ : ℝ) (q : ℂ) (η : Fin s → ℂ) :
    Fin s → ℂ := (ξ : ℂ) • (X⁻¹ *ᵥ η) + blendedTheta ξ q • (η - (ξ : ℂ) • (X⁻¹ *ᵥ η))

/-- Definitional formula for `blendedRHS`. -/
theorem blendedRHS_def {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ) (ξ : ℝ) (q : ℂ) (η : Fin s → ℂ) :
    blendedRHS X ξ q η =
      (ξ : ℂ) • (X⁻¹ *ᵥ η) + blendedTheta ξ q • (η - (ξ : ℂ) • (X⁻¹ *ᵥ η)) := rfl

@[simp, grind =] theorem blendedRHS_zero_vec {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ) (ξ : ℝ)
    (q : ℂ) : blendedRHS X ξ q 0 = 0 := by simp [blendedRHS_def]

@[simp, grind =] theorem blendedRHS_zero_q {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ) (ξ : ℝ)
    (η : Fin s → ℂ) : blendedRHS X ξ 0 η = η := by simp [blendedRHS_def]

private def blendedWeightMatrix {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ) (ξ : ℝ) (q : ℂ) :
    Matrix (Fin s) (Fin s) ℂ := (ξ : ℂ) • X⁻¹ + blendedTheta ξ q • (1 - (ξ : ℂ) • X⁻¹)

private lemma blendedMatrix_eq_weight_mul {s : ℕ} {X : Matrix (Fin s) (Fin s) ℂ}
    (hX : IsUnit X) (ξ : ℝ) (q : ℂ) :
    blendedMatrix X ξ q = blendedWeightMatrix X ξ q * (1 - q • X) := by
  have hinv : X⁻¹ * (1 - q • X) = X⁻¹ - q • 1 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
      Matrix.nonsing_inv_mul X (X.isUnit_iff_isUnit_det.mp hX)]
  rw [blendedWeightMatrix, Matrix.add_mul, Matrix.smul_mul, hinv, Matrix.smul_mul, Matrix.sub_mul,
    Matrix.one_mul, Matrix.smul_mul, hinv, blendedMatrix_def]

private lemma blendedRHS_eq_weight_mulVec {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ) (ξ : ℝ) (q : ℂ)
    (η : Fin s → ℂ) : blendedRHS X ξ q η = blendedWeightMatrix X ξ q *ᵥ η := by
  rw [blendedWeightMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, blendedRHS_def]

private lemma smul_mul_blendedWeightMatrix {s : ℕ} {X : Matrix (Fin s) (Fin s) ℂ}
    (hX : IsUnit X) {ξ : ℝ} {q : ℂ} (hq : 1 - (ξ : ℂ) * q ≠ 0) :
    ((1 - (ξ : ℂ) * q) • X) * blendedWeightMatrix X ξ q = X - ((ξ : ℂ) ^ 2 * q) • 1 := by
  have hdet := X.isUnit_iff_isUnit_det.mp hX
  rw [blendedWeightMatrix, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.mul_nonsing_inv X hdet, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    blendedTheta_def, mul_inv_cancel₀ hq, one_smul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_smul, Matrix.mul_nonsing_inv X hdet]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]; ring

private lemma mulVec_cancel_left_of_isUnit {s : ℕ} {A : Matrix (Fin s) (Fin s) ℂ} (hA : IsUnit A)
    {u v : Fin s → ℂ} (h : A *ᵥ u = A *ᵥ v) : u = v := by
  have h' := congrArg (A⁻¹ *ᵥ ·) h
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA),
    Matrix.one_mulVec, Matrix.one_mulVec] at h'

/-- Equivalence of `ξ (X⁻¹ - q I) Δγ = ξ X⁻¹ η` with `(I - q X) Δγ = η`. -/
theorem scaledInvSystem_iff {s : ℕ} {X : Matrix (Fin s) (Fin s) ℂ} (hX : IsUnit X)
    {ξ : ℝ} (hξ : ξ ≠ 0) (q : ℂ) (Δγ η : Fin s → ℂ) :
    ((ξ : ℂ) • (X⁻¹ - q • 1)) *ᵥ Δγ = (ξ : ℂ) • (X⁻¹ *ᵥ η) ↔ (1 - q • X) *ᵥ Δγ = η := by
  have hdet := X.isUnit_iff_isUnit_det.mp hX
  have hξC : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
  have hinv : X⁻¹ - q • 1 = X⁻¹ * (1 - q • X) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.nonsing_inv_mul X hdet]
  rw [hinv, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  refine ⟨fun h ↦ mulVec_cancel_left_of_isUnit ((Matrix.isUnit_iff_isUnit_det X⁻¹).mpr
    (by rw [Matrix.det_nonsing_inv]; exact hdet.ringInverse))
    (funext fun i ↦ mul_left_cancel₀ hξC (congrFun h i)), fun h ↦ by rw [h]⟩

/-- Every solution of `(1 - q • X) *ᵥ Δγ = η` solves `blendedMatrix X ξ q *ᵥ Δγ =
blendedRHS X ξ q η` whenever `X` is nonsingular. -/
theorem blendedMatrix_mulVec_eq_blendedRHS_of_eq {s : ℕ} {X : Matrix (Fin s) (Fin s) ℂ}
    (hX : IsUnit X) (ξ : ℝ) (q : ℂ) {Δγ η : Fin s → ℂ} (h : (1 - q • X) *ᵥ Δγ = η) :
    blendedMatrix X ξ q *ᵥ Δγ = blendedRHS X ξ q η := by
  rw [blendedMatrix_eq_weight_mul hX, ← Matrix.mulVec_mulVec, h, blendedRHS_eq_weight_mulVec]

/-- Exact equivalence of `M(q) Δγ = η(q)` with `(I - q X) Δγ = η`. -/
theorem blendedMatrix_mulVec_eq_blendedRHS_iff {s : ℕ} {X : Matrix (Fin s) (Fin s) ℂ}
    (hX : IsUnit X) {ξ : ℝ} {q : ℂ} (hq : 1 - (ξ : ℂ) * q ≠ 0)
    (hW : IsUnit (X - ((ξ : ℂ) ^ 2 * q) • 1)) (Δγ η : Fin s → ℂ) :
    blendedMatrix X ξ q *ᵥ Δγ = blendedRHS X ξ q η ↔ (1 - q • X) *ᵥ Δγ = η := by
  refine ⟨fun h ↦ mulVec_cancel_left_of_isUnit hW ?_,
    blendedMatrix_mulVec_eq_blendedRHS_of_eq hX ξ q⟩
  rw [blendedMatrix_eq_weight_mul hX, ← Matrix.mulVec_mulVec, blendedRHS_eq_weight_mulVec] at h
  rw [← smul_mul_blendedWeightMatrix hX hq, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_mulVec]

/-- On `q.re < 0` with `ξ > 0`, if every eigenvalue of `X` has nonnegative real part, the blended
linear system is unconditionally equivalent to `(I - q X) Δγ = η`. -/
theorem blendedMatrix_mulVec_eq_blendedRHS_iff_of_re_lt_zero {s : ℕ}
    {X : Matrix (Fin s) (Fin s) ℂ} (hX : IsUnit X)
    (hspec : ∀ lam ∈ spectrum ℂ X, 0 ≤ lam.re) {ξ : ℝ} (hξ : 0 < ξ) {q : ℂ} (hq : q.re < 0)
    (Δγ η : Fin s → ℂ) :
    blendedMatrix X ξ q *ᵥ Δγ = blendedRHS X ξ q η ↔ (1 - q • X) *ᵥ Δγ = η := by
  refine blendedMatrix_mulVec_eq_blendedRHS_iff hX (one_sub_mul_ne_zero_of_re_lt_zero hξ hq) ?_
    Δγ η
  have hnotMem : (ξ : ℂ) ^ 2 * q ∉ spectrum ℂ X := fun hmem ↦ by
    have hre := hspec _ hmem
    simp only [sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.mul_im, add_zero, zero_mul] at hre
    nlinarith [mul_pos hξ hξ]
  rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at hnotMem
  rw [show X - ((ξ : ℂ) ^ 2 * q) • 1 = -(((ξ : ℂ) ^ 2 * q) • 1 - X) by abel]
  exact hnotMem.neg

/-- Scalar splitting preconditioner `N(q) = (1 - ξ * q) • I_s`. -/
def blendedSplitN (s : ℕ) (ξ : ℝ) (q : ℂ) : Matrix (Fin s) (Fin s) ℂ := (1 - (ξ : ℂ) * q) • 1

/-- Definitional formula for `blendedSplitN`. -/
theorem blendedSplitN_def (s : ℕ) (ξ : ℝ) (q : ℂ) :
    blendedSplitN s ξ q = (1 - (ξ : ℂ) * q) • 1 := rfl

/-- Nonsingularity of `blendedSplitN s ξ q` when `1 - ξ * q ≠ 0`. -/
theorem isUnit_blendedSplitN (s : ℕ) {ξ : ℝ} {q : ℂ} (hq : 1 - (ξ : ℂ) * q ≠ 0) :
    IsUnit (blendedSplitN s ξ q) :=
  isUnit_iff_exists_inv.mpr ⟨blendedThetaMatrix s ξ q, by
    rw [blendedSplitN_def, blendedThetaMatrix_def, blendedTheta_def, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hq, one_smul, Matrix.one_mul]⟩

/-- When `1 - ξ * q ≠ 0`, `(blendedSplitN s ξ q)⁻¹ = blendedThetaMatrix s ξ q`. -/
theorem inv_blendedSplitN (s : ℕ) {ξ : ℝ} {q : ℂ} (hq : 1 - (ξ : ℂ) * q ≠ 0) :
    (blendedSplitN s ξ q)⁻¹ = blendedThetaMatrix s ξ q :=
  Matrix.inv_eq_right_inv (by
    rw [blendedSplitN_def, blendedThetaMatrix_def, blendedTheta_def, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hq, one_smul, Matrix.one_mul])

/-- Iteration matrix `I_s - θ(q) M(q)` of the stationary blended linear iteration. -/
def blendedIterMatrix {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ) (ξ : ℝ) (q : ℂ) :
    Matrix (Fin s) (Fin s) ℂ := 1 - blendedThetaMatrix s ξ q * blendedMatrix X ξ q

/-- Definitional formula for `blendedIterMatrix`. -/
theorem blendedIterMatrix_def {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ) (ξ : ℝ) (q : ℂ) :
    blendedIterMatrix X ξ q = 1 - blendedThetaMatrix s ξ q * blendedMatrix X ξ q := rfl

/-- One step `Δγ ↦ (I_s - θ(q) M(q)) Δγ + θ(q) η(q)` of the stationary blended linear iteration. -/
def blendedLinearStep {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ) (ξ : ℝ) (q : ℂ)
    (η Δγ : Fin s → ℂ) : Fin s → ℂ :=
  blendedIterMatrix X ξ q *ᵥ Δγ + blendedThetaMatrix s ξ q *ᵥ blendedRHS X ξ q η

/-- Definitional formula for `blendedLinearStep`. -/
theorem blendedLinearStep_def {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ) (ξ : ℝ) (q : ℂ)
    (η Δγ : Fin s → ℂ) :
    blendedLinearStep X ξ q η Δγ =
      blendedIterMatrix X ξ q *ᵥ Δγ + blendedThetaMatrix s ξ q *ᵥ blendedRHS X ξ q η := rfl

/-- Nonsingular matrix splitting `(blendedSplitN s ξ q, blendedSplitN s ξ q - blendedMatrix X ξ q)`.
-/
theorem isMatrixSplitting_blended {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ) {ξ : ℝ} {q : ℂ}
    (hq : 1 - (ξ : ℂ) * q ≠ 0) :
    Matrix.IsMatrixSplitting (blendedMatrix X ξ q) (blendedSplitN s ξ q)
      (blendedSplitN s ξ q - blendedMatrix X ξ q) :=
  (Matrix.isMatrixSplitting_iff (A := blendedMatrix X ξ q) (M := blendedSplitN s ξ q)
    (N := blendedSplitN s ξ q - blendedMatrix X ξ q)).mpr
      ⟨isUnit_blendedSplitN s hq, (sub_sub_cancel _ _).symm⟩

/-- `Matrix.splittingIterMatrix` of the blended splitting equals `blendedIterMatrix X ξ q`. -/
theorem splittingIterMatrix_blended {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ) {ξ : ℝ} {q : ℂ}
    (hq : 1 - (ξ : ℂ) * q ≠ 0) :
    Matrix.splittingIterMatrix (blendedSplitN s ξ q)
        (blendedSplitN s ξ q - blendedMatrix X ξ q) = blendedIterMatrix X ξ q := by
  have hdet := (blendedSplitN s ξ q).isUnit_iff_isUnit_det.mp (isUnit_blendedSplitN s hq)
  rw [Matrix.splittingIterMatrix_def, Matrix.mul_sub,
    Matrix.nonsing_inv_mul (blendedSplitN s ξ q) hdet, inv_blendedSplitN s hq,
    blendedIterMatrix_def]

/-- `Matrix.splittingStep` of the blended splitting coincides with `blendedLinearStep X ξ q η`. -/
theorem splittingStep_blended {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ) {ξ : ℝ} {q : ℂ}
    (hq : 1 - (ξ : ℂ) * q ≠ 0) (η Δγ : Fin s → ℂ) :
    Matrix.splittingStep (blendedSplitN s ξ q) (blendedSplitN s ξ q - blendedMatrix X ξ q)
        (blendedRHS X ξ q η) Δγ = blendedLinearStep X ξ q η Δγ := by
  rw [Matrix.splittingStep_eq_splittingIterMatrix_mulVec_add, splittingIterMatrix_blended X hq,
    inv_blendedSplitN s hq, blendedLinearStep_def]

/-- Algebraic factorization: `blendedIterMatrix X ξ q =
(q / (1 - ξ * q) ^ 2) • (X⁻¹ * (X - ξ • 1) ^ 2)`. -/
theorem blendedIterMatrix_eq_smul {s : ℕ} {X : Matrix (Fin s) (Fin s) ℂ} (hX : IsUnit X)
    {ξ : ℝ} {q : ℂ} (hq : 1 - (ξ : ℂ) * q ≠ 0) :
    blendedIterMatrix X ξ q = (q / (1 - (ξ : ℂ) * q) ^ 2) • (X⁻¹ * (X - (ξ : ℂ) • 1) ^ 2) := by
  have hdet := X.isUnit_iff_isUnit_det.mp hX
  have hquad : X⁻¹ * (X - (ξ : ℂ) • 1) ^ 2 = X - (2 * (ξ : ℂ)) • 1 + ((ξ : ℂ) ^ 2) • X⁻¹ := by
    have hsq_exp : (X - (ξ : ℂ) • 1) ^ 2 = X * X - (2 * (ξ : ℂ)) • X + ((ξ : ℂ) ^ 2) • 1 := by
      simp only [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hsq_exp, Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc X⁻¹ X X,
      Matrix.nonsing_inv_mul X hdet, Matrix.one_mul, Matrix.mul_smul,
      Matrix.nonsing_inv_mul X hdet, Matrix.mul_smul, Matrix.mul_one]
  rw [hquad, blendedIterMatrix_def, blendedThetaMatrix_def, blendedMatrix_def, blendedTheta_def,
    Matrix.smul_mul, Matrix.one_mul]
  set c : ℂ := 1 - (ξ : ℂ) * q
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hq
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hc_def : c = 1 - (ξ : ℂ) * q := rfl
  field_simp [hq, hc2]; rw [hc_def]; split_ifs <;> ring

/-- At $q = 0$, the product $\theta(0) M(0)$ equals the identity matrix. -/
theorem blendedThetaMatrix_zero_mul_blendedMatrix {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ)
    (ξ : ℝ) : blendedThetaMatrix s ξ 0 * blendedMatrix X ξ 0 = 1 := by simp

@[simp, grind =]
theorem blendedIterMatrix_zero_right {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ) (ξ : ℝ) :
    blendedIterMatrix X ξ 0 = 0 := by simp [blendedIterMatrix_def]

private lemma tendsto_div_one_sub_mul_sq_cobounded {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun q : ℂ ↦ q / (1 - (ξ : ℂ) * q) ^ 2) (Bornology.cobounded ℂ) (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm_inv : Tendsto (fun q : ℂ ↦ (4 / ξ ^ 2) * ‖q‖⁻¹) (Bornology.cobounded ℂ) (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop).const_mul (4 / ξ ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm_inv
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_cobounded_le_norm (2 / ξ)] with q hq
  have hq_pos : 0 < ‖q‖ := lt_of_lt_of_le (div_pos two_pos hξ) hq
  have hξq : 2 ≤ ξ * ‖q‖ := by rwa [div_le_iff₀ hξ, mul_comm] at hq
  have hlow : (ξ / 2) * ‖q‖ ≤ ‖1 - (ξ : ℂ) * q‖ := by
    have htri := norm_sub_norm_le ((ξ : ℂ) * q) 1
    rw [norm_sub_rev, norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hξ.le] at htri
    linarith
  have hlow_pos : 0 < (ξ / 2) * ‖q‖ := mul_pos (half_pos hξ) hq_pos
  rw [norm_div, norm_pow]
  calc ‖q‖ / ‖1 - (ξ : ℂ) * q‖ ^ 2
      ≤ ‖q‖ / ((ξ / 2) * ‖q‖) ^ 2 :=
        div_le_div_of_nonneg_left hq_pos.le (pow_pos hlow_pos 2)
          (pow_le_pow_left₀ hlow_pos.le hlow 2)
    _ = (4 / ξ ^ 2) * ‖q‖⁻¹ := by field_simp [hξ.ne', hq_pos.ne']; ring

/-- For nonsingular `X` and `0 < ξ`, `blendedIterMatrix X ξ q → 0` along `cobounded ℂ`. -/
theorem tendsto_blendedIterMatrix_cobounded_zero {s : ℕ} {X : Matrix (Fin s) (Fin s) ℂ}
    (hX : IsUnit X) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (blendedIterMatrix X ξ) (Bornology.cobounded ℂ) (nhds 0) := by
  let B : Matrix (Fin s) (Fin s) ℂ := X⁻¹ * (X - (ξ : ℂ) • 1) ^ 2
  have hsmul : Tendsto (fun q : ℂ ↦ (q / (1 - (ξ : ℂ) * q) ^ 2) • B)
      (Bornology.cobounded ℂ) (nhds 0) := by
    simpa using (tendsto_div_one_sub_mul_sq_cobounded hξ).smul_const B
  refine hsmul.congr' ?_
  filter_upwards [eventually_cobounded_le_norm (2 / ξ)] with q hq
  have hne : 1 - (ξ : ℂ) * q ≠ 0 := fun hz ↦ by
    have h1 : ‖(ξ : ℂ) * q‖ = 1 := by rw [show (ξ : ℂ) * q = 1 by linear_combination -hz, norm_one]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hξ.le] at h1
    have h2 : 2 ≤ ξ * ‖q‖ := by rwa [div_le_iff₀ hξ, mul_comm] at hq
    linarith
  exact (blendedIterMatrix_eq_smul hX hne).symm

/-- Asymptotic exactness of `θ(q) M(q) → I_s` along `cobounded ℂ`. -/
theorem tendsto_blendedThetaMatrix_mul_blendedMatrix_cobounded {s : ℕ}
    {X : Matrix (Fin s) (Fin s) ℂ} (hX : IsUnit X) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun q ↦ blendedThetaMatrix s ξ q * blendedMatrix X ξ q)
      (Bornology.cobounded ℂ) (nhds 1) := by
  have hsub : (fun q ↦ blendedThetaMatrix s ξ q * blendedMatrix X ξ q) =
      fun q ↦ (1 : Matrix (Fin s) (Fin s) ℂ) - blendedIterMatrix X ξ q := by
    ext q i j; simp [blendedIterMatrix_def]
  rw [hsub]
  simpa using tendsto_const_nhds.sub (tendsto_blendedIterMatrix_cobounded_zero hX hξ)

/-- Real-valued spectral radius `ρ(q) = (spectralRadius ℂ (I_s - θ(q) M(q))).toReal`. -/
def blendedRho {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ) (ξ : ℝ) (q : ℂ) : ℝ :=
  (spectralRadius ℂ (blendedIterMatrix X ξ q)).toReal

/-- Definitional formula for `blendedRho`. -/
theorem blendedRho_def {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ) (ξ : ℝ) (q : ℂ) :
    blendedRho X ξ q = (spectralRadius ℂ (blendedIterMatrix X ξ q)).toReal := rfl

/-- Nonnegativity of `blendedRho X ξ q`. -/
theorem blendedRho_nonneg {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ) (ξ : ℝ) (q : ℂ) :
    0 ≤ blendedRho X ξ q := ENNReal.toReal_nonneg

@[simp, grind =]
theorem blendedRho_zero_right {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ) (ξ : ℝ) :
    blendedRho X ξ 0 = 0 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [blendedRho_def, spectrum.SpectralRadius.of_subsingleton]
  · have : NeZero s := ⟨hs⟩; simp [blendedRho_def]

private lemma spectralRadius_matrix_lt_top {s : ℕ} (A : Matrix (Fin s) (Fin s) ℂ) :
    spectralRadius ℂ A < ⊤ := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [spectrum.SpectralRadius.of_subsingleton]
  · have : Nonempty (Fin s) := ⟨⟨0, Nat.pos_of_ne_zero hs⟩⟩
    have hdeg : A.charpoly.degree ≠ 0 := by
      rw [degree_eq_natDegree (Matrix.charpoly_monic A).ne_zero, Matrix.charpoly_natDegree_eq_dim,
        Fintype.card_fin]
      exact Nat.cast_ne_zero.mpr hs
    obtain ⟨μ₁, hμ₁⟩ := (IsAlgClosed.splits A.charpoly).exists_eval_eq_zero hdeg
    obtain ⟨μ₀, _, hμ₀_eq⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty
      ⟨μ₁, Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hμ₁⟩
    exact hμ₀_eq ▸ ENNReal.coe_lt_top

/-- Unconditional round-trip `ENNReal.ofReal (blendedRho X ξ q) =
spectralRadius ℂ (blendedIterMatrix X ξ q)`. -/
@[simp, grind =]
theorem ofReal_blendedRho {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ) (ξ : ℝ) (q : ℂ) :
    ENNReal.ofReal (blendedRho X ξ q) = spectralRadius ℂ (blendedIterMatrix X ξ q) :=
  ENNReal.ofReal_toReal (spectralRadius_matrix_lt_top _).ne

/-- Unconditional equivalence `blendedRho X ξ q < 1 ↔
spectralRadius ℂ (blendedIterMatrix X ξ q) < 1`. -/
@[simp, grind =]
theorem blendedRho_lt_one_iff {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ) (ξ : ℝ) (q : ℂ) :
    blendedRho X ξ q < 1 ↔ spectralRadius ℂ (blendedIterMatrix X ξ q) < 1 := by
  rw [← ofReal_blendedRho, ← ENNReal.ofReal_one]
  exact ⟨(ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr,
    (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp⟩

private lemma isUnit_blendedMatrix_of_sr_lt_one {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ)
    (ξ : ℝ) (q : ℂ) (hsr : spectralRadius ℂ (blendedIterMatrix X ξ q) < 1) :
    IsUnit (blendedMatrix X ξ q) := by
  have h1_notMem : (1 : ℂ) ∉ spectrum ℂ (blendedIterMatrix X ξ q) := fun hmem ↦ by
    have hle : (‖(1 : ℂ)‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (blendedIterMatrix X ξ q) := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂
        (f := fun k (_ : k ∈ spectrum ℂ (blendedIterMatrix X ξ q)) ↦ (‖k‖₊ : ℝ≥0∞)) 1 hmem
    simp only [nnNorm_one, ENNReal.coe_one] at hle; exact not_le_of_gt hsr hle
  rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one, one_smul] at h1_notMem
  have hTM : IsUnit (blendedThetaMatrix s ξ q * blendedMatrix X ξ q) := by
    simpa [blendedIterMatrix_def, sub_sub_cancel] using h1_notMem
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at hTM
  exact (blendedMatrix X ξ q).isUnit_iff_isUnit_det.mpr (isUnit_of_mul_isUnit_right hTM)

/-- Whenever `X` is nonsingular, `1 - ξ * q ≠ 0`, and `blendedRho X ξ q < 1`, the blended system
`M(q) Δγ = η(q)` is equivalent to `(I - q X) Δγ = η`. -/
theorem blendedMatrix_mulVec_eq_blendedRHS_iff_of_blendedRho_lt_one {s : ℕ}
    {X : Matrix (Fin s) (Fin s) ℂ} (hX : IsUnit X) {ξ : ℝ} {q : ℂ}
    (hq : 1 - (ξ : ℂ) * q ≠ 0) (hrho : blendedRho X ξ q < 1) (Δγ η : Fin s → ℂ) :
    blendedMatrix X ξ q *ᵥ Δγ = blendedRHS X ξ q η ↔ (1 - q • X) *ᵥ Δγ = η := by
  have hM := isUnit_blendedMatrix_of_sr_lt_one X ξ q ((blendedRho_lt_one_iff X ξ q).mp hrho)
  have hW_unit : IsUnit (blendedWeightMatrix X ξ q) := by
    rw [blendedMatrix_eq_weight_mul hX, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at hM
    exact (blendedWeightMatrix X ξ q).isUnit_iff_isUnit_det.mpr (isUnit_of_mul_isUnit_left hM)
  have hXsub : IsUnit (X - ((ξ : ℂ) ^ 2 * q) • 1) := by
    rw [← smul_mul_blendedWeightMatrix hX hq,
      show (1 - (ξ : ℂ) * q) • X = blendedSplitN s ξ q * X by
        rw [blendedSplitN_def, Matrix.smul_mul, Matrix.one_mul]]
    exact ((isUnit_blendedSplitN s hq).mul hX).mul hW_unit
  exact blendedMatrix_mulVec_eq_blendedRHS_iff hX hq hXsub Δγ η

/-- Global convergence equivalence for the stationary blended linear iteration. -/
theorem forall_tendsto_blendedLinearStep_iterate_iff_blendedRho_lt_one {s : ℕ}
    {X : Matrix (Fin s) (Fin s) ℂ} (hX : IsUnit X) {ξ : ℝ} {q : ℂ}
    (hq : 1 - (ξ : ℂ) * q ≠ 0) (hIqX : IsUnit (1 - q • X)) :
    (∀ η Δγ₀ : Fin s → ℂ,
        Tendsto (fun i : ℕ ↦ (blendedLinearStep X ξ q η)^[i] Δγ₀) atTop
          (nhds ((1 - q • X)⁻¹ *ᵥ η))) ↔
      blendedRho X ξ q < 1 := by
  rw [blendedRho_lt_one_iff]
  refine ⟨fun hconv ↦ ?_, fun hsr η Δγ₀ ↦ ?_⟩
  · rw [← Matrix.forall_tendsto_pow_mulVec_atTop_nhds_zero_iff_spectralRadius_lt_one]
    intro v
    have hiter : ∀ i : ℕ, (blendedLinearStep X ξ q 0)^[i] v = (blendedIterMatrix X ξ q) ^ i *ᵥ v :=
      fun i ↦ by
        induction i with
        | zero => simp
        | succ i ih =>
          rw [Function.iterate_succ_apply', blendedLinearStep_def, blendedRHS_zero_vec,
            Matrix.mulVec_zero, add_zero, ih, Matrix.mulVec_mulVec, pow_succ']
    simpa [hiter] using hconv 0 v
  · have hrho : blendedRho X ξ q < 1 := (blendedRho_lt_one_iff X ξ q).mpr hsr
    have hM := isUnit_blendedMatrix_of_sr_lt_one X ξ q hsr
    have hlim := (Matrix.forall_tendsto_splittingStep_iterate_iff_spectralRadius_lt_one
      (isMatrixSplitting_blended X hq) hM).mpr (by rwa [splittingIterMatrix_blended X hq])
      (blendedRHS X ξ q η) Δγ₀
    have hstep_eq : blendedLinearStep X ξ q η =
        Matrix.splittingStep (blendedSplitN s ξ q) (blendedSplitN s ξ q - blendedMatrix X ξ q)
          (blendedRHS X ξ q η) := (funext (splittingStep_blended X hq η)).symm
    have hsol : (blendedMatrix X ξ q)⁻¹ *ᵥ blendedRHS X ξ q η = (1 - q • X)⁻¹ *ᵥ η := by
      have hdetIqX := (1 - q • X).isUnit_iff_isUnit_det.mp hIqX
      have hdetM := (blendedMatrix X ξ q).isUnit_iff_isUnit_det.mp hM
      have hM_sol : blendedMatrix X ξ q *ᵥ ((1 - q • X)⁻¹ *ᵥ η) = blendedRHS X ξ q η :=
        (blendedMatrix_mulVec_eq_blendedRHS_iff_of_blendedRho_lt_one hX hq hrho _ η).mpr
          (by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetIqX, Matrix.one_mulVec])
      exact mulVec_cancel_left_of_isUnit hM
        (by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetM, Matrix.one_mulVec, hM_sol])
    rwa [hstep_eq, ← hsol]

/-- `A`-convergence of the blended iteration on the open left half-plane `q.re < 0`. -/
def IsAConvergentBlended {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ) (ξ : ℝ) : Prop :=
  ∀ q : ℂ, q.re < 0 → blendedRho X ξ q < 1

/-- Definitional characterization of `IsAConvergentBlended`. -/
theorem isAConvergentBlended_def {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ) (ξ : ℝ) :
    IsAConvergentBlended X ξ ↔ ∀ q : ℂ, q.re < 0 → blendedRho X ξ q < 1 := Iff.rfl

@[simp, grind =]
theorem isAConvergentBlended_iff {s : ℕ} {X : Matrix (Fin s) (Fin s) ℂ} {ξ : ℝ} :
    IsAConvergentBlended X ξ ↔ ∀ q : ℂ, q.re < 0 → blendedRho X ξ q < 1 := Iff.rfl

/-- `L`-convergence of the blended iteration: `A`-convergence and `ρ(q) → 0` at `∞`. -/
def IsLConvergentBlended {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ) (ξ : ℝ) : Prop :=
  IsAConvergentBlended X ξ ∧ Tendsto (blendedRho X ξ) (Bornology.cobounded ℂ) (nhds 0)

/-- Definitional characterization of `IsLConvergentBlended`. -/
theorem isLConvergentBlended_def {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ) (ξ : ℝ) :
    IsLConvergentBlended X ξ ↔ IsAConvergentBlended X ξ ∧
      Tendsto (blendedRho X ξ) (Bornology.cobounded ℂ) (nhds 0) := Iff.rfl

@[simp, grind =]
theorem isLConvergentBlended_iff {s : ℕ} {X : Matrix (Fin s) (Fin s) ℂ} {ξ : ℝ} :
    IsLConvergentBlended X ξ ↔ IsAConvergentBlended X ξ ∧
      Tendsto (blendedRho X ξ) (Bornology.cobounded ℂ) (nhds 0) := Iff.rfl

/-- For nonsingular `X` and `0 < ξ`, `blendedRho X ξ q → 0` along `Bornology.cobounded ℂ`. -/
theorem tendsto_blendedRho_cobounded_zero {s : ℕ} {X : Matrix (Fin s) (Fin s) ℂ}
    (hX : IsUnit X) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (blendedRho X ξ) (Bornology.cobounded ℂ) (nhds 0) := by
  have hle : ∀ A : Matrix (Fin s) (Fin s) ℂ, (spectralRadius ℂ A).toReal ≤ ‖A‖ := fun A ↦ by
    rcases eq_or_ne s 0 with rfl | hs
    · simp [spectrum.SpectralRadius.of_subsingleton]
    · have : Nonempty (Fin s) := ⟨⟨0, Nat.pos_of_ne_zero hs⟩⟩
      exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg A)
        ((spectralRadius_le_nnNorm A).trans_eq (ENNReal.ofReal_coe_nnreal).symm)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_blendedIterMatrix_cobounded_zero hX hξ))
    (fun q ↦ blendedRho_nonneg X ξ q) fun q ↦ hle (blendedIterMatrix X ξ q)

/-- For nonsingular `X` and `0 < ξ`, `IsLConvergentBlended X ξ ↔ IsAConvergentBlended X ξ`. -/
theorem isLConvergentBlended_iff_isAConvergentBlended {s : ℕ} {X : Matrix (Fin s) (Fin s) ℂ}
    (hX : IsUnit X) {ξ : ℝ} (hξ : 0 < ξ) :
    IsLConvergentBlended X ξ ↔ IsAConvergentBlended X ξ :=
  ⟨And.left, fun hA ↦ ⟨hA, tendsto_blendedRho_cobounded_zero hX hξ⟩⟩

end BlendedLinearSystem

/-! ### 3. Spectrum of `blendedIterMatrix`, Amplification Factor, and Optimal `ξ` -/

section SpectralAmplification

private lemma isUnit_of_conj_unitary {s : ℕ} {U X : Matrix (Fin s) (Fin s) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin s) ℂ) (hX : IsUnit X) : IsUnit (star U * X * U) :=
  ((((Matrix.isUnit_iff_isUnit_det (star U)).mpr
    (Matrix.det_ne_zero_of_right_inverse (Unitary.star_mul_self_of_mem hU)).isUnit).mul hX).mul
    ((Matrix.isUnit_iff_isUnit_det U).mpr
      (Matrix.det_ne_zero_of_left_inverse (Unitary.star_mul_self_of_mem hU)).isUnit))

private lemma spectrum_conj_unitary {s : ℕ} {U X : Matrix (Fin s) (Fin s) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin s) ℂ) : spectrum ℂ (star U * X * U) = spectrum ℂ X := by
  ext lam; simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def]
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.mul_star_self_of_mem hU, Matrix.one_mul]

private lemma inv_conj_unitary {s : ℕ} {U X : Matrix (Fin s) (Fin s) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin s) ℂ) (hX : IsUnit X) :
    (star U * X * U)⁻¹ = star U * X⁻¹ * U := by
  refine Matrix.inv_eq_right_inv ?_; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U (star U), Unitary.mul_star_self_of_mem hU, Matrix.one_mul,
    ← Matrix.mul_assoc X X⁻¹, Matrix.mul_nonsing_inv X (X.isUnit_iff_isUnit_det.mp hX),
    Matrix.one_mul, Unitary.star_mul_self_of_mem hU]

private lemma spectrum_isUpperTriangular {s : ℕ} {T : Matrix (Fin s) (Fin s) ℂ}
    (hT : T.IsUpperTriangular) : spectrum ℂ T = Set.range (fun i : Fin s ↦ T i i) := by
  ext lam; rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    Matrix.charpoly_of_isUpperTriangular T hT, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩

/-- **Theorem 4, Part 1**: for nonsingular `X : Matrix (Fin s) (Fin s) ℂ` and
`1 - q * ξ ≠ 0`, `spectrum ℂ (blendedIterMatrix X ξ q)` equals
`{q * (lam - ξ) ^ 2 / (lam * (1 - q * ξ) ^ 2) | lam ∈ spectrum ℂ X}`. -/
theorem spectrum_blendedIterMatrix {s : ℕ} {X : Matrix (Fin s) (Fin s) ℂ} (hX : IsUnit X)
    (ξ : ℝ) {q : ℂ} (hq : 1 - q * (ξ : ℂ) ≠ 0) :
    spectrum ℂ (blendedIterMatrix X ξ q) =
      (fun lam : ℂ ↦ q * (lam - (ξ : ℂ)) ^ 2 / (lam * (1 - q * (ξ : ℂ)) ^ 2)) ''
        spectrum ℂ X := by
  have hq' : 1 - (ξ : ℂ) * q ≠ 0 := by rwa [mul_comm]
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular X
  let T : Matrix (Fin s) (Fin s) ℂ := star U * X * U
  have hT_unit : IsUnit T := isUnit_of_conj_unitary hU hX
  let _ : Invertible T := hT_unit.invertible
  have hT_inv : T⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hT
  have hT_sub : (T - (ξ : ℂ) • 1).IsUpperTriangular := by
    rw [show (ξ : ℂ) • (1 : Matrix (Fin s) (Fin s) ℂ) = Matrix.diagonal (fun _ ↦ (ξ : ℂ)) by
      ext i j; by_cases hij : i = j <;> simp [hij]]
    exact hT.sub (Matrix.blockTriangular_diagonal _)
  have hT_sq : ((T - (ξ : ℂ) • 1) ^ 2).IsUpperTriangular := hT_sub.pow 2
  have hB_tri : (blendedIterMatrix T ξ q).IsUpperTriangular := by
    rw [blendedIterMatrix_eq_smul hT_unit hq']
    intro i j hji; simp only [Matrix.smul_apply, smul_eq_mul, (hT_inv.mul hT_sq) hji, mul_zero]
  have hconj : star U * blendedIterMatrix X ξ q * U = blendedIterMatrix T ξ q := by
    rw [blendedIterMatrix_eq_smul hX hq', blendedIterMatrix_eq_smul hT_unit hq',
      Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    have hsub : T - (ξ : ℂ) • 1 = star U * (X - (ξ : ℂ) • 1) * U := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Unitary.star_mul_self_of_mem hU]
    have hsq : (T - (ξ : ℂ) • 1) ^ 2 = star U * (X - (ξ : ℂ) • 1) ^ 2 * U := by
      rw [hsub, sq, sq]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U (star U), Unitary.mul_star_self_of_mem hU, Matrix.one_mul]
    rw [inv_conj_unitary hU hX, hsq]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U (star U), Unitary.mul_star_self_of_mem hU, Matrix.one_mul]
  have hdiag : ∀ i : Fin s, (blendedIterMatrix T ξ q) i i =
      q * (T i i - (ξ : ℂ)) ^ 2 / (T i i * (1 - q * (ξ : ℂ)) ^ 2) := fun i ↦ by
    have hmul2 : T⁻¹ i i * T i i = 1 := Matrix.inv_apply_diag_mul_of_isUpperTriangular hT i
    have hT_ne : T i i ≠ 0 := fun h0 ↦ by
      change (star U * X * U)⁻¹ i i * (star U * X * U) i i = 1 at hmul2
      change (star U * X * U) i i = 0 at h0; rw [h0, mul_zero] at hmul2; exact zero_ne_one hmul2
    rw [blendedIterMatrix_eq_smul hT_unit hq']
    simp only [Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply_diag_of_isUpperTriangular hT_inv hT_sq i, eq_inv_of_mul_eq_one_left hmul2,
      Matrix.pow_apply_diag_of_isUpperTriangular hT_sub 2 i, Matrix.sub_apply, Matrix.one_apply_eq]
    change (q / (1 - (ξ : ℂ) * q) ^ 2) * ((T i i)⁻¹ * (T i i - (ξ : ℂ) * 1) ^ 2) = _
    rw [mul_one, show (1 - (ξ : ℂ) * q) ^ 2 = (1 - q * (ξ : ℂ)) ^ 2 by ring]; field_simp [hq, hT_ne]
  rw [← spectrum_conj_unitary hU (X := blendedIterMatrix X ξ q), hconj,
    spectrum_isUpperTriangular hB_tri, ← spectrum_conj_unitary hU (X := X),
    spectrum_isUpperTriangular hT]
  ext μ; simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, by simpa [hdiag i] using hi⟩,
    fun ⟨i, hi⟩ ↦ ⟨i, by simpa [hdiag i] using hi⟩⟩

/-- The maximum amplification factor `ρ^* = sup_{x > 0} ρ(i x)` on the positive imaginary axis. -/
def maxAmplificationFactor {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ) (ξ : ℝ) : ℝ :=
  sSup ((fun x : ℝ ↦ blendedRho X ξ (Complex.I * (x : ℂ))) '' Set.Ioi 0)

/-- Definitional formula for `maxAmplificationFactor`. -/
theorem maxAmplificationFactor_def {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ) (ξ : ℝ) :
    maxAmplificationFactor X ξ =
      sSup ((fun x : ℝ ↦ blendedRho X ξ (Complex.I * (x : ℂ))) '' Set.Ioi 0) := rfl

private lemma blendedRho_eq_sup_spectrum_blendedIterMatrix {s : ℕ} [NeZero s]
    (X : Matrix (Fin s) (Fin s) ℂ) (ξ : ℝ) (q : ℂ) :
    ∃ μ₀ ∈ spectrum ℂ (blendedIterMatrix X ξ q), ‖μ₀‖ = blendedRho X ξ q ∧
        ∀ μ ∈ spectrum ℂ (blendedIterMatrix X ξ q), ‖μ‖ ≤ blendedRho X ξ q := by
  have hdeg : (blendedIterMatrix X ξ q).charpoly.degree ≠ 0 := by
    rw [degree_eq_natDegree (Matrix.charpoly_monic _).ne_zero, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr (NeZero.ne s)
  obtain ⟨μ₁, hμ₁⟩ := (IsAlgClosed.splits (blendedIterMatrix X ξ q).charpoly).exists_eval_eq_zero
    hdeg
  obtain ⟨μ₀, hμ₀_mem, hμ₀_eq⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty
    ⟨μ₁, Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hμ₁⟩
  have hnorm : ‖μ₀‖ = blendedRho X ξ q := by rw [blendedRho_def, ← hμ₀_eq, toReal_coe_nnNorm]
  refine ⟨μ₀, hμ₀_mem, hnorm, fun μ hμ ↦ ?_⟩
  have hle : (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (blendedIterMatrix X ξ q) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂
      (f := fun k (_ : k ∈ spectrum ℂ (blendedIterMatrix X ξ q)) ↦ (‖k‖₊ : ℝ≥0∞)) μ hμ
  rw [← hμ₀_eq] at hle; exact hnorm ▸ (by exact_mod_cast hle : ‖μ‖ ≤ ‖μ₀‖)

private lemma norm_imag_div_one_sub_mul_sq {ξ x : ℝ} :
    ‖(Complex.I * (x : ℂ)) / (1 - (Complex.I * (x : ℂ)) * (ξ : ℂ)) ^ 2‖ =
      |x| / (1 + x ^ 2 * ξ ^ 2) := by
  have hden : ‖1 - Complex.I * (x : ℂ) * (ξ : ℂ)‖ ^ 2 = 1 + x ^ 2 * ξ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    hden]

private lemma blendedRho_eq_mul_norm_div_sq {s : ℕ} [NeZero s] {X : Matrix (Fin s) (Fin s) ℂ}
    (hX : IsUnit X) (ξ : ℝ) {q : ℂ} (hq : 1 - q * (ξ : ℂ) ≠ 0) :
    ∃ lam₀ ∈ spectrum ℂ X,
      blendedRho X ξ q =
        ‖q / (1 - q * (ξ : ℂ)) ^ 2‖ * (‖lam₀ - (ξ : ℂ)‖ ^ 2 / ‖lam₀‖) ∧
      ∀ lam ∈ spectrum ℂ X,
        ‖q / (1 - q * (ξ : ℂ)) ^ 2‖ * (‖lam - (ξ : ℂ)‖ ^ 2 / ‖lam‖) ≤ blendedRho X ξ q := by
  obtain ⟨μ₀, hμ₀_mem, hμ₀_eq, hμ₀_max⟩ := blendedRho_eq_sup_spectrum_blendedIterMatrix X ξ q
  rw [spectrum_blendedIterMatrix hX ξ hq] at hμ₀_mem
  rcases hμ₀_mem with ⟨lam₀, hlam₀, rfl⟩
  have hnorm_eval : ∀ lam ∈ spectrum ℂ X,
      ‖q * (lam - (ξ : ℂ)) ^ 2 / (lam * (1 - q * (ξ : ℂ)) ^ 2)‖ =
        ‖q / (1 - q * (ξ : ℂ)) ^ 2‖ * (‖lam - (ξ : ℂ)‖ ^ 2 / ‖lam‖) := fun lam _ ↦ by
    rw [norm_div, norm_mul, norm_pow, norm_mul, norm_pow, norm_div, norm_pow]; ring
  exact ⟨lam₀, hlam₀, by rw [← hμ₀_eq, hnorm_eval lam₀ hlam₀], fun lam hlam ↦ by
    rw [← hnorm_eval lam hlam]
    exact hμ₀_max _ ((spectrum_blendedIterMatrix hX ξ hq).symm ▸ ⟨lam, hlam, rfl⟩)⟩

private lemma imagAxis_factor_le {ξ x : ℝ} (hξ : 0 < ξ) :
    x / (1 + x ^ 2 * ξ ^ 2) ≤ (2 * ξ)⁻¹ := by
  rw [← one_div, div_le_div_iff₀ (by positivity) (mul_pos two_pos hξ)]
  nlinarith [sq_nonneg (x * ξ - 1)]

private lemma norm_imag_inv_div_sq {ξ : ℝ} (hξ : 0 < ξ) :
    ‖Complex.I * ((ξ⁻¹ : ℝ) : ℂ) / (1 - Complex.I * ((ξ⁻¹ : ℝ) : ℂ) * (ξ : ℂ)) ^ 2‖ =
      (2 * ξ)⁻¹ := by
  rw [norm_imag_div_one_sub_mul_sq, abs_of_pos (inv_pos.mpr hξ)]; field_simp [hξ.ne']; ring

/-- On `x > 0`, `blendedRho X ξ (I * x)` attains its global maximum at `x = ξ⁻¹`. -/
theorem isGreatest_blendedRho_imagAxis {s : ℕ} [NeZero s] {X : Matrix (Fin s) (Fin s) ℂ}
    (hX : IsUnit X) {ξ : ℝ} (hξ : 0 < ξ) :
    IsGreatest ((fun x : ℝ ↦ blendedRho X ξ (Complex.I * (x : ℂ))) '' Set.Ioi 0)
      (blendedRho X ξ (Complex.I * ((ξ⁻¹ : ℝ) : ℂ))) := by
  have hq_inv : 1 - (Complex.I * ((ξ⁻¹ : ℝ) : ℂ)) * (ξ : ℂ) ≠ 0 := by
    rw [mul_comm (Complex.I * _)]; exact one_sub_mul_I_ne_zero ξ ξ⁻¹
  obtain ⟨_, _, _, hlam₀_max⟩ := blendedRho_eq_mul_norm_div_sq hX ξ hq_inv
  refine ⟨⟨ξ⁻¹, inv_pos.mpr hξ, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hqx : 1 - (Complex.I * (x : ℂ)) * (ξ : ℂ) ≠ 0 := by
    rw [mul_comm (Complex.I * _)]; exact one_sub_mul_I_ne_zero ξ x
  obtain ⟨lamx, hlamx, hlamx_eq, _⟩ := blendedRho_eq_mul_norm_div_sq hX ξ hqx
  have hnorm_x : ‖Complex.I * (x : ℂ) / (1 - Complex.I * (x : ℂ) * (ξ : ℂ)) ^ 2‖ ≤ (2 * ξ)⁻¹ := by
    rw [norm_imag_div_one_sub_mul_sq, abs_of_pos hx]; exact imagAxis_factor_le hξ
  have hlamx_bound := hlam₀_max lamx hlamx; rw [norm_imag_inv_div_sq hξ] at hlamx_bound
  change blendedRho X ξ (Complex.I * (x : ℂ)) ≤ _; rw [hlamx_eq]
  exact (mul_le_mul_of_nonneg_right hnorm_x (by positivity)).trans hlamx_bound

/-- Exact evaluation `maxAmplificationFactor X ξ = blendedRho X ξ (I * ξ⁻¹)`. -/
theorem maxAmplificationFactor_eq_blendedRho_inv {s : ℕ} [NeZero s]
    {X : Matrix (Fin s) (Fin s) ℂ} (hX : IsUnit X) {ξ : ℝ} (hξ : 0 < ξ) :
    maxAmplificationFactor X ξ = blendedRho X ξ (Complex.I * ((ξ⁻¹ : ℝ) : ℂ)) :=
  (isGreatest_blendedRho_imagAxis hX hξ).csSup_eq

/-- **Theorem 4, Part 2**: `maxAmplificationFactor X ξ` is the attained maximum of
`‖lam - ξ‖ ^ 2 / (2 * ξ * ‖lam‖)` over `lam ∈ spectrum ℂ X`. -/
theorem isGreatest_amplification_spectrum {s : ℕ} [NeZero s] {X : Matrix (Fin s) (Fin s) ℂ}
    (hX : IsUnit X) {ξ : ℝ} (hξ : 0 < ξ) :
    IsGreatest ((fun lam : ℂ ↦ ‖lam - (ξ : ℂ)‖ ^ 2 / (2 * ξ * ‖lam‖)) '' spectrum ℂ X)
      (maxAmplificationFactor X ξ) := by
  have hq_inv : 1 - (Complex.I * ((ξ⁻¹ : ℝ) : ℂ)) * (ξ : ℂ) ≠ 0 := by
    rw [mul_comm (Complex.I * _)]; exact one_sub_mul_I_ne_zero ξ ξ⁻¹
  obtain ⟨lam₀, hlam₀, hlam₀_eq, hlam₀_max⟩ := blendedRho_eq_mul_norm_div_sq hX ξ hq_inv
  have hrewrite : ∀ lam : ℂ,
      (2 * ξ)⁻¹ * (‖lam - (ξ : ℂ)‖ ^ 2 / ‖lam‖) = ‖lam - (ξ : ℂ)‖ ^ 2 / (2 * ξ * ‖lam‖) :=
    fun lam ↦ by ring
  rw [maxAmplificationFactor_eq_blendedRho_inv hX hξ]
  refine ⟨⟨lam₀, hlam₀, by rw [hlam₀_eq, norm_imag_inv_div_sq hξ, hrewrite]⟩, ?_⟩
  rintro _ ⟨lam, hlam, rfl⟩; have hle := hlam₀_max lam hlam
  rwa [norm_imag_inv_div_sq hξ, hrewrite] at hle

/-- Spectral formula `maxAmplificationFactor X ξ =
sSup ((fun lam ↦ ‖lam - ξ‖ ^ 2 / (2 * ξ * ‖lam‖)) '' spectrum ℂ X)`. -/
theorem maxAmplificationFactor_eq_sup_spectrum {s : ℕ} [NeZero s]
    {X : Matrix (Fin s) (Fin s) ℂ} (hX : IsUnit X) {ξ : ℝ} (hξ : 0 < ξ) :
    maxAmplificationFactor X ξ =
      sSup ((fun lam : ℂ ↦ ‖lam - (ξ : ℂ)‖ ^ 2 / (2 * ξ * ‖lam‖)) '' spectrum ℂ X) :=
  ((isGreatest_amplification_spectrum hX hξ).csSup_eq).symm

/-- Spectral amplification bound at each eigenvalue of `X`. -/
theorem amplification_le_maxAmplificationFactor {s : ℕ} [NeZero s]
    {X : Matrix (Fin s) (Fin s) ℂ} (hX : IsUnit X) {ξ : ℝ} (hξ : 0 < ξ)
    {lam : ℂ} (hlam : lam ∈ spectrum ℂ X) :
    ‖lam - (ξ : ℂ)‖ ^ 2 / (2 * ξ * ‖lam‖) ≤ maxAmplificationFactor X ξ :=
  (isGreatest_amplification_spectrum hX hξ).2 ⟨lam, hlam, rfl⟩

/-- Nonnegativity of `maxAmplificationFactor X ξ`. -/
theorem maxAmplificationFactor_nonneg {s : ℕ} [NeZero s] {X : Matrix (Fin s) (Fin s) ℂ}
    (hX : IsUnit X) {ξ : ℝ} (hξ : 0 < ξ) : 0 ≤ maxAmplificationFactor X ξ :=
  (maxAmplificationFactor_eq_blendedRho_inv hX hξ).symm ▸ blendedRho_nonneg X ξ _

private lemma norm_div_one_sub_mul_sq_lt_of_re_lt_zero {ξ : ℝ} {q : ℂ} (hξ : 0 < ξ)
    (hq : q.re < 0) : ‖q / (1 - q * (ξ : ℂ)) ^ 2‖ < (2 * ξ)⁻¹ := by
  have h1 : ‖1 - q * (ξ : ℂ)‖ ^ 2 = (1 - ξ * ‖q‖) ^ 2 + 2 * ξ * (‖q‖ - q.re) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hqsq : ‖q‖ ^ 2 = q.re ^ 2 + q.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im, zero_sub]
    linear_combination -ξ ^ 2 * hqsq
  have hnorm_pos : 0 < ‖q‖ :=
    norm_pos_iff.mpr fun hz ↦ by rw [hz, Complex.zero_re] at hq; linarith
  have hq_re_le : q.re ≤ ‖q‖ := Complex.re_le_norm q
  have hstrict : 2 * ξ * ‖q‖ < ‖1 - q * (ξ : ℂ)‖ ^ 2 := by
    rw [h1]; nlinarith [sq_nonneg (1 - ξ * ‖q‖), mul_pos hξ (by linarith : 0 < ‖q‖ - q.re)]
  rw [norm_div, norm_pow, ← one_div,
    div_lt_div_iff₀ (lt_trans (mul_pos (mul_pos two_pos hξ) hnorm_pos) hstrict)
      (mul_pos two_pos hξ)]
  linarith

/-- Equivalence `IsAConvergentBlended X ξ ↔ maxAmplificationFactor X ξ ≤ 1`. -/
theorem isAConvergentBlended_iff_maxAmplificationFactor_le_one {s : ℕ} [NeZero s]
    {X : Matrix (Fin s) (Fin s) ℂ} (hX : IsUnit X) {ξ : ℝ} (hξ : 0 < ξ) :
    IsAConvergentBlended X ξ ↔ maxAmplificationFactor X ξ ≤ 1 := by
  constructor
  · intro hA
    obtain ⟨lam₀, hlam₀, hlam₀_eq⟩ := (isGreatest_amplification_spectrum hX hξ).1; rw [← hlam₀_eq]
    let qseq : ℕ → ℂ := fun n ↦ ((-((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) + Complex.I * ((ξ⁻¹ : ℝ) : ℂ)
    have hq : ∀ n : ℕ, (qseq n).re < 0 := fun n ↦ by
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      simpa only [qseq, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero,
        Left.neg_neg_iff] using hpos
    have hbd : ∀ n : ℕ,
        ‖qseq n / (1 - qseq n * (ξ : ℂ)) ^ 2‖ * (‖lam₀ - (ξ : ℂ)‖ ^ 2 / ‖lam₀‖) ≤ 1 := fun n ↦ by
      have hne : 1 - qseq n * (ξ : ℂ) ≠ 0 := by
        rw [mul_comm]; exact one_sub_mul_ne_zero_of_re_lt_zero hξ (hq n)
      exact ((blendedRho_eq_mul_norm_div_sq hX ξ hne).choose_spec.2.2 lam₀ hlam₀).trans
        (hA (qseq n) (hq n)).le
    have hq_lim : Tendsto qseq atTop (nhds (Complex.I * ((ξ⁻¹ : ℝ) : ℂ))) := by
      have hr : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1)⁻¹) atTop (nhds (0 : ℝ)) :=
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).neg.trans_eq (by simp)
      have h0 : Tendsto (fun n : ℕ ↦ ((-((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (nhds (0 : ℂ)) := by
        have hc : Tendsto (fun n : ℕ ↦ ((-((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop
            (nhds ((0 : ℝ) : ℂ)) := Complex.continuous_ofReal.continuousAt.tendsto.comp hr
        simpa using hc
      simpa [qseq] using h0.add (tendsto_const_nhds (x := Complex.I * ((ξ⁻¹ : ℝ) : ℂ)))
    have hden_lim : 1 - (Complex.I * ((ξ⁻¹ : ℝ) : ℂ)) * (ξ : ℂ) ≠ 0 := by
      rw [mul_comm (Complex.I * _)]; exact one_sub_mul_I_ne_zero ξ ξ⁻¹
    have hcont : ContinuousAt
        (fun z : ℂ ↦ ‖z / (1 - z * (ξ : ℂ)) ^ 2‖) (Complex.I * ((ξ⁻¹ : ℝ) : ℂ)) :=
      (continuousAt_id.div
        ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).pow 2)
        (pow_ne_zero 2 hden_lim)).norm
    have hnorm_lim := hcont.tendsto.comp hq_lim
    rw [norm_imag_inv_div_sq hξ] at hnorm_lim
    have hle1 := le_of_tendsto (hnorm_lim.mul_const _) (Eventually.of_forall hbd)
    simpa [div_eq_inv_mul, mul_assoc, mul_comm, mul_left_comm] using hle1
  · intro hmax q hq
    have hne : 1 - q * (ξ : ℂ) ≠ 0 := by
      rw [mul_comm]; exact one_sub_mul_ne_zero_of_re_lt_zero hξ hq
    obtain ⟨lam₀, hlam₀, hlam₀_eq, _⟩ := blendedRho_eq_mul_norm_div_sq hX ξ hne
    have hlam₀_amp := (amplification_le_maxAmplificationFactor hX hξ hlam₀).trans hmax
    have hfac_lt := norm_div_one_sub_mul_sq_lt_of_re_lt_zero hξ hq
    have hnn : 0 ≤ ‖lam₀ - (ξ : ℂ)‖ ^ 2 / ‖lam₀‖ := by positivity
    rw [hlam₀_eq]; rcases eq_or_lt_of_le hnn with h0 | hpos
    · rw [← h0, mul_zero]; exact zero_lt_one
    · calc ‖q / (1 - q * (ξ : ℂ)) ^ 2‖ * (‖lam₀ - (ξ : ℂ)‖ ^ 2 / ‖lam₀‖)
          < (2 * ξ)⁻¹ * (‖lam₀ - (ξ : ℂ)‖ ^ 2 / ‖lam₀‖) := mul_lt_mul_of_pos_right hfac_lt hpos
        _ = ‖lam₀ - (ξ : ℂ)‖ ^ 2 / (2 * ξ * ‖lam₀‖) := by ring
        _ ≤ 1 := hlam₀_amp

/-- **Theorem 3**:
`IsLConvergentBlended X ξ ↔ maxAmplificationFactor X ξ ≤ 1`. -/
theorem isLConvergentBlended_iff_maxAmplificationFactor_le_one {s : ℕ} [NeZero s]
    {X : Matrix (Fin s) (Fin s) ℂ} (hX : IsUnit X) {ξ : ℝ} (hξ : 0 < ξ) :
    IsLConvergentBlended X ξ ↔ maxAmplificationFactor X ξ ≤ 1 := by
  rw [isLConvergentBlended_iff_isAConvergentBlended hX hξ,
    isAConvergentBlended_iff_maxAmplificationFactor_le_one hX hξ]

/-- Finiteness and nonemptiness of `spectrum ℂ X` for `[NeZero s]`. -/
theorem finite_and_nonempty_spectrum {s : ℕ} [NeZero s] (X : Matrix (Fin s) (Fin s) ℂ) :
    (spectrum ℂ X).Finite ∧ (spectrum ℂ X).Nonempty := by
  have hdeg : X.charpoly.degree ≠ 0 := by
    rw [degree_eq_natDegree (Matrix.charpoly_monic X).ne_zero, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr (NeZero.ne s)
  obtain ⟨μ, hμ⟩ := (IsAlgClosed.splits X.charpoly).exists_eval_eq_zero hdeg
  exact ⟨(X.charpoly.roots.toFinset : Finset ℂ).finite_toSet.subset fun z hz ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots (Matrix.charpoly_monic X).ne_zero).mpr
      (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz),
    ⟨μ, Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hμ⟩⟩

/-- Existence of a minimizer `μ ∈ spectrum ℂ X` for `ξ = ‖μ‖`. -/
theorem exists_optimal_blended_eigenvalue {s : ℕ} [NeZero s] {X : Matrix (Fin s) (Fin s) ℂ}
    (hX : IsUnit X) :
    ∃ μ ∈ spectrum ℂ X, 0 < ‖μ‖ ∧
      ∀ ν ∈ spectrum ℂ X, maxAmplificationFactor X ‖μ‖ ≤ maxAmplificationFactor X ‖ν‖ := by
  have hfn := finite_and_nonempty_spectrum X
  let S : Finset ℂ := hfn.1.toFinset
  obtain ⟨μ, hμ_mem, hμ_min⟩ := S.exists_min_image (fun z : ℂ ↦ maxAmplificationFactor X ‖z‖)
    ((Set.Finite.toFinset_nonempty hfn.1).mpr hfn.2)
  have hμ_spec : μ ∈ spectrum ℂ X := hfn.1.mem_toFinset.mp hμ_mem
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by rw [h0, spectrum.zero_mem_iff] at hμ_spec; exact hμ_spec hX
  exact ⟨μ, hμ_spec, norm_pos_iff.mpr hμ_ne, fun ν hν ↦ hμ_min ν (hfn.1.mem_toFinset.mpr hν)⟩

/-- Optimal blending parameter `ξ = ‖μ‖` minimizing `maxAmplificationFactor X ‖μ‖`. -/
def optimalBlendedXi {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ) : ℝ := by
  classical
  exact if h : s ≠ 0 ∧ IsUnit X then
    have : NeZero s := ⟨h.1⟩
    ‖(exists_optimal_blended_eigenvalue h.2).choose‖
  else 1

/-- Definitional formula for `optimalBlendedXi`. -/
theorem optimalBlendedXi_def {s : ℕ} [NeZero s] {X : Matrix (Fin s) (Fin s) ℂ} (hX : IsUnit X) :
    optimalBlendedXi X = ‖(exists_optimal_blended_eigenvalue hX).choose‖ := by
  classical
  rw [optimalBlendedXi]; split_ifs with h
  · rfl
  · exact absurd ⟨NeZero.ne s, hX⟩ h

/-- Strict positivity `0 < optimalBlendedXi X`. -/
theorem optimalBlendedXi_pos {s : ℕ} [NeZero s] {X : Matrix (Fin s) (Fin s) ℂ} (hX : IsUnit X) :
    0 < optimalBlendedXi X :=
  optimalBlendedXi_def hX ▸ (exists_optimal_blended_eigenvalue hX).choose_spec.2.1

/-- Optimality bound for `optimalBlendedXi X` over `spectrum ℂ X`. -/
theorem maxAmplificationFactor_optimalBlendedXi_le {s : ℕ} [NeZero s]
    {X : Matrix (Fin s) (Fin s) ℂ} (hX : IsUnit X) {ν : ℂ} (hν : ν ∈ spectrum ℂ X) :
    maxAmplificationFactor X (optimalBlendedXi X) ≤ maxAmplificationFactor X ‖ν‖ :=
  optimalBlendedXi_def hX ▸ (exists_optimal_blended_eigenvalue hX).choose_spec.2.2 ν hν

/-- If some eigenvalue achieves `maxAmplificationFactor X ‖ν‖ ≤ 1`, then `optimalBlendedXi X`
yields `L`-convergence. -/
theorem isLConvergentBlended_optimalBlendedXi_of_exists {s : ℕ} [NeZero s]
    {X : Matrix (Fin s) (Fin s) ℂ} (hX : IsUnit X)
    (hν : ∃ ν ∈ spectrum ℂ X, maxAmplificationFactor X ‖ν‖ ≤ 1) :
    IsLConvergentBlended X (optimalBlendedXi X) := by
  obtain ⟨ν, hν_spec, hν_le⟩ := hν
  rw [isLConvergentBlended_iff_maxAmplificationFactor_le_one hX (optimalBlendedXi_pos hX)]
  exact (maxAmplificationFactor_optimalBlendedXi_le hX hν_spec).trans hν_le

/-- Nonsingularity of the complexified FHBVM matrix `(fhbvmXMatrix α k s).map Complex.ofReal` for
all `0 < α` and `s ≤ k`. -/
theorem isUnit_map_ofReal_fhbvmXMatrix {α : ℝ} (hα : 0 < α) {k s : ℕ} (hsk : s ≤ k) :
    IsUnit ((fhbvmXMatrix α k s).map Complex.ofReal) := by
  have hdet := isUnit_iff_ne_zero.mp
    ((fhbvmXMatrix α k s).isUnit_iff_isUnit_det.mp (isUnit_fhbvmXMatrix hα hsk))
  have hmap_det : ((fhbvmXMatrix α k s).map Complex.ofReal).det = ((fhbvmXMatrix α k s).det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom (fhbvmXMatrix α k s)).symm
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hmap_det]
  exact Complex.ofReal_ne_zero.mpr hdet

/-- Equivalence of `L`-convergence and `A`-convergence for `X_s^α = fhbvmXMatrix α k s` (`0 < α`,
`s ≤ k`, `0 < ξ`). -/
theorem isLConvergentBlended_fhbvmXMatrix_iff_isAConvergentBlended {α : ℝ} (hα : 0 < α)
    {k s : ℕ} (hsk : s ≤ k) {ξ : ℝ} (hξ : 0 < ξ) :
    IsLConvergentBlended ((fhbvmXMatrix α k s).map Complex.ofReal) ξ ↔
      IsAConvergentBlended ((fhbvmXMatrix α k s).map Complex.ofReal) ξ :=
  isLConvergentBlended_iff_isAConvergentBlended (isUnit_map_ofReal_fhbvmXMatrix hα hsk) hξ

/-- **Theorem 3 for `X_s^α`**: for `0 < α`, `s ≤ k` (`s ≠ 0`), and `0 < ξ`, the
blended iteration on `X_s^α = fhbvmXMatrix α k s` is `L`-convergent iff `ρ^* ≤ 1`. -/
theorem isLConvergentBlended_fhbvmXMatrix_iff_maxAmplificationFactor_le_one {α : ℝ} (hα : 0 < α)
    {k s : ℕ} [NeZero s] (hsk : s ≤ k) {ξ : ℝ} (hξ : 0 < ξ) :
    IsLConvergentBlended ((fhbvmXMatrix α k s).map Complex.ofReal) ξ ↔
      maxAmplificationFactor ((fhbvmXMatrix α k s).map Complex.ofReal) ξ ≤ 1 :=
  isLConvergentBlended_iff_maxAmplificationFactor_le_one (isUnit_map_ofReal_fhbvmXMatrix hα hsk) hξ

/-- **Theorem 4, Part 1 for `X_s^α`**: for `0 < α`, `s ≤ k`, and
`1 - q * ξ ≠ 0`, the spectrum of `I_s - θ(q) M(q)` for `X_s^α = fhbvmXMatrix α k s` is
`{q * (lam - ξ) ^ 2 / (lam * (1 - q * ξ) ^ 2) | lam ∈ spectrum ℂ X_s^α}`. -/
theorem spectrum_blendedIterMatrix_fhbvmXMatrix {α : ℝ} (hα : 0 < α) {k s : ℕ} (hsk : s ≤ k)
    (ξ : ℝ) {q : ℂ} (hq : 1 - q * (ξ : ℂ) ≠ 0) :
    spectrum ℂ (blendedIterMatrix ((fhbvmXMatrix α k s).map Complex.ofReal) ξ q) =
      (fun lam : ℂ ↦ q * (lam - (ξ : ℂ)) ^ 2 / (lam * (1 - q * (ξ : ℂ)) ^ 2)) ''
        spectrum ℂ ((fhbvmXMatrix α k s).map Complex.ofReal) :=
  spectrum_blendedIterMatrix (isUnit_map_ofReal_fhbvmXMatrix hα hsk) ξ hq

/-- **Theorem 4, Part 2 for `X_s^α`**: for `0 < α`, `s ≤ k` (`s ≠ 0`), and
`0 < ξ`, `maxAmplificationFactor` on `X_s^α = fhbvmXMatrix α k s` equals
`max_{lam ∈ σ(X_s^α)} |lam - ξ| ^ 2 / (2 * ξ * |lam|)`. -/
theorem maxAmplificationFactor_fhbvmXMatrix_eq_sup_spectrum {α : ℝ} (hα : 0 < α) {k s : ℕ}
    [NeZero s] (hsk : s ≤ k) {ξ : ℝ} (hξ : 0 < ξ) :
    maxAmplificationFactor ((fhbvmXMatrix α k s).map Complex.ofReal) ξ =
      sSup ((fun lam : ℂ ↦ ‖lam - (ξ : ℂ)‖ ^ 2 / (2 * ξ * ‖lam‖)) ''
        spectrum ℂ ((fhbvmXMatrix α k s).map Complex.ofReal)) :=
  maxAmplificationFactor_eq_sup_spectrum (isUnit_map_ofReal_fhbvmXMatrix hα hsk) hξ

end SpectralAmplification

end Papers.arxiv_2403_04916
