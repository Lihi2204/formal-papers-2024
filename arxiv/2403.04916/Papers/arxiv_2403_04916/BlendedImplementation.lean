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

public import Papers.arxiv_2403_04916.BlendedIteration
public import Papers.arxiv_2403_04916.DiscreteMethod

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Kronecker-Free Matrix Blended Iteration, Solver Switch, and FHBVM Witnesses

Formalizes the remainder of Section 3.4 (lines 790–809, `\label{blendfin}` and Remark 6) of
L. Brugnano, G. Gurioli, and F. Iavernaro, *Numerical solution of FDE-IVPs by using Fractional
HBVMs: the `fhbvm` code* (`arXiv:2403.04916v1`), together with concrete `L`-convergence witnesses:

1. **Kronecker-free matrix blended update (`\label{blendfin}`, Remark 6) & solver switch**:
   `blendedPrecondTheta`, `blendedNonlinearKroneckerStep`, `blendedNonlinearMatrixStep`,
   `vecLinearEquiv_blendedNonlinearMatrixStep`, `blendedSolverSwitchHolds`,
   `tendsto_fhbvmFixedPointIter_of_blendedSolverSwitchHolds`, and
   `tendsto_fhbvmFixedPointIter_linear_of_blendedSolverSwitchHolds`.
2. **Unconditional `L`-convergence witnesses on `X_s^α`**:
   - `isLConvergentBlended_fhbvmXMatrix_one`: `FHBVM(k, 1)` for all `0 < α` and `1 ≤ k`,
   - `routhHurwitz_blended_finTwo`: general `2 × 2` Routh–Hurwitz blended criterion,
   - `fhbvmXMatrix_alpha_one_two` & `isLConvergentBlended_fhbvmXMatrix_alpha_one_two`: classical
     `FHBVM(k, 2)` (`α = 1`, `2 ≤ k`),
   - `isLConvergentBlended_fhbvmXMatrix_half_two_two`: genuine fractional `FHBVM(2, 2)`
     (`α = 1 / 2`).

## Main declarations

* `Papers.arxiv_2403_04916.blendedPrecondTheta`,
  `Papers.arxiv_2403_04916.blendedNonlinearKroneckerStep`,
  `Papers.arxiv_2403_04916.blendedNonlinearMatrixStep`,
  `Papers.arxiv_2403_04916.vecLinearEquiv_blendedNonlinearMatrixStep`,
  `Papers.arxiv_2403_04916.blendedSolverSwitchHolds`,
  `Papers.arxiv_2403_04916.tendsto_fhbvmFixedPointIter_of_blendedSolverSwitchHolds`,
  `Papers.arxiv_2403_04916.tendsto_fhbvmFixedPointIter_linear_of_blendedSolverSwitchHolds`.
* `Papers.arxiv_2403_04916.isLConvergentBlended_fhbvmXMatrix_one`,
  `Papers.arxiv_2403_04916.routhHurwitz_blended_finTwo`,
  `Papers.arxiv_2403_04916.fhbvmXMatrix_alpha_one_two`,
  `Papers.arxiv_2403_04916.isLConvergentBlended_fhbvmXMatrix_alpha_one_two`,
  `Papers.arxiv_2403_04916.isLConvergentBlended_fhbvmXMatrix_half_two_two`.

## Source correspondence

`fhbvm_code1.tex`, Section 3.4:
`\label{blendfin}`, Remark 6, and fixed-point/blended switching threshold (lines 790–809).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2403_04916

open Filter Finset Polynomial Set
open scoped ENNReal Kronecker Matrix NNReal Topology

section NonlinearMatrixAndWitnesses

/-- The `m × m` blended nonlinear preconditioner `Θ = (I_m - h ^ α ξ f₀')⁻¹`. -/
def blendedPrecondTheta (m : ℕ) (h α ξ : ℝ) (J₀ : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ := (1 - (h ^ α * ξ) • J₀)⁻¹

/-- Definitional formula for `blendedPrecondTheta`. -/
theorem blendedPrecondTheta_def (m : ℕ) (h α ξ : ℝ) (J₀ : Matrix (Fin m) (Fin m) ℝ) :
    blendedPrecondTheta m h α ξ J₀ = (1 - (h ^ α * ξ) • J₀)⁻¹ := rfl

@[simp, grind =] theorem blendedPrecondTheta_zero_xi (m : ℕ) (h α : ℝ)
    (J₀ : Matrix (Fin m) (Fin m) ℝ) : blendedPrecondTheta m h α 0 J₀ = 1 := by
  simp [blendedPrecondTheta_def]

@[simp, grind =] theorem blendedPrecondTheta_zero_J (m : ℕ) (h α ξ : ℝ) :
    blendedPrecondTheta m h α ξ 0 = 1 := by simp [blendedPrecondTheta_def]

/-- Kronecker-form nonlinear blended iteration step on `Fin s × Fin m → ℝ`. -/
def blendedNonlinearKroneckerStep (α h ξ : ℝ) {k s m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (J₀ : Matrix (Fin m) (Fin m) ℝ) (φ : Fin k × Fin m → ℝ) (γ : Fin s × Fin m → ℝ) :
    Fin s × Fin m → ℝ :=
  let η := -fhbvmNonlinearResidual α h f φ γ
  let η₁ := ((ξ • (fhbvmXMatrix α k s)⁻¹) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ η
  let Θs := (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ blendedPrecondTheta m h α ξ J₀
  γ + Θs *ᵥ (η₁ + Θs *ᵥ (η - η₁))

/-- Definitional formula for `blendedNonlinearKroneckerStep`. -/
theorem blendedNonlinearKroneckerStep_def (α h ξ : ℝ) {k s m : ℕ}
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (J₀ : Matrix (Fin m) (Fin m) ℝ)
    (φ : Fin k × Fin m → ℝ) (γ : Fin s × Fin m → ℝ) :
    blendedNonlinearKroneckerStep α h ξ f J₀ φ γ =
      let η := -fhbvmNonlinearResidual α h f φ γ
      let η₁ := ((ξ • (fhbvmXMatrix α k s)⁻¹) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ η
      let Θs := (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ blendedPrecondTheta m h α ξ J₀
      γ + Θs *ᵥ (η₁ + Θs *ᵥ (η - η₁)) := rfl

/-- Matrix-form (Kronecker-free) nonlinear blended update on `Matrix (Fin m) (Fin s) ℝ`. -/
def blendedNonlinearMatrixStep (α h ξ : ℝ) {k s m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (J₀ : Matrix (Fin m) (Fin m) ℝ) (φ : Fin k × Fin m → ℝ) (Γ : Matrix (Fin m) (Fin s) ℝ) :
    Matrix (Fin m) (Fin s) ℝ :=
  let H := (Matrix.vecLinearEquiv ℝ (Fin m) (Fin s)).symm (-fhbvmNonlinearResidual α h f φ Γ.vec)
  let H₁ := ξ • (H * ((fhbvmXMatrix α k s)⁻¹)ᵀ); let Θ := blendedPrecondTheta m h α ξ J₀
  Γ + Θ * (H₁ + Θ * (H - H₁))

/-- Definitional formula for `blendedNonlinearMatrixStep`. -/
theorem blendedNonlinearMatrixStep_def (α h ξ : ℝ) {k s m : ℕ}
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (J₀ : Matrix (Fin m) (Fin m) ℝ)
    (φ : Fin k × Fin m → ℝ) (Γ : Matrix (Fin m) (Fin s) ℝ) :
    blendedNonlinearMatrixStep α h ξ f J₀ φ Γ =
      let H :=
        (Matrix.vecLinearEquiv ℝ (Fin m) (Fin s)).symm (-fhbvmNonlinearResidual α h f φ Γ.vec)
      let H₁ := ξ • (H * ((fhbvmXMatrix α k s)⁻¹)ᵀ); let Θ := blendedPrecondTheta m h α ξ J₀
      Γ + Θ * (H₁ + Θ * (H - H₁)) := rfl

/-- Kronecker-free matrix implementation: `blendedNonlinearMatrixStep` agrees identically with
`blendedNonlinearKroneckerStep` under `Matrix.vecLinearEquiv`. -/
theorem vecLinearEquiv_blendedNonlinearMatrixStep (α h ξ : ℝ) {k s m : ℕ}
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (J₀ : Matrix (Fin m) (Fin m) ℝ)
    (φ : Fin k × Fin m → ℝ) (Γ : Matrix (Fin m) (Fin s) ℝ) :
    Matrix.vecLinearEquiv ℝ (Fin m) (Fin s) (blendedNonlinearMatrixStep α h ξ f J₀ φ Γ) =
      blendedNonlinearKroneckerStep α h ξ f J₀ φ (Matrix.vecLinearEquiv ℝ (Fin m) (Fin s) Γ) := by
  let H := (Matrix.vecLinearEquiv ℝ (Fin m) (Fin s)).symm (-fhbvmNonlinearResidual α h f φ Γ.vec)
  let H₁ := ξ • (H * ((fhbvmXMatrix α k s)⁻¹)ᵀ)
  let Θ := blendedPrecondTheta m h α ξ J₀
  have hHvec : H.vec = -fhbvmNonlinearResidual α h f φ Γ.vec := by
    simp only [H]; rw [← Matrix.coe_vecLinearEquiv (R := ℝ) (m := Fin m) (n := Fin s),
      LinearEquiv.apply_symm_apply]
  have hH₁ : H₁.vec =
      ((ξ • (fhbvmXMatrix α k s)⁻¹) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ H.vec := by
    rw [Matrix.smul_kronecker, Matrix.smul_mulVec, Matrix.kronecker_mulVec_vec, Matrix.one_mul,
      ← Matrix.vec_smul]
  have hΘ (A : Matrix (Fin m) (Fin s) ℝ) :
      ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ Θ) *ᵥ A.vec = (Θ * A).vec := by
    rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_one, Matrix.mul_one]
  rw [blendedNonlinearMatrixStep_def, blendedNonlinearKroneckerStep_def]; dsimp only
  rw [Matrix.coe_vecLinearEquiv, Matrix.vec_add, ← hΘ (H₁ + Θ * (H - H₁)), Matrix.vec_add,
    ← hΘ (H - H₁), Matrix.vec_sub, hH₁, hHvec]

/-- Fixed-point vs. blended solver switching criterion
`h ^ α * ‖J₀‖₂ * ‖𝒫_sᵀ Ω‖₂ * ‖ℐ_s^α‖₂ ≤ tol` in the Euclidean operator norm. -/
def blendedSolverSwitchHolds (α h tol : ℝ) (k s : ℕ) {m : ℕ}
    (J₀ : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  h ^ α * ‖(Matrix.toEuclideanLin J₀).toContinuousLinearMap‖ *
    ‖(Matrix.toEuclideanLin
      ((fhbvmBasisMatrix α k s).transpose * fhbvmOmegaMatrix α k)).toContinuousLinearMap‖ *
    ‖(Matrix.toEuclideanLin (fhbvmIntegralMatrix α k s)).toContinuousLinearMap‖ ≤ tol

/-- Definitional characterization of `blendedSolverSwitchHolds`. -/
theorem blendedSolverSwitchHolds_def (α h tol : ℝ) (k s : ℕ) {m : ℕ}
    (J₀ : Matrix (Fin m) (Fin m) ℝ) :
    blendedSolverSwitchHolds α h tol k s J₀ ↔
      h ^ α * ‖(Matrix.toEuclideanLin J₀).toContinuousLinearMap‖ *
        ‖(Matrix.toEuclideanLin
          ((fhbvmBasisMatrix α k s).transpose * fhbvmOmegaMatrix α k)).toContinuousLinearMap‖ *
        ‖(Matrix.toEuclideanLin (fhbvmIntegralMatrix α k s)).toContinuousLinearMap‖ ≤ tol := Iff.rfl

@[simp, grind =]
theorem blendedSolverSwitchHolds_iff (α h tol : ℝ) (k s : ℕ) {m : ℕ}
    (J₀ : Matrix (Fin m) (Fin m) ℝ) :
    blendedSolverSwitchHolds α h tol k s J₀ ↔
      h ^ α * ‖(Matrix.toEuclideanLin J₀).toContinuousLinearMap‖ *
        ‖(Matrix.toEuclideanLin
          ((fhbvmBasisMatrix α k s).transpose * fhbvmOmegaMatrix α k)).toContinuousLinearMap‖ *
        ‖(Matrix.toEuclideanLin (fhbvmIntegralMatrix α k s)).toContinuousLinearMap‖ ≤ tol := Iff.rfl

/-- Whenever `blendedSolverSwitchHolds α h tol k s J₀` holds with `tol < 1` (`0 < α`, `0 < h`)
and `f` is `‖J₀‖₂`-Lipschitz, the autonomous FHBVM fixed-point iteration admits a unique fixed
point and converges globally from every initial guess. -/
theorem tendsto_fhbvmFixedPointIter_of_blendedSolverSwitchHolds {α h tol : ℝ} {k s m : ℕ}
    (hα : 0 < α) (hh : 0 < h) (htol : tol < 1) {J₀ : Matrix (Fin m) (Fin m) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hf : ∀ u v, ‖f u - f v‖ ≤ ‖(Matrix.toEuclideanLin J₀).toContinuousLinearMap‖ * ‖u - v‖)
    (φ : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m)))
    (hsw : blendedSolverSwitchHolds α h tol k s J₀) :
    ∃! γ_star : PiLp 2 (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin m)),
      IsFHBVMFourierSolution α k s m f φ h γ_star ∧
      ∀ γ₀, Tendsto (fhbvmFixedPointIter α k s m f φ h γ₀) atTop (𝓝 γ_star) :=
  tendsto_fhbvmFixedPointIter hα hh hf φ ((blendedSolverSwitchHolds_iff _ _ _ _ _ _).mp hsw
    |>.trans_lt htol)

/-- Linear specialization of `tendsto_fhbvmFixedPointIter_of_blendedSolverSwitchHolds`: when
`blendedSolverSwitchHolds α h tol k s J₀` holds with `tol < 1` (`0 < α`, `0 < h`), the
fixed-point iteration for `y ↦ Matrix.toEuclideanLin J₀ y` converges globally to a unique
solution. -/
theorem tendsto_fhbvmFixedPointIter_linear_of_blendedSolverSwitchHolds {α h tol : ℝ}
    {k s m : ℕ} (hα : 0 < α) (hh : 0 < h) (htol : tol < 1)
    (J₀ : Matrix (Fin m) (Fin m) ℝ)
    (φ : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m)))
    (hsw : blendedSolverSwitchHolds α h tol k s J₀) :
    ∃! γ_star : PiLp 2 (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin m)),
      IsFHBVMFourierSolution α k s m (fun y ↦ Matrix.toEuclideanLin J₀ y) φ h γ_star ∧
      ∀ γ₀, Tendsto (fhbvmFixedPointIter α k s m (fun y ↦ Matrix.toEuclideanLin J₀ y) φ h γ₀)
        atTop (𝓝 γ_star) :=
  tendsto_fhbvmFixedPointIter_of_blendedSolverSwitchHolds hα hh htol
    (fun u v ↦ by
      rw [← map_sub]
      exact (Matrix.toEuclideanLin J₀).toContinuousLinearMap.le_opNorm (u - v))
    φ hsw

/-- **1-stage FHBVM(`k, 1`) unconditional `L`-convergence witness**. -/
theorem isLConvergentBlended_fhbvmXMatrix_one {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) :
    let X₁ : Matrix (Fin 1) (Fin 1) ℂ := (fhbvmXMatrix α k 1).map Complex.ofReal
    IsUnit X₁ ∧ 0 < optimalBlendedXi X₁ ∧
      maxAmplificationFactor X₁ (optimalBlendedXi X₁) = 0 ∧
      IsLConvergentBlended X₁ (optimalBlendedXi X₁) := by
  intro X₁
  have hX₁ : IsUnit X₁ := isUnit_map_ofReal_fhbvmXMatrix hα hk
  have hpos_entry : 0 < fhbvmXMatrix α k 1 0 0 := by
    rw [fhbvmXMatrix_apply]; refine Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    have hci := (fhbvmNode_mem_Ioo hα i).1
    change 0 < fhbvmQuadWeight α k i * (fhbvmJacobiPoly α 0).eval (fhbvmNode α k i) *
      localFracIntegral α 0 (fhbvmNode α k i)
    rw [fhbvmJacobiPoly_zero hα, Polynomial.eval_one, mul_one,
      localFracIntegral_zero_index hα hci.le]
    exact mul_pos (fhbvmQuadWeight_pos hα i)
      (div_pos (Real.rpow_pos_of_pos hci α) (Real.Gamma_pos_of_pos (by linarith)))
  have hspec_eq : spectrum ℂ X₁ = {((fhbvmXMatrix α k 1 0 0 : ℝ) : ℂ)} := by
    ext lam; rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.charpoly,
      Matrix.det_fin_one]
    simp only [Matrix.charmatrix_apply_eq, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Set.mem_singleton_iff]; exact sub_eq_zero
  have hxi : optimalBlendedXi X₁ = fhbvmXMatrix α k 1 0 0 := by
    rw [optimalBlendedXi_def hX₁,
      show (exists_optimal_blended_eigenvalue hX₁).choose = ((fhbvmXMatrix α k 1 0 0 : ℝ) : ℂ)
        by simpa [hspec_eq] using (exists_optimal_blended_eigenvalue hX₁).choose_spec.1,
      Complex.norm_real, Real.norm_of_nonneg hpos_entry.le]
  have hamp0 : maxAmplificationFactor X₁ (optimalBlendedXi X₁) = 0 := by
    rw [maxAmplificationFactor_eq_sup_spectrum hX₁ (optimalBlendedXi_pos hX₁), hspec_eq, hxi]; simp
  exact ⟨hX₁, optimalBlendedXi_pos hX₁, hamp0, by
    rw [isLConvergentBlended_iff_maxAmplificationFactor_le_one hX₁ (optimalBlendedXi_pos hX₁),
      hamp0]; exact zero_le_one⟩

private lemma finTwo_spectrum_dichotomy {A : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : 0 < A.trace) (hdet : 0 < A.det) {lam : ℂ}
    (hlam : lam ∈ spectrum ℂ (A.map Complex.ofReal)) :
    (lam.im = 0 → 0 < lam.re ∧ lam.re ^ 2 - A.trace * lam.re + A.det = 0) ∧
      (lam.im ≠ 0 → 2 * lam.re = A.trace ∧ ‖lam‖ = Real.sqrt A.det) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.eval_charpoly,
    Matrix.det_fin_two] at hlam
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply,
    Fin.isValue, one_ne_zero, ↓reduceIte, zero_sub, zero_ne_one] at hlam
  have hpoly : lam ^ 2 - (A.trace : ℂ) * lam + (A.det : ℂ) = 0 := by
    rw [← hlam]; simp only [Matrix.trace_fin_two, Matrix.det_fin_two]; push_cast; ring
  constructor
  · intro him0
    have hreal_eq : lam = (lam.re : ℂ) := Complex.ext rfl (by simp [him0])
    have hreal_poly : lam.re ^ 2 - A.trace * lam.re + A.det = 0 := by
      have hre := congrArg Complex.re hpoly
      rw [hreal_eq] at hre; simpa [sq] using hre
    exact ⟨by nlinarith [sq_nonneg lam.re], hreal_poly⟩
  · intro him_ne
    have hre_eq : 2 * lam.re = A.trace := by
      have him := congrArg Complex.im hpoly
      simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at him
      have hfac : (2 * lam.re - A.trace) * lam.im = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right him_ne)
    have hre := congrArg Complex.re hpoly
    simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hre
    have hns : ‖lam‖ ^ 2 = lam.re ^ 2 + lam.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hsq_eq : ‖lam‖ ^ 2 = (Real.sqrt A.det) ^ 2 := by
      rw [Real.sq_sqrt hdet.le]; nlinarith [hre, hre_eq, hns]
    exact ⟨hre_eq, by nlinarith [norm_nonneg lam, Real.sqrt_pos.mpr hdet]⟩

/-- **General `2 × 2` Routh–Hurwitz blended criterion**: for `0 < A.trace`, `0 < A.det`, and
`A.trace ^ 2 < 16 * A.det`, `A.map Complex.ofReal` is nonsingular with
`maxAmplificationFactor (A.map Complex.ofReal) (Real.sqrt A.det) < 1`; when
`A.trace ^ 2 ≤ 4 * A.det`, `optimalBlendedXi` equals `Real.sqrt A.det` and yields
`IsLConvergentBlended`. -/
theorem routhHurwitz_blended_finTwo {A : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : 0 < A.trace) (hdet : 0 < A.det) (hrh : A.trace ^ 2 < 16 * A.det) :
    let AC : Matrix (Fin 2) (Fin 2) ℂ := A.map Complex.ofReal
    IsUnit AC ∧ maxAmplificationFactor AC (Real.sqrt A.det) < 1 ∧
      (A.trace ^ 2 ≤ 4 * A.det →
        optimalBlendedXi AC = Real.sqrt A.det ∧
        maxAmplificationFactor AC (optimalBlendedXi AC) < 1 ∧
        IsLConvergentBlended AC (optimalBlendedXi AC)) := by
  intro AC
  have hAC_unit : IsUnit AC := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      show AC.det = (A.det : ℂ) by simp [AC, Matrix.det_fin_two]]
    exact Complex.ofReal_ne_zero.mpr hdet.ne'
  let ξ : ℝ := Real.sqrt A.det
  have hξ : 0 < ξ := Real.sqrt_pos.mpr hdet
  have hξsq : ξ ^ 2 = A.det := Real.sq_sqrt hdet.le
  have hamp_root : ∀ lam ∈ spectrum ℂ AC, ‖lam - (ξ : ℂ)‖ ^ 2 / (2 * ξ * ‖lam‖) < 1 := by
    intro lam hlam
    have hdich := finTwo_spectrum_dichotomy htr hdet hlam
    have hnsq : ‖lam - (ξ : ℂ)‖ ^ 2 = ‖lam‖ ^ 2 - 2 * ξ * lam.re + ξ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hns : ‖lam‖ ^ 2 = lam.re ^ 2 + lam.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
      nlinarith [hns]
    by_cases him0 : lam.im = 0
    · obtain ⟨hlam_re_pos, hreal_poly⟩ := hdich.1 him0
      have hre_eq : lam = (lam.re : ℂ) := Complex.ext rfl (by simp [him0])
      have hlam_norm : ‖lam‖ = lam.re := by
        conv_lhs => rw [hre_eq]
        rw [Complex.norm_real, Real.norm_of_nonneg hlam_re_pos.le]
      rw [hnsq, hlam_norm, div_lt_one (mul_pos (mul_pos two_pos hξ) hlam_re_pos)]
      have hsum_eq : (lam.re + ξ) ^ 2 = lam.re * (A.trace + 2 * ξ) := by
        nlinarith [hreal_poly, hξsq]
      have htr_lt : A.trace < 4 * ξ := by nlinarith [hrh, hξsq]
      nlinarith [hsum_eq, hlam_re_pos]
    · obtain ⟨hre_eq, hnorm_eq⟩ := hdich.2 him0
      rw [hnsq, hnorm_eq, hξsq, div_lt_one (mul_pos (mul_pos two_pos hξ) hξ)]
      nlinarith [hre_eq, htr]
  obtain ⟨lam₀, hlam₀, hlam₀_eq⟩ := (isGreatest_amplification_spectrum hAC_unit hξ).1
  have hamp_lt : maxAmplificationFactor AC ξ < 1 := hlam₀_eq ▸ hamp_root lam₀ hlam₀
  refine ⟨hAC_unit, hamp_lt, fun hdisc ↦ ?_⟩
  have hnorm_all : ∀ lam ∈ spectrum ℂ AC, ‖lam‖ = ξ := fun lam hlam ↦ by
    have hdich := finTwo_spectrum_dichotomy htr hdet hlam
    by_cases him0 : lam.im = 0
    · obtain ⟨hre_pos, hreal_poly⟩ := hdich.1 him0
      have hsq0 : (2 * lam.re - A.trace) ^ 2 = A.trace ^ 2 - 4 * A.det := by
        linear_combination 4 * hreal_poly
      have hdisc0 : A.trace ^ 2 - 4 * A.det = 0 :=
        le_antisymm (sub_nonpos.mpr hdisc) (hsq0 ▸ sq_nonneg _)
      have hre_val : 2 * lam.re = A.trace := by
        nlinarith [sq_eq_zero_iff.mp (by linarith : (2 * lam.re - A.trace) ^ 2 = 0)]
      have hre_eq : lam = (lam.re : ℂ) := Complex.ext rfl (by simp [him0])
      conv_lhs => rw [hre_eq]
      rw [Complex.norm_real, Real.norm_of_nonneg hre_pos.le]
      nlinarith [hdisc0, hre_val, hξsq]
    · exact (hdich.2 him0).2
  have hopt_eq : optimalBlendedXi AC = ξ :=
    optimalBlendedXi_def hAC_unit ▸
      hnorm_all _ (exists_optimal_blended_eigenvalue hAC_unit).choose_spec.1
  refine ⟨hopt_eq, by simpa [hopt_eq] using hamp_lt, ?_⟩
  rw [isLConvergentBlended_iff_maxAmplificationFactor_le_one hAC_unit
    (optimalBlendedXi_pos hAC_unit), hopt_eq]
  exact hamp_lt.le

private lemma localFracIntegral_alpha_one (j : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    localFracIntegral 1 j c = ∫ τ in (0 : ℝ)..c, (fhbvmJacobiPoly 1 j).eval τ := by
  rw [localFracIntegral_eq_intervalIntegral hc, Real.Gamma_one, inv_one, one_mul]
  exact intervalIntegral.integral_congr fun τ _ ↦ by rw [sub_self, Real.rpow_zero, one_mul]

private lemma fhbvmJacobiPoly_alpha_one_one :
    fhbvmJacobiPoly 1 1 = Polynomial.C (Real.sqrt 3) * (Polynomial.C 2 * Polynomial.X - 1) := by
  rw [fhbvmJacobiPoly_def]
  simp only [Nat.cast_one, mul_one, sub_self, Polynomial.jacobiPoly_one]
  norm_num

private lemma integral_unit_cubic (a b c d : ℝ) :
    ∫ x in (0 : ℝ)..1, (a * x ^ 3 + b * x ^ 2 + c * x + d) = a / 4 + b / 3 + c / 2 + d := by
  have h3 : IntervalIntegrable (fun x : ℝ ↦ a * x ^ 3) MeasureTheory.volume 0 1 :=
    ((continuous_pow 3).intervalIntegrable 0 1).const_mul a
  have h2 : IntervalIntegrable (fun x : ℝ ↦ b * x ^ 2) MeasureTheory.volume 0 1 :=
    ((continuous_pow 2).intervalIntegrable 0 1).const_mul b
  have h1 : IntervalIntegrable (fun x : ℝ ↦ c * x) MeasureTheory.volume 0 1 :=
    (continuous_id.intervalIntegrable 0 1).const_mul c
  have h0 : IntervalIntegrable (fun _ : ℝ ↦ d) MeasureTheory.volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  rw [intervalIntegral.integral_add ((h3.add h2).add h1) h0,
    intervalIntegral.integral_add (h3.add h2) h1, intervalIntegral.integral_add h3 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_id]; simp; ring

/-- Exact closed-form evaluation `fhbvmXMatrix 1 k 2 = [[1/2, -√3/6], [√3/6, 0]]` for `2 ≤ k`. -/
theorem fhbvmXMatrix_alpha_one_two {k : ℕ} (hk : 2 ≤ k) :
    fhbvmXMatrix 1 k 2 =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (1 / 2 : ℝ) else -(Real.sqrt 3 / 6))
        else (if j = 0 then Real.sqrt 3 / 6 else 0) := by
  have hP0 : ∀ c : ℝ, (fhbvmJacobiPoly 1 0).eval c = 1 := fun c ↦ by
    rw [fhbvmJacobiPoly_zero one_pos, Polynomial.eval_one]
  have hP1 : ∀ c : ℝ, (fhbvmJacobiPoly 1 1).eval c = Real.sqrt 3 * (2 * c - 1) := fun c ↦ by
    rw [fhbvmJacobiPoly_alpha_one_one]; simp
  have hI0 : ∀ c : ℝ, 0 ≤ c → localFracIntegral 1 0 c = c := fun c hc ↦ by
    rw [localFracIntegral_alpha_one 0 hc]
    simp only [hP0, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  have hI1 : ∀ c : ℝ, 0 ≤ c → localFracIntegral 1 1 c = Real.sqrt 3 * (c ^ 2 - c) := fun c hc ↦ by
    rw [localFracIntegral_alpha_one 1 hc]
    have hint : ∫ τ in (0 : ℝ)..c, (fhbvmJacobiPoly 1 1).eval τ =
        Real.sqrt 3 * ∫ τ in (0 : ℝ)..c, (2 * τ - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ ↦ by rw [hP1 τ]
    have hi2x : ∫ τ in (0 : ℝ)..c, (2 : ℝ) * τ = c ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]; ring
    have h1 : IntervalIntegrable (fun τ : ℝ ↦ (2 : ℝ) * τ) MeasureTheory.volume 0 c :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 c
    have h0 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) MeasureTheory.volume 0 c :=
      continuous_const.intervalIntegrable 0 c
    have hsub : ∫ τ in (0 : ℝ)..c, (2 * τ - 1) =
        (∫ τ in (0 : ℝ)..c, 2 * τ) - ∫ _ in (0 : ℝ)..c, (1 : ℝ) :=
      intervalIntegral.integral_sub h1 h0
    rw [hint, hsub, hi2x, intervalIntegral.integral_const]; simp
  have hquad_cubic (f : Fin k → ℝ) (a b c d : ℝ) (hf : ∀ l : Fin k, f l =
      a * (fhbvmNode 1 k l) ^ 3 + b * (fhbvmNode 1 k l) ^ 2 + c * fhbvmNode 1 k l + d) :
      ∑ l : Fin k, fhbvmQuadWeight 1 k l * f l = a / 4 + b / 3 + c / 2 + d := by
    let q : Polynomial ℝ := Polynomial.C a * Polynomial.X ^ 3 +
      Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X + Polynomial.C d
    have hqdeg : q.degree < (2 * k : ℕ) :=
      (((Polynomial.degree_add_le _ _).trans (max_le ((Polynomial.degree_add_le _ _).trans
        (max_le ((Polynomial.degree_add_le _ _).trans (max_le (Polynomial.degree_C_mul_X_pow_le 3 a)
          ((Polynomial.degree_C_mul_X_pow_le 2 b).trans (by norm_num))))
          ((Polynomial.degree_C_mul_X_le c).trans (by norm_num))))
        (Polynomial.degree_C_le.trans (by simp))))).trans_lt
          (WithBot.coe_lt_coe.mpr (by omega : 3 < 2 * k))
    have hq := integral_fhbvmWeight_mul_eq_sum_fhbvmQuadWeight one_pos hqdeg
    rw [intervalIntegral.integral_congr fun x _ ↦ by rw [fhbvmWeight_one_left, one_mul]] at hq
    rw [Finset.sum_congr rfl fun l _ ↦ by rw [hf l]]
    simpa [q, integral_unit_cubic] using hq.symm
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  ext i j; rw [fhbvmXMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Fin.isValue] <;> simp_rw [mul_assoc]
  · rw [hquad_cubic _ 0 0 1 0
      (fun l ↦ by rw [hP0, one_mul, hI0 _ (fhbvmNode_mem_Ioo one_pos l).1.le]; ring)]; norm_num
  · rw [hquad_cubic _ 0 (Real.sqrt 3) (-Real.sqrt 3) 0
      (fun l ↦ by rw [hP0, one_mul, hI1 _ (fhbvmNode_mem_Ioo one_pos l).1.le]; ring)]
    simp; ring
  · rw [hquad_cubic _ 0 (2 * Real.sqrt 3) (-Real.sqrt 3) 0
      (fun l ↦ by rw [hP1, hI0 _ (fhbvmNode_mem_Ioo one_pos l).1.le]; ring)]
    simp; ring
  · rw [hquad_cubic _ 6 (-9) 3 0 (fun l ↦ by
      rw [hP1, hI1 _ (fhbvmNode_mem_Ioo one_pos l).1.le]
      calc Real.sqrt 3 * (2 * fhbvmNode 1 k l - 1) *
            (Real.sqrt 3 * (fhbvmNode 1 k l ^ 2 - fhbvmNode 1 k l))
          = (Real.sqrt 3 * Real.sqrt 3) *
              ((2 * fhbvmNode 1 k l - 1) * (fhbvmNode 1 k l ^ 2 - fhbvmNode 1 k l)) := by ring
        _ = 6 * fhbvmNode 1 k l ^ 3 + (-9) * fhbvmNode 1 k l ^ 2 + 3 * fhbvmNode 1 k l + 0 := by
            rw [h3]; ring)]; norm_num

/-- **Classical 2-stage `FHBVM(k, 2)` (`α = 1`, `2 ≤ k`) `L`-convergence witness**. -/
theorem isLConvergentBlended_fhbvmXMatrix_alpha_one_two {k : ℕ} (hk : 2 ≤ k) :
    let X : Matrix (Fin 2) (Fin 2) ℂ := (fhbvmXMatrix 1 k 2).map Complex.ofReal
    IsUnit X ∧ optimalBlendedXi X = Real.sqrt (1 / 12 : ℝ) ∧
      maxAmplificationFactor X (optimalBlendedXi X) < 1 ∧
      IsLConvergentBlended X (optimalBlendedXi X) := by
  intro X; have hXeq := fhbvmXMatrix_alpha_one_two hk
  have htr : (fhbvmXMatrix 1 k 2).trace = (1 / 2 : ℝ) := by
    rw [Matrix.trace_fin_two, hXeq]; norm_num
  have hdet : (fhbvmXMatrix 1 k 2).det = (1 / 12 : ℝ) := by
    rw [Matrix.det_fin_two, hXeq]; simp only [Matrix.of_apply, ↓reduceIte, Fin.isValue, one_ne_zero]
    linarith [show (1 / 2 : ℝ) * 0 - -(Real.sqrt 3 / 6) * (Real.sqrt 3 / 6) =
      (Real.sqrt 3 * Real.sqrt 3) / 36 by ring, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  obtain ⟨hU, _, hopt⟩ := routhHurwitz_blended_finTwo (A := fhbvmXMatrix 1 k 2)
    (by rw [htr]; norm_num) (by rw [hdet]; norm_num) (by rw [htr, hdet]; norm_num)
  obtain ⟨hopt_xi, hamp, hL⟩ := hopt (by rw [htr, hdet]; norm_num)
  exact ⟨hU, hdet ▸ hopt_xi, hamp, hL⟩

private lemma fhbvmJacobiPoly_half_one :
    fhbvmJacobiPoly (1 / 2) 1 =
      Polynomial.C (Real.sqrt 5) * (Polynomial.C (3 / 2 : ℝ) * Polynomial.X - 1) := by
  rw [fhbvmJacobiPoly_def,
    show (2 * ((1 : ℕ) : ℝ) + (1 / 2 : ℝ)) / (1 / 2 : ℝ) = 5 by norm_num,
    Polynomial.jacobiPoly_one]
  congr 1; simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp]
  rw [show (1 / 2 - 1 + 0 + 2 : ℝ) / 2 = 3 / 4 by norm_num,
    show (1 / 2 - 1 - 0 : ℝ) / 2 = -(1 / 4) by norm_num]
  have hc_mul : Polynomial.C (3 / 4 : ℝ) * Polynomial.C (2 : ℝ) = Polynomial.C (3 / 2 : ℝ) := by
    rw [← map_mul]; norm_num
  have hc_sub : -(Polynomial.C (3 / 4 : ℝ) * 1) + Polynomial.C (-(1 / 4 : ℝ)) = (-1 : ℝ[X]) := by
    rw [mul_one, ← map_neg, ← map_add]; norm_num
  linear_combination Polynomial.X * hc_mul + hc_sub

private lemma fhbvmNode_half_two_quad (i : Fin 2) :
    35 * (fhbvmNode (1 / 2) 2 i) ^ 2 - 40 * fhbvmNode (1 / 2) 2 i + 8 = 0 := by
  have hch1 : Ring.choose ((1 / 2 - 1 : ℝ) + 2) 1 = 3 / 2 := by rw [Ring.choose_one_right]; norm_num
  have hch2 : Ring.choose ((1 / 2 - 1 : ℝ) + 2) 2 = 3 / 8 := by
    have hm := Ring.descPochhammer_eq_factorial_smul_choose ((1 / 2 - 1 : ℝ) + 2) 2
    rw [show (1 / 2 - 1 : ℝ) + 2 = (3 / 2 : ℝ) by norm_num, descPochhammer_succ_right,
      descPochhammer_one, Polynomial.smeval_mul, Polynomial.smeval_X, Polynomial.smeval_sub,
      Polynomial.smeval_X] at hm
    simp only [smeval_one, Nat.cast_one, npow_one, Nat.factorial_two, nsmul_eq_mul,
      Nat.cast_ofNat] at hm
    linarith
  have hch2_self : Ring.choose ((0 : ℝ) + 2) 2 = 1 := by
    rw [zero_add, ← Nat.cast_ofNat (n := 2), Ring.choose_natCast]; simp
  have hroot : (Polynomial.jacobiPoly ℝ (1 / 2 - 1) 0 2).eval
      (2 * fhbvmNode (1 / 2) 2 i - 1) = 0 := by
    rw [show 2 * fhbvmNode (1 / 2) 2 i - 1 = Polynomial.jacobiZero (1 / 2 - 1) 0 2 i by
      rw [fhbvmNode_def]; ring]
    exact Polynomial.eval_jacobiZero (by norm_num) neg_one_lt_zero 2 i
  rw [Polynomial.jacobiPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hroot
  simp only [Nat.cast_ofNat, Nat.sub_zero, Nat.sub_self, pow_zero, mul_one,
    Ring.choose_zero_right, show 2 - 1 = 1 by rfl, pow_one, hch1, hch2, zero_add,
    Ring.choose_one_right, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one] at hroot
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Ring.choose_natCast] at hroot
  simp at hroot; linarith

private lemma fhbvmNode_half_two_sum_prod :
    fhbvmNode (1 / 2) 2 0 + fhbvmNode (1 / 2) 2 1 = 8 / 7 ∧
      fhbvmNode (1 / 2) 2 0 * fhbvmNode (1 / 2) 2 1 = 8 / 35 := by
  set c0 := fhbvmNode (1 / 2) 2 0; set c1 := fhbvmNode (1 / 2) 2 1
  have hne : c0 - c1 ≠ 0 :=
    (sub_lt_zero.mpr (strictMono_fhbvmNode (by norm_num : (0 : ℝ) < 1 / 2) 2 Fin.zero_lt_one)).ne
  have h0 := fhbvmNode_half_two_quad 0; have h1 := fhbvmNode_half_two_quad 1
  have hdiff : (c0 - c1) * (35 * (c0 + c1) - 40) = 0 := by linarith
  have hsum : c0 + c1 = 8 / 7 := by linarith [(mul_eq_zero.mp hdiff).resolve_left hne]
  exact ⟨hsum, by nlinarith [hsum, h0]⟩

private lemma fhbvmQuadWeight_half_two_eq (i : Fin 2) :
    fhbvmQuadWeight (1 / 2) 2 i = (35 / 72 : ℝ) * fhbvmNode (1 / 2) 2 i + 2 / 9 := by
  have hmom1_val : ∫ c in (0 : ℝ)..1, fhbvmWeight (1 / 2) c * c = 2 / 3 := by
    have h0 : ∫ c in (0 : ℝ)..1, fhbvmWeight (1 / 2) c *
        (fhbvmJacobiPoly (1 / 2) 1).eval c = 0 := by
      simpa [fhbvmJacobiPoly_zero (by norm_num : (0 : ℝ) < 1 / 2)] using
        integral_fhbvmWeight_mul_fhbvmJacobiPoly (by norm_num : (0 : ℝ) < 1 / 2) 0 1
    have hi1 : IntervalIntegrable (fun c : ℝ ↦ fhbvmWeight (1 / 2) c * c)
        MeasureTheory.volume 0 1 := by
      simpa using intervalIntegrable_fhbvmWeight_mul (by norm_num : (0 : ℝ) < 1 / 2)
        (f := id) continuousOn_id
    have hlin : ∫ c in (0 : ℝ)..1, fhbvmWeight (1 / 2) c * (Real.sqrt 5 * (3 / 2 * c - 1)) =
        Real.sqrt 5 * (3 / 2 * (∫ c in (0 : ℝ)..1, fhbvmWeight (1 / 2) c * c) -
          ∫ c in (0 : ℝ)..1, fhbvmWeight (1 / 2) c) := by
      rw [show (fun c : ℝ ↦ fhbvmWeight (1 / 2) c * (Real.sqrt 5 * (3 / 2 * c - 1))) =
          fun c : ℝ ↦ Real.sqrt 5 * ((3 / 2 : ℝ) * (fhbvmWeight (1 / 2) c * c) -
            fhbvmWeight (1 / 2) c) by ext c; ring, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hi1.const_mul _)
          (intervalIntegrable_fhbvmWeight (by norm_num : (0 : ℝ) < 1 / 2)),
        intervalIntegral.integral_const_mul]
    rw [fhbvmJacobiPoly_half_one] at h0
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one] at h0
    rw [hlin, integral_fhbvmWeight (by norm_num : (0 : ℝ) < 1 / 2)] at h0
    linarith [(mul_eq_zero.mp h0).resolve_left (Real.sqrt_pos.mpr (by norm_num)).ne']
  set c0 := fhbvmNode (1 / 2) 2 0; set c1 := fhbvmNode (1 / 2) 2 1
  set b0 := fhbvmQuadWeight (1 / 2) 2 0; set b1 := fhbvmQuadWeight (1 / 2) 2 1
  have hsum_w : b0 + b1 = 1 := by
    have hs := sum_fhbvmQuadWeight (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : 0 < 2)
    rwa [Fin.sum_univ_two] at hs
  have hmom1 : b0 * c0 + b1 * c1 = 2 / 3 := by
    have hq := integral_fhbvmWeight_mul_eq_sum_fhbvmQuadWeight (by norm_num : (0 : ℝ) < 1 / 2)
      (k := 2) (p := Polynomial.X) (by rw [Polynomial.degree_X]; norm_num)
    rw [Fin.sum_univ_two] at hq; simp only [Polynomial.eval_X] at hq
    exact hq.symm.trans hmom1_val
  obtain ⟨hc_sum, _⟩ := fhbvmNode_half_two_sum_prod; have hq0 := fhbvmNode_half_two_quad 0
  have hb0 : b0 = (35 / 72 : ℝ) * c0 + 2 / 9 := by
    have hlin : (c0 - c1) * (b0 - ((35 / 72 : ℝ) * c0 + 2 / 9)) = 0 := by
      have hb1_eq : b1 = 1 - b0 := by linarith
      have hc1_eq : c1 = 8 / 7 - c0 := by linarith
      rw [hc1_eq]; rw [hb1_eq, hc1_eq] at hmom1; linear_combination hmom1 - (1 / 36 : ℝ) * hq0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left
      (sub_lt_zero.mpr (strictMono_fhbvmNode (by norm_num : (0 : ℝ) < 1 / 2) 2 Fin.zero_lt_one)).ne)
  fin_cases i
  · exact hb0
  · change b1 = (35 / 72 : ℝ) * c1 + 2 / 9; linarith

private lemma localFracIntegral_half_zero {c : ℝ} (hc : 0 ≤ c) :
    localFracIntegral (1 / 2) 0 c = (2 / Real.sqrt Real.pi) * Real.sqrt c := by
  rw [localFracIntegral_zero_index (by norm_num : (0 : ℝ) < 1 / 2) hc,
    show (1 / 2 : ℝ) + 1 = 1 / 2 + 1 by rfl, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

private lemma localFracIntegral_half_one {c : ℝ} (hc : 0 ≤ c) :
    localFracIntegral (1 / 2) 1 c =
      (2 * Real.sqrt 5 / Real.sqrt Real.pi) * (c * Real.sqrt c - Real.sqrt c) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [localFracIntegral_zero_right]
  · have hrl_id : MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 (fun τ ↦ τ) c =
        (4 / (3 * Real.sqrt Real.pi)) * (c * Real.sqrt c) := by
      have hsub := MeasureTheory.riemannLiouvilleIntegral_sub_rpow (a := 0) (α := 1 / 2) (β := 1)
        (by norm_num) (by norm_num) hc_pos
      rw [show (fun τ : ℝ ↦ (τ - 0) ^ (1 : ℝ)) = fun τ : ℝ ↦ τ by ext τ; simp] at hsub
      rw [hsub, sub_zero, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one,
        show (1 / 2 : ℝ) + 1 + 1 = (1 / 2 + 1) + 1 by ring, Real.Gamma_add_one (by norm_num),
        show (1 / 2 : ℝ) + 1 = 1 / 2 + 1 by rfl, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq, show c ^ (1 / 2 + 1 : ℝ) = c * Real.sqrt c by
          rw [Real.rpow_add hc_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]; ring]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; ring
    rw [localFracIntegral_def, fhbvmJacobiPoly_half_one]
    have hfun : (fun τ : ℝ ↦ (Polynomial.C (Real.sqrt 5) *
        (Polynomial.C (3 / 2 : ℝ) * Polynomial.X - 1)).eval τ) =
        Real.sqrt 5 • ((3 / 2 : ℝ) • (fun τ : ℝ ↦ τ) - (fun _ : ℝ ↦ (1 : ℝ))) := by ext τ; simp
    have hcont1 : Continuous (fun τ : ℝ ↦ (3 / 2 : ℝ) * τ) := continuous_const.mul continuous_id
    have hint1 : MeasureTheory.RiemannLiouvilleIntegrable (1 / 2) 0 ((3 / 2 : ℝ) • fun τ : ℝ ↦ τ)
        c := MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (by norm_num) hcont1.continuousOn
    have hint2 : MeasureTheory.RiemannLiouvilleIntegrable (1 / 2) 0 (fun _ : ℝ ↦ (1 : ℝ)) c :=
      MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (by norm_num) continuousOn_const
    rw [hfun, MeasureTheory.riemannLiouvilleIntegral_const_smul,
      MeasureTheory.riemannLiouvilleIntegral_sub hint1 hint2,
      MeasureTheory.riemannLiouvilleIntegral_const_smul,
      MeasureTheory.riemannLiouvilleIntegral_const (by norm_num : (0 : ℝ) < 1 / 2) hc_pos.le 1,
      sub_zero, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, hrl_id,
      show (1 / 2 : ℝ) + 1 = 1 / 2 + 1 by rfl, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; ring

/-- **Genuine fractional 2-stage `FHBVM(2, 2)` (`α = 1 / 2`) `L`-convergence witness**. -/
theorem isLConvergentBlended_fhbvmXMatrix_half_two_two :
    let X : Matrix (Fin 2) (Fin 2) ℂ := (fhbvmXMatrix (1 / 2) 2 2).map Complex.ofReal
    IsUnit X ∧ 0 < optimalBlendedXi X ∧
      maxAmplificationFactor X (optimalBlendedXi X) < 1 ∧
      IsLConvergentBlended X (optimalBlendedXi X) := by
  intro X; have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  set c0 := fhbvmNode (1 / 2) 2 0; set c1 := fhbvmNode (1 / 2) 2 1
  set b0 := fhbvmQuadWeight (1 / 2) 2 0; set b1 := fhbvmQuadWeight (1 / 2) 2 1
  have hc0_pos := (fhbvmNode_mem_Ioo hhalf (0 : Fin 2)).1
  have hc1_pos := (fhbvmNode_mem_Ioo hhalf (1 : Fin 2)).1
  obtain ⟨hc_sum, hc_prod⟩ := fhbvmNode_half_two_sum_prod
  have hpi_pos := Real.sqrt_pos.mpr Real.pi_pos
  have hsq5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hq0 := fhbvmNode_half_two_quad 0; have hq1 := fhbvmNode_half_two_quad 1
  have hb0_eq : b0 = (35 / 72 : ℝ) * c0 + 2 / 9 := fhbvmQuadWeight_half_two_eq 0
  have hb1_eq : b1 = (35 / 72 : ℝ) * c1 + 2 / 9 := fhbvmQuadWeight_half_two_eq 1
  have hX_det : (fhbvmXMatrix (1 / 2) 2 2).det = (8 / (3 * Real.pi)) * Real.sqrt (8 / 35 : ℝ) := by
    rw [fhbvmXMatrix_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hdP : (fhbvmBasisMatrix (1 / 2) 2 2).det = (3 * Real.sqrt 5 / 2) * (c1 - c0) := by
      rw [Matrix.det_fin_two]; simp only [fhbvmBasisMatrix_apply, Fin.val_zero, Fin.val_one,
        fhbvmJacobiPoly_zero hhalf, Polynomial.eval_one, fhbvmJacobiPoly_half_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]; ring
    have hdO : (fhbvmOmegaMatrix (1 / 2) 2).det = 49 / 216 := by
      rw [fhbvmOmegaMatrix_def, Matrix.det_diagonal, Fin.prod_univ_two]
      change b0 * b1 = 49 / 216; rw [hb0_eq, hb1_eq]
      linear_combination (1225 / 5184 : ℝ) * hc_prod + (35 / 324 : ℝ) * hc_sum
    have hdI : (fhbvmIntegralMatrix (1 / 2) 2 2).det =
        (4 * Real.sqrt 5 / Real.pi) * Real.sqrt (c0 * c1) * (c1 - c0) := by
      rw [Matrix.det_fin_two]; simp only [fhbvmIntegralMatrix_apply, Fin.val_zero, Fin.val_one]
      rw [localFracIntegral_half_zero hc0_pos.le, localFracIntegral_half_zero hc1_pos.le,
        localFracIntegral_half_one hc0_pos.le, localFracIntegral_half_one hc1_pos.le,
        show (2 / Real.sqrt Real.pi * Real.sqrt c0) *
            (2 * Real.sqrt 5 / Real.sqrt Real.pi * (c1 * Real.sqrt c1 - Real.sqrt c1)) -
          (2 * Real.sqrt 5 / Real.sqrt Real.pi * (c0 * Real.sqrt c0 - Real.sqrt c0)) *
            (2 / Real.sqrt Real.pi * Real.sqrt c1) =
          (4 * Real.sqrt 5 / (Real.sqrt Real.pi * Real.sqrt Real.pi)) *
            (Real.sqrt c0 * Real.sqrt c1) * (c1 - c0) by ring,
        Real.mul_self_sqrt Real.pi_pos.le, ← Real.sqrt_mul hc0_pos.le c1]
    have hcdiff : (c1 - c0) ^ 2 = 96 / 245 := by nlinarith [hc_sum, hc_prod]
    rw [hdP, hdO, hdI, hc_prod, show (3 * Real.sqrt 5 / 2 * (c1 - c0)) * (49 / 216) *
      (4 * Real.sqrt 5 / Real.pi * Real.sqrt (8 / 35) * (c1 - c0)) =
      (49 / 36) * (Real.sqrt 5 * Real.sqrt 5) * (c1 - c0) ^ 2 / Real.pi * Real.sqrt (8 / 35)
      by ring, hsq5, hcdiff]; ring
  let r0 : ℝ := 25 / 18 - (35 / 36) * c0; let r1 : ℝ := 25 / 18 - (35 / 36) * c1
  have hr0_pos : 0 < r0 := by dsimp [r0]; linarith [(fhbvmNode_mem_Ioo hhalf (0 : Fin 2)).2]
  have hr1_pos : 0 < r1 := by dsimp [r1]; linarith [(fhbvmNode_mem_Ioo hhalf (1 : Fin 2)).2]
  have htr_eq : (fhbvmXMatrix (1 / 2) 2 2).trace =
      (2 / Real.sqrt Real.pi) * (r0 * Real.sqrt c0 + r1 * Real.sqrt c1) := by
    rw [Matrix.trace_fin_two, fhbvmXMatrix_apply, fhbvmXMatrix_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, fhbvmJacobiPoly_zero hhalf, Polynomial.eval_one, mul_one,
      fhbvmJacobiPoly_half_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, localFracIntegral_half_zero hc0_pos.le,
      localFracIntegral_half_zero hc1_pos.le, localFracIntegral_half_one hc0_pos.le,
      localFracIntegral_half_one hc1_pos.le]
    have hu0 : b0 + b0 * (5 * ((3 / 2 * c0 - 1) * (c0 - 1))) = r0 := by
      rw [hb0_eq]; dsimp [r0]; linear_combination ((5 / 48 : ℝ) * c0 - 1 / 144) * hq0
    have hu1 : b1 + b1 * (5 * ((3 / 2 * c1 - 1) * (c1 - 1))) = r1 := by
      rw [hb1_eq]; dsimp [r1]; linear_combination ((5 / 48 : ℝ) * c1 - 1 / 144) * hq1
    rw [show b0 * (2 / Real.sqrt Real.pi * Real.sqrt c0) +
          b1 * (2 / Real.sqrt Real.pi * Real.sqrt c1) +
          (b0 * (Real.sqrt 5 * (3 / 2 * c0 - 1)) *
              (2 * Real.sqrt 5 / Real.sqrt Real.pi * (c0 * Real.sqrt c0 - Real.sqrt c0)) +
            b1 * (Real.sqrt 5 * (3 / 2 * c1 - 1)) *
              (2 * Real.sqrt 5 / Real.sqrt Real.pi * (c1 * Real.sqrt c1 - Real.sqrt c1))) =
        (2 / Real.sqrt Real.pi) *
          ((b0 + b0 * ((Real.sqrt 5 * Real.sqrt 5) * ((3 / 2 * c0 - 1) * (c0 - 1)))) *
              Real.sqrt c0 +
            (b1 + b1 * ((Real.sqrt 5 * Real.sqrt 5) * ((3 / 2 * c1 - 1) * (c1 - 1)))) *
              Real.sqrt c1) by ring, hsq5, hu0, hu1]
  have htr_pos : 0 < (fhbvmXMatrix (1 / 2) 2 2).trace := htr_eq ▸ mul_pos (div_pos two_pos hpi_pos)
    (add_pos (mul_pos hr0_pos (Real.sqrt_pos.mpr hc0_pos))
      (mul_pos hr1_pos (Real.sqrt_pos.mpr hc1_pos)))
  have hdet_pos : 0 < (fhbvmXMatrix (1 / 2) 2 2).det := hX_det ▸ mul_pos
    (div_pos (by norm_num) (mul_pos (by norm_num) Real.pi_pos)) (Real.sqrt_pos.mpr (by norm_num))
  have hdisc_le : (fhbvmXMatrix (1 / 2) 2 2).trace ^ 2 ≤ 4 * (fhbvmXMatrix (1 / 2) 2 2).det := by
    have hlin_c (c : ℝ) (hc : 35 * c ^ 2 - 40 * c + 8 = 0) :
        (25 / 18 - 35 / 36 * c) ^ 2 * c = -(5 / 36) * c + 10 / 27 := by
      linear_combination ((35 / 1296 : ℝ) * c - 5 / 108) * hc
    have hsum_sq : r0 ^ 2 * c0 + r1 ^ 2 * c1 = 110 / 189 := by
      dsimp [r0, r1]; rw [hlin_c c0 hq0, hlin_c c1 hq1]; linarith [hc_sum]
    have hcross : 2 * r0 * r1 = 65 / 54 := by
      dsimp [r0, r1]; linear_combination (2 * (35 / 36) ^ 2 : ℝ) * hc_prod -
        (2 * (25 / 18) * (35 / 36) : ℝ) * hc_sum
    have hsq_sum : (r0 * Real.sqrt c0 + r1 * Real.sqrt c1) ^ 2 =
        (110 / 189 : ℝ) + (65 / 54) * Real.sqrt (8 / 35) := by
      rw [show (r0 * Real.sqrt c0 + r1 * Real.sqrt c1) ^ 2 =
          r0 ^ 2 * Real.sqrt c0 ^ 2 + r1 ^ 2 * Real.sqrt c1 ^ 2 +
            (2 * r0 * r1) * (Real.sqrt c0 * Real.sqrt c1) by ring, Real.sq_sqrt hc0_pos.le,
        Real.sq_sqrt hc1_pos.le, ← Real.sqrt_mul hc0_pos.le c1, hc_prod, hsum_sq, hcross]
    rw [htr_eq, hX_det, mul_pow, div_pow, Real.sq_sqrt Real.pi_pos.le, hsq_sum]
    have hinner : (110 / 189 : ℝ) + (65 / 54) * Real.sqrt (8 / 35) ≤
        (8 / 3 : ℝ) * Real.sqrt (8 / 35) := by
      linarith [Real.le_sqrt_of_sq_le (by norm_num : (2 / 5 : ℝ) ^ 2 ≤ 8 / 35)]
    calc (2 ^ 2 / Real.pi) * ((110 / 189 : ℝ) + (65 / 54) * Real.sqrt (8 / 35))
        ≤ (4 / Real.pi) * ((8 / 3 : ℝ) * Real.sqrt (8 / 35)) := by
          simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
            mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = 4 * ((8 / (3 * Real.pi)) * Real.sqrt (8 / 35)) := by ring
  obtain ⟨hU, _, hopt⟩ := routhHurwitz_blended_finTwo htr_pos hdet_pos (by linarith)
  obtain ⟨_, hamp, hL⟩ := hopt hdisc_le; exact ⟨hU, optimalBlendedXi_pos hU, hamp, hL⟩

end NonlinearMatrixAndWitnesses

end Papers.arxiv_2403_04916
