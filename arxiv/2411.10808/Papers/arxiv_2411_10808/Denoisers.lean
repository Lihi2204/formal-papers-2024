module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arghya Sinha, Kunal N. Chaudhury, "FISTA
   Iterates Converge Linearly for Denoiser-Driven Regularization", arXiv:2411.10808,
   https://arxiv.org/abs/2411.10808. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Papers.arxiv_2411_10808.SpectralOperators

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Kernel Denoisers, Imaging Forward Models, and Admissibility

This module formalizes under standard Lean axioms the non-local means (`NLM`) and doubly
stochastic symmetric (`DSG-NLM`) kernel denoisers, Gaussian patch-affinity kernels, standard linear
imaging forward operators (inpainting, deblurring, superresolution), verification of the
range-nullspace admissibility condition, and an explicit counterexample at `\theta = 0` for the
RED iteration operator from Sinha and Chaudhury (`arXiv:2411.10808v1`).

## Main declarations

* `Papers.arxiv_2411_10808.nlmDegreeVec`, `Papers.arxiv_2411_10808.nlmDegreeMatrix`,
  `Papers.arxiv_2411_10808.nlmDenoiser`, `Papers.arxiv_2411_10808.nlmSymNormalizedKernel`,
  `Papers.arxiv_2411_10808.dsgHatOne`, `Papers.arxiv_2411_10808.dsgNlmDenoiser`: the `NLM`
  and `DSG-NLM` kernel denoisers and degree-scaling matrices.
* `Papers.arxiv_2411_10808.gaussianPatchAffinity`,
  `Papers.arxiv_2411_10808.gaussianNlmKernel`,
  `Papers.arxiv_2411_10808.posSemidef_gaussianPatchAffinity`,
  `Papers.arxiv_2411_10808.gaussianNlmKernel_properties`: Gaussian patch-affinity kernels and
  verification of positive semidefiniteness, irreducibility, and diagonal positivity.
* `Papers.arxiv_2411_10808.kernelDenoiser_properties`,
  `Papers.arxiv_2411_10808.fixedPointSubspace_nlmDenoiser`,
  `Papers.arxiv_2411_10808.fixedPointSubspace_dsgNlmDenoiser`,
  `Papers.arxiv_2411_10808.fixedPointSubspace_nlmSymNormalizedKernel`: stochasticity,
  irreducibility, spectral inclusion in `[0, 1]`, and Perron--Frobenius fixed-point subspaces.
* `Papers.arxiv_2411_10808.IsInpaintingOp`, `Papers.arxiv_2411_10808.IsDeblurringOp`,
  `Papers.arxiv_2411_10808.IsSuperresolutionOp`,
  `Papers.arxiv_2411_10808.IsImagingForwardOp`,
  `Papers.arxiv_2411_10808.isAdmissibleDenoiser_nlmDenoiser`,
  `Papers.arxiv_2411_10808.isAdmissibleDenoiser_dsgNlmDenoiser`: imaging forward operators and
  admissibility of `NLM` and `DSG-NLM`.
* `Papers.arxiv_2411_10808.inpaintingCounterexampleKernel`,
  `Papers.arxiv_2411_10808.inpaintingCounterexampleDenoiser`,
  `Papers.arxiv_2411_10808.inpaintingCounterexampleOp`,
  `Papers.arxiv_2411_10808.not_complexSpectrum_redOperator_zero_subset_Ico`: counterexample at
  `\theta = 0` showing `1 \in \sigma(P_{\mu, 0})`.

## Source correspondence

* Equation (2.2) (`\label{kernel}`, lines 302–306 & 327): `gaussianPatchAffinity`,
  `gaussianNlmKernel`, `posSemidef_gaussianPatchAffinity`, `gaussianNlmKernel_properties`.
* Equations (2.3)–(2.4) (`\label{NLM}`, lines 307–316): `nlmDegreeVec`,
  `nlmDegreeMatrix`, `nlmDenoiser`, `nlmInvSqrtDegreeMatrix`, `nlmSqrtDegreeMatrix`,
  `nlmSymNormalizedKernel`, `dsgHatOne`, `dsgNlmDenoiser`.
* Proposition 2.1 (`\label{assumpK}`, lines 321–325):
  `kernelDenoiser_properties`, `fixedPointSubspace_nlmDenoiser`,
  `fixedPointSubspace_dsgNlmDenoiser`.
* Proposition 2.2 (`\label{verification-of-rnp}`, lines 329–336): `IsInpaintingOp`,
  `IsDeblurringOp`, `IsSuperresolutionOp`, `IsImagingForwardOp`,
  `isAdmissibleDenoiser_nlmDenoiser`, `isAdmissibleDenoiser_dsgNlmDenoiser`.

## Formalization Notes

* In `\label{lemma2}` (`manuscript.tex`, line 475), the source claims
  `\sigma(P_{\mu,\theta}) \subset [0, 1)` for `\theta \in [0, 1]`. At `\theta = 0`,
  `inpaintingCounterexampleDenoiser` and `inpaintingCounterexampleOp` satisfy every standing
  assumption (symmetric admissible `DSG-NLM` denoiser from a positive definite irreducible kernel
  and an inpainting sampling operator), yet `1` lies in `complexSpectrum (redOperator _ _ 1 0)`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2411_10808

/-! ### Kernel Denoisers: NLM, Normalized Kernel, and DSG-NLM -/

/-- The row-sum degree vector `K *ᵥ 1` of an `n × n` kernel matrix `K`. -/
noncomputable def nlmDegreeVec {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  K *ᵥ 1

/-- Definitional characterization of `nlmDegreeVec`. -/
theorem nlmDegreeVec_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    nlmDegreeVec K = K *ᵥ 1 := rfl

/-- Coordinate formula for `nlmDegreeVec` as the row sum of `K`. -/
@[simp, grind =]
theorem nlmDegreeVec_apply {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    nlmDegreeVec K i = ∑ j : Fin n, K i j := by
  simp [nlmDegreeVec_def, Matrix.mulVec, dotProduct]

/-- The diagonal degree matrix `\mathrm{diag}(K \mathbf{1})` associated with `K`. -/
noncomputable def nlmDegreeMatrix {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (nlmDegreeVec K)

/-- Definitional characterization of `nlmDegreeMatrix`. -/
theorem nlmDegreeMatrix_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    nlmDegreeMatrix K = Matrix.diagonal (nlmDegreeVec K) := rfl

/-- Symmetry of `nlmDegreeMatrix K`. -/
theorem isSymm_nlmDegreeMatrix {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    (nlmDegreeMatrix K).IsSymm :=
  Matrix.isSymm_diagonal _

/-- The non-local means kernel denoiser `D⁻¹ * K`. -/
noncomputable def nlmDenoiser {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (nlmDegreeMatrix K)⁻¹ * K

/-- Definitional characterization of `nlmDenoiser`. -/
theorem nlmDenoiser_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    nlmDenoiser K = (nlmDegreeMatrix K)⁻¹ * K := rfl

/-- The diagonal inverse-square-root degree matrix `D^{-1/2}`. -/
noncomputable def nlmInvSqrtDegreeMatrix {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ (Real.sqrt (nlmDegreeVec K i))⁻¹)

/-- Definitional characterization of `nlmInvSqrtDegreeMatrix`. -/
theorem nlmInvSqrtDegreeMatrix_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    nlmInvSqrtDegreeMatrix K = Matrix.diagonal (fun i ↦ (Real.sqrt (nlmDegreeVec K i))⁻¹) := rfl

/-- Symmetry of `nlmInvSqrtDegreeMatrix K`. -/
theorem isSymm_nlmInvSqrtDegreeMatrix {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    (nlmInvSqrtDegreeMatrix K).IsSymm :=
  Matrix.isSymm_diagonal _

/-- The diagonal square-root degree matrix `D^{1/2}`. -/
noncomputable def nlmSqrtDegreeMatrix {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ Real.sqrt (nlmDegreeVec K i))

/-- Definitional characterization of `nlmSqrtDegreeMatrix`. -/
theorem nlmSqrtDegreeMatrix_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    nlmSqrtDegreeMatrix K = Matrix.diagonal (fun i ↦ Real.sqrt (nlmDegreeVec K i)) := rfl

/-- Symmetry of `nlmSqrtDegreeMatrix K`. -/
theorem isSymm_nlmSqrtDegreeMatrix {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    (nlmSqrtDegreeMatrix K).IsSymm :=
  Matrix.isSymm_diagonal _

/-- The symmetrically normalized kernel `W_s = D^{-1/2} * K * D^{-1/2}`. -/
noncomputable def nlmSymNormalizedKernel {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  nlmInvSqrtDegreeMatrix K * K * nlmInvSqrtDegreeMatrix K

/-- Definitional characterization of `nlmSymNormalizedKernel`. -/
theorem nlmSymNormalizedKernel_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    nlmSymNormalizedKernel K = nlmInvSqrtDegreeMatrix K * K * nlmInvSqrtDegreeMatrix K := rfl

/-- Entrywise formula for `nlmSymNormalizedKernel`. -/
theorem nlmSymNormalizedKernel_apply {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    nlmSymNormalizedKernel K i j =
      (Real.sqrt (nlmDegreeVec K i))⁻¹ * K i j * (Real.sqrt (nlmDegreeVec K j))⁻¹ := by
  simp [nlmSymNormalizedKernel_def, nlmInvSqrtDegreeMatrix_def, Matrix.diagonal_mul,
    Matrix.mul_diagonal]

/-- When `K` is symmetric, `nlmSymNormalizedKernel K` is symmetric. -/
theorem isSymm_nlmSymNormalizedKernel {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsSymm) :
    (nlmSymNormalizedKernel K).IsSymm := by
  rw [nlmSymNormalizedKernel_def, Matrix.IsSymm]
  simp only [Matrix.transpose_mul, (isSymm_nlmInvSqrtDegreeMatrix K).eq, hK.eq, Matrix.mul_assoc]

/-- When `K` is positive semidefinite, `nlmSymNormalizedKernel K` is positive semidefinite. -/
theorem posSemidef_nlmSymNormalizedKernel {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) :
    (nlmSymNormalizedKernel K).PosSemidef := by
  rw [nlmSymNormalizedKernel_def]
  have hH : (nlmInvSqrtDegreeMatrix K)ᴴ = nlmInvSqrtDegreeMatrix K :=
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_nlmInvSqrtDegreeMatrix K)).eq
  simpa only [hH] using hK.conjTranspose_mul_mul_same (nlmInvSqrtDegreeMatrix K)

section PositiveDegrees

variable {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hd : ∀ i, 0 < nlmDegreeVec K i)
include hd

/-- When all degrees are positive, `D^{1/2} * D^{-1/2} = 1`. -/
theorem nlmSqrtDegreeMatrix_mul_invSqrt :
    nlmSqrtDegreeMatrix K * nlmInvSqrtDegreeMatrix K = 1 := by
  rw [nlmSqrtDegreeMatrix_def, nlmInvSqrtDegreeMatrix_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    have hsqrt : Real.sqrt (nlmDegreeVec K i) ≠ 0 := (Real.sqrt_pos.mpr (hd i)).ne'
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_inv_cancel₀ hsqrt]
  · simp [hij]

/-- When all degrees are positive, `D^{-1/2} * D^{1/2} = 1`. -/
theorem nlmInvSqrtDegreeMatrix_mul_sqrt :
    nlmInvSqrtDegreeMatrix K * nlmSqrtDegreeMatrix K = 1 := by
  rw [nlmInvSqrtDegreeMatrix_def, nlmSqrtDegreeMatrix_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    have hsqrt : Real.sqrt (nlmDegreeVec K i) ≠ 0 := (Real.sqrt_pos.mpr (hd i)).ne'
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, inv_mul_cancel₀ hsqrt]
  · simp [hij]

/-- When all degrees are positive, `nlmDegreeMatrix K` is positive definite. -/
theorem posDef_nlmDegreeMatrix : (nlmDegreeMatrix K).PosDef :=
  Matrix.PosDef.diagonal hd

/-- When all degrees are positive, `nlmDegreeMatrix K` is invertible (`IsUnit`). -/
theorem isUnit_nlmDegreeMatrix : IsUnit (nlmDegreeMatrix K) :=
  (posDef_nlmDegreeMatrix hd).isUnit

/-- When all degrees are positive, `nlmSqrtDegreeMatrix K` is invertible (`IsUnit`). -/
theorem isUnit_nlmSqrtDegreeMatrix : IsUnit (nlmSqrtDegreeMatrix K) :=
  IsUnit.of_mul_eq_one (nlmInvSqrtDegreeMatrix K) (nlmSqrtDegreeMatrix_mul_invSqrt hd)

/-- When all degrees are positive, `nlmInvSqrtDegreeMatrix K` is invertible (`IsUnit`). -/
theorem isUnit_nlmInvSqrtDegreeMatrix : IsUnit (nlmInvSqrtDegreeMatrix K) :=
  IsUnit.of_mul_eq_one (nlmSqrtDegreeMatrix K) (nlmInvSqrtDegreeMatrix_mul_sqrt hd)

/-- Inverse formula `(nlmDegreeMatrix K)⁻¹ = Matrix.diagonal (fun i ↦ (nlmDegreeVec K i)⁻¹)`. -/
theorem inv_nlmDegreeMatrix_eq_diagonal :
    (nlmDegreeMatrix K)⁻¹ = Matrix.diagonal (fun i ↦ (nlmDegreeVec K i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [nlmDegreeMatrix_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_inv_cancel₀ (hd i).ne']
  · simp [hij]

/-- When all degrees are positive, `D^{-1/2} * D^{-1/2} = D⁻¹`. -/
theorem nlmInvSqrtDegreeMatrix_sq :
    nlmInvSqrtDegreeMatrix K * nlmInvSqrtDegreeMatrix K = (nlmDegreeMatrix K)⁻¹ := by
  rw [inv_nlmDegreeMatrix_eq_diagonal hd, nlmInvSqrtDegreeMatrix_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, ← mul_inv,
      Real.mul_self_sqrt (hd i).le]
  · simp [hij]

/-- Inverse of `nlmSqrtDegreeMatrix K` is `nlmInvSqrtDegreeMatrix K`. -/
theorem inv_nlmSqrtDegreeMatrix_eq :
    (nlmSqrtDegreeMatrix K)⁻¹ = nlmInvSqrtDegreeMatrix K :=
  Matrix.inv_eq_right_inv (nlmSqrtDegreeMatrix_mul_invSqrt hd)

/-- Inverse of `nlmInvSqrtDegreeMatrix K` is `nlmSqrtDegreeMatrix K`. -/
theorem inv_nlmInvSqrtDegreeMatrix_eq :
    (nlmInvSqrtDegreeMatrix K)⁻¹ = nlmSqrtDegreeMatrix K :=
  Matrix.inv_eq_right_inv (nlmInvSqrtDegreeMatrix_mul_sqrt hd)

/-- When all degrees are positive, `nlmSqrtDegreeMatrix K` is positive definite. -/
theorem posDef_nlmSqrtDegreeMatrix : (nlmSqrtDegreeMatrix K).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ Real.sqrt_pos.mpr (hd i)

/-- When all degrees are positive, `nlmInvSqrtDegreeMatrix K` is positive definite. -/
theorem posDef_nlmInvSqrtDegreeMatrix : (nlmInvSqrtDegreeMatrix K).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hd i))

/-- Entrywise formula `nlmDenoiser K i j = K i j / nlmDegreeVec K i` for positive degrees. -/
theorem nlmDenoiser_apply (i j : Fin n) :
    nlmDenoiser K i j = K i j / nlmDegreeVec K i := by
  rw [nlmDenoiser_def, inv_nlmDegreeMatrix_eq_diagonal hd, Matrix.diagonal_mul,
    div_eq_mul_inv, mul_comm]

/-- Similarity between the `NLM` denoiser and the symmetrically normalized kernel:
`D^{1/2} * W_NLM * D^{-1/2} = W_s`. -/
theorem nlmSqrtDegreeMatrix_mul_nlmDenoiser_mul_invSqrt :
    nlmSqrtDegreeMatrix K * nlmDenoiser K * nlmInvSqrtDegreeMatrix K =
      nlmSymNormalizedKernel K := by
  calc nlmSqrtDegreeMatrix K * nlmDenoiser K * nlmInvSqrtDegreeMatrix K
      = nlmSqrtDegreeMatrix K * ((nlmDegreeMatrix K)⁻¹ * K) * nlmInvSqrtDegreeMatrix K := rfl
    _ = nlmSqrtDegreeMatrix K *
          ((nlmInvSqrtDegreeMatrix K * nlmInvSqrtDegreeMatrix K) * K) *
          nlmInvSqrtDegreeMatrix K := by rw [nlmInvSqrtDegreeMatrix_sq hd]
    _ = (nlmSqrtDegreeMatrix K * nlmInvSqrtDegreeMatrix K) *
          (nlmInvSqrtDegreeMatrix K * K * nlmInvSqrtDegreeMatrix K) := by
        simp only [Matrix.mul_assoc]
    _ = nlmSymNormalizedKernel K := by
        rw [nlmSqrtDegreeMatrix_mul_invSqrt hd, Matrix.one_mul, nlmSymNormalizedKernel_def]

end PositiveDegrees

/-- The vector `\hat{\mathbf{1}} = W_s *ᵥ 1` used in the `DSG-NLM` symmetrization. -/
noncomputable def dsgHatOne {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  nlmSymNormalizedKernel K *ᵥ 1

/-- Definitional characterization of `dsgHatOne`. -/
theorem dsgHatOne_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    dsgHatOne K = nlmSymNormalizedKernel K *ᵥ 1 := rfl

/-- Coordinate formula for `dsgHatOne` as the row sum of `nlmSymNormalizedKernel K`. -/
@[simp, grind =]
theorem dsgHatOne_apply {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    dsgHatOne K i = ∑ j : Fin n, nlmSymNormalizedKernel K i j := by
  simp [dsgHatOne_def, Matrix.mulVec, dotProduct]

/-- The doubly stochastic symmetric `DSG-NLM` kernel denoiser
`W_SYM = ‖\hat{1}‖_∞⁻¹ W_s + \mathrm{diag}(1 - ‖\hat{1}‖_∞⁻¹ \hat{1})`. -/
noncomputable def dsgNlmDenoiser {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (‖dsgHatOne K‖)⁻¹ • nlmSymNormalizedKernel K +
    Matrix.diagonal (1 - (‖dsgHatOne K‖)⁻¹ • dsgHatOne K)

/-- Definitional characterization of `dsgNlmDenoiser`. -/
theorem dsgNlmDenoiser_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    dsgNlmDenoiser K =
      (‖dsgHatOne K‖)⁻¹ • nlmSymNormalizedKernel K +
        Matrix.diagonal (1 - (‖dsgHatOne K‖)⁻¹ • dsgHatOne K) := rfl

/-- Off-diagonal entry formula for `dsgNlmDenoiser K`. -/
theorem dsgNlmDenoiser_apply_of_ne {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n}
    (hij : i ≠ j) :
    dsgNlmDenoiser K i j = (‖dsgHatOne K‖)⁻¹ * nlmSymNormalizedKernel K i j := by
  simp [dsgNlmDenoiser_def, hij]

/-- Diagonal entry formula for `dsgNlmDenoiser K`. -/
theorem dsgNlmDenoiser_apply_diag {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    dsgNlmDenoiser K i i =
      (‖dsgHatOne K‖)⁻¹ * nlmSymNormalizedKernel K i i +
        (1 - (‖dsgHatOne K‖)⁻¹ * dsgHatOne K i) := by
  simp [dsgNlmDenoiser_def]

/-! ### Gaussian Patch-Affinity Kernels -/

/-- Gaussian patch-affinity matrix
`\varphi(\zeta_i - \zeta_j) = \exp(-\|\zeta_i - \zeta_j\|^2 / (2\sigma^2))`. -/
noncomputable def gaussianPatchAffinity {n p : ℕ}
    (ζ : Fin n → EuclideanSpace ℝ (Fin p)) (σ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Real.exp (- ‖ζ i - ζ j‖ ^ 2 / (2 * σ ^ 2))

/-- Definitional characterization of `gaussianPatchAffinity`. -/
theorem gaussianPatchAffinity_def {n p : ℕ}
    (ζ : Fin n → EuclideanSpace ℝ (Fin p)) (σ : ℝ) :
    gaussianPatchAffinity ζ σ =
      Matrix.of fun i j ↦ Real.exp (- ‖ζ i - ζ j‖ ^ 2 / (2 * σ ^ 2)) := rfl

/-- Entrywise evaluation of `gaussianPatchAffinity`. -/
@[simp, grind =]
theorem gaussianPatchAffinity_apply {n p : ℕ}
    (ζ : Fin n → EuclideanSpace ℝ (Fin p)) (σ : ℝ) (i j : Fin n) :
    gaussianPatchAffinity ζ σ i j = Real.exp (- ‖ζ i - ζ j‖ ^ 2 / (2 * σ ^ 2)) := rfl

/-- Every entry of `gaussianPatchAffinity` is strictly positive. -/
theorem gaussianPatchAffinity_pos {n p : ℕ}
    (ζ : Fin n → EuclideanSpace ℝ (Fin p)) (σ : ℝ) (i j : Fin n) :
    0 < gaussianPatchAffinity ζ σ i j :=
  Real.exp_pos _

/-- Diagonal entries of `gaussianPatchAffinity` equal `1`. -/
theorem gaussianPatchAffinity_diag {n p : ℕ}
    (ζ : Fin n → EuclideanSpace ℝ (Fin p)) (σ : ℝ) (i : Fin n) :
    gaussianPatchAffinity ζ σ i i = 1 := by
  simp

/-- Symmetry of `gaussianPatchAffinity`. -/
theorem isSymm_gaussianPatchAffinity {n p : ℕ}
    (ζ : Fin n → EuclideanSpace ℝ (Fin p)) (σ : ℝ) :
    (gaussianPatchAffinity ζ σ).IsSymm := by
  ext i j
  simp [norm_sub_rev]

/-- For nonzero bandwidth `\sigma \neq 0`, `gaussianPatchAffinity \zeta \sigma` is positive
semidefinite. -/
theorem posSemidef_gaussianPatchAffinity {n p : ℕ}
    (ζ : Fin n → EuclideanSpace ℝ (Fin p)) {σ : ℝ} (hσ : σ ≠ 0) :
    (gaussianPatchAffinity ζ σ).PosSemidef := by
  let B : Matrix (Fin p) (Fin n) ℝ := Matrix.of fun k i ↦ (ζ i).ofLp k / σ
  let G : Matrix (Fin n) (Fin n) ℝ := Bᴴ * B
  have hG_entry : ∀ i j : Fin n, G i j = ⟪ζ i, ζ j⟫_ℝ / σ ^ 2 := fun i j ↦ by
    change (∑ k : Fin p, star (B k i) * B k j) = ⟪ζ i, ζ j⟫_ℝ / σ ^ 2
    rw [PiLp.inner_apply]
    simp only [B, Matrix.of_apply, star_trivial, RCLike.inner_apply, conj_trivial]
    calc ∑ k : Fin p, ((ζ i).ofLp k / σ) * ((ζ j).ofLp k / σ)
        = ∑ k : Fin p, ((ζ j).ofLp k * (ζ i).ofLp k) / σ ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
      _ = (∑ k : Fin p, (ζ j).ofLp k * (ζ i).ofLp k) / σ ^ 2 := (Finset.sum_div _ _ _).symm
  have hG_psd : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self B
  let E : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ Real.exp (G i j)
  have hE_herm : E.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, E, hG_entry,
      real_inner_comm]
  have hE_psd : E.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hE_herm fun x ↦ ?_
    let S : ℕ → Matrix (Fin n) (Fin n) ℝ := fun N ↦
      ∑ m ∈ Finset.range N, ((Nat.factorial m : ℝ)⁻¹) • Matrix.of (fun i j ↦ G i j ^ m)
    have hS_psd : ∀ N : ℕ, (S N).PosSemidef := fun N ↦
      Matrix.posSemidef_sum (Finset.range N) fun m _ ↦
        (hG_psd.hadamard_pow m).smul (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hS_nonneg : ∀ N : ℕ, 0 ≤ star x ⬝ᵥ (S N *ᵥ x) :=
      fun N ↦ (hS_psd N).dotProduct_mulVec_nonneg x
    have hEntry_lim : ∀ i j : Fin n,
        Filter.Tendsto (fun N ↦ (S N) i j) Filter.atTop (𝓝 (E i j)) := fun i j ↦ by
      have hhas : HasSum (fun m : ℕ ↦ (G i j) ^ m / (Nat.factorial m : ℝ))
          (Real.exp (G i j)) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp (G i j)
      have hlim := hhas.tendsto_sum_nat
      refine hlim.congr fun N ↦ ?_
      simp only [S, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        div_eq_inv_mul]
    have hsum_lim : ∀ (s : Finset (Fin n)) (f : Fin n → ℕ → ℝ) (g : Fin n → ℝ),
        (∀ k ∈ s, Filter.Tendsto (f k) Filter.atTop (𝓝 (g k))) →
        Filter.Tendsto (fun N ↦ ∑ k ∈ s, f k N) Filter.atTop (𝓝 (∑ k ∈ s, g k)) := by
      intro s f g hfg
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hfg a (Finset.mem_insert_self a s)).add
          (ih fun k hk ↦ hfg k (Finset.mem_insert_of_mem hk))
    have hquad_lim : Filter.Tendsto (fun N ↦ star x ⬝ᵥ (S N *ᵥ x)) Filter.atTop
        (𝓝 (star x ⬝ᵥ (E *ᵥ x))) := by
      simp only [dotProduct, Matrix.mulVec]
      refine hsum_lim Finset.univ (fun i N ↦ star x i * ∑ j : Fin n, S N i j * x j)
        (fun i ↦ star x i * ∑ j : Fin n, E i j * x j) fun i _ ↦ ?_
      refine tendsto_const_nhds.mul (hsum_lim Finset.univ (fun j N ↦ S N i j * x j)
        (fun j ↦ E i j * x j) fun j _ ↦ ?_)
      exact (hEntry_lim i j).mul tendsto_const_nhds
    exact ge_of_tendsto hquad_lim (Filter.Eventually.of_forall hS_nonneg)
  let d : Fin n → ℝ := fun i ↦ Real.exp (- ‖ζ i‖ ^ 2 / (2 * σ ^ 2))
  have hfact : gaussianPatchAffinity ζ σ = (Matrix.diagonal d)ᴴ * E * Matrix.diagonal d := by
    ext i j
    have hD_herm : (Matrix.diagonal d)ᴴ = Matrix.diagonal d :=
      (Matrix.isHermitian_diagonal_of_self_adjoint d (funext fun _ ↦ star_trivial _)).eq
    rw [hD_herm, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [gaussianPatchAffinity_apply, E, Matrix.of_apply, d, ← Real.exp_add]
    congr 1
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
    have h2σ : 2 * σ ^ 2 ≠ 0 := mul_ne_zero two_ne_zero hσ2
    rw [norm_sub_sq_real, hG_entry i j]
    field_simp [hσ2, h2σ]
    ring
  rw [hfact]
  exact hE_psd.conjTranspose_mul_mul_same (Matrix.diagonal d)

/-- The `NLM` kernel matrix `K_{ij} = \varphi(\zeta_i - \zeta_j) H_{ij}` obtained by taking the
Hadamard product of a Gaussian patch-affinity matrix and a spatial window matrix `H`. -/
noncomputable def gaussianNlmKernel {n p : ℕ}
    (ζ : Fin n → EuclideanSpace ℝ (Fin p)) (σ : ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.hadamard (gaussianPatchAffinity ζ σ) H

/-- Definitional characterization of `gaussianNlmKernel`. -/
theorem gaussianNlmKernel_def {n p : ℕ}
    (ζ : Fin n → EuclideanSpace ℝ (Fin p)) (σ : ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :
    gaussianNlmKernel ζ σ H = Matrix.hadamard (gaussianPatchAffinity ζ σ) H := rfl

/-- Entrywise evaluation of `gaussianNlmKernel`. -/
@[simp, grind =]
theorem gaussianNlmKernel_apply {n p : ℕ}
    (ζ : Fin n → EuclideanSpace ℝ (Fin p)) (σ : ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    gaussianNlmKernel ζ σ H i j = Real.exp (- ‖ζ i - ζ j‖ ^ 2 / (2 * σ ^ 2)) * H i j := rfl

private theorem isIrreducible_of_pos_imp {α : Type*} {A B : Matrix α α ℝ}
    (hA : A.IsIrreducible) (hB_nn : ∀ i j, 0 ≤ B i j) (h : ∀ i j, 0 < A i j → 0 < B i j) :
    B.IsIrreducible := by
  refine ⟨hB_nn, fun i j ↦ ?_⟩
  obtain ⟨p, hp⟩ := hA.connected i j
  suffices ∃ q : @Quiver.Path α (Matrix.toQuiver B) i j,
      @Quiver.Path.length α (Matrix.toQuiver B) i j q =
        @Quiver.Path.length α (Matrix.toQuiver A) i j p by
    obtain ⟨q, hq⟩ := this
    exact ⟨q, hq.symm ▸ hp⟩
  let _ : Quiver α := Matrix.toQuiver A
  clear hp
  induction p with
  | nil => exact ⟨@Quiver.Path.nil α (Matrix.toQuiver B) i, rfl⟩
  | @cons b c q e ih =>
    obtain ⟨q', hq'⟩ := ih
    refine ⟨@Quiver.Path.cons α (Matrix.toQuiver B) i b c q' (PLift.up (h b c e.down)), ?_⟩
    exact congrArg (· + 1) hq'

/-- For `\sigma \neq 0` and positive semidefinite `H`, `gaussianNlmKernel \zeta \sigma H` is
positive semidefinite. -/
theorem posSemidef_gaussianNlmKernel {n p : ℕ}
    (ζ : Fin n → EuclideanSpace ℝ (Fin p)) {σ : ℝ} (hσ : σ ≠ 0)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosSemidef) :
    (gaussianNlmKernel ζ σ H).PosSemidef :=
  (posSemidef_gaussianPatchAffinity ζ hσ).hadamard hH

/-- If `H` is irreducible, then `gaussianNlmKernel \zeta \sigma H` is irreducible. -/
theorem isIrreducible_gaussianNlmKernel {n p : ℕ}
    (ζ : Fin n → EuclideanSpace ℝ (Fin p)) (σ : ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsIrreducible) :
    (gaussianNlmKernel ζ σ H).IsIrreducible :=
  isIrreducible_of_pos_imp hH
    (fun i j ↦ mul_nonneg (gaussianPatchAffinity_pos ζ σ i j).le (hH.nonneg i j))
    (fun i j hij ↦ mul_pos (gaussianPatchAffinity_pos ζ σ i j) hij)

/-- If all diagonal entries of `H` are positive, then all diagonal entries of `gaussianNlmKernel`
are positive. -/
theorem gaussianNlmKernel_diag_pos {n p : ℕ}
    (ζ : Fin n → EuclideanSpace ℝ (Fin p)) (σ : ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH_diag : ∀ i, 0 < H i i) (i : Fin n) :
    0 < gaussianNlmKernel ζ σ H i i := by
  simpa [gaussianNlmKernel_def, gaussianPatchAffinity_diag] using hH_diag i

/-- For `0 < \sigma` and a symmetric positive semidefinite irreducible window `H` with positive
diagonal entries, `gaussianNlmKernel \zeta \sigma H` is positive semidefinite, irreducible, and
has strictly positive diagonal entries. -/
theorem gaussianNlmKernel_properties {n p : ℕ}
    (ζ : Fin n → EuclideanSpace ℝ (Fin p)) {σ : ℝ} (hσ : 0 < σ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH_psd : H.PosSemidef) (hH_irr : H.IsIrreducible)
    (hH_diag : ∀ i, 0 < H i i) :
    (gaussianNlmKernel ζ σ H).PosSemidef ∧
      (gaussianNlmKernel ζ σ H).IsIrreducible ∧
      ∀ i, 0 < gaussianNlmKernel ζ σ H i i :=
  ⟨posSemidef_gaussianNlmKernel ζ hσ.ne' hH_psd,
    isIrreducible_gaussianNlmKernel ζ σ hH_irr,
    gaussianNlmKernel_diag_pos ζ σ hH_diag⟩

/-! ### Properties of Kernel Denoisers and Perron--Frobenius Fixed-Point Subspaces -/

/-- If `K` is entrywise nonnegative with strictly positive diagonal entries, every row degree
`nlmDegreeVec K i` is strictly positive. -/
theorem nlmDegreeVec_pos_of_nonneg {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK_nn : ∀ i j, 0 ≤ K i j) (hK_diag : ∀ i, 0 < K i i) (i : Fin n) :
    0 < nlmDegreeVec K i := by
  rw [nlmDegreeVec_apply]
  exact (hK_diag i).trans_le
    (Finset.single_le_sum (fun j _ ↦ hK_nn i j) (Finset.mem_univ i))

/-- Under irreducibility and positive diagonal entries, every degree `nlmDegreeVec K i` is
strictly positive. -/
theorem nlmDegreeVec_pos {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK_irr : K.IsIrreducible) (hK_diag : ∀ i, 0 < K i i) (i : Fin n) :
    0 < nlmDegreeVec K i :=
  nlmDegreeVec_pos_of_nonneg hK_irr.nonneg hK_diag i

private theorem nlmSymNormalizedKernel_mulVec_sqrtDegreeVec {n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hd : ∀ i, 0 < nlmDegreeVec K i) :
    nlmSymNormalizedKernel K *ᵥ (fun i ↦ Real.sqrt (nlmDegreeVec K i)) =
      fun i ↦ Real.sqrt (nlmDegreeVec K i) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, nlmSymNormalizedKernel_apply]
  have hterm : ∀ j : Fin n,
      (Real.sqrt (nlmDegreeVec K i))⁻¹ * K i j * (Real.sqrt (nlmDegreeVec K j))⁻¹ *
        Real.sqrt (nlmDegreeVec K j) =
      (Real.sqrt (nlmDegreeVec K i))⁻¹ * K i j := fun j ↦ by
    have hsq : Real.sqrt (nlmDegreeVec K j) ≠ 0 := (Real.sqrt_pos.mpr (hd j)).ne'
    rw [mul_assoc, inv_mul_cancel₀ hsq, mul_one]
  simp_rw [hterm, ← Finset.mul_sum, ← nlmDegreeVec_apply]
  have hsq_i : Real.sqrt (nlmDegreeVec K i) ≠ 0 := (Real.sqrt_pos.mpr (hd i)).ne'
  calc (Real.sqrt (nlmDegreeVec K i))⁻¹ * nlmDegreeVec K i
      = (Real.sqrt (nlmDegreeVec K i))⁻¹ *
          (Real.sqrt (nlmDegreeVec K i) * Real.sqrt (nlmDegreeVec K i)) := by
        rw [Real.mul_self_sqrt (hd i).le]
    _ = Real.sqrt (nlmDegreeVec K i) := by
        rw [← mul_assoc, inv_mul_cancel₀ hsq_i, one_mul]

/-- In positive dimension, for an irreducible kernel `K` with positive diagonal entries,
`1 ≤ ‖dsgHatOne K‖`. -/
theorem one_le_norm_dsgHatOne {n : ℕ} [NeZero n] {K : Matrix (Fin n) (Fin n) ℝ}
    (hK_irr : K.IsIrreducible) (hK_diag : ∀ i, 0 < K i i) :
    1 ≤ ‖dsgHatOne K‖ := by
  have hd : ∀ i, 0 < nlmDegreeVec K i := nlmDegreeVec_pos hK_irr hK_diag
  let u : Fin n → ℝ := fun i ↦ Real.sqrt (nlmDegreeVec K i)
  have hu_pos : ∀ i, 0 < u i := fun i ↦ Real.sqrt_pos.mpr (hd i)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ u hne
  have hWs_nn : ∀ i j : Fin n, 0 ≤ nlmSymNormalizedKernel K i j := fun i j ↦ by
    rw [nlmSymNormalizedKernel_apply]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hK_irr.nonneg i j))
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have heig := congrFun (nlmSymNormalizedKernel_mulVec_sqrtDegreeVec hd) i₀
  have hle : u i₀ ≤ dsgHatOne K i₀ * u i₀ := by
    calc u i₀ = ∑ j : Fin n, nlmSymNormalizedKernel K i₀ j * u j := heig.symm
      _ ≤ ∑ j : Fin n, nlmSymNormalizedKernel K i₀ j * u i₀ :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j)) (hWs_nn i₀ j)
      _ = dsgHatOne K i₀ * u i₀ := by rw [← Finset.sum_mul, dsgHatOne_apply]
  have hle_norm : dsgHatOne K i₀ ≤ ‖dsgHatOne K‖ :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (dsgHatOne K) i₀)
  have h1_le : 1 ≤ dsgHatOne K i₀ := le_of_mul_le_mul_right (by simpa using hle) (hu_pos i₀)
  exact h1_le.trans hle_norm

/-- The `NLM` denoiser `nlmDenoiser K` is row-stochastic. -/
theorem nlmDenoiser_mem_rowStochastic {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK_irr : K.IsIrreducible) (hK_diag : ∀ i, 0 < K i i) :
    nlmDenoiser K ∈ Matrix.rowStochastic ℝ (Fin n) := by
  have hd : ∀ i, 0 < nlmDegreeVec K i := nlmDegreeVec_pos hK_irr hK_diag
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [nlmDenoiser_apply hd]
    exact div_nonneg (hK_irr.nonneg i j) (hd i).le
  · simp_rw [nlmDenoiser_apply hd, ← Finset.sum_div, ← nlmDegreeVec_apply]
    exact div_self (hd i).ne'

private theorem one_sub_inv_norm_dsgHatOne_mul_nonneg {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK_nn : ∀ i j, 0 ≤ K i j) (i : Fin n) :
    0 ≤ 1 - (‖dsgHatOne K‖)⁻¹ * dsgHatOne K i := by
  have hWs_nn : ∀ j : Fin n, 0 ≤ nlmSymNormalizedKernel K i j := fun j ↦ by
    rw [nlmSymNormalizedKernel_apply]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hK_nn i j))
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hhat_nn : 0 ≤ dsgHatOne K i := by
    rw [dsgHatOne_apply]
    exact Finset.sum_nonneg fun j _ ↦ hWs_nn j
  have hhat_le : dsgHatOne K i ≤ ‖dsgHatOne K‖ :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (dsgHatOne K) i)
  rcases eq_or_lt_of_le (norm_nonneg (dsgHatOne K)) with hs0 | hs_pos
  · simp [← hs0]
  · have hmul : (‖dsgHatOne K‖)⁻¹ * dsgHatOne K i ≤ 1 := by
      calc (‖dsgHatOne K‖)⁻¹ * dsgHatOne K i ≤ (‖dsgHatOne K‖)⁻¹ * ‖dsgHatOne K‖ :=
            mul_le_mul_of_nonneg_left hhat_le (inv_nonneg.mpr hs_pos.le)
        _ = 1 := inv_mul_cancel₀ hs_pos.ne'
    exact sub_nonneg.mpr hmul

/-- The `DSG-NLM` denoiser `dsgNlmDenoiser K` is row-stochastic. -/
theorem dsgNlmDenoiser_mem_rowStochastic {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK_irr : K.IsIrreducible) :
    dsgNlmDenoiser K ∈ Matrix.rowStochastic ℝ (Fin n) := by
  rw [Matrix.mem_rowStochastic]
  refine ⟨fun i j ↦ ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij
      rw [dsgNlmDenoiser_apply_diag]
      have hWs_nn : 0 ≤ nlmSymNormalizedKernel K i i := by
        rw [nlmSymNormalizedKernel_apply]
        exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hK_irr.nonneg i i))
          (inv_nonneg.mpr (Real.sqrt_nonneg _))
      exact add_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hWs_nn)
        (one_sub_inv_norm_dsgHatOne_mul_nonneg hK_irr.nonneg i)
    · rw [dsgNlmDenoiser_apply_of_ne K hij]
      have hWs_nn : 0 ≤ nlmSymNormalizedKernel K i j := by
        rw [nlmSymNormalizedKernel_apply]
        exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hK_irr.nonneg i j))
          (inv_nonneg.mpr (Real.sqrt_nonneg _))
      exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hWs_nn
  · ext i
    rw [dsgNlmDenoiser_def, Matrix.add_mulVec, Matrix.smul_mulVec, ← dsgHatOne_def]
    simp [Matrix.mulVec_diagonal]

/-- Symmetry of `dsgNlmDenoiser K` when `K` is symmetric. -/
theorem isSymm_dsgNlmDenoiser {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsSymm) :
    (dsgNlmDenoiser K).IsSymm := by
  rw [dsgNlmDenoiser_def]
  exact ((isSymm_nlmSymNormalizedKernel hK).smul _).add (Matrix.isSymm_diagonal _)

/-- Positive semidefiniteness of `dsgNlmDenoiser K` for positive semidefinite irreducible `K`. -/
theorem posSemidef_dsgNlmDenoiser {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK_psd : K.PosSemidef) (hK_irr : K.IsIrreducible) :
    (dsgNlmDenoiser K).PosSemidef := by
  rw [dsgNlmDenoiser_def]
  have h1 : ((‖dsgHatOne K‖)⁻¹ • nlmSymNormalizedKernel K).PosSemidef :=
    (posSemidef_nlmSymNormalizedKernel hK_psd).smul (inv_nonneg.mpr (norm_nonneg _))
  have h2 : (Matrix.diagonal (1 - (‖dsgHatOne K‖)⁻¹ • dsgHatOne K)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ one_sub_inv_norm_dsgHatOne_mul_nonneg hK_irr.nonneg i
  exact h1.add h2

/-- Irreducibility of the symmetrically normalized kernel `nlmSymNormalizedKernel K`. -/
theorem isIrreducible_nlmSymNormalizedKernel {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK_irr : K.IsIrreducible) (hK_diag : ∀ i, 0 < K i i) :
    (nlmSymNormalizedKernel K).IsIrreducible := by
  have hd : ∀ i, 0 < nlmDegreeVec K i := nlmDegreeVec_pos hK_irr hK_diag
  refine isIrreducible_of_pos_imp hK_irr (fun i j ↦ ?_) (fun i j hij ↦ ?_)
  · rw [nlmSymNormalizedKernel_apply]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hK_irr.nonneg i j))
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  · rw [nlmSymNormalizedKernel_apply]
    exact mul_pos (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (hd i))) hij)
      (inv_pos.mpr (Real.sqrt_pos.mpr (hd j)))

/-- Irreducibility of `nlmDenoiser K`. -/
theorem isIrreducible_nlmDenoiser {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK_irr : K.IsIrreducible) (hK_diag : ∀ i, 0 < K i i) :
    (nlmDenoiser K).IsIrreducible := by
  have hd : ∀ i, 0 < nlmDegreeVec K i := nlmDegreeVec_pos hK_irr hK_diag
  refine isIrreducible_of_pos_imp hK_irr (nlmDenoiser_mem_rowStochastic hK_irr hK_diag).1
    fun i j hij ↦ ?_
  rw [nlmDenoiser_apply hd]
  exact div_pos hij (hd i)

/-- Irreducibility of `dsgNlmDenoiser K`. -/
theorem isIrreducible_dsgNlmDenoiser {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK_irr : K.IsIrreducible) (hK_diag : ∀ i, 0 < K i i) :
    (dsgNlmDenoiser K).IsIrreducible := by
  have hWs_irr : (nlmSymNormalizedKernel K).IsIrreducible :=
    isIrreducible_nlmSymNormalizedKernel hK_irr hK_diag
  refine isIrreducible_of_pos_imp hWs_irr (dsgNlmDenoiser_mem_rowStochastic hK_irr).1
    fun i j hij ↦ ?_
  have hhat_pos : 0 < dsgHatOne K i := by
    rw [dsgHatOne_apply]
    exact hij.trans_le
      (Finset.single_le_sum (fun k _ ↦ hWs_irr.nonneg i k) (Finset.mem_univ j))
  have hnorm_pos : 0 < ‖dsgHatOne K‖ :=
    hhat_pos.trans_le ((le_abs_self _).trans
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (dsgHatOne K) i))
  by_cases h_eq : i = j
  · subst h_eq
    rw [dsgNlmDenoiser_apply_diag]
    have hdiag_nonneg : 0 ≤ 1 - (‖dsgHatOne K‖)⁻¹ * dsgHatOne K i :=
      one_sub_inv_norm_dsgHatOne_mul_nonneg hK_irr.nonneg i
    linarith [mul_pos (inv_pos.mpr hnorm_pos) hij]
  · rw [dsgNlmDenoiser_apply_of_ne K h_eq]
    exact mul_pos (inv_pos.mpr hnorm_pos) hij

/-- The complex spectrum of `nlmSymNormalizedKernel K` lies in `[0, 1]`. -/
theorem complexSpectrum_nlmSymNormalizedKernel_subset_Icc {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK_psd : K.PosSemidef) (hK_irr : K.IsIrreducible) (hK_diag : ∀ i, 0 < K i i) :
    complexSpectrum (nlmSymNormalizedKernel K) ⊆ Complex.ofReal '' Set.Icc 0 1 := by
  have hd : ∀ i, 0 < nlmDegreeVec K i := nlmDegreeVec_pos hK_irr hK_diag
  have hWs_psd : (nlmSymNormalizedKernel K).PosSemidef := posSemidef_nlmSymNormalizedKernel hK_psd
  have hWs_nonneg : complexSpectrum (nlmSymNormalizedKernel K) ⊆ Complex.ofReal '' Set.Ici 0 :=
    (isHermitian_posSemidef_iff_complexSpectrum_subset_Ici hWs_psd.isHermitian).mp hWs_psd
  let u : Fin n → ℝ := fun i ↦ Real.sqrt (nlmDegreeVec K i)
  have hu_pos : ∀ i, 0 < u i := fun i ↦ Real.sqrt_pos.mpr (hd i)
  have hu_eig : nlmSymNormalizedKernel K *ᵥ u = (1 : ℝ) • u := by
    rw [one_smul]
    exact nlmSymNormalizedKernel_mulVec_sqrtDegreeVec hd
  have hWs_nn : ∀ i j, 0 ≤ nlmSymNormalizedKernel K i j :=
    (isIrreducible_nlmSymNormalizedKernel hK_irr hK_diag).nonneg
  intro z hz
  obtain ⟨r, hr₀, rfl⟩ := hWs_nonneg hz
  obtain ⟨v, hv, hEig⟩ := mem_complexSpectrum_iff.mp hz
  have hle : ‖(r : ℂ)‖ ≤ 1 :=
    Matrix.norm_le_of_mulVec_le_smul hWs_nn hu_pos hu_eig.le hv hEig
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr₀] at hle
  exact ⟨r, ⟨hr₀, hle⟩, rfl⟩

/-- The complex spectrum of `nlmDenoiser K` lies in `[0, 1]`. -/
theorem complexSpectrum_nlmDenoiser_subset_Icc {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK_psd : K.PosSemidef) (hK_irr : K.IsIrreducible) (hK_diag : ∀ i, 0 < K i i) :
    complexSpectrum (nlmDenoiser K) ⊆ Complex.ofReal '' Set.Icc 0 1 := by
  have hd : ∀ i, 0 < nlmDegreeVec K i := nlmDegreeVec_pos hK_irr hK_diag
  have hsim : nlmSqrtDegreeMatrix K * nlmDenoiser K * (nlmSqrtDegreeMatrix K)⁻¹ =
      nlmSymNormalizedKernel K := by
    rw [inv_nlmSqrtDegreeMatrix_eq hd, nlmSqrtDegreeMatrix_mul_nlmDenoiser_mul_invSqrt hd]
  rw [← complexSpectrum_conj_isUnit (isUnit_nlmSqrtDegreeMatrix hd) (nlmDenoiser K), hsim]
  exact complexSpectrum_nlmSymNormalizedKernel_subset_Icc hK_psd hK_irr hK_diag

/-- The complex spectrum of `dsgNlmDenoiser K` lies in `[0, 1]`. -/
theorem complexSpectrum_dsgNlmDenoiser_subset_Icc {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK_psd : K.PosSemidef) (hK_irr : K.IsIrreducible) :
    complexSpectrum (dsgNlmDenoiser K) ⊆ Complex.ofReal '' Set.Icc 0 1 := by
  have hW_psd : (dsgNlmDenoiser K).PosSemidef := posSemidef_dsgNlmDenoiser hK_psd hK_irr
  have hW_nonneg : complexSpectrum (dsgNlmDenoiser K) ⊆ Complex.ofReal '' Set.Ici 0 :=
    (isHermitian_posSemidef_iff_complexSpectrum_subset_Ici hW_psd.isHermitian).mp hW_psd
  have hW_stoch := dsgNlmDenoiser_mem_rowStochastic hK_irr
  have hW_le : dsgNlmDenoiser K *ᵥ (1 : Fin n → ℝ) ≤ (1 : ℝ) • (1 : Fin n → ℝ) := fun i ↦ by
    rw [congrFun hW_stoch.2 i, one_smul]
  intro z hz
  obtain ⟨r, hr₀, rfl⟩ := hW_nonneg hz
  obtain ⟨v, hv, hEig⟩ := mem_complexSpectrum_iff.mp hz
  have hle : ‖(r : ℂ)‖ ≤ 1 := Matrix.norm_le_of_mulVec_le_smul hW_stoch.1
    (fun _ ↦ zero_lt_one) hW_le hv hEig
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr₀] at hle
  exact ⟨r, ⟨hr₀, hle⟩, rfl⟩

/-- Combined properties of the `NLM` and `DSG-NLM` kernel denoisers under positive semidefiniteness,
irreducibility, and diagonal positivity of the kernel `K`: well-definedness, row-stochasticity,
irreducibility, and spectral containment in `[0, 1]`. -/
theorem kernelDenoiser_properties {n : ℕ} [NeZero n] {K : Matrix (Fin n) (Fin n) ℝ}
    (hK_psd : K.PosSemidef) (hK_irr : K.IsIrreducible) (hK_diag : ∀ i, 0 < K i i) :
    IsUnit (nlmDegreeMatrix K) ∧
      0 < ‖dsgHatOne K‖ ∧
      nlmDenoiser K ∈ Matrix.rowStochastic ℝ (Fin n) ∧
      dsgNlmDenoiser K ∈ Matrix.rowStochastic ℝ (Fin n) ∧
      (nlmDenoiser K).IsIrreducible ∧
      (dsgNlmDenoiser K).IsIrreducible ∧
      complexSpectrum (nlmDenoiser K) ⊆ Complex.ofReal '' Set.Icc 0 1 ∧
      complexSpectrum (dsgNlmDenoiser K) ⊆ Complex.ofReal '' Set.Icc 0 1 :=
  ⟨isUnit_nlmDegreeMatrix (nlmDegreeVec_pos hK_irr hK_diag),
    zero_lt_one.trans_le (one_le_norm_dsgHatOne hK_irr hK_diag),
    nlmDenoiser_mem_rowStochastic hK_irr hK_diag,
    dsgNlmDenoiser_mem_rowStochastic hK_irr,
    isIrreducible_nlmDenoiser hK_irr hK_diag,
    isIrreducible_dsgNlmDenoiser hK_irr hK_diag,
    complexSpectrum_nlmDenoiser_subset_Icc hK_psd hK_irr hK_diag,
    complexSpectrum_dsgNlmDenoiser_subset_Icc hK_psd hK_irr⟩

private theorem fixedPointSubspace_eq_span_allOnes_of_irreducible_rowStochastic {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW_irr : W.IsIrreducible)
    (hW_stoch : W ∈ Matrix.rowStochastic ℝ (Fin n)) :
    fixedPointSubspace W = ℝ ∙ allOnesVec n := by
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [mem_fixedPointSubspace_iff_mulVec] at hx
    have hmul : W *ᵥ x.ofLp = (1 : ℝ) • x.ofLp := by simpa using hx
    have h1 : W *ᵥ (1 : Fin n → ℝ) = (1 : ℝ) • (1 : Fin n → ℝ) := by simpa using hW_stoch.2
    obtain ⟨c, hc⟩ := hW_irr.exists_eq_smul_of_mulVec_eq_smul (v := (1 : Fin n → ℝ)) (r := 1)
      (fun _ ↦ zero_lt_one) h1 hmul
    exact Submodule.mem_span_singleton.mpr ⟨c, PiLp.ext fun i ↦ (congrFun hc i).symm⟩
  · rw [Submodule.span_singleton_le_iff_mem, mem_fixedPointSubspace_iff_mulVec]
    exact hW_stoch.2

/-- The fixed-point subspace of `nlmDenoiser K` is spanned by the all-ones vector. -/
theorem fixedPointSubspace_nlmDenoiser {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK_irr : K.IsIrreducible) (hK_diag : ∀ i, 0 < K i i) :
    fixedPointSubspace (nlmDenoiser K) = ℝ ∙ allOnesVec n :=
  fixedPointSubspace_eq_span_allOnes_of_irreducible_rowStochastic
    (isIrreducible_nlmDenoiser hK_irr hK_diag)
    (nlmDenoiser_mem_rowStochastic hK_irr hK_diag)

/-- The fixed-point subspace of `dsgNlmDenoiser K` is spanned by the all-ones vector. -/
theorem fixedPointSubspace_dsgNlmDenoiser {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK_irr : K.IsIrreducible) (hK_diag : ∀ i, 0 < K i i) :
    fixedPointSubspace (dsgNlmDenoiser K) = ℝ ∙ allOnesVec n :=
  fixedPointSubspace_eq_span_allOnes_of_irreducible_rowStochastic
    (isIrreducible_dsgNlmDenoiser hK_irr hK_diag)
    (dsgNlmDenoiser_mem_rowStochastic hK_irr)

/-- The fixed-point subspace of `nlmSymNormalizedKernel K` is spanned by the square-root degree
vector `i ↦ \sqrt{d_i}`. -/
theorem fixedPointSubspace_nlmSymNormalizedKernel {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK_irr : K.IsIrreducible) (hK_diag : ∀ i, 0 < K i i) :
    fixedPointSubspace (nlmSymNormalizedKernel K) =
      ℝ ∙ WithLp.toLp 2 (fun i ↦ Real.sqrt (nlmDegreeVec K i)) := by
  have hd : ∀ i, 0 < nlmDegreeVec K i := nlmDegreeVec_pos hK_irr hK_diag
  have hWs_irr := isIrreducible_nlmSymNormalizedKernel hK_irr hK_diag
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ Real.sqrt (nlmDegreeVec K i))
  have hu_pos : ∀ i, 0 < u.ofLp i := fun i ↦ Real.sqrt_pos.mpr (hd i)
  have hu_eig : nlmSymNormalizedKernel K *ᵥ u.ofLp = (1 : ℝ) • u.ofLp := by
    rw [one_smul]
    exact nlmSymNormalizedKernel_mulVec_sqrtDegreeVec hd
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [mem_fixedPointSubspace_iff_mulVec] at hx
    have hmul : nlmSymNormalizedKernel K *ᵥ x.ofLp = (1 : ℝ) • x.ofLp := by simpa using hx
    obtain ⟨c, hc⟩ := hWs_irr.exists_eq_smul_of_mulVec_eq_smul hu_pos hu_eig hmul
    exact Submodule.mem_span_singleton.mpr ⟨c, PiLp.ext fun i ↦ (congrFun hc i).symm⟩
  · rw [Submodule.span_singleton_le_iff_mem, mem_fixedPointSubspace_iff_mulVec]
    simpa [u] using hu_eig

/-- `nlmSqrtDegreeMatrix K` maps `allOnesVec n` to `i ↦ \sqrt{d_i}`. -/
theorem toEuclideanLin_nlmSqrtDegreeMatrix_allOnesVec {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.toEuclideanLin (nlmSqrtDegreeMatrix K) (allOnesVec n) =
      WithLp.toLp 2 (fun i ↦ Real.sqrt (nlmDegreeVec K i)) := by
  apply PiLp.ext
  intro i
  change (nlmSqrtDegreeMatrix K *ᵥ (allOnesVec n).ofLp) i = Real.sqrt (nlmDegreeVec K i)
  rw [nlmSqrtDegreeMatrix_def, Matrix.mulVec_diagonal]
  simp

/-! ### Imaging Forward Operators and Range-Nullspace Admissibility -/

/-- Row-selection pixel sampling matrix sending `x` to `r ↦ x (\sigma r)`. -/
def pixelSamplingMatrix {m n : ℕ} (σ : Fin m → Fin n) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun r j ↦ if j = σ r then 1 else 0

/-- Definitional characterization of `pixelSamplingMatrix`. -/
theorem pixelSamplingMatrix_def {m n : ℕ} (σ : Fin m → Fin n) :
    pixelSamplingMatrix σ = Matrix.of fun r j ↦ if j = σ r then 1 else 0 := rfl

/-- Entrywise evaluation of `pixelSamplingMatrix`. -/
@[simp, grind =]
theorem pixelSamplingMatrix_apply {m n : ℕ} (σ : Fin m → Fin n) (r : Fin m) (j : Fin n) :
    pixelSamplingMatrix σ r j = if j = σ r then 1 else 0 := rfl

/-- Action of `pixelSamplingMatrix \sigma` on a vector `x`. -/
@[simp, grind =]
theorem pixelSamplingMatrix_mulVec {m n : ℕ} (σ : Fin m → Fin n) (x : Fin n → ℝ) :
    pixelSamplingMatrix σ *ᵥ x = fun r ↦ x (σ r) := by
  ext r
  simp [Matrix.mulVec, dotProduct]

/-- Multiplying `pixelSamplingMatrix \sigma` by the all-ones vector gives the all-ones vector. -/
theorem pixelSamplingMatrix_mulVec_one {m n : ℕ} (σ : Fin m → Fin n) :
    pixelSamplingMatrix σ *ᵥ 1 = 1 := by
  rw [pixelSamplingMatrix_mulVec]
  rfl

/-- Diagonal pixel mask matrix `\mathrm{diag}(u)`. -/
def pixelMaskMatrix {n : ℕ} (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal u

/-- Definitional characterization of `pixelMaskMatrix`. -/
theorem pixelMaskMatrix_def {n : ℕ} (u : Fin n → ℝ) :
    pixelMaskMatrix u = Matrix.diagonal u := rfl

/-- Entrywise evaluation of `pixelMaskMatrix`. -/
@[simp, grind =]
theorem pixelMaskMatrix_apply {n : ℕ} (u : Fin n → ℝ) (i j : Fin n) :
    pixelMaskMatrix u i j = if i = j then u i else 0 := by
  simp [pixelMaskMatrix_def, Matrix.diagonal_apply]

/-- Multiplying `pixelMaskMatrix u` by the all-ones vector gives `u`. -/
@[simp]
theorem pixelMaskMatrix_mulVec_one {n : ℕ} (u : Fin n → ℝ) :
    pixelMaskMatrix u *ᵥ 1 = u := by
  ext i
  rw [pixelMaskMatrix_def, Matrix.mulVec_diagonal]
  simp

/-- Circular / group convolution blur matrix `(i, j) \mapsto h(e i - e j)`. -/
def convBlurMatrix {n : ℕ} {G : Type} [AddGroup G] (e : Fin n ≃ G) (h : G → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ h (e i - e j)

/-- Definitional characterization of `convBlurMatrix`. -/
theorem convBlurMatrix_def {n : ℕ} {G : Type} [AddGroup G] (e : Fin n ≃ G) (h : G → ℝ) :
    convBlurMatrix e h = Matrix.of fun i j ↦ h (e i - e j) := rfl

/-- Entrywise evaluation of `convBlurMatrix`. -/
@[simp, grind =]
theorem convBlurMatrix_apply {n : ℕ} {G : Type} [AddGroup G] (e : Fin n ≃ G) (h : G → ℝ)
    (i j : Fin n) :
    convBlurMatrix e h i j = h (e i - e j) := rfl

/-- Every coordinate of `convBlurMatrix e h *ᵥ 1` equals the total kernel mass `\sum_g h(g)`. -/
@[simp]
theorem convBlurMatrix_mulVec_one {n : ℕ} {G : Type} [AddGroup G] [Fintype G]
    (e : Fin n ≃ G) (h : G → ℝ) (i : Fin n) :
    (convBlurMatrix e h *ᵥ 1) i = ∑ g : G, h g := by
  simp only [Matrix.mulVec, dotProduct, convBlurMatrix_apply, Pi.one_apply, mul_one]
  let eqv : Fin n ≃ G := e.trans
    { toFun := fun g ↦ e i - g
      invFun := fun g ↦ -g + e i
      left_inv := fun g ↦ by simp [sub_eq_add_neg]
      right_inv := fun g ↦ by simp [sub_eq_add_neg] }
  exact Fintype.sum_equiv eqv (fun j ↦ h (e i - e j)) h fun _ ↦ rfl

/-- An imaging forward operator represents pixel inpainting when it is either a nonempty pixel
sampling matrix or a diagonal binary mask with at least one unmasked pixel. -/
def IsInpaintingOp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (0 < m ∧ ∃ σ : Fin m → Fin n, A = pixelSamplingMatrix σ) ∨
    (∃ (h : m = n) (u : Fin n → ℝ),
      (∀ i, u i = 0 ∨ u i = 1) ∧ (∃ i, u i = 1) ∧ (h ▸ A) = pixelMaskMatrix u)

/-- Definitional characterization of `IsInpaintingOp`. -/
theorem isInpaintingOp_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsInpaintingOp A =
      ((0 < m ∧ ∃ σ : Fin m → Fin n, A = pixelSamplingMatrix σ) ∨
        (∃ (h : m = n) (u : Fin n → ℝ),
          (∀ i, u i = 0 ∨ u i = 1) ∧ (∃ i, u i = 1) ∧ (h ▸ A) = pixelMaskMatrix u)) := rfl

/-- Logical equivalence unfolding `IsInpaintingOp`. -/
@[simp, grind =]
theorem isInpaintingOp_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} :
    IsInpaintingOp A ↔
      (0 < m ∧ ∃ σ : Fin m → Fin n, A = pixelSamplingMatrix σ) ∨
        (∃ (h : m = n) (u : Fin n → ℝ),
          (∀ i, u i = 0 ∨ u i = 1) ∧ (∃ i, u i = 1) ∧ (h ▸ A) = pixelMaskMatrix u) := Iff.rfl

/-- Any pixel sampling matrix in positive output dimension `m > 0` is an inpainting operator. -/
theorem isInpaintingOp_pixelSamplingMatrix {m n : ℕ} (hm : 0 < m) (σ : Fin m → Fin n) :
    IsInpaintingOp (pixelSamplingMatrix σ) :=
  Or.inl ⟨hm, σ, rfl⟩

/-- Any binary pixel mask matrix with at least one unmasked pixel is an inpainting operator. -/
theorem isInpaintingOp_pixelMaskMatrix {n : ℕ} {u : Fin n → ℝ}
    (hu : ∀ i, u i = 0 ∨ u i = 1) (h1 : ∃ i, u i = 1) :
    IsInpaintingOp (pixelMaskMatrix u) :=
  Or.inr ⟨rfl, u, hu, h1, rfl⟩

/-- An `n × n` matrix represents nonnegative nonzero deblurring when all entries are nonnegative
and the matrix is nonzero. -/
def IsDeblurringOp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ A ≠ 0

/-- Definitional characterization of `IsDeblurringOp`. -/
theorem isDeblurringOp_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsDeblurringOp A = ((∀ i j, 0 ≤ A i j) ∧ A ≠ 0) := rfl

/-- Logical equivalence unfolding `IsDeblurringOp`. -/
@[simp, grind =]
theorem isDeblurringOp_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsDeblurringOp A ↔ (∀ i j, 0 ≤ A i j) ∧ A ≠ 0 := Iff.rfl

/-- A group convolution matrix with nonnegative nonzero kernel `h` in positive dimension is a
deblurring operator. -/
theorem isDeblurringOp_convBlurMatrix {n : ℕ} [NeZero n] {G : Type} [AddGroup G]
    (e : Fin n ≃ G) {h : G → ℝ} (hh_nn : ∀ g, 0 ≤ h g) (hh_ne : h ≠ 0) :
    IsDeblurringOp (convBlurMatrix e h) := by
  refine ⟨fun i j ↦ hh_nn (e i - e j), fun h0 ↦ ?_⟩
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.mp hh_ne
  let i₀ : Fin n := e.symm (g₀ + e 0)
  have hval : convBlurMatrix e h i₀ 0 = h g₀ := by
    simp [convBlurMatrix_apply, i₀]
  have hzero : convBlurMatrix e h i₀ 0 = 0 := by rw [h0]; rfl
  exact hg₀ (hval.symm.trans hzero)

/-- An `m × n` matrix represents superresolution when it factors as nonempty pixel sampling
composed with a nonnegative nonzero group convolution blur. -/
def IsSuperresolutionOp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (e : Fin n ≃ G) (h : G → ℝ)
    (σ : Fin m → Fin n),
    0 < m ∧ (∀ g, 0 ≤ h g) ∧ h ≠ 0 ∧ A = pixelSamplingMatrix σ * @convBlurMatrix n G _ e h

/-- Definitional characterization of `IsSuperresolutionOp`. -/
theorem isSuperresolutionOp_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsSuperresolutionOp A =
      (∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (e : Fin n ≃ G) (h : G → ℝ)
        (σ : Fin m → Fin n),
        0 < m ∧ (∀ g, 0 ≤ h g) ∧ h ≠ 0 ∧
          A = pixelSamplingMatrix σ * @convBlurMatrix n G _ e h) := rfl

/-- Logical equivalence unfolding `IsSuperresolutionOp`. -/
@[simp, grind =]
theorem isSuperresolutionOp_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} :
    IsSuperresolutionOp A ↔
      ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (e : Fin n ≃ G) (h : G → ℝ)
        (σ : Fin m → Fin n),
        0 < m ∧ (∀ g, 0 ≤ h g) ∧ h ≠ 0 ∧
          A = pixelSamplingMatrix σ * @convBlurMatrix n G _ e h := Iff.rfl

/-- Standard linear imaging forward operators: inpainting, deblurring, or superresolution. -/
def IsImagingForwardOp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  IsInpaintingOp A ∨ (∃ h : m = n, IsDeblurringOp (h ▸ A)) ∨ IsSuperresolutionOp A

/-- Definitional characterization of `IsImagingForwardOp`. -/
theorem isImagingForwardOp_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsImagingForwardOp A =
      (IsInpaintingOp A ∨ (∃ h : m = n, IsDeblurringOp (h ▸ A)) ∨ IsSuperresolutionOp A) := rfl

/-- Logical equivalence unfolding `IsImagingForwardOp`. -/
@[simp, grind =]
theorem isImagingForwardOp_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} :
    IsImagingForwardOp A ↔
      IsInpaintingOp A ∨ (∃ h : m = n, IsDeblurringOp (h ▸ A)) ∨ IsSuperresolutionOp A := Iff.rfl

/-- For every imaging forward operator `A`, `A *ᵥ 1 ≠ 0`. -/
theorem mulVec_one_ne_zero_of_isImagingForwardOp {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsImagingForwardOp A) : A *ᵥ 1 ≠ 0 := by
  rcases hA with (⟨hm, σ, rfl⟩ | ⟨h, u, _, ⟨i, hi⟩, hAeq⟩) | ⟨h, hDeblur⟩ |
      ⟨G, _, _, e, h, σ, hm, hh_nn, hh_ne, rfl⟩
  · intro h0
    have hrow := congrFun h0 ⟨0, hm⟩
    rw [pixelSamplingMatrix_mulVec_one] at hrow
    simp at hrow
  · subst h
    subst hAeq
    intro h0
    have hrow := congrFun h0 i
    rw [pixelMaskMatrix_mulVec_one, hi] at hrow
    simp at hrow
  · subst h
    obtain ⟨hnn, hne⟩ := hDeblur
    have hex : ∃ i j : Fin m, A i j ≠ 0 := by
      by_contra! hall
      exact hne (Matrix.ext fun i j ↦ hall i j)
    obtain ⟨i, j, hij⟩ := hex
    have hij_pos : 0 < A i j := lt_of_le_of_ne (hnn i j) (Ne.symm hij)
    have hrow_pos : 0 < (A *ᵥ 1) i := by
      simpa [Matrix.mulVec, dotProduct] using
        hij_pos.trans_le (Finset.single_le_sum (fun k _ ↦ hnn i k) (Finset.mem_univ j))
    intro h0
    have hrow := congrFun h0 i
    rw [h0, Pi.zero_apply] at hrow_pos
    exact lt_irrefl 0 hrow_pos
  · obtain ⟨g₀, hg₀⟩ := Function.ne_iff.mp hh_ne
    have hsum_pos : 0 < ∑ g : G, h g :=
      Finset.sum_pos' (fun g _ ↦ hh_nn g)
        ⟨g₀, Finset.mem_univ g₀, lt_of_le_of_ne (hh_nn g₀) (Ne.symm hg₀)⟩
    intro h0
    have hrow := congrFun h0 ⟨0, hm⟩
    rw [← Matrix.mulVec_mulVec, pixelSamplingMatrix_mulVec] at hrow
    dsimp only at hrow
    rw [convBlurMatrix_mulVec_one, Pi.zero_apply] at hrow
    exact hsum_pos.ne' hrow

/-- Every imaging forward operator is nonzero. -/
theorem ne_zero_of_isImagingForwardOp {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsImagingForwardOp A) : A ≠ 0 := fun h0 ↦
  mulVec_one_ne_zero_of_isImagingForwardOp hA (by simp [h0])

private theorem isAdmissibleDenoiser_of_kernel_properties {m n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hσ : complexSpectrum W ⊆ Complex.ofReal '' Set.Icc 0 1)
    (hfix : fixedPointSubspace W = ℝ ∙ allOnesVec n)
    (hA : IsImagingForwardOp A) :
    IsAdmissibleDenoiser W A := by
  refine isAdmissibleDenoiser_of_forall hσ fun x hAx hWx ↦ ?_
  have hx_mem : x ∈ fixedPointSubspace W := mem_fixedPointSubspace_iff.mpr hWx
  rw [hfix, Submodule.mem_span_singleton] at hx_mem
  obtain ⟨c, rfl⟩ := hx_mem
  rw [map_smul] at hAx
  rcases smul_eq_zero.mp hAx with rfl | hA1
  · exact zero_smul ℝ _
  · exfalso
    apply mulVec_one_ne_zero_of_isImagingForwardOp hA
    exact congrArg WithLp.ofLp hA1

/-- The `NLM` kernel denoiser `nlmDenoiser K` paired with any imaging forward operator `A`
satisfies the spectral and range-nullspace admissibility condition. -/
theorem isAdmissibleDenoiser_nlmDenoiser {m n : ℕ} [NeZero n]
    {K : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hK_psd : K.PosSemidef) (hK_irr : K.IsIrreducible) (hK_diag : ∀ i, 0 < K i i)
    (hA : IsImagingForwardOp A) :
    IsAdmissibleDenoiser (nlmDenoiser K) A :=
  isAdmissibleDenoiser_of_kernel_properties
    (kernelDenoiser_properties hK_psd hK_irr hK_diag).2.2.2.2.2.2.1
    (fixedPointSubspace_nlmDenoiser hK_irr hK_diag)
    hA

/-- The `DSG-NLM` kernel denoiser `dsgNlmDenoiser K` paired with any imaging forward operator `A`
satisfies the spectral and range-nullspace admissibility condition. -/
theorem isAdmissibleDenoiser_dsgNlmDenoiser {m n : ℕ} [NeZero n]
    {K : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hK_psd : K.PosSemidef) (hK_irr : K.IsIrreducible) (hK_diag : ∀ i, 0 < K i i)
    (hA : IsImagingForwardOp A) :
    IsAdmissibleDenoiser (dsgNlmDenoiser K) A :=
  isAdmissibleDenoiser_of_kernel_properties
    (kernelDenoiser_properties hK_psd hK_irr hK_diag).2.2.2.2.2.2.2
    (fixedPointSubspace_dsgNlmDenoiser hK_irr hK_diag)
    hA

/-! ### Counterexample at \theta = 0 for the RED Iteration Operator -/

/-- Positive definite, irreducible `2 × 2` symmetric kernel matrix with diagonal entries `2` and
off-diagonal entries `1`. -/
def inpaintingCounterexampleKernel : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

/-- Symmetric `DSG-NLM` denoiser built from `inpaintingCounterexampleKernel`. -/
noncomputable def inpaintingCounterexampleDenoiser : Matrix (Fin 2) (Fin 2) ℝ :=
  dsgNlmDenoiser inpaintingCounterexampleKernel

/-- Single-pixel inpainting sampling operator in `ℝ^{1 × 2}` sampling pixel `0`. -/
def inpaintingCounterexampleOp : Matrix (Fin 1) (Fin 2) ℝ :=
  pixelSamplingMatrix (fun _ ↦ 0)

/-- Counterexample showing that at `\theta = 0`, the RED iteration operator
`redOperator W A \mu 0 = (I + \mu Aᵀ A)⁻¹` has eigenvalue `1`, even when `(W, A)` is a genuine
symmetric admissible `DSG-NLM` inpainting pair. -/
theorem not_complexSpectrum_redOperator_zero_subset_Ico :
    (inpaintingCounterexampleKernel).PosDef ∧
      (inpaintingCounterexampleKernel).PosSemidef ∧
      (inpaintingCounterexampleKernel).IsIrreducible ∧
      (∀ i, 0 < inpaintingCounterexampleKernel i i) ∧
      (inpaintingCounterexampleDenoiser).IsSymm ∧
      IsInpaintingOp inpaintingCounterexampleOp ∧
      IsAdmissibleDenoiser inpaintingCounterexampleDenoiser inpaintingCounterexampleOp ∧
      (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      (1 : ℂ) ∈
        complexSpectrum
          (redOperator inpaintingCounterexampleDenoiser inpaintingCounterexampleOp 1 0) ∧
      ¬ (complexSpectrum
          (redOperator inpaintingCounterexampleDenoiser inpaintingCounterexampleOp 1 0) ⊆
          Complex.ofReal '' Set.Ico 0 1) := by
  have hK_symm : inpaintingCounterexampleKernel.IsSymm := by
    ext i j
    simp [inpaintingCounterexampleKernel, eq_comm]
  have hK_pd : inpaintingCounterexampleKernel.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hK_symm) fun x hx ↦ ?_
    have hx_or : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    have hx_sq : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      rcases hx_or with h0 | h1
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
    have hq : x ⬝ᵥ (inpaintingCounterexampleKernel *ᵥ x) =
        (x 0 + x 1) ^ 2 + (x 0 ^ 2 + x 1 ^ 2) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, inpaintingCounterexampleKernel]
      ring
    rw [star_trivial, hq]
    linarith [sq_nonneg (x 0 + x 1)]
  have hK_psd : inpaintingCounterexampleKernel.PosSemidef := hK_pd.posSemidef
  have hK_pos : ∀ i j : Fin 2, 0 < inpaintingCounterexampleKernel i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [inpaintingCounterexampleKernel]
  have hK_irr : inpaintingCounterexampleKernel.IsIrreducible := by
    refine ⟨fun i j ↦ (hK_pos i j).le, fun i j ↦ ?_⟩
    exact ⟨@Quiver.Path.cons _ (Matrix.toQuiver inpaintingCounterexampleKernel) i i j
      (@Quiver.Path.nil _ (Matrix.toQuiver inpaintingCounterexampleKernel) i)
      (PLift.up (hK_pos i j)), by simp⟩
  have hK_diag : ∀ i : Fin 2, 0 < inpaintingCounterexampleKernel i i := fun i ↦ hK_pos i i
  have hW_symm : inpaintingCounterexampleDenoiser.IsSymm := isSymm_dsgNlmDenoiser hK_symm
  have hA_inp : IsInpaintingOp inpaintingCounterexampleOp :=
    Or.inl ⟨Nat.zero_lt_one, ⟨fun _ ↦ 0, rfl⟩⟩
  have hA_fwd : IsImagingForwardOp inpaintingCounterexampleOp := Or.inl hA_inp
  have hWA : IsAdmissibleDenoiser inpaintingCounterexampleDenoiser inpaintingCounterexampleOp :=
    isAdmissibleDenoiser_dsgNlmDenoiser hK_psd hK_irr hK_diag hA_fwd
  have h1_mem : (1 : ℂ) ∈
      complexSpectrum
        (redOperator inpaintingCounterexampleDenoiser inpaintingCounterexampleOp 1 0) := by
    rw [← Complex.ofReal_one, ofReal_mem_complexSpectrum_iff_mem_spectrum_real,
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    let v : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
    have hv : v ≠ 0 := fun h0 ↦ by
      have h1 := congrFun h0 1
      simp [v] at h1
    refine ⟨v, hv, ?_⟩
    have hAv : inpaintingCounterexampleOp *ᵥ v = 0 := by
      ext r
      simp [inpaintingCounterexampleOp, v]
    have hMv : (1 + (1 : ℝ) • (inpaintingCounterexampleOpᵀ * inpaintingCounterexampleOp)) *ᵥ v =
        v := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hAv,
        Matrix.mulVec_zero, smul_zero, add_zero]
    simp only [one_smul] at hMv
    rw [redOperator_def, zero_smul, zero_add, sub_zero]
    simp only [one_smul, Matrix.mul_one]
    nth_rw 1 [← hMv]
    have hinv :
        (1 + inpaintingCounterexampleOpᵀ * inpaintingCounterexampleOp)⁻¹ *
          (1 + inpaintingCounterexampleOpᵀ * inpaintingCounterexampleOp) = 1 := by
      simpa using inv_mul_one_add_smul_transpose_mul_self inpaintingCounterexampleOp zero_le_one
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hnot : ¬ (complexSpectrum
      (redOperator inpaintingCounterexampleDenoiser inpaintingCounterexampleOp 1 0) ⊆
      Complex.ofReal '' Set.Ico 0 1) := by
    intro hsub
    obtain ⟨t, ht, hteq⟩ := hsub h1_mem
    have ht1 : t = 1 := Complex.ofReal_injective (by simpa using hteq)
    linarith [ht.2]
  exact ⟨hK_pd, hK_psd, hK_irr, hK_diag, hW_symm, hA_inp, hWA, ⟨le_rfl, zero_le_one⟩,
    h1_mem, hnot⟩

end Papers.arxiv_2411_10808
