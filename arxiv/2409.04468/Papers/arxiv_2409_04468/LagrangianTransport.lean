module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Buzhardt, Phanindra Tallapragada,
   "Controlled fluid transport by the collective motion of microrotors", arXiv:2409.04468,
   https://arxiv.org/abs/2409.04468. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Title: Controlled fluid transport by the collective motion of microrotors
- Authors: Jake Buzhardt, Phanindra Tallapragada
- Source: arXiv:2409.04468 (v1), https://arxiv.org/abs/2409.04468
- Copyright © 2024 Jake Buzhardt and Phanindra Tallapragada, retained under CC BY 4.0.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- Disclaimer of warranties: Provided without warranties per Section 5 of CC BY 4.0.
- Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the source
  preprint; nothing herein implies endorsement by the original authors.
-/

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Analysis.ODE.NonautonomousFlow

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Finite-Time Cauchy–Green Strain Tensor, FTLE, and Lagrangian Transport

This module formalizes the finite-time Lagrangian transport and coherent-structure framework in
Section 5 of Buzhardt and Tallapragada, *Controlled fluid transport by the
collective motion of microrotors* (`arXiv:2409.04468v1`), under standard Lean axioms on
`EuclideanSpace ℝ n` and `Matrix n n ℝ`.

Reusing the canonical deformation gradient `Matrix.deformationMatrix` and right Cauchy–Green
strain tensor `Matrix.rightCauchyGreen` from `PaperLib.Analysis.Matrix.ContinuumStrain`,
together with `Matrix.ftle` from `PaperLib.Analysis.Matrix.WeightedNorm` and `ODE.nonautFlow`
from `PaperLib.Analysis.ODE.NonautonomousFlow`, we formalize:

1. **First-order perturbation asymptotic and linearized norm identity**: the Fréchet remainder
   `δx ↦ Φ (x + δx) - Φ x - (Matrix.deformationMatrix Φ x).toEuclideanLin δx` is `o(δx)` as
   `δx → 0`, and the leading-order displaced magnitude satisfies
   `‖J.toEuclideanLin δx‖ = √(δx ⬝ᵥ Matrix.rightCauchyGreen J *ᵥ δx)`.
2. **Spectral theory and maximal stretching direction**: `Matrix.rightCauchyGreen J` is real
   symmetric and positive semidefinite (and strictly positive definite iff `IsUnit J`,
   equivalently `J.det ≠ 0`); `√(cauchyGreenMaxEig J) = ‖J.toEuclideanLin‖` gives the sharp
   universal stretching bound `‖J.toEuclideanLin δx‖ ≤ √(cauchyGreenMaxEig J) * ‖δx‖` with
   attainment along a unit leading eigenvector of `Matrix.rightCauchyGreen J`.
3. **FTLE exponential growth law and nonautonomous ODE flows**: for `τ ≠ 0` and `J ≠ 0`,
   `exp (ftleOfJacobian τ J * |τ|) = √(cauchyGreenMaxEig J)` yields the universal bound
   `‖J.toEuclideanLin δx‖ ≤ ‖δx‖ * exp (ftleOfJacobian τ J * |τ|)` and exact exponential growth
   along every leading eigenvector of `Matrix.rightCauchyGreen J`. Connecting to `ODE.nonautFlow`,
   every `C¹` globally Lipschitz nonautonomous vector field has an invertible deformation matrix,
   strictly positive-definite Cauchy–Green tensor `flowCauchyGreen`, and strictly positive
   `cauchyGreenMaxEig` at every point.
4. **Area-preserving planar flows and forward/backward hyperbolic saddle LCS benchmark**: on
   `Fin 2`, `|J.det| = 1` forces `(Matrix.rightCauchyGreen J).det = 1`,
   `1 ≤ cauchyGreenMaxEig J`, and `0 ≤ ftleOfJacobian τ J` (vanishing iff
   `Matrix.rightCauchyGreen J = 1`, i.e. `J ∈ Matrix.orthogonalGroup (Fin 2) ℝ`). On the
   explicit planar hyperbolic saddle flow `saddleFlowMap`, `flowFTLE (saddleFlowMap r) t₀ τ x = r`
   holds for both forward (`0 < τ`) and backward (`τ < 0`) integration times, with maximal
   forward stretching along `!₂[1, 0]` (repelling direction) and maximal backward stretching along
   `!₂[0, 1]` (attracting direction).

## Main declarations

- `isLittleO_flow_perturbation`: first-order Fréchet perturbation expansion in terms of
  `Matrix.deformationMatrix Φ x`.
- `flowCauchyGreen`, `norm_toEuclideanLin_eq_sqrt_rightCauchyGreen`,
  `norm_fderiv_eq_sqrt_flowCauchyGreen`, `rightCauchyGreen_isHermitian`: finite-time
  Cauchy–Green strain tensor and linearized perturbation norm identities.
- `cauchyGreenMaxEig`, `cauchyGreenMinEig`, `cauchyGreenMaxEig_nonneg`,
  `cauchyGreenMaxEig_pos_iff`, `sqrt_cauchyGreenMaxEig_eq_opNorm`,
  `norm_toEuclideanLin_le_cauchyGreenMaxEig`,
  `norm_toEuclideanLin_eq_of_cauchyGreen_eigenvector`,
  `exists_unit_eigenvector_cauchyGreenMaxEig`: extremal Cauchy–Green eigenvalues, Euclidean
  operator-norm identity, universal deformation bound, and unit-eigenvector attainment.
- `ftleOfJacobian`, `flowFTLE`, `ftleOfJacobian_eq_log_div_two_mul_abs`,
  `exp_ftleOfJacobian_mul_abs`, `norm_toEuclideanLin_le_exp_ftleOfJacobian`,
  `norm_toEuclideanLin_eq_exp_ftleOfJacobian_of_eigenvector`: finite-time Lyapunov exponent
  (`Matrix.ftle`) and exponential stretching bounds/identities.
- `differentiable_nonautFlow_spatial`, `isUnit_deformationMatrix_nonautFlow`,
  `posDef_flowCauchyGreen_nonautFlow`, `cauchyGreenMaxEig_nonautFlow_pos`: unconditional
  invertibility and strict Cauchy–Green positivity for `C¹` globally Lipschitz nonautonomous ODE
  flows (`ODE.nonautFlow`).
- `det_rightCauchyGreen_eq_one_of_abs_det_eq_one`, `cauchyGreenMaxEig_mul_minEig_fin_two`,
  `one_le_cauchyGreenMaxEig_of_abs_det_eq_one`, `ftleOfJacobian_nonneg_of_abs_det_eq_one`,
  `ftleOfJacobian_eq_zero_iff_rightCauchyGreen_eq_one`: area-preserving planar (`Fin 2`)
  spectral product, eigenvalue lower bound, and FTLE nonnegativity/rigidity.
- `saddleFlowMap`, `deformationMatrix_saddleFlowMap`,
  `abs_det_deformationMatrix_saddleFlowMap`, `flowFTLE_saddleFlowMap`,
  `saddleFlowMap_forward_max_stretching`, `saddleFlowMap_backward_max_stretching`: explicit
  planar hyperbolic saddle flow benchmark in forward and backward integration time.

## Source correspondence

`main.tex`, Section 5:
- Unnumbered perturbation display (lines 503–509): `Matrix.deformationMatrix`,
  `Matrix.deformationMatrix_mulVec`, `isLittleO_flow_perturbation`.
- Equations (18a)–(18b) and (19) (lines 512–533): `Matrix.rightCauchyGreen`,
  `flowCauchyGreen`, `norm_toEuclideanLin_eq_sqrt_rightCauchyGreen`,
  `norm_fderiv_eq_sqrt_flowCauchyGreen`, `Matrix.isSymm_rightCauchyGreen`,
  `Matrix.posSemidef_rightCauchyGreen`, `Matrix.posDef_rightCauchyGreen_iff_isUnit`.
- Equation (20) (lines 534–542): `cauchyGreenMaxEig`, `cauchyGreenMinEig`,
  `norm_toEuclideanLin_le_cauchyGreenMaxEig`,
  `norm_toEuclideanLin_eq_of_cauchyGreen_eigenvector`,
  `exists_unit_eigenvector_cauchyGreenMaxEig`, `sqrt_cauchyGreenMaxEig_eq_opNorm`.
- Equations (21)–(22) (`\label{eq:ftle}`, lines 543–553): `ftleOfJacobian`, `flowFTLE`,
  `exp_ftleOfJacobian_mul_abs`, `norm_toEuclideanLin_le_exp_ftleOfJacobian`,
  `norm_toEuclideanLin_eq_exp_ftleOfJacobian_of_eigenvector`, together with nonautonomous ODE
  flow regularity (`isUnit_deformationMatrix_nonautFlow`, `posDef_flowCauchyGreen_nonautFlow`),
  area-preserving planar FTLE theory, and the forward/backward hyperbolic saddle LCS benchmark
  (`saddleFlowMap`).

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Filter Function Matrix Real Set Topology
open scoped ComplexOrder ContDiff InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2409_04468

/-! ### 1. Flow-Map Perturbation and Cauchy–Green Strain Tensor -/

section FlowCauchyGreen

section Basic

variable {n : Type*} [Fintype n]

/-- Over `ℝ`, `Matrix.rightCauchyGreen J` (`Jᵀ * J`) coincides with `Jᴴ * J`. -/
theorem rightCauchyGreen_eq_conjTranspose_mul_self (J : Matrix n n ℝ) :
    Matrix.rightCauchyGreen J = Jᴴ * J := by
  rw [Matrix.rightCauchyGreen_def, conjTranspose_eq_transpose_of_trivial]

/-- The right Cauchy–Green strain tensor `Jᵀ * J` is Hermitian (`IsHermitian`). -/
theorem rightCauchyGreen_isHermitian (J : Matrix n n ℝ) :
    (Matrix.rightCauchyGreen J).IsHermitian := by
  rw [rightCauchyGreen_eq_conjTranspose_mul_self]
  exact isHermitian_conjTranspose_mul_self J

/-- `Matrix.rightCauchyGreen J = 0` if and only if `J = 0`. -/
@[simp, grind =]
theorem rightCauchyGreen_eq_zero_iff (J : Matrix n n ℝ) :
    Matrix.rightCauchyGreen J = 0 ↔ J = 0 := by
  rw [rightCauchyGreen_eq_conjTranspose_mul_self,
    ← (posSemidef_conjTranspose_mul_self J).trace_eq_zero_iff,
    trace_conjTranspose_mul_self_eq_zero_iff]

private lemma norm_sq_ofLp_eq_dotProduct (v : EuclideanSpace ℝ n) :
    ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

/-- Quadratic-form nonnegativity `0 ≤ δx ⬝ᵥ (Matrix.rightCauchyGreen J *ᵥ δx)`. -/
theorem dotProduct_rightCauchyGreen_nonneg (J : Matrix n n ℝ) (δx : n → ℝ) :
    0 ≤ dotProduct δx (Matrix.rightCauchyGreen J *ᵥ δx) := by
  have h : dotProduct δx (Matrix.rightCauchyGreen J *ᵥ δx) = (J *ᵥ δx) ⬝ᵥ (J *ᵥ δx) := by
    rw [Matrix.rightCauchyGreen_def, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [h, ← norm_sq_ofLp_eq_dotProduct (WithLp.toLp 2 (J *ᵥ δx))]
  exact sq_nonneg _

/-- Scalar-multiplied dot-product identity
`√(δx ⬝ᵥ (c • δx)) = √c * ‖δx‖` for `0 ≤ c` and `δx : EuclideanSpace ℝ n`. -/
theorem sqrt_dotProduct_smul_eq_sqrt_mul_norm {c : ℝ} (hc : 0 ≤ c) (δx : EuclideanSpace ℝ n) :
    Real.sqrt (dotProduct (WithLp.ofLp δx) (c • WithLp.ofLp δx)) = Real.sqrt c * ‖δx‖ := by
  rw [dotProduct_smul, smul_eq_mul, ← norm_sq_ofLp_eq_dotProduct,
    Real.sqrt_mul hc, Real.sqrt_sq (norm_nonneg δx)]

end Basic

section FlowNorm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- First-order Fréchet perturbation expansion of a differentiable flow map `Φ` at `x`:
`Φ (x + δx) - Φ x - (Matrix.deformationMatrix Φ x).toEuclideanLin δx = o(δx)` as `δx → 0`. -/
theorem isLittleO_flow_perturbation {Φ : EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {x : EuclideanSpace ℝ n} (hΦ : DifferentiableAt ℝ Φ x) :
    (fun δx ↦ Φ (x + δx) - Φ x - (Matrix.deformationMatrix Φ x).toEuclideanLin δx) =o[𝓝 0]
      (fun δx ↦ δx) := by
  simpa only [Matrix.deformationMatrix_mulVec] using
    hasFDerivAt_iff_isLittleO_nhds_zero.mp hΦ.hasFDerivAt

/-- **Flow-map Cauchy–Green strain tensor** at `x : EuclideanSpace ℝ n`, defined as the
right Cauchy–Green deformation tensor `Matrix.rightCauchyGreen (Matrix.deformationMatrix Φ x)`. -/
noncomputable def flowCauchyGreen
    (Φ : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (x : EuclideanSpace ℝ n) : Matrix n n ℝ :=
  Matrix.rightCauchyGreen (Matrix.deformationMatrix Φ x)

/-- Defining equality for `flowCauchyGreen`. -/
theorem flowCauchyGreen_def
    (Φ : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (x : EuclideanSpace ℝ n) :
    flowCauchyGreen Φ x = Matrix.rightCauchyGreen (Matrix.deformationMatrix Φ x) := rfl

@[simp, grind =]
theorem det_rightCauchyGreen (J : Matrix n n ℝ) :
    (Matrix.rightCauchyGreen J).det = J.det ^ 2 := by
  rw [Matrix.rightCauchyGreen_def, det_mul, det_transpose, sq]

/-- **Linearized perturbation norm identity**:
`‖J.toEuclideanLin δx‖ = √(δx ⬝ᵥ (Matrix.rightCauchyGreen J *ᵥ δx))` for every
`δx : EuclideanSpace ℝ n`. -/
theorem norm_toEuclideanLin_eq_sqrt_rightCauchyGreen
    (J : Matrix n n ℝ) (δx : EuclideanSpace ℝ n) :
    ‖J.toEuclideanLin δx‖ =
      Real.sqrt (dotProduct (WithLp.ofLp δx) (Matrix.rightCauchyGreen J *ᵥ WithLp.ofLp δx)) := by
  have hsq : ‖J.toEuclideanLin δx‖ ^ 2 =
      dotProduct (WithLp.ofLp δx) (Matrix.rightCauchyGreen J *ᵥ WithLp.ofLp δx) := by
    rw [← Matrix.inner_rightCauchyGreen_toEuclideanLin,
      EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, WithLp.ofLp_toLp]
    simp [dotProduct_comm]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- **Flow-map linearized perturbation norm identity**: for any map `Φ` on `EuclideanSpace ℝ n`,
`‖fderiv ℝ Φ x δx‖ = √(δx ⬝ᵥ (flowCauchyGreen Φ x *ᵥ δx))`. -/
theorem norm_fderiv_eq_sqrt_flowCauchyGreen
    (Φ : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (x δx : EuclideanSpace ℝ n) :
    ‖fderiv ℝ Φ x δx‖ =
      Real.sqrt (dotProduct (WithLp.ofLp δx) (flowCauchyGreen Φ x *ᵥ WithLp.ofLp δx)) := by
  rw [← Matrix.deformationMatrix_mulVec, flowCauchyGreen_def,
    norm_toEuclideanLin_eq_sqrt_rightCauchyGreen]

end FlowNorm

end FlowCauchyGreen

/-! ### 2. Leading Eigenvalue and Maximal Deformation Direction -/

section ExtremeStretching

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- **Leading Cauchy–Green eigenvalue** `λ_max(Jᵀ J)` on a nonempty finite index type `n`. -/
noncomputable def cauchyGreenMaxEig (J : Matrix n n ℝ) : ℝ :=
  (rightCauchyGreen_isHermitian J).maxEigenvalue

/-- **Smallest Cauchy–Green eigenvalue** `λ_min(Jᵀ J)` on a nonempty finite index type `n`. -/
noncomputable def cauchyGreenMinEig (J : Matrix n n ℝ) : ℝ :=
  (rightCauchyGreen_isHermitian J).minEigenvalue

/-- Defining equality for `cauchyGreenMaxEig`. -/
theorem cauchyGreenMaxEig_def (J : Matrix n n ℝ) :
    cauchyGreenMaxEig J = (rightCauchyGreen_isHermitian J).maxEigenvalue := rfl

/-- Defining equality for `cauchyGreenMinEig`. -/
theorem cauchyGreenMinEig_def (J : Matrix n n ℝ) :
    cauchyGreenMinEig J = (rightCauchyGreen_isHermitian J).minEigenvalue := rfl

/-- The smallest Cauchy–Green eigenvalue is nonnegative: `0 ≤ cauchyGreenMinEig J`. -/
theorem cauchyGreenMinEig_nonneg (J : Matrix n n ℝ) : 0 ≤ cauchyGreenMinEig J :=
  (rightCauchyGreen_isHermitian J).posSemidef_iff_minEigenvalue_nonneg.mp
    (Matrix.posSemidef_rightCauchyGreen J)

/-- Ordering `cauchyGreenMinEig J ≤ cauchyGreenMaxEig J` of extremal Cauchy–Green eigenvalues. -/
theorem cauchyGreenMinEig_le_maxEig (J : Matrix n n ℝ) :
    cauchyGreenMinEig J ≤ cauchyGreenMaxEig J :=
  (rightCauchyGreen_isHermitian J).minEigenvalue_le_maxEigenvalue

/-- Nonnegativity of the leading Cauchy–Green eigenvalue: `0 ≤ cauchyGreenMaxEig J`. -/
theorem cauchyGreenMaxEig_nonneg (J : Matrix n n ℝ) : 0 ≤ cauchyGreenMaxEig J :=
  (cauchyGreenMinEig_nonneg J).trans (cauchyGreenMinEig_le_maxEig J)

/-- The spectral norm of `Matrix.rightCauchyGreen J` equals `cauchyGreenMaxEig J`. -/
theorem l2_opNorm_rightCauchyGreen_eq_maxEig (J : Matrix n n ℝ) :
    ‖Matrix.rightCauchyGreen J‖ = cauchyGreenMaxEig J :=
  (Matrix.posSemidef_rightCauchyGreen J).l2_opNorm_eq_maxEigenvalue

/-- `cauchyGreenMaxEig J = ‖J‖ ^ 2` in the Euclidean `L²` matrix operator norm. -/
theorem cauchyGreenMaxEig_eq_l2_opNorm_sq (J : Matrix n n ℝ) :
    cauchyGreenMaxEig J = ‖J‖ ^ 2 := by
  rw [← l2_opNorm_rightCauchyGreen_eq_maxEig, rightCauchyGreen_eq_conjTranspose_mul_self,
    l2_opNorm_conjTranspose_mul_self, sq]

@[simp, grind =]
theorem cauchyGreenMaxEig_zero : cauchyGreenMaxEig (0 : Matrix n n ℝ) = 0 := by
  rw [cauchyGreenMaxEig_eq_l2_opNorm_sq, norm_zero, zero_pow two_ne_zero]

@[simp, grind =]
theorem cauchyGreenMaxEig_one : cauchyGreenMaxEig (1 : Matrix n n ℝ) = 1 := by
  rw [← l2_opNorm_rightCauchyGreen_eq_maxEig, Matrix.rightCauchyGreen_one,
    (PosDef.one : (1 : Matrix n n ℝ).PosDef).posSemidef.l2_opNorm_eq_maxEigenvalue,
    IsHermitian.maxEigenvalue_one]

@[simp, grind =]
theorem cauchyGreenMinEig_one : cauchyGreenMinEig (1 : Matrix n n ℝ) = 1 := by
  rw [cauchyGreenMinEig_def,
    IsHermitian.minEigenvalue_congr Matrix.rightCauchyGreen_one (rightCauchyGreen_isHermitian 1)
      isHermitian_one,
    IsHermitian.minEigenvalue_one]

/-- Strict positivity characterization: `0 < cauchyGreenMaxEig J ↔ J ≠ 0`. -/
theorem cauchyGreenMaxEig_pos_iff (J : Matrix n n ℝ) :
    0 < cauchyGreenMaxEig J ↔ J ≠ 0 := by
  rw [cauchyGreenMaxEig_eq_l2_opNorm_sq, sq_pos_iff, norm_ne_zero_iff]

/-- Every invertible Jacobian `J` has strictly positive `cauchyGreenMinEig J`. -/
theorem cauchyGreenMinEig_pos_of_isUnit {J : Matrix n n ℝ} (hJ : IsUnit J) :
    0 < cauchyGreenMinEig J :=
  (Matrix.posDef_rightCauchyGreen_of_isUnit hJ).minEigenvalue_pos

/-- Every invertible Jacobian `J` has strictly positive `cauchyGreenMaxEig J`. -/
theorem cauchyGreenMaxEig_pos_of_isUnit {J : Matrix n n ℝ} (hJ : IsUnit J) :
    0 < cauchyGreenMaxEig J :=
  (cauchyGreenMinEig_pos_of_isUnit hJ).trans_le (cauchyGreenMinEig_le_maxEig J)

/-- **Euclidean operator-norm identity**: `√(cauchyGreenMaxEig J) = ‖toEuclideanCLM J‖` (the
operator norm of `J.toEuclideanLin` on `EuclideanSpace ℝ n`). -/
theorem sqrt_cauchyGreenMaxEig_eq_opNorm (J : Matrix n n ℝ) :
    Real.sqrt (cauchyGreenMaxEig J) = ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) J‖ := by
  rw [cauchyGreenMaxEig_eq_l2_opNorm_sq, Real.sqrt_sq (norm_nonneg J), l2_opNorm_toEuclideanCLM]

/-- **Universal maximal-stretching upper bound (quadratic-form display)**: for every perturbation
`δx : EuclideanSpace ℝ n`,
`‖J.toEuclideanLin δx‖ ≤ √(δx ⬝ᵥ (cauchyGreenMaxEig J • δx))`. -/
theorem norm_toEuclideanLin_le_sqrt_dotProduct_cauchyGreenMaxEig
    (J : Matrix n n ℝ) (δx : EuclideanSpace ℝ n) :
    ‖J.toEuclideanLin δx‖ ≤
      Real.sqrt (dotProduct (WithLp.ofLp δx) (cauchyGreenMaxEig J • WithLp.ofLp δx)) := by
  rw [norm_toEuclideanLin_eq_sqrt_rightCauchyGreen]
  refine Real.sqrt_le_sqrt ?_
  rw [dotProduct_smul, smul_eq_mul, cauchyGreenMaxEig_def]
  exact (rightCauchyGreen_isHermitian J).dotProduct_le_maxEigenvalue_mul δx.ofLp

/-- **Universal maximal-stretching upper bound (norm form)**: for every `δx : EuclideanSpace ℝ n`,
`‖J.toEuclideanLin δx‖ ≤ √(cauchyGreenMaxEig J) * ‖δx‖` (with the right-hand side equal to
`√(δx ⬝ᵥ (cauchyGreenMaxEig J • δx))`). -/
theorem norm_toEuclideanLin_le_cauchyGreenMaxEig
    (J : Matrix n n ℝ) (δx : EuclideanSpace ℝ n) :
    ‖J.toEuclideanLin δx‖ ≤ Real.sqrt (cauchyGreenMaxEig J) * ‖δx‖ := by
  rw [← sqrt_dotProduct_smul_eq_sqrt_mul_norm (cauchyGreenMaxEig_nonneg J) δx]
  exact norm_toEuclideanLin_le_sqrt_dotProduct_cauchyGreenMaxEig J δx

/-- **Exact deformation magnitude along any leading eigenvector**: if `δx : EuclideanSpace ℝ n`
satisfies `Matrix.rightCauchyGreen J *ᵥ δx = cauchyGreenMaxEig J • δx`, then
`‖J.toEuclideanLin δx‖ = √(δx ⬝ᵥ (cauchyGreenMaxEig J • δx)) = √(cauchyGreenMaxEig J) * ‖δx‖`.
-/
theorem norm_toEuclideanLin_eq_of_cauchyGreen_eigenvector
    {J : Matrix n n ℝ} {δx : EuclideanSpace ℝ n}
    (heig : Matrix.rightCauchyGreen J *ᵥ WithLp.ofLp δx =
      cauchyGreenMaxEig J • WithLp.ofLp δx) :
    ‖J.toEuclideanLin δx‖ =
        Real.sqrt (dotProduct (WithLp.ofLp δx) (cauchyGreenMaxEig J • WithLp.ofLp δx)) ∧
      ‖J.toEuclideanLin δx‖ = Real.sqrt (cauchyGreenMaxEig J) * ‖δx‖ := by
  have h1 : ‖J.toEuclideanLin δx‖ =
      Real.sqrt (dotProduct (WithLp.ofLp δx) (cauchyGreenMaxEig J • WithLp.ofLp δx)) := by
    rw [norm_toEuclideanLin_eq_sqrt_rightCauchyGreen, heig]
  exact ⟨h1, h1.trans (sqrt_dotProduct_smul_eq_sqrt_mul_norm (cauchyGreenMaxEig_nonneg J) δx)⟩

/-- **Existence of a unit maximal-stretching eigenvector**: there exists a unit vector
`v : EuclideanSpace ℝ n` (`‖v‖ = 1`) that is a `cauchyGreenMaxEig J`-eigenvector of
`Matrix.rightCauchyGreen J` and attains maximal stretching `‖J.toEuclideanLin (c • v)‖ =
√(cauchyGreenMaxEig J) * ‖c • v‖` along the entire line `ℝ ∙ v`. -/
theorem exists_unit_eigenvector_cauchyGreenMaxEig (J : Matrix n n ℝ) :
    ∃ v : EuclideanSpace ℝ n, ‖v‖ = 1 ∧
      Matrix.rightCauchyGreen J *ᵥ WithLp.ofLp v = cauchyGreenMaxEig J • WithLp.ofLp v ∧
      ∀ c : ℝ, ‖J.toEuclideanLin (c • v)‖ = Real.sqrt (cauchyGreenMaxEig J) * ‖c • v‖ := by
  obtain ⟨v, hv_norm, hv_eig, _⟩ := exists_unit_eigenvector_conjTranspose_mul_self J
  have hv_cg : Matrix.rightCauchyGreen J *ᵥ WithLp.ofLp v =
      cauchyGreenMaxEig J • WithLp.ofLp v := by
    have h1 := congrArg (WithLp.ofLp (p := 2) (V := n → ℝ)) hv_eig
    simpa only [rightCauchyGreen_eq_conjTranspose_mul_self, toLpLin_apply, WithLp.ofLp_toLp,
      WithLp.ofLp_smul, cauchyGreenMaxEig_eq_l2_opNorm_sq, RCLike.ofReal_real_eq_id, id_eq] using h1
  refine ⟨v, hv_norm, hv_cg, fun c ↦ ?_⟩
  refine (norm_toEuclideanLin_eq_of_cauchyGreen_eigenvector ?_).2
  rw [WithLp.ofLp_smul, mulVec_smul, hv_cg, smul_comm]

end ExtremeStretching

/-! ### 3. Finite-Time Lyapunov Exponent (FTLE) and Nonautonomous ODE Flows -/

section FTLE

section JacobianFTLE

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- **Finite-time Lyapunov exponent of a Jacobian matrix** `J` over integration timespan `τ`,
defined via `Matrix.ftle`: `σ = Matrix.ftle (√(λ_max(Jᵀ J))) |τ| = (1 / |τ|) * log √(λ_max(Jᵀ J))`.
-/
noncomputable def ftleOfJacobian (τ : ℝ) (J : Matrix n n ℝ) : ℝ :=
  Matrix.ftle (Real.sqrt (cauchyGreenMaxEig J)) |τ|

/-- Defining equality for `ftleOfJacobian` in terms of `Matrix.ftle`. -/
theorem ftleOfJacobian_def (τ : ℝ) (J : Matrix n n ℝ) :
    ftleOfJacobian τ J = Matrix.ftle (Real.sqrt (cauchyGreenMaxEig J)) |τ| := rfl

/-- Explicit `(1 / |τ|) * log √(λ_max(Jᵀ J))` form matching Eq.. -/
theorem ftleOfJacobian_eq_one_div_mul_log (τ : ℝ) (J : Matrix n n ℝ) :
    ftleOfJacobian τ J = (1 / |τ|) * Real.log (Real.sqrt (cauchyGreenMaxEig J)) := by
  rw [ftleOfJacobian_def, Matrix.ftle_def]
  ring

/-- **Flow-map Finite-Time Lyapunov Exponent (FTLE)**: for a two-parameter flow
map `Φ`, initial time `t₀`, integration timespan `τ`, and initial position `x : EuclideanSpace ℝ n`,
`flowFTLE Φ t₀ τ x = (1 / |τ|) * log √(λ_max(C(t₀, τ, x)))`. -/
noncomputable def flowFTLE
    (Φ : ℝ → ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (t₀ τ : ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  ftleOfJacobian τ (Matrix.deformationMatrix (Φ t₀ (t₀ + τ)) x)

/-- Defining equality for `flowFTLE`. -/
theorem flowFTLE_def
    (Φ : ℝ → ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (t₀ τ : ℝ) (x : EuclideanSpace ℝ n) :
    flowFTLE Φ t₀ τ x =
      ftleOfJacobian τ (Matrix.deformationMatrix (Φ t₀ (t₀ + τ)) x) := rfl

@[simp, grind =]
theorem ftleOfJacobian_neg_time (τ : ℝ) (J : Matrix n n ℝ) :
    ftleOfJacobian (-τ) J = ftleOfJacobian τ J := by
  simp [ftleOfJacobian_def]

@[simp, grind =]
theorem ftleOfJacobian_one (τ : ℝ) :
    ftleOfJacobian τ (1 : Matrix n n ℝ) = 0 := by
  simp [ftleOfJacobian_def, Matrix.ftle_one]

/-- Half-logarithm form of `ftleOfJacobian`: `ftleOfJacobian τ J = log (cauchyGreenMaxEig J) /
(2 * |τ|)`. -/
theorem ftleOfJacobian_eq_log_div_two_mul_abs (τ : ℝ) (J : Matrix n n ℝ) :
    ftleOfJacobian τ J = Real.log (cauchyGreenMaxEig J) / (2 * |τ|) := by
  rw [ftleOfJacobian_eq_one_div_mul_log, Real.log_sqrt (cauchyGreenMaxEig_nonneg J)]
  ring

/-- Operator-norm logarithm form of `ftleOfJacobian`:
`ftleOfJacobian τ J = log ‖toEuclideanCLM J‖ / |τ|`. -/
theorem ftleOfJacobian_eq_operatorNorm_log_div_abs (τ : ℝ) (J : Matrix n n ℝ) :
    ftleOfJacobian τ J =
      Real.log ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) J‖ / |τ| := by
  rw [ftleOfJacobian_def, Matrix.ftle_def, sqrt_cauchyGreenMaxEig_eq_opNorm]

/-- **Exponential recovery of the maximal stretching factor**: for `τ ≠ 0` and `J ≠ 0`,
`exp (ftleOfJacobian τ J * |τ|) = √(cauchyGreenMaxEig J)`. -/
theorem exp_ftleOfJacobian_mul_abs {τ : ℝ} {J : Matrix n n ℝ} (hτ : τ ≠ 0) (hJ : J ≠ 0) :
    Real.exp (ftleOfJacobian τ J * |τ|) = Real.sqrt (cauchyGreenMaxEig J) := by
  rw [mul_comm, ftleOfJacobian_def]
  exact Matrix.exp_mul_ftle (Real.sqrt_pos.mpr ((cauchyGreenMaxEig_pos_iff J).mpr hJ))
    (abs_pos.mpr hτ)

/-- Specialization of `exp_ftleOfJacobian_mul_abs` to an invertible Jacobian `IsUnit J`. -/
theorem exp_ftleOfJacobian_mul_abs_of_isUnit {τ : ℝ} {J : Matrix n n ℝ}
    (hJ : IsUnit J) (hτ : τ ≠ 0) :
    Real.exp (ftleOfJacobian τ J * |τ|) = Real.sqrt (cauchyGreenMaxEig J) :=
  exp_ftleOfJacobian_mul_abs hτ hJ.ne_zero

/-- **Universal FTLE exponential stretching upper bound**: for `τ ≠ 0`, `J ≠ 0`, and every
perturbation `δx : EuclideanSpace ℝ n`,
`‖J.toEuclideanLin δx‖ ≤ ‖δx‖ * exp (ftleOfJacobian τ J * |τ|)`. -/
theorem norm_toEuclideanLin_le_exp_ftleOfJacobian {τ : ℝ} {J : Matrix n n ℝ}
    (hτ : τ ≠ 0) (hJ : J ≠ 0) (δx : EuclideanSpace ℝ n) :
    ‖J.toEuclideanLin δx‖ ≤ ‖δx‖ * Real.exp (ftleOfJacobian τ J * |τ|) := by
  rw [exp_ftleOfJacobian_mul_abs hτ hJ, mul_comm]
  exact norm_toEuclideanLin_le_cauchyGreenMaxEig J δx

/-- **Exact FTLE exponential stretching along maximal deformation directions**: for `τ ≠ 0`,
`J ≠ 0`, and any leading eigenvector `δx`
(`Matrix.rightCauchyGreen J *ᵥ δx = cauchyGreenMaxEig J • δx`),
`‖J.toEuclideanLin δx‖ = ‖δx‖ * exp (ftleOfJacobian τ J * |τ|)`. -/
theorem norm_toEuclideanLin_eq_exp_ftleOfJacobian_of_eigenvector {τ : ℝ} {J : Matrix n n ℝ}
    (hτ : τ ≠ 0) (hJ : J ≠ 0) {δx : EuclideanSpace ℝ n}
    (heig : Matrix.rightCauchyGreen J *ᵥ WithLp.ofLp δx =
      cauchyGreenMaxEig J • WithLp.ofLp δx) :
    ‖J.toEuclideanLin δx‖ = ‖δx‖ * Real.exp (ftleOfJacobian τ J * |τ|) := by
  rw [exp_ftleOfJacobian_mul_abs hτ hJ, mul_comm,
    (norm_toEuclideanLin_eq_of_cauchyGreen_eigenvector heig).2]

/-- **Flow-map FTLE exponential stretching law**: if `τ ≠ 0` and
`Matrix.deformationMatrix (Φ t₀ (t₀ + τ)) x ≠ 0`, then
`‖fderiv ℝ (Φ t₀ (t₀ + τ)) x δx‖ ≤ ‖δx‖ * exp (flowFTLE Φ t₀ τ x * |τ|)` for all `δx`, with
equality whenever `δx` is a leading eigenvector of `flowCauchyGreen (Φ t₀ (t₀ + τ)) x`. -/
theorem norm_fderiv_le_and_eq_exp_flowFTLE
    {Φ : ℝ → ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n} {t₀ τ : ℝ} {x : EuclideanSpace ℝ n}
    (hτ : τ ≠ 0) (hJ : Matrix.deformationMatrix (Φ t₀ (t₀ + τ)) x ≠ 0) :
    (∀ δx : EuclideanSpace ℝ n,
      ‖fderiv ℝ (Φ t₀ (t₀ + τ)) x δx‖ ≤ ‖δx‖ * Real.exp (flowFTLE Φ t₀ τ x * |τ|)) ∧
    (∀ δx : EuclideanSpace ℝ n,
      flowCauchyGreen (Φ t₀ (t₀ + τ)) x *ᵥ WithLp.ofLp δx =
        cauchyGreenMaxEig (Matrix.deformationMatrix (Φ t₀ (t₀ + τ)) x) • WithLp.ofLp δx →
      ‖fderiv ℝ (Φ t₀ (t₀ + τ)) x δx‖ = ‖δx‖ * Real.exp (flowFTLE Φ t₀ τ x * |τ|)) := by
  refine ⟨fun δx ↦ ?_, fun δx heig ↦ ?_⟩
  · rw [← Matrix.deformationMatrix_mulVec, flowFTLE_def]
    exact norm_toEuclideanLin_le_exp_ftleOfJacobian hτ hJ δx
  · rw [← Matrix.deformationMatrix_mulVec, flowFTLE_def]
    exact norm_toEuclideanLin_eq_exp_ftleOfJacobian_of_eigenvector hτ hJ heig

end JacobianFTLE

/-! ### 3b. Connection to `C¹` Globally Lipschitz Nonautonomous ODE Flows -/

section NonautonomousODEFlow

section Differentiability

variable {n : Type*} [Fintype n]

/-- Spatial differentiability of `x ↦ ODE.nonautFlow F a b t₀ x t` on `EuclideanSpace ℝ n` for a
`C¹` globally Lipschitz nonautonomous vector field `F` on `[a, b]`. -/
theorem differentiable_nonautFlow_spatial
    {F : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n} {a b K t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hF_smooth : ∀ s ∈ Icc a b, ContDiff ℝ 1 (F s))
    (hF_iter : ∀ k : ℕ, (k : ℕ∞) ≤ 1 →
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ n ↦ iteratedFDeriv ℝ k (F p.1) p.2)
        (Icc a b ×ˢ univ))
    (hF_lip : ∀ s ∈ Icc a b, ∀ x y, ‖F s x - F s y‖ ≤ K * ‖x - y‖) :
    Differentiable ℝ (fun x : EuclideanSpace ℝ n ↦ ODE.nonautFlow F a b t₀ x t) := by
  have hcd : ContDiff ℝ ((0 : ℕ∞) + 1)
      (fun x : EuclideanSpace ℝ n ↦ ODE.nonautFlow F a b t₀ x t) :=
    ODE.contDiff_nonautFlow (n := 0) ht₀ ht (by simpa using hF_smooth)
      (by simpa using hF_iter) hF_lip
  exact (show ContDiff ℝ 1 _ by simpa using hcd).differentiable one_ne_zero

end Differentiability

section JacobianInvertibility

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Invertibility of the flow-map Jacobian of `ODE.nonautFlow`**: for a `C¹` globally Lipschitz
nonautonomous vector field `F` on `[a, b]` with `t₀, t₀ + τ ∈ [a, b]`, the spatial Jacobian matrix
`Matrix.deformationMatrix (fun x ↦ ODE.nonautFlow F a b t₀ x (t₀ + τ)) x` is invertible (`IsUnit`,
hence `det ≠ 0`) at every `x : EuclideanSpace ℝ n`. -/
theorem isUnit_deformationMatrix_nonautFlow
    {F : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n} {a b K t₀ τ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t₀ + τ ∈ Icc a b)
    (hF_smooth : ∀ s ∈ Icc a b, ContDiff ℝ 1 (F s))
    (hF_iter : ∀ k : ℕ, (k : ℕ∞) ≤ 1 →
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ n ↦ iteratedFDeriv ℝ k (F p.1) p.2)
        (Icc a b ×ˢ univ))
    (hF_lip : ∀ s ∈ Icc a b, ∀ x y, ‖F s x - F s y‖ ≤ K * ‖x - y‖)
    (x : EuclideanSpace ℝ n) :
    IsUnit (Matrix.deformationMatrix (fun y ↦ ODE.nonautFlow F a b t₀ y (t₀ + τ)) x) := by
  set Φ_fwd : EuclideanSpace ℝ n → EuclideanSpace ℝ n :=
    fun y ↦ ODE.nonautFlow F a b t₀ y (t₀ + τ)
  set Φ_bwd : EuclideanSpace ℝ n → EuclideanSpace ℝ n :=
    fun z ↦ ODE.nonautFlow F a b (t₀ + τ) z t₀
  have hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ) := by
    have h0 := hF_iter 0 (by simp)
    refine ContinuousOn.congr (f := fun p : ℝ × EuclideanSpace ℝ n ↦
        iteratedFDeriv ℝ 0 (F p.1) p.2 Fin.elim0) ?_ fun p _ ↦ ?_
    · exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ EuclideanSpace ℝ n)
        (EuclideanSpace ℝ n) Fin.elim0).continuous.comp_continuousOn h0
    · simp [uncurry]
  have hdiff_fwd := differentiable_nonautFlow_spatial ht₀ ht hF_smooth hF_iter hF_lip
  have hdiff_bwd := differentiable_nonautFlow_spatial ht ht₀ hF_smooth hF_iter hF_lip
  have hcomp_id : Φ_bwd ∘ Φ_fwd = id :=
    funext fun y ↦ ODE.nonautFlow_inv ht₀ ht hF_cont hF_lip y
  have hmul : Matrix.deformationMatrix Φ_bwd (Φ_fwd x) *
      Matrix.deformationMatrix Φ_fwd x = 1 := by
    rw [← Matrix.deformationMatrix_comp (hdiff_bwd (Φ_fwd x)) (hdiff_fwd x), hcomp_id,
      Matrix.deformationMatrix_id]
  have hdet_one : (Matrix.deformationMatrix Φ_bwd (Φ_fwd x)).det *
      (Matrix.deformationMatrix Φ_fwd x).det = 1 := by
    rw [← det_mul, hmul, det_one]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hdet_one))

/-- **Strict positive definiteness of the Cauchy–Green tensor for `ODE.nonautFlow`**: at every
`x : EuclideanSpace ℝ n`, `flowCauchyGreen (fun y ↦ ODE.nonautFlow F a b t₀ y (t₀ + τ)) x` is
strictly positive definite (`PosDef`). -/
theorem posDef_flowCauchyGreen_nonautFlow
    {F : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n} {a b K t₀ τ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t₀ + τ ∈ Icc a b)
    (hF_smooth : ∀ s ∈ Icc a b, ContDiff ℝ 1 (F s))
    (hF_iter : ∀ k : ℕ, (k : ℕ∞) ≤ 1 →
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ n ↦ iteratedFDeriv ℝ k (F p.1) p.2)
        (Icc a b ×ˢ univ))
    (hF_lip : ∀ s ∈ Icc a b, ∀ x y, ‖F s x - F s y‖ ≤ K * ‖x - y‖)
    (x : EuclideanSpace ℝ n) :
    (flowCauchyGreen (fun y ↦ ODE.nonautFlow F a b t₀ y (t₀ + τ)) x).PosDef :=
  Matrix.posDef_rightCauchyGreen_of_isUnit
    (isUnit_deformationMatrix_nonautFlow ht₀ ht hF_smooth hF_iter hF_lip x)

/-- **Unconditional strict positivity of `cauchyGreenMaxEig` for `ODE.nonautFlow`** on a nonempty
finite index type `n`, ensuring the logarithm in `flowFTLE` is strictly inside `(0, ∞)` at every
point `x : EuclideanSpace ℝ n`. -/
theorem cauchyGreenMaxEig_nonautFlow_pos [Nonempty n]
    {F : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n} {a b K t₀ τ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t₀ + τ ∈ Icc a b)
    (hF_smooth : ∀ s ∈ Icc a b, ContDiff ℝ 1 (F s))
    (hF_iter : ∀ k : ℕ, (k : ℕ∞) ≤ 1 →
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ n ↦ iteratedFDeriv ℝ k (F p.1) p.2)
        (Icc a b ×ˢ univ))
    (hF_lip : ∀ s ∈ Icc a b, ∀ x y, ‖F s x - F s y‖ ≤ K * ‖x - y‖)
    (x : EuclideanSpace ℝ n) :
    0 < cauchyGreenMaxEig
      (Matrix.deformationMatrix (fun y ↦ ODE.nonautFlow F a b t₀ y (t₀ + τ)) x) :=
  cauchyGreenMaxEig_pos_of_isUnit
    (isUnit_deformationMatrix_nonautFlow ht₀ ht hF_smooth hF_iter hF_lip x)

/-- **Unconditional FTLE exponential stretching law for `ODE.nonautFlow`**: for `τ ≠ 0` and any `C¹`
globally Lipschitz vector field `F` on `[a, b]` with `t₀, t₀ + τ ∈ [a, b]`,
`exp (flowFTLE (fun s₁ s₂ y ↦ ODE.nonautFlow F a b s₁ y s₂) t₀ τ x * |τ|) = √(cauchyGreenMaxEig J)`
at every `x : EuclideanSpace ℝ n`. -/
theorem exp_flowFTLE_nonautFlow_mul_abs [Nonempty n]
    {F : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n} {a b K t₀ τ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t₀ + τ ∈ Icc a b) (hτ : τ ≠ 0)
    (hF_smooth : ∀ s ∈ Icc a b, ContDiff ℝ 1 (F s))
    (hF_iter : ∀ k : ℕ, (k : ℕ∞) ≤ 1 →
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ n ↦ iteratedFDeriv ℝ k (F p.1) p.2)
        (Icc a b ×ˢ univ))
    (hF_lip : ∀ s ∈ Icc a b, ∀ x y, ‖F s x - F s y‖ ≤ K * ‖x - y‖)
    (x : EuclideanSpace ℝ n) :
    Real.exp (flowFTLE (fun s₁ s₂ y ↦ ODE.nonautFlow F a b s₁ y s₂) t₀ τ x * |τ|) =
      Real.sqrt (cauchyGreenMaxEig
        (Matrix.deformationMatrix (fun y ↦ ODE.nonautFlow F a b t₀ y (t₀ + τ)) x)) :=
  exp_ftleOfJacobian_mul_abs_of_isUnit
    (isUnit_deformationMatrix_nonautFlow ht₀ ht hF_smooth hF_iter hF_lip x) hτ

end JacobianInvertibility

end NonautonomousODEFlow

end FTLE

/-! ### 4. Area-Preserving Planar Flows and Hyperbolic Saddle LCS Benchmark -/

section PlanarAreaPreservingAndSaddle

/-- For any square matrix `J` with `|J.det| = 1`, `(Matrix.rightCauchyGreen J).det = 1`. -/
theorem det_rightCauchyGreen_eq_one_of_abs_det_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {J : Matrix n n ℝ} (hdet : |J.det| = 1) :
    (Matrix.rightCauchyGreen J).det = 1 := by
  rw [det_rightCauchyGreen, ← sq_abs, hdet, one_pow]

/-- On `Fin 2`, the product of the extremal Cauchy–Green eigenvalues equals `J.det ^ 2`. -/
theorem cauchyGreenMaxEig_mul_minEig_fin_two (J : Matrix (Fin 2) (Fin 2) ℝ) :
    cauchyGreenMaxEig J * cauchyGreenMinEig J = J.det ^ 2 := by
  have h := (rightCauchyGreen_isHermitian J).mul_eigenvalues_fin_two
  simpa only [cauchyGreenMaxEig_def, cauchyGreenMinEig_def, RCLike.re_to_real,
    det_rightCauchyGreen] using h

/-- For an area-preserving planar Jacobian `J : Matrix (Fin 2) (Fin 2) ℝ` (`|J.det| = 1`),
`cauchyGreenMaxEig J * cauchyGreenMinEig J = 1`. -/
theorem cauchyGreenMaxEig_mul_minEig_eq_one_of_abs_det_eq_one
    {J : Matrix (Fin 2) (Fin 2) ℝ} (hdet : |J.det| = 1) :
    cauchyGreenMaxEig J * cauchyGreenMinEig J = 1 := by
  rw [cauchyGreenMaxEig_mul_minEig_fin_two, ← sq_abs, hdet, one_pow]

/-- **Incompressibility eigenvalue bound**: for any area-preserving planar Jacobian
`J : Matrix (Fin 2) (Fin 2) ℝ` with `|J.det| = 1`, `1 ≤ cauchyGreenMaxEig J`. -/
theorem one_le_cauchyGreenMaxEig_of_abs_det_eq_one
    {J : Matrix (Fin 2) (Fin 2) ℝ} (hdet : |J.det| = 1) :
    1 ≤ cauchyGreenMaxEig J := by
  have hprod := cauchyGreenMaxEig_mul_minEig_eq_one_of_abs_det_eq_one hdet
  have hle := cauchyGreenMinEig_le_maxEig J
  have hnn := cauchyGreenMaxEig_nonneg J
  nlinarith

/-- **Planar area-preserving FTLE nonnegativity**: for any `J : Matrix (Fin 2) (Fin 2) ℝ` with
`|J.det| = 1` and any `τ : ℝ`, `0 ≤ ftleOfJacobian τ J`. -/
theorem ftleOfJacobian_nonneg_of_abs_det_eq_one
    {J : Matrix (Fin 2) (Fin 2) ℝ} (hdet : |J.det| = 1) (τ : ℝ) :
    0 ≤ ftleOfJacobian τ J := by
  rw [ftleOfJacobian_eq_log_div_two_mul_abs]
  exact div_nonneg (Real.log_nonneg (one_le_cauchyGreenMaxEig_of_abs_det_eq_one hdet))
    (by positivity)

/-- **Planar area-preserving FTLE rigidity**: for `J : Matrix (Fin 2) (Fin 2) ℝ` with `|J.det| = 1`
and `τ ≠ 0`, `ftleOfJacobian τ J = 0` if and only if `Matrix.rightCauchyGreen J = 1` (i.e.
`J ∈ Matrix.orthogonalGroup (Fin 2) ℝ`). -/
theorem ftleOfJacobian_eq_zero_iff_rightCauchyGreen_eq_one
    {J : Matrix (Fin 2) (Fin 2) ℝ} (hdet : |J.det| = 1) {τ : ℝ} (hτ : τ ≠ 0) :
    ftleOfJacobian τ J = 0 ↔ Matrix.rightCauchyGreen J = 1 := by
  refine ⟨fun hzero ↦ ?_, fun hC1 ↦ ?_⟩
  · have h2τ : (2 * |τ| : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (abs_ne_zero.mpr hτ)
    have hlog : Real.log (cauchyGreenMaxEig J) = 0 := by
      rw [ftleOfJacobian_eq_log_div_two_mul_abs, div_eq_zero_iff] at hzero
      exact hzero.resolve_right h2τ
    have hmax_pos : 0 < cauchyGreenMaxEig J :=
      lt_of_lt_of_le zero_lt_one (one_le_cauchyGreenMaxEig_of_abs_det_eq_one hdet)
    have hmax1 : cauchyGreenMaxEig J = 1 := by
      have hexp := congrArg Real.exp hlog
      rwa [Real.exp_log hmax_pos, Real.exp_zero] at hexp
    have hmin1 : cauchyGreenMinEig J = 1 := by
      have hprod := cauchyGreenMaxEig_mul_minEig_eq_one_of_abs_det_eq_one hdet
      rw [hmax1, one_mul] at hprod
      exact hprod
    have hH := rightCauchyGreen_isHermitian J
    have heig1 : ∀ i : Fin 2, hH.eigenvalues i = 1 := fun i ↦
      le_antisymm ((hH.eigenvalues_le_maxEigenvalue i).trans_eq hmax1)
        (hmin1.symm.trans_le (hH.minEigenvalue_le_eigenvalues i))
    have hspec := hH.spectral_theorem
    have hdiag : diagonal (RCLike.ofReal ∘ hH.eigenvalues) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [heig1 i]
      · simp [hij]
    rw [hspec, hdiag, Unitary.conjStarAlgAut_apply, mul_one, ← Unitary.coe_star,
      Unitary.coe_mul_star_self]
  · rw [ftleOfJacobian_eq_one_div_mul_log, ← l2_opNorm_rightCauchyGreen_eq_maxEig, hC1,
      (PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef).posSemidef.l2_opNorm_eq_maxEigenvalue,
      IsHermitian.maxEigenvalue_one, Real.sqrt_one, Real.log_one, mul_zero]

/-! #### Planar Hyperbolic Linear Saddle Flow Benchmark -/

/-- **Planar hyperbolic linear saddle flow map** with rate `r : ℝ`:
`saddleFlowMap r t₀ t x = !₂[exp (r * (t - t₀)) * x 0, exp (-r * (t - t₀)) * x 1]`, integrating
the divergence-free autonomous saddle velocity field `(x₀, x₁) ↦ (r * x₀, -r * x₁)`. -/
noncomputable def saddleFlowMap (r t₀ t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.exp (r * (t - t₀)) * x 0, Real.exp (-r * (t - t₀)) * x 1]

/-- Defining equality for `saddleFlowMap`. -/
theorem saddleFlowMap_def (r t₀ t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    saddleFlowMap r t₀ t x =
      !₂[Real.exp (r * (t - t₀)) * x 0, Real.exp (-r * (t - t₀)) * x 1] := rfl

/-- Diagonal matrix representation of `saddleFlowMap r t₀ t`: it coincides with the Euclidean
linear action of `diagonal ![exp (r * (t - t₀)), exp (-r * (t - t₀))]`. -/
theorem saddleFlowMap_eq_toEuclideanLin (r t₀ t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    saddleFlowMap r t₀ t x =
      (diagonal ![Real.exp (r * (t - t₀)), Real.exp (-r * (t - t₀))]).toEuclideanLin x := by
  ext i
  fin_cases i <;> simp [saddleFlowMap_def, toLpLin_apply, mulVec_diagonal]

/-- Exact deformation matrix of `saddleFlowMap r t₀ (t₀ + τ)` at every
`x : EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem deformationMatrix_saddleFlowMap (r t₀ τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.deformationMatrix (saddleFlowMap r t₀ (t₀ + τ)) x =
      diagonal ![Real.exp (r * τ), Real.exp (-(r * τ))] := by
  have hfun : saddleFlowMap r t₀ (t₀ + τ) =
      fun y ↦ (diagonal ![Real.exp (r * τ), Real.exp (-(r * τ))]).toEuclideanLin y + 0 := by
    ext y i
    rw [saddleFlowMap_eq_toEuclideanLin]
    have hsub : t₀ + τ - t₀ = τ := add_sub_cancel_left t₀ τ
    fin_cases i <;> simp [hsub]
  rw [hfun, Matrix.deformationMatrix_affine]

/-- Exact Cauchy–Green strain tensor of `saddleFlowMap r t₀ (t₀ + τ)` at every `x`. -/
@[simp, grind =]
theorem flowCauchyGreen_saddleFlowMap (r t₀ τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    flowCauchyGreen (saddleFlowMap r t₀ (t₀ + τ)) x =
      diagonal ![Real.exp (2 * r * τ), Real.exp (-(2 * r * τ))] := by
  rw [flowCauchyGreen_def, deformationMatrix_saddleFlowMap, Matrix.rightCauchyGreen_def,
    diagonal_transpose, diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [← Real.exp_add] <;> ring_nf

/-- `saddleFlowMap r t₀ (t₀ + τ)` is area-preserving (`det = 1`, hence `|det| = 1`) for all
`r t₀ τ : ℝ`. -/
theorem abs_det_deformationMatrix_saddleFlowMap (r t₀ τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    |(Matrix.deformationMatrix (saddleFlowMap r t₀ (t₀ + τ)) x).det| = 1 := by
  rw [deformationMatrix_saddleFlowMap, det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, abs_one]

private lemma cauchyGreenMaxEig_diagonal_fin_two (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cauchyGreenMaxEig (diagonal ![a, b]) = max (a ^ 2) (b ^ 2) := by
  rw [cauchyGreenMaxEig_eq_l2_opNorm_sq, l2_opNorm_diagonal]
  have hnorm : ‖![a, b]‖ = max a b := by
    refine le_antisymm ?_ (max_le ?_ ?_)
    · refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left ha)).mpr fun i ↦ ?_
      fin_cases i <;> simp [Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    · simpa [Real.norm_of_nonneg ha] using norm_le_pi_norm ![a, b] 0
    · simpa [Real.norm_of_nonneg hb] using norm_le_pi_norm ![a, b] 1
  rw [hnorm]
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab, max_eq_right (pow_le_pow_left₀ ha hab 2)]
  · rw [max_eq_left hab, max_eq_left (pow_le_pow_left₀ hb hab 2)]

/-- Exact leading Cauchy–Green eigenvalue of `saddleFlowMap r t₀ (t₀ + τ)`: for `0 ≤ r`,
`cauchyGreenMaxEig (Matrix.deformationMatrix (saddleFlowMap r t₀ (t₀ + τ)) x)` equals
`exp (2 * r * |τ|)`. -/
theorem cauchyGreenMaxEig_saddleFlowMap {r : ℝ} (hr : 0 ≤ r) (t₀ τ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    cauchyGreenMaxEig (Matrix.deformationMatrix (saddleFlowMap r t₀ (t₀ + τ)) x) =
      Real.exp (2 * r * |τ|) := by
  rw [deformationMatrix_saddleFlowMap,
    cauchyGreenMaxEig_diagonal_fin_two _ _ (Real.exp_pos _).le (Real.exp_pos _).le,
    ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  rcases le_total 0 τ with hτ | hτ
  · rw [abs_of_nonneg hτ, max_eq_left]
    · ring_nf
    · exact Real.exp_le_exp.mpr (by push_cast; nlinarith)
  · rw [abs_of_nonpos hτ, max_eq_right]
    · ring_nf
    · exact Real.exp_le_exp.mpr (by push_cast; nlinarith)

/-- **Forward and backward FTLE of the planar hyperbolic saddle flow**: for `0 ≤ r` and every
nonzero integration timespan `τ ≠ 0` (both `0 < τ` forward and `τ < 0` backward),
`flowFTLE (saddleFlowMap r) t₀ τ x = r` uniformly at every point `x : EuclideanSpace ℝ (Fin 2)`. -/
theorem flowFTLE_saddleFlowMap {r : ℝ} (hr : 0 ≤ r) (t₀ : ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    flowFTLE (saddleFlowMap r) t₀ τ x = r := by
  have h2τ : (2 * |τ| : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (abs_ne_zero.mpr hτ)
  rw [flowFTLE_def, ftleOfJacobian_eq_log_div_two_mul_abs, cauchyGreenMaxEig_saddleFlowMap hr,
    Real.log_exp]
  field_simp

/-- **Forward-time maximal stretching direction (`0 < τ`, repelling horizontal axis `!₂[1, 0]`)**:
for `0 < r` and `0 < τ`, the unit horizontal vector `e₀ = !₂[1, 0]` is a leading Cauchy–Green
eigenvector of `saddleFlowMap r t₀ (t₀ + τ)` with `‖fderiv (saddleFlowMap r t₀ (t₀ + τ)) x e₀‖ =
exp (r * τ)`, strictly exceeding the vertical contraction `exp (-r * τ) < 1 < exp (r * τ)` on
`e₁ = !₂[0, 1]`. -/
theorem saddleFlowMap_forward_max_stretching {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ)
    (t₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    ‖e₀‖ = 1 ∧
      flowCauchyGreen (saddleFlowMap r t₀ (t₀ + τ)) x *ᵥ WithLp.ofLp e₀ =
        cauchyGreenMaxEig (Matrix.deformationMatrix (saddleFlowMap r t₀ (t₀ + τ)) x) •
          WithLp.ofLp e₀ ∧
      ‖fderiv ℝ (saddleFlowMap r t₀ (t₀ + τ)) x e₀‖ = Real.exp (r * τ) ∧
      ‖fderiv ℝ (saddleFlowMap r t₀ (t₀ + τ)) x e₁‖ = Real.exp (-(r * τ)) ∧
      ‖fderiv ℝ (saddleFlowMap r t₀ (t₀ + τ)) x e₁‖ <
        ‖fderiv ℝ (saddleFlowMap r t₀ (t₀ + τ)) x e₀‖ := by
  dsimp only
  set e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  set e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀]
  have he₀_eig : flowCauchyGreen (saddleFlowMap r t₀ (t₀ + τ)) x *ᵥ WithLp.ofLp e₀ =
      cauchyGreenMaxEig (Matrix.deformationMatrix (saddleFlowMap r t₀ (t₀ + τ)) x) •
        WithLp.ofLp e₀ := by
    rw [flowCauchyGreen_saddleFlowMap, cauchyGreenMaxEig_saddleFlowMap hr.le, abs_of_pos hτ]
    ext i; fin_cases i <;> simp [e₀, mulVec_diagonal]
  have he₀_stretch : ‖fderiv ℝ (saddleFlowMap r t₀ (t₀ + τ)) x e₀‖ = Real.exp (r * τ) := by
    rw [(norm_fderiv_le_and_eq_exp_flowFTLE hτ.ne' (fun h0 ↦ by
      have hd := abs_det_deformationMatrix_saddleFlowMap r t₀ τ x
      rw [h0, det_zero, abs_zero] at hd; exact zero_ne_one hd)).2 e₀ he₀_eig,
      he₀_norm, one_mul, flowFTLE_saddleFlowMap hr.le t₀ hτ.ne' x, abs_of_pos hτ]
  have he₁_stretch : ‖fderiv ℝ (saddleFlowMap r t₀ (t₀ + τ)) x e₁‖ = Real.exp (-(r * τ)) := by
    rw [← Matrix.deformationMatrix_mulVec, deformationMatrix_saddleFlowMap,
      EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [e₁, toLpLin_apply, mulVec_diagonal, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.sqrt_sq (Real.exp_pos _).le]
  refine ⟨he₀_norm, he₀_eig, he₀_stretch, he₁_stretch, ?_⟩
  rw [he₁_stretch, he₀_stretch]
  exact Real.exp_lt_exp.mpr (by nlinarith)

/-- **Backward-time maximal stretching direction (`τ < 0`, forward-attracting vertical axis
`!₂[0, 1]`)**: for `0 < r` and `τ < 0`, the unit vertical vector `e₁ = !₂[0, 1]` is a leading
Cauchy–Green eigenvector of `saddleFlowMap r t₀ (t₀ + τ)` with backward stretching
`‖fderiv (saddleFlowMap r t₀ (t₀ + τ)) x e₁‖ = exp (r * |τ|)`, strictly exceeding `exp (-r * |τ|)`
on `e₀ = !₂[1, 0]`. -/
theorem saddleFlowMap_backward_max_stretching {r τ : ℝ} (hr : 0 < r) (hτ : τ < 0)
    (t₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    ‖e₁‖ = 1 ∧
      flowCauchyGreen (saddleFlowMap r t₀ (t₀ + τ)) x *ᵥ WithLp.ofLp e₁ =
        cauchyGreenMaxEig (Matrix.deformationMatrix (saddleFlowMap r t₀ (t₀ + τ)) x) •
          WithLp.ofLp e₁ ∧
      ‖fderiv ℝ (saddleFlowMap r t₀ (t₀ + τ)) x e₁‖ = Real.exp (r * |τ|) ∧
      ‖fderiv ℝ (saddleFlowMap r t₀ (t₀ + τ)) x e₀‖ = Real.exp (-(r * |τ|)) ∧
      ‖fderiv ℝ (saddleFlowMap r t₀ (t₀ + τ)) x e₀‖ <
        ‖fderiv ℝ (saddleFlowMap r t₀ (t₀ + τ)) x e₁‖ := by
  dsimp only
  set e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  set e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have he₁_norm : ‖e₁‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₁]
  have he₁_eig : flowCauchyGreen (saddleFlowMap r t₀ (t₀ + τ)) x *ᵥ WithLp.ofLp e₁ =
      cauchyGreenMaxEig (Matrix.deformationMatrix (saddleFlowMap r t₀ (t₀ + τ)) x) •
        WithLp.ofLp e₁ := by
    rw [flowCauchyGreen_saddleFlowMap, cauchyGreenMaxEig_saddleFlowMap hr.le, abs_of_neg hτ]
    ext i; fin_cases i <;> simp [e₁, mulVec_diagonal]
  have he₁_stretch : ‖fderiv ℝ (saddleFlowMap r t₀ (t₀ + τ)) x e₁‖ = Real.exp (r * |τ|) := by
    rw [(norm_fderiv_le_and_eq_exp_flowFTLE hτ.ne (fun h0 ↦ by
      have hd := abs_det_deformationMatrix_saddleFlowMap r t₀ τ x
      rw [h0, det_zero, abs_zero] at hd; exact zero_ne_one hd)).2 e₁ he₁_eig,
      he₁_norm, one_mul, flowFTLE_saddleFlowMap hr.le t₀ hτ.ne x]
  have he₀_stretch : ‖fderiv ℝ (saddleFlowMap r t₀ (t₀ + τ)) x e₀‖ = Real.exp (-(r * |τ|)) := by
    rw [← Matrix.deformationMatrix_mulVec, deformationMatrix_saddleFlowMap,
      EuclideanSpace.norm_eq, Fin.sum_univ_two, abs_of_neg hτ]
    simp [e₀, toLpLin_apply, mulVec_diagonal, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.sqrt_sq (Real.exp_pos _).le]
  refine ⟨he₁_norm, he₁_eig, he₁_stretch, he₀_stretch, ?_⟩
  rw [he₀_stretch, he₁_stretch]
  have hpos : 0 < r * |τ| := mul_pos hr (abs_pos.mpr hτ.ne)
  exact Real.exp_lt_exp.mpr (by linarith)

end PlanarAreaPreservingAndSaddle

end Papers.arxiv_2409_04468
