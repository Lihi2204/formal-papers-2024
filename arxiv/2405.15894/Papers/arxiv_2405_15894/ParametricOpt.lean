module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franck Iutzeler, Edouard Pauwels, Samuel
   Vaiter, "Derivatives of Stochastic Gradient Descent in parametric optimization",
   arXiv:2405.15894 (v1), https://arxiv.org/abs/2405.15894. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15894.InexactSGD
public import Papers.arxiv_2405_15894.Setup

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Parametric Stochastic Optimization, Implicit Differentiation, and Inexact SGD Bridges

Expected objective, partial-derivative permutation on open parameter sets, implicit-function
differentiability of the parametric minimizer `x⋆(θ)`, linear-system and quadratic-minimization
characterizations of the solution Jacobian `∂x⋆(θ)`, the standing i.i.d. variance/integrability
assumption `IsParametricSgdNoise`, and `IsInexactSgdObjective` instantiations for both the state
problem and the derivative problem from Franck Iutzeler, Edouard Pauwels, and Samuel Vaiter,
*Derivatives of Stochastic Gradient Descent in parametric optimization* (`arXiv:2405.15894`),
formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_15894.jointGrad`, `Papers.arxiv_2405_15894.expectedObj`,
  `Papers.arxiv_2405_15894.centeredExpectedObj`, `Papers.arxiv_2405_15894.expectedParamGrad`,
  `Papers.arxiv_2405_15894.expectedHessianXX`,
  `Papers.arxiv_2405_15894.expectedHessianXTheta`: sample joint gradient, expected objective,
  centered expected objective, expected state gradient, and expected partial Hessians, with
  integrability, operator commutation, positive-definiteness, invertibility, and dominated
  differentiation under the integral (`hasFDerivAt_expectedParamGrad_joint`,
  `contDiffOn_expectedParamGrad_swap`).
* `Papers.arxiv_2405_15894.optSol`, `Papers.arxiv_2405_15894.optSolJacobian`,
  `Papers.arxiv_2405_15894.contDiffOn_optSol`,
  `Papers.arxiv_2405_15894.expectedHessianXX_mul_optSolJacobian_add`,
  `Papers.arxiv_2405_15894.optDerSampleObj`, `Papers.arxiv_2405_15894.optDerObj`: unique
  parametric solution mapping, implicit-function `C^1` regularity, linear system for `∂x⋆(θ)`,
  and the quadratic derivative minimization problem.
* `Papers.arxiv_2405_15894.IsParametricSgdNoise`,
  `Papers.arxiv_2405_15894.isInexactSgdObjective_opt`,
  `Papers.arxiv_2405_15894.isInexactSgdObjective_optDer`: standing noise and integrability
  assumptions and bridges instantiating `IsInexactSgdObjective` on the state and Jacobian spaces.

## Source correspondence

* `Parts/setup.tex`:
  * Eq. (Opt) and line 30 linear system: `expectedObj`, `optSol`, `optSolJacobian`,
    `expectedHessianXX_mul_optSolJacobian_add`, `integral_optSolJacobian_linear_system`.
  * Eq. (Opt'): `optDerSampleObj`, `optDerObj`, `gradient_optDerSampleObj`,
    `optDerObj_optSolJacobian_add_quadratic_le`, `forall_optDerObj_le_iff`.
  * Assumption 2: `IsParametricSgdNoise`.
* `Parts/cv_sgd.tex`:
  * Line 41 and Section 3.2: `isInexactSgdObjective_opt`,
    `isInexactSgdObjective_optDer`.
* `Parts/appendices.tex`:
  * Appendix A: `hasFDerivAt_expectedParamGrad_joint`,
    `hasGradientAt_expectedObj_x`.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set Topology
open scoped Matrix Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_15894

/-- Frobenius `ContinuousENorm` aligned with the default product topology on `Matrix`. -/
@[instance_reducible]
noncomputable scoped instance instFrobeniusContinuousENorm {m n E : Type*} [Fintype m]
    [Fintype n] [SeminormedAddCommGroup E] : ContinuousENorm (Matrix m n E) :=
  @ESeminormedAddMonoid.toContinuousENorm (Matrix m n E)
    Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace
    (@SeminormedAddGroup.toESeminormedAddMonoid (Matrix m n E)
      Matrix.frobeniusSeminormedAddCommGroup.toSeminormedAddGroup)

/-! ### 1. Expected Objective, Joint Gradient, and Expected Partial Derivatives -/

/-- Sample joint gradient `∇_{(x,θ)} f(x, θ; ξ)` in the Euclidean product
`WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))`. -/
noncomputable def jointGrad {d m : ℕ} {Ξ : Type*}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin m)) (ξ : Ξ) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) :=
  gradient (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
    f z.ofLp.1 z.ofLp.2 ξ) (WithLp.toLp 2 (x, θ))

/-- Defining formula for `jointGrad`. -/
theorem jointGrad_def {d m : ℕ} {Ξ : Type*}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ) :
    jointGrad f = fun x θ ξ ↦
      gradient (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f z.ofLp.1 z.ofLp.2 ξ) (WithLp.toLp 2 (x, θ)) := by rfl

/-- Pointwise evaluation of `jointGrad`. -/
@[simp, grind =]
theorem jointGrad_apply {d m : ℕ} {Ξ : Type*}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin m)) (ξ : Ξ) :
    jointGrad f x θ ξ =
      gradient (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f z.ofLp.1 z.ofLp.2 ξ) (WithLp.toLp 2 (x, θ)) := by rfl

section ExpectedDefs

variable {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
  (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ) (P : Measure Ξ)

/-- Expected parametric objective `F(x, θ) = ∫ f(x, θ; ξ) dP(ξ)`. -/
noncomputable def expectedObj (x : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ ξ, f x θ ξ ∂P

/-- Defining formula for `expectedObj`. -/
theorem expectedObj_def : expectedObj f P = fun x θ ↦ ∫ ξ, f x θ ξ ∂P := by rfl

/-- Pointwise evaluation of `expectedObj`. -/
@[simp, grind =]
theorem expectedObj_apply (x : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin m)) :
    expectedObj f P x θ = ∫ ξ, f x θ ξ ∂P := by rfl

/-- Centered expected parametric objective `∫ (f(x, θ; ξ) - f(0, θ; ξ)) dP(ξ)`. -/
noncomputable def centeredExpectedObj (x : EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin m)) : ℝ := ∫ ξ, (f x θ ξ - f 0 θ ξ) ∂P

/-- Defining formula for `centeredExpectedObj`. -/
theorem centeredExpectedObj_def :
    centeredExpectedObj f P = fun x θ ↦ ∫ ξ, (f x θ ξ - f 0 θ ξ) ∂P := by rfl

/-- Pointwise evaluation of `centeredExpectedObj`. -/
@[simp, grind =]
theorem centeredExpectedObj_apply (x : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin m)) :
    centeredExpectedObj f P x θ = ∫ ξ, (f x θ ξ - f 0 θ ξ) ∂P := by rfl

/-- Expected partial state gradient `∫ ∇_x f(x, θ; ξ) dP(ξ)`. -/
noncomputable def expectedParamGrad (x : EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin d) := ∫ ξ, paramGrad f x θ ξ ∂P

/-- Defining formula for `expectedParamGrad`. -/
theorem expectedParamGrad_def :
    expectedParamGrad f P = fun x θ ↦ ∫ ξ, paramGrad f x θ ξ ∂P := by rfl

/-- Pointwise evaluation of `expectedParamGrad`. -/
@[simp, grind =]
theorem expectedParamGrad_apply (x : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin m)) :
    expectedParamGrad f P x θ = ∫ ξ, paramGrad f x θ ξ ∂P := by rfl

/-- Expected state Hessian matrix `∫ ∇²_{xx} f(x, θ; ξ) dP(ξ)`. -/
noncomputable def expectedHessianXX (x : EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin m)) : Matrix (Fin d) (Fin d) ℝ := ∫ ξ, paramHessianXX f x θ ξ ∂P

/-- Defining formula for `expectedHessianXX`. -/
theorem expectedHessianXX_def :
    expectedHessianXX f P = fun x θ ↦ ∫ ξ, paramHessianXX f x θ ξ ∂P := by rfl

/-- Pointwise evaluation of `expectedHessianXX`. -/
@[simp, grind =]
theorem expectedHessianXX_apply (x : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin m)) :
    expectedHessianXX f P x θ = ∫ ξ, paramHessianXX f x θ ξ ∂P := by rfl

/-- Expected mixed partial Hessian matrix `∫ ∇²_{xθ} f(x, θ; ξ) dP(ξ)`. -/
noncomputable def expectedHessianXTheta (x : EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin m)) : Matrix (Fin d) (Fin m) ℝ :=
  ∫ ξ, paramHessianXTheta f x θ ξ ∂P

/-- Defining formula for `expectedHessianXTheta`. -/
theorem expectedHessianXTheta_def :
    expectedHessianXTheta f P = fun x θ ↦ ∫ ξ, paramHessianXTheta f x θ ξ ∂P := by rfl

/-- Pointwise evaluation of `expectedHessianXTheta`. -/
@[simp, grind =]
theorem expectedHessianXTheta_apply (x : EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin m)) :
    expectedHessianXTheta f P x θ = ∫ ξ, paramHessianXTheta f x θ ξ ∂P := by rfl

end ExpectedDefs

section PrivateMatrixHelpers

private noncomputable def frobEquiv (d m : ℕ) :
    Matrix (Fin d) (Fin m) ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d × Fin m) where
  toFun A := WithLp.toLp 2 (fun p : Fin d × Fin m ↦ A p.1 p.2)
  invFun v i j := v.ofLp (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' A := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, frobenius_norm_sq_eq_sum, ← Finset.univ_product_univ,
      Finset.sum_product]
    simp only [Real.norm_eq_abs, sq_abs]; rfl

private lemma aestronglyMeasurable_of_measurable_matrix {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {P : Measure Ξ} {Φ : Ξ → Matrix (Fin d) (Fin m) ℝ} (hΦ : Measurable Φ) :
    AEStronglyMeasurable Φ P := by
  have hv : Measurable (fun ξ ↦ frobEquiv d m (Φ ξ)) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun p ↦ hΦ.eval_matrix)
  exact (frobEquiv d m).symm.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable

private noncomputable def evalEuclideanCLM {d m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin d) (Fin m) ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ euclideanCLM A v, map_add' := by intro _ _; simp
      map_smul' := by intro _ _; simp }
    ‖v‖ fun A ↦ ((euclideanCLM A).le_opNorm v).trans
      ((mul_le_mul_of_nonneg_right (l2_opNorm_le_frobenius A) (norm_nonneg v)).trans_eq
        (mul_comm _ _))

private noncomputable def mulRightCLM {d m k : ℕ} (D : Matrix (Fin m) (Fin k) ℝ) :
    Matrix (Fin d) (Fin m) ℝ →L[ℝ] Matrix (Fin d) (Fin k) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A * D, map_add' := fun A B ↦ Matrix.add_mul A B D
      map_smul' := fun c A ↦ Matrix.smul_mul c A D }
    ‖D‖ fun A ↦ (Matrix.frobenius_norm_mul A D).trans_eq (mul_comm _ _)

private noncomputable def transposeCLM (d m : ℕ) :
    Matrix (Fin d) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin d) ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.transpose, map_add' := Matrix.transpose_add
      map_smul' := Matrix.transpose_smul } 1 fun A ↦ by simp

private noncomputable def frobInnerRightCLM {d m : ℕ} (D : Matrix (Fin d) (Fin m) ℝ) :
    Matrix (Fin d) (Fin m) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ ⟪A, D⟫_ℝ, map_add' := fun A B ↦ inner_add_left A B D
      map_smul' := fun c A ↦ by rw [Matrix.frobenius_inner_smul_left, RCLike.conj_to_real]; rfl }
    ‖D‖ fun A ↦ by rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm A D).trans_eq (mul_comm _ _)

private lemma isOpen_jointDomain {d m : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ : IsOpen Θ) :
    IsOpen (WithLp.ofLp ⁻¹'
      (Set.univ ×ˢ Θ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) :
      Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)))) :=
  (isOpen_univ.prod hΘ).preimage
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))).continuous

end PrivateMatrixHelpers

section ExpectedDerivatives

variable {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {Θ : Set (EuclideanSpace ℝ (Fin m))}
  {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ} {M L μ : ℝ} {P : Measure Ξ}

/-- For `θ ∈ Θ`, `paramGrad f x θ ξ` is the first component of `jointGrad f x θ ξ`. -/
theorem paramGrad_eq_fst_jointGrad (hObj : IsParametricSgdObj Θ f M L μ)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (ξ : Ξ) :
    paramGrad f x θ ξ = (jointGrad f x θ ξ).ofLp.1 := by
  have hz : WithLp.toLp 2 (x, θ) ∈ WithLp.ofLp ⁻¹' (Set.univ ×ˢ Θ) := ⟨trivial, hθ⟩
  have hc2 := ((hObj.contDiffOn ξ) _ hz).contDiffAt ((isOpen_jointDomain hObj.isOpen).mem_nhds hz)
  rw [jointGrad_apply]; exact paramGrad_eq_fst_gradient (hc2.differentiableAt (by norm_num))

/-- Integrability of `jointGrad` at `(x₀, θ₀)` (`θ₀ ∈ Θ`) implies integrability of `paramGrad`. -/
theorem integrable_paramGrad_of_jointGrad {x₀ : EuclideanSpace ℝ (Fin d)}
    {θ₀ : EuclideanSpace ℝ (Fin m)} (hObj : IsParametricSgdObj Θ f M L μ) (hθ₀ : θ₀ ∈ Θ)
    (hInt : Integrable (fun ξ ↦ jointGrad f x₀ θ₀ ξ) P) :
    Integrable (fun ξ ↦ paramGrad f x₀ θ₀ ξ) P :=
  ((WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))).integrable_comp
    hInt).congr
    (Filter.Eventually.of_forall fun ξ ↦ (paramGrad_eq_fst_jointGrad hObj x₀ hθ₀ ξ).symm)

/-- Uniform Frobenius norm bound `‖paramHessianXX f x θ ξ‖ ≤ √d * L` for `θ ∈ Θ`. -/
theorem IsParametricSgdObj.frobenius_paramHessianXX_le (hObj : IsParametricSgdObj Θ f M L μ)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (ξ : Ξ) :
    ‖paramHessianXX f x θ ξ‖ ≤ Real.sqrt d * L := by
  have hop : @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm
      (paramHessianXX f x θ ξ) ≤ L := by
    rw [← norm_euclideanCLM, euclideanCLM_eq_toEuclideanCLM]
    exact hObj.norm_toEuclideanCLM_paramHessianXX_le x hθ ξ
  have hcard := Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm (paramHessianXX f x θ ξ)
  rw [Fintype.card_fin] at hcard
  exact hcard.trans (mul_le_mul_of_nonneg_left hop (Real.sqrt_nonneg _))

variable [IsProbabilityMeasure P]

/-- Square-integrability of `ξ ↦ paramHessianXX f x θ ξ` under `P` for `θ ∈ Θ`. -/
theorem memLp_two_paramHessianXX (hObj : IsParametricSgdObj Θ f M L μ)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    MemLp (fun ξ ↦ paramHessianXX f x θ ξ) 2 P :=
  MemLp.of_bound (aestronglyMeasurable_of_measurable_matrix (hObj.measurable_paramHessianXX x hθ))
    (Real.sqrt d * L) (Filter.Eventually.of_forall fun ξ ↦ hObj.frobenius_paramHessianXX_le x hθ ξ)

/-- Bochner integrability of `ξ ↦ paramHessianXX f x θ ξ` under `P` for `θ ∈ Θ`. -/
theorem integrable_paramHessianXX (hObj : IsParametricSgdObj Θ f M L μ)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    Integrable (fun ξ ↦ paramHessianXX f x θ ξ) P :=
  (memLp_two_paramHessianXX hObj x hθ).integrable one_le_two

/-- Square-integrability of `ξ ↦ paramHessianXTheta f x θ ξ` under `P` for `θ ∈ Θ`. -/
theorem memLp_two_paramHessianXTheta (hObj : IsParametricSgdObj Θ f M L μ)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    MemLp (fun ξ ↦ paramHessianXTheta f x θ ξ) 2 P :=
  MemLp.of_bound
    (aestronglyMeasurable_of_measurable_matrix (hObj.measurable_paramHessianXTheta x hθ))
    (Real.sqrt m * L)
    (Filter.Eventually.of_forall fun ξ ↦ hObj.frobenius_paramHessianXTheta_le x hθ ξ)

/-- Bochner integrability of `ξ ↦ paramHessianXTheta f x θ ξ` under `P` for `θ ∈ Θ`. -/
theorem integrable_paramHessianXTheta (hObj : IsParametricSgdObj Θ f M L μ)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    Integrable (fun ξ ↦ paramHessianXTheta f x θ ξ) P :=
  (memLp_two_paramHessianXTheta hObj x hθ).integrable one_le_two

/-- Operator evaluation of `expectedHessianXX` commutes with the Bochner integral. -/
theorem toEuclideanCLM_expectedHessianXX (hObj : IsParametricSgdObj Θ f M L μ)
    (x u : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (expectedHessianXX f P x θ) u =
      ∫ ξ, Matrix.toEuclideanCLM (𝕜 := ℝ) (paramHessianXX f x θ ξ) u ∂P := by
  simp_rw [← euclideanCLM_eq_toEuclideanCLM]
  exact ((evalEuclideanCLM u).integral_comp_comm (integrable_paramHessianXX hObj x hθ)).symm

/-- Operator evaluation of `expectedHessianXTheta` commutes with the Bochner integral. -/
theorem euclideanCLM_expectedHessianXTheta (hObj : IsParametricSgdObj Θ f M L μ)
    (x : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin m))
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    euclideanCLM (expectedHessianXTheta f P x θ) v =
      ∫ ξ, euclideanCLM (paramHessianXTheta f x θ ξ) v ∂P :=
  ((evalEuclideanCLM v).integral_comp_comm (integrable_paramHessianXTheta hObj x hθ)).symm

/-- Right matrix multiplication by `D` commutes with `expectedHessianXX`. -/
theorem expectedHessianXX_mul {k : ℕ} (hObj : IsParametricSgdObj Θ f M L μ)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    (D : Matrix (Fin d) (Fin k) ℝ) :
    expectedHessianXX f P x θ * D = ∫ ξ, (paramHessianXX f x θ ξ * D) ∂P :=
  ((mulRightCLM D).integral_comp_comm (integrable_paramHessianXX hObj x hθ)).symm

/-- Symmetry of `expectedHessianXX f P x θ` for `θ ∈ Θ`. -/
theorem isSymm_expectedHessianXX (hObj : IsParametricSgdObj Θ f M L μ)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    (expectedHessianXX f P x θ).IsSymm := by
  rw [Matrix.IsSymm, expectedHessianXX_apply]
  exact (((transposeCLM d d).integral_comp_comm (integrable_paramHessianXX hObj x hθ)).symm).trans
    (integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ (hObj.isSymm_paramHessianXX x hθ ξ).eq))

/-- Vector positive definiteness of `expectedHessianXX` for `θ ∈ Θ`. -/
theorem inner_toEuclideanCLM_expectedHessianXX_ge (hObj : IsParametricSgdObj Θ f M L μ)
    (x u : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    μ * ‖u‖ ^ 2 ≤ ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (expectedHessianXX f P x θ) u⟫_ℝ := by
  have hInt : Integrable (fun ξ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (paramHessianXX f x θ ξ) u) P := by
    simp_rw [← euclideanCLM_eq_toEuclideanCLM]
    exact (evalEuclideanCLM u).integrable_comp (integrable_paramHessianXX hObj x hθ)
  rw [toEuclideanCLM_expectedHessianXX hObj x u hθ, ← integral_inner hInt u]
  exact ( by simp : μ * ‖u‖ ^ 2 = ∫ _ : Ξ, (μ * ‖u‖ ^ 2) ∂P).trans_le
    (integral_mono (integrable_const _) ((innerSL ℝ u).integrable_comp hInt) fun ξ ↦
      hObj.inner_toEuclideanCLM_paramHessianXX_ge x u hθ ξ)

/-- Frobenius positive definiteness of `expectedHessianXX` for `θ ∈ Θ`. -/
theorem frobenius_inner_expectedHessianXX_mul_ge {k : ℕ} (hObj : IsParametricSgdObj Θ f M L μ)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    (X : Matrix (Fin d) (Fin k) ℝ) :
    μ * ‖X‖ ^ 2 ≤ ⟪X, expectedHessianXX f P x θ * X⟫_ℝ := by
  rw [frobenius_norm_sq_eq_sum, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm,
    Finset.mul_sum, Finset.sum_comm (f := fun i j ↦ X i j * (expectedHessianXX f P x θ * X) i j)]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let xj : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ X i j)
  have hvec := inner_toEuclideanCLM_expectedHessianXX_ge (P := P) hObj x xj hθ
  have hnorm : ‖xj‖ ^ 2 = ∑ i : Fin d, (X i j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [xj, Real.norm_eq_abs, sq_abs]
  have hinner : ⟪xj, Matrix.toEuclideanCLM (𝕜 := ℝ) (expectedHessianXX f P x θ) xj⟫_ℝ =
      ∑ i : Fin d, X i j * (expectedHessianXX f P x θ * X) i j := by
    rw [Matrix.inner_toEuclideanCLM]; simp [xj, dotProduct, Matrix.mulVec, Matrix.mul_apply]
  rwa [hnorm, hinner] at hvec

/-- Invertibility of `expectedHessianXX` as a continuous linear operator on `ℝ^d` for `θ ∈ Θ`. -/
theorem isInvertible_toEuclideanCLM_expectedHessianXX (hObj : IsParametricSgdObj Θ f M L μ)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (expectedHessianXX f P x θ)).IsInvertible := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (expectedHessianXX f P x θ)
  have hinj : Function.Injective T.toLinearMap := fun u v huv ↦ by
    have hpd := inner_toEuclideanCLM_expectedHessianXX_ge (P := P) hObj x (u - v) hθ
    have hsub : T (u - v) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr huv
    rw [hsub, inner_zero_right] at hpd
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hpd hObj.μ_pos) (sq_nonneg _))))
  exact ⟨(LinearEquiv.ofBijective T.toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv, by ext v; rfl⟩

private lemma lipschitz_expectedHessianXX (hObj : IsParametricSgdObj Θ f M L μ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) {θ₁ θ₂ : EuclideanSpace ℝ (Fin m)}
    (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) :
    ‖expectedHessianXX f P x₁ θ₁ - expectedHessianXX f P x₂ θ₂‖ ≤
      M * ‖WithLp.toLp 2 (x₁ - x₂, θ₁ - θ₂)‖ := by
  rw [expectedHessianXX_apply, expectedHessianXX_apply,
    ← integral_sub (integrable_paramHessianXX hObj x₁ hθ₁) (integrable_paramHessianXX hObj x₂ hθ₂)]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono
    (((integrable_paramHessianXX hObj x₁ hθ₁).sub (integrable_paramHessianXX hObj x₂ hθ₂)).norm)
    (integrable_const _) fun ξ ↦ hObj.lipschitz_paramHessianXX x₁ x₂ hθ₁ hθ₂ ξ).trans_eq (by simp))

private lemma lipschitz_expectedHessianXTheta (hObj : IsParametricSgdObj Θ f M L μ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) {θ₁ θ₂ : EuclideanSpace ℝ (Fin m)}
    (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) :
    ‖expectedHessianXTheta f P x₁ θ₁ - expectedHessianXTheta f P x₂ θ₂‖ ≤
      M * ‖WithLp.toLp 2 (x₁ - x₂, θ₁ - θ₂)‖ := by
  rw [expectedHessianXTheta_apply, expectedHessianXTheta_apply,
    ← integral_sub (integrable_paramHessianXTheta hObj x₁ hθ₁)
      (integrable_paramHessianXTheta hObj x₂ hθ₂)]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono
    (((integrable_paramHessianXTheta hObj x₁ hθ₁).sub
      (integrable_paramHessianXTheta hObj x₂ hθ₂)).norm)
    (integrable_const _) fun ξ ↦ hObj.lipschitz_paramHessianXTheta x₁ x₂ hθ₁ hθ₂ ξ).trans_eq
    (by simp))

/-- Integrability of `paramGrad` at one point `(x₀, θ₀)` (`θ₀ ∈ Θ`) propagates to all `x` and
`θ ∈ Θ`. -/
theorem integrable_paramGrad (hObj : IsParametricSgdObj Θ f M L μ)
    (hIntG : ∃ x₀, ∃ θ₀ ∈ Θ, Integrable (fun ξ ↦ paramGrad f x₀ θ₀ ξ) P)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    Integrable (fun ξ ↦ paramGrad f x θ ξ) P := by
  obtain ⟨x₀, θ₀, hθ₀, hInt₀⟩ := hIntG
  exact (((MemLp.of_bound (μ := P)
    ((hObj.measurable_paramGrad x hθ).sub (hObj.measurable_paramGrad x₀ hθ₀)).aestronglyMeasurable
    (L * ‖WithLp.toLp 2 (x - x₀, θ - θ₀)‖)
    (Filter.Eventually.of_forall fun ξ ↦ hObj.lipschitz_paramGrad x x₀ hθ hθ₀ ξ)).integrable
    one_le_two).add hInt₀).congr (Filter.Eventually.of_forall fun _ ↦ sub_add_cancel _ _)

/-- Joint `L`-Lipschitz continuity of `expectedParamGrad` on `ℝ^d × Θ`. -/
theorem lipschitz_expectedParamGrad (hObj : IsParametricSgdObj Θ f M L μ)
    (hIntG : ∃ x₀, ∃ θ₀ ∈ Θ, Integrable (fun ξ ↦ paramGrad f x₀ θ₀ ξ) P)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) {θ₁ θ₂ : EuclideanSpace ℝ (Fin m)}
    (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) :
    ‖expectedParamGrad f P x₁ θ₁ - expectedParamGrad f P x₂ θ₂‖ ≤
      L * ‖WithLp.toLp 2 (x₁ - x₂, θ₁ - θ₂)‖ := by
  rw [expectedParamGrad_apply, expectedParamGrad_apply,
    ← integral_sub (integrable_paramGrad hObj hIntG x₁ hθ₁)
      (integrable_paramGrad hObj hIntG x₂ hθ₂)]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono
    (((integrable_paramGrad hObj hIntG x₁ hθ₁).sub
      (integrable_paramGrad hObj hIntG x₂ hθ₂)).norm)
    (integrable_const _) fun ξ ↦ hObj.lipschitz_paramGrad x₁ x₂ hθ₁ hθ₂ ξ).trans_eq (by simp))

/-- Strong monotonicity of `x ↦ expectedParamGrad f P x θ` with constant `μ` for `θ ∈ Θ`. -/
theorem strong_monotone_expectedParamGrad (hObj : IsParametricSgdObj Θ f M L μ)
    (hIntG : ∃ x₀, ∃ θ₀ ∈ Θ, Integrable (fun ξ ↦ paramGrad f x₀ θ₀ ξ) P)
    (x y : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    μ * ‖x - y‖ ^ 2 ≤ ⟪x - y, expectedParamGrad f P x θ - expectedParamGrad f P y θ⟫_ℝ := by
  have hSub : Integrable (fun ξ ↦ paramGrad f x θ ξ - paramGrad f y θ ξ) P :=
    (integrable_paramGrad hObj hIntG x hθ).sub (integrable_paramGrad hObj hIntG y hθ)
  rw [expectedParamGrad_apply, expectedParamGrad_apply,
    ← integral_sub (integrable_paramGrad hObj hIntG x hθ) (integrable_paramGrad hObj hIntG y hθ),
    ← integral_inner hSub (x - y)]
  refine (by simp : μ * ‖x - y‖ ^ 2 = ∫ _ : Ξ, (μ * ‖x - y‖ ^ 2) ∂P).trans_le
    (integral_mono (integrable_const _) ((innerSL ℝ (x - y)).integrable_comp hSub) fun ξ ↦ ?_)
  have h1 := (hObj.strongConvexOn hθ ξ).add_inner_add_half_le_of_hasFDerivAt
    (g := fun w ↦ paramGrad f w θ ξ) (hObj.hasGradientAt_x x hθ ξ).hasFDerivAt y
  have h2 := (hObj.strongConvexOn hθ ξ).add_inner_add_half_le_of_hasFDerivAt
    (g := fun w ↦ paramGrad f w θ ξ) (hObj.hasGradientAt_x y hθ ξ).hasFDerivAt x
  rw [show y - x = -(x - y) from (neg_sub x y).symm, inner_neg_right, norm_neg] at h1
  rw [real_inner_comm, inner_sub_left]; linarith

/-- Joint Fréchet derivative of `(x, θ) ↦ expectedParamGrad f P x θ` at `(x, θ)` (`θ ∈ Θ`). -/
theorem hasFDerivAt_expectedParamGrad_joint (hObj : IsParametricSgdObj Θ f M L μ)
    (hIntG : ∃ x₀, ∃ θ₀ ∈ Θ, Integrable (fun ξ ↦ paramGrad f x₀ θ₀ ξ) P)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    HasFDerivAt
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        expectedParamGrad f P z.ofLp.1 z.ofLp.2)
      (((Matrix.toEuclideanCLM (𝕜 := ℝ) (expectedHessianXX f P x θ)).comp
          (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m)))) +
        ((euclideanCLM (expectedHessianXTheta f P x θ)).comp
          (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m)))))
      (WithLp.toLp 2 (x, θ)) := by
  let Z := WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))
  let fstL := WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))
  let sndL := WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))
  let opXX : Matrix (Fin d) (Fin d) ℝ →L[ℝ] (Z →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ (euclideanCLM A).comp fstL, map_add' := fun _ _ ↦ by ext z i; simp
        map_smul' := fun _ _ ↦ by ext z i; simp }
      ‖fstL‖ fun A ↦ ((euclideanCLM A).opNorm_comp_le fstL).trans
        ((mul_le_mul_of_nonneg_right (l2_opNorm_le_frobenius A) (norm_nonneg fstL)).trans_eq
          (mul_comm _ _))
  let opXT : Matrix (Fin d) (Fin m) ℝ →L[ℝ] (Z →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    LinearMap.mkContinuous
      { toFun := fun B ↦ (euclideanCLM B).comp sndL, map_add' := fun _ _ ↦ by ext z i; simp
        map_smul' := fun _ _ ↦ by ext z i; simp }
      ‖sndL‖ fun B ↦ ((euclideanCLM B).opNorm_comp_le sndL).trans
        ((mul_le_mul_of_nonneg_right (l2_opNorm_le_frobenius B) (norm_nonneg sndL)).trans_eq
          (mul_comm _ _))
  let U : Set Z := WithLp.ofLp ⁻¹' (Set.univ ×ˢ Θ)
  let z₀ : Z := WithLp.toLp 2 (x, θ)
  have hU : U ∈ 𝓝 z₀ := (isOpen_jointDomain hObj.isOpen).mem_nhds ⟨trivial, hθ⟩
  let F' : Z → Ξ → (Z →L[ℝ] EuclideanSpace ℝ (Fin d)) := fun z ξ ↦
    opXX (paramHessianXX f z.ofLp.1 z.ofLp.2 ξ) + opXT (paramHessianXTheta f z.ofLp.1 z.ofLp.2 ξ)
  have hF_meas :
      ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (fun ξ ↦ paramGrad f z.ofLp.1 z.ofLp.2 ξ) P := by
    filter_upwards [hU] with z hz
    exact (hObj.measurable_paramGrad z.ofLp.1 hz.2).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' z₀) P :=
    (opXX.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_of_measurable_matrix (hObj.measurable_paramHessianXX x hθ))).add
      (opXT.continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_of_measurable_matrix (hObj.measurable_paramHessianXTheta x hθ)))
  have h_deriv : ∀ᵐ ξ ∂P, ∀ z ∈ U,
      HasFDerivAt (fun w : Z ↦ paramGrad f w.ofLp.1 w.ofLp.2 ξ) (F' z ξ) z :=
    Filter.Eventually.of_forall fun ξ z hz ↦
      (hasFDerivAt_paramGrad_joint hObj.isOpen (hObj.contDiffOn ξ) z.ofLp.1 hz.2).congr_fderiv
        (by
          dsimp only [F', opXX, opXT]
          change ((Matrix.toEuclideanCLM (𝕜 := ℝ) (paramHessianXX f z.ofLp.1 z.ofLp.2 ξ)).comp
              fstL) +
            ((euclideanCLM (paramHessianXTheta f z.ofLp.1 z.ofLp.2 ξ)).comp sndL) =
            ((euclideanCLM (paramHessianXX f z.ofLp.1 z.ofLp.2 ξ)).comp fstL) +
              ((euclideanCLM (paramHessianXTheta f z.ofLp.1 z.ofLp.2 ξ)).comp sndL)
          rw [euclideanCLM_eq_toEuclideanCLM])
  have h_bound : ∀ᵐ ξ ∂P, ∀ z ∈ U, ‖F' z ξ‖ ≤ L := Filter.Eventually.of_forall fun ξ z hz ↦ by
    have hfd := (hasFDerivAt_paramGrad_joint hObj.isOpen (hObj.contDiffOn ξ) z.ofLp.1 hz.2).fderiv
    change ‖((euclideanCLM (paramHessianXX f z.ofLp.1 z.ofLp.2 ξ)).comp fstL) +
      ((euclideanCLM (paramHessianXTheta f z.ofLp.1 z.ofLp.2 ξ)).comp sndL)‖ ≤ L
    rw [euclideanCLM_eq_toEuclideanCLM, ← hfd]
    exact hObj.norm_fderiv_paramGrad_joint_le z.ofLp.1 hz.2 ξ
  have hDom := hasFDerivAt_integral_of_dominated_of_fderiv_le hU hF_meas
    (integrable_paramGrad hObj hIntG x hθ) hF'_meas h_bound (integrable_const L) h_deriv
  refine hDom.congr_fderiv ((integral_add
    (opXX.integrable_comp (integrable_paramHessianXX hObj x hθ))
    (opXT.integrable_comp (integrable_paramHessianXTheta hObj x hθ))).trans ?_)
  have hXX : ∫ a, opXX (paramHessianXX f x θ a) ∂P =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (expectedHessianXX f P x θ)).comp fstL := by
    refine (opXX.integral_comp_comm (integrable_paramHessianXX hObj x hθ)).trans ?_
    change (euclideanCLM (expectedHessianXX f P x θ)).comp fstL = _
    rw [euclideanCLM_eq_toEuclideanCLM]
  exact congrArg₂ (· + ·) hXX (opXT.integral_comp_comm (integrable_paramHessianXTheta hObj x hθ))

private lemma hasFDerivAt_expectedParamGrad_swap (hObj : IsParametricSgdObj Θ f M L μ)
    (hIntG : ∃ x₀, ∃ θ₀ ∈ Θ, Integrable (fun ξ ↦ paramGrad f x₀ θ₀ ξ) P)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) ↦ expectedParamGrad f P p.2 p.1)
      (((euclideanCLM (expectedHessianXTheta f P x θ)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin d)))) +
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (expectedHessianXX f P x θ)).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin d)))))
      (θ, x) := by
  let swp : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.snd ℝ _ _).prod (ContinuousLinearMap.fst ℝ _ _))
  refine ((hasFDerivAt_expectedParamGrad_joint hObj hIntG x hθ).comp (θ, x)
    swp.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
  change Matrix.toEuclideanCLM (𝕜 := ℝ) (expectedHessianXX f P x θ) p.2 +
      euclideanCLM (expectedHessianXTheta f P x θ) p.1 =
    euclideanCLM (expectedHessianXTheta f P x θ) p.1 +
      Matrix.toEuclideanCLM (𝕜 := ℝ) (expectedHessianXX f P x θ) p.2
  exact add_comm _ _

/-- `C^1` regularity of `(θ, x) ↦ expectedParamGrad f P x θ` on the open set `Θ ×ˢ Set.univ`. -/
theorem contDiffOn_expectedParamGrad_swap (hObj : IsParametricSgdObj Θ f M L μ)
    (hIntG : ∃ x₀, ∃ θ₀ ∈ Θ, Integrable (fun ξ ↦ paramGrad f x₀ θ₀ ξ) P) :
    ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) ↦ expectedParamGrad f P p.2 p.1)
      (Θ ×ˢ Set.univ) := by
  let E := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d)
  let fstE := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin d))
  let sndE := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin d))
  let swp : E →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp (sndE.prod fstE)
  let G' : E → (E →L[ℝ] EuclideanSpace ℝ (Fin d)) := fun p ↦
    ((euclideanCLM (expectedHessianXTheta f P p.2 p.1)).comp fstE) +
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (expectedHessianXX f P p.2 p.1)).comp sndE)
  have hContG' : ContinuousOn G' (Θ ×ˢ Set.univ) := fun r hr ↦ by
    refine (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_).continuousWithinAt
    have hM := hObj.M_nonneg
    let C : ℝ := (M + 1) * (‖fstE‖ + ‖sndE‖ + 1) * (‖swp‖ + 1)
    have hC_pos : 0 < C := by positivity
    obtain ⟨δ₁, hδ₁, hsub⟩ := Metric.mem_nhds_iff.mp ((hObj.isOpen.prod isOpen_univ).mem_nhds hr)
    refine ⟨min δ₁ (ε / C), lt_min hδ₁ (div_pos hε hC_pos), fun q hq ↦ ?_⟩
    have hq_mem := hsub (lt_of_lt_of_le hq (min_le_left _ _))
    have hq_lt : ‖q - r‖ < ε / C := by
      simpa [dist_eq_norm] using lt_of_lt_of_le hq (min_le_right _ _)
    rw [dist_eq_norm]
    let ΔXT := expectedHessianXTheta f P q.2 q.1 - expectedHessianXTheta f P r.2 r.1
    let ΔXX := expectedHessianXX f P q.2 q.1 - expectedHessianXX f P r.2 r.1
    have hDiffEq : G' q - G' r = ((euclideanCLM ΔXT).comp fstE) + ((euclideanCLM ΔXX).comp sndE) :=
      ContinuousLinearMap.ext fun w ↦ by
        change ((euclideanCLM (expectedHessianXTheta f P q.2 q.1)) w.1 +
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (expectedHessianXX f P q.2 q.1)) w.2) -
          ((euclideanCLM (expectedHessianXTheta f P r.2 r.1)) w.1 +
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (expectedHessianXX f P r.2 r.1)) w.2) =
          (euclideanCLM ΔXT) w.1 + (euclideanCLM ΔXX) w.2
        rw [← euclideanCLM_eq_toEuclideanCLM, ← euclideanCLM_eq_toEuclideanCLM,
          add_sub_add_comm, ← sub_apply, ← sub_apply, ← euclideanCLM_sub, ← euclideanCLM_sub]
    have h1 : ‖(euclideanCLM ΔXT).comp fstE‖ ≤ M * ‖swp (q - r)‖ * ‖fstE‖ := by
      refine ((euclideanCLM ΔXT).opNorm_comp_le fstE).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg fstE))
      exact (l2_opNorm_le_frobenius ΔXT).trans
        (lipschitz_expectedHessianXTheta (P := P) hObj q.2 r.2 hq_mem.1 hr.1)
    have h2 : ‖(euclideanCLM ΔXX).comp sndE‖ ≤ M * ‖swp (q - r)‖ * ‖sndE‖ := by
      refine ((euclideanCLM ΔXX).opNorm_comp_le sndE).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg sndE))
      exact (l2_opNorm_le_frobenius ΔXX).trans
        (lipschitz_expectedHessianXX (P := P) hObj q.2 r.2 hq_mem.1 hr.1)
    have hswp : ‖swp (q - r)‖ ≤ (‖swp‖ + 1) * ‖q - r‖ :=
      (swp.le_opNorm (q - r)).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    have hK : 0 ≤ (M + 1) * (‖fstE‖ + ‖sndE‖ + 1) := by positivity
    have hmul : (M + 1) * (‖fstE‖ + ‖sndE‖ + 1) * ‖swp (q - r)‖ ≤ C * ‖q - r‖ :=
      (mul_le_mul_of_nonneg_left hswp hK).trans_eq (by dsimp only [C]; ring)
    have hsum : M * ‖swp (q - r)‖ * ‖fstE‖ + M * ‖swp (q - r)‖ * ‖sndE‖ ≤
        (M + 1) * (‖fstE‖ + ‖sndE‖ + 1) * ‖swp (q - r)‖ := by
      nlinarith [norm_nonneg (swp (q - r)), norm_nonneg fstE, norm_nonneg sndE]
    have hnorm : ‖G' q - G' r‖ ≤ C * ‖q - r‖ := by
      rw [hDiffEq]; linarith [norm_add_le ((euclideanCLM ΔXT).comp fstE)
        ((euclideanCLM ΔXX).comp sndE)]
    exact hnorm.trans_lt ((mul_lt_mul_of_pos_left hq_lt hC_pos).trans_eq
      (mul_div_cancel₀ ε hC_pos.ne'))
  intro p hp
  have hmem : Θ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ∈ 𝓝 p :=
    (hObj.isOpen.prod isOpen_univ).mem_nhds hp
  have hc1 : ContDiffAt ℝ ((0 : ℕ) + 1) (fun q : E ↦ expectedParamGrad f P q.2 q.1) p :=
    contDiffAt_succ_iff_hasFDerivAt.mpr ⟨G', ⟨Θ ×ˢ Set.univ, hmem, fun q hq ↦
      hasFDerivAt_expectedParamGrad_swap hObj hIntG hq.1 q.2⟩, by
      rw [Nat.cast_zero]; exact contDiffAt_zero.mpr ⟨Θ ×ˢ Set.univ, hmem, hContG'⟩⟩
  exact hc1.contDiffWithinAt

/-- Integrability of `ξ ↦ f x θ ξ - f 0 θ ξ` under `P` for every `x` and `θ ∈ Θ`. -/
theorem integrable_sub_zero_obj (hObj : IsParametricSgdObj Θ f M L μ)
    (hIntG : ∃ x₀, ∃ θ₀ ∈ Θ, Integrable (fun ξ ↦ paramGrad f x₀ θ₀ ξ) P)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    Integrable (fun ξ ↦ f x θ ξ - f 0 θ ξ) P := by
  refine (((integrable_paramGrad hObj hIntG 0 hθ).norm.mul_const ‖x‖).add
    (integrable_const (L / 2 * ‖x‖ ^ 2))).mono'
    ((hObj.measurable x hθ).sub (hObj.measurable 0 hθ)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  have hlip := (hObj.hasLipschitzGrad hθ ξ).abs_sub_sub_inner_le 0 x
  rw [sub_zero] at hlip; rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
  linarith [abs_sub_abs_le_abs_sub (f x θ ξ - f 0 θ ξ) ⟪paramGrad f 0 θ ξ, x⟫_ℝ,
    abs_real_inner_le_norm (paramGrad f 0 θ ξ) x]

/-- Differentiation under the integral for `y ↦ centeredExpectedObj f P y θ` at `x` (`θ ∈ Θ`). -/
theorem hasGradientAt_centeredExpectedObj_x (hObj : IsParametricSgdObj Θ f M L μ)
    (hIntG : ∃ x₀, ∃ θ₀ ∈ Θ, Integrable (fun ξ ↦ paramGrad f x₀ θ₀ ξ) P)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    HasGradientAt (fun y ↦ centeredExpectedObj f P y θ) (expectedParamGrad f P x θ) x := by
  let Dmap := (toDual ℝ (EuclideanSpace ℝ (Fin d))).toContinuousLinearEquiv.toContinuousLinearMap
  have h_bound : ∀ᵐ ξ ∂P, ∀ y ∈ Metric.ball x 1, ‖Dmap (paramGrad f y θ ξ)‖ ≤
      ‖paramGrad f x θ ξ‖ + L := Filter.Eventually.of_forall fun ξ y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    change ‖toDual ℝ (EuclideanSpace ℝ (Fin d)) (paramGrad f y θ ξ)‖ ≤ _
    rw [(toDual ℝ (EuclideanSpace ℝ (Fin d))).norm_map _]
    nlinarith [(hObj.hasLipschitzGrad hθ ξ).lipschitz y x,
      norm_le_insert' (paramGrad f y θ ξ) (paramGrad f x θ ξ), hObj.L_nonneg]
  have hDom := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x zero_lt_one)
    (Filter.Eventually.of_forall fun y ↦
      ((hObj.measurable y hθ).sub (hObj.measurable 0 hθ)).aestronglyMeasurable)
    (integrable_sub_zero_obj hObj hIntG x hθ)
    (Dmap.continuous.comp_aestronglyMeasurable
      (hObj.measurable_paramGrad x hθ).aestronglyMeasurable)
    h_bound ((integrable_paramGrad hObj hIntG x hθ).norm.add (integrable_const L))
    (Filter.Eventually.of_forall fun ξ y _ ↦
      (hObj.hasGradientAt_x y hθ ξ).hasFDerivAt.sub_const (f 0 θ ξ))
  rw [Dmap.integral_comp_comm (integrable_paramGrad hObj hIntG x hθ)] at hDom
  exact hasGradientAt_iff_hasFDerivAt.mpr hDom

/-- Strong convexity of `x ↦ centeredExpectedObj f P x θ` with constant `μ` for `θ ∈ Θ`. -/
theorem strongConvexOn_centeredExpectedObj (hObj : IsParametricSgdObj Θ f M L μ)
    (hIntG : ∃ x₀, ∃ θ₀ ∈ Θ, Integrable (fun ξ ↦ paramGrad f x₀ θ₀ ξ) P)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    StrongConvexOn Set.univ μ (fun x ↦ centeredExpectedObj f P x θ) := by
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hIntA := (integrable_sub_zero_obj hObj hIntG x hθ).const_mul a
  have hIntB := (integrable_sub_zero_obj hObj hIntG y hθ).const_mul b
  have hIntAB :
      Integrable (fun ξ ↦ a * (f x θ ξ - f 0 θ ξ) + b * (f y θ ξ - f 0 θ ξ)) P := hIntA.add hIntB
  have hIntSub :
      Integrable
        (fun ξ ↦ a * (f x θ ξ - f 0 θ ξ) + b * (f y θ ξ - f 0 θ ξ) -
          a * b * (μ / 2 * ‖x - y‖ ^ 2)) P := hIntAB.sub (integrable_const _)
  refine (integral_mono (integrable_sub_zero_obj hObj hIntG (a • x + b • y) hθ) hIntSub
    fun ξ ↦ ?_).trans_eq ?_
  · have hsc := (hObj.strongConvexOn hθ ξ).2 hx hy ha hb hab
    dsimp only [smul_eq_mul] at hsc ⊢
    have hab0 : a * f 0 θ ξ + b * f 0 θ ξ = f 0 θ ξ := by rw [← add_mul, hab, one_mul]
    linarith
  · rw [integral_sub hIntAB (integrable_const _), integral_add hIntA hIntB,
      integral_const_mul, integral_const_mul, integral_const]
    simp [smul_eq_mul]

/-- Integrability of `f x₁ θ ·` at one state `x₁` implies integrability of `f x θ ·` for all `x`. -/
theorem integrable_obj_of_exists (hObj : IsParametricSgdObj Θ f M L μ)
    (hIntG : ∃ x₀, ∃ θ₀ ∈ Θ, Integrable (fun ξ ↦ paramGrad f x₀ θ₀ ξ) P)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    (hIntF : ∃ x₁, Integrable (fun ξ ↦ f x₁ θ ξ) P) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ξ ↦ f x θ ξ) P := by
  obtain ⟨x₁, hx₁⟩ := hIntF
  exact (((integrable_sub_zero_obj hObj hIntG x hθ).sub
    (integrable_sub_zero_obj hObj hIntG x₁ hθ)).add hx₁).congr
    (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)

private lemma expectedObj_eq_centered_add (hObj : IsParametricSgdObj Θ f M L μ)
    (hIntG : ∃ x₀, ∃ θ₀ ∈ Θ, Integrable (fun ξ ↦ paramGrad f x₀ θ₀ ξ) P)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    (hIntF : ∃ x₁, Integrable (fun ξ ↦ f x₁ θ ξ) P) (x : EuclideanSpace ℝ (Fin d)) :
    expectedObj f P x θ = centeredExpectedObj f P x θ + expectedObj f P 0 θ := by
  rw [centeredExpectedObj_apply, expectedObj_apply, expectedObj_apply,
    integral_sub (integrable_obj_of_exists hObj hIntG hθ hIntF x)
      (integrable_obj_of_exists hObj hIntG hθ hIntF 0), sub_add_cancel]

/-- Differentiation under the integral for `y ↦ expectedObj f P y θ` at `x` (`θ ∈ Θ`). -/
theorem hasGradientAt_expectedObj_x (hObj : IsParametricSgdObj Θ f M L μ)
    (hIntG : ∃ x₀, ∃ θ₀ ∈ Θ, Integrable (fun ξ ↦ paramGrad f x₀ θ₀ ξ) P)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    (hIntF : ∃ x₁, Integrable (fun ξ ↦ f x₁ θ ξ) P) :
    HasGradientAt (fun y ↦ expectedObj f P y θ) (expectedParamGrad f P x θ) x := by
  rw [show (fun y ↦ expectedObj f P y θ) = fun y ↦ centeredExpectedObj f P y θ + expectedObj f P 0 θ
    from funext fun y ↦ expectedObj_eq_centered_add hObj hIntG hθ hIntF y]
  exact hasGradientAt_iff_hasFDerivAt.mpr
    ((hasGradientAt_centeredExpectedObj_x hObj hIntG x hθ).hasFDerivAt.add_const _)

/-- Identity `gradient (fun y ↦ expectedObj f P y θ) x = expectedParamGrad f P x θ`. -/
theorem gradient_expectedObj_x (hObj : IsParametricSgdObj Θ f M L μ)
    (hIntG : ∃ x₀, ∃ θ₀ ∈ Θ, Integrable (fun ξ ↦ paramGrad f x₀ θ₀ ξ) P)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    (hIntF : ∃ x₁, Integrable (fun ξ ↦ f x₁ θ ξ) P) :
    gradient (fun y ↦ expectedObj f P y θ) x = expectedParamGrad f P x θ :=
  (hasGradientAt_expectedObj_x hObj hIntG x hθ hIntF).gradient

/-- Strong convexity of `x ↦ expectedObj f P x θ` with constant `μ` for `θ ∈ Θ`. -/
theorem strongConvexOn_expectedObj (hObj : IsParametricSgdObj Θ f M L μ)
    (hIntG : ∃ x₀, ∃ θ₀ ∈ Θ, Integrable (fun ξ ↦ paramGrad f x₀ θ₀ ξ) P)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    (hIntF : ∃ x₁, Integrable (fun ξ ↦ f x₁ θ ξ) P) :
    StrongConvexOn Set.univ μ (fun x ↦ expectedObj f P x θ) := by
  rw [show (fun x ↦ expectedObj f P x θ) = fun x ↦ centeredExpectedObj f P x θ + expectedObj f P 0 θ
    from funext fun x ↦ expectedObj_eq_centered_add hObj hIntG hθ hIntF x]
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hsc := (strongConvexOn_centeredExpectedObj hObj hIntG hθ).2 hx hy ha hb hab
  dsimp only [smul_eq_mul] at hsc ⊢
  have hab0 : a * expectedObj f P 0 θ + b * expectedObj f P 0 θ = expectedObj f P 0 θ := by
    rw [← add_mul, hab, one_mul]
  linarith

/-! ### 2. Solution Mapping `optSol`, Implicit Differentiation, and Derivative Problem -/

/-- Existence and uniqueness of `x ∈ ℝ^d` solving `expectedParamGrad f P x θ = 0` for `θ ∈ Θ`. -/
theorem existsUnique_expectedParamGrad_eq_zero (hObj : IsParametricSgdObj Θ f M L μ)
    (hIntG : ∃ x₀, ∃ θ₀ ∈ Θ, Integrable (fun ξ ↦ paramGrad f x₀ θ₀ ξ) P)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    ∃! x : EuclideanSpace ℝ (Fin d), expectedParamGrad f P x θ = 0 := by
  by_cases hd : d = 0
  · subst hd; exact ⟨0, Subsingleton.elim _ _, fun y _ ↦ Subsingleton.elim y 0⟩
  · have hΞ : Nonempty Ξ := by
      by_contra hne; rw [not_nonempty_iff] at hne
      have h1 : P Set.univ = 1 := measure_univ
      rw [Set.univ_eq_empty_iff.mpr hne, measure_empty] at h1; exact zero_ne_one h1
    have hL := hObj.L_pos; have hμ := hObj.μ_pos
    have hμL : μ ≤ L := hObj.le_smooth (Nat.pos_of_ne_zero hd) ⟨θ, hθ⟩
    let η : ℝ := μ / (2 * L ^ 2)
    have hη_pos : 0 < η := div_pos hμ (by positivity)
    let q : ℝ := 1 - 3 * μ ^ 2 / (4 * L ^ 2)
    have hq_nn : 0 ≤ q := by
      have hsq : μ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hμ.le hμL 2
      have hdiv : 3 * μ ^ 2 / (4 * L ^ 2) ≤ 3 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    have hq_lt : q < 1 := by
      have hpos : 0 < 3 * μ ^ 2 / (4 * L ^ 2) := div_pos (by positivity) (by positivity)
      linarith
    let K : ℝ≥0 := ⟨Real.sqrt q, Real.sqrt_nonneg q⟩
    let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ x - η • expectedParamGrad f P x θ
    have hContract : ContractingWith K T := by
      refine ⟨(Real.sqrt_lt' zero_lt_one).mpr (by simpa using hq_lt),
        LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
      rw [dist_eq_norm, dist_eq_norm]
      let u := x - y
      let v := expectedParamGrad f P x θ - expectedParamGrad f P y θ
      have hexp : ‖T x - T y‖ ^ 2 = ‖u‖ ^ 2 - 2 * η * ⟪u, v⟫_ℝ + η ^ 2 * ‖v‖ ^ 2 := by
        rw [show T x - T y = u - η • v by simp [T, u, v, smul_sub, sub_sub_sub_comm],
          norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη_pos.le, real_inner_smul_right]; ring
      have hmono := strong_monotone_expectedParamGrad hObj hIntG x y hθ
      have hlip : ‖v‖ ≤ L * ‖u‖ := by
        have hl := lipschitz_expectedParamGrad hObj hIntG x y hθ hθ
        have hn : ‖WithLp.toLp 2 (u, θ - θ)‖ = ‖u‖ :=
          (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp)
        simpa [u, v, hn] using hl
      have hv_sq : ‖v‖ ^ 2 ≤ L ^ 2 * ‖u‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) hlip 2).trans_eq (mul_pow L ‖u‖ 2)
      have hcoeff : 1 - 2 * η * μ + η ^ 2 * L ^ 2 = q := by
        dsimp [η, q]; have hL0 : L ≠ 0 := hL.ne'; field_simp; ring
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg q) (norm_nonneg _))).mp ?_
      rw [hexp, mul_pow]
      change ‖u‖ ^ 2 - 2 * η * ⟪u, v⟫_ℝ + η ^ 2 * ‖v‖ ^ 2 ≤ Real.sqrt q ^ 2 * ‖u‖ ^ 2
      rw [Real.sq_sqrt hq_nn, ← hcoeff]; nlinarith [hη_pos]
    have hFixIff : ∀ x, Function.IsFixedPt T x ↔ expectedParamGrad f P x θ = 0 := fun x ↦ by
      change x - η • expectedParamGrad f P x θ = x ↔ _
      rw [sub_eq_self, smul_eq_zero]
      exact ⟨fun h ↦ h.resolve_left hη_pos.ne', fun h ↦ Or.inr h⟩
    exact ⟨hContract.fixedPoint T, (hFixIff _).mp hContract.fixedPoint_isFixedPt,
      fun x hx ↦ hContract.fixedPoint_unique ((hFixIff x).mpr hx)⟩

end ExpectedDerivatives

section OptSolDefs

variable {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
  (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ) (P : Measure Ξ)

/-- Unique parametric optimal solution `x⋆(θ) ∈ ℝ^d` solving `∫ ∇_x f(x, θ; ξ) dP(ξ) = 0` when
such a unique zero exists, and `0` otherwise. -/
noncomputable def optSol (θ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin d) :=
  @dite _ (∃! x : EuclideanSpace ℝ (Fin d), expectedParamGrad f P x θ = 0)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Defining formula for `optSol`. -/
theorem optSol_def (θ : EuclideanSpace ℝ (Fin m)) :
    optSol f P θ =
      @dite _ (∃! x : EuclideanSpace ℝ (Fin d), expectedParamGrad f P x θ = 0)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by
  rfl

/-- Coordinate Jacobian matrix `∂x⋆(θ) ∈ ℝ^{d × m}` of the parametric solution mapping `optSol`. -/
noncomputable def optSolJacobian (θ : EuclideanSpace ℝ (Fin m)) : Matrix (Fin d) (Fin m) ℝ :=
  jacobianMatrix (optSol f P) θ

/-- Defining formula for `optSolJacobian`. -/
theorem optSolJacobian_def : optSolJacobian f P = fun θ ↦ jacobianMatrix (optSol f P) θ := by rfl

/-- Pointwise evaluation of `optSolJacobian`. -/
@[simp, grind =]
theorem optSolJacobian_apply (θ : EuclideanSpace ℝ (Fin m)) :
    optSolJacobian f P θ = jacobianMatrix (optSol f P) θ := by rfl

/-- Sample quadratic objective `⟨(1/2) ∇²_{xx} f(x⋆(θ), θ; ξ) D + ∇²_{xθ} f(x⋆(θ), θ; ξ), D⟩_F`
for the Jacobian minimization problem. -/
noncomputable def optDerSampleObj (θ : EuclideanSpace ℝ (Fin m))
    (D : Matrix (Fin d) (Fin m) ℝ) (ξ : Ξ) : ℝ :=
  ⟪(1 / 2 : ℝ) • (paramHessianXX f (optSol f P θ) θ ξ * D) +
    paramHessianXTheta f (optSol f P θ) θ ξ, D⟫_ℝ

/-- Defining formula for `optDerSampleObj`. -/
theorem optDerSampleObj_def (θ : EuclideanSpace ℝ (Fin m)) :
    optDerSampleObj f P θ = fun D ξ ↦
      ⟪(1 / 2 : ℝ) • (paramHessianXX f (optSol f P θ) θ ξ * D) +
        paramHessianXTheta f (optSol f P θ) θ ξ, D⟫_ℝ := by rfl

/-- Pointwise evaluation of `optDerSampleObj`. -/
@[simp, grind =]
theorem optDerSampleObj_apply (θ : EuclideanSpace ℝ (Fin m))
    (D : Matrix (Fin d) (Fin m) ℝ) (ξ : Ξ) :
    optDerSampleObj f P θ D ξ =
      ⟪(1 / 2 : ℝ) • (paramHessianXX f (optSol f P θ) θ ξ * D) +
        paramHessianXTheta f (optSol f P θ) θ ξ, D⟫_ℝ := by rfl

/-- Expected quadratic Jacobian minimization objective `∫ optDerSampleObj f P θ D ξ dP(ξ)`. -/
noncomputable def optDerObj (θ : EuclideanSpace ℝ (Fin m)) (D : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  ∫ ξ, optDerSampleObj f P θ D ξ ∂P

/-- Defining formula for `optDerObj`. -/
theorem optDerObj_def (θ : EuclideanSpace ℝ (Fin m)) :
    optDerObj f P θ = fun D ↦ ∫ ξ, optDerSampleObj f P θ D ξ ∂P := by rfl

/-- Pointwise evaluation of `optDerObj`. -/
@[simp, grind =]
theorem optDerObj_apply (θ : EuclideanSpace ℝ (Fin m)) (D : Matrix (Fin d) (Fin m) ℝ) :
    optDerObj f P θ D = ∫ ξ, optDerSampleObj f P θ D ξ ∂P := by rfl

end OptSolDefs

section OptSolAndIFT

variable {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {Θ : Set (EuclideanSpace ℝ (Fin m))}
  {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
  {M L μ : ℝ} {P : Measure Ξ} [IsProbabilityMeasure P]

/-- First-order stationarity `expectedParamGrad f P (optSol f P θ) θ = 0` for `θ ∈ Θ`. -/
theorem expectedParamGrad_optSol (hObj : IsParametricSgdObj Θ f M L μ)
    (hIntG : ∃ x₀, ∃ θ₀ ∈ Θ, Integrable (fun ξ ↦ paramGrad f x₀ θ₀ ξ) P)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    expectedParamGrad f P (optSol f P θ) θ = 0 := by
  classical
  rw [optSol_def]; split_ifs with h
  · exact h.choose_spec.1
  · exact False.elim (h (existsUnique_expectedParamGrad_eq_zero hObj hIntG hθ))

/-- Characterization `expectedParamGrad f P x θ = 0 ↔ x = optSol f P θ` for `θ ∈ Θ`. -/
theorem expectedParamGrad_eq_zero_iff (hObj : IsParametricSgdObj Θ f M L μ)
    (hIntG : ∃ x₀, ∃ θ₀ ∈ Θ, Integrable (fun ξ ↦ paramGrad f x₀ θ₀ ξ) P)
    {x : EuclideanSpace ℝ (Fin d)} {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    expectedParamGrad f P x θ = 0 ↔ x = optSol f P θ := by
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ expectedParamGrad_optSol hObj hIntG hθ⟩
  obtain ⟨z, _, hz_uniq⟩ := existsUnique_expectedParamGrad_eq_zero hObj hIntG hθ
  exact (hz_uniq x hx).trans (hz_uniq (optSol f P θ) (expectedParamGrad_optSol hObj hIntG hθ)).symm

/-- Quadratic growth of `centeredExpectedObj` around `optSol f P θ` for `θ ∈ Θ`. -/
theorem centeredExpectedObj_optSol_le (hObj : IsParametricSgdObj Θ f M L μ)
    (hIntG : ∃ x₀, ∃ θ₀ ∈ Θ, Integrable (fun ξ ↦ paramGrad f x₀ θ₀ ξ) P)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    centeredExpectedObj f P (optSol f P θ) θ + μ / 2 * ‖x - optSol f P θ‖ ^ 2 ≤
      centeredExpectedObj f P x θ := by
  have h := (strongConvexOn_centeredExpectedObj hObj hIntG hθ).add_inner_add_half_le_of_hasFDerivAt
    (g := fun y ↦ expectedParamGrad f P y θ)
    (hasGradientAt_centeredExpectedObj_x hObj hIntG (optSol f P θ) hθ).hasFDerivAt x
  rwa [expectedParamGrad_optSol hObj hIntG hθ, inner_zero_left, add_zero] at h

/-- Quadratic growth of `expectedObj` around `optSol f P θ` when `f · θ ·` is integrable at one
point. -/
theorem expectedObj_optSol_add_quadratic_le (hObj : IsParametricSgdObj Θ f M L μ)
    (hIntG : ∃ x₀, ∃ θ₀ ∈ Θ, Integrable (fun ξ ↦ paramGrad f x₀ θ₀ ξ) P)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    (hIntF : ∃ x₁, Integrable (fun ξ ↦ f x₁ θ ξ) P) (x : EuclideanSpace ℝ (Fin d)) :
    expectedObj f P (optSol f P θ) θ + μ / 2 * ‖x - optSol f P θ‖ ^ 2 ≤
      expectedObj f P x θ := by
  rw [expectedObj_eq_centered_add hObj hIntG hθ hIntF (optSol f P θ),
    expectedObj_eq_centered_add hObj hIntG hθ hIntF x]
  linarith [centeredExpectedObj_optSol_le hObj hIntG x hθ]

/-- Unique global minimizer characterization of `optSol f P θ` for `expectedObj`. -/
theorem forall_expectedObj_le_iff (hObj : IsParametricSgdObj Θ f M L μ)
    (hIntG : ∃ x₀, ∃ θ₀ ∈ Θ, Integrable (fun ξ ↦ paramGrad f x₀ θ₀ ξ) P)
    {x : EuclideanSpace ℝ (Fin d)} {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    (hIntF : ∃ x₁, Integrable (fun ξ ↦ f x₁ θ ξ) P) :
    (∀ y, expectedObj f P x θ ≤ expectedObj f P y θ) ↔ x = optSol f P θ := by
  refine ⟨fun hmin ↦ ?_, fun h y ↦ ?_⟩
  · have hle : μ / 2 * ‖x - optSol f P θ‖ ^ 2 ≤ 0 := by
      linarith [hmin (optSol f P θ), expectedObj_optSol_add_quadratic_le hObj hIntG hθ hIntF x]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hle (half_pos hObj.μ_pos)) (sq_nonneg _))))
  · subst h; linarith [expectedObj_optSol_add_quadratic_le hObj hIntG hθ hIntF y,
      mul_nonneg (half_pos hObj.μ_pos).le (sq_nonneg ‖y - optSol f P θ‖)]

/-- Pointwise `C^1` regularity of `optSol f P` at every `θ ∈ Θ` via the implicit function
theorem. -/
theorem contDiffAt_optSol (hObj : IsParametricSgdObj Θ f M L μ)
    (hIntG : ∃ x₀, ∃ θ₀ ∈ Θ, Integrable (fun ξ ↦ paramGrad f x₀ θ₀ ξ) P)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    ContDiffAt ℝ 1 (optSol f P) θ := by
  let G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ expectedParamGrad f P p.2 p.1
  let xStar := optSol f P θ
  have hmem : Θ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ∈ 𝓝 (θ, xStar) :=
    (hObj.isOpen.prod isOpen_univ).mem_nhds ⟨hθ, trivial⟩
  have cdf : ContDiffAt ℝ 1 G (θ, xStar) :=
    ((contDiffOn_expectedParamGrad_swap hObj hIntG) (θ, xStar) ⟨hθ, trivial⟩).contDiffAt hmem
  have if₂ : (fderiv ℝ G (θ, xStar) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m))
        (EuclideanSpace ℝ (Fin d))).IsInvertible := by
    rw [show fderiv ℝ G (θ, xStar) ∘L ContinuousLinearMap.inr ℝ _ _ =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (expectedHessianXX f P xStar θ) by
      rw [(hasFDerivAt_expectedParamGrad_swap hObj hIntG hθ xStar).fderiv]; ext u i; simp]
    exact isInvertible_toEuclideanCLM_expectedHessianXX hObj xStar hθ
  have hev : cdf.implicitFunction one_ne_zero if₂ =ᶠ[𝓝 θ] optSol f P := by
    filter_upwards [cdf.eventually_apply_implicitFunction one_ne_zero if₂,
      hObj.isOpen.mem_nhds hθ] with θ' hEq hθ'
    dsimp only [G, xStar] at hEq
    rw [expectedParamGrad_optSol hObj hIntG hθ] at hEq
    exact (expectedParamGrad_eq_zero_iff hObj hIntG hθ').mp hEq
  exact (cdf.contDiffAt_implicitFunction one_ne_zero if₂).congr_of_eventuallyEq hev.symm

/-- `C^1` regularity of `optSol f P` on the open parameter set `Θ`. -/
theorem contDiffOn_optSol (hObj : IsParametricSgdObj Θ f M L μ)
    (hIntG : ∃ x₀, ∃ θ₀ ∈ Θ, Integrable (fun ξ ↦ paramGrad f x₀ θ₀ ξ) P) :
    ContDiffOn ℝ 1 (optSol f P) Θ :=
  fun _ hθ ↦ (contDiffAt_optSol hObj hIntG hθ).contDiffWithinAt

/-- Fréchet differentiability of `optSol f P` at every `θ ∈ Θ`. -/
theorem differentiableAt_optSol (hObj : IsParametricSgdObj Θ f M L μ)
    (hIntG : ∃ x₀, ∃ θ₀ ∈ Θ, Integrable (fun ξ ↦ paramGrad f x₀ θ₀ ξ) P)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    DifferentiableAt ℝ (optSol f P) θ :=
  (contDiffAt_optSol hObj hIntG hθ).differentiableAt one_ne_zero

/-- Implicit differentiation linear system
`∇²_{xx} F(x⋆(θ), θ) ∂x⋆(θ) + ∇²_{xθ} F(x⋆(θ), θ) = 0` for `θ ∈ Θ`. -/
theorem expectedHessianXX_mul_optSolJacobian_add (hObj : IsParametricSgdObj Θ f M L μ)
    (hIntG : ∃ x₀, ∃ θ₀ ∈ Θ, Integrable (fun ξ ↦ paramGrad f x₀ θ₀ ξ) P)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    expectedHessianXX f P (optSol f P θ) θ * optSolJacobian f P θ +
      expectedHessianXTheta f P (optSol f P θ) θ = 0 := by
  let xStar := optSol f P θ
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))).symm.toContinuousLinearMap
  have hChain := (hasFDerivAt_expectedParamGrad_joint hObj hIntG xStar hθ).comp θ
    (e.hasFDerivAt.comp θ ((differentiableAt_optSol hObj hIntG hθ).hasFDerivAt.prodMk
      (hasFDerivAt_id θ)))
  have hZero : HasFDerivAt
      ((fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
          expectedParamGrad f P z.ofLp.1 z.ofLp.2) ∘
        fun θ' ↦ WithLp.toLp 2 (optSol f P θ', θ'))
      (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d)) θ := by
    refine (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin d)) θ).congr_of_eventuallyEq ?_
    filter_upwards [hObj.isOpen.mem_nhds hθ] with θ' hθ'
    exact expectedParamGrad_optSol hObj hIntG hθ'
  have hOpEq := hChain.unique hZero
  apply euclideanCLM_injective
  rw [euclideanCLM_add, euclideanCLM_mul, euclideanCLM_eq_toEuclideanCLM, optSolJacobian_apply,
    euclideanCLM_jacobianMatrix, euclideanCLM_zero]
  ext v i; simpa [e, xStar] using congrArg
    (fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦ (L v).ofLp i) hOpEq

/-- Stochastic linear system `∫ (∇²_{xx} f(x⋆(θ), θ; ξ) ∂x⋆(θ) + ∇²_{xθ} f(x⋆(θ), θ; ξ)) dP = 0`. -/
theorem integral_optSolJacobian_linear_system (hObj : IsParametricSgdObj Θ f M L μ)
    (hIntG : ∃ x₀, ∃ θ₀ ∈ Θ, Integrable (fun ξ ↦ paramGrad f x₀ θ₀ ξ) P)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    ∫ ξ, (paramHessianXX f (optSol f P θ) θ ξ * optSolJacobian f P θ +
      paramHessianXTheta f (optSol f P θ) θ ξ) ∂P = 0 := by
  have hInt1 : Integrable (fun ξ ↦ paramHessianXX f (optSol f P θ) θ ξ * optSolJacobian f P θ) P :=
    (mulRightCLM (optSolJacobian f P θ)).integrable_comp
      (integrable_paramHessianXX (P := P) hObj (optSol f P θ) hθ)
  rw [integral_add hInt1 (integrable_paramHessianXTheta (P := P) hObj (optSol f P θ) hθ),
    ← expectedHessianXX_mul hObj (optSol f P θ) hθ (optSolJacobian f P θ),
    ← expectedHessianXTheta_apply]
  exact expectedHessianXX_mul_optSolJacobian_add hObj hIntG hθ

/-- Uniqueness of `optSolJacobian f P θ` as the solution to the implicit linear system. -/
theorem expectedHessianXX_mul_add_eq_zero_iff (hObj : IsParametricSgdObj Θ f M L μ)
    (hIntG : ∃ x₀, ∃ θ₀ ∈ Θ, Integrable (fun ξ ↦ paramGrad f x₀ θ₀ ξ) P)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) {D : Matrix (Fin d) (Fin m) ℝ} :
    expectedHessianXX f P (optSol f P θ) θ * D +
      expectedHessianXTheta f P (optSol f P θ) θ = 0 ↔ D = optSolJacobian f P θ := by
  refine ⟨fun hD ↦ ?_, fun h ↦ h ▸ expectedHessianXX_mul_optSolJacobian_add hObj hIntG hθ⟩
  have hDiff : expectedHessianXX f P (optSol f P θ) θ * (D - optSolJacobian f P θ) = 0 := by
    rw [Matrix.mul_sub, sub_eq_zero]
    exact add_right_cancel (hD.trans (expectedHessianXX_mul_optSolJacobian_add hObj hIntG hθ).symm)
  have hpd := frobenius_inner_expectedHessianXX_mul_ge (P := P) hObj (optSol f P θ) hθ
    (D - optSolJacobian f P θ)
  rw [hDiff, inner_zero_right] at hpd
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hpd hObj.μ_pos) (sq_nonneg _))))

end OptSolAndIFT

section OptDerProblem

variable {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {Θ : Set (EuclideanSpace ℝ (Fin m))}
  {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ} {M L μ : ℝ} {P : Measure Ξ}

private lemma frobenius_inner_symm_mul {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    (E₁ E₂ : Matrix (Fin d) (Fin m) ℝ) : ⟪S * E₁, E₂⟫_ℝ = ⟪E₁, S * E₂⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, hS.eq, Matrix.mul_assoc]

/-- Frobenius gradient of `E ↦ optDerSampleObj f P θ E ξ` at `D` for `θ ∈ Θ`. -/
theorem hasGradientAt_optDerSampleObj (hObj : IsParametricSgdObj Θ f M L μ)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (D : Matrix (Fin d) (Fin m) ℝ) (ξ : Ξ) :
    HasGradientAt (fun E ↦ optDerSampleObj f P θ E ξ)
      (paramHessianXX f (optSol f P θ) θ ξ * D + paramHessianXTheta f (optSol f P θ) θ ξ) D := by
  let H := paramHessianXX f (optSol f P θ) θ ξ
  let B := paramHessianXTheta f (optSol f P θ) θ ξ
  rw [hasGradientAt_iff_hasFDerivAt]
  refine @HasFDerivAt.of_isLittleO ℝ _ (Matrix (Fin d) (Fin m) ℝ) _
    Matrix.frobeniusInnerProductSpace.toNormedSpace ℝ _ _
    (fun E ↦ optDerSampleObj f P θ E ξ)
    (InnerProductSpace.toDual ℝ (Matrix (Fin d) (Fin m) ℝ) (H * D + B)) D
    (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
  have hH1 : 0 < ‖H‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg H) zero_lt_one
  filter_upwards [Metric.ball_mem_nhds D (div_pos hc hH1)] with E hE
  rw [InnerProductSpace.toDual_apply_apply]
  let Δ := E - D
  have hId : optDerSampleObj f P θ E ξ - optDerSampleObj f P θ D ξ - ⟪H * D + B, Δ⟫_ℝ =
      (1 / 2 : ℝ) * ⟪H * Δ, Δ⟫_ℝ := by
    rw [optDerSampleObj_apply, optDerSampleObj_apply]
    change ⟪(1 / 2 : ℝ) • (H * E) + B, E⟫_ℝ - ⟪(1 / 2 : ℝ) • (H * D) + B, D⟫_ℝ -
      ⟪H * D + B, Δ⟫_ℝ = (1 / 2 : ℝ) * ⟪H * Δ, Δ⟫_ℝ
    have hSymm : ⟪H * Δ, D⟫_ℝ = ⟪H * D, Δ⟫_ℝ :=
      (frobenius_inner_symm_mul (hObj.isSymm_paramHessianXX (optSol f P θ) hθ ξ) Δ D).trans
        (real_inner_comm (H * D) Δ)
    rw [show E = D + Δ from (add_sub_cancel D E).symm, Matrix.mul_add, smul_add, inner_add_left,
      inner_add_left, inner_add_left, inner_add_left, inner_add_right, inner_add_right,
      inner_add_right, Matrix.frobenius_inner_smul_left, Matrix.frobenius_inner_smul_left,
      Matrix.frobenius_inner_smul_left, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
      hSymm]
    linarith
  rw [hId, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 : |⟪H * Δ, Δ⟫_ℝ| ≤ (‖H‖ + 1) * ‖Δ‖ * ‖Δ‖ :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
      (Matrix.frobenius_norm_mul H Δ) (norm_nonneg Δ)).trans (by nlinarith [norm_nonneg Δ]))
  have hΔ_lt : ‖Δ‖ < c / (‖H‖ + 1) := by simpa [Metric.mem_ball, dist_eq_norm, Δ] using hE
  have h2 : (‖H‖ + 1) * ‖Δ‖ ≤ c :=
    (mul_le_mul_of_nonneg_left hΔ_lt.le hH1.le).trans_eq (mul_div_cancel₀ c hH1.ne')
  nlinarith [norm_nonneg Δ, abs_nonneg ⟪H * Δ, Δ⟫_ℝ]

local instance instCompleteSpaceMatrixFrobenius {d m : ℕ} :
    @CompleteSpace (Matrix (Fin d) (Fin m) ℝ)
      Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace := inferInstance

attribute [-instance] Matrix.frobeniusNormedSpace Matrix.module in
private lemma contDiff_optDerSampleObj_of_mem (hObj : IsParametricSgdObj Θ f M L μ)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (ξ : Ξ) :
    ContDiff ℝ 1 (fun E ↦ optDerSampleObj f P θ E ξ) := by
  let H := paramHessianXX f (optSol f P θ) θ ξ
  let B := paramHessianXTheta f (optSol f P θ) θ ξ
  refine contDiff_one_iff_hasFDerivAt.mpr
    ⟨fun D ↦ InnerProductSpace.toDual ℝ (Matrix (Fin d) (Fin m) ℝ) (H * D + B), ?_,
      fun D ↦ (hasGradientAt_optDerSampleObj (P := P) hObj hθ D ξ).hasFDerivAt⟩
  refine Metric.continuous_iff.mpr fun D₁ ε hε ↦ ?_
  have hH1 : 0 < ‖H‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg H) zero_lt_one
  refine ⟨ε / (‖H‖ + 1), div_pos hε hH1, fun D₂ hD₂ ↦ ?_⟩
  rw [dist_eq_norm] at hD₂ ⊢
  rw [← map_sub, (InnerProductSpace.toDual ℝ (Matrix (Fin d) (Fin m) ℝ)).norm_map,
    add_sub_add_right_eq_sub, ← Matrix.mul_sub]
  exact ((Matrix.frobenius_norm_mul H (D₂ - D₁)).trans
      (by nlinarith [norm_nonneg (D₂ - D₁)])).trans_lt
    ((mul_lt_mul_of_pos_left hD₂ hH1).trans_eq (mul_div_cancel₀ ε hH1.ne'))

/-- Formula `gradient (fun E ↦ optDerSampleObj f P θ E ξ) D = ∇²_{xx} f D + ∇²_{xθ} f` (`θ ∈ Θ`). -/
theorem gradient_optDerSampleObj (hObj : IsParametricSgdObj Θ f M L μ)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (D : Matrix (Fin d) (Fin m) ℝ) (ξ : Ξ) :
    gradient (fun E ↦ optDerSampleObj f P θ E ξ) D =
      paramHessianXX f (optSol f P θ) θ ξ * D + paramHessianXTheta f (optSol f P θ) θ ξ :=
  (hasGradientAt_optDerSampleObj (P := P) hObj hθ D ξ).gradient

private lemma optDerSampleObj_eq_linear_comb (θ : EuclideanSpace ℝ (Fin m))
    (D : Matrix (Fin d) (Fin m) ℝ) (ξ : Ξ) :
    optDerSampleObj f P θ D ξ =
      (1 / 2 : ℝ) * ⟪paramHessianXX f (optSol f P θ) θ ξ * D, D⟫_ℝ +
        ⟪paramHessianXTheta f (optSol f P θ) θ ξ, D⟫_ℝ := by
  rw [optDerSampleObj_apply, inner_add_left, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real]

variable [IsProbabilityMeasure P]

private lemma frobInner_hessian_comm (hObj : IsParametricSgdObj Θ f M L μ)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (D W : Matrix (Fin d) (Fin m) ℝ) :
    Integrable (fun ξ ↦ ⟪paramHessianXX f (optSol f P θ) θ ξ * D, W⟫_ℝ) P ∧
      Integrable (fun ξ ↦ ⟪paramHessianXTheta f (optSol f P θ) θ ξ, W⟫_ℝ) P ∧
      ∫ ξ, ⟪paramHessianXX f (optSol f P θ) θ ξ * D, W⟫_ℝ ∂P =
        ⟪expectedHessianXX f P (optSol f P θ) θ * D, W⟫_ℝ ∧
      ∫ ξ, ⟪paramHessianXTheta f (optSol f P θ) θ ξ, W⟫_ℝ ∂P =
        ⟪expectedHessianXTheta f P (optSol f P θ) θ, W⟫_ℝ := by
  have hInt1 : Integrable (fun ξ ↦ paramHessianXX f (optSol f P θ) θ ξ * D) P :=
    (mulRightCLM D).integrable_comp (integrable_paramHessianXX (P := P) hObj (optSol f P θ) hθ)
  have hInt2 := integrable_paramHessianXTheta (P := P) hObj (optSol f P θ) hθ
  refine ⟨(frobInnerRightCLM W).integrable_comp hInt1,
    (frobInnerRightCLM W).integrable_comp hInt2, ?_,
    (frobInnerRightCLM W).integral_comp_comm hInt2⟩
  refine ((frobInnerRightCLM W).integral_comp_comm hInt1).trans ?_
  change ⟪∫ ξ, paramHessianXX f (optSol f P θ) θ ξ * D ∂P, W⟫_ℝ = _
  rw [← expectedHessianXX_mul hObj (optSol f P θ) hθ D]

/-- Bochner integrability of `ξ ↦ optDerSampleObj f P θ D ξ` under `P` for `θ ∈ Θ`. -/
theorem integrable_optDerSampleObj (hObj : IsParametricSgdObj Θ f M L μ)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (D : Matrix (Fin d) (Fin m) ℝ) :
    Integrable (fun ξ ↦ optDerSampleObj f P θ D ξ) P := by
  obtain ⟨h1, h2, _, _⟩ := frobInner_hessian_comm (P := P) hObj hθ D D
  exact ((h1.const_mul (1 / 2 : ℝ)).add h2).congr
    (Filter.Eventually.of_forall fun ξ ↦ (optDerSampleObj_eq_linear_comb θ D ξ).symm)

private lemma optDerObj_eq_inner (hObj : IsParametricSgdObj Θ f M L μ)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (D : Matrix (Fin d) (Fin m) ℝ) :
    optDerObj f P θ D =
      ⟪(1 / 2 : ℝ) • (expectedHessianXX f P (optSol f P θ) θ * D) +
        expectedHessianXTheta f P (optSol f P θ) θ, D⟫_ℝ := by
  obtain ⟨hφ1, hφ2, hc1, hc2⟩ := frobInner_hessian_comm (P := P) hObj hθ D D
  rw [optDerObj_apply, integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦
    optDerSampleObj_eq_linear_comb θ D ξ), integral_add (hφ1.const_mul (1 / 2 : ℝ)) hφ2,
    integral_const_mul, hc1, hc2, inner_add_left, Matrix.frobenius_inner_smul_left,
    RCLike.conj_to_real]

private lemma integrable_optDerGrad (hObj : IsParametricSgdObj Θ f M L μ)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (D : Matrix (Fin d) (Fin m) ℝ) :
    Integrable (fun s ↦ gradient (fun E ↦ optDerSampleObj f P θ E s) D) P := by
  have hH := hObj.measurable_paramHessianXX (optSol f P θ) hθ
  have hB := hObj.measurable_paramHessianXTheta (optSol f P θ) hθ
  have hMeas : Measurable (fun s ↦ paramHessianXX f (optSol f P θ) θ s * D +
      paramHessianXTheta f (optSol f P θ) θ s) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
      rw [show (fun s ↦ (paramHessianXX f (optSol f P θ) θ s * D +
          paramHessianXTheta f (optSol f P θ) θ s) i j) =
          fun s ↦ (∑ k : Fin d, paramHessianXX f (optSol f P θ) θ s i k * D k j) +
            paramHessianXTheta f (optSol f P θ) θ s i j by ext s; simp [Matrix.mul_apply]]
      exact (Finset.measurable_sum _ fun k _ ↦ hH.eval_matrix.mul measurable_const).add
        hB.eval_matrix
  refine (MemLp.of_bound ((aestronglyMeasurable_of_measurable_matrix (P := P) hMeas).congr
      (Filter.Eventually.of_forall fun s ↦ (gradient_optDerSampleObj hObj hθ D s).symm))
    (Real.sqrt d * L * ‖D‖ + Real.sqrt m * L)
    (Filter.Eventually.of_forall fun s ↦ ?_)).integrable one_le_two
  rw [gradient_optDerSampleObj hObj hθ D s]
  exact (norm_add_le _ _).trans ((add_le_add (Matrix.frobenius_norm_mul _ _) le_rfl).trans
    (add_le_add (mul_le_mul_of_nonneg_right
      (hObj.frobenius_paramHessianXX_le (optSol f P θ) hθ s) (norm_nonneg D))
      (hObj.frobenius_paramHessianXTheta_le (optSol f P θ) hθ s)))

private lemma integral_inner_optDerGrad_ge (hObj : IsParametricSgdObj Θ f M L μ)
    (hIntG : ∃ x₀, ∃ θ₀ ∈ Θ, Integrable (fun ξ ↦ paramGrad f x₀ θ₀ ξ) P)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (D : Matrix (Fin d) (Fin m) ℝ) :
    μ * ‖D - optSolJacobian f P θ‖ ^ 2 ≤
      ∫ s, ⟪D - optSolJacobian f P θ,
        gradient (fun E ↦ optDerSampleObj f P θ E s) D⟫_ℝ ∂P := by
  let Δ := D - optSolJacobian f P θ
  obtain ⟨hφ1, hφ2, hc1, hc2⟩ := frobInner_hessian_comm (P := P) hObj hθ D Δ
  have hcongr : ∫ s, ⟪Δ, gradient (fun E ↦ optDerSampleObj f P θ E s) D⟫_ℝ ∂P =
      ∫ s, (⟪paramHessianXX f (optSol f P θ) θ s * D, Δ⟫_ℝ +
        ⟪paramHessianXTheta f (optSol f P θ) θ s, Δ⟫_ℝ) ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by
      dsimp only
      rw [gradient_optDerSampleObj (P := P) hObj hθ D s, real_inner_comm, inner_add_left])
  rw [hcongr, integral_add hφ1 hφ2, hc1, hc2, ← inner_add_left]
  have hLin := expectedHessianXX_mul_optSolJacobian_add hObj hIntG hθ
  have hEq : expectedHessianXX f P (optSol f P θ) θ * D +
      expectedHessianXTheta f P (optSol f P θ) θ =
      expectedHessianXX f P (optSol f P θ) θ * Δ := by
    dsimp only [Δ]
    rw [Matrix.mul_sub, eq_sub_iff_add_eq, add_assoc,
      add_comm (expectedHessianXTheta f P (optSol f P θ) θ), hLin, add_zero]
  rw [hEq, real_inner_comm]
  exact frobenius_inner_expectedHessianXX_mul_ge (P := P) hObj (optSol f P θ) hθ Δ

attribute [-instance] Matrix.frobeniusNormedSpace in
private lemma strong_monotone_optDerSampleObj (hObj : IsParametricSgdObj Θ f M L μ)
    (hIntG : ∃ x₀, ∃ θ₀ ∈ Θ, Integrable (fun ξ ↦ paramGrad f x₀ θ₀ ξ) P)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (D : Matrix (Fin d) (Fin m) ℝ) :
    μ * ‖D - optSolJacobian f P θ‖ ^ 2 ≤
      ⟪D - optSolJacobian f P θ,
        ∫ s, gradient (fun E ↦ optDerSampleObj f P θ E s) D ∂P⟫_ℝ :=
  (integral_inner_optDerGrad_ge hObj hIntG hθ D).trans_eq
    ((innerSL ℝ (D - optSolJacobian f P θ)).integral_comp_comm
      (integrable_optDerGrad (P := P) hObj hθ D))

/-- Quadratic growth of `optDerObj` around `optSolJacobian f P θ` in Frobenius norm (`θ ∈ Θ`). -/
theorem optDerObj_optSolJacobian_add_quadratic_le (hObj : IsParametricSgdObj Θ f M L μ)
    (hIntG : ∃ x₀, ∃ θ₀ ∈ Θ, Integrable (fun ξ ↦ paramGrad f x₀ θ₀ ξ) P)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (D : Matrix (Fin d) (Fin m) ℝ) :
    optDerObj f P θ (optSolJacobian f P θ) + (μ / 2) * ‖D - optSolJacobian f P θ‖ ^ 2 ≤
      optDerObj f P θ D := by
  let Hbar := expectedHessianXX f P (optSol f P θ) θ
  let Bbar := expectedHessianXTheta f P (optSol f P θ) θ
  let J := optSolJacobian f P θ
  let Δ := D - J
  have hLin : Hbar * J + Bbar = 0 := expectedHessianXX_mul_optSolJacobian_add hObj hIntG hθ
  have hSymm : ⟪Hbar * Δ, J⟫_ℝ = ⟪Hbar * J, Δ⟫_ℝ :=
    (frobenius_inner_symm_mul (isSymm_expectedHessianXX hObj (optSol f P θ) hθ) Δ J).trans
      (real_inner_comm (Hbar * J) Δ)
  have hIdentity : optDerObj f P θ D = optDerObj f P θ J + (1 / 2 : ℝ) * ⟪Δ, Hbar * Δ⟫_ℝ := by
    rw [optDerObj_eq_inner hObj hθ D, optDerObj_eq_inner hObj hθ J]
    change ⟪(1 / 2 : ℝ) • (Hbar * D) + Bbar, D⟫_ℝ =
      ⟪(1 / 2 : ℝ) • (Hbar * J) + Bbar, J⟫_ℝ + (1 / 2 : ℝ) * ⟪Δ, Hbar * Δ⟫_ℝ
    rw [show D = J + Δ from (add_sub_cancel J D).symm, Matrix.mul_add, smul_add, inner_add_left,
      inner_add_left, inner_add_right, inner_add_right, inner_add_right,
      Matrix.frobenius_inner_smul_left, Matrix.frobenius_inner_smul_left,
      Matrix.frobenius_inner_smul_left, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
      hSymm, real_inner_comm (Hbar * Δ) Δ]
    have hCross : ⟪Hbar * J, Δ⟫_ℝ + ⟪Bbar, Δ⟫_ℝ = 0 := by
      rw [← inner_add_left, hLin, inner_zero_left]
    have hBase : ⟪(1 / 2 : ℝ) • (Hbar * J) + Bbar, J⟫_ℝ =
        (1 / 2 : ℝ) * ⟪Hbar * J, J⟫_ℝ + ⟪Bbar, J⟫_ℝ := by
      rw [inner_add_left, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real]
    linarith
  rw [hIdentity]
  linarith [frobenius_inner_expectedHessianXX_mul_ge (P := P) hObj (optSol f P θ) hθ Δ]

/-- Unique global minimizer characterization of `optSolJacobian f P θ` for `optDerObj`. -/
theorem forall_optDerObj_le_iff (hObj : IsParametricSgdObj Θ f M L μ)
    (hIntG : ∃ x₀, ∃ θ₀ ∈ Θ, Integrable (fun ξ ↦ paramGrad f x₀ θ₀ ξ) P)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) {D : Matrix (Fin d) (Fin m) ℝ} :
    (∀ E, optDerObj f P θ D ≤ optDerObj f P θ E) ↔ D = optSolJacobian f P θ := by
  refine ⟨fun hmin ↦ ?_, fun h E ↦ ?_⟩
  · have hle : (μ / 2) * ‖D - optSolJacobian f P θ‖ ^ 2 ≤ 0 := by
      linarith [hmin (optSolJacobian f P θ),
        optDerObj_optSolJacobian_add_quadratic_le hObj hIntG hθ D]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hle (half_pos hObj.μ_pos)) (sq_nonneg _))))
  · subst h; linarith [optDerObj_optSolJacobian_add_quadratic_le hObj hIntG hθ E,
      mul_nonneg (half_pos hObj.μ_pos).le (sq_nonneg ‖E - optSolJacobian f P θ‖)]

end OptDerProblem

/-! ### 3. Parametric Noise Assumption and `IsInexactSgdObjective` Bridges -/

/-- Standing i.i.d. sample noise, optimal-point first- and second-order variance bounds, and
reference-point integrability conditions for parametric stochastic gradient descent. -/
def IsParametricSgdNoise {d m : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (μΩ : Measure Ω) (P : Measure Ξ) (ξ : ℕ → Ω → Ξ) (σ : ℝ) : Prop :=
  (∀ k : ℕ, Measurable (ξ k)) ∧
  ProbabilityTheory.iIndepFun ξ μΩ ∧
  (∀ k : ℕ, ProbabilityTheory.HasLaw (ξ k) P μΩ) ∧
  0 ≤ σ ∧
  (∀ θ ∈ Θ, MeasureTheory.MemLp (fun ξ ↦ paramGrad f (optSol f P θ) θ ξ) 2 P ∧
    ∫ ξ, ‖paramGrad f (optSol f P θ) θ ξ‖ ^ 2 ∂P ≤ σ ^ 2) ∧
  (∀ θ ∈ Θ, MeasureTheory.MemLp
      (fun ξ ↦ paramHessianXX f (optSol f P θ) θ ξ * optSolJacobian f P θ +
        paramHessianXTheta f (optSol f P θ) θ ξ) 2 P ∧
    ∫ ξ, ‖paramHessianXX f (optSol f P θ) θ ξ * optSolJacobian f P θ +
      paramHessianXTheta f (optSol f P θ) θ ξ‖ ^ 2 ∂P ≤ σ ^ 2) ∧
  (∃ x₀ : EuclideanSpace ℝ (Fin d), ∃ θ₀ ∈ Θ,
    Integrable (fun ξ ↦ f x₀ θ₀ ξ) P ∧ Integrable (fun ξ ↦ jointGrad f x₀ θ₀ ξ) P)

/-- Defining formula for `IsParametricSgdNoise`. -/
theorem isParametricSgdNoise_def {d m : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (μΩ : Measure Ω) (P : Measure Ξ) (ξ : ℕ → Ω → Ξ) (σ : ℝ) :
    IsParametricSgdNoise Θ f μΩ P ξ σ =
      ((∀ k : ℕ, Measurable (ξ k)) ∧ ProbabilityTheory.iIndepFun ξ μΩ ∧
        (∀ k : ℕ, ProbabilityTheory.HasLaw (ξ k) P μΩ) ∧ 0 ≤ σ ∧
        (∀ θ ∈ Θ, MeasureTheory.MemLp (fun ξ ↦ paramGrad f (optSol f P θ) θ ξ) 2 P ∧
          ∫ ξ, ‖paramGrad f (optSol f P θ) θ ξ‖ ^ 2 ∂P ≤ σ ^ 2) ∧
        (∀ θ ∈ Θ, MeasureTheory.MemLp
            (fun ξ ↦ paramHessianXX f (optSol f P θ) θ ξ * optSolJacobian f P θ +
              paramHessianXTheta f (optSol f P θ) θ ξ) 2 P ∧
          ∫ ξ, ‖paramHessianXX f (optSol f P θ) θ ξ * optSolJacobian f P θ +
            paramHessianXTheta f (optSol f P θ) θ ξ‖ ^ 2 ∂P ≤ σ ^ 2) ∧
        (∃ x₀ : EuclideanSpace ℝ (Fin d), ∃ θ₀ ∈ Θ,
          Integrable (fun ξ ↦ f x₀ θ₀ ξ) P ∧ Integrable (fun ξ ↦ jointGrad f x₀ θ₀ ξ) P)) := by
  rfl

/-- Logical characterization of `IsParametricSgdNoise`. -/
@[grind =]
theorem isParametricSgdNoise_iff {d m : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
    {μΩ : Measure Ω} {P : Measure Ξ} {ξ : ℕ → Ω → Ξ} {σ : ℝ} :
    IsParametricSgdNoise Θ f μΩ P ξ σ ↔
      (∀ k : ℕ, Measurable (ξ k)) ∧ ProbabilityTheory.iIndepFun ξ μΩ ∧
        (∀ k : ℕ, ProbabilityTheory.HasLaw (ξ k) P μΩ) ∧ 0 ≤ σ ∧
        (∀ θ ∈ Θ, MeasureTheory.MemLp (fun ξ ↦ paramGrad f (optSol f P θ) θ ξ) 2 P ∧
          ∫ ξ, ‖paramGrad f (optSol f P θ) θ ξ‖ ^ 2 ∂P ≤ σ ^ 2) ∧
        (∀ θ ∈ Θ, MeasureTheory.MemLp
            (fun ξ ↦ paramHessianXX f (optSol f P θ) θ ξ * optSolJacobian f P θ +
              paramHessianXTheta f (optSol f P θ) θ ξ) 2 P ∧
          ∫ ξ, ‖paramHessianXX f (optSol f P θ) θ ξ * optSolJacobian f P θ +
            paramHessianXTheta f (optSol f P θ) θ ξ‖ ^ 2 ∂P ≤ σ ^ 2) ∧
        (∃ x₀ : EuclideanSpace ℝ (Fin d), ∃ θ₀ ∈ Θ,
          Integrable (fun ξ ↦ f x₀ θ₀ ξ) P ∧ Integrable (fun ξ ↦ jointGrad f x₀ θ₀ ξ) P) := by
  rfl

namespace IsParametricSgdNoise

variable {d m : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
  {Θ : Set (EuclideanSpace ℝ (Fin m))}
  {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
  {μΩ : Measure Ω} {P : Measure Ξ} {ξ : ℕ → Ω → Ξ} {σ : ℝ}

/-- Measurability of each sample variable `ξ k`. -/
theorem measurable_sample (h : IsParametricSgdNoise Θ f μΩ P ξ σ) (k : ℕ) :
    Measurable (ξ k) := h.1 k

/-- Mutual independence of the sample sequence `ξ`. -/
theorem iIndepFun (h : IsParametricSgdNoise Θ f μΩ P ξ σ) :
    ProbabilityTheory.iIndepFun ξ μΩ := h.2.1

/-- Identical distribution `HasLaw (ξ k) P μΩ` of each sample variable `ξ k`. -/
theorem hasLaw (h : IsParametricSgdNoise Θ f μΩ P ξ σ) (k : ℕ) :
    ProbabilityTheory.HasLaw (ξ k) P μΩ := h.2.2.1 k

/-- Nonnegativity of the variance parameter `σ`. -/
theorem σ_nonneg (h : IsParametricSgdNoise Θ f μΩ P ξ σ) : 0 ≤ σ := h.2.2.2.1

/-- Square-integrability of `paramGrad` at `(optSol f P θ, θ)` for `θ ∈ Θ`. -/
theorem memLp_paramGrad_optSol (h : IsParametricSgdNoise Θ f μΩ P ξ σ)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    MemLp (fun s ↦ paramGrad f (optSol f P θ) θ s) 2 P := (h.2.2.2.2.1 θ hθ).1

/-- Second-moment bound `∫ ‖∇_x f(x⋆(θ), θ; ξ)‖² dP ≤ σ²` for `θ ∈ Θ`. -/
theorem variance_paramGrad_optSol (h : IsParametricSgdNoise Θ f μΩ P ξ σ)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    ∫ s, ‖paramGrad f (optSol f P θ) θ s‖ ^ 2 ∂P ≤ σ ^ 2 := (h.2.2.2.2.1 θ hθ).2

/-- Square-integrability of the Jacobian stochastic gradient at `optSolJacobian f P θ` (`θ ∈ Θ`). -/
theorem memLp_optDerGrad_optSol (h : IsParametricSgdNoise Θ f μΩ P ξ σ)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    MemLp (fun s ↦ paramHessianXX f (optSol f P θ) θ s * optSolJacobian f P θ +
      paramHessianXTheta f (optSol f P θ) θ s) 2 P := (h.2.2.2.2.2.1 θ hθ).1

/-- Second-moment bound `∫ ‖∇²_{xx} f(x⋆(θ), θ; ξ) ∂x⋆(θ) + ∇²_{xθ} f(x⋆(θ), θ; ξ)‖²_F dP ≤ σ²`. -/
theorem variance_optDerGrad_optSol (h : IsParametricSgdNoise Θ f μΩ P ξ σ)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    ∫ s, ‖paramHessianXX f (optSol f P θ) θ s * optSolJacobian f P θ +
      paramHessianXTheta f (optSol f P θ) θ s‖ ^ 2 ∂P ≤ σ ^ 2 := (h.2.2.2.2.2.1 θ hθ).2

/-- Existence of a reference point `(x₀, θ₀)` (`θ₀ ∈ Θ`) with integrable `f` and `jointGrad`. -/
theorem exists_integrable (h : IsParametricSgdNoise Θ f μΩ P ξ σ) :
    ∃ x₀ : EuclideanSpace ℝ (Fin d), ∃ θ₀ ∈ Θ,
      Integrable (fun s ↦ f x₀ θ₀ s) P ∧ Integrable (fun s ↦ jointGrad f x₀ θ₀ s) P :=
  h.2.2.2.2.2.2

/-- Existence of a reference point `(x₀, θ₀)` (`θ₀ ∈ Θ`) with integrable `paramGrad`. -/
theorem exists_integrable_paramGrad {M L μ : ℝ} (h : IsParametricSgdNoise Θ f μΩ P ξ σ)
    (hObj : IsParametricSgdObj Θ f M L μ) :
    ∃ x₀ : EuclideanSpace ℝ (Fin d), ∃ θ₀ ∈ Θ, Integrable (fun s ↦ paramGrad f x₀ θ₀ s) P := by
  obtain ⟨x₀, θ₀, hθ₀, _, hJG⟩ := h.exists_integrable
  exact ⟨x₀, θ₀, hθ₀, integrable_paramGrad_of_jointGrad hObj hθ₀ hJG⟩

end IsParametricSgdNoise

/-- For every `θ ∈ Θ`, the parametric state objective `(x, ξ) ↦ f x θ ξ` satisfies
`IsInexactSgdObjective` around `optSol f P θ` with parameters `(L, μ, σ)`. -/
theorem isInexactSgdObjective_opt {d m : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
    {M L μ σ : ℝ} {μΩ : Measure Ω} {P : Measure Ξ} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Ξ}
    (hObj : IsParametricSgdObj Θ f M L μ) (hNoise : IsParametricSgdNoise Θ f μΩ P ξ σ)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    IsInexactSgdObjective P (fun x s ↦ f x θ s) (optSol f P θ) L μ σ := by
  have hIntG := hNoise.exists_integrable_paramGrad hObj
  rw [isInexactSgdObjective_iff]
  simp_rw [← paramGrad_def]
  refine ⟨hObj.L_nonneg, hObj.μ_pos, hNoise.σ_nonneg,
    fun s ↦ (hObj.contDiff_x hθ s).of_le (by norm_num),
    fun x y s ↦ (hObj.hasLipschitzGrad hθ s).lipschitz x y,
    fun x ↦ hObj.measurable x hθ, fun x ↦ ?_,
    hNoise.memLp_paramGrad_optSol hθ, hNoise.variance_paramGrad_optSol hθ⟩
  have hmono := strong_monotone_expectedParamGrad hObj hIntG x (optSol f P θ) hθ
  rwa [expectedParamGrad_optSol hObj hIntG hθ, sub_zero] at hmono

/-- For every `θ ∈ Θ`, the quadratic Jacobian minimization objective `optDerSampleObj f P θ`
satisfies `IsInexactSgdObjective` on `Matrix (Fin d) (Fin m) ℝ` (in Frobenius inner product) around
`optSolJacobian f P θ` with the same parameters `(L, μ, σ)`. -/
theorem isInexactSgdObjective_optDer {d m : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
    {M L μ σ : ℝ} {μΩ : Measure Ω} {P : Measure Ξ} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Ξ}
    (hObj : IsParametricSgdObj Θ f M L μ) (hNoise : IsParametricSgdNoise Θ f μΩ P ξ σ)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    IsInexactSgdObjective P (optDerSampleObj f P θ) (optSolJacobian f P θ) L μ σ := by
  have hIntG := hNoise.exists_integrable_paramGrad hObj
  refine isInexactSgdObjective_iff.2 ⟨hObj.L_nonneg, hObj.μ_pos, hNoise.σ_nonneg,
    fun s ↦ contDiff_optDerSampleObj_of_mem hObj hθ s,
    fun D₁ D₂ s ↦ ?_, fun D ↦ ?_, fun D ↦ strong_monotone_optDerSampleObj hObj hIntG hθ D,
    (hNoise.memLp_optDerGrad_optSol hθ).ae_eq (Filter.Eventually.of_forall fun s ↦
      (gradient_optDerSampleObj hObj hθ (optSolJacobian f P θ) s).symm), ?_⟩
  · rw [gradient_optDerSampleObj hObj hθ D₁ s, gradient_optDerSampleObj hObj hθ D₂ s,
      add_sub_add_right_eq_sub, ← Matrix.mul_sub]
    exact (frobenius_norm_mul_le_toEuclideanCLM _ _).trans
      (mul_le_mul_of_nonneg_right (hObj.norm_toEuclideanCLM_paramHessianXX_le _ hθ s)
        (norm_nonneg _))
  · have hH := hObj.measurable_paramHessianXX (optSol f P θ) hθ
    have hB := hObj.measurable_paramHessianXTheta (optSol f P θ) hθ
    rw [show optDerSampleObj f P θ D = fun s ↦ ∑ i : Fin d, ∑ j : Fin m,
        ((1 / 2 : ℝ) * ∑ k : Fin d, paramHessianXX f (optSol f P θ) θ s i k * D k j +
          paramHessianXTheta f (optSol f P θ) θ s i j) * D i j by
      ext s; rw [optDerSampleObj_apply, Matrix.frobenius_real_inner_eq_sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp [Matrix.mul_apply]]
    exact Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦
      ((measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦
        hH.eval_matrix.mul measurable_const)).add hB.eval_matrix).mul measurable_const
  · rw [show (fun s ↦ ‖gradient (fun E ↦ optDerSampleObj f P θ E s) (optSolJacobian f P θ)‖ ^ 2) =
      fun s ↦ ‖paramHessianXX f (optSol f P θ) θ s * optSolJacobian f P θ +
        paramHessianXTheta f (optSol f P θ) θ s‖ ^ 2 by
      ext s; rw [gradient_optDerSampleObj hObj hθ]]
    exact hNoise.variance_optDerGrad_optSol hθ

end Papers.arxiv_2405_15894
