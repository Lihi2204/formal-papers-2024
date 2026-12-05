module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franck Iutzeler, Edouard Pauwels, Samuel
   Vaiter, "Derivatives of Stochastic Gradient Descent in parametric optimization",
   arXiv:2405.15894, https://arxiv.org/abs/2405.15894. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15894.Setup

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Parametric SGD Iterates, Chain-Rule Derivative Recursion, and Uniform Derivative Bounds

Formalization of the parametric stochastic gradient descent recursion (`eq:SGD`), differentiability
of the SGD iterates with respect to the parameter `θ`, the chain-rule Jacobian recursion
(`eq:derRecrusion`), its perturbed center decomposition (`eq:derRecrusion2`), quadratic exactness,
finite-horizon growth bounds, and uniform almost-sure boundedness of `∂_θ x_k(θ)` under
Assumption 1 and `η_k ≤ μ / L^2` (Lemma 2.1, `lem:derivativeBounded`) from Franck Iutzeler,
Edouard Pauwels, and Samuel Vaiter, *Derivatives of Stochastic Gradient Descent in parametric
optimization* (`arXiv:2405.15894`), proved in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2405_15894.sgdIter`, `Papers.arxiv_2405_15894.sgdIterJacobian`:
  parametric SGD iterate sequence `x_k(θ)(ω)` and its parameter Jacobian `∂_θ x_k(θ)(ω)`.
* `Papers.arxiv_2405_15894.differentiableAt_sgdIter`,
  `Papers.arxiv_2405_15894.differentiableOn_sgdIter`: differentiability of `θ' ↦ x_k(θ')(ω)` on
  the open parameter set `Θ`.
* `Papers.arxiv_2405_15894.sgdIterJacobian_succ`,
  `Papers.arxiv_2405_15894.sgdIterJacobian_succ_perturbed`: exact chain-rule Jacobian recursion
  and perturbed decomposition centered at `xStar`.
* `Papers.arxiv_2405_15894.quadraticParamObj`,
  `Papers.arxiv_2405_15894.sgdIterJacobian_succ_quadraticParamObj`: quadratic parametric sample
  objective and exact Jacobian SGD identity.
* `Papers.arxiv_2405_15894.augIterMatrix`, `Papers.arxiv_2405_15894.norm_sgdIterJacobian_le`,
  `Papers.arxiv_2405_15894.ae_norm_sgdIterJacobian_le`,
  `Papers.arxiv_2405_15894.norm_sgdIterJacobian_le_prod`: stacked `(d + m) × m` block matrix,
  finite-horizon deterministic product bound, and uniform pointwise / almost-sure Frobenius-norm
  bounds for `η_k ≤ μ / L^2`.

## Source correspondence

* `Parts/setup.tex`:
  * Section 2, Eq. `\label{eq:SGD}`: `sgdIter`.
  * Eq. `\label{eq:derRecrusion}`: `sgdIterJacobian`, `differentiableOn_sgdIter`,
    `sgdIterJacobian_succ`.
  * Quadratic intuition (`Parts/setup.tex`, lines 42–49): `quadraticParamObj`,
    `paramGrad_quadraticParamObj`, `paramHessianXX_quadraticParamObj`,
    `paramHessianXTheta_quadraticParamObj`, `sgdIterJacobian_succ_quadraticParamObj`.
  * Eq. `\label{eq:derRecrusion2}`: `sgdIterJacobian_succ_perturbed`.
  * Lemma 2.1: `norm_sgdIterJacobian_le`,
    `ae_norm_sgdIterJacobian_le`, `norm_sgdIterJacobian_le_prod`.
* `Parts/appendices.tex`:
  * Section B, Subsection B.1, Eqs. `\label{eq:normDerDecrease}` and
    `\label{eq:normDerDecrease2}`: `augIterMatrix`, `norm_sgdIterJacobian_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2405_15894

/-! ### 1. Parametric SGD Recursion and Chain Rule -/

/-- Parametric stochastic gradient descent iterate sequence `x_k(θ)(ω)`. -/
def sgdIter {d m : ℕ} {Ξ Ω : Type*}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) :
    ℕ → EuclideanSpace ℝ (Fin m) → Ω → EuclideanSpace ℝ (Fin d)
  | 0, θ, _ω => x₀ θ
  | k + 1, θ, ω =>
      sgdIter f x₀ η ξ k θ ω - η k • paramGrad f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω)

@[simp, grind =]
theorem sgdIter_zero {d m : ℕ} {Ξ Ω : Type*}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (θ : EuclideanSpace ℝ (Fin m)) (ω : Ω) :
    sgdIter f x₀ η ξ 0 θ ω = x₀ θ :=
  rfl

@[simp, grind =]
theorem sgdIter_succ {d m : ℕ} {Ξ Ω : Type*}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (θ : EuclideanSpace ℝ (Fin m)) (ω : Ω) :
    sgdIter f x₀ η ξ (k + 1) θ ω =
      sgdIter f x₀ η ξ k θ ω - η k • paramGrad f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω) :=
  rfl

/-- Parameter Jacobian matrix `∂_θ x_k(θ)(ω) ∈ ℝ^{d × m}` of the `k`-th SGD iterate. -/
def sgdIterJacobian {d m : ℕ} {Ξ Ω : Type*}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (k : ℕ) (θ : EuclideanSpace ℝ (Fin m)) (ω : Ω) : Matrix (Fin d) (Fin m) ℝ :=
  jacobianMatrix (fun θ' ↦ sgdIter f x₀ η ξ k θ' ω) θ

theorem sgdIterJacobian_def {d m : ℕ} {Ξ Ω : Type*}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (k : ℕ) (θ : EuclideanSpace ℝ (Fin m)) (ω : Ω) :
    sgdIterJacobian f x₀ η ξ k θ ω = jacobianMatrix (fun θ' ↦ sgdIter f x₀ η ξ k θ' ω) θ :=
  rfl

@[simp, grind =]
theorem sgdIterJacobian_zero {d m : ℕ} {Ξ Ω : Type*}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (θ : EuclideanSpace ℝ (Fin m)) (ω : Ω) :
    sgdIterJacobian f x₀ η ξ 0 θ ω = jacobianMatrix x₀ θ :=
  rfl

private lemma hasFDerivAt_toLp_graph {d m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {φ' : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {θ : EuclideanSpace ℝ (Fin m)} (hφ : HasFDerivAt φ φ' θ) :
    HasFDerivAt (fun θ' ↦ WithLp.toLp 2 (φ θ', θ'))
      ((WithLp.prodContinuousLinearEquiv 2 ℝ
          (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))).symm.toContinuousLinearMap.comp
        (φ'.prod (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))))) θ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.hasFDerivAt.comp θ
    (hφ.prodMk (hasFDerivAt_id θ))

theorem differentiableAt_sgdIter {d m : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
    {M L μ : ℝ} (hObj : IsParametricSgdObj Θ f M L μ)
    {x₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    (hx₀ : DifferentiableOn ℝ x₀ Θ)
    (η : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (k : ℕ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (ω : Ω) :
    DifferentiableAt ℝ (fun θ' ↦ sgdIter f x₀ η ξ k θ' ω) θ := by
  induction k with
  | zero => exact hx₀.differentiableAt (hObj.isOpen.mem_nhds hθ)
  | succ k ih =>
    have hgraph := hasFDerivAt_toLp_graph ih.hasFDerivAt
    have hstep := (hasFDerivAt_paramGrad_joint hObj.isOpen (hObj.contDiffOn (ξ (k + 1) ω))
      (sgdIter f x₀ η ξ k θ ω) hθ).comp θ hgraph
    exact (ih.hasFDerivAt.sub (hstep.const_smul (η k))).differentiableAt

theorem differentiableOn_sgdIter {d m : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
    {M L μ : ℝ} (hObj : IsParametricSgdObj Θ f M L μ)
    {x₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    (hx₀ : DifferentiableOn ℝ x₀ Θ)
    (η : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    DifferentiableOn ℝ (fun θ' ↦ sgdIter f x₀ η ξ k θ' ω) Θ :=
  fun _ hθ ↦ (differentiableAt_sgdIter hObj hx₀ η ξ k hθ ω).differentiableWithinAt

/-- Chain-rule recursion for `sgdIterJacobian`:
`∂_θ x_{k+1}(θ) = ∂_θ x_k(θ) - η_k • (∇²_{xx} f(x_k(θ), θ; ξ_{k+1}) * ∂_θ x_k(θ))
  - η_k • ∇²_{xθ} f(x_k(θ), θ; ξ_{k+1})`. -/
theorem sgdIterJacobian_succ {d m : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
    {M L μ : ℝ} (hObj : IsParametricSgdObj Θ f M L μ)
    {x₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    (hx₀ : DifferentiableOn ℝ x₀ Θ)
    (η : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (k : ℕ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (ω : Ω) :
    sgdIterJacobian f x₀ η ξ (k + 1) θ ω =
      sgdIterJacobian f x₀ η ξ k θ ω -
        η k • (paramHessianXX f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω) *
          sgdIterJacobian f x₀ η ξ k θ ω) -
        η k • paramHessianXTheta f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω) := by
  have hk_diff : DifferentiableAt ℝ (fun θ' ↦ sgdIter f x₀ η ξ k θ' ω) θ :=
    differentiableAt_sgdIter hObj hx₀ η ξ k hθ ω
  have hk_fd : HasFDerivAt (fun θ' ↦ sgdIter f x₀ η ξ k θ' ω)
      (euclideanCLM (sgdIterJacobian f x₀ η ξ k θ ω)) θ := by
    rw [sgdIterJacobian_def, euclideanCLM_jacobianMatrix]
    exact hk_diff.hasFDerivAt
  have hstep := (hasFDerivAt_paramGrad_joint hObj.isOpen (hObj.contDiffOn (ξ (k + 1) ω))
    (sgdIter f x₀ η ξ k θ ω) hθ).comp θ (hasFDerivAt_toLp_graph hk_fd)
  have hfull := hk_fd.sub (hstep.const_smul (η k))
  apply euclideanCLM_injective
  rw [sgdIterJacobian_def, euclideanCLM_jacobianMatrix]
  change fderiv ℝ
      ((fun θ' ↦ sgdIter f x₀ η ξ k θ' ω) -
        η k • ((fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
            paramGrad f z.ofLp.1 z.ofLp.2 (ξ (k + 1) ω)) ∘
          fun θ' ↦ WithLp.toLp 2 (sgdIter f x₀ η ξ k θ' ω, θ'))) θ = _
  rw [hfull.fderiv]
  ext v i
  simp only [euclideanCLM_sub, euclideanCLM_smul, euclideanCLM_mul,
    euclideanCLM_eq_toEuclideanCLM, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, add_apply]
  change (euclideanCLM (sgdIterJacobian f x₀ η ξ k θ ω) v -
      η k • (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (paramHessianXX f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω))
          (euclideanCLM (sgdIterJacobian f x₀ η ξ k θ ω) v) +
        euclideanCLM (paramHessianXTheta f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω)) v)).ofLp i = _
  rw [smul_add, sub_add_eq_sub_sub]

/-- Perturbed inexact-SGD decomposition of `sgdIterJacobian_succ` centered at `xStar ∈ ℝ^d`. -/
theorem sgdIterJacobian_succ_perturbed {d m : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
    {M L μ : ℝ} (hObj : IsParametricSgdObj Θ f M L μ)
    {x₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    (hx₀ : DifferentiableOn ℝ x₀ Θ)
    (η : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (xStar : EuclideanSpace ℝ (Fin d))
    (k : ℕ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (ω : Ω) :
    sgdIterJacobian f x₀ η ξ (k + 1) θ ω =
      sgdIterJacobian f x₀ η ξ k θ ω -
        η k • (paramHessianXX f xStar θ (ξ (k + 1) ω) * sgdIterJacobian f x₀ η ξ k θ ω) -
        η k • paramHessianXTheta f xStar θ (ξ (k + 1) ω) +
        η k • ((paramHessianXX f xStar θ (ξ (k + 1) ω) -
            paramHessianXX f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω)) *
          sgdIterJacobian f x₀ η ξ k θ ω) +
        η k • (paramHessianXTheta f xStar θ (ξ (k + 1) ω) -
          paramHessianXTheta f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω)) := by
  rw [sgdIterJacobian_succ hObj hx₀ η ξ k hθ ω, Matrix.sub_mul, smul_sub, smul_sub]
  abel

/-! ### 2. Quadratic Parametric Objective Intuition -/

/-- Parametric quadratic sample objective `f(x, θ; ξ) = (1/2) ⟪x, Q(ξ) x⟫ + ⟪x, B(ξ) θ⟫`. -/
def quadraticParamObj {d m : ℕ} {Ξ : Type*}
    (Q : Ξ → Matrix (Fin d) (Fin d) ℝ) (B : Ξ → Matrix (Fin d) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin m)) (ξ : Ξ) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (Q ξ) x⟫_ℝ +
    ⟪x, euclideanCLM (B ξ) θ⟫_ℝ

theorem quadraticParamObj_def {d m : ℕ} {Ξ : Type*}
    (Q : Ξ → Matrix (Fin d) (Fin d) ℝ) (B : Ξ → Matrix (Fin d) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin m)) (ξ : Ξ) :
    quadraticParamObj Q B x θ ξ =
      (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (Q ξ) x⟫_ℝ +
        ⟪x, euclideanCLM (B ξ) θ⟫_ℝ :=
  rfl

private lemma hasGradientAt_quadraticParamObj {d m : ℕ} {Ξ : Type*}
    {Q : Ξ → Matrix (Fin d) (Fin d) ℝ} (B : Ξ → Matrix (Fin d) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin m)) {ξ : Ξ}
    (hQ : (Q ξ).IsSymm) :
    HasGradientAt (fun y ↦ quadraticParamObj Q B y θ ξ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Q ξ) x + euclideanCLM (B ξ) θ) x := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (Q ξ)
  let b := euclideanCLM (B ξ) θ
  have hTsymm : ∀ u v : EuclideanSpace ℝ (Fin d), ⟪u, T v⟫_ℝ = ⟪T u, v⟫_ℝ := by
    intro u v
    dsimp only [T]
    rw [Matrix.inner_toEuclideanCLM, real_inner_comm v, Matrix.inner_toEuclideanCLM,
      Matrix.dotProduct_mulVec]
    have hmul : u.ofLp ᵥ* Q ξ = (Q ξ)ᵀ *ᵥ u.ofLp := (Matrix.mulVec_transpose (Q ξ) u.ofLp).symm
    rw [hmul, hQ.eq, dotProduct_comm]
  have hquad : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, T y⟫_ℝ)
      (toDual ℝ _ ((2 : ℝ) • T x)) x := by
    have hinner := (hasFDerivAt_id x).inner ℝ T.hasFDerivAt
    refine hinner.congr_fderiv ?_
    ext h
    change ⟪x, T h⟫_ℝ + ⟪h, T x⟫_ℝ = ⟪(2 : ℝ) • T x, h⟫_ℝ
    rw [hTsymm x h, real_inner_comm (T x) h, real_inner_smul_left]
    ring
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, b⟫_ℝ)
      (toDual ℝ _ b) x := by
    have hinner := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_const b x)
    refine hinner.congr_fderiv ?_
    ext h
    change ⟪x, (0 : EuclideanSpace ℝ (Fin d))⟫_ℝ + ⟪h, b⟫_ℝ = ⟪b, h⟫_ℝ
    rw [inner_zero_right, zero_add, real_inner_comm]
  have hsum := (hquad.const_mul (1 / 2 : ℝ)).add hlin
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hsum.congr_fderiv ?_
  ext h
  simp only [add_apply, smul_apply, toDual_apply_apply, inner_add_left, real_inner_smul_left,
    smul_eq_mul]
  ring

theorem paramGrad_quadraticParamObj {d m : ℕ} {Ξ : Type*}
    {Q : Ξ → Matrix (Fin d) (Fin d) ℝ} (B : Ξ → Matrix (Fin d) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin m)) {ξ : Ξ}
    (hQ : (Q ξ).IsSymm) :
    paramGrad (quadraticParamObj Q B) x θ ξ =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Q ξ) x + euclideanCLM (B ξ) θ :=
  (hasGradientAt_quadraticParamObj B x θ hQ).gradient

theorem paramHessianXX_quadraticParamObj {d m : ℕ} {Ξ : Type*}
    {Q : Ξ → Matrix (Fin d) (Fin d) ℝ} (B : Ξ → Matrix (Fin d) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin m)) {ξ : Ξ}
    (hQ : (Q ξ).IsSymm) :
    paramHessianXX (quadraticParamObj Q B) x θ ξ = Q ξ := by
  apply euclideanCLM_injective
  rw [paramHessianXX_def, euclideanCLM_jacobianMatrix, euclideanCLM_eq_toEuclideanCLM]
  have heq : (fun y ↦ paramGrad (quadraticParamObj Q B) y θ ξ) =
      fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Q ξ) y + euclideanCLM (B ξ) θ :=
    funext fun y ↦ paramGrad_quadraticParamObj B y θ hQ
  rw [heq]
  exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Q ξ)).hasFDerivAt.add_const
    (euclideanCLM (B ξ) θ)).fderiv

theorem paramHessianXTheta_quadraticParamObj {d m : ℕ} {Ξ : Type*}
    {Q : Ξ → Matrix (Fin d) (Fin d) ℝ} (B : Ξ → Matrix (Fin d) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin m)) {ξ : Ξ}
    (hQ : (Q ξ).IsSymm) :
    paramHessianXTheta (quadraticParamObj Q B) x θ ξ = B ξ := by
  apply euclideanCLM_injective
  rw [paramHessianXTheta_def, euclideanCLM_jacobianMatrix]
  have heq : (fun θ' ↦ paramGrad (quadraticParamObj Q B) x θ' ξ) =
      fun θ' ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Q ξ) x + euclideanCLM (B ξ) θ' :=
    funext fun θ' ↦ paramGrad_quadraticParamObj B x θ' hQ
  rw [heq]
  exact ((euclideanCLM (B ξ)).hasFDerivAt.const_add
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (Q ξ) x)).fderiv

/-- Exact SGD recursion for the Jacobian of `quadraticParamObj Q B`. -/
theorem sgdIterJacobian_succ_quadraticParamObj {d m : ℕ} {Ξ Ω : Type*}
    {Q : Ξ → Matrix (Fin d) (Fin d) ℝ} (B : Ξ → Matrix (Fin d) (Fin m) ℝ)
    (hQ : ∀ s : Ξ, (Q s).IsSymm)
    {x₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {θ : EuclideanSpace ℝ (Fin m)} (hx₀ : DifferentiableAt ℝ x₀ θ)
    (η : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    sgdIterJacobian (quadraticParamObj Q B) x₀ η ξ (k + 1) θ ω =
      sgdIterJacobian (quadraticParamObj Q B) x₀ η ξ k θ ω -
        η k • (Q (ξ (k + 1) ω) * sgdIterJacobian (quadraticParamObj Q B) x₀ η ξ k θ ω +
          B (ξ (k + 1) ω)) := by
  have hdiff_all : ∀ n : ℕ, DifferentiableAt ℝ
      (fun θ' ↦ sgdIter (quadraticParamObj Q B) x₀ η ξ n θ' ω) θ := by
    intro n
    induction n with
    | zero => exact hx₀
    | succ n ih =>
      have heq : (fun θ' ↦ sgdIter (quadraticParamObj Q B) x₀ η ξ (n + 1) θ' ω) =
          fun θ' ↦ sgdIter (quadraticParamObj Q B) x₀ η ξ n θ' ω -
            η n • (Matrix.toEuclideanCLM (𝕜 := ℝ) (Q (ξ (n + 1) ω))
                (sgdIter (quadraticParamObj Q B) x₀ η ξ n θ' ω) +
              euclideanCLM (B (ξ (n + 1) ω)) θ') := by
        ext θ'
        simp [paramGrad_quadraticParamObj B _ θ' (hQ (ξ (n + 1) ω))]
      rw [heq]
      exact ih.sub ((((Matrix.toEuclideanCLM (𝕜 := ℝ) (Q (ξ (n + 1) ω))).differentiableAt.comp
        θ ih).add (euclideanCLM (B (ξ (n + 1) ω))).differentiableAt).const_smul (η n))
  have hk := hdiff_all k
  have hk_fd : HasFDerivAt (fun θ' ↦ sgdIter (quadraticParamObj Q B) x₀ η ξ k θ' ω)
      (euclideanCLM (sgdIterJacobian (quadraticParamObj Q B) x₀ η ξ k θ ω)) θ := by
    rw [sgdIterJacobian_def, euclideanCLM_jacobianMatrix]
    exact hk.hasFDerivAt
  have heq_succ : (fun θ' ↦ sgdIter (quadraticParamObj Q B) x₀ η ξ (k + 1) θ' ω) =
      fun θ' ↦ sgdIter (quadraticParamObj Q B) x₀ η ξ k θ' ω -
        η k • (Matrix.toEuclideanCLM (𝕜 := ℝ) (Q (ξ (k + 1) ω))
            (sgdIter (quadraticParamObj Q B) x₀ η ξ k θ' ω) +
          euclideanCLM (B (ξ (k + 1) ω)) θ') := by
    ext θ'
    simp [paramGrad_quadraticParamObj B _ θ' (hQ (ξ (k + 1) ω))]
  have hsucc_fd : HasFDerivAt
      (fun θ' ↦ sgdIter (quadraticParamObj Q B) x₀ η ξ (k + 1) θ' ω)
      (euclideanCLM
        (sgdIterJacobian (quadraticParamObj Q B) x₀ η ξ k θ ω -
          η k • (Q (ξ (k + 1) ω) * sgdIterJacobian (quadraticParamObj Q B) x₀ η ξ k θ ω +
            B (ξ (k + 1) ω)))) θ := by
    rw [heq_succ]
    have hcomp := (Matrix.toEuclideanCLM (𝕜 := ℝ) (Q (ξ (k + 1) ω))).hasFDerivAt.comp θ hk_fd
    have hadd := hcomp.add ((euclideanCLM (B (ξ (k + 1) ω))).hasFDerivAt (x := θ))
    refine (hk_fd.sub (hadd.const_smul (η k))).congr_fderiv ?_
    rw [euclideanCLM_sub, euclideanCLM_smul, euclideanCLM_add, euclideanCLM_mul,
      euclideanCLM_eq_toEuclideanCLM]
  apply euclideanCLM_injective
  rw [sgdIterJacobian_def, euclideanCLM_jacobianMatrix, hsucc_fd.fderiv]

/-! ### 3. Uniform Pointwise and Almost-Sure Boundedness of SGD Derivatives -/

/-- Stacked `(d + m) × m` block matrix pairing a `d × m` Jacobian matrix `A` with `I_m`. -/
def augIterMatrix {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) :
    Matrix (Fin d ⊕ Fin m) (Fin m) ℝ :=
  Sum.elim A (1 : Matrix (Fin m) (Fin m) ℝ)

@[simp, grind =]
theorem augIterMatrix_inl {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (i : Fin d) (j : Fin m) :
    augIterMatrix A (Sum.inl i) j = A i j :=
  rfl

@[simp, grind =]
theorem augIterMatrix_inr {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (i j : Fin m) :
    augIterMatrix A (Sum.inr i) j = (1 : Matrix (Fin m) (Fin m) ℝ) i j :=
  rfl

open scoped Matrix.Norms.Frobenius in
/-- Pythagorean Frobenius-norm identity `‖augIterMatrix A‖_F ^ 2 = ‖A‖_F ^ 2 + m`. -/
theorem augIterMatrix_norm_sq {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) :
    ‖augIterMatrix A‖ ^ 2 = ‖A‖ ^ 2 + (m : ℝ) := by
  have hone : ‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ ^ 2 = (m : ℝ) := by
    rw [Matrix.frobenius_norm_one, Fintype.card_fin, Real.sq_sqrt (Nat.cast_nonneg m)]
  rw [frobenius_norm_sq_eq_sum (augIterMatrix A), Fintype.sum_sum_type]
  have hbot : ∑ i : Fin m, ∑ j : Fin m, (augIterMatrix A (Sum.inr i) j) ^ 2 = (m : ℝ) := by
    rw [← hone, frobenius_norm_sq_eq_sum (1 : Matrix (Fin m) (Fin m) ℝ)]
    rfl
  have htop : ∑ i : Fin d, ∑ j : Fin m, (augIterMatrix A (Sum.inl i) j) ^ 2 = ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum A]
    rfl
  rw [htop, hbot]

open scoped Matrix.Norms.Frobenius in
theorem norm_le_augIterMatrix {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) :
    ‖A‖ ≤ ‖augIterMatrix A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [augIterMatrix_norm_sq]
  linarith [Nat.cast_nonneg (α := ℝ) m]

theorem augBlockJacobian_mul_augIterMatrix {d m : ℕ} {Ξ : Type*}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin m)) (ξ : Ξ)
    (A : Matrix (Fin d) (Fin m) ℝ) :
    augBlockJacobian f x θ ξ * augIterMatrix A =
      Sum.elim (paramHessianXX f x θ ξ * A + paramHessianXTheta f x θ ξ) 0 := by
  ext r j
  cases r with
  | inl i =>
    change ∑ s : Fin d ⊕ Fin m, augBlockJacobian f x θ ξ (Sum.inl i) s * augIterMatrix A s j =
      (paramHessianXX f x θ ξ * A + paramHessianXTheta f x θ ξ) i j
    rw [Fintype.sum_sum_type]
    have hsum1 : ∑ s : Fin d, augBlockJacobian f x θ ξ (Sum.inl i) (Sum.inl s) *
        augIterMatrix A (Sum.inl s) j = (paramHessianXX f x θ ξ * A) i j := by
      simp [augBlockJacobian_def, Matrix.mul_apply]
    have hsum2 : ∑ s : Fin m, augBlockJacobian f x θ ξ (Sum.inl i) (Sum.inr s) *
        augIterMatrix A (Sum.inr s) j = paramHessianXTheta f x θ ξ i j := by
      simp [augBlockJacobian_def, Matrix.one_apply]
    rw [hsum1, hsum2, Matrix.add_apply]
  | inr i =>
    change ∑ s : Fin d ⊕ Fin m, augBlockJacobian f x θ ξ (Sum.inr i) s * augIterMatrix A s j = 0
    rw [Fintype.sum_sum_type]
    simp [augBlockJacobian_def]

theorem augIterMatrix_sgdIterJacobian_succ {d m : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
    {M L μ : ℝ} (hObj : IsParametricSgdObj Θ f M L μ)
    {x₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    (hx₀ : DifferentiableOn ℝ x₀ Θ)
    (η : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (k : ℕ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (ω : Ω) :
    augIterMatrix (sgdIterJacobian f x₀ η ξ (k + 1) θ ω) =
      augIterMatrix (sgdIterJacobian f x₀ η ξ k θ ω) -
        η k • (augBlockJacobian f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω) *
          augIterMatrix (sgdIterJacobian f x₀ η ξ k θ ω)) := by
  rw [sgdIterJacobian_succ hObj hx₀ η ξ k hθ ω, augBlockJacobian_mul_augIterMatrix]
  ext r j
  cases r with
  | inl i =>
    change (sgdIterJacobian f x₀ η ξ k θ ω -
        η k • (paramHessianXX f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω) *
          sgdIterJacobian f x₀ η ξ k θ ω) -
        η k • paramHessianXTheta f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω)) i j =
      sgdIterJacobian f x₀ η ξ k θ ω i j -
        η k * (paramHessianXX f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω) *
          sgdIterJacobian f x₀ η ξ k θ ω +
          paramHessianXTheta f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω)) i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  | inr i =>
    change (1 : Matrix (Fin m) (Fin m) ℝ) i j =
      (1 : Matrix (Fin m) (Fin m) ℝ) i j - η k * (0 : ℝ)
    ring

open scoped Matrix.Norms.Frobenius in
/-- Finite-horizon deterministic Frobenius-norm bound on `sgdIterJacobian` valid for any
nonnegative step sizes `∀ i < k, 0 ≤ η i` (without requiring `η i ≤ μ / L ^ 2`). -/
theorem norm_sgdIterJacobian_le_prod {d m : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
    {M L μ : ℝ} (hObj : IsParametricSgdObj Θ f M L μ)
    {x₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    (hx₀ : DifferentiableOn ℝ x₀ Θ)
    (η : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (k : ℕ) (hη : ∀ i < k, 0 ≤ η i) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (ω : Ω) :
    ‖sgdIterJacobian f x₀ η ξ k θ ω‖ ≤
      Real.sqrt (‖jacobianMatrix x₀ θ‖ ^ 2 + m) * ∏ i ∈ Finset.range k, (1 + η i * L) := by
  have haug : ‖augIterMatrix (sgdIterJacobian f x₀ η ξ k θ ω)‖ ≤
      Real.sqrt (‖jacobianMatrix x₀ θ‖ ^ 2 + m) * ∏ i ∈ Finset.range k, (1 + η i * L) := by
    induction k with
    | zero =>
      rw [Finset.prod_range_zero, mul_one, sgdIterJacobian_zero,
        ← Real.sqrt_sq (norm_nonneg (augIterMatrix (jacobianMatrix x₀ θ))),
        augIterMatrix_norm_sq]
    | succ k ih =>
      have hk_nonneg : 0 ≤ η k := hη k (Nat.lt_succ_self k)
      have hih := ih (fun i hi ↦ hη i (Nat.lt_succ_of_lt hi))
      rw [augIterMatrix_sgdIterJacobian_succ hObj hx₀ η ξ k hθ ω, Finset.prod_range_succ,
        ← mul_assoc]
      set Dk := augIterMatrix (sgdIterJacobian f x₀ η ξ k θ ω)
      set Jk := augBlockJacobian f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω)
      have hJD : ‖Jk * Dk‖ ≤ L * ‖Dk‖ :=
        (frobenius_norm_mul_le_toEuclideanCLM Jk Dk).trans
          (mul_le_mul_of_nonneg_right
            (hObj.norm_toEuclideanCLM_augBlockJacobian_le _ hθ _) (norm_nonneg Dk))
      calc
        ‖Dk - η k • (Jk * Dk)‖
            ≤ ‖Dk‖ + ‖η k • (Jk * Dk)‖ := norm_sub_le _ _
        _ = ‖Dk‖ + η k * ‖Jk * Dk‖ := by rw [norm_smul, Real.norm_of_nonneg hk_nonneg]
        _ ≤ ‖Dk‖ + η k * (L * ‖Dk‖) := by gcongr
        _ = ‖Dk‖ * (1 + η k * L) := by ring
        _ ≤ (Real.sqrt (‖jacobianMatrix x₀ θ‖ ^ 2 + m) *
              ∏ i ∈ Finset.range k, (1 + η i * L)) * (1 + η k * L) :=
            mul_le_mul_of_nonneg_right hih (by positivity [hObj.L_nonneg])
  exact (norm_le_augIterMatrix _).trans haug

open scoped Matrix.Norms.Frobenius in
/-- Existential form of `norm_sgdIterJacobian_le_prod`: deterministic uniform bound across sample
paths `ω : Ω` for arbitrary nonnegative step sizes. -/
theorem exists_norm_sgdIterJacobian_le {d m : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
    {M L μ : ℝ} (hObj : IsParametricSgdObj Θ f M L μ)
    {x₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    (hx₀ : DifferentiableOn ℝ x₀ Θ)
    (η : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (k : ℕ) (hη : ∀ i < k, 0 ≤ η i) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ ω : Ω, ‖sgdIterJacobian f x₀ η ξ k θ ω‖ ≤ R := by
  refine ⟨Real.sqrt (‖jacobianMatrix x₀ θ‖ ^ 2 + m) * ∏ i ∈ Finset.range k, (1 + η i * L), ?_,
    fun ω ↦ norm_sgdIterJacobian_le_prod hObj hx₀ η ξ k hη hθ ω⟩
  refine mul_nonneg (Real.sqrt_nonneg _) (Finset.prod_nonneg fun i hi ↦ ?_)
  have hi_nn : 0 ≤ η i := hη i (Finset.mem_range.mp hi)
  positivity [hObj.L_nonneg]

open scoped Matrix.Norms.Frobenius in
/-- Pointwise uniform Frobenius-norm bound on `sgdIterJacobian` for step sizes
`0 ≤ η k ≤ μ / L ^ 2`: for every `k : ℕ` and `ω : Ω`,
`‖sgdIterJacobian f x₀ η ξ k θ ω‖_F ≤ max ‖jacobianMatrix x₀ θ‖_F (2 * √m * (L / μ + 1) ^ 2)`. -/
theorem norm_sgdIterJacobian_le {d m : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
    {M L μ : ℝ} (hObj : IsParametricSgdObj Θ f M L μ)
    {x₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    (hx₀ : DifferentiableOn ℝ x₀ Θ)
    (η : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (hη_nonneg : ∀ k, 0 ≤ η k) (hη_le : ∀ k, η k ≤ μ / L ^ 2)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (k : ℕ) (ω : Ω) :
    ‖sgdIterJacobian f x₀ η ξ k θ ω‖ ≤
      max ‖jacobianMatrix x₀ θ‖ (2 * Real.sqrt m * (L / μ + 1) ^ 2) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero : sgdIterJacobian f x₀ η ξ k θ ω = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero]
    exact (norm_nonneg (jacobianMatrix x₀ θ)).trans (le_max_left _ _)
  · let : Nonempty Ξ := ⟨ξ 0 ω⟩
    have hLpos := hObj.L_pos
    have hμpos := hObj.μ_pos
    have hκ_ge_one : 1 ≤ L / μ := hObj.one_le_condNum hd ⟨θ, hθ⟩
    set κ : ℝ := L / μ
    set δ : ℝ := 2 * Real.sqrt m * (κ + 1)
    have hκ_pos : 0 < κ := div_pos hLpos hμpos
    have hδ_nonneg : 0 ≤ δ := by positivity
    have haug_sq : ‖augIterMatrix (sgdIterJacobian f x₀ η ξ k θ ω)‖ ^ 2 ≤
        max (‖augIterMatrix (jacobianMatrix x₀ θ)‖ ^ 2) ((δ * (κ + 1)) ^ 2) := by
      induction k with
      | zero =>
        rw [sgdIterJacobian_zero]
        exact le_max_left _ _
      | succ k ih =>
        set Ak := sgdIterJacobian f x₀ η ξ k θ ω
        set Dk := augIterMatrix Ak
        set xk := sgdIter f x₀ η ξ k θ ω
        set ξk := ξ (k + 1) ω
        set Jk := augBlockJacobian f xk θ ξk
        have hsucc := augIterMatrix_sgdIterJacobian_succ hObj hx₀ η ξ k hθ ω
        have hJD : ‖Jk * Dk‖ ≤ L * ‖Dk‖ :=
          (frobenius_norm_mul_le_toEuclideanCLM Jk Dk).trans
            (mul_le_mul_of_nonneg_right
              (hObj.norm_toEuclideanCLM_augBlockJacobian_le xk hθ ξk) (norm_nonneg Dk))
        by_cases hbig : δ ≤ ‖Dk‖
        · have hJD_sq : ‖Jk * Dk‖ ^ 2 ≤ L ^ 2 * ‖Dk‖ ^ 2 := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) hJD 2
          have hstep_sq : η k ^ 2 * L ^ 2 ≤ η k * μ := by
            have h1 : η k * L ^ 2 ≤ μ := (le_div_iff₀ (sq_pos_of_pos hLpos)).mp (hη_le k)
            have h2 := mul_le_mul_of_nonneg_left h1 (hη_nonneg k)
            linarith [show η k * (η k * L ^ 2) = η k ^ 2 * L ^ 2 by ring]
          have hdecr : ‖augIterMatrix (sgdIterJacobian f x₀ η ξ (k + 1) θ ω)‖ ^ 2 - ‖Dk‖ ^ 2 ≤
              -2 * η k * ⟪Dk, Jk * Dk⟫_ℝ + η k * μ * ‖Dk‖ ^ 2 := by
            rw [hsucc, norm_sub_sq_real]
            have hinner_s : ⟪Dk, η k • (Jk * Dk)⟫_ℝ = η k * ⟪Dk, Jk * Dk⟫_ℝ :=
              Matrix.frobenius_real_inner_eq_sum_mul _ _ |>.trans (by
                rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                simp only [Matrix.smul_apply, smul_eq_mul]
                ring)
            rw [hinner_s, norm_smul, Real.norm_of_nonneg (hη_nonneg k), mul_pow]
            have hmul1 : η k ^ 2 * ‖Jk * Dk‖ ^ 2 ≤ η k ^ 2 * (L ^ 2 * ‖Dk‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hJD_sq (sq_nonneg _)
            have hmul2 : (η k ^ 2 * L ^ 2) * ‖Dk‖ ^ 2 ≤ (η k * μ) * ‖Dk‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hstep_sq (sq_nonneg _)
            linarith
          have hinner_split : ⟪Dk, Jk * Dk⟫_ℝ =
              ⟪Ak, paramHessianXX f xk θ ξk * Ak⟫_ℝ +
                ⟪Ak, paramHessianXTheta f xk θ ξk⟫_ℝ := by
            have hprod : Jk * Dk =
                Sum.elim (paramHessianXX f xk θ ξk * Ak + paramHessianXTheta f xk θ ξk) 0 :=
              augBlockJacobian_mul_augIterMatrix f xk θ ξk Ak
            rw [Matrix.frobenius_real_inner_eq_sum_mul, Fintype.sum_sum_type]
            have hbot : ∑ i : Fin m, ∑ j : Fin m,
                Dk (Sum.inr i) j * (Jk * Dk) (Sum.inr i) j = 0 := by
              refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
              rw [hprod]
              change Dk (Sum.inr i) j * (0 : Matrix (Fin m) (Fin m) ℝ) i j = 0
              simp
            have htop : ∑ i : Fin d, ∑ j : Fin m,
                Dk (Sum.inl i) j * (Jk * Dk) (Sum.inl i) j =
                ⟪Ak, paramHessianXX f xk θ ξk * Ak + paramHessianXTheta f xk θ ξk⟫_ℝ := by
              rw [Matrix.frobenius_real_inner_eq_sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hprod]
              rfl
            rw [htop, hbot, add_zero, inner_add_right]
          have hpd := hObj.frobenius_inner_paramHessianXX_mul_ge xk hθ ξk Ak
          have hcs : -Real.sqrt m * L * ‖Ak‖ ≤ ⟪Ak, paramHessianXTheta f xk θ ξk⟫_ℝ := by
            have h1 : |⟪Ak, paramHessianXTheta f xk θ ξk⟫_ℝ| ≤
                ‖Ak‖ * ‖paramHessianXTheta f xk θ ξk‖ := abs_real_inner_le_norm _ _
            have h2 : ‖Ak‖ * ‖paramHessianXTheta f xk θ ξk‖ ≤ ‖Ak‖ * (Real.sqrt m * L) :=
              mul_le_mul_of_nonneg_left (hObj.frobenius_paramHessianXTheta_le xk hθ ξk)
                (norm_nonneg Ak)
            linarith [(abs_le.mp h1).1]
          have hAk_le_Dk : ‖Ak‖ ≤ ‖Dk‖ := norm_le_augIterMatrix Ak
          have hAk_sq : ‖Ak‖ ^ 2 = ‖Dk‖ ^ 2 - (m : ℝ) := by
            linarith [augIterMatrix_norm_sq Ak]
          have hquad_pos : 0 ≤ ‖Dk‖ ^ 2 - 2 * (m : ℝ) - 2 * Real.sqrt m * κ * ‖Dk‖ := by
            set s := Real.sqrt m
            have hs_nn : 0 ≤ s := Real.sqrt_nonneg m
            have hs_sq : s ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
            set u := ‖Dk‖ - 2 * s * (κ + 1)
            have hu_nn : 0 ≤ u := sub_nonneg.mpr hbig
            have hDk_eq : ‖Dk‖ = 2 * s * (κ + 1) + u := by ring
            rw [← hs_sq, hDk_eq]
            have hid : (2 * s * (κ + 1) + u) ^ 2 - 2 * s ^ 2 -
                2 * s * κ * (2 * s * (κ + 1) + u) =
                4 * s ^ 2 * κ + 2 * s ^ 2 + 2 * s * κ * u + 4 * s * u + u ^ 2 := by ring
            rw [hid]
            positivity
          have hinner_ge : (μ / 2) * ‖Dk‖ ^ 2 ≤ ⟪Dk, Jk * Dk⟫_ℝ := by
            have hL_eq : L = μ * κ := by
              dsimp [κ]
              field_simp [hμpos.ne']
            have hcs_Dk : -Real.sqrt m * L * ‖Dk‖ ≤ -Real.sqrt m * L * ‖Ak‖ := by
              have hprod : Real.sqrt m * L * ‖Ak‖ ≤ Real.sqrt m * L * ‖Dk‖ :=
                mul_le_mul_of_nonneg_left hAk_le_Dk (mul_nonneg (Real.sqrt_nonneg m) hLpos.le)
              linarith
            have hstep1 : μ * (‖Dk‖ ^ 2 - m) - Real.sqrt m * L * ‖Dk‖ ≤ ⟪Dk, Jk * Dk⟫_ℝ := by
              have hsub_inner : μ * (‖Dk‖ ^ 2 - m) ≤ ⟪Ak, paramHessianXX f xk θ ξk * Ak⟫_ℝ := by
                rw [← hAk_sq]
                exact hpd
              linarith [hinner_split, hsub_inner, hcs, hcs_Dk]
            have hid2 : μ * (‖Dk‖ ^ 2 - m) - Real.sqrt m * L * ‖Dk‖ =
                (μ / 2) * ‖Dk‖ ^ 2 +
                  (μ / 2) * (‖Dk‖ ^ 2 - 2 * (m : ℝ) - 2 * Real.sqrt m * κ * ‖Dk‖) := by
              rw [hL_eq]
              ring
            have hextra : 0 ≤ (μ / 2) * (‖Dk‖ ^ 2 - 2 * (m : ℝ) - 2 * Real.sqrt m * κ * ‖Dk‖) :=
              mul_nonneg (by positivity) hquad_pos
            linarith
          have hnoninc : ‖augIterMatrix (sgdIterJacobian f x₀ η ξ (k + 1) θ ω)‖ ^ 2 ≤
              ‖Dk‖ ^ 2 := by
            have hmul : η k * μ * ‖Dk‖ ^ 2 ≤ 2 * η k * ⟪Dk, Jk * Dk⟫_ℝ := by
              have := mul_le_mul_of_nonneg_left hinner_ge (mul_nonneg zero_le_two (hη_nonneg k))
              linarith
            linarith [hdecr]
          exact hnoninc.trans ih
        · have hsmall : ‖Dk‖ ≤ δ := le_of_not_ge hbig
          have hLη_le : 1 + L * η k ≤ κ + 1 := by
            have h1 : L * η k ≤ μ / L := by
              have := mul_le_mul_of_nonneg_left (hη_le k) hLpos.le
              calc
                L * η k ≤ L * (μ / L ^ 2) := this
                _ = μ / L := by field_simp [hLpos.ne']
            have h2 : μ / L ≤ 1 := (div_le_one hLpos).mpr (hObj.le_smooth hd ⟨θ, hθ⟩)
            linarith
          have hηk_nn : 0 ≤ η k := hη_nonneg k
          have hnorm_succ : ‖augIterMatrix (sgdIterJacobian f x₀ η ξ (k + 1) θ ω)‖ ≤
              δ * (κ + 1) := by
            rw [hsucc]
            calc
              ‖Dk - η k • (Jk * Dk)‖
                  ≤ ‖Dk‖ + ‖η k • (Jk * Dk)‖ := norm_sub_le _ _
              _ = ‖Dk‖ + η k * ‖Jk * Dk‖ := by rw [norm_smul, Real.norm_of_nonneg hηk_nn]
              _ ≤ ‖Dk‖ + η k * (L * ‖Dk‖) := by gcongr
              _ = ‖Dk‖ * (1 + L * η k) := by ring
              _ ≤ δ * (κ + 1) := mul_le_mul hsmall hLη_le (by positivity) hδ_nonneg
          have hsq_le : ‖augIterMatrix (sgdIterJacobian f x₀ η ξ (k + 1) θ ω)‖ ^ 2 ≤
              (δ * (κ + 1)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_succ 2
          exact hsq_le.trans (le_max_right _ _)
    have hRHS_eq : δ * (κ + 1) = 2 * Real.sqrt m * (L / μ + 1) ^ 2 := by
      dsimp [δ, κ]
      ring
    rcases le_max_iff.mp haug_sq with hleft | hright
    · rw [augIterMatrix_norm_sq, augIterMatrix_norm_sq] at hleft
      have hsq : ‖sgdIterJacobian f x₀ η ξ k θ ω‖ ^ 2 ≤ ‖jacobianMatrix x₀ θ‖ ^ 2 := by
        linarith
      have hle : ‖sgdIterJacobian f x₀ η ξ k θ ω‖ ≤ ‖jacobianMatrix x₀ θ‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      exact hle.trans (le_max_left _ _)
    · rw [augIterMatrix_norm_sq, hRHS_eq] at hright
      have hsq : ‖sgdIterJacobian f x₀ η ξ k θ ω‖ ^ 2 ≤
          (2 * Real.sqrt m * (L / μ + 1) ^ 2) ^ 2 := by
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have hle : ‖sgdIterJacobian f x₀ η ξ k θ ω‖ ≤ 2 * Real.sqrt m * (L / μ + 1) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      exact hle.trans (le_max_right _ _)

open scoped Matrix.Norms.Frobenius in
/-- Almost-sure uniform Frobenius-norm bound on `sgdIterJacobian` with respect to `ℙ`. -/
theorem ae_norm_sgdIterJacobian_le {d m : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    [MeasurableSpace Ω] (ℙ : Measure Ω)
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
    {M L μ : ℝ} (hObj : IsParametricSgdObj Θ f M L μ)
    {x₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    (hx₀ : DifferentiableOn ℝ x₀ Θ)
    (η : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (hη_nonneg : ∀ k, 0 ≤ η k) (hη_le : ∀ k, η k ≤ μ / L ^ 2)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (k : ℕ) :
    ∀ᵐ ω ∂ℙ, ‖sgdIterJacobian f x₀ η ξ k θ ω‖ ≤
      max ‖jacobianMatrix x₀ θ‖ (2 * Real.sqrt m * (L / μ + 1) ^ 2) :=
  Eventually.of_forall fun ω ↦
    norm_sgdIterJacobian_le hObj hx₀ η ξ hη_nonneg hη_le hθ k ω

end Papers.arxiv_2405_15894
