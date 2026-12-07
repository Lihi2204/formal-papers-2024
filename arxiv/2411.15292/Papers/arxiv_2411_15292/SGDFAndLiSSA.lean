module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Eaton, "Influence functions and
   regularity tangents for efficient active learning", arXiv:2411.15292 (v2),
   https://arxiv.org/abs/2411.15292. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DualNumber
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Stochastic Gradient Descent with Forward-Mode AD (SGDF) and LiSSA Equivalence

This module formalizes Sections 2.3, 3.5, and 3.6 of Frederik Eaton, *"Influence functions and
regularity tangents for efficient active learning"* (`arXiv:2411.15292v2`).

## Main declarations

* `Papers.arxiv_2411_15292.dualNumber_add_parts`,
  `Papers.arxiv_2411_15292.dualNumber_mul_parts`,
  `Papers.arxiv_2411_15292.dualNumber_eps_sq`,
  `Papers.arxiv_2411_15292.dualForwardEval`,
  `Papers.arxiv_2411_15292.dualForwardEval_comp`: dual-number arithmetic on `DualNumber ℝ` and
  forward-mode automatic differentiation chain rule.
* `Papers.arxiv_2411_15292.gdStep`, `Papers.arxiv_2411_15292.dualVector`,
  `Papers.arxiv_2411_15292.dualGradientDescentStep`,
  `Papers.arxiv_2411_15292.dualGradientDescentStep_fst`,
  `Papers.arxiv_2411_15292.dualGradientDescentStep_snd`,
  `Papers.arxiv_2411_15292.dualGradientDescentStep_fixedPoint_iff`: hybrid forward/reverse
  dual-number gradient descent and fixed-point characterization `θDot* = -H⁻¹ ρ`.
* `Papers.arxiv_2411_15292.hessianVec_eq_directional_deriv_grad`,
  `Papers.arxiv_2411_15292.grad_inner_grad_eq_adjoint_hessianVec`,
  `Papers.arxiv_2411_15292.gradient_inner_grad_eq_hessianVec_of_isSymmetric`: Hessian-vector
  product identities via forward-over-reverse and reverse-over-reverse differentiation.
* `Papers.arxiv_2411_15292.sgdfDataStep`, `Papers.arxiv_2411_15292.sgdfRegStep`,
  `Papers.arxiv_2411_15292.sgdfCombinedStep`, `Papers.arxiv_2411_15292.sgdfRegStep_l2`:
  SGDF data and regularizer updates and `L₂` shrinkage specialization.
* `Papers.arxiv_2411_15292.lissaHornerStep`,
  `Papers.arxiv_2411_15292.lissaHornerStep_iterate`,
  `Papers.arxiv_2411_15292.scaledLissaStep`,
  `Papers.arxiv_2411_15292.paramScaledLissaStep`,
  `Papers.arxiv_2411_15292.scaledLissa_eq_paramScaledLissa`,
  `Papers.arxiv_2411_15292.sgdfCombinedStep_eq_neg_scaledLissa`,
  `Papers.arxiv_2411_15292.sgdfCombinedStep_eq_neg_scaledLissa_of_stationary`,
  `Papers.arxiv_2411_15292.linearRegularizer_complexityGradient_eq`,
  `Papers.arxiv_2411_15292.hvp_as_regularityTangent`: LiSSA Horner polynomial expansion,
  objective- and parameter-scaled LiSSA updates, dual-component equivalence with combined SGDF
  under `θDot = -h` (and full pair preservation at stationary points), and reduction of `H⁻¹ v`
  to a regularity tangent via `R(s, θ) = s * ⟪θ, v⟫`.

## Source correspondence

* `rt-preprint.tex` Section 2.3 (`sec:gd`, lines 517–565): gradient descent, SGD with per-step or
  intermittent regularization, and `L₂` parameter shrinkage.
* `rt-preprint.tex` Section 3.5 (`sec:comp-infl`, lines 1507–1707): dual numbers, forward-mode AD,
  dual gradient descent, Hessian-vector products, SGDF updates, and `L₂` dual shrinkage.
* `rt-preprint.tex` Section 3.6 (`sec:equiv-sgdf`, lines 1709–1833): Horner Neumann series for
  LiSSA, step-size scaled LiSSA, equivalence between SGDF and LiSSA, and linear-regularizer
  embedding of inverse-Hessian-vector products.
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2411_15292

section DualNumbersAndForwardAD

/-- Decomposition of a real dual number `x + xDot * ε` in `DualNumber ℝ`. -/
theorem dualNumber_inl_add_smul_eps (x xDot : ℝ) :
    TrivSqZeroExt.inl x + xDot • (DualNumber.eps : DualNumber ℝ) = ((x, xDot) : DualNumber ℝ) := by
  apply TrivSqZeroExt.ext
  · change x + xDot * 0 = x
    ring
  · change 0 + xDot * 1 = xDot
    ring

/-- Componentwise addition law `(x + xDot * ε) + (y + yDot * ε) = (x + y) + (xDot + yDot) * ε`
on `DualNumber ℝ`. -/
theorem dualNumber_add_parts (x y : DualNumber ℝ) :
    (x + y).fst = x.fst + y.fst ∧ (x + y).snd = x.snd + y.snd :=
  ⟨rfl, rfl⟩

/-- Componentwise multiplication law `(x + xDot * ε) * (y + yDot * ε) =
x * y + (xDot * y + yDot * x) * ε` on `DualNumber ℝ`. -/
theorem dualNumber_mul_parts (x y : DualNumber ℝ) :
    (x * y).fst = x.fst * y.fst ∧ (x * y).snd = x.snd * y.fst + y.snd * x.fst := by
  refine ⟨rfl, ?_⟩
  simp only [DualNumber.snd_mul]
  ring

/-- Nilpotency of the dual unit `ε * ε = 0` in `DualNumber ℝ`. -/
theorem dualNumber_eps_sq :
    (DualNumber.eps : DualNumber ℝ) * DualNumber.eps = 0 :=
  DualNumber.eps_mul_eps

/-- Forward-mode automatic differentiation evaluation of `f : ℝ → ℝ` at the dual number
`(x, xDot) : DualNumber ℝ`, returning `(f x, deriv f x * xDot)`. -/
noncomputable def dualForwardEval (f : ℝ → ℝ) (x xDot : ℝ) : DualNumber ℝ :=
  (f x, deriv f x * xDot)

theorem dualForwardEval_def (f : ℝ → ℝ) (x xDot : ℝ) :
    dualForwardEval f x xDot = (f x, deriv f x * xDot) := by
  unfold dualForwardEval; rfl

@[simp]
theorem dualForwardEval_fst (f : ℝ → ℝ) (x xDot : ℝ) :
    (dualForwardEval f x xDot).fst = f x := by
  simp [dualForwardEval]

@[simp]
theorem dualForwardEval_snd (f : ℝ → ℝ) (x xDot : ℝ) :
    (dualForwardEval f x xDot).snd = deriv f x * xDot := by
  simp [dualForwardEval]

/-- Forward-mode chain rule on `DualNumber ℝ`: evaluating `g ∘ f` at `(x, xDot)` equals evaluating
`g` at `(f x, (dualForwardEval f x xDot).snd)` for differentiable `f` and `g`. -/
theorem dualForwardEval_comp {f g : ℝ → ℝ} {x : ℝ} (xDot : ℝ)
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    dualForwardEval (g ∘ f) x xDot =
      dualForwardEval g (f x) (dualForwardEval f x xDot).snd := by
  ext
  · simp [dualForwardEval]
  · simp only [dualForwardEval_snd, deriv_comp x hg hf, mul_assoc]

end DualNumbersAndForwardAD

section DualGradientDescent

variable {p : ℕ}

/-- Single step of gradient descent `θ ↦ θ - η • gradF θ` on `EuclideanSpace ℝ (Fin p)`. -/
def gdStep (gradF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (η : ℝ) (θ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  θ - η • gradF θ

theorem gdStep_def (gradF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (η : ℝ) (θ : EuclideanSpace ℝ (Fin p)) :
    gdStep gradF η θ = θ - η • gradF θ := by
  unfold gdStep; rfl

/-- Lift a primal parameter vector `θ` and tangent vector `θDot` in `EuclideanSpace ℝ (Fin p)`
to a coordinatewise dual-number vector `Fin p → DualNumber ℝ`. -/
def dualVector (θ θDot : EuclideanSpace ℝ (Fin p)) : Fin p → DualNumber ℝ :=
  fun j ↦ (θ j, θDot j)

@[simp]
theorem dualVector_fst (θ θDot : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    (dualVector θ θDot j).fst = θ j := by
  simp [dualVector]

@[simp]
theorem dualVector_snd (θ θDot : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    (dualVector θ θDot j).snd = θDot j := by
  simp [dualVector]

/-- Injectivity of `dualVector` on pairs `(θ, θDot)` in `EuclideanSpace ℝ (Fin p)`. -/
theorem dualVector_inj {θ₁ θDot₁ θ₂ θDot₂ : EuclideanSpace ℝ (Fin p)}
    (h : dualVector θ₁ θDot₁ = dualVector θ₂ θDot₂) :
    θ₁ = θ₂ ∧ θDot₁ = θDot₂ := by
  refine ⟨PiLp.ext fun j ↦ ?_, PiLp.ext fun j ↦ ?_⟩
  · have hj := congrArg TrivSqZeroExt.fst (congrFun h j)
    simpa [dualVector] using hj
  · have hj := congrArg TrivSqZeroExt.snd (congrFun h j)
    simpa [dualVector] using hj

/-- Forward-mode dual-number gradient descent step `x - η • g(x)` on `Fin p → DualNumber ℝ`,
where `g(θ + θDot ds) = gradF θ + (ρ + H θDot) ds` incorporates the complexity gradient `ρ` and
Hessian-vector product `H θDot`. -/
def dualGradientDescentStep
    (gradF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (ρ : EuclideanSpace ℝ (Fin p))
    (H : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (η : ℝ) (θ θDot : EuclideanSpace ℝ (Fin p)) : Fin p → DualNumber ℝ :=
  dualVector θ θDot - η • dualVector (gradF θ) (ρ + H θDot)

/-- Coordinatewise dual-vector representation of `dualGradientDescentStep`. -/
theorem dualGradientDescentStep_eq_dualVector
    (gradF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (ρ : EuclideanSpace ℝ (Fin p))
    (H : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (η : ℝ) (θ θDot : EuclideanSpace ℝ (Fin p)) :
    dualGradientDescentStep gradF ρ H η θ θDot =
      dualVector (gdStep gradF η θ) (θDot - η • (ρ + H θDot)) := by
  funext j
  dsimp [dualGradientDescentStep, dualVector, gdStep]
  apply TrivSqZeroExt.ext
  · change θ.ofLp j + -(η * (gradF θ).ofLp j) = θ.ofLp j - η * (gradF θ).ofLp j
    ring
  · change θDot.ofLp j + -(η * (ρ.ofLp j + (H θDot).ofLp j)) =
      θDot.ofLp j - η * (ρ.ofLp j + (H θDot).ofLp j)
    ring

/-- The primal part of `dualGradientDescentStep` equals the standard gradient descent update
`gdStep gradF η θ`. -/
theorem dualGradientDescentStep_fst
    (gradF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (ρ : EuclideanSpace ℝ (Fin p))
    (H : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (η : ℝ) (θ θDot : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    (dualGradientDescentStep gradF ρ H η θ θDot j).fst = gdStep gradF η θ j := by
  dsimp [dualGradientDescentStep, dualVector, gdStep]
  change θ.ofLp j + -(η * (gradF θ).ofLp j) = θ.ofLp j - η * (gradF θ).ofLp j
  ring

/-- The dual part of `dualGradientDescentStep` equals the regularity tangent update
`θDot - η • (ρ + H θDot)`. -/
theorem dualGradientDescentStep_snd
    (gradF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (ρ : EuclideanSpace ℝ (Fin p))
    (H : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (η : ℝ) (θ θDot : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    (dualGradientDescentStep gradF ρ H η θ θDot j).snd = (θDot - η • (ρ + H θDot)) j := by
  dsimp [dualGradientDescentStep, dualVector]
  change θDot.ofLp j + -(η * (ρ.ofLp j + (H θDot).ofLp j)) =
    θDot.ofLp j - η * (ρ.ofLp j + (H θDot).ofLp j)
  ring

/-- Fixed-point characterization of dual-number gradient descent: for nonzero step size `η ≠ 0`
and invertible Hessian `H : EuclideanSpace ℝ (Fin p) ≃L[ℝ] EuclideanSpace ℝ (Fin p)`, `(θ*, θDot*)`
is a fixed point iff `gradF θ* = 0` and `θDot* = -H⁻¹ ρ`. -/
theorem dualGradientDescentStep_fixedPoint_iff
    (gradF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (ρ : EuclideanSpace ℝ (Fin p))
    (H : EuclideanSpace ℝ (Fin p) ≃L[ℝ] EuclideanSpace ℝ (Fin p))
    {η : ℝ} (hη : η ≠ 0) (θStar θDotStar : EuclideanSpace ℝ (Fin p)) :
    dualGradientDescentStep gradF ρ (H : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))
        η θStar θDotStar = dualVector θStar θDotStar ↔
      gradF θStar = 0 ∧ θDotStar = -H.symm ρ := by
  rw [dualGradientDescentStep_eq_dualVector]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := dualVector_inj h
    unfold gdStep at h1
    have hgrad : gradF θStar = 0 := by
      have hsub : η • gradF θStar = 0 := sub_eq_self.mp h1
      exact (smul_eq_zero.mp hsub).resolve_left hη
    have htan : θDotStar = -H.symm ρ := by
      have hsub : η • (ρ + H θDotStar) = 0 := sub_eq_self.mp h2
      have hlin : ρ + H θDotStar = 0 := (smul_eq_zero.mp hsub).resolve_left hη
      have hHeq : H θDotStar = -ρ := eq_neg_of_add_eq_zero_right hlin
      calc
        θDotStar = H.symm (H θDotStar) := (H.symm_apply_apply θDotStar).symm
        _ = H.symm (-ρ) := by rw [hHeq]
        _ = -H.symm ρ := map_neg H.symm ρ
    exact ⟨hgrad, htan⟩
  · rintro ⟨hgrad, htan⟩
    unfold gdStep
    rw [hgrad, htan]
    simp

end DualGradientDescent

section HessianVectorProducts

/-- Forward-over-reverse Hessian-vector product identity: if `gradF` has Fréchet derivative `H` at
`θ`, then the directional derivative of `ε ↦ gradF (θ + ε • v)` at `ε = 0` is `H v`. -/
theorem hessianVec_eq_directional_deriv_grad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {gradF : E → E} {H : E →L[ℝ] E} {θ : E} (hH : HasFDerivAt gradF H θ) (v : E) :
    HasDerivAt (fun ε : ℝ ↦ gradF (θ + ε • v)) (H v) 0 := by
  have hline : HasDerivAt (fun ε : ℝ ↦ θ + ε • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ
  have hθ : θ + (0 : ℝ) • v = θ := by simp
  have hH0 : HasFDerivAt gradF H (θ + (0 : ℝ) • v) := hθ.symm ▸ hH
  simpa [Function.comp_def] using hH0.comp_hasDerivAt 0 hline

/-- Reverse-over-reverse vector-Hessian product identity: on a real Hilbert space, if
`HasFDerivAt gradF H θ`, then `x ↦ ⟪v, gradF x⟫_ℝ` has gradient `H.adjoint v` at `θ`. -/
theorem grad_inner_grad_eq_adjoint_hessianVec {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {gradF : E → E} {H : E →L[ℝ] E} {θ : E}
    (hH : HasFDerivAt gradF H θ) (v : E) :
    HasGradientAt (fun x : E ↦ ⟪v, gradF x⟫_ℝ) (H.adjoint v) θ := by
  have hlin : HasFDerivAt (fun y : E ↦ ⟪v, y⟫_ℝ) (InnerProductSpace.toDual ℝ E v) (gradF θ) :=
    (InnerProductSpace.toDual ℝ E v).hasFDerivAt
  have hcomp : HasFDerivAt (fun x : E ↦ ⟪v, gradF x⟫_ℝ)
      ((InnerProductSpace.toDual ℝ E v).comp H) θ :=
    hlin.comp θ hH
  have hadj : (InnerProductSpace.toDual ℝ E v).comp H =
      InnerProductSpace.toDual ℝ E (H.adjoint v) := by
    ext w
    simp [ContinuousLinearMap.adjoint_inner_left]
  rw [hadj] at hcomp
  simpa using hcomp.hasGradientAt

/-- For a symmetric Hessian `H`, the gradient of `x ↦ ⟪v, gradF x⟫_ℝ` at `θ` equals `H v`. -/
theorem gradient_inner_grad_eq_hessianVec_of_isSymmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {gradF : E → E} {H : E →L[ℝ] E} {θ : E}
    (hH : HasFDerivAt gradF H θ) (hSymm : H.IsSymmetric) (v : E) :
    gradient (fun x : E ↦ ⟪v, gradF x⟫_ℝ) θ = H v := by
  rw [(grad_inner_grad_eq_adjoint_hessianVec hH v).gradient, hSymm.clm_adjoint_eq]

end HessianVectorProducts

section SGDFUpdates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Stochastic gradient descent with forward-mode differentiation (SGDF) data-point update:
`θ ↦ θ - η • gradL` and `θDot ↦ θDot - η • (H_L θDot)`. -/
def sgdfDataStep (gradL : E) (H_L : E →L[ℝ] E) (η : ℝ) (θ θDot : E) : E × E :=
  (θ - η • gradL, θDot - η • (H_L θDot))

theorem sgdfDataStep_def (gradL : E) (H_L : E →L[ℝ] E) (η : ℝ) (θ θDot : E) :
    sgdfDataStep gradL H_L η θ θDot = (θ - η • gradL, θDot - η • (H_L θDot)) := by
  unfold sgdfDataStep; rfl

/-- SGDF intermittent regularizer update: `θ ↦ θ - η • gradR` and
`θDot ↦ θDot - η • (ρ_R + H_R θDot)`. -/
def sgdfRegStep (gradR ρ_R : E) (H_R : E →L[ℝ] E) (η : ℝ) (θ θDot : E) : E × E :=
  (θ - η • gradR, θDot - η • (ρ_R + H_R θDot))

theorem sgdfRegStep_def (gradR ρ_R : E) (H_R : E →L[ℝ] E) (η : ℝ) (θ θDot : E) :
    sgdfRegStep gradR ρ_R H_R η θ θDot = (θ - η • gradR, θDot - η • (ρ_R + H_R θDot)) := by
  unfold sgdfRegStep; rfl

/-- Combined per-iteration SGDF update incorporating both data loss and regularizer:
`θ ↦ θ - η • (gradL + gradR)` and `θDot ↦ θDot - η • (ρ_R + (H_L + H_R) θDot)`. -/
def sgdfCombinedStep (gradL gradR ρ_R : E) (H_L H_R : E →L[ℝ] E)
    (η : ℝ) (θ θDot : E) : E × E :=
  (θ - η • (gradL + gradR), θDot - η • (ρ_R + (H_L + H_R) θDot))

theorem sgdfCombinedStep_def (gradL gradR ρ_R : E) (H_L H_R : E →L[ℝ] E)
    (η : ℝ) (θ θDot : E) :
    sgdfCombinedStep gradL gradR ρ_R H_L H_R η θ θDot =
      (θ - η • (gradL + gradR), θDot - η • (ρ_R + (H_L + H_R) θDot)) := by
  unfold sgdfCombinedStep; rfl

/-- `sgdfCombinedStep` is a `sgdfRegStep` with combined gradient `gradL + gradR` and combined
Hessian `H_L + H_R`. -/
theorem sgdfCombinedStep_eq_sgdfRegStep (gradL gradR ρ_R : E) (H_L H_R : E →L[ℝ] E)
    (η : ℝ) (θ θDot : E) :
    sgdfCombinedStep gradL gradR ρ_R H_L H_R η θ θDot =
      sgdfRegStep (gradL + gradR) ρ_R (H_L + H_R) η θ θDot := by
  simp [sgdfCombinedStep, sgdfRegStep]

/-- `L₂`-regularizer specialization of `sgdfRegStep` for `R(s, θ) = s ‖θ‖²`: with
`gradR = (2 * s) • θ`, `ρ_R = 2 • θ`, and `H_R = (2 * s) • id`, the primal update shrinks `θ` by
`1 - 2 * η * s` and the dual update becomes `(1 - 2 * η * s) • θDot - (2 * η) • θ`. -/
theorem sgdfRegStep_l2 (s η : ℝ) (θ θDot : E) :
    sgdfRegStep ((2 * s) • θ) ((2 : ℝ) • θ) ((2 * s) • ContinuousLinearMap.id ℝ E) η θ θDot =
      ((1 - 2 * η * s) • θ, (1 - 2 * η * s) • θDot - (2 * η) • θ) := by
  ext
  · simp only [sgdfRegStep, smul_smul, sub_smul, one_smul]
    ring_nf
  · simp only [sgdfRegStep, smul_apply, ContinuousLinearMap.id_apply,
      smul_add, smul_smul, sub_smul, one_smul]
    module

end SGDFUpdates

section LiSSAAndEquivalence

section LiSSASteps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Single Horner-form LiSSA update `h ↦ v + (I - M) h`. -/
def lissaHornerStep (v : E) (M : E →L[ℝ] E) (h : E) : E :=
  v + (ContinuousLinearMap.id ℝ E - M) h

theorem lissaHornerStep_def (v : E) (M : E →L[ℝ] E) (h : E) :
    lissaHornerStep v M h = v + (ContinuousLinearMap.id ℝ E - M) h := by
  unfold lissaHornerStep; rfl

/-- `T`-step Horner expansion of the deterministic LiSSA iteration `h ↦ v + (I - H) h`,
yielding the truncated Neumann series `∑_{k=0}^{T-1} (I - H)^k v + (I - H)^T h₀`. -/
theorem lissaHornerStep_iterate (v : E) (H : E →L[ℝ] E) (T : ℕ) (h₀ : E) :
    Nat.iterate (lissaHornerStep v H) T h₀ =
      (∑ k ∈ Finset.range T, ((ContinuousLinearMap.id ℝ E - H) ^ k) v) +
        ((ContinuousLinearMap.id ℝ E - H) ^ T) h₀ := by
  set A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - H
  induction T with
  | zero =>
    simp
  | succ T ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold lissaHornerStep
    rw [map_add, map_sum, Finset.sum_range_succ']
    have hpow0 : (A ^ 0) v = v := one_apply_eq_self v
    have hpowSucc : ∀ k : ℕ, A ((A ^ k) v) = (A ^ (k + 1)) v := fun k ↦ by
      rw [pow_succ', mul_apply_eq_comp]
    have hpowT : A ((A ^ T) h₀) = (A ^ (T + 1)) h₀ := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [Finset.sum_congr rfl fun k _ ↦ hpowSucc k, hpow0, hpowT]
    abel

/-- Objective-scaled LiSSA update with step size `η`: `h ↦ h + η • (v - L_t h)`. -/
def scaledLissaStep (η : ℝ) (v : E) (L_t : E →L[ℝ] E) (h : E) : E :=
  h + η • (v - L_t h)

theorem scaledLissaStep_def (η : ℝ) (v : E) (L_t : E →L[ℝ] E) (h : E) :
    scaledLissaStep η v L_t h = h + η • (v - L_t h) := by
  unfold scaledLissaStep; rfl

/-- Equivalence between the two forms of the objective-scaled LiSSA update:
`h + η • (v - L_t h) = (η • v) + (I - η • L_t) h`. -/
theorem scaledLissaStep_eq_lissaHornerStep (η : ℝ) (v : E) (L_t : E →L[ℝ] E) (h : E) :
    scaledLissaStep η v L_t h = lissaHornerStep (η • v) (η • L_t) h := by
  simp only [scaledLissaStep, lissaHornerStep, sub_apply,
    ContinuousLinearMap.id_apply, smul_apply, smul_sub]
  module

/-- Parameter-scaled LiSSA update under `θ' = √η θ`, where `H' = η⁻¹ • L_t` and `v' = η⁻¹ • v`. -/
noncomputable def paramScaledLissaStep (η : ℝ) (v : E) (L_t : E →L[ℝ] E) (h' : E) : E :=
  scaledLissaStep η (η⁻¹ • v) (η⁻¹ • L_t) h'

theorem paramScaledLissaStep_def (η : ℝ) (v : E) (L_t : E →L[ℝ] E) (h' : E) :
    paramScaledLissaStep η v L_t h' = scaledLissaStep η (η⁻¹ • v) (η⁻¹ • L_t) h' := by
  unfold paramScaledLissaStep; rfl

/-- For `η ≠ 0`, `paramScaledLissaStep η v L_t h'` cancels the `η` and `η⁻¹` scaling factors and
reduces to `lissaHornerStep v L_t h'`. -/
theorem paramScaledLissaStep_eq_lissaHornerStep {η : ℝ} (hη : η ≠ 0)
    (v : E) (L_t : E →L[ℝ] E) (h' : E) :
    paramScaledLissaStep η v L_t h' = lissaHornerStep v L_t h' := by
  simp only [paramScaledLissaStep, scaledLissaStep, lissaHornerStep,
    sub_apply, ContinuousLinearMap.id_apply, smul_apply,
    smul_sub, smul_smul, mul_inv_cancel₀ hη, one_smul]
  module

/-- Equivalence between `scaledLissaStep η v L_t` and `paramScaledLissaStep` for `η ≠ 0`. -/
theorem scaledLissa_eq_paramScaledLissa {η : ℝ} (hη : η ≠ 0)
    (v : E) (L_t : E →L[ℝ] E) (h : E) :
    scaledLissaStep η v L_t h = paramScaledLissaStep η (η • v) (η • L_t) h := by
  simp only [paramScaledLissaStep, smul_smul, inv_mul_cancel₀ hη, one_smul]

/-- Under parameter scaling `θ' = √η θ` (`H' = η⁻¹ • L_t`, `v' = η⁻¹ • v`), running scaled LiSSA
with step size `η ^ 2` equals `scaledLissaStep η v L_t` for `η ≠ 0`. -/
theorem scaledLissa_sq_paramScaled_eq {η : ℝ} (hη : η ≠ 0)
    (v : E) (L_t : E →L[ℝ] E) (h : E) :
    scaledLissaStep (η ^ 2) (η⁻¹ • v) (η⁻¹ • L_t) h = scaledLissaStep η v L_t h := by
  have hsq : η ^ 2 * η⁻¹ = η := by
    rw [sq, mul_assoc, mul_inv_cancel₀ hη, mul_one]
  simp only [scaledLissaStep, smul_apply, smul_sub, smul_smul, hsq]

/-- Exact Jacobian-squared scaling factor `(√η)⁻¹ ^ 2 = η⁻¹` for `0 < η`. -/
theorem sqrt_inv_sq_smul {η : ℝ} (hη : 0 < η) (L_t : E →L[ℝ] E) :
    ((Real.sqrt η)⁻¹ ^ 2) • L_t = η⁻¹ • L_t := by
  have hsq : (Real.sqrt η)⁻¹ ^ 2 = η⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hη.le]
  rw [hsq]

/-- Main equivalence between combined SGDF and scaled LiSSA (`rt-preprint.tex`, lines 1770–1800):
for arbitrary sample gradients `gradL` and regularizer gradients `gradR`, under the identification
`θDot = -h`, the dual component of `sgdfCombinedStep` equals the negated scaled LiSSA update
`-(scaledLissaStep η ρ_R (H_L + H_R) h)`. -/
theorem sgdfCombinedStep_eq_neg_scaledLissa (gradL gradR ρ_R : E) (H_L H_R : E →L[ℝ] E)
    (η : ℝ) (θ h : E) :
    (sgdfCombinedStep gradL gradR ρ_R H_L H_R η θ (-h)).2 =
      -(scaledLissaStep η ρ_R (H_L + H_R) h) := by
  simp only [sgdfCombinedStep, scaledLissaStep, map_neg, smul_add, smul_sub]
  module

/-- Stationary-point specialization of `sgdfCombinedStep_eq_neg_scaledLissa`
(`rt-preprint.tex`, lines 1631–1635 and 1792–1800): when `gradL + gradR = 0`, the primal
parameter vector `θ` is preserved and the dual component updates by
`-(scaledLissaStep η ρ_R (H_L + H_R) h)`. -/
theorem sgdfCombinedStep_eq_neg_scaledLissa_of_stationary (gradL gradR ρ_R : E)
    (H_L H_R : E →L[ℝ] E) (η : ℝ) (θ h : E) (hstat : gradL + gradR = 0) :
    sgdfCombinedStep gradL gradR ρ_R H_L H_R η θ (-h) =
      (θ, -(scaledLissaStep η ρ_R (H_L + H_R) h)) :=
  Prod.ext (by simp [sgdfCombinedStep, hstat])
    (sgdfCombinedStep_eq_neg_scaledLissa gradL gradR ρ_R H_L H_R η θ h)

end LiSSASteps

section LinearRegularizerReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Auxiliary linear regularizer `R(s, θ) = s * ⟪θ, v⟫_ℝ` used to cast an inverse-Hessian-vector
product `H⁻¹ v` as a regularity tangent at `s = 0`. -/
def linearRegularizer (v : E) (s : ℝ) (θ : E) : ℝ :=
  s * ⟪θ, v⟫_ℝ

theorem linearRegularizer_def (v : E) (s : ℝ) (θ : E) :
    linearRegularizer v s θ = s * ⟪θ, v⟫_ℝ := by
  unfold linearRegularizer; rfl

@[simp]
theorem linearRegularizer_zero (v : E) (θ : E) :
    linearRegularizer v 0 θ = 0 := by
  simp [linearRegularizer]

variable [CompleteSpace E]

/-- Gradient of `θ ↦ ⟪θ, v⟫_ℝ` in a real Hilbert space equals `v`. -/
private theorem hasGradientAt_inner_right (v θ : E) :
    HasGradientAt (fun x : E ↦ ⟪x, v⟫_ℝ) v θ := by
  have hfun : (fun x : E ↦ ⟪x, v⟫_ℝ) = InnerProductSpace.toDual ℝ E v := by
    ext x
    exact (real_inner_comm x v).symm
  rw [hfun]
  simpa using (InnerProductSpace.toDual ℝ E v).hasFDerivAt.hasGradientAt

/-- Gradient of `θ ↦ linearRegularizer v s θ` equals `s • v`. -/
theorem gradient_linearRegularizer_eq (v : E) (s : ℝ) (θ : E) :
    gradient (linearRegularizer v s) θ = s • v := by
  have hfun : linearRegularizer v s = fun x : E ↦ s * ⟪x, v⟫_ℝ := rfl
  have hgrad : HasGradientAt (linearRegularizer v s) (s • v) θ := by
    rw [hasGradientAt_iff_hasFDerivAt, hfun]
    have hd : HasFDerivAt (fun x : E ↦ ⟪x, v⟫_ℝ) (InnerProductSpace.toDual ℝ E v) θ :=
      (hasGradientAt_inner_right v θ).hasFDerivAt
    have hsmul : HasFDerivAt (fun x : E ↦ s • ⟪x, v⟫_ℝ)
        (s • InnerProductSpace.toDual ℝ E v) θ :=
      hd.const_smul s
    simpa [smul_eq_mul, map_smul] using hsmul
  exact hgrad.gradient

/-- The complexity gradient `∂_s ∇_θ R(s, θ)` (and `∇_θ ∂_s R(s, θ)`) of the linear regularizer
`R(s, θ) = s * ⟪θ, v⟫_ℝ` equals `v`. -/
theorem linearRegularizer_complexityGradient_eq (v : E) (s : ℝ) (θ : E) :
    deriv (fun s' : ℝ ↦ gradient (linearRegularizer v s') θ) s = v ∧
      gradient (fun x : E ↦ deriv (fun s' : ℝ ↦ linearRegularizer v s' x) s) θ = v := by
  refine ⟨?_, ?_⟩
  · have hfun : (fun s' : ℝ ↦ gradient (linearRegularizer v s') θ) = fun s' : ℝ ↦ s' • v :=
      funext fun s' ↦ gradient_linearRegularizer_eq v s' θ
    rw [hfun]
    have hd : HasDerivAt (fun s' : ℝ ↦ s' • v) v s := by
      simpa using (hasDerivAt_id s).smul_const v
    exact hd.deriv
  · have hderiv : (fun x : E ↦ deriv (fun s' : ℝ ↦ linearRegularizer v s' x) s) =
        fun x : E ↦ ⟪x, v⟫_ℝ := by
      funext x
      have hd : HasDerivAt (fun s' : ℝ ↦ s' * ⟪x, v⟫_ℝ) ⟪x, v⟫_ℝ s := by
        simpa using (hasDerivAt_id s).mul_const ⟪x, v⟫_ℝ
      exact hd.deriv
    rw [hderiv]
    exact (hasGradientAt_inner_right v θ).gradient

/-- Reduction of an inverse-Hessian-vector product `-H⁻¹ v` (and `H⁻¹ v`) to the regularity
tangent of the auxiliary linear regularizer `R(s, θ) = s * ⟪θ, v⟫_ℝ`. -/
theorem hvp_as_regularityTangent (H : E ≃L[ℝ] E) (v : E) (s : ℝ) (θ : E) :
    -H.symm (deriv (fun s' : ℝ ↦ gradient (linearRegularizer v s') θ) s) = -H.symm v := by
  rw [(linearRegularizer_complexityGradient_eq v s θ).1]

end LinearRegularizerReduction

end LiSSAAndEquivalence

end Papers.arxiv_2411_15292
