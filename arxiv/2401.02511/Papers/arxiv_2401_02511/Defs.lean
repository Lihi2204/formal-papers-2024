module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxence Lamarque, Luke Bhan, Rafael
   Vazquez, Miroslav Krstic, "Gain Scheduling with a Neural Operator for a Transport PDE with
   Nonlinear Recirculation", arXiv:2401.02511 (v1), https://arxiv.org/abs/2401.02511. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.Volterra.Resolvent
public import PaperLib.NumericalAnalysis.DeepOperator.SmoothRectApproximation

/-!
# Core Definitions for Gain-Scheduled PDE Backstepping and DeepONet Control

This module defines the canonical mathematical objects for *Gain Scheduling with a Neural Operator
for a Transport PDE with Nonlinear Recirculation* (`arXiv:2401.02511v1`):

1. **Rectangular domains and Volterra backstepping kernels**:
   `domainRect`, `rectPt2`, `kernelCLM`, `backsteppingKernel` ($\mathcal{K}(\beta)$ solving
   `\eqref{eq:kernel}` via `MeasureTheory.volterraNeumannSolution`), and `inverseKernel`
   (covering both $\hat{l}$ in `\eqref{eq:lhat_def}` and $l$ in `\eqref{eq:l_def_exact_k}`).
2. **Spatial/parametric partial derivatives and $L^2$/$H^1$ norms**:
   `dx`, `dnu`, `dxnu`, `dnuReal`, `dxnuReal`, `l2Sq`, `l2Norm`, `plantNormSq` ($\Omega$),
   `targetNormSq` ($\Psi$ for full-kernel target), and `targetNormSqPbc` ($\Psi$ for gain-only
   perturbed-boundary target).
3. **Closed-loop plant, backstepping transforms, perturbation terms, and Lyapunov functionals**:
   `backsteppingTransform`, `feedbackControl`, `IsClosedLoopPlantSolution`, `kernelErr`,
   `deltaErr`, `delta2Err`, `omegaTarget`, `gammaBoundary`, `lyapV1`, `lyapV2`, `lyapV`,
   `lyapVPbc1`, `lyapVPbc2`, `lyapVPbc3`, `lyapVPbc`.
4. **Admissible coefficient classes and DeepONet kernel evaluator**:
   `HasGlobalC1Regularity`, `HasRectC11Regularity`, `HasRectC11Bounds`, `IsLipschitzOnRect`,
   `IsAdmissibleGainFull`, `IsStrictAdmissibleGainFull`, `IsAdmissibleGainWeak`,
   `rectSupNorm`, `gainHNorm`, and `evalDeepONetKernel`.

## Main declarations

- `Papers.arxiv_2401_02511.backsteppingKernel`, `Papers.arxiv_2401_02511.inverseKernel`
- `Papers.arxiv_2401_02511.IsClosedLoopPlantSolution`,
  `Papers.arxiv_2401_02511.backsteppingTransform`,
  `Papers.arxiv_2401_02511.feedbackControl`
- `Papers.arxiv_2401_02511.plantNormSq`, `Papers.arxiv_2401_02511.targetNormSq`,
  `Papers.arxiv_2401_02511.targetNormSqPbc`
- `Papers.arxiv_2401_02511.lyapV`, `Papers.arxiv_2401_02511.lyapVPbc`
- `Papers.arxiv_2401_02511.IsAdmissibleGainFull`,
  `Papers.arxiv_2401_02511.IsAdmissibleGainWeak`,
  `Papers.arxiv_2401_02511.evalDeepONetKernel`

## Source correspondence

- `\label{eq:ut_def}`, `\label{eq:u1_def}`: `IsClosedLoopPlantSolution`.
- `\label{eq:w_true_k_1}`, `\label{eq:w_def}`:
  `backsteppingTransform`, `feedbackControl`.
- `\label{eq:kernel}`, `\label{eq:lhat_def}`:
  `backsteppingKernel`, `inverseKernel`.
- `\label{sec:approximatek}` ($H$, $\|\beta\|_H$), `\label{sec:gain-only}` (relaxed $H$):
  `IsAdmissibleGainFull`, `IsStrictAdmissibleGainFull`, `IsAdmissibleGainWeak`, `gainHNorm`.
- `\label{eq:u_norm_def}`, `\label{eq:new_psi_def}`:
  `plantNormSq`, `targetNormSq`, `targetNormSqPbc`.
- `\label{eq:V_def}`, `\label{eq:V_pbc_def}`: `lyapV`, `lyapVPbc`.

## Formalization Notes

None in this definitions module.
-/

@[expose] public section

namespace Papers.arxiv_2401_02511

open Filter MeasureTheory Metric Set Topology intervalIntegral

/-! ### 1. Domains, Partial Derivatives, and Volterra Backstepping Kernels -/

section DomainsAndKernels

/-- Closed rectangular parameter domain `[0, 1] × [-Bν, Bν]` in `ℝ × ℝ`. -/
def domainRect (Bν : ℝ) : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-Bν) Bν

lemma domainRect_def (Bν : ℝ) :
    domainRect Bν = Icc (0 : ℝ) 1 ×ˢ Icc (-Bν) Bν := rfl

@[simp, grind =]
lemma mem_domainRect_iff {Bν : ℝ} {p : ℝ × ℝ} :
    p ∈ domainRect Bν ↔ p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (-Bν) Bν := Iff.rfl

/-- Canonical point embedding `(x, ν) ↦ WithLp.toLp 2 ![x, ν]` into `EuclideanSpace ℝ (Fin 2)`. -/
def rectPt2 (x ν : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, ν]

lemma rectPt2_def (x ν : ℝ) : rectPt2 x ν = WithLp.toLp 2 ![x, ν] := rfl

@[simp, grind =]
lemma rectPt2_apply_zero (x ν : ℝ) : rectPt2 x ν 0 = x := rfl

@[simp, grind =]
lemma rectPt2_apply_one (x ν : ℝ) : rectPt2 x ν 1 = ν := rfl

lemma rectPt2_mem_rectBox_iff {a b c d x ν : ℝ} :
    rectPt2 x ν ∈ DeepOperator.rectBox a b c d ↔ x ∈ Icc a b ∧ ν ∈ Icc c d := by
  simp only [DeepOperator.mem_rectBox_iff, rectPt2_apply_zero, rectPt2_apply_one]

/-- Operator-valued Volterra kernel `K(x, y) = β(max 0 (x - y), ν) • id` on `ℝ`, matching
`β(x - y, ν)` on `0 ≤ y ≤ x` while staying globally continuous on `[0, 1] × [0, 1]`. -/
noncomputable def kernelCLM (β : ℝ → ℝ → ℝ) (ν x y : ℝ) : ℝ →L[ℝ] ℝ :=
  (β (max 0 (x - y)) ν) • ContinuousLinearMap.id ℝ ℝ

lemma kernelCLM_def (β : ℝ → ℝ → ℝ) (ν x y : ℝ) :
    kernelCLM β ν x y = (β (max 0 (x - y)) ν) • ContinuousLinearMap.id ℝ ℝ := rfl

@[simp, grind =]
lemma kernelCLM_apply (β : ℝ → ℝ → ℝ) (ν x y v : ℝ) :
    kernelCLM β ν x y v = β (max 0 (x - y)) ν * v := rfl

@[simp, grind =]
lemma kernelCLM_norm (β : ℝ → ℝ → ℝ) (ν x y : ℝ) :
    ‖kernelCLM β ν x y‖ = |β (max 0 (x - y)) ν| := by
  rw [kernelCLM_def, norm_smul, ContinuousLinearMap.norm_id, Real.norm_eq_abs, mul_one]

/-- Gain-schedulable backstepping kernel `k = \mathcal{K}(\beta)`, given by the Volterra Neumann
series solution of `k(x, ν) = -β(x, ν) + ∫_0^x β(x - y, ν) k(y, ν) dy`. -/
noncomputable def backsteppingKernel (β : ℝ → ℝ → ℝ) (x ν : ℝ) : ℝ :=
  MeasureTheory.volterraNeumannSolution (kernelCLM β ν) 0 (fun ξ ↦ -β ξ ν) x

lemma backsteppingKernel_def (β : ℝ → ℝ → ℝ) :
    backsteppingKernel β =
      fun x ν ↦ MeasureTheory.volterraNeumannSolution (kernelCLM β ν) 0 (fun ξ ↦ -β ξ ν) x := rfl

lemma backsteppingKernel_apply (β : ℝ → ℝ → ℝ) (x ν : ℝ) :
    backsteppingKernel β x ν =
      MeasureTheory.volterraNeumannSolution (kernelCLM β ν) 0 (fun ξ ↦ -β ξ ν) x := rfl

/-- Inverse backstepping kernel `l` associated with a direct kernel `k`, given by the Volterra
Neumann series solution of `l(x, ν) = k(x, ν) + ∫_0^x k(x - y, ν) l(y, ν) dy`. -/
noncomputable def inverseKernel (k : ℝ → ℝ → ℝ) (x ν : ℝ) : ℝ :=
  MeasureTheory.volterraNeumannSolution (kernelCLM k ν) 0 (fun ξ ↦ k ξ ν) x

lemma inverseKernel_def (k : ℝ → ℝ → ℝ) :
    inverseKernel k =
      fun x ν ↦ MeasureTheory.volterraNeumannSolution (kernelCLM k ν) 0 (fun ξ ↦ k ξ ν) x := rfl

lemma inverseKernel_apply (k : ℝ → ℝ → ℝ) (x ν : ℝ) :
    inverseKernel k x ν =
      MeasureTheory.volterraNeumannSolution (kernelCLM k ν) 0 (fun ξ ↦ k ξ ν) x := rfl

/-- Spatial partial derivative `∂_x f(x, ν)` taken within `[0, 1]`. -/
noncomputable def dx (f : ℝ → ℝ → ℝ) (x ν : ℝ) : ℝ :=
  derivWithin (fun ξ ↦ f ξ ν) (Icc (0 : ℝ) 1) x

lemma dx_def (f : ℝ → ℝ → ℝ) :
    dx f = fun x ν ↦ derivWithin (fun ξ ↦ f ξ ν) (Icc (0 : ℝ) 1) x := rfl

lemma dx_apply (f : ℝ → ℝ → ℝ) (x ν : ℝ) :
    dx f x ν = derivWithin (fun ξ ↦ f ξ ν) (Icc (0 : ℝ) 1) x := rfl

/-- Parameter partial derivative `∂_ν f(x, ν)` taken within `[-Bν, Bν]`. -/
noncomputable def dnu (Bν : ℝ) (f : ℝ → ℝ → ℝ) (x ν : ℝ) : ℝ :=
  derivWithin (fun η ↦ f x η) (Icc (-Bν) Bν) ν

lemma dnu_def (Bν : ℝ) (f : ℝ → ℝ → ℝ) :
    dnu Bν f = fun x ν ↦ derivWithin (fun η ↦ f x η) (Icc (-Bν) Bν) ν := rfl

lemma dnu_apply (Bν : ℝ) (f : ℝ → ℝ → ℝ) (x ν : ℝ) :
    dnu Bν f x ν = derivWithin (fun η ↦ f x η) (Icc (-Bν) Bν) ν := rfl

/-- Mixed partial derivative `∂_ν ∂_x f(x, ν)` taken within `[0, 1] × [-Bν, Bν]`. -/
noncomputable def dxnu (Bν : ℝ) (f : ℝ → ℝ → ℝ) (x ν : ℝ) : ℝ :=
  derivWithin (fun η ↦ dx f x η) (Icc (-Bν) Bν) ν

lemma dxnu_def (Bν : ℝ) (f : ℝ → ℝ → ℝ) :
    dxnu Bν f = fun x ν ↦ derivWithin (fun η ↦ dx f x η) (Icc (-Bν) Bν) ν := rfl

lemma dxnu_apply (Bν : ℝ) (f : ℝ → ℝ → ℝ) (x ν : ℝ) :
    dxnu Bν f x ν = derivWithin (fun η ↦ dx f x η) (Icc (-Bν) Bν) ν := rfl

/-- Global parameter partial derivative `∂_ν f(x, ν)` on `ℝ`. -/
noncomputable def dnuReal (f : ℝ → ℝ → ℝ) (x ν : ℝ) : ℝ :=
  deriv (fun η ↦ f x η) ν

lemma dnuReal_def (f : ℝ → ℝ → ℝ) :
    dnuReal f = fun x ν ↦ deriv (fun η ↦ f x η) ν := rfl

lemma dnuReal_apply (f : ℝ → ℝ → ℝ) (x ν : ℝ) :
    dnuReal f x ν = deriv (fun η ↦ f x η) ν := rfl

/-- Global mixed partial derivative `∂_ν ∂_x f(x, ν)` on `[0, 1] × ℝ`. -/
noncomputable def dxnuReal (f : ℝ → ℝ → ℝ) (x ν : ℝ) : ℝ :=
  deriv (fun η ↦ dx f x η) ν

lemma dxnuReal_def (f : ℝ → ℝ → ℝ) :
    dxnuReal f = fun x ν ↦ deriv (fun η ↦ dx f x η) ν := rfl

lemma dxnuReal_apply (f : ℝ → ℝ → ℝ) (x ν : ℝ) :
    dxnuReal f x ν = deriv (fun η ↦ dx f x η) ν := rfl

end DomainsAndKernels

/-! ### 2. Norms, PDE Plant, Target Systems, and Lyapunov Functionals -/

section NormsAndSystems

/-- Squared spatial $L^2([0, 1])$ norm `∫_0^1 g(x)^2 dx`. -/
noncomputable def l2Sq (g : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, g x ^ 2

lemma l2Sq_def (g : ℝ → ℝ) : l2Sq g = ∫ x in (0 : ℝ)..1, g x ^ 2 := rfl

lemma l2Sq_apply (g : ℝ → ℝ) : l2Sq g = ∫ x in (0 : ℝ)..1, g x ^ 2 := rfl

/-- Spatial $L^2([0, 1])$ norm `√(∫_0^1 g(x)^2 dx)`. -/
noncomputable def l2Norm (g : ℝ → ℝ) : ℝ := Real.sqrt (l2Sq g)

lemma l2Norm_def (g : ℝ → ℝ) : l2Norm g = Real.sqrt (l2Sq g) := rfl

lemma l2Norm_apply (g : ℝ → ℝ) : l2Norm g = Real.sqrt (l2Sq g) := rfl

/-- Squared plant $H^1([0, 1])$ norm `\Omega(u(t)) = u(0, t)^2 + ‖u(t)‖^2 + ‖u_x(t)‖^2`. -/
noncomputable def plantNormSq (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  u 0 t ^ 2 + l2Sq (fun x ↦ u x t) + l2Sq (fun x ↦ dx u x t)

lemma plantNormSq_def (u : ℝ → ℝ → ℝ) :
    plantNormSq u =
      fun t ↦ u 0 t ^ 2 + l2Sq (fun x ↦ u x t) + l2Sq (fun x ↦ dx u x t) := rfl

lemma plantNormSq_apply (u : ℝ → ℝ → ℝ) (t : ℝ) :
    plantNormSq u t = u 0 t ^ 2 + l2Sq (fun x ↦ u x t) + l2Sq (fun x ↦ dx u x t) := rfl

/-- Full-kernel target norm `\Psi(w(t)) = ‖w(t)‖^2 + ‖w_x(t)‖^2`. -/
noncomputable def targetNormSq (w : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  l2Sq (fun x ↦ w x t) + l2Sq (fun x ↦ dx w x t)

lemma targetNormSq_def (w : ℝ → ℝ → ℝ) :
    targetNormSq w = fun t ↦ l2Sq (fun x ↦ w x t) + l2Sq (fun x ↦ dx w x t) := rfl

lemma targetNormSq_apply (w : ℝ → ℝ → ℝ) (t : ℝ) :
    targetNormSq w t = l2Sq (fun x ↦ w x t) + l2Sq (fun x ↦ dx w x t) := rfl

/-- Gain-only perturbed-boundary target norm
`\Psi(w(t)) = w(0, t)^2 + ‖w(t)‖^2 + ‖w_x(t)‖^2`. -/
noncomputable def targetNormSqPbc (w : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  w 0 t ^ 2 + l2Sq (fun x ↦ w x t) + l2Sq (fun x ↦ dx w x t)

lemma targetNormSqPbc_def (w : ℝ → ℝ → ℝ) :
    targetNormSqPbc w =
      fun t ↦ w 0 t ^ 2 + l2Sq (fun x ↦ w x t) + l2Sq (fun x ↦ dx w x t) := rfl

lemma targetNormSqPbc_apply (w : ℝ → ℝ → ℝ) (t : ℝ) :
    targetNormSqPbc w t = w 0 t ^ 2 + l2Sq (fun x ↦ w x t) + l2Sq (fun x ↦ dx w x t) := rfl

/-- Gain-scheduled Volterra backstepping transformation
`w(x, t) = u(x, t) - ∫_0^x k̂(x - y, u(0, t)) u(y, t) dy`. -/
noncomputable def backsteppingTransform (kHat u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  u x t - ∫ y in (0 : ℝ)..x, kHat (x - y) (u 0 t) * u y t

lemma backsteppingTransform_def (kHat u : ℝ → ℝ → ℝ) :
    backsteppingTransform kHat u =
      fun x t ↦ u x t - ∫ y in (0 : ℝ)..x, kHat (x - y) (u 0 t) * u y t := rfl

lemma backsteppingTransform_apply (kHat u : ℝ → ℝ → ℝ) (x t : ℝ) :
    backsteppingTransform kHat u x t =
      u x t - ∫ y in (0 : ℝ)..x, kHat (x - y) (u 0 t) * u y t := rfl

/-- Gain-scheduled boundary feedback law `U(t) = ∫_0^1 k̂(1 - y, u(0, t)) u(y, t) dy`. -/
noncomputable def feedbackControl (kHat u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, kHat (1 - y) (u 0 t) * u y t

lemma feedbackControl_def (kHat u : ℝ → ℝ → ℝ) :
    feedbackControl kHat u =
      fun t ↦ ∫ y in (0 : ℝ)..1, kHat (1 - y) (u 0 t) * u y t := rfl

lemma feedbackControl_apply (kHat u : ℝ → ℝ → ℝ) (t : ℝ) :
    feedbackControl kHat u t = ∫ y in (0 : ℝ)..1, kHat (1 - y) (u 0 t) * u y t := rfl

/-- A classical `C^2([0, 1] × [0, ∞))` solution `u` of the closed-loop hyperbolic PDE with
nonlinear recirculation `β` and gain-scheduled boundary feedback law using kernel `k̂`. -/
def IsClosedLoopPlantSolution (β kHat u : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧
  (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ),
    derivWithin (fun τ ↦ u x τ) (Ici (0 : ℝ)) t = dx u x t + β x (u 0 t) * u 0 t) ∧
  (∀ t ∈ Ici (0 : ℝ), u 1 t = feedbackControl kHat u t)

lemma isClosedLoopPlantSolution_iff {β kHat u : ℝ → ℝ → ℝ} :
    IsClosedLoopPlantSolution β kHat u ↔
      ContDiffOn ℝ 2 (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ),
        derivWithin (fun τ ↦ u x τ) (Ici (0 : ℝ)) t = dx u x t + β x (u 0 t) * u 0 t) ∧
      (∀ t ∈ Ici (0 : ℝ), u 1 t = feedbackControl kHat u t) := Iff.rfl

/-- Kernel approximation error `\tilde{k}(x, ν) = k(x, ν) - k̂(x, ν)`. -/
def kernelErr (k kHat : ℝ → ℝ → ℝ) (x ν : ℝ) : ℝ := k x ν - kHat x ν

lemma kernelErr_def (k kHat : ℝ → ℝ → ℝ) :
    kernelErr k kHat = fun x ν ↦ k x ν - kHat x ν := rfl

@[simp, grind =]
lemma kernelErr_apply (k kHat : ℝ → ℝ → ℝ) (x ν : ℝ) :
    kernelErr k kHat x ν = k x ν - kHat x ν := rfl

/-- Volterra residual `δ(x, ν) = -k̃(x, ν) + ∫_0^x β(x - y, ν) k̃(y, ν) dy`. -/
noncomputable def deltaErr (β k kHat : ℝ → ℝ → ℝ) (x ν : ℝ) : ℝ :=
  -kernelErr k kHat x ν + ∫ y in (0 : ℝ)..x, β (x - y) ν * kernelErr k kHat y ν

lemma deltaErr_def (β k kHat : ℝ → ℝ → ℝ) :
    deltaErr β k kHat =
      fun x ν ↦ -kernelErr k kHat x ν + ∫ y in (0 : ℝ)..x, β (x - y) ν * kernelErr k kHat y ν :=
  rfl

lemma deltaErr_apply (β k kHat : ℝ → ℝ → ℝ) (x ν : ℝ) :
    deltaErr β k kHat x ν =
      -kernelErr k kHat x ν + ∫ y in (0 : ℝ)..x, β (x - y) ν * kernelErr k kHat y ν := rfl

/-- Parameter derivative error `δ_2(x, ν) = -∂_ν k̃(x, ν)` within `[-Bν, Bν]`. -/
noncomputable def delta2Err (Bν : ℝ) (k kHat : ℝ → ℝ → ℝ) (x ν : ℝ) : ℝ :=
  -dnu Bν (kernelErr k kHat) x ν

lemma delta2Err_def (Bν : ℝ) (k kHat : ℝ → ℝ → ℝ) :
    delta2Err Bν k kHat = fun x ν ↦ -dnu Bν (kernelErr k kHat) x ν := rfl

lemma delta2Err_apply (Bν : ℝ) (k kHat : ℝ → ℝ → ℝ) (x ν : ℝ) :
    delta2Err Bν k kHat x ν = -dnu Bν (kernelErr k kHat) x ν := rfl

/-- Target PIDE nonlocal coefficient
`\Omega(x, t) = ∫_0^x (∂_ν k(x - y, w(0, t)) + δ_2(x - y, w(0, t)))
  [w(y, t) + ∫_0^y l̂(y - s, w(0, t)) w(s, t) ds] dy`. -/
noncomputable def omegaTarget (Bν : ℝ) (k kHat lHat w : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x,
    (dnu Bν k (x - y) (w 0 t) + delta2Err Bν k kHat (x - y) (w 0 t)) *
      (w y t + ∫ s in (0 : ℝ)..y, lHat (y - s) (w 0 t) * w s t)

lemma omegaTarget_def (Bν : ℝ) (k kHat lHat w : ℝ → ℝ → ℝ) :
    omegaTarget Bν k kHat lHat w = fun x t ↦
      ∫ y in (0 : ℝ)..x,
        (dnu Bν k (x - y) (w 0 t) + delta2Err Bν k kHat (x - y) (w 0 t)) *
          (w y t + ∫ s in (0 : ℝ)..y, lHat (y - s) (w 0 t) * w s t) := rfl

lemma omegaTarget_apply (Bν : ℝ) (k kHat lHat w : ℝ → ℝ → ℝ) (x t : ℝ) :
    omegaTarget Bν k kHat lHat w x t =
      ∫ y in (0 : ℝ)..x,
        (dnu Bν k (x - y) (w 0 t) + delta2Err Bν k kHat (x - y) (w 0 t)) *
          (w y t + ∫ s in (0 : ℝ)..y, lHat (y - s) (w 0 t) * w s t) := rfl

/-- Boundary perturbation `\Gamma(t)` for the gain-only target system. -/
noncomputable def gammaBoundary (k kHat l w : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  -∫ y in (0 : ℝ)..1,
    kernelErr k kHat (1 - y) (w 0 t) *
      (w y t + ∫ s in (0 : ℝ)..y, l (y - s) (w 0 t) * w s t)

lemma gammaBoundary_def (k kHat l w : ℝ → ℝ → ℝ) :
    gammaBoundary k kHat l w = fun t ↦
      -∫ y in (0 : ℝ)..1,
        kernelErr k kHat (1 - y) (w 0 t) *
          (w y t + ∫ s in (0 : ℝ)..y, l (y - s) (w 0 t) * w s t) := rfl

lemma gammaBoundary_apply (k kHat l w : ℝ → ℝ → ℝ) (t : ℝ) :
    gammaBoundary k kHat l w t =
      -∫ y in (0 : ℝ)..1,
        kernelErr k kHat (1 - y) (w 0 t) *
          (w y t + ∫ s in (0 : ℝ)..y, l (y - s) (w 0 t) * w s t) := rfl

/-- Full-kernel Lyapunov component `V_1(t) = (1/2) ∫_0^1 exp(c x) w(x, t)^2 dx`. -/
noncomputable def lyapV1 (c : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * w x t ^ 2

lemma lyapV1_def (c : ℝ) (w : ℝ → ℝ → ℝ) :
    lyapV1 c w =
      fun t ↦ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * w x t ^ 2 := rfl

lemma lyapV1_apply (c : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) :
    lyapV1 c w t = (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * w x t ^ 2 := rfl

/-- Full-kernel Lyapunov component `V_2(t) = (1/2) ∫_0^1 exp(c x) w_x(x, t)^2 dx`. -/
noncomputable def lyapV2 (c : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * dx w x t ^ 2

lemma lyapV2_def (c : ℝ) (w : ℝ → ℝ → ℝ) :
    lyapV2 c w =
      fun t ↦ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * dx w x t ^ 2 := rfl

lemma lyapV2_apply (c : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) :
    lyapV2 c w t = (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * dx w x t ^ 2 := rfl

/-- Full-kernel $H^1$ Lyapunov function `V(t) = V_1(t) + V_2(t)`. -/
noncomputable def lyapV (c : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  lyapV1 c w t + lyapV2 c w t

lemma lyapV_def (c : ℝ) (w : ℝ → ℝ → ℝ) :
    lyapV c w = fun t ↦ lyapV1 c w t + lyapV2 c w t := rfl

lemma lyapV_apply (c : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) :
    lyapV c w t = lyapV1 c w t + lyapV2 c w t := rfl

/-- Gain-only perturbed-boundary Lyapunov component `V_1(t) = (c/2) ∫_0^1 exp(c x) w(x, t)^2 dx`. -/
noncomputable def lyapVPbc1 (c : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (c / 2) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * w x t ^ 2

lemma lyapVPbc1_def (c : ℝ) (w : ℝ → ℝ → ℝ) :
    lyapVPbc1 c w =
      fun t ↦ (c / 2) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * w x t ^ 2 := rfl

lemma lyapVPbc1_apply (c : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) :
    lyapVPbc1 c w t = (c / 2) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * w x t ^ 2 := rfl

/-- Gain-only perturbed-boundary Lyapunov component
`V_2(t) = (c/2) ∫_0^1 exp(c x) w_x(x, t)^2 dx`. -/
noncomputable def lyapVPbc2 (c : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (c / 2) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * dx w x t ^ 2

lemma lyapVPbc2_def (c : ℝ) (w : ℝ → ℝ → ℝ) :
    lyapVPbc2 c w =
      fun t ↦ (c / 2) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * dx w x t ^ 2 := rfl

lemma lyapVPbc2_apply (c : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) :
    lyapVPbc2 c w t = (c / 2) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * dx w x t ^ 2 := rfl

/-- Gain-only boundary trace Lyapunov component `V_3(t) = (1/8) w(0, t)^2`. -/
noncomputable def lyapVPbc3 (w : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 8 : ℝ) * w 0 t ^ 2

lemma lyapVPbc3_def (w : ℝ → ℝ → ℝ) :
    lyapVPbc3 w = fun t ↦ (1 / 8 : ℝ) * w 0 t ^ 2 := rfl

lemma lyapVPbc3_apply (w : ℝ → ℝ → ℝ) (t : ℝ) :
    lyapVPbc3 w t = (1 / 8 : ℝ) * w 0 t ^ 2 := rfl

/-- Gain-only $H^1$ Lyapunov function `V(t) = V_1(t) + V_2(t) + V_3(t)`. -/
noncomputable def lyapVPbc (c : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  lyapVPbc1 c w t + lyapVPbc2 c w t + lyapVPbc3 w t

lemma lyapVPbc_def (c : ℝ) (w : ℝ → ℝ → ℝ) :
    lyapVPbc c w = fun t ↦ lyapVPbc1 c w t + lyapVPbc2 c w t + lyapVPbc3 w t := rfl

lemma lyapVPbc_apply (c : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) :
    lyapVPbc c w t = lyapVPbc1 c w t + lyapVPbc2 c w t + lyapVPbc3 w t := rfl

end NormsAndSystems

/-! ### 3. Admissible Gain Classes, Sup Norms, and DeepONet Kernel Evaluator -/

section AdmissibleClasses

/-- Global $C^1([0, 1] \times \mathbb{R})$ regularity of a recirculation coefficient `β`. -/
def HasGlobalC1Regularity (β : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (Function.uncurry β) (Icc (0 : ℝ) 1 ×ˢ univ)

lemma hasGlobalC1Regularity_iff {β : ℝ → ℝ → ℝ} :
    HasGlobalC1Regularity β ↔
      ContDiffOn ℝ 1 (Function.uncurry β) (Icc (0 : ℝ) 1 ×ˢ univ) := Iff.rfl

/-- Rectangular $C^{1,1}$ regularity on `[0, 1] × [-Bν, Bν]`: `β`, `∂_x β`, `∂_ν β`, and
`∂_ν ∂_x β` all exist and are jointly continuous on `[0, 1] × [-Bν, Bν]`. -/
def HasRectC11Regularity (Bν : ℝ) (β : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry β) (domainRect Bν) ∧
  ContinuousOn (Function.uncurry (dx β)) (domainRect Bν) ∧
  ContinuousOn (Function.uncurry (dnu Bν β)) (domainRect Bν) ∧
  ContinuousOn (Function.uncurry (dxnu Bν β)) (domainRect Bν) ∧
  (∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
    HasDerivWithinAt (fun ξ ↦ β ξ ν) (dx β x ν) (Icc (0 : ℝ) 1) x) ∧
  (∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
    HasDerivWithinAt (fun η ↦ β x η) (dnu Bν β x ν) (Icc (-Bν) Bν) ν) ∧
  (∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
    HasDerivWithinAt (fun η ↦ dx β x η) (dxnu Bν β x ν) (Icc (-Bν) Bν) ν)

lemma hasRectC11Regularity_iff {Bν : ℝ} {β : ℝ → ℝ → ℝ} :
    HasRectC11Regularity Bν β ↔
      ContinuousOn (Function.uncurry β) (domainRect Bν) ∧
      ContinuousOn (Function.uncurry (dx β)) (domainRect Bν) ∧
      ContinuousOn (Function.uncurry (dnu Bν β)) (domainRect Bν) ∧
      ContinuousOn (Function.uncurry (dxnu Bν β)) (domainRect Bν) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
        HasDerivWithinAt (fun ξ ↦ β ξ ν) (dx β x ν) (Icc (0 : ℝ) 1) x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
        HasDerivWithinAt (fun η ↦ β x η) (dnu Bν β x ν) (Icc (-Bν) Bν) ν) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
        HasDerivWithinAt (fun η ↦ dx β x η) (dxnu Bν β x ν) (Icc (-Bν) Bν) ν) := Iff.rfl

/-- Uniform rectangular bounds `|β| ≤ Bβ`, `|∂_ν β| ≤ Bβν`, `|∂_x β| ≤ Bβx`,
`|∂_ν ∂_x β| ≤ Bβxν` on `[0, 1] × [-Bν, Bν]` together with `HasRectC11Regularity Bν β`. -/
def HasRectC11Bounds (Bν Bβ Bβν Bβx Bβxν : ℝ) (β : ℝ → ℝ → ℝ) : Prop :=
  HasRectC11Regularity Bν β ∧
  ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
    |β x ν| ≤ Bβ ∧ |dnu Bν β x ν| ≤ Bβν ∧ |dx β x ν| ≤ Bβx ∧ |dxnu Bν β x ν| ≤ Bβxν

lemma hasRectC11Bounds_iff {Bν Bβ Bβν Bβx Bβxν : ℝ} {β : ℝ → ℝ → ℝ} :
    HasRectC11Bounds Bν Bβ Bβν Bβx Bβxν β ↔
      HasRectC11Regularity Bν β ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
        |β x ν| ≤ Bβ ∧ |dnu Bν β x ν| ≤ Bβν ∧ |dx β x ν| ≤ Bβx ∧ |dxnu Bν β x ν| ≤ Bβxν :=
  Iff.rfl

/-- Euclidean `K`-Lipschitz condition for a function `f : ℝ → ℝ → ℝ` on `[0, 1] × [-Bν, Bν]`. -/
def IsLipschitzOnRect (K Bν : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ x₁ ∈ Icc (0 : ℝ) 1, ∀ ν₁ ∈ Icc (-Bν) Bν,
  ∀ x₂ ∈ Icc (0 : ℝ) 1, ∀ ν₂ ∈ Icc (-Bν) Bν,
    |f x₁ ν₁ - f x₂ ν₂| ≤ K * dist (rectPt2 x₁ ν₁) (rectPt2 x₂ ν₂)

@[simp, grind =]
lemma isLipschitzOnRect_iff {K Bν : ℝ} {f : ℝ → ℝ → ℝ} :
    IsLipschitzOnRect K Bν f ↔
      ∀ x₁ ∈ Icc (0 : ℝ) 1, ∀ ν₁ ∈ Icc (-Bν) Bν,
      ∀ x₂ ∈ Icc (0 : ℝ) 1, ∀ ν₂ ∈ Icc (-Bν) Bν,
        |f x₁ ν₁ - f x₂ ν₂| ≤ K * dist (rectPt2 x₁ ν₁) (rectPt2 x₂ ν₂) := Iff.rfl

/-- Closed full-kernel admissible class `H(K, Bν, B̆)`: `β`, `∂_ν β`, `∂_x β`, and `∂_ν ∂_x β`
all satisfy the uniform rectangular bounds `(Bβ, Bβν, Bβx, Bβxν)` and are `K`-Lipschitz on
`[0, 1] × [-Bν, Bν]`. -/
def IsAdmissibleGainFull (K Bν Bβ Bβν Bβx Bβxν : ℝ) (β : ℝ → ℝ → ℝ) : Prop :=
  HasRectC11Bounds Bν Bβ Bβν Bβx Bβxν β ∧
  IsLipschitzOnRect K Bν β ∧
  IsLipschitzOnRect K Bν (dnu Bν β) ∧
  IsLipschitzOnRect K Bν (dx β) ∧
  IsLipschitzOnRect K Bν (dxnu Bν β)

lemma isAdmissibleGainFull_iff {K Bν Bβ Bβν Bβx Bβxν : ℝ} {β : ℝ → ℝ → ℝ} :
    IsAdmissibleGainFull K Bν Bβ Bβν Bβx Bβxν β ↔
      HasRectC11Bounds Bν Bβ Bβν Bβx Bβxν β ∧
      IsLipschitzOnRect K Bν β ∧
      IsLipschitzOnRect K Bν (dnu Bν β) ∧
      IsLipschitzOnRect K Bν (dx β) ∧
      IsLipschitzOnRect K Bν (dxnu Bν β) := Iff.rfl

/-- Strict-bound full-kernel admissible class `H` from the operator definition: some common
Lipschitz constant `K > 0` holds for `(β, β_ν, β_x, β_{xν})` with strict rectangular sup-norm
bounds `< B_*`. -/
def IsStrictAdmissibleGainFull (Bν Bβ Bβν Bβx Bβxν : ℝ) (β : ℝ → ℝ → ℝ) : Prop :=
  ∃ K > 0, IsAdmissibleGainFull K Bν Bβ Bβν Bβx Bβxν β ∧
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      |β x ν| < Bβ ∧ |dnu Bν β x ν| < Bβν ∧ |dx β x ν| < Bβx ∧ |dxnu Bν β x ν| < Bβxν

lemma isStrictAdmissibleGainFull_iff {Bν Bβ Bβν Bβx Bβxν : ℝ} {β : ℝ → ℝ → ℝ} :
    IsStrictAdmissibleGainFull Bν Bβ Bβν Bβx Bβxν β ↔
      ∃ K > 0, IsAdmissibleGainFull K Bν Bβ Bβν Bβx Bβxν β ∧
        ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
          |β x ν| < Bβ ∧ |dnu Bν β x ν| < Bβν ∧ |dx β x ν| < Bβx ∧
          |dxnu Bν β x ν| < Bβxν := Iff.rfl

/-- Gain-only admissible class `H_weak(K, Bν, B̆)`: `β`, `∂_ν β`, `∂_x β`, and `∂_ν ∂_x β` satisfy
the uniform rectangular bounds `(Bβ, Bβν, Bβx, Bβxν)` and `β, ∂_ν β` are `K`-Lipschitz on
`[0, 1] × [-Bν, Bν]`. -/
def IsAdmissibleGainWeak (K Bν Bβ Bβν Bβx Bβxν : ℝ) (β : ℝ → ℝ → ℝ) : Prop :=
  HasRectC11Bounds Bν Bβ Bβν Bβx Bβxν β ∧
  IsLipschitzOnRect K Bν β ∧
  IsLipschitzOnRect K Bν (dnu Bν β)

lemma isAdmissibleGainWeak_iff {K Bν Bβ Bβν Bβx Bβxν : ℝ} {β : ℝ → ℝ → ℝ} :
    IsAdmissibleGainWeak K Bν Bβ Bβν Bβx Bβxν β ↔
      HasRectC11Bounds Bν Bβ Bβν Bβx Bβxν β ∧
      IsLipschitzOnRect K Bν β ∧
      IsLipschitzOnRect K Bν (dnu Bν β) := Iff.rfl

/-- Supremum norm `‖f‖_{∞, [0, 1] × [-Bν, Bν]}` of `|f|` over `[0, 1] × [-Bν, Bν]`. -/
noncomputable def rectSupNorm (Bν : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ |f p.1 p.2|) '' domainRect Bν)

lemma rectSupNorm_def (Bν : ℝ) (f : ℝ → ℝ → ℝ) :
    rectSupNorm Bν f = sSup ((fun p : ℝ × ℝ ↦ |f p.1 p.2|) '' domainRect Bν) := rfl

/-- The $H$-norm `‖β‖_H = ‖β‖_∞ + ‖β_ν‖_∞ + ‖β_x‖_∞ + ‖β_{xν}‖_∞` on `[0, 1] × [-Bν, Bν]`. -/
noncomputable def gainHNorm (Bν : ℝ) (β : ℝ → ℝ → ℝ) : ℝ :=
  rectSupNorm Bν β + rectSupNorm Bν (dnu Bν β) +
    rectSupNorm Bν (dx β) + rectSupNorm Bν (dxnu Bν β)

lemma gainHNorm_def (Bν : ℝ) (β : ℝ → ℝ → ℝ) :
    gainHNorm Bν β =
      rectSupNorm Bν β + rectSupNorm Bν (dnu Bν β) +
        rectSupNorm Bν (dx β) + rectSupNorm Bν (dxnu Bν β) := rfl

/-- Evaluation of a scalar `Real.tanh`-activated `DeepONet` kernel approximator
`\hat{\mathcal{K}}(\beta)(x, \nu)` using `m` sensor locations. -/
noncomputable def evalDeepONetKernel {m p : ℕ}
    (sensors : Fin m → EuclideanSpace ℝ (Fin 2))
    (D : DeepOperator.DeepONet (m * 1) 2 1 p)
    (β : ℝ → ℝ → ℝ) (x ν : ℝ) : ℝ :=
  let enc := DeepOperator.sensorEncode sensors
    (fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![β (z 0) (z 1)])
  D.evalScalar Real.tanh enc (rectPt2 x ν)

lemma evalDeepONetKernel_apply {m p : ℕ}
    (sensors : Fin m → EuclideanSpace ℝ (Fin 2))
    (D : DeepOperator.DeepONet (m * 1) 2 1 p)
    (β : ℝ → ℝ → ℝ) (x ν : ℝ) :
    evalDeepONetKernel sensors D β x ν =
      D.evalScalar Real.tanh
        (DeepOperator.sensorEncode sensors
          (fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![β (z 0) (z 1)]))
        (rectPt2 x ν) := rfl

end AdmissibleClasses

/-! ### 4. Basic `rectSupNorm` and `l2Sq` API -/

section BasicAPI

lemma l2Sq_nonneg (g : ℝ → ℝ) : 0 ≤ l2Sq g := by
  rw [l2Sq_apply]
  exact intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ sq_nonneg (g x)

lemma l2Norm_sq (g : ℝ → ℝ) : l2Norm g ^ 2 = l2Sq g := by
  rw [l2Norm_apply, Real.sq_sqrt (l2Sq_nonneg g)]

lemma rectSupNorm_nonneg {Bν : ℝ} (hBν : 0 ≤ Bν) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (domainRect Bν)) :
    0 ≤ rectSupNorm Bν f := by
  rw [rectSupNorm_def]
  have hne : ((0 : ℝ), (0 : ℝ)) ∈ domainRect Bν := by
    simp [domainRect_def, hBν]
  have hcomp : IsCompact (domainRect Bν) := isCompact_Icc.prod isCompact_Icc
  have himg_comp : IsCompact ((fun p : ℝ × ℝ ↦ |f p.1 p.2|) '' domainRect Bν) :=
    hcomp.image_of_continuousOn ((continuous_abs.comp_continuousOn hf))
  exact le_trans (abs_nonneg (f 0 0))
    (le_csSup himg_comp.bddAbove ⟨(0, 0), hne, rfl⟩)

lemma abs_le_rectSupNorm {Bν : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (domainRect Bν))
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    |f x ν| ≤ rectSupNorm Bν f := by
  rw [rectSupNorm_def]
  have hcomp : IsCompact (domainRect Bν) := isCompact_Icc.prod isCompact_Icc
  have himg_comp : IsCompact ((fun p : ℝ × ℝ ↦ |f p.1 p.2|) '' domainRect Bν) :=
    hcomp.image_of_continuousOn (continuous_abs.comp_continuousOn hf)
  exact le_csSup himg_comp.bddAbove ⟨(x, ν), ⟨hx, hν⟩, rfl⟩

lemma rectSupNorm_le {Bν M : ℝ} (hBν : 0 ≤ Bν) {f : ℝ → ℝ → ℝ}
    (hbd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |f x ν| ≤ M) :
    rectSupNorm Bν f ≤ M := by
  rw [rectSupNorm_def]
  refine csSup_le ⟨|f 0 0|, (0, 0), by simp [domainRect_def, hBν], rfl⟩ ?_
  rintro _ ⟨⟨x, ν⟩, ⟨hx, hν⟩, rfl⟩
  exact hbd x hx ν hν

lemma rectSupNorm_sub_le {Bν : ℝ} (hBν : 0 ≤ Bν) {f g : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (domainRect Bν))
    (hg : ContinuousOn (Function.uncurry g) (domainRect Bν)) :
    rectSupNorm Bν (fun x ν ↦ f x ν - g x ν) ≤ rectSupNorm Bν f + rectSupNorm Bν g := by
  refine rectSupNorm_le hBν fun x hx ν hν ↦ ?_
  exact (abs_sub _ _).trans
    (add_le_add (abs_le_rectSupNorm hf hx hν) (abs_le_rectSupNorm hg hx hν))

end BasicAPI

end Papers.arxiv_2401_02511
