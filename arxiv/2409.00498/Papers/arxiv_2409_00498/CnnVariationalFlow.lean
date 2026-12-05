module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wanyu Bian,
"An Optimal Control Approach for Inverse Problems with Deep Learnable Regularizers",
arXiv:2409.00498 (v1), https://arxiv.org/abs/2409.00498.
Original paper copyright (c) 2024 Wanyu Bian, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2409_00498.Regularizer
public import Papers.arxiv_2409_00498.TimeDiscretization

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# End-to-End CNN Variational Gradient Flow, Discrete Back-Propagation, and Optimal Weights

This module connects the concrete bias-free $(m + 2)$-layer $3 \times 3$ SiLU convolutional neural
network `logCosh` regularizer (`Regularizer.lean`) to the variational inverse problem, continuous
gradient-flow reconstruction dynamics (`VariationalFlow.lean`), explicit forward Euler time
discretization and discrete Pontryagin back-propagation (`TimeDiscretization.lean`), and coercive
global existence of optimal CNN parameters for Wanyu Bian, *An Optimal Control Approach for Inverse
Problems with Deep Learnable Regularizers* (`arXiv:2409.00498v1`). All declarations and proofs are
established under standard Lean axioms.

## Main declarations

* **Concrete CNN variational energy and smooth globally state-Lipschitz drift**:
  `cnnVariationalEnergy`, `cnnVariationalEnergy_nonneg`,
  `cnnVariationalEnergy_zero_image`, `contDiff_cnnVariationalEnergy`,
  `hasGradientAt_cnnVariationalEnergy_state`,
  `gradient_cnnVariationalEnergy_state`, `cnnGradientFlowField`,
  `contDiff_cnnGradientFlowField`,
  `cnnGradientFlowField_eq_neg_adjoint_add`,
  `exists_lipschitz_cnnGradientFlowField`.
* **Global CNN gradient-flow trajectory, dissipation, parameter continuity, and Euler limit**:
  `cnnStateTraj`, `continuous_cnnStateTraj`,
  `hasDerivAt_cnnStateTraj`, `existsUnique_cnnStateTraj_global`,
  `existsUnique_cnnStateTraj_on_Icc`, `cnnStateTraj_eq_const_iff`,
  `cnnVariationalEnergy_sub_eq_neg_integral`,
  `cnnVariationalEnergy_le_of_le`,
  `cnnVariationalEnergy_terminal_le_initial`,
  `cnnVariationalEnergy_eq_initial_iff`,
  `cnnVariationalEnergy_eq_initial_iff_forall_Icc`,
  `cnnVariationalEnergy_lt_initial_iff`,
  `tendsto_eulerForwardTraj_cnnStateTraj`,
  `tendstoUniformlyOn_cnnStateTraj_param`,
  `continuous_cnnStateTraj_param`.
* **Unconditional discrete CNN back-propagation and coercive optimal CNN parameter existence**:
  `hasGradientAt_discreteControlCost_cnnGradientFlowField`,
  `gradient_discreteControlCost_cnnGradientFlowField`,
  `frozenBackwardSweep_cnnGradientFlowField_eq_gradient_descent`,
  `cnnParamControlCost`, `continuous_cnnParamControlCost`,
  `exists_isMinOn_compact_cnnParamControlCost`,
  `exists_isMinOn_cnnParamControlCost`,
  `exists_isMinOn_cnnParamControlCost_weightDecay`,
  `exists_isMinOn_univ_cnnParamControlCost_weightDecay`.
* **Non-degenerate 3-layer 2D image reconstruction and optimal-control benchmark**:
  `exists_threeLayer_cnn_strict_dissipation_and_optimal_weights`.

## Source correspondence

Corresponds to `ref.tex` (`arXiv:2409.00498v1`):
* Section 2, `(ODE)`, and problem `(P)`
  (lines 138–160) instantiated on Section 5, `\label{eq:g}` (lines 299–315):
  `cnnVariationalEnergy`, `gradient_cnnVariationalEnergy_state`, `cnnGradientFlowField`,
  `exists_lipschitz_cnnGradientFlowField`, `cnnStateTraj`, `existsUnique_cnnStateTraj_global`,
  `existsUnique_cnnStateTraj_on_Icc`, `cnnVariationalEnergy_sub_eq_neg_integral`,
  `cnnVariationalEnergy_le_of_le`, `cnnVariationalEnergy_eq_initial_iff`,
  `tendstoUniformlyOn_cnnStateTraj_param`, `continuous_cnnStateTraj_param`,
  `cnnParamControlCost`, `continuous_cnnParamControlCost`,
  `exists_isMinOn_cnnParamControlCost`, `exists_isMinOn_cnnParamControlCost_weightDecay`.
* Section 4.1, `\label{eq:gradient_ascend}` (lines 204–209), Section 4.2,
  `\label{eq:augmented_reverse_state}` (lines 239–245), and Section 4.4, `\label{alg:discretized}`
  (lines 275–297) instantiated on Section 5, `\label{eq:g}`:
  `tendsto_eulerForwardTraj_cnnStateTraj`,
  `hasGradientAt_discreteControlCost_cnnGradientFlowField`,
  `gradient_discreteControlCost_cnnGradientFlowField`,
  `frozenBackwardSweep_cnnGradientFlowField_eq_gradient_descent`,
  `exists_threeLayer_cnn_strict_dissipation_and_optimal_weights`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_00498

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped ContDiff NNReal

/-! ### 1. Concrete CNN Variational Energy and Smooth State-Lipschitz Gradient-Flow Field -/

section CnnVariationalEnergyNormed

variable {H W d m : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Variational inverse-problem energy `(1 / 2) * ‖A x - b‖ ^ 2 + lam * cnnRegularizer x θ` on
single-channel `H × W` images `FeatureMap H W 1` combining quadratic linear-measurement fidelity
with the `(m + 2)`-layer `3 × 3` SiLU-CNN `logCosh` regularizer. -/
noncomputable def cnnVariationalEnergy (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ)
    (x : FeatureMap H W 1) (θ : CnnWeights d m) : ℝ :=
  variationalEnergy (quadraticFidelity A) cnnRegularizer b lam x θ

theorem cnnVariationalEnergy_def (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ) :
    cnnVariationalEnergy (d := d) (m := m) A b lam =
      variationalEnergy (quadraticFidelity A) cnnRegularizer b lam := rfl

@[simp, grind =]
theorem cnnVariationalEnergy_apply (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ)
    (x : FeatureMap H W 1) (θ : CnnWeights d m) :
    cnnVariationalEnergy A b lam x θ = quadraticFidelity A x b + lam * cnnRegularizer x θ := rfl

/-- For any nonnegative regularization weight `0 ≤ lam`, `cnnVariationalEnergy` is nonnegative
everywhere. -/
theorem cnnVariationalEnergy_nonneg (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) {lam : ℝ}
    (hlam : 0 ≤ lam) (x : FeatureMap H W 1) (θ : CnnWeights d m) :
    0 ≤ cnnVariationalEnergy A b lam x θ :=
  variationalEnergy_nonneg (quadraticFidelity_nonneg A x b) hlam (cnnRegularizer_nonneg x θ)

/-- At the zero image `x = 0`, the CNN regularizer vanishes and `cnnVariationalEnergy` reduces to
`quadraticFidelity A 0 b`. -/
theorem cnnVariationalEnergy_zero_image (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ)
    (θ : CnnWeights d m) :
    cnnVariationalEnergy A b lam 0 θ = quadraticFidelity A 0 b := by
  rw [cnnVariationalEnergy_apply, cnnRegularizer_zero_left, mul_zero, add_zero]

/-- Negative state-gradient drift `f(x, θ) = -∇_x E_CNN(x; θ)` governing the continuous CNN
variational gradient flow on `FeatureMap H W 1`. -/
noncomputable def cnnGradientFlowField (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ) :
    FeatureMap H W 1 × CnnWeights d m → FeatureMap H W 1 :=
  gradientFlowField (cnnVariationalEnergy A b lam)

theorem cnnGradientFlowField_def (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ) :
    cnnGradientFlowField (d := d) (m := m) A b lam =
      gradientFlowField (cnnVariationalEnergy A b lam) := rfl

@[simp, grind =]
theorem cnnGradientFlowField_apply (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ)
    (p : FeatureMap H W 1 × CnnWeights d m) :
    cnnGradientFlowField A b lam p =
      -gradient (fun y ↦ cnnVariationalEnergy A b lam y p.2) p.1 := rfl

end CnnVariationalEnergyNormed

section CnnVariationalEnergyInner

variable {H W d m : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Joint `C^∞` smoothness of `cnnVariationalEnergy A b lam` in the image state and CNN weights on
`FeatureMap H W 1 × CnnWeights d m`. -/
theorem contDiff_cnnVariationalEnergy (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ) :
    ContDiff ℝ ∞
      (fun p : FeatureMap H W 1 × CnnWeights d m ↦ cnnVariationalEnergy A b lam p.1 p.2) :=
  contDiff_variationalEnergy (contDiff_quadraticFidelity A b) contDiff_cnnRegularizer

/-- State `C^∞` smoothness of `x ↦ cnnVariationalEnergy A b lam x θ` for fixed CNN weights `θ`. -/
theorem contDiff_cnnVariationalEnergy_state (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ)
    (θ : CnnWeights d m) :
    ContDiff ℝ ∞ (fun x : FeatureMap H W 1 ↦ cnnVariationalEnergy A b lam x θ) :=
  (contDiff_cnnVariationalEnergy A b lam).comp (contDiff_id.prodMk contDiff_const)

/-- Joint `C^∞` smoothness of `cnnGradientFlowField A b lam` on
`FeatureMap H W 1 × CnnWeights d m`. -/
theorem contDiff_cnnGradientFlowField (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ) :
    ContDiff ℝ ∞ (cnnGradientFlowField (d := d) (m := m) A b lam) := by
  have hE : ContDiff ℝ (∞ + 1)
      (fun p : FeatureMap H W 1 × CnnWeights d m ↦ cnnVariationalEnergy A b lam p.1 p.2) :=
    contDiff_cnnVariationalEnergy A b lam
  exact contDiff_gradientFlowField hE

end CnnVariationalEnergyInner

section CnnVariationalEnergyHilbert

variable {H W d m : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma differentiableAt_cnnRegularizer_state (x : FeatureMap H W 1) (θ : CnnWeights d m) :
    DifferentiableAt ℝ (fun y ↦ cnnRegularizer y θ) x :=
  ((contDiff_cnnRegularizer.comp (contDiff_id.prodMk contDiff_const)).differentiable
    (by decide)) x

/-- Explicit Hilbert state `HasGradientAt` witness for `cnnVariationalEnergy`:
`∇_x E_CNN(x; θ) = A* (A x - b) + lam • ∇_x R_CNN(x; θ)`. -/
theorem hasGradientAt_cnnVariationalEnergy_state (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ)
    (x : FeatureMap H W 1) (θ : CnnWeights d m) :
    HasGradientAt (fun y ↦ cnnVariationalEnergy A b lam y θ)
      (A.adjoint (A x - b) + lam • gradient (fun y ↦ cnnRegularizer y θ) x) x :=
  hasGradientAt_variationalEnergy_state b lam (hasGradientAt_quadraticFidelity A b x)
    (differentiableAt_cnnRegularizer_state x θ).hasGradientAt

/-- Explicit Hilbert state-gradient formula for `cnnVariationalEnergy`:
`∇_x E_CNN(x; θ) = A* (A x - b) + lam • ∇_x R_CNN(x; θ)`. -/
theorem gradient_cnnVariationalEnergy_state (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ)
    (x : FeatureMap H W 1) (θ : CnnWeights d m) :
    gradient (fun y ↦ cnnVariationalEnergy A b lam y θ) x =
      A.adjoint (A x - b) + lam • gradient (fun y ↦ cnnRegularizer y θ) x :=
  (hasGradientAt_cnnVariationalEnergy_state A b lam x θ).gradient

/-- Explicit Hilbert formula for the CNN gradient-flow vector field:
`cnnGradientFlowField A b lam (x, θ) = -(A* (A x - b) + lam • ∇_x R_CNN(x; θ))`. -/
theorem cnnGradientFlowField_eq_neg_adjoint_add (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ)
    (x : FeatureMap H W 1) (θ : CnnWeights d m) :
    cnnGradientFlowField A b lam (x, θ) =
      -(A.adjoint (A x - b) + lam • gradient (fun y ↦ cnnRegularizer y θ) x) := by
  rw [cnnGradientFlowField_apply, gradient_cnnVariationalEnergy_state]

/-- **Unconditional global state-Lipschitzness of the CNN gradient-flow drift**: for every bounded
linear forward operator `A`, measurement `b`, weight `lam`, and CNN parameter vector `θ`, the map
`x ↦ cnnGradientFlowField A b lam (x, θ)` is globally Lipschitz on `FeatureMap H W 1`. -/
theorem exists_lipschitz_cnnGradientFlowField (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ)
    (θ : CnnWeights d m) :
    ∃ L : ℝ, ∀ x₁ x₂ : FeatureMap H W 1,
      ‖cnnGradientFlowField A b lam (x₁, θ) - cnnGradientFlowField A b lam (x₂, θ)‖ ≤
        L * ‖x₁ - x₂‖ := by
  obtain ⟨LR, _, hLR⟩ := exists_lipschitz_gradient_cnnRegularizer (H := H) (W := W) θ
  refine ⟨‖A‖ ^ 2 + |lam| * LR, fun x₁ x₂ ↦ ?_⟩
  have hgrad (z : FeatureMap H W 1) : cnnGradientFlowField A b lam (z, θ) =
      -(gradient (fun y ↦ quadraticFidelity A y b) z +
        lam • gradient (fun y ↦ cnnRegularizer y θ) z) := by
    rw [cnnGradientFlowField_apply, cnnVariationalEnergy_def,
      gradient_variationalEnergy_state b lam
        (hasGradientAt_quadraticFidelity A b z).differentiableAt
        (differentiableAt_cnnRegularizer_state z θ)]
  let dQ := gradient (fun y ↦ quadraticFidelity A y b) x₁ -
    gradient (fun y ↦ quadraticFidelity A y b) x₂
  let dR := gradient (fun y ↦ cnnRegularizer y θ) x₁ - gradient (fun y ↦ cnnRegularizer y θ) x₂
  have hrew : cnnGradientFlowField A b lam (x₁, θ) - cnnGradientFlowField A b lam (x₂, θ) =
      -dQ - lam • dR := by
    rw [hgrad x₁, hgrad x₂]
    simp only [dQ, dR, smul_sub]
    abel
  rw [hrew]
  calc
    ‖-dQ - lam • dR‖ ≤ ‖-dQ‖ + ‖lam • dR‖ := norm_sub_le _ _
    _ = ‖dQ‖ + |lam| * ‖dR‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
    _ ≤ ‖A‖ ^ 2 * ‖x₁ - x₂‖ + |lam| * (LR * ‖x₁ - x₂‖) :=
        add_le_add (norm_gradient_quadraticFidelity_sub_le A b x₁ x₂)
          (mul_le_mul_of_nonneg_left (hLR x₁ x₂) (abs_nonneg lam))
    _ = (‖A‖ ^ 2 + |lam| * LR) * ‖x₁ - x₂‖ := by ring

end CnnVariationalEnergyHilbert

/-! ### 2. Global CNN Reconstruction Gradient Flow, Dissipation, Parameter Continuity, and Euler -/

section CnnStateFlow

variable {H W d m : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Global continuous-time CNN image reconstruction trajectory `t ↦ x(t)` on all of `ℝ` solving
`x(0) = x₀` and `x'(t) = -∇_x E_CNN(x(t); θ)`, defined unconditionally via
`exists_lipschitz_cnnGradientFlowField`. -/
noncomputable def cnnStateTraj (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ)
    (θ : CnnWeights d m) (x₀ : FeatureMap H W 1) : ℝ → FeatureMap H W 1 :=
  gradientFlowTraj (cnnVariationalEnergy A b lam) θ
    (exists_lipschitz_cnnGradientFlowField A b lam θ) x₀

theorem cnnStateTraj_def (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ) (θ : CnnWeights d m)
    (x₀ : FeatureMap H W 1) :
    cnnStateTraj A b lam θ x₀ =
      gradientFlowTraj (cnnVariationalEnergy A b lam) θ
        (exists_lipschitz_cnnGradientFlowField A b lam θ) x₀ := rfl

@[simp, grind =]
theorem cnnStateTraj_zero (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ) (θ : CnnWeights d m)
    (x₀ : FeatureMap H W 1) :
    cnnStateTraj A b lam θ x₀ 0 = x₀ :=
  gradientFlowTraj_zero _ _ _ x₀

/-- Integral equation satisfied by `cnnStateTraj` at every time `t : ℝ`. -/
theorem cnnStateTraj_eq_integral (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ)
    (θ : CnnWeights d m) (x₀ : FeatureMap H W 1) (t : ℝ) :
    cnnStateTraj A b lam θ x₀ t =
      x₀ + ∫ s in (0 : ℝ)..t, cnnGradientFlowField A b lam (cnnStateTraj A b lam θ x₀ s, θ) :=
  gradientFlowTraj_eq_integral _ _ _ x₀ t

/-- Continuity in time of the global CNN reconstruction trajectory `cnnStateTraj`. -/
theorem continuous_cnnStateTraj (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ)
    (θ : CnnWeights d m) (x₀ : FeatureMap H W 1) :
    Continuous (cnnStateTraj A b lam θ x₀) :=
  continuous_gradientFlowTraj _ _ _ x₀

/-- At every time `t : ℝ`, `cnnStateTraj` solves
`x'(t) = cnnGradientFlowField A b lam (x(t), θ)`. -/
theorem hasDerivAt_cnnStateTraj (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ)
    (θ : CnnWeights d m) (x₀ : FeatureMap H W 1) (t : ℝ) :
    HasDerivAt (cnnStateTraj A b lam θ x₀)
      (cnnGradientFlowField A b lam (cnnStateTraj A b lam θ x₀ t, θ)) t :=
  hasDerivAt_gradientFlowTraj _ _ _ x₀ t

/-- Any global solution of `γ(0) = x₀` and `γ'(t) = cnnGradientFlowField A b lam (γ(t), θ)` on `ℝ`
coincides with `cnnStateTraj A b lam θ x₀`. -/
theorem eq_cnnStateTraj (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ) (θ : CnnWeights d m)
    {x₀ : FeatureMap H W 1} {γ : ℝ → FeatureMap H W 1} (hγ₀ : γ 0 = x₀)
    (hγ : ∀ t : ℝ, HasDerivAt γ (cnnGradientFlowField A b lam (γ t, θ)) t) :
    γ = cnnStateTraj A b lam θ x₀ :=
  eq_gradientFlowTraj (exists_lipschitz_cnnGradientFlowField A b lam θ) hγ₀ hγ

/-- Unconditional global existence and uniqueness on `ℝ` for the CNN variational gradient-flow
initial value problem `γ(0) = x₀`, `γ'(t) = cnnGradientFlowField A b lam (γ(t), θ)`. -/
theorem existsUnique_cnnStateTraj_global (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ)
    (θ : CnnWeights d m) (x₀ : FeatureMap H W 1) :
    ∃! γ : ℝ → FeatureMap H W 1, γ 0 = x₀ ∧
      ∀ t : ℝ, HasDerivAt γ (cnnGradientFlowField A b lam (γ t, θ)) t :=
  existsUnique_gradientFlow_global (exists_lipschitz_cnnGradientFlowField A b lam θ) x₀

/-- Unconditional existence and `Set.EqOn`-uniqueness on `[0, T]` for the CNN variational
gradient-flow initial value problem. -/
theorem existsUnique_cnnStateTraj_on_Icc (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ)
    (θ : CnnWeights d m) (T : ℝ) (x₀ : FeatureMap H W 1) :
    ∃ γ : ℝ → FeatureMap H W 1,
      (γ 0 = x₀ ∧ ∀ t ∈ Icc 0 T, HasDerivAt γ (cnnGradientFlowField A b lam (γ t, θ)) t) ∧
      ∀ γ₂ : ℝ → FeatureMap H W 1, γ₂ 0 = x₀ →
        (∀ t ∈ Icc 0 T, HasDerivAt γ₂ (cnnGradientFlowField A b lam (γ₂ t, θ)) t) →
        EqOn γ₂ γ (Icc 0 T) :=
  existsUnique_gradientFlow_on_Icc T (exists_lipschitz_cnnGradientFlowField A b lam θ) x₀

/-- The CNN reconstruction trajectory is stationary (`∀ t, x(t) = x₀`) if and only if `x₀` is a
critical point of `y ↦ cnnVariationalEnergy A b lam y θ`. -/
theorem cnnStateTraj_eq_const_iff (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ)
    (θ : CnnWeights d m) (x₀ : FeatureMap H W 1) :
    (∀ t : ℝ, cnnStateTraj A b lam θ x₀ t = x₀) ↔
      gradient (fun y ↦ cnnVariationalEnergy A b lam y θ) x₀ = 0 := by
  constructor
  · intro hconst
    have hd₀ : HasDerivAt (cnnStateTraj A b lam θ x₀) 0 0 := by
      simpa only [funext hconst] using hasDerivAt_const (0 : ℝ) x₀
    have hd₁ := hasDerivAt_cnnStateTraj A b lam θ x₀ 0
    rw [cnnStateTraj_zero] at hd₁
    have hzero : cnnGradientFlowField A b lam (x₀, θ) = 0 := hd₁.unique hd₀
    rwa [cnnGradientFlowField_apply, neg_eq_zero] at hzero
  · intro hgrad t
    have hconst : (fun _ : ℝ ↦ x₀) = cnnStateTraj A b lam θ x₀ := by
      refine eq_cnnStateTraj A b lam θ rfl fun s ↦ ?_
      rw [cnnGradientFlowField_apply, hgrad, neg_zero]
      exact hasDerivAt_const s x₀
    exact (congrFun hconst t).symm

/-- Exact integral energy dissipation identity along `cnnStateTraj` on `[0, T]` (`0 ≤ T`):
`E(x(T); θ) - E(x₀; θ) = -∫ t in 0..T, ‖∇_x E(x(t); θ)‖ ^ 2`. -/
theorem cnnVariationalEnergy_sub_eq_neg_integral (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ)
    (θ : CnnWeights d m) (x₀ : FeatureMap H W 1) {T : ℝ} (hT : 0 ≤ T) :
    cnnVariationalEnergy A b lam (cnnStateTraj A b lam θ x₀ T) θ -
        cnnVariationalEnergy A b lam x₀ θ =
      -∫ t in (0 : ℝ)..T,
        ‖gradient (fun y ↦ cnnVariationalEnergy A b lam y θ)
          (cnnStateTraj A b lam θ x₀ t)‖ ^ 2 := by
  have h := energy_sub_eq_neg_integral_norm_gradient_sq hT
    ((contDiff_cnnVariationalEnergy_state A b lam θ).of_le (by decide))
    (fun t _ ↦ hasDerivAt_cnnStateTraj A b lam θ x₀ t)
  rwa [cnnStateTraj_zero] at h

/-- Global monotone decrease of `t ↦ cnnVariationalEnergy A b lam (cnnStateTraj A b lam θ x₀ t) θ`
for all `t₁ ≤ t₂` in `ℝ`. -/
theorem cnnVariationalEnergy_le_of_le (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ)
    (θ : CnnWeights d m) (x₀ : FeatureMap H W 1) {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) :
    cnnVariationalEnergy A b lam (cnnStateTraj A b lam θ x₀ t₂) θ ≤
      cnnVariationalEnergy A b lam (cnnStateTraj A b lam θ x₀ t₁) θ := by
  have hDiff : Differentiable ℝ (fun y ↦ cnnVariationalEnergy A b lam y θ) :=
    (contDiff_cnnVariationalEnergy_state A b lam θ).differentiable (by decide)
  have hderiv (t : ℝ) : HasDerivAt
      (fun s ↦ cnnVariationalEnergy A b lam (cnnStateTraj A b lam θ x₀ s) θ)
      (-‖gradient (fun y ↦ cnnVariationalEnergy A b lam y θ)
        (cnnStateTraj A b lam θ x₀ t)‖ ^ 2) t :=
    hasDerivAt_energy_along_gradientFlow (hDiff _) (hasDerivAt_cnnStateTraj A b lam θ x₀ t)
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₁ t₂)
    (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hderiv t).hasDerivWithinAt)
    (fun _ _ ↦ neg_nonpos.mpr (sq_nonneg _))
    (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle

/-- Terminal-vs-initial variational energy inequality `E(x(T); θ) ≤ E(x₀; θ)` for `0 ≤ T`. -/
theorem cnnVariationalEnergy_terminal_le_initial (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ)
    (θ : CnnWeights d m) (x₀ : FeatureMap H W 1) {T : ℝ} (hT : 0 ≤ T) :
    cnnVariationalEnergy A b lam (cnnStateTraj A b lam θ x₀ T) θ ≤
      cnnVariationalEnergy A b lam x₀ θ := by
  simpa only [cnnStateTraj_zero] using cnnVariationalEnergy_le_of_le A b lam θ x₀ hT

/-- Characterization of zero energy dissipation on `[0, T]` (`0 < T`) in terms of vanishing state
gradient along the trajectory on `[0, T]`. -/
theorem cnnVariationalEnergy_eq_initial_iff_forall_Icc (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y)
    (lam : ℝ) (θ : CnnWeights d m) (x₀ : FeatureMap H W 1) {T : ℝ} (hT : 0 < T) :
    cnnVariationalEnergy A b lam (cnnStateTraj A b lam θ x₀ T) θ =
        cnnVariationalEnergy A b lam x₀ θ ↔
      ∀ t ∈ Icc 0 T,
        gradient (fun y ↦ cnnVariationalEnergy A b lam y θ) (cnnStateTraj A b lam θ x₀ t) = 0 := by
  have h := energy_eq_initial_iff_gradient_eq_zero hT
    ((contDiff_cnnVariationalEnergy_state A b lam θ).of_le (by decide))
    (fun t _ ↦ hasDerivAt_cnnStateTraj A b lam θ x₀ t)
  rwa [cnnStateTraj_zero] at h

/-- **Stationary-iff-constant-energy characterization** on `[0, T]` (`0 < T`): the terminal CNN
variational energy equals the initial energy if and only if `x₀` is a stationary point of
`y ↦ cnnVariationalEnergy A b lam y θ`. -/
theorem cnnVariationalEnergy_eq_initial_iff (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ)
    (θ : CnnWeights d m) (x₀ : FeatureMap H W 1) {T : ℝ} (hT : 0 < T) :
    cnnVariationalEnergy A b lam (cnnStateTraj A b lam θ x₀ T) θ =
        cnnVariationalEnergy A b lam x₀ θ ↔
      gradient (fun y ↦ cnnVariationalEnergy A b lam y θ) x₀ = 0 := by
  rw [cnnVariationalEnergy_eq_initial_iff_forall_Icc A b lam θ x₀ hT]
  refine ⟨fun hall ↦ by simpa only [cnnStateTraj_zero] using hall 0 (left_mem_Icc.mpr hT.le),
    fun hgrad t _ ↦ ?_⟩
  rw [(cnnStateTraj_eq_const_iff A b lam θ x₀).mpr hgrad t]
  exact hgrad

/-- Strict variational energy dissipation on `[0, T]` (`0 < T`) holds if and only if the initial
state gradient is nonzero. -/
theorem cnnVariationalEnergy_lt_initial_iff (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ)
    (θ : CnnWeights d m) (x₀ : FeatureMap H W 1) {T : ℝ} (hT : 0 < T) :
    cnnVariationalEnergy A b lam (cnnStateTraj A b lam θ x₀ T) θ <
        cnnVariationalEnergy A b lam x₀ θ ↔
      gradient (fun y ↦ cnnVariationalEnergy A b lam y θ) x₀ ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (cnnVariationalEnergy_terminal_le_initial A b lam θ x₀ hT.le),
    ne_eq, cnnVariationalEnergy_eq_initial_iff A b lam θ x₀ hT]

/-- Unconditional explicit forward Euler convergence as `N → ∞`: for any `0 ≤ T` and any CNN
weights `θ`, the `(N + 1)`-step explicit Euler state with step size `T / (N + 1)` converges in norm
to `cnnStateTraj A b lam θ x₀ T`. -/
theorem tendsto_eulerForwardTraj_cnnStateTraj (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ)
    (θ : CnnWeights d m) (x₀ : FeatureMap H W 1) {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun N : ℕ ↦
      eulerForwardTraj (cnnGradientFlowField A b lam) (T / (N + 1 : ℝ)) θ x₀ (N + 1))
      atTop (𝓝 (cnnStateTraj A b lam θ x₀ T)) :=
  tendsto_eulerForwardTraj_gradientFlowTraj (cnnVariationalEnergy A b lam) θ
    (exists_lipschitz_cnnGradientFlowField A b lam θ) x₀ hT

private lemma exists_compact_tube_cnnStateTraj (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ)
    (θ₀ : CnnWeights d m) (x₀ : FeatureMap H W 1) (T : ℝ) :
    ∃ B_X : Set (FeatureMap H W 1), IsCompact B_X ∧
      ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ {y : FeatureMap H W 1},
        dist y (cnnStateTraj A b lam θ₀ x₀ t) ≤ 1 → y ∈ B_X := by
  obtain ⟨R, hR⟩ :=
    (isCompact_Icc.image (continuous_cnnStateTraj A b lam θ₀ x₀)).isBounded.subset_closedBall x₀
  refine ⟨Metric.closedBall x₀ (max R 0 + 1), isCompact_closedBall x₀ _, ?_⟩
  intro t ht y hy
  have hd : dist (cnnStateTraj A b lam θ₀ x₀ t) x₀ ≤ R :=
    Metric.mem_closedBall.mp (hR (mem_image_of_mem _ ht))
  have htri := dist_triangle y (cnnStateTraj A b lam θ₀ x₀ t) x₀
  exact Metric.mem_closedBall.mpr (htri.trans (by linarith [le_max_left R 0]))

/-- **Uniform parameter convergence of the CNN reconstruction trajectory on `[0, T]`**: for any
horizon `T : ℝ` and reference weights `θ₀ : CnnWeights d m`, `cnnStateTraj A b lam θ x₀` converges
uniformly on `Icc 0 T` to `cnnStateTraj A b lam θ₀ x₀` as `θ → θ₀`. -/
theorem tendstoUniformlyOn_cnnStateTraj_param (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ)
    (θ₀ : CnnWeights d m) (x₀ : FeatureMap H W 1) (T : ℝ) :
    TendstoUniformlyOn (fun θ t ↦ cnnStateTraj A b lam θ x₀ t)
      (cnnStateTraj A b lam θ₀ x₀) (𝓝 θ₀) (Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let η : ℝ := min (ε / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hε) (by norm_num)
  have hη_lt_ε : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hη_le_one : η ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let γ₀ : ℝ → FeatureMap H W 1 := cnnStateTraj A b lam θ₀ x₀
  obtain ⟨B_X, hBX_compact, htube_mem⟩ := exists_compact_tube_cnnStateTraj A b lam θ₀ x₀ T
  let B_P : Set (CnnWeights d m) := Metric.closedBall θ₀ 1
  have hunif : UniformContinuousOn (cnnGradientFlowField (d := d) (m := m) A b lam)
      (B_X ×ˢ B_P) :=
    (hBX_compact.prod (isCompact_closedBall θ₀ 1)).uniformContinuousOn_of_continuous
      (contDiff_cnnGradientFlowField A b lam).continuous.continuousOn
  let L : ℝ≥0 := gradientFlowLipschitzConst (exists_lipschitz_cnnGradientFlowField A b lam θ₀)
  have hLipL : LipschitzWith L (fun z ↦ cnnGradientFlowField A b lam (z, θ₀)) :=
    lipschitzWith_gradientFlowField (exists_lipschitz_cnnGradientFlowField A b lam θ₀)
  have hgb_tendsto : Tendsto (fun μ : ℝ ↦ gronwallBound 0 (L : ℝ) μ T) (𝓝 0) (𝓝 0) := by
    simpa only [gronwallBound_ε0_δ0] using
      ((gronwallBound_continuous_ε 0 (L : ℝ) T).continuousAt (x := 0)).tendsto
  obtain ⟨μ, hμ_pos, hμ_gb⟩ : ∃ μ > 0, gronwallBound 0 (L : ℝ) μ T < η := by
    have h1 : {μ : ℝ | gronwallBound 0 (L : ℝ) μ T < η} ∈ 𝓝[>] (0 : ℝ) :=
      nhdsWithin_le_nhds (hgb_tendsto.eventually (gt_mem_nhds hη_pos))
    obtain ⟨μ, hμ_ioo, hμ_lt⟩ :=
      Filter.nonempty_of_mem (Filter.inter_mem (Ioo_mem_nhdsGT zero_lt_one) h1)
    exact ⟨μ, hμ_ioo.1, hμ_lt⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif μ hμ_pos
  filter_upwards [Metric.ball_mem_nhds θ₀ (lt_min hδ_pos zero_lt_one)] with θ hθ t ht
  rw [dist_comm]
  let γ : ℝ → FeatureMap H W 1 := cnnStateTraj A b lam θ x₀
  have hθ_lt_δ : dist θ θ₀ < δ := (Metric.mem_ball.mp hθ).trans_le (min_le_left _ _)
  have hθ_mem : θ ∈ B_P :=
    Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hθ).le.trans (min_le_right _ _))
  have hF_diff_le (z : FeatureMap H W 1) (hz : z ∈ B_X) :
      dist (cnnGradientFlowField A b lam (z, θ)) (cnnGradientFlowField A b lam (z, θ₀)) ≤ μ := by
    have hdp : dist (z, θ) (z, θ₀) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact hθ_lt_δ
    exact (hδ (z, θ) ⟨hz, hθ_mem⟩ (z, θ₀) ⟨hz, Metric.mem_closedBall_self zero_le_one⟩ hdp).le
  suffices hlt_η : dist (γ t) (γ₀ t) < η from hlt_η.trans hη_lt_ε
  by_contra hnot_lt
  let S : Set ℝ := Icc 0 T ∩ {s : ℝ | η ≤ dist (γ s) (γ₀ s)}
  have hS_compact : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_le continuous_const
      ((continuous_cnnStateTraj A b lam θ x₀).dist (continuous_cnnStateTraj A b lam θ₀ x₀)))
  obtain ⟨τ, ⟨hτ_Icc, hτ_ge⟩, hτ_min⟩ := hS_compact.exists_isLeast ⟨t, ht, not_lt.mp hnot_lt⟩
  have hτ_ge' : η ≤ dist (γ τ) (γ₀ τ) := hτ_ge
  have hIco_bound : ∀ s ∈ Ico 0 τ,
      dist (cnnGradientFlowField A b lam (γ s, θ))
        (cnnGradientFlowField A b lam (γ s, θ₀)) ≤ μ := by
    intro s hs
    have hs_Icc : s ∈ Icc 0 T := ⟨hs.1, hs.2.le.trans hτ_Icc.2⟩
    have hs_lt_η : dist (γ s) (γ₀ s) < η := by
      by_contra hs_not
      exact hs.2.not_ge (hτ_min ⟨hs_Icc, not_lt.mp hs_not⟩)
    exact hF_diff_le (γ s) (htube_mem hs_Icc (hs_lt_η.le.trans hη_le_one))
  have happrox := dist_le_of_approx_trajectories_ODE
    (v := fun _ z ↦ cnnGradientFlowField A b lam (z, θ₀)) (K := L) (a := 0) (b := τ)
    (f := γ) (g := γ₀)
    (f' := fun s ↦ cnnGradientFlowField A b lam (γ s, θ))
    (g' := fun s ↦ cnnGradientFlowField A b lam (γ₀ s, θ₀))
    (εf := μ) (εg := 0) (δ := 0) (fun _ ↦ hLipL)
    (continuous_cnnStateTraj A b lam θ x₀).continuousOn
    (fun s _ ↦ (hasDerivAt_cnnStateTraj A b lam θ x₀ s).hasDerivWithinAt) hIco_bound
    (continuous_cnnStateTraj A b lam θ₀ x₀).continuousOn
    (fun s _ ↦ (hasDerivAt_cnnStateTraj A b lam θ₀ x₀ s).hasDerivWithinAt)
    (fun _ _ ↦ by simp) (by simp [γ, γ₀]) τ ⟨hτ_Icc.1, le_rfl⟩
  rw [add_zero, sub_zero] at happrox
  have hmono : gronwallBound 0 (L : ℝ) μ τ ≤ gronwallBound 0 (L : ℝ) μ T :=
    gronwallBound_mono le_rfl hμ_pos.le (NNReal.coe_nonneg L) hτ_Icc.2
  linarith

/-- **Parameter continuity of the CNN reconstruction map on `[0, T]`**: for any `t ∈ Icc 0 T`, the
reconstruction map `θ ↦ cnnStateTraj A b lam θ x₀ t` is continuous on `CnnWeights d m`. -/
theorem continuous_cnnStateTraj_param (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ)
    (x₀ : FeatureMap H W 1) {T t : ℝ} (ht : t ∈ Icc 0 T) :
    Continuous (fun θ : CnnWeights d m ↦ cnnStateTraj A b lam θ x₀ t) :=
  continuous_iff_continuousAt.mpr fun θ₀ ↦
    (tendstoUniformlyOn_cnnStateTraj_param A b lam θ₀ x₀ T).tendsto_at ht

end CnnStateFlow

/-! ### 3. Unconditional Discrete CNN Back-Propagation and Optimal CNN Weights -/

section DiscreteCnnBackprop

variable {H W d m : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Unconditional discrete back-propagation `HasGradientAt` theorem for the CNN gradient-flow
field: for any differentiable terminal cost `Φ` and running cost `r`, the parameter gradient of the
`N`-step discrete Bolza cost along `cnnGradientFlowField A b lam` is `-τ` times the sum of
Hamiltonian parameter gradients along the forward Euler states and shifted discrete adjoints. -/
theorem hasGradientAt_discreteControlCost_cnnGradientFlowField
    {Φ : FeatureMap H W 1 → ℝ} (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ)
    {r : FeatureMap H W 1 × CnnWeights d m → ℝ} (τ : ℝ) (N : ℕ) (x₀ : FeatureMap H W 1)
    {θ : CnnWeights d m} (hΦ : Differentiable ℝ Φ) (hr : Differentiable ℝ r) :
    HasGradientAt (discreteControlCost Φ (cnnGradientFlowField A b lam) r τ N x₀)
      (-τ • ∑ t ∈ Finset.range N,
        gradient (fun η ↦
          controlHamiltonian (cnnGradientFlowField A b lam) r
            (eulerForwardTraj (cnnGradientFlowField A b lam) τ θ x₀ t)
            (discreteAdjointTraj Φ (cnnGradientFlowField A b lam) r τ N
              (eulerForwardTraj (cnnGradientFlowField A b lam) τ θ x₀) θ (t + 1)) η) θ) θ :=
  hasGradientAt_discreteControlCost τ N x₀
    ((contDiff_cnnGradientFlowField A b lam).differentiable (by decide)) hr (hΦ _)

/-- Unconditional discrete back-propagation gradient formula on `CnnWeights d m` for the `N`-step
explicit Euler discretization of `cnnGradientFlowField A b lam`. -/
theorem gradient_discreteControlCost_cnnGradientFlowField
    {Φ : FeatureMap H W 1 → ℝ} (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ)
    {r : FeatureMap H W 1 × CnnWeights d m → ℝ} (τ : ℝ) (N : ℕ) (x₀ : FeatureMap H W 1)
    {θ : CnnWeights d m} (hΦ : Differentiable ℝ Φ) (hr : Differentiable ℝ r) :
    gradient (discreteControlCost Φ (cnnGradientFlowField A b lam) r τ N x₀) θ =
      -τ • ∑ t ∈ Finset.range N,
        gradient (fun η ↦
          controlHamiltonian (cnnGradientFlowField A b lam) r
            (eulerForwardTraj (cnnGradientFlowField A b lam) τ θ x₀ t)
            (discreteAdjointTraj Φ (cnnGradientFlowField A b lam) r τ N
              (eulerForwardTraj (cnnGradientFlowField A b lam) τ θ x₀) θ (t + 1)) η) θ :=
  (hasGradientAt_discreteControlCost_cnnGradientFlowField A b lam τ N x₀ hΦ hr).gradient

/-- Unconditional frozen-control backward-sweep gradient-descent identity for the CNN gradient-flow
field: with control step size `η = α * τ`, the output parameter at `t = 0` of `frozenBackwardSweep`
equals exact gradient descent `θ_prev - α • ∇_θ J_N(θ_prev)`. -/
theorem frozenBackwardSweep_cnnGradientFlowField_eq_gradient_descent
    {Φ : FeatureMap H W 1 → ℝ} (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ)
    {r : FeatureMap H W 1 × CnnWeights d m → ℝ} (τ α : ℝ) (N : ℕ) (x₀ : FeatureMap H W 1)
    {θ_prev : CnnWeights d m} (hΦ : Differentiable ℝ Φ) (hr : Differentiable ℝ r) :
    (frozenBackwardSweep Φ (cnnGradientFlowField A b lam) r τ (α * τ) N
        (eulerForwardTraj (cnnGradientFlowField A b lam) τ θ_prev x₀) θ_prev 0).2 =
      θ_prev - α •
        gradient (discreteControlCost Φ (cnnGradientFlowField A b lam) r τ N x₀) θ_prev :=
  frozenBackwardSweep_eq_gradient_descent τ α N x₀
    ((contDiff_cnnGradientFlowField A b lam).differentiable (by decide)) hr (hΦ _)

end DiscreteCnnBackprop

section CnnOptimalControlExistence

variable {H W d m : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Reduced Bolza parameter-learning objective `J(θ) = Φ(x_θ(T)) + ∫ t in 0..T, r(x_θ(t), θ)` for
Problem `(P)` evaluated along the global CNN reconstruction trajectory
`x_θ = cnnStateTraj A b lam θ x₀`. -/
noncomputable def cnnParamControlCost (Φ : FeatureMap H W 1 → ℝ) (A : FeatureMap H W 1 →L[ℝ] Y)
    (b : Y) (lam : ℝ) (r : FeatureMap H W 1 × CnnWeights d m → ℝ) (T : ℝ)
    (x₀ : FeatureMap H W 1) (θ : CnnWeights d m) : ℝ :=
  paramControlCost Φ r T (cnnStateTraj A b lam θ x₀) θ

theorem cnnParamControlCost_def (Φ : FeatureMap H W 1 → ℝ) (A : FeatureMap H W 1 →L[ℝ] Y)
    (b : Y) (lam : ℝ) (r : FeatureMap H W 1 × CnnWeights d m → ℝ) (T : ℝ)
    (x₀ : FeatureMap H W 1) :
    cnnParamControlCost Φ A b lam r T x₀ =
      fun θ ↦ paramControlCost Φ r T (cnnStateTraj A b lam θ x₀) θ := rfl

@[simp, grind =]
theorem cnnParamControlCost_apply (Φ : FeatureMap H W 1 → ℝ) (A : FeatureMap H W 1 →L[ℝ] Y)
    (b : Y) (lam : ℝ) (r : FeatureMap H W 1 × CnnWeights d m → ℝ) (T : ℝ)
    (x₀ : FeatureMap H W 1) (θ : CnnWeights d m) :
    cnnParamControlCost Φ A b lam r T x₀ θ =
      Φ (cnnStateTraj A b lam θ x₀ T) +
        ∫ t in (0 : ℝ)..T, r (cnnStateTraj A b lam θ x₀ t, θ) := rfl

/-- **Continuity of the reduced CNN Bolza control cost**: for `0 ≤ T` and continuous terminal and
running costs `Φ` and `r`, `cnnParamControlCost Φ A b lam r T x₀` is continuous on
`CnnWeights d m`. -/
theorem continuous_cnnParamControlCost {Φ : FeatureMap H W 1 → ℝ} (A : FeatureMap H W 1 →L[ℝ] Y)
    (b : Y) (lam : ℝ) {r : FeatureMap H W 1 × CnnWeights d m → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hΦ : Continuous Φ) (hr : Continuous r) (x₀ : FeatureMap H W 1) :
    Continuous (cnnParamControlCost Φ A b lam r T x₀) := by
  have hterm : Continuous (fun θ : CnnWeights d m ↦ Φ (cnnStateTraj A b lam θ x₀ T)) :=
    hΦ.comp (continuous_cnnStateTraj_param A b lam x₀ (right_mem_Icc.mpr hT))
  have hint : Continuous
      (fun θ : CnnWeights d m ↦ ∫ t in (0 : ℝ)..T, r (cnnStateTraj A b lam θ x₀ t, θ)) := by
    rw [continuous_iff_continuousAt]
    intro θ₀
    let γ₀ : ℝ → FeatureMap H W 1 := cnnStateTraj A b lam θ₀ x₀
    obtain ⟨B_X, hBX_compact, htube_mem⟩ := exists_compact_tube_cnnStateTraj A b lam θ₀ x₀ T
    let B_P : Set (CnnWeights d m) := Metric.closedBall θ₀ 1
    have hunif_r : UniformContinuousOn r (B_X ×ˢ B_P) :=
      (hBX_compact.prod (isCompact_closedBall θ₀ 1)).uniformContinuousOn_of_continuous
        hr.continuousOn
    have hunif_comp : TendstoUniformlyOn
        (fun θ t ↦ r (cnnStateTraj A b lam θ x₀ t, θ))
        (fun t ↦ r (γ₀ t, θ₀)) (𝓝 θ₀) (Icc 0 T) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif_r ε hε
      have hδ₁_pos : 0 < min δ 1 := lt_min hδ_pos zero_lt_one
      have hev_traj := Metric.tendstoUniformlyOn_iff.mp
        (tendstoUniformlyOn_cnnStateTraj_param A b lam θ₀ x₀ T) (min δ 1) hδ₁_pos
      filter_upwards [hev_traj, Metric.ball_mem_nhds θ₀ hδ₁_pos] with θ hθ_traj hθ_ball t ht
      have hγ₀_mem : γ₀ t ∈ B_X := htube_mem ht (by rw [dist_self]; exact zero_le_one)
      have hγ_dist : dist (cnnStateTraj A b lam θ x₀ t) (γ₀ t) < min δ 1 := by
        simpa only [dist_comm] using hθ_traj t ht
      have hγ_mem : cnnStateTraj A b lam θ x₀ t ∈ B_X :=
        htube_mem ht (hγ_dist.le.trans (min_le_right _ _))
      have hθ_mem : θ ∈ B_P :=
        Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hθ_ball).le.trans (min_le_right _ _))
      have hdp : dist (γ₀ t, θ₀) (cnnStateTraj A b lam θ x₀ t, θ) < δ := by
        rw [Prod.dist_eq]
        exact max_lt ((hθ_traj t ht).trans_le (min_le_left _ _))
          ((dist_comm θ₀ θ ▸ Metric.mem_ball.mp hθ_ball).trans_le (min_le_left _ _))
      exact hδ (γ₀ t, θ₀) ⟨hγ₀_mem, Metric.mem_closedBall_self zero_le_one⟩
        (cnnStateTraj A b lam θ x₀ t, θ) ⟨hγ_mem, hθ_mem⟩ hdp
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let η : ℝ := ε / (T + 1)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_comp η (div_pos hε (by linarith))]
      with θ hθ
    have hint_θ : IntervalIntegrable
        (fun t ↦ r (cnnStateTraj A b lam θ x₀ t, θ)) volume 0 T :=
      (hr.comp ((continuous_cnnStateTraj A b lam θ x₀).prodMk continuous_const)).intervalIntegrable
        0 T
    have hint_θ₀ : IntervalIntegrable (fun t ↦ r (γ₀ t, θ₀)) volume 0 T :=
      (hr.comp ((continuous_cnnStateTraj A b lam θ₀ x₀).prodMk continuous_const)).intervalIntegrable
        0 T
    rw [dist_eq_norm, ← intervalIntegral.integral_sub hint_θ hint_θ₀]
    have hnorm_le : ‖∫ t in (0 : ℝ)..T,
        (r (cnnStateTraj A b lam θ x₀ t, θ) - r (γ₀ t, θ₀))‖ ≤ η * |T - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      rw [uIoc_of_le hT] at ht
      have hd := (hθ t (Ioc_subset_Icc_self ht)).le
      rwa [Real.dist_eq, abs_sub_comm, ← Real.norm_eq_abs] at hd
    have hlt : η * |T - 0| < ε := by
      rw [sub_zero, abs_of_nonneg hT, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      linarith
    exact hnorm_le.trans_lt hlt
  have hfun : cnnParamControlCost Φ A b lam r T x₀ =
      (fun θ ↦ Φ (cnnStateTraj A b lam θ x₀ T)) +
        fun θ ↦ ∫ t in (0 : ℝ)..T, r (cnnStateTraj A b lam θ x₀ t, θ) := by
    ext θ
    exact cnnParamControlCost_apply Φ A b lam r T x₀ θ
  rw [hfun]
  exact hterm.add hint

/-- On any nonempty compact admissible parameter set `Θ : Set (CnnWeights d m)` and horizon
`0 ≤ T`, `cnnParamControlCost Φ A b lam r T x₀` attains a global minimum on `Θ`. -/
theorem exists_isMinOn_compact_cnnParamControlCost {Φ : FeatureMap H W 1 → ℝ}
    (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ)
    {r : FeatureMap H W 1 × CnnWeights d m → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hΦ : Continuous Φ) (hr : Continuous r) (x₀ : FeatureMap H W 1)
    {Θ : Set (CnnWeights d m)} (hΘ_compact : IsCompact Θ) (hΘ_ne : Θ.Nonempty) :
    ∃ θ_star ∈ Θ, IsMinOn (cnnParamControlCost Φ A b lam r T x₀) Θ θ_star :=
  hΘ_compact.exists_isMinOn hΘ_ne (continuous_cnnParamControlCost A b lam hT hΦ hr x₀).continuousOn

/-- **Global existence of optimal CNN parameters for Problem `(P)` under coercive running cost**:
for any nonempty closed admissible set `Θ : Set (CnnWeights d m)`, positive horizon `0 < T`,
continuous nonnegative terminal cost `Φ`, and continuous running cost `r` coercive in `θ ∈ Θ`
uniformly in the state variable, there exists an optimal CNN parameter `θ_star ∈ Θ` minimizing
`cnnParamControlCost Φ A b lam r T x₀` over `Θ`. -/
theorem exists_isMinOn_cnnParamControlCost {Φ : FeatureMap H W 1 → ℝ}
    (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ)
    {r : FeatureMap H W 1 × CnnWeights d m → ℝ} {T : ℝ} (hT : 0 < T)
    (hΦ : Continuous Φ) (hΦ_nonneg : ∀ x, 0 ≤ Φ x) (hr : Continuous r)
    (x₀ : FeatureMap H W 1) {Θ : Set (CnnWeights d m)}
    (hΘ_closed : IsClosed Θ) (hΘ_ne : Θ.Nonempty)
    (hr_coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ x : FeatureMap H W 1, ∀ θ ∈ Θ, R ≤ ‖θ‖ → M ≤ r (x, θ)) :
    ∃ θ_star ∈ Θ, IsMinOn (cnnParamControlCost Φ A b lam r T x₀) Θ θ_star := by
  obtain ⟨θ₀, hθ₀⟩ := hΘ_ne
  let J := cnnParamControlCost Φ A b lam r T x₀
  have hJ_cont : Continuous J := continuous_cnnParamControlCost A b lam hT.le hΦ hr x₀
  let M : ℝ := J θ₀ / T
  obtain ⟨R, hR⟩ := hr_coercive M
  have hcocomp : ∀ᶠ θ in cocompact (CnnWeights d m) ⊓ 𝓟 Θ, J θ₀ ≤ J θ := by
    refine Filter.mem_inf_principal.mpr ?_
    filter_upwards [Filter.mem_cocompact.mpr
      ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, Subset.rfl⟩] with θ hθK hθΘ
    have hnorm : R ≤ ‖θ‖ := by
      have hnot : ¬ dist θ 0 ≤ R := Metric.mem_closedBall.not.mp hθK
      rw [dist_zero_right] at hnot
      exact (not_le.mp hnot).le
    have hint_θ : IntervalIntegrable
        (fun t ↦ r (cnnStateTraj A b lam θ x₀ t, θ)) volume 0 T :=
      (hr.comp ((continuous_cnnStateTraj A b lam θ x₀).prodMk continuous_const)).intervalIntegrable
        0 T
    have hint_ge : T * M ≤ ∫ t in (0 : ℝ)..T, r (cnnStateTraj A b lam θ x₀ t, θ) := by
      have hmono := intervalIntegral.integral_mono_on hT.le
        (intervalIntegrable_const (μ := volume) (c := M)) hint_θ
        (fun t _ ↦ hR (cnnStateTraj A b lam θ x₀ t) θ hθΘ hnorm)
      simpa [smul_eq_mul] using hmono
    have hTM : T * M = J θ₀ := mul_div_cancel₀ (J θ₀) hT.ne'
    have hΦ_ge : 0 ≤ Φ (cnnStateTraj A b lam θ x₀ T) := hΦ_nonneg _
    have hJθ : J θ = Φ (cnnStateTraj A b lam θ x₀ T) +
        ∫ t in (0 : ℝ)..T, r (cnnStateTraj A b lam θ x₀ t, θ) :=
      cnnParamControlCost_apply Φ A b lam r T x₀ θ
    linarith
  exact hJ_cont.continuousOn.exists_isMinOn' hΘ_closed hθ₀ hcocomp

/-- **Global existence of optimal CNN parameters under quadratic weight-decay running cost**: for
any nonempty closed admissible set `Θ : Set (CnnWeights d m)`, positive horizon `0 < T`, positive
weight-decay coefficient `0 < α`, and continuous nonnegative terminal cost `Φ`, there exists an
optimal CNN parameter `θ_star ∈ Θ` minimizing
`cnnParamControlCost Φ A b lam (fun q ↦ (α / 2) * ‖q.2‖ ^ 2) T x₀` over `Θ`. -/
theorem exists_isMinOn_cnnParamControlCost_weightDecay {Φ : FeatureMap H W 1 → ℝ}
    (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ) {α T : ℝ} (hα : 0 < α) (hT : 0 < T)
    (hΦ : Continuous Φ) (hΦ_nonneg : ∀ x, 0 ≤ Φ x) (x₀ : FeatureMap H W 1)
    {Θ : Set (CnnWeights d m)} (hΘ_closed : IsClosed Θ) (hΘ_ne : Θ.Nonempty) :
    ∃ θ_star ∈ Θ,
      IsMinOn (cnnParamControlCost Φ A b lam (fun q ↦ (α / 2) * ‖q.2‖ ^ 2) T x₀) Θ θ_star := by
  have hr_cont : Continuous (fun q : FeatureMap H W 1 × CnnWeights d m ↦ (α / 2) * ‖q.2‖ ^ 2) :=
    continuous_const.mul ((continuous_norm.comp continuous_snd).pow 2)
  refine exists_isMinOn_cnnParamControlCost A b lam hT hΦ hΦ_nonneg hr_cont x₀ hΘ_closed hΘ_ne ?_
  intro M
  refine ⟨max 1 (2 * max M 0 / α), fun _ θ _ hR ↦ ?_⟩
  dsimp only
  have h1 : 1 ≤ ‖θ‖ := (le_max_left _ _).trans hR
  have h2 : 2 * max M 0 / α ≤ ‖θ‖ := (le_max_right _ _).trans hR
  have hsq : ‖θ‖ ≤ ‖θ‖ ^ 2 := by nlinarith
  have hmul : (α / 2) * (2 * max M 0 / α) = max M 0 := by
    field_simp [hα.ne']
  calc
    M ≤ max M 0 := le_max_left M 0
    _ = (α / 2) * (2 * max M 0 / α) := hmul.symm
    _ ≤ (α / 2) * ‖θ‖ := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ (α / 2) * ‖θ‖ ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)

/-- Global unconstrained minimizer existence over all `θ : CnnWeights d m` (`Θ = Set.univ`) for the
CNN optimal-control objective with quadratic weight-decay running cost `(α / 2) * ‖θ‖ ^ 2`
(`0 < α`, `0 < T`). -/
theorem exists_isMinOn_univ_cnnParamControlCost_weightDecay {Φ : FeatureMap H W 1 → ℝ}
    (A : FeatureMap H W 1 →L[ℝ] Y) (b : Y) (lam : ℝ) {α T : ℝ} (hα : 0 < α) (hT : 0 < T)
    (hΦ : Continuous Φ) (hΦ_nonneg : ∀ x, 0 ≤ Φ x) (x₀ : FeatureMap H W 1) :
    ∃ θ_star : CnnWeights d m,
      IsMinOn (cnnParamControlCost Φ A b lam (fun q ↦ (α / 2) * ‖q.2‖ ^ 2) T x₀) univ θ_star := by
  obtain ⟨θ_star, _, hmin⟩ := exists_isMinOn_cnnParamControlCost_weightDecay A b lam hα hT hΦ
    hΦ_nonneg x₀ isClosed_univ univ_nonempty
  exact ⟨θ_star, hmin⟩

end CnnOptimalControlExistence

/-! ### 4. Non-Degenerate 3-Layer 2D CNN Reconstruction and Optimal-Control Benchmark -/

section ThreeLayerBenchmark

private noncomputable def centerIdentityWeights : CnnWeights 2 1 :=
  WithLp.toLp 2 fun idx ↦
    match idx with
    | Sum.inl (_, _, dr, dc) => if dr = 1 ∧ dc = 1 then 1 else 0
    | Sum.inr (Sum.inl (_, _, _, dr, dc)) => if dr = 1 ∧ dc = 1 then 1 else 0
    | Sum.inr (Sum.inr (_, _, dr, dc)) => if dr = 1 ∧ dc = 1 then 1 else 0

private lemma conv2d3x3_centerKernel_apply {C_out C_in : ℕ} {w : ConvKernel3x3 C_out C_in}
    (hw : ∀ c_out c_in dr dc,
      w.ofLp (c_out, c_in, dr, dc) = if dr = 1 ∧ dc = 1 then 1 else 0)
    (u : FeatureMap 3 3 C_in) (idx : Fin 3 × Fin 3 × Fin C_out) :
    (conv2d3x3 w u).ofLp idx =
      ∑ c_in : Fin C_in, u.ofLp (idx.1, idx.2.1, c_in) := by
  rw [conv2d3x3_apply]
  refine Finset.sum_congr rfl fun c_in _ ↦ ?_
  rw [Finset.sum_eq_single (1 : Fin 3)]
  · rw [Finset.sum_eq_single (1 : Fin 3)]
    · rw [hw idx.2.2 c_in 1 1]
      simp only [and_self, ↓reduceIte, one_mul]
      split_ifs with hcond
      · have hr : (⟨((idx.1.val : ℤ) + ((1 : Fin 3).val : ℤ) - 1).toNat,
            (Int.toNat_lt hcond.1.1).mpr hcond.1.2⟩ : Fin 3) = idx.1 := by
          ext; change (((idx.1.val : ℤ) + 1 - 1).toNat) = idx.1.val; omega
        have hc : (⟨((idx.2.1.val : ℤ) + ((1 : Fin 3).val : ℤ) - 1).toNat,
            (Int.toNat_lt hcond.2.1).mpr hcond.2.2⟩ : Fin 3) = idx.2.1 := by
          ext; change (((idx.2.1.val : ℤ) + 1 - 1).toNat) = idx.2.1.val; omega
        rw [hr, hc]
      · exfalso
        apply hcond
        simp only [Fin.val_one]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · intro dc _ hdc
      rw [hw idx.2.2 c_in 1 dc, ite_eq_right_iff.mpr (fun h ↦ (hdc h.2).elim), zero_mul]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  · intro dr _ hdr
    refine Finset.sum_eq_zero fun dc _ ↦ ?_
    rw [hw idx.2.2 c_in dr dc, ite_eq_right_iff.mpr (fun h ↦ (hdr h.1).elim), zero_mul]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

private lemma cnnRegularizer_centerIdentityWeights (y : FeatureMap 3 3 1) :
    cnnRegularizer y centerIdentityWeights =
      ∑ idx : Fin 3 × Fin 3 × Fin 1, logCosh (2 * silu (2 * silu (y.ofLp idx))) := by
  have hw1 (c_out : Fin 2) (c_in : Fin 1) (dr dc : Fin 3) :
      (cnnFirstKernel centerIdentityWeights).ofLp (c_out, c_in, dr, dc) =
        if dr = 1 ∧ dc = 1 then 1 else 0 := rfl
  have hw2 (c_out c_in : Fin 2) (dr dc : Fin 3) :
      (cnnHiddenKernel centerIdentityWeights 0).ofLp (c_out, c_in, dr, dc) =
        if dr = 1 ∧ dc = 1 then 1 else 0 := rfl
  have hw3 (c_out : Fin 1) (c_in : Fin 2) (dr dc : Fin 3) :
      (cnnLastKernel centerIdentityWeights).ofLp (c_out, c_in, dr, dc) =
        if dr = 1 ∧ dc = 1 then 1 else 0 := rfl
  rw [cnnRegularizer_def, logCoshPenalty_def]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have hidx2 : idx.2.2 = (0 : Fin 1) := Subsingleton.elim _ _
  have hfeat : (cnnFeatureMap y centerIdentityWeights).ofLp idx =
      2 * silu (2 * silu (y.ofLp idx)) := by
    rw [cnnFeatureMap_apply, conv2d3x3_centerKernel_apply hw3, Fin.sum_univ_two]
    have hmid (c : Fin 2) :
        (cnnHiddenStack 1 (cnnHiddenKernel centerIdentityWeights)
          (siluMap (conv2d3x3 (cnnFirstKernel centerIdentityWeights) y))).ofLp
            (idx.1, idx.2.1, c) =
          silu (2 * silu (y.ofLp idx)) := by
      have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
      rw [cnnHiddenStack_apply_succ, h0, cnnHiddenStack_apply_zero, siluMap_apply,
        conv2d3x3_centerKernel_apply hw2, Fin.sum_univ_two, siluMap_apply, siluMap_apply,
        conv2d3x3_centerKernel_apply hw1, conv2d3x3_centerKernel_apply hw1, Fin.sum_univ_one]
      dsimp only
      have hpair : (idx.1, idx.2.1, (0 : Fin 1)) = idx :=
        Prod.ext rfl (Prod.ext rfl hidx2.symm)
      rw [hpair, ← two_mul]
    rw [hmid 0, hmid 1, ← two_mul]
  rw [hfeat]

private lemma hasDerivAt_threeLayerScalar_pos :
    ∃ g' : ℝ, 0 < g' ∧
      HasDerivAt (fun t : ℝ ↦ logCosh (2 * silu (2 * silu t))) g' 1 := by
  have hsilu_eq : silu = fun t : ℝ ↦ t * Real.sigmoid t := by
    ext t
    rw [silu_def, Real.sigmoid_def, div_eq_mul_inv]
  have hsilu_deriv (t : ℝ) (ht : 0 < t) : ∃ d : ℝ, 0 < d ∧ HasDerivAt silu d t := by
    refine ⟨Real.sigmoid t + t * (Real.sigmoid t * (1 - Real.sigmoid t)), ?_, ?_⟩
    · have hs_pos : 0 < Real.sigmoid t := Real.sigmoid_pos t
      have h1ms : 0 < 1 - Real.sigmoid t := sub_pos.mpr (Real.sigmoid_lt_one t)
      positivity
    · rw [hsilu_eq]
      exact ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_sigmoid t)).congr_deriv (by simp)
  have hs1_pos : 0 < 2 * silu 1 := by rw [silu_def]; positivity
  have hs2_pos : 0 < 2 * silu (2 * silu 1) := by rw [silu_def]; positivity
  obtain ⟨d₁, hd₁_pos, hd₁⟩ := hsilu_deriv 1 zero_lt_one
  obtain ⟨d₂, hd₂_pos, hd₂⟩ := hsilu_deriv (2 * silu 1) hs1_pos
  have hd_inner : HasDerivAt (fun t : ℝ ↦ 2 * silu t) (2 * d₁) 1 := hd₁.const_mul 2
  have hd_comp : HasDerivAt (fun t : ℝ ↦ silu (2 * silu t)) (d₂ * (2 * d₁)) 1 :=
    HasDerivAt.comp (h₂ := silu) (h := fun t ↦ 2 * silu t) 1 hd₂ hd_inner
  have hd_outer : HasDerivAt (fun t : ℝ ↦ 2 * silu (2 * silu t)) (2 * (d₂ * (2 * d₁))) 1 :=
    hd_comp.const_mul 2
  have htanh_pos : 0 < Real.tanh (2 * silu (2 * silu 1)) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hs2_pos) (Real.cosh_pos _)
  refine ⟨Real.tanh (2 * silu (2 * silu 1)) * (2 * (d₂ * (2 * d₁))), by positivity, ?_⟩
  exact HasDerivAt.comp (h₂ := logCosh) (h := fun t ↦ 2 * silu (2 * silu t)) 1
    (hasDerivAt_logCosh (2 * silu (2 * silu 1))) hd_outer

/-- **Non-degenerate 3-layer 2D image reconstruction and optimal-control benchmark**
(`H = 3`, `W = 3`, `d = 2`, `m = 1`, 72 CNN weights): for `A = id`, `lam = 1`, `T = 1`,
`Φ(y) = quadraticFidelity A y 0`, and `r(y, θ) = (1 / 2) * ‖θ‖ ^ 2`, there exist explicit
`b, x₀ : FeatureMap 3 3 1` and 3-layer weights `θ₀ : CnnWeights 2 1` such that:
1. `0 < cnnRegularizer x₀ θ₀` and `0 < cnnVariationalEnergy A b 1 x₀ θ₀`,
2. the variational energy decreases **strictly** along the CNN gradient flow on `[0, 1]`, and
3. there exists a global optimal 3-layer CNN parameter `θ_star : CnnWeights 2 1` minimizing
   `cnnParamControlCost Φ A b 1 r 1 x₀` over all `θ : CnnWeights 2 1`. -/
theorem exists_threeLayer_cnn_strict_dissipation_and_optimal_weights :
    ∃ (b x₀ : FeatureMap 3 3 1) (θ₀ : CnnWeights 2 1),
      let A : FeatureMap 3 3 1 →L[ℝ] FeatureMap 3 3 1 :=
        ContinuousLinearMap.id ℝ (FeatureMap 3 3 1)
      let Φ : FeatureMap 3 3 1 → ℝ := fun y ↦ quadraticFidelity A y 0
      let r : FeatureMap 3 3 1 × CnnWeights 2 1 → ℝ := fun q ↦ (1 / 2 : ℝ) * ‖q.2‖ ^ 2
      Fintype.card (CnnWeightIndex 2 1) = 72 ∧
      0 < cnnRegularizer x₀ θ₀ ∧
      0 < cnnVariationalEnergy A b 1 x₀ θ₀ ∧
      cnnVariationalEnergy A b 1 (cnnStateTraj A b 1 θ₀ x₀ 1) θ₀ <
        cnnVariationalEnergy A b 1 x₀ θ₀ ∧
      ∃ θ_star : CnnWeights 2 1,
        IsMinOn (cnnParamControlCost Φ A b 1 r 1 x₀) univ θ_star := by
  let A : FeatureMap 3 3 1 →L[ℝ] FeatureMap 3 3 1 :=
    ContinuousLinearMap.id ℝ (FeatureMap 3 3 1)
  let Φ : FeatureMap 3 3 1 → ℝ := fun y ↦ quadraticFidelity A y 0
  let r : FeatureMap 3 3 1 × CnnWeights 2 1 → ℝ := fun q ↦ (1 / 2 : ℝ) * ‖q.2‖ ^ 2
  let b : FeatureMap 3 3 1 := 0
  let x₀ : FeatureMap 3 3 1 := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let θ₀ : CnnWeights 2 1 := centerIdentityWeights
  have hcard : Fintype.card (CnnWeightIndex 2 1) = 72 := by decide
  have hs2_pos : 0 < 2 * silu (2 * silu 1) := by rw [silu_def, silu_def]; positivity
  have hlc_pos : 0 < logCosh (2 * silu (2 * silu 1)) := logCosh_pos_iff.mpr hs2_pos.ne'
  have hR_pos : 0 < cnnRegularizer x₀ θ₀ := by
    rw [cnnRegularizer_centerIdentityWeights]
    exact hlc_pos.trans_le (Finset.single_le_sum (fun idx _ ↦ logCosh_nonneg _)
      (Finset.mem_univ ((0 : Fin 3), (0 : Fin 3), (0 : Fin 1))))
  have hE_pos : 0 < cnnVariationalEnergy A b 1 x₀ θ₀ := by
    rw [cnnVariationalEnergy_apply, one_mul]
    exact add_pos_of_nonneg_of_pos (quadraticFidelity_nonneg A x₀ b) hR_pos
  obtain ⟨g', hg'_pos, hg'⟩ := hasDerivAt_threeLayerScalar_pos
  let φ : ℝ → ℝ := fun t ↦ logCosh (2 * silu (2 * silu t))
  have hR_grad : HasGradientAt (fun y : FeatureMap 3 3 1 ↦ cnnRegularizer y θ₀)
      (WithLp.toLp 2 fun _ ↦ g') x₀ := by
    have hfun : (fun y : FeatureMap 3 3 1 ↦ cnnRegularizer y θ₀) =
        fun y ↦ ∑ idx ∈ Finset.univ, φ (y.ofLp idx) :=
      funext cnnRegularizer_centerIdentityWeights
    rw [hfun, hasGradientAt_iff_hasFDerivAt]
    have hterm (idx : Fin 3 × Fin 3 × Fin 1) :
        HasFDerivAt (fun y : FeatureMap 3 3 1 ↦ φ (y.ofLp idx))
          (g' • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 × Fin 3 × Fin 1 ↦ ℝ) idx) x₀ := by
      have hg'_idx : HasDerivAt φ g' (x₀.ofLp idx) := hg'
      exact HasDerivAt.comp_hasFDerivAt (h₂ := φ) x₀ hg'_idx
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 × Fin 3 × Fin 1 ↦ ℝ) idx).hasFDerivAt
    refine (HasFDerivAt.fun_sum fun idx _ ↦ hterm idx).congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, mul_comm]
  have hgrad_ne : gradient (fun y ↦ cnnVariationalEnergy A b 1 y θ₀) x₀ ≠ 0 := by
    rw [gradient_cnnVariationalEnergy_state, hR_grad.gradient, one_smul]
    intro hzero
    have hcoord := congrArg (fun z : FeatureMap 3 3 1 ↦
      z.ofLp ((0 : Fin 3), (0 : Fin 3), (0 : Fin 1))) hzero
    simp only [A, b, x₀, ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id, sub_zero,
      PiLp.add_apply, PiLp.zero_apply] at hcoord
    linarith
  have hstrict :
      cnnVariationalEnergy A b 1 (cnnStateTraj A b 1 θ₀ x₀ 1) θ₀ <
        cnnVariationalEnergy A b 1 x₀ θ₀ :=
    (cnnVariationalEnergy_lt_initial_iff A b 1 θ₀ x₀ zero_lt_one).mpr hgrad_ne
  have hopt : ∃ θ_star : CnnWeights 2 1,
      IsMinOn (cnnParamControlCost Φ A b 1 r 1 x₀) univ θ_star :=
    exists_isMinOn_univ_cnnParamControlCost_weightDecay A b 1 zero_lt_one zero_lt_one
      (contDiff_quadraticFidelity A 0).continuous (fun y ↦ quadraticFidelity_nonneg A y 0) x₀
  exact ⟨b, x₀, θ₀, hcard, hR_pos, hE_pos, hstrict, hopt⟩

end ThreeLayerBenchmark

end Papers.arxiv_2409_00498
