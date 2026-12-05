module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Chiara Segala, and Giuseppe
Visconti, "Controllability of continuous networks and a kernel-based learning approximation",
arXiv:2403.08690 (v1), https://arxiv.org/abs/2403.08690v1. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2403_08690/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Preliminaries: Discrete ResNets and Neural Differential Equations

Formalizes Subsections 2.0–2.1 of Michael Herty, Chiara Segala, and Giuseppe Visconti,
*Controllability of continuous networks and a kernel-based learning approximation*
(`arXiv:2403.08690v1`, `Sections/Preliminaries.tex`, lines 1–52), in Lean with standard axioms:

1. **Coordinatewise activations and standard examples**: `Dynamics.coordActivation` lifts a scalar
   activation `σ : ℝ → ℝ` componentwise to `EuclideanSpace ℝ (Fin n)` while preserving the exact
   scalar Lipschitz constant (`Dynamics.lipschitzWith_coordActivation`) and continuity
   (`Dynamics.continuous_coordActivation`), accompanied by `Dynamics.reluActivation`,
   `Dynamics.sigmoidActivation`, `Dynamics.tanhActivation`, and `Dynamics.gcuActivation`.
2. **Discrete ResNet dynamics and supervised empirical loss**: single-layer propagation
   `Dynamics.resnetStep`, variable-width multi-layer propagation `Dynamics.resnetRollout` via
   `Fin.induction`, and empirical loss `Dynamics.discreteResnetLoss` with nonnegativity and
   zero-loss characterizations.
3. **Constant-width specialization and neural differential equations**: forward-Euler step
   `Dynamics.uniformResnetStep`, continuous velocity field `Dynamics.neuralODEField`, integral
   solution predicate `Dynamics.IsNeuralODESolOn` with classical-derivative bridge
   `Dynamics.isNeuralODESolOn_of_hasDerivWithinAt`, and microscopic objective
   `Dynamics.microTrainingLoss`.

## Main declarations

- **Activations**: `Dynamics.coordActivation`, `Dynamics.lipschitzWith_coordActivation`,
  `Dynamics.continuous_coordActivation`, `Dynamics.norm_coordActivation_le_of_abs_le`,
  `Dynamics.reluActivation`, `Dynamics.reluActivation_nonneg`,
  `Dynamics.lipschitzWith_reluActivation`, `Dynamics.sigmoidActivation`,
  `Dynamics.sigmoidActivation_pos`, `Dynamics.sigmoidActivation_lt_one`,
  `Dynamics.abs_sigmoidActivation_le_one`, `Dynamics.lipschitzWith_sigmoidActivation`,
  `Dynamics.tanhActivation`, `Dynamics.abs_tanhActivation_le_one`,
  `Dynamics.lipschitzWith_tanhActivation`, `Dynamics.continuous_tanhActivation`,
  `Dynamics.gcuActivation`, `Dynamics.continuous_gcuActivation`.
- **Discrete ResNets**: `Dynamics.resnetStep`, `Dynamics.resnetRollout`,
  `Dynamics.discreteResnetLoss`, `Dynamics.discreteResnetLoss_nonneg`,
  `Dynamics.discreteResnetLoss_eq_zero_iff`, `Dynamics.discreteResnetLoss_eq_zero_iff_eq`.
- **Neural ODEs**: `Dynamics.uniformResnetStep`,
  `Dynamics.resnetStep_one_eq_uniformResnetStep`, `Dynamics.neuralODEField`,
  `Dynamics.IsNeuralODESolOn`, `Dynamics.IsNeuralODESolOn.init`,
  `Dynamics.isNeuralODESolOn_of_hasDerivWithinAt`, `Dynamics.microTrainingLoss`,
  `Dynamics.microTrainingLoss_nonneg`.

## Source correspondence

- `Sections/Preliminaries.tex`:
  - `\label{sec:preliminaries}`, `\eqref{eq:resnet}`, `\eqref{eq:loss}`:
    `Dynamics.coordActivation`, `Dynamics.reluActivation`, `Dynamics.sigmoidActivation`,
    `Dynamics.tanhActivation`, `Dynamics.gcuActivation`, `Dynamics.resnetStep`,
    `Dynamics.resnetRollout`, `Dynamics.discreteResnetLoss`.
  - `\label{subsec:nde}`, `\eqref{eq:micro}`, `\eqref{eq:lossMicro}`:
    `Dynamics.uniformResnetStep`, `Dynamics.resnetStep_one_eq_uniformResnetStep`,
    `Dynamics.neuralODEField`, `Dynamics.IsNeuralODESolOn`, `Dynamics.microTrainingLoss`.

## Formalization notes

- **Notes on `Preliminaries.tex`**:
  1. In `\eqref{eq:resnet}` and `\label{ass:neurons}`, recovering the forward-Euler discretization
     of `\eqref{eq:micro}` on constant-width layers `N κ = d` specifically sets the skip-connection
     matrix `A(κ)` to `1 : Matrix (Fin d) (Fin d) ℝ`
     (`Dynamics.resnetStep_one_eq_uniformResnetStep`).
  2. Equation `\eqref{eq:micro}` displays `t ∈ [0, T]` alongside initial condition `x_i(t₀) = x_i⁰`;
     `Dynamics.IsNeuralODESolOn` is parameterized over general `[t₀, T]` and specialized to
     `t₀ = 0` for the mean-field flow on `[0, T]`.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2403_08690

namespace Dynamics

/-! ### 1. Componentwise Activation & Standard Activation Examples -/

section Activations

/-- Coordinatewise application of a scalar activation function `σ : ℝ → ℝ` on
`EuclideanSpace ℝ (Fin n)`. -/
def coordActivation (σ : ℝ → ℝ) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ σ (x.ofLp j))

/-- Definitional unfolding of `Dynamics.coordActivation`. -/
theorem coordActivation_def (σ : ℝ → ℝ) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    coordActivation σ x = WithLp.toLp 2 (fun j ↦ σ (x.ofLp j)) := by rfl

@[simp, grind =]
theorem coordActivation_apply (σ : ℝ → ℝ) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (coordActivation σ x).ofLp j = σ (x.ofLp j) := by rfl

@[simp]
theorem coordActivation_id {n : ℕ} :
    coordActivation id = (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  ext x j; simp

/-- Coordinatewise lift `Dynamics.coordActivation` preserves the Lipschitz constant of `σ` with
respect to the `L²` norm on `EuclideanSpace ℝ (Fin n)`. -/
theorem lipschitzWith_coordActivation {σ : ℝ → ℝ} {K : ℝ≥0} {n : ℕ} (hσ : LipschitzWith K σ) :
    LipschitzWith K (coordActivation (n := n) σ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj : ‖σ (x.ofLp j) - σ (y.ofLp j)‖ ≤ (K : ℝ) * ‖x.ofLp j - y.ofLp j‖ := by
    simpa only [dist_eq_norm] using hσ.dist_le_mul (x.ofLp j) (y.ofLp j)
  calc
    ‖(coordActivation σ x - coordActivation σ y).ofLp j‖ ^ 2
        = ‖σ (x.ofLp j) - σ (y.ofLp j)‖ ^ 2 := by simp
    _ ≤ ((K : ℝ) * ‖x.ofLp j - y.ofLp j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hj 2
    _ = (K : ℝ) ^ 2 * ‖(x - y).ofLp j‖ ^ 2 := by rw [mul_pow]; simp

/-- Coordinatewise lift `Dynamics.coordActivation` preserves continuity of `σ`. -/
theorem continuous_coordActivation {σ : ℝ → ℝ} {n : ℕ} (hσ : Continuous σ) :
    Continuous (coordActivation (n := n) σ) :=
  (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun j ↦ hσ.comp ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))

/-- Uniform scalar bound `|σ r| ≤ C` implies the Euclidean norm bound
`‖coordActivation σ x‖ ≤ √n * C` on `EuclideanSpace ℝ (Fin n)`. -/
theorem norm_coordActivation_le_of_abs_le {σ : ℝ → ℝ} {C : ℝ} {n : ℕ}
    (hσ : ∀ r, |σ r| ≤ C) (hC : 0 ≤ C) (x : EuclideanSpace ℝ (Fin n)) :
    ‖coordActivation σ x‖ ≤ Real.sqrt n * C := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc
    ∑ j : Fin n, ‖(coordActivation σ x).ofLp j‖ ^ 2
        ≤ ∑ _j : Fin n, C ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          simpa only [coordActivation_apply, Real.norm_eq_abs] using
            pow_le_pow_left₀ (abs_nonneg _) (hσ (x.ofLp j)) 2
    _ = (n : ℝ) * C ^ 2 := by simp

/-- Rectified linear unit (ReLU) scalar activation `r ↦ max 0 r`. -/
noncomputable def reluActivation (r : ℝ) : ℝ := max 0 r
/-- Definitional unfolding of `Dynamics.reluActivation`. -/
theorem reluActivation_def : reluActivation = fun r ↦ max 0 r := by rfl
/-- Pointwise evaluation of `Dynamics.reluActivation`. -/
theorem reluActivation_apply (r : ℝ) : reluActivation r = max 0 r := by rfl
/-- Nonnegativity of `Dynamics.reluActivation`. -/
theorem reluActivation_nonneg (r : ℝ) : 0 ≤ reluActivation r := le_max_left 0 r
/-- `Dynamics.reluActivation` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_reluActivation : LipschitzWith 1 reluActivation := by
  rw [reluActivation_def]; simpa using (LipschitzWith.const (0 : ℝ)).max LipschitzWith.id

/-- Logistic sigmoid scalar activation `r ↦ 1 / (1 + exp (-r))`. -/
noncomputable def sigmoidActivation (r : ℝ) : ℝ := 1 / (1 + Real.exp (-r))
/-- Definitional unfolding of `Dynamics.sigmoidActivation`. -/
theorem sigmoidActivation_def : sigmoidActivation = fun r ↦ 1 / (1 + Real.exp (-r)) := by rfl
/-- Pointwise evaluation of `Dynamics.sigmoidActivation`. -/
theorem sigmoidActivation_apply (r : ℝ) : sigmoidActivation r = 1 / (1 + Real.exp (-r)) := by rfl
/-- Strict positivity of `Dynamics.sigmoidActivation`. -/
theorem sigmoidActivation_pos (r : ℝ) : 0 < sigmoidActivation r := by
  rw [sigmoidActivation_apply]; positivity
/-- Strict upper bound `sigmoidActivation r < 1` for every `r : ℝ`. -/
theorem sigmoidActivation_lt_one (r : ℝ) : sigmoidActivation r < 1 := by
  rw [sigmoidActivation_apply, div_lt_one (by positivity)]; linarith [Real.exp_pos (-r)]
/-- Uniform bound `|sigmoidActivation r| ≤ 1` for every `r : ℝ`. -/
theorem abs_sigmoidActivation_le_one (r : ℝ) : |sigmoidActivation r| ≤ 1 :=
  abs_le.mpr ⟨by linarith [sigmoidActivation_pos r], (sigmoidActivation_lt_one r).le⟩

/-- `Dynamics.sigmoidActivation` is `(1 / 4)`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_sigmoidActivation : LipschitzWith (1 / 4) sigmoidActivation := by
  have hderiv (r : ℝ) :
      HasDerivAt sigmoidActivation (Real.exp (-r) / (1 + Real.exp (-r)) ^ 2) r := by
    have hg : HasDerivAt (fun s ↦ 1 + Real.exp (-s)) (-Real.exp (-r)) r := by
      simpa using (((hasDerivAt_id r).neg).exp).const_add (1 : ℝ)
    have hq := (hasDerivAt_const r (1 : ℝ)).div hg (by positivity : 1 + Real.exp (-r) ≠ 0)
    have hval : (0 * (1 + Real.exp (-r)) - 1 * -Real.exp (-r)) / (1 + Real.exp (-r)) ^ 2 =
        Real.exp (-r) / (1 + Real.exp (-r)) ^ 2 := by ring
    rw [hval] at hq
    exact hq.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (sigmoidActivation_apply s).symm)
  refine lipschitzWith_of_nnNorm_deriv_le (fun r ↦ (hderiv r).differentiableAt) fun r ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, (hderiv r).deriv, Real.norm_of_nonneg (by positivity),
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (1 - Real.exp (-r))]

/-- Hyperbolic tangent scalar activation `r ↦ Real.tanh r`. -/
noncomputable def tanhActivation (r : ℝ) : ℝ := Real.tanh r
/-- Definitional unfolding of `Dynamics.tanhActivation`. -/
theorem tanhActivation_def : tanhActivation = Real.tanh := by rfl
/-- Pointwise evaluation of `Dynamics.tanhActivation`. -/
theorem tanhActivation_apply (r : ℝ) : tanhActivation r = Real.tanh r := by rfl

/-- Uniform bound `|tanhActivation r| ≤ 1` for every `r : ℝ`. -/
theorem abs_tanhActivation_le_one (r : ℝ) : |tanhActivation r| ≤ 1 := by
  rw [tanhActivation_apply, Real.tanh_eq_sinh_div_cosh, abs_div,
    abs_of_pos (Real.cosh_pos r), div_le_one (Real.cosh_pos r)]
  refine (sq_le_sq₀ (abs_nonneg _) (Real.cosh_pos r).le).mp ?_
  rw [sq_abs]; linarith [Real.cosh_sq_sub_sinh_sq r]

/-- `Dynamics.tanhActivation` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_tanhActivation : LipschitzWith 1 tanhActivation := by
  have hderiv (r : ℝ) : HasDerivAt tanhActivation (1 / Real.cosh r ^ 2) r := by
    have hq := (Real.hasDerivAt_sinh r).div (Real.hasDerivAt_cosh r) (Real.cosh_pos r).ne'
    have hsq : Real.cosh r * Real.cosh r - Real.sinh r * Real.sinh r = 1 := by
      simpa only [sq] using Real.cosh_sq_sub_sinh_sq r
    rw [hsq] at hq
    exact hq.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      rw [tanhActivation_apply, Real.tanh_eq_sinh_div_cosh]; rfl)
  refine lipschitzWith_of_nnNorm_deriv_le (fun r ↦ (hderiv r).differentiableAt) fun r ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, (hderiv r).deriv, Real.norm_of_nonneg (by positivity),
    NNReal.coe_one, div_le_one (by positivity)]
  nlinarith [Real.one_le_cosh r]

/-- Continuity of `Dynamics.tanhActivation`. -/
theorem continuous_tanhActivation : Continuous tanhActivation :=
  lipschitzWith_tanhActivation.continuous

/-- Growing cosine unit (GCU) scalar activation `r ↦ r * cos r`. -/
noncomputable def gcuActivation (r : ℝ) : ℝ := r * Real.cos r
/-- Definitional unfolding of `Dynamics.gcuActivation`. -/
theorem gcuActivation_def : gcuActivation = fun r ↦ r * Real.cos r := by rfl
/-- Pointwise evaluation of `Dynamics.gcuActivation`. -/
theorem gcuActivation_apply (r : ℝ) : gcuActivation r = r * Real.cos r := by rfl
/-- Continuity of `Dynamics.gcuActivation`. -/
theorem continuous_gcuActivation : Continuous gcuActivation := continuous_id.mul Real.continuous_cos

end Activations

/-! ### 2. Discrete Residual Neural Network -/

section DiscreteResNet

/-- Single-layer propagation step `x ↦ A x + dt • σ(w x + b)` of a discrete Residual Neural
Network from `Fin n_in` neurons to `Fin n_out` neurons. -/
noncomputable def resnetStep (σ : ℝ → ℝ) {n_in n_out : ℕ} (dt : ℝ)
    (A w : Matrix (Fin n_out) (Fin n_in) ℝ) (b : EuclideanSpace ℝ (Fin n_out))
    (x : EuclideanSpace ℝ (Fin n_in)) : EuclideanSpace ℝ (Fin n_out) :=
  Matrix.toEuclideanLin A x + dt • coordActivation σ (Matrix.toEuclideanLin w x + b)

/-- Definitional unfolding of `Dynamics.resnetStep`. -/
theorem resnetStep_def (σ : ℝ → ℝ) {n_in n_out : ℕ} (dt : ℝ)
    (A w : Matrix (Fin n_out) (Fin n_in) ℝ) (b : EuclideanSpace ℝ (Fin n_out))
    (x : EuclideanSpace ℝ (Fin n_in)) :
    resnetStep σ dt A w b x =
      Matrix.toEuclideanLin A x + dt • coordActivation σ (Matrix.toEuclideanLin w x + b) := by
  rfl

@[simp, grind =]
theorem resnetStep_apply (σ : ℝ → ℝ) {n_in n_out : ℕ} (dt : ℝ)
    (A w : Matrix (Fin n_out) (Fin n_in) ℝ) (b : EuclideanSpace ℝ (Fin n_out))
    (x : EuclideanSpace ℝ (Fin n_in)) (j : Fin n_out) :
    (resnetStep σ dt A w b x).ofLp j =
      A.mulVec x.ofLp j + dt * σ (w.mulVec x.ofLp j + b.ofLp j) := by
  simp [resnetStep, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]

@[simp]
theorem resnetStep_zero_dt (σ : ℝ → ℝ) {n_in n_out : ℕ}
    (A w : Matrix (Fin n_out) (Fin n_in) ℝ) (b : EuclideanSpace ℝ (Fin n_out))
    (x : EuclideanSpace ℝ (Fin n_in)) :
    resnetStep σ 0 A w b x = Matrix.toEuclideanLin A x := by simp [resnetStep]

section Rollout

variable (σ : ℝ → ℝ) {L : ℕ} (N : Fin (L + 2) → ℕ) (dt : ℝ)
  (A w : ∀ k : Fin (L + 1), Matrix (Fin (N k.succ)) (Fin (N k.castSucc)) ℝ)
  (b : ∀ k : Fin (L + 1), EuclideanSpace ℝ (Fin (N k.succ)))
  (x₀ : EuclideanSpace ℝ (Fin (N 0)))

/-- Multi-layer ResNet propagation across `L` hidden layers (`κ = 0, ..., L + 1`) with layer
widths `N : Fin (L + 2) → ℕ`, initialized at `x₀` in layer `0`. -/
noncomputable def resnetRollout : ∀ k : Fin (L + 2), EuclideanSpace ℝ (Fin (N k)) :=
  Fin.induction x₀ (fun k xk ↦ resnetStep σ dt (A k) (w k) (b k) xk)

/-- Definitional unfolding of `Dynamics.resnetRollout`. -/
theorem resnetRollout_def :
    resnetRollout σ N dt A w b x₀ =
      Fin.induction x₀ (fun k xk ↦ resnetStep σ dt (A k) (w k) (b k) xk) := by rfl

@[simp, grind =]
theorem resnetRollout_zero : resnetRollout σ N dt A w b x₀ 0 = x₀ := by
  unfold resnetRollout; exact Fin.induction_zero _ _

@[simp, grind =]
theorem resnetRollout_succ (k : Fin (L + 1)) :
    resnetRollout σ N dt A w b x₀ k.succ =
      resnetStep σ dt (A k) (w k) (b k) (resnetRollout σ N dt A w b x₀ k.castSucc) := by
  unfold resnetRollout; exact Fin.induction_succ _ _ k

end Rollout

/-- Empirical supervised loss `(M : ℝ)⁻¹ * ∑ i, ℓ (x_out i - y i)` over `M` output-target pairs. -/
noncomputable def discreteResnetLoss {M n_out : ℕ} [NeZero M]
    (ℓ : EuclideanSpace ℝ (Fin n_out) → ℝ) (x_out y : Fin M → EuclideanSpace ℝ (Fin n_out)) : ℝ :=
  have := NeZero.ne M
  (M : ℝ)⁻¹ * ∑ i : Fin M, ℓ (x_out i - y i)

/-- Definitional unfolding of `Dynamics.discreteResnetLoss`. -/
theorem discreteResnetLoss_def {M n_out : ℕ} [NeZero M] (ℓ : EuclideanSpace ℝ (Fin n_out) → ℝ)
    (x_out y : Fin M → EuclideanSpace ℝ (Fin n_out)) :
    discreteResnetLoss ℓ x_out y = (M : ℝ)⁻¹ * ∑ i : Fin M, ℓ (x_out i - y i) := by rfl

/-- Nonnegativity of `Dynamics.discreteResnetLoss` when `ℓ` is pointwise nonnegative. -/
theorem discreteResnetLoss_nonneg {M n_out : ℕ} [NeZero M]
    {ℓ : EuclideanSpace ℝ (Fin n_out) → ℝ} (hℓ : ∀ z, 0 ≤ ℓ z)
    (x_out y : Fin M → EuclideanSpace ℝ (Fin n_out)) :
    0 ≤ discreteResnetLoss ℓ x_out y :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)) (Finset.sum_nonneg fun i _ ↦ hℓ (x_out i - y i))

/-- For a nonnegative loss `ℓ` and nonempty dataset (`[NeZero M]`), `Dynamics.discreteResnetLoss`
vanishes if and only if every residual `x_out i - y i` has zero loss. -/
theorem discreteResnetLoss_eq_zero_iff {M n_out : ℕ} [NeZero M]
    {ℓ : EuclideanSpace ℝ (Fin n_out) → ℝ} (hℓ : ∀ z, 0 ≤ ℓ z)
    {x_out y : Fin M → EuclideanSpace ℝ (Fin n_out)} :
    discreteResnetLoss ℓ x_out y = 0 ↔ ∀ i : Fin M, ℓ (x_out i - y i) = 0 := by
  have hM : (M : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne M))
  rw [discreteResnetLoss_def, mul_eq_zero, or_iff_right hM,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hℓ (x_out i - y i))]
  simp

/-- When `ℓ` is nonnegative and vanishes only at `0`, `Dynamics.discreteResnetLoss` vanishes if and
only if the predictions equal the targets (`x_out = y`). -/
theorem discreteResnetLoss_eq_zero_iff_eq {M n_out : ℕ} [NeZero M]
    {ℓ : EuclideanSpace ℝ (Fin n_out) → ℝ} (hℓ : ∀ z, 0 ≤ ℓ z) (hℓ₀ : ∀ z, ℓ z = 0 ↔ z = 0)
    {x_out y : Fin M → EuclideanSpace ℝ (Fin n_out)} :
    discreteResnetLoss ℓ x_out y = 0 ↔ x_out = y := by
  rw [discreteResnetLoss_eq_zero_iff hℓ, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [hℓ₀, sub_eq_zero]

end DiscreteResNet

/-! ### 3. Constant-Width Assumption & Neural Differential Equations -/

section NeuralODE

/-- Constant-width forward-Euler ResNet step `x ↦ x + dt • σ(w x + b)` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def uniformResnetStep (σ : ℝ → ℝ) {d : ℕ} (dt : ℝ)
    (w : Matrix (Fin d) (Fin d) ℝ) (b x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  x + dt • coordActivation σ (Matrix.toEuclideanLin w x + b)

/-- Definitional unfolding of `Dynamics.uniformResnetStep`. -/
theorem uniformResnetStep_def (σ : ℝ → ℝ) {d : ℕ} (dt : ℝ)
    (w : Matrix (Fin d) (Fin d) ℝ) (b x : EuclideanSpace ℝ (Fin d)) :
    uniformResnetStep σ dt w b x = x + dt • coordActivation σ (Matrix.toEuclideanLin w x + b) := by
  rfl

@[simp, grind =]
theorem uniformResnetStep_apply (σ : ℝ → ℝ) {d : ℕ} (dt : ℝ)
    (w : Matrix (Fin d) (Fin d) ℝ) (b x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (uniformResnetStep σ dt w b x).ofLp j = x.ofLp j + dt * σ (w.mulVec x.ofLp j + b.ofLp j) := by
  simp [uniformResnetStep, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]

@[simp]
theorem uniformResnetStep_zero_dt (σ : ℝ → ℝ) {d : ℕ}
    (w : Matrix (Fin d) (Fin d) ℝ) (b x : EuclideanSpace ℝ (Fin d)) :
    uniformResnetStep σ 0 w b x = x := by simp [uniformResnetStep]

/-- With identity skip-connection matrix `A = 1`, `Dynamics.resnetStep` on constant-width layers
`Fin d` reduces to the explicit forward-Euler step `Dynamics.uniformResnetStep`. -/
@[simp, grind =]
theorem resnetStep_one_eq_uniformResnetStep (σ : ℝ → ℝ) {d : ℕ} (dt : ℝ)
    (w : Matrix (Fin d) (Fin d) ℝ) (b x : EuclideanSpace ℝ (Fin d)) :
    resnetStep σ dt (1 : Matrix (Fin d) (Fin d) ℝ) w b x = uniformResnetStep σ dt w b x := by
  simp [resnetStep, uniformResnetStep]

/-- Time-dependent velocity field `(t, x) ↦ σ(w(t) x + b(t))` of the continuous neural
differential equation on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def neuralODEField (σ : ℝ → ℝ) {d : ℕ} (w : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  coordActivation σ (Matrix.toEuclideanLin (w t) x + b t)

/-- Definitional unfolding of `Dynamics.neuralODEField`. -/
theorem neuralODEField_def (σ : ℝ → ℝ) {d : ℕ} (w : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    neuralODEField σ w b t x = coordActivation σ (Matrix.toEuclideanLin (w t) x + b t) := by rfl

@[simp, grind =]
theorem neuralODEField_apply (σ : ℝ → ℝ) {d : ℕ} (w : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (neuralODEField σ w b t x).ofLp j = σ ((w t).mulVec x.ofLp j + (b t).ofLp j) := by
  simp [neuralODEField, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]

@[simp]
theorem neuralODEField_id {d : ℕ} (w : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    neuralODEField id w b t x = Matrix.toEuclideanLin (w t) x + b t := by simp [neuralODEField]

/-- `Dynamics.uniformResnetStep` evaluated at `(w t, b t)` is the forward-Euler step of
`Dynamics.neuralODEField`. -/
theorem uniformResnetStep_eq_add_smul_neuralODEField (σ : ℝ → ℝ) {d : ℕ} (dt : ℝ)
    (w : ℝ → Matrix (Fin d) (Fin d) ℝ) (b : ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    uniformResnetStep σ dt (w t) (b t) x = x + dt • neuralODEField σ w b t x := by rfl

/-- Carathéodory / integral solution predicate on `[t₀, T]` for the neural differential equation
`x'(t) = σ(w(t) x(t) + b(t))` with initial value `x(t₀) = x₀`. -/
def IsNeuralODESolOn (σ : ℝ → ℝ) {d : ℕ} (w : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin d)) (t₀ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (x : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ContinuousOn x (Set.Icc t₀ T) ∧
    IntegrableOn (fun s ↦ neuralODEField σ w b s (x s)) (Set.Icc t₀ T) ∧
    ∀ t ∈ Set.Icc t₀ T, x t = x₀ + ∫ s in t₀..t, neuralODEField σ w b s (x s)

section SolAPI

variable {σ : ℝ → ℝ} {d : ℕ} {w : ℝ → Matrix (Fin d) (Fin d) ℝ}
  {b : ℝ → EuclideanSpace ℝ (Fin d)} {t₀ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
  {x : ℝ → EuclideanSpace ℝ (Fin d)}

/-- Definitional unfolding of `Dynamics.IsNeuralODESolOn`. -/
theorem isNeuralODESolOn_def (σ : ℝ → ℝ) (w : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin d)) (t₀ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (x : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsNeuralODESolOn σ w b t₀ T x₀ x =
      (ContinuousOn x (Set.Icc t₀ T) ∧
        IntegrableOn (fun s ↦ neuralODEField σ w b s (x s)) (Set.Icc t₀ T) ∧
        ∀ t ∈ Set.Icc t₀ T, x t = x₀ + ∫ s in t₀..t, neuralODEField σ w b s (x s)) := by
  rfl

/-- Equivalence unfolding `Dynamics.IsNeuralODESolOn` into continuity, integrability, and the
integral equation on `[t₀, T]`. -/
theorem isNeuralODESolOn_iff :
    IsNeuralODESolOn σ w b t₀ T x₀ x ↔
      ContinuousOn x (Set.Icc t₀ T) ∧
        IntegrableOn (fun s ↦ neuralODEField σ w b s (x s)) (Set.Icc t₀ T) ∧
        ∀ t ∈ Set.Icc t₀ T, x t = x₀ + ∫ s in t₀..t, neuralODEField σ w b s (x s) := by
  rfl

/-- Continuity on `[t₀, T]` of a solution satisfying `Dynamics.IsNeuralODESolOn`. -/
theorem IsNeuralODESolOn.continuousOn (hx : IsNeuralODESolOn σ w b t₀ T x₀ x) :
    ContinuousOn x (Set.Icc t₀ T) :=
  hx.1

/-- Integrability on `[t₀, T]` of the velocity field along a solution satisfying
`Dynamics.IsNeuralODESolOn`. -/
theorem IsNeuralODESolOn.integrableOn (hx : IsNeuralODESolOn σ w b t₀ T x₀ x) :
    IntegrableOn (fun s ↦ neuralODEField σ w b s (x s)) (Set.Icc t₀ T) :=
  hx.2.1

/-- Interval integrability on `t₀..T` of the velocity field along a solution satisfying
`Dynamics.IsNeuralODESolOn` when `t₀ ≤ T`. -/
theorem IsNeuralODESolOn.intervalIntegrable (hx : IsNeuralODESolOn σ w b t₀ T x₀ x)
    (hT : t₀ ≤ T) :
    IntervalIntegrable (fun s ↦ neuralODEField σ w b s (x s)) volume t₀ T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hx.integrableOn

/-- Integral representation on `[t₀, T]` of a solution satisfying `Dynamics.IsNeuralODESolOn`. -/
theorem IsNeuralODESolOn.eq_add_integral (hx : IsNeuralODESolOn σ w b t₀ T x₀ x)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    x t = x₀ + ∫ s in t₀..t, neuralODEField σ w b s (x s) :=
  hx.2.2 t ht

/-- Initial-value evaluation `x t₀ = x₀` for any solution satisfying `Dynamics.IsNeuralODESolOn`
when `t₀ ≤ T`. -/
theorem IsNeuralODESolOn.init (hx : IsNeuralODESolOn σ w b t₀ T x₀ x) (hT : t₀ ≤ T) :
    x t₀ = x₀ := by
  simpa using hx.2.2 t₀ ⟨le_rfl, hT⟩

/-- Every continuous trajectory `x` on `[t₀, T]` with `x t₀ = x₀`, integrable velocity field on
`[t₀, T]`, and derivative `neuralODEField σ w b t (x t)` within `[t₀, T]` on `(t₀, T)` satisfies
`Dynamics.IsNeuralODESolOn`. -/
theorem isNeuralODESolOn_of_hasDerivWithinAt
    (hcont : ContinuousOn x (Set.Icc t₀ T)) (hx₀ : x t₀ = x₀)
    (hderiv : ∀ t ∈ Set.Ioo t₀ T,
      HasDerivWithinAt x (neuralODEField σ w b t (x t)) (Set.Icc t₀ T) t)
    (hint : IntegrableOn (fun s ↦ neuralODEField σ w b s (x s)) (Set.Icc t₀ T)) :
    IsNeuralODESolOn σ w b t₀ T x₀ x := by
  refine ⟨hcont, hint, fun t ht ↦ ?_⟩
  have hsub : Set.Icc t₀ t ⊆ Set.Icc t₀ T := Set.Icc_subset_Icc_right ht.2
  have hint_t : IntervalIntegrable (fun s ↦ neuralODEField σ w b s (x s)) volume t₀ t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hint.mono_set hsub)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hcont.mono hsub)
    (fun s hs ↦ (hderiv s ⟨hs.1, hs.2.trans_le ht.2⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))) hint_t
  rw [hftc, hx₀, add_sub_cancel]

end SolAPI

/-- Terminal training loss `(M : ℝ)⁻¹ * ∑ i, ℓ (xT i - y i)` of the continuous microscopic neural
ODE control problem over `M` particles in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def microTrainingLoss {M d : ℕ} [NeZero M]
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (xT y : Fin M → EuclideanSpace ℝ (Fin d)) : ℝ :=
  have := NeZero.ne M
  (M : ℝ)⁻¹ * ∑ i : Fin M, ℓ (xT i - y i)

/-- Definitional unfolding of `Dynamics.microTrainingLoss`. -/
theorem microTrainingLoss_def {M d : ℕ} [NeZero M]
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (xT y : Fin M → EuclideanSpace ℝ (Fin d)) :
    microTrainingLoss ℓ xT y = (M : ℝ)⁻¹ * ∑ i : Fin M, ℓ (xT i - y i) := by
  rfl

/-- Agreement of `Dynamics.microTrainingLoss` with `Dynamics.discreteResnetLoss` on constant-width
output states. -/
theorem microTrainingLoss_eq_discreteResnetLoss {M d : ℕ} [NeZero M]
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (xT y : Fin M → EuclideanSpace ℝ (Fin d)) :
    microTrainingLoss ℓ xT y = discreteResnetLoss ℓ xT y := by
  rfl

/-- Nonnegativity of `Dynamics.microTrainingLoss` when `ℓ` is pointwise nonnegative. -/
theorem microTrainingLoss_nonneg {M d : ℕ} [NeZero M]
    {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : ∀ z, 0 ≤ ℓ z)
    (xT y : Fin M → EuclideanSpace ℝ (Fin d)) :
    0 ≤ microTrainingLoss ℓ xT y :=
  discreteResnetLoss_nonneg hℓ xT y

end NeuralODE

end Papers.arxiv_2403_08690.Dynamics

end
