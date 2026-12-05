module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianluca Audone, Francesco Della Santa,
   Emma Perracchione, Sandra Pieraccini, "A Recipe for Learning Variably Scaled Kernels via
   Discontinuous Neural Networks", arXiv:2407.10651v2, https://arxiv.org/abs/2407.10651v2, DOI:
   https://doi.org/10.1016/j.cam.2025.116653. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Discontinuous Neural Network Layers and Residual Architecture

This module formalizes discontinuous neural network ($\delta$NN) layers with trainable jump
parameters alongside the residual $\delta$NN architecture used to learn variably scaled kernel
(VSK) scaling functions in *A Recipe for Learning Variably Scaled Kernels via Discontinuous
Neural Networks* (`arXiv:2407.10651v2`).

## Main declarations

- **Right-continuous Heaviside step and ELU activation**:
  - `DiscontinuousNeuralNetwork.heavisideStep`,
    `DiscontinuousNeuralNetwork.tendsto_heavisideStep_nhdsLT_zero`,
    `DiscontinuousNeuralNetwork.tendsto_heavisideStep_nhdsGE_zero`,
    `DiscontinuousNeuralNetwork.not_continuousAt_heavisideStep_zero`: right-continuous Heaviside
    step function equal to $1$ on $[0, \infty)$ and $0$ on $(-\infty, 0)$, its one-sided limits at
    $0$, and discontinuity at $0$.
  - `DiscontinuousNeuralNetwork.elu`, `DiscontinuousNeuralNetwork.strictMono_elu`,
    `DiscontinuousNeuralNetwork.continuous_elu`, `DiscontinuousNeuralNetwork.hasDerivAt_elu`,
    `DiscontinuousNeuralNetwork.contDiff_one_elu`,
    `DiscontinuousNeuralNetwork.not_contDiff_two_elu`: Exponential Linear Unit activation, its
    strict monotonicity, $C^1$ regularity, and sharpness ($\notin C^2$).
- **Fully-connected and discontinuous layers**:
  - `DiscontinuousNeuralNetwork.fcLayer`, `DiscontinuousNeuralNetwork.fcLayer_eq_affineLayer`,
    `DiscontinuousNeuralNetwork.continuous_fcLayer`,
    `DiscontinuousNeuralNetwork.contDiff_fcLayer`, `DiscontinuousNeuralNetwork.FCLayer`:
    transpose-weight fully-connected layer $\boldsymbol{\sigma}(\mathsf{W}^{\intercal}\boldsymbol{x}
    + \boldsymbol{b})$ bridged to `NeuralNetwork.AffineLayer`.
  - `DiscontinuousNeuralNetwork.deltaLayer`, `DiscontinuousNeuralNetwork.deltaLayer_apply_ite`,
    `DiscontinuousNeuralNetwork.deltaLayer_zero_jump`,
    `DiscontinuousNeuralNetwork.DiscontinuousLayer`: discontinuous layer
    $\boldsymbol{\sigma}(\mathsf{W}^{\intercal}\boldsymbol{x} + \boldsymbol{b}) +
    \boldsymbol{\alpha} \odot \boldsymbol{\mathcal{H}}(\mathsf{W}^{\intercal}\boldsymbol{x} +
    \boldsymbol{b})$ and its componentwise threshold-jump identity.
  - `DiscontinuousNeuralNetwork.tendsto_deltaLayer_ray_nhdsGT`,
    `DiscontinuousNeuralNetwork.tendsto_deltaLayer_ray_nhdsLT`,
    `DiscontinuousNeuralNetwork.tendsto_deltaLayer_jump_across_hyperplane`,
    `DiscontinuousNeuralNetwork.continuousAt_deltaLayer_hyperplane_iff`,
    `DiscontinuousNeuralNetwork.not_continuousAt_deltaLayer_hyperplane_iff`: directional jump of
    exact height $\alpha_j$ across the affine interface hyperplane
    $(\mathsf{W}^{\intercal}\boldsymbol{x} + \boldsymbol{b})_j = 0$ and sharp continuity
    characterization when the $j$-th weight column is nonzero.
- **Multi-layer $\delta$NN chains and Appendix A residual $\delta$NN architecture**:
  - `DiscontinuousNeuralNetwork.ResidualBlock`, `DiscontinuousNeuralNetwork.DeltaBlockStage`,
    `DiscontinuousNeuralNetwork.DeltaChain`: residual blocks, three-part discontinuous stages, and
    inductive multi-layer chains with flat parameter-vector realizations `ofParams` (surjective on
    layers, blocks, stages, and `ResidualDeltaNet`).
  - `DiscontinuousNeuralNetwork.ResidualDeltaNet`, `DiscontinuousNeuralNetwork.AppendixADeltaNet`,
    `DiscontinuousNeuralNetwork.ResidualDeltaNet.fBarParam`,
    `DiscontinuousNeuralNetwork.appendixAScalingParam`: exact residual $\delta$NN architecture
    ($\mathbb{R}^2 \to \mathbb{R}$ with hidden width $128$ and jump-layer width $16$) and its flat
    parameterization.
  - `DiscontinuousNeuralNetwork.contDiff_one_evalScalar_appendixA_of_zero_jumps`,
    `DiscontinuousNeuralNetwork.stepAppendixANet`,
    `DiscontinuousNeuralNetwork.not_continuousOn_stepAppendixANet_unitSquare`: global $C^1$
    smoothness of `AppendixADeltaNet` in the zero-jump regime and explicit unit-square jump
    discontinuity across $x_0 = 1/2$ in the nonzero-jump regime.

## Source correspondence

Corresponds to `arXiv:2407.10651v2` (declarations live in
`Papers.arxiv_2407_10651.DiscontinuousNeuralNetwork`):
- Section 3.2 (Eqs. (8)–(9)): `heavisideStep`,
  `fcLayer`, `FCLayer`, `deltaLayer`, `DiscontinuousLayer`, `deltaLayer_apply_ite`,
  `deltaLayer_zero_jump`, `tendsto_deltaLayer_ray_nhdsGT`, `tendsto_deltaLayer_ray_nhdsLT`,
  `tendsto_deltaLayer_jump_across_hyperplane`, `not_continuousAt_deltaLayer_hyperplane_iff`.
- Section 4.1 and Appendix A (item 3):
  `elu`, `contDiff_one_elu`, `not_contDiff_two_elu`, `ResidualBlock`, `DeltaBlockStage`,
  `DeltaChain`, `ResidualDeltaNet`, `AppendixADeltaNet`,
  `contDiff_one_evalScalar_appendixA_of_zero_jumps`, `stepAppendixANet`,
  `not_continuousOn_stepAppendixANet_unitSquare`.
-/

@[expose] public section

open scoped Matrix Topology

namespace Papers.arxiv_2407_10651.DiscontinuousNeuralNetwork

/-! ### 1. Right-Continuous Heaviside Step Function and ELU Activation -/

section Activations

/-- Right-continuous Heaviside step function equal to `1` on `[0, ∞)` and `0` on `(-∞, 0)`. -/
noncomputable def heavisideStep (t : ℝ) : ℝ := if 0 ≤ t then 1 else 0

lemma heavisideStep_def (t : ℝ) : heavisideStep t = if 0 ≤ t then 1 else 0 := rfl

@[simp, grind =]
theorem heavisideStep_zero : heavisideStep 0 = 1 := by simp [heavisideStep_def]

/-- `heavisideStep` evaluates to `1` on nonnegative inputs. -/
@[grind =]
theorem heavisideStep_of_nonneg {t : ℝ} (ht : 0 ≤ t) : heavisideStep t = 1 := by
  simp [heavisideStep_def, ht]

/-- `heavisideStep` evaluates to `0` on strictly negative inputs. -/
@[grind =]
theorem heavisideStep_of_neg {t : ℝ} (ht : t < 0) : heavisideStep t = 0 := by
  simp [heavisideStep_def, not_le.mpr ht]

/-- `heavisideStep` is everywhere nonnegative. -/
theorem heavisideStep_nonneg (t : ℝ) : 0 ≤ heavisideStep t := by
  rw [heavisideStep_def]; split_ifs <;> norm_num

/-- `heavisideStep` is bounded above by `1`. -/
theorem heavisideStep_le_one (t : ℝ) : heavisideStep t ≤ 1 := by
  rw [heavisideStep_def]; split_ifs <;> norm_num

/-- `heavisideStep` is monotone on `ℝ`. -/
theorem monotone_heavisideStep : Monotone heavisideStep := by
  intro a b hab
  by_cases ha : 0 ≤ a
  · rw [heavisideStep_of_nonneg ha, heavisideStep_of_nonneg (ha.trans hab)]
  · rw [heavisideStep_of_neg (lt_of_not_ge ha)]; exact heavisideStep_nonneg b

/-- `heavisideStep` is continuous at every nonzero real number. -/
theorem continuousAt_heavisideStep_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    ContinuousAt heavisideStep t := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hneg] with s hs using (heavisideStep_of_neg hs).symm
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [Ioi_mem_nhds hpos] with s hs using (heavisideStep_of_nonneg hs.le).symm

/-- Left-hand limit of `heavisideStep` at `0` equals `0`. -/
theorem tendsto_heavisideStep_nhdsLT_zero : Filter.Tendsto heavisideStep (𝓝[<] 0) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht using (heavisideStep_of_neg ht).symm

/-- Right-hand limit of `heavisideStep` on `[0, ∞)` at `0` equals `1`. -/
theorem tendsto_heavisideStep_nhdsGE_zero : Filter.Tendsto heavisideStep (𝓝[≥] 0) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht using (heavisideStep_of_nonneg ht).symm

/-- Strict right-hand limit of `heavisideStep` on `(0, ∞)` at `0` equals `1`. -/
theorem tendsto_heavisideStep_nhdsGT_zero : Filter.Tendsto heavisideStep (𝓝[>] 0) (𝓝 1) :=
  tendsto_heavisideStep_nhdsGE_zero.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)

/-- `heavisideStep` is discontinuous at `0`. -/
theorem not_continuousAt_heavisideStep_zero : ¬ ContinuousAt heavisideStep 0 := by
  intro hc
  have h1 : Filter.Tendsto heavisideStep (𝓝[<] 0) (𝓝 1) := by
    simpa [heavisideStep_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_heavisideStep_nhdsLT_zero h1
  norm_num at h01

/-- Exponential Linear Unit (ELU) activation function equal to `t` for `0 ≤ t` and
`Real.exp t - 1` for `t < 0`. -/
noncomputable def elu (t : ℝ) : ℝ := if 0 ≤ t then t else Real.exp t - 1

lemma elu_def (t : ℝ) : elu t = if 0 ≤ t then t else Real.exp t - 1 := rfl

@[simp, grind =]
theorem elu_zero : elu 0 = 0 := by simp [elu_def]

/-- `elu` acts as the identity on `[0, ∞)`. -/
@[grind =]
theorem elu_of_nonneg {t : ℝ} (ht : 0 ≤ t) : elu t = t := by simp [elu_def, ht]

/-- `elu` equals `Real.exp t - 1` on `(-∞, 0)`. -/
@[grind =]
theorem elu_of_neg {t : ℝ} (ht : t < 0) : elu t = Real.exp t - 1 := by
  simp [elu_def, not_le.mpr ht]

/-- `elu` agrees with `Real.exp t - 1` on all of `(-∞, 0]`, including at `t = 0`. -/
theorem elu_of_nonpos {t : ℝ} (ht : t ≤ 0) : elu t = Real.exp t - 1 := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · exact elu_of_neg hlt
  · simp

/-- `elu` is strictly increasing on `ℝ`. -/
theorem strictMono_elu : StrictMono elu := by
  intro a b hab
  by_cases ha : 0 ≤ a
  · rw [elu_of_nonneg ha, elu_of_nonneg (ha.trans hab.le)]; exact hab
  · have ha' : a < 0 := lt_of_not_ge ha
    rw [elu_of_neg ha']
    by_cases hb : 0 ≤ b
    · rw [elu_of_nonneg hb]
      linarith [show Real.exp a < 1 by simpa using Real.exp_lt_exp.mpr ha']
    · rw [elu_of_neg (lt_of_not_ge hb)]; linarith [Real.exp_lt_exp.mpr hab]

/-- Derivative formula for `elu`: `1` on `[0, ∞)` and `Real.exp t` on `(-∞, 0)`, matching at `0`
where both one-sided derivatives equal `1`. -/
theorem hasDerivAt_elu (t : ℝ) : HasDerivAt elu (if 0 ≤ t then 1 else Real.exp t) t := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · simp only [not_le.mpr hneg, ↓reduceIte]
    refine ((Real.hasDerivAt_exp t).sub_const 1).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hneg] with s hs using elu_of_neg hs
  · simp only [le_refl, ↓reduceIte]
    have hleft : HasDerivWithinAt elu 1 (Set.Iic 0) 0 := by
      have hexp : HasDerivWithinAt (fun s : ℝ ↦ Real.exp s - 1) 1 (Set.Iic 0) 0 := by
        simpa using ((Real.hasDerivAt_exp 0).sub_const 1).hasDerivWithinAt
      exact hexp.congr (fun s hs ↦ elu_of_nonpos hs) (by simp)
    have hright : HasDerivWithinAt elu 1 (Set.Ici 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr (fun s hs ↦ elu_of_nonneg hs) elu_zero
    have hunion : HasDerivWithinAt elu 1 (Set.Iic 0 ∪ Set.Ici 0) 0 := hleft.union hright
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · simp only [hpos.le, ↓reduceIte]
    refine (hasDerivAt_id t).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hpos] with s hs using elu_of_nonneg hs.le

/-- `elu` is everywhere differentiable on `ℝ`. -/
theorem differentiable_elu : Differentiable ℝ elu := fun t ↦ (hasDerivAt_elu t).differentiableAt

/-- `elu` is continuous on `ℝ`. -/
theorem continuous_elu : Continuous elu := differentiable_elu.continuous

@[simp, grind =]
theorem deriv_elu (t : ℝ) : deriv elu t = if 0 ≤ t then 1 else Real.exp t :=
  (hasDerivAt_elu t).deriv

/-- `elu` is continuously differentiable (`C^1`) on `ℝ`. -/
theorem contDiff_one_elu : ContDiff ℝ 1 elu := by
  rw [contDiff_one_iff_deriv]
  refine ⟨differentiable_elu, ?_⟩
  rw [funext deriv_elu]
  exact Continuous.if_le continuous_const Real.continuous_exp continuous_const continuous_id
    (fun t ht ↦ by subst ht; simp)

/-- Sharpness of ELU regularity: `elu` is not `C^2` on `ℝ`, since `deriv elu` has right derivative
`0` and left derivative `1` at `0`. -/
theorem not_contDiff_two_elu : ¬ ContDiff ℝ 2 elu := by
  intro h2
  have h1 : ContDiff ℝ 1 (deriv elu) := ((contDiff_succ_iff_deriv (n := 1)).mp h2).2.2
  have hhas : HasDerivAt (deriv elu) (deriv (deriv elu) 0) 0 :=
    ((h1.differentiable (by norm_num)) 0).hasDerivAt
  have hright : HasDerivWithinAt (deriv elu) 0 (Set.Ici 0) 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr
      (fun s (hs : 0 ≤ s) ↦ by simp [deriv_elu, hs]) (by simp)
  have hleft : HasDerivWithinAt (deriv elu) 1 (Set.Iic 0) 0 := by
    have hexp : HasDerivWithinAt Real.exp 1 (Set.Iic 0) 0 := by
      simpa using (Real.hasDerivAt_exp 0).hasDerivWithinAt
    exact hexp.congr
      (fun s hs ↦ by
        rcases lt_or_eq_of_le hs with hlt | rfl
        · simp [deriv_elu, not_le.mpr hlt]
        · simp)
      (by simp)
  have hu_r := uniqueDiffOn_Ici (0 : ℝ) 0 le_rfl
  have hu_l := uniqueDiffOn_Iic (0 : ℝ) 0 le_rfl
  have hd0 : deriv (deriv elu) 0 = 0 :=
    (hhas.hasDerivWithinAt.derivWithin hu_r).symm.trans (hright.derivWithin hu_r)
  have hd1 : deriv (deriv elu) 0 = 1 :=
    (hhas.hasDerivWithinAt.derivWithin hu_l).symm.trans (hleft.derivWithin hu_l)
  linarith

end Activations

/-! ### 2. Fully-Connected Layers and Discontinuous Layers -/

section Layers

/-- Standard fully-connected layer mapping `x ∈ ℝ^{nIn}` to `σ.(Wᵀ *ᵥ x + b) ∈ ℝ^{nOut}` for
weight matrix `W ∈ ℝ^{nIn × nOut}` and bias vector `b ∈ ℝ^{nOut}`. -/
def fcLayer {nIn nOut : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin nIn) (Fin nOut) ℝ)
    (b : Fin nOut → ℝ) (x : Fin nIn → ℝ) : Fin nOut → ℝ :=
  NeuralNetwork.multidimAct σ (Wᵀ *ᵥ x + b)

lemma fcLayer_def {nIn nOut : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin nIn) (Fin nOut) ℝ)
    (b : Fin nOut → ℝ) (x : Fin nIn → ℝ) :
    fcLayer σ W b x = NeuralNetwork.multidimAct σ (Wᵀ *ᵥ x + b) := rfl

@[simp, grind =]
theorem fcLayer_apply {nIn nOut : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin nIn) (Fin nOut) ℝ)
    (b : Fin nOut → ℝ) (x : Fin nIn → ℝ) (j : Fin nOut) :
    fcLayer σ W b x j = σ ((Wᵀ *ᵥ x + b) j) := rfl

/-- Exact bridge between `fcLayer` (with `W ∈ ℝ^{nIn × nOut}`) and `NeuralNetwork.AffineLayer`
(with `weight = Wᵀ ∈ ℝ^{nOut × nIn}`). -/
theorem fcLayer_eq_affineLayer {nIn nOut : ℕ} (σ : ℝ → ℝ)
    (W : Matrix (Fin nIn) (Fin nOut) ℝ) (b : Fin nOut → ℝ) (x : Fin nIn → ℝ) :
    fcLayer σ W b x =
      NeuralNetwork.multidimAct σ
        (({ weight := Wᵀ, bias := b } : NeuralNetwork.AffineLayer nIn nOut).eval x) := rfl

/-- If the scalar activation `σ` is continuous, then `fcLayer σ W b` is continuous. -/
theorem continuous_fcLayer {nIn nOut : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (W : Matrix (Fin nIn) (Fin nOut) ℝ) (b : Fin nOut → ℝ) :
    Continuous (fcLayer σ W b) := by
  rw [funext (fcLayer_eq_affineLayer σ W b)]
  exact (NeuralNetwork.continuous_multidimAct hσ).comp
    ({ weight := Wᵀ, bias := b } : NeuralNetwork.AffineLayer nIn nOut).continuous_eval

/-- If the scalar activation `σ` is `ContDiff ℝ k`, then `fcLayer σ W b` is `ContDiff ℝ k`. -/
theorem contDiff_fcLayer {nIn nOut : ℕ} {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    (W : Matrix (Fin nIn) (Fin nOut) ℝ) (b : Fin nOut → ℝ) :
    ContDiff ℝ k (fcLayer σ W b) := by
  rw [funext (fcLayer_eq_affineLayer σ W b)]
  exact (NeuralNetwork.contDiff_multidimAct hσ).comp
    ({ weight := Wᵀ, bias := b } : NeuralNetwork.AffineLayer nIn nOut).contDiff_eval

/-- Bundled fully-connected layer storing weight matrix `weight ∈ ℝ^{nIn × nOut}` and bias vector
`bias ∈ ℝ^{nOut}`. -/
@[ext]
structure FCLayer (nIn nOut : ℕ) where
  /-- Weight matrix `W ∈ ℝ^{nIn × nOut}`. -/
  weight : Matrix (Fin nIn) (Fin nOut) ℝ
  /-- Bias vector `b ∈ ℝ^{nOut}`. -/
  bias : Fin nOut → ℝ

namespace FCLayer

/-- Scalar parameter dimension `nOut * (nIn + 1)` of an `FCLayer nIn nOut`. -/
def paramDim (nIn nOut : ℕ) : ℕ := nOut * (nIn + 1)

@[simp, grind =] lemma paramDim_eq (nIn nOut : ℕ) : paramDim nIn nOut = nOut * (nIn + 1) := rfl

/-- Number of scalar parameters `nOut * (nIn + 1)` in an `FCLayer`. -/
def paramCount {nIn nOut : ℕ} (_ : FCLayer nIn nOut) : ℕ := nOut * (nIn + 1)

@[simp, grind =] lemma paramCount_eq {nIn nOut : ℕ} (L : FCLayer nIn nOut) :
    L.paramCount = nOut * (nIn + 1) := rfl

/-- Equivalence between `FCLayer nIn nOut` and `NeuralNetwork.AffineLayer nIn nOut` via matrix
transposition. -/
def equivAffineLayer {nIn nOut : ℕ} : FCLayer nIn nOut ≃ NeuralNetwork.AffineLayer nIn nOut where
  toFun L := ⟨L.weightᵀ, L.bias⟩
  invFun A := ⟨A.weightᵀ, A.bias⟩
  left_inv L := by ext <;> rfl
  right_inv A := by ext <;> rfl

@[simp, grind =] lemma equivAffineLayer_apply_weight {nIn nOut : ℕ} (L : FCLayer nIn nOut) :
    (equivAffineLayer L).weight = L.weightᵀ := rfl

@[simp, grind =] lemma equivAffineLayer_apply_bias {nIn nOut : ℕ} (L : FCLayer nIn nOut) :
    (equivAffineLayer L).bias = L.bias := rfl

@[simp, grind =] lemma equivAffineLayer_symm_apply_weight {nIn nOut : ℕ}
    (A : NeuralNetwork.AffineLayer nIn nOut) : (equivAffineLayer.symm A).weight = A.weightᵀ := rfl

@[simp, grind =] lemma equivAffineLayer_symm_apply_bias {nIn nOut : ℕ}
    (A : NeuralNetwork.AffineLayer nIn nOut) : (equivAffineLayer.symm A).bias = A.bias := rfl

/-- Evaluate an `FCLayer` with scalar activation `σ : ℝ → ℝ`. -/
def eval {nIn nOut : ℕ} (L : FCLayer nIn nOut) (σ : ℝ → ℝ) (x : Fin nIn → ℝ) : Fin nOut → ℝ :=
  fcLayer σ L.weight L.bias x

lemma eval_def {nIn nOut : ℕ} (L : FCLayer nIn nOut) (σ : ℝ → ℝ) (x : Fin nIn → ℝ) :
    L.eval σ x = fcLayer σ L.weight L.bias x := rfl

@[simp, grind =] lemma eval_apply {nIn nOut : ℕ} (L : FCLayer nIn nOut) (σ : ℝ → ℝ)
    (x : Fin nIn → ℝ) (j : Fin nOut) : L.eval σ x j = σ ((L.weightᵀ *ᵥ x + L.bias) j) := rfl

/-- Continuity of `FCLayer.eval` for continuous `σ`. -/
theorem continuous_eval {nIn nOut : ℕ} (L : FCLayer nIn nOut) {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous (L.eval σ) := continuous_fcLayer hσ L.weight L.bias

/-- Smoothness (`ContDiff ℝ k`) of `FCLayer.eval` for `ContDiff ℝ k` activations `σ`. -/
theorem contDiff_eval {nIn nOut : ℕ} (L : FCLayer nIn nOut) {k : WithTop ℕ∞}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ) : ContDiff ℝ k (L.eval σ) :=
  contDiff_fcLayer hσ L.weight L.bias

/-- Construct an `FCLayer nIn nOut` from a flat parameter vector `θ : Fin (nOut * (nIn + 1)) → ℝ`.
-/
def ofParams {nIn nOut : ℕ} (θ : Fin (nOut * (nIn + 1)) → ℝ) : FCLayer nIn nOut where
  weight i j := θ (finProdFinEquiv (j, i.castSucc))
  bias j := θ (finProdFinEquiv (j, Fin.last nIn))

@[simp, grind =] lemma weight_ofParams {nIn nOut : ℕ} (θ : Fin (nOut * (nIn + 1)) → ℝ)
    (i : Fin nIn) (j : Fin nOut) :
    (ofParams θ).weight i j = θ (finProdFinEquiv (j, i.castSucc)) := rfl

@[simp, grind =] lemma bias_ofParams {nIn nOut : ℕ} (θ : Fin (nOut * (nIn + 1)) → ℝ)
    (j : Fin nOut) : (ofParams θ).bias j = θ (finProdFinEquiv (j, Fin.last nIn)) := rfl

/-- Every `FCLayer nIn nOut` is realized by a flat parameter vector in `Fin (nOut * (nIn + 1)) → ℝ`.
-/
theorem ofParams_surjective {nIn nOut : ℕ} :
    Function.Surjective (ofParams (nIn := nIn) (nOut := nOut)) := by
  intro L
  let θ : Fin (nOut * (nIn + 1)) → ℝ := fun p ↦
    Fin.lastCases (L.bias (finProdFinEquiv.symm p).1)
      (fun i ↦ L.weight i (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2
  refine ⟨θ, ?_⟩
  ext i j
  · simp only [weight_ofParams, θ, Equiv.symm_apply_apply, Fin.lastCases_castSucc]
  · simp only [bias_ofParams, θ, Equiv.symm_apply_apply, Fin.lastCases_last]

end FCLayer

/-- Discontinuous neural network layer mapping `x ∈ ℝ^{nIn}` to
`σ.(Wᵀ *ᵥ x + b) + α ⊙ H.(Wᵀ *ᵥ x + b) ∈ ℝ^{nOut}`, where `*` on `Fin nOut → ℝ` is the
coordinatewise Hadamard product and `α` is the vector of trainable jump heights. -/
noncomputable def deltaLayer {nIn nOut : ℕ} (σ : ℝ → ℝ)
    (W : Matrix (Fin nIn) (Fin nOut) ℝ) (b α : Fin nOut → ℝ) (x : Fin nIn → ℝ) : Fin nOut → ℝ :=
  NeuralNetwork.multidimAct σ (Wᵀ *ᵥ x + b) +
    α * NeuralNetwork.multidimAct heavisideStep (Wᵀ *ᵥ x + b)

lemma deltaLayer_def {nIn nOut : ℕ} (σ : ℝ → ℝ)
    (W : Matrix (Fin nIn) (Fin nOut) ℝ) (b α : Fin nOut → ℝ) (x : Fin nIn → ℝ) :
    deltaLayer σ W b α x =
      NeuralNetwork.multidimAct σ (Wᵀ *ᵥ x + b) +
        α * NeuralNetwork.multidimAct heavisideStep (Wᵀ *ᵥ x + b) := rfl

@[simp, grind =]
theorem deltaLayer_apply {nIn nOut : ℕ} (σ : ℝ → ℝ)
    (W : Matrix (Fin nIn) (Fin nOut) ℝ) (b α : Fin nOut → ℝ) (x : Fin nIn → ℝ) (j : Fin nOut) :
    deltaLayer σ W b α x j =
      σ ((Wᵀ *ᵥ x + b) j) + α j * heavisideStep ((Wᵀ *ᵥ x + b) j) := rfl

/-- Componentwise threshold-jump identity: the `j`-th output unit of `deltaLayer` adds jump height
`α j` to `σ ((Wᵀ *ᵥ x + b) j)` when `(Wᵀ *ᵥ x + b) j ≥ 0`, and applies no jump otherwise. -/
theorem deltaLayer_apply_ite {nIn nOut : ℕ} (σ : ℝ → ℝ)
    (W : Matrix (Fin nIn) (Fin nOut) ℝ) (b α : Fin nOut → ℝ) (x : Fin nIn → ℝ) (j : Fin nOut) :
    deltaLayer σ W b α x j =
      if 0 ≤ (Wᵀ *ᵥ x + b) j then σ ((Wᵀ *ᵥ x + b) j) + α j else σ ((Wᵀ *ᵥ x + b) j) := by
  rw [deltaLayer_apply, heavisideStep_def]; split_ifs <;> ring

/-- When the jump vector `α` vanishes, `deltaLayer` reduces identically to `fcLayer`. -/
@[simp, grind =]
theorem deltaLayer_zero_jump {nIn nOut : ℕ} (σ : ℝ → ℝ)
    (W : Matrix (Fin nIn) (Fin nOut) ℝ) (b : Fin nOut → ℝ) :
    deltaLayer σ W b 0 = fcLayer σ W b := by ext x j; simp

/-- Zero-jump discontinuous layers are continuous whenever `σ` is continuous. -/
theorem continuous_deltaLayer_zero_jump {nIn nOut : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (W : Matrix (Fin nIn) (Fin nOut) ℝ) (b : Fin nOut → ℝ) :
    Continuous (deltaLayer σ W b 0) := by
  rw [deltaLayer_zero_jump]; exact continuous_fcLayer hσ W b

/-- Zero-jump discontinuous layers are `ContDiff ℝ k` whenever `σ` is `ContDiff ℝ k`. -/
theorem contDiff_deltaLayer_zero_jump {nIn nOut : ℕ} {k : WithTop ℕ∞} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ k σ) (W : Matrix (Fin nIn) (Fin nOut) ℝ) (b : Fin nOut → ℝ) :
    ContDiff ℝ k (deltaLayer σ W b 0) := by
  rw [deltaLayer_zero_jump]; exact contDiff_fcLayer hσ W b

private lemma preAct_ray_eq {nIn nOut : ℕ} {W : Matrix (Fin nIn) (Fin nOut) ℝ}
    {b : Fin nOut → ℝ} {x₀ v : Fin nIn → ℝ} {j : Fin nOut}
    (hx₀ : (Wᵀ *ᵥ x₀ + b) j = 0) (t : ℝ) :
    (Wᵀ *ᵥ (x₀ + t • v) + b) j = t * (Wᵀ *ᵥ v) j := by
  have hlin : Wᵀ *ᵥ (x₀ + t • v) + b = (Wᵀ *ᵥ x₀ + b) + t • (Wᵀ *ᵥ v) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]; ext k; simp [add_right_comm]
  rw [hlin, Pi.add_apply, hx₀, zero_add, Pi.smul_apply, smul_eq_mul]

/-- Positive-side directional limit across the `j`-th interface hyperplane
`(Wᵀ *ᵥ x₀ + b) j = 0`: along any direction `v` with `(Wᵀ *ᵥ v) j > 0`, as `t → 0⁺`,
`deltaLayer σ W b α (x₀ + t • v) j` converges to `σ 0 + α j`. -/
theorem tendsto_deltaLayer_ray_nhdsGT {nIn nOut : ℕ} {σ : ℝ → ℝ}
    (W : Matrix (Fin nIn) (Fin nOut) ℝ) (b α : Fin nOut → ℝ)
    {x₀ v : Fin nIn → ℝ} {j : Fin nOut}
    (hσ : ContinuousAt σ 0) (hx₀ : (Wᵀ *ᵥ x₀ + b) j = 0) (hv : 0 < (Wᵀ *ᵥ v) j) :
    Filter.Tendsto (fun t : ℝ ↦ deltaLayer σ W b α (x₀ + t • v) j)
      (𝓝[>] 0) (𝓝 (σ 0 + α j)) := by
  have hcont : Continuous (fun t : ℝ ↦ t * (Wᵀ *ᵥ v) j) := by fun_prop
  have hmul : Filter.Tendsto (fun t : ℝ ↦ t * (Wᵀ *ᵥ v) j) (𝓝 0) (𝓝 0) := by
    simpa using hcont.tendsto 0
  have hσ_lim : Filter.Tendsto (fun t : ℝ ↦ σ (t * (Wᵀ *ᵥ v) j) + α j)
      (𝓝[>] 0) (𝓝 (σ 0 + α j)) :=
    ((hσ.tendsto.comp hmul).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  refine hσ_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [deltaLayer_apply_ite, preAct_ray_eq hx₀]
  simp only [(mul_pos ht hv).le, ↓reduceIte]

/-- Negative-side directional limit across the `j`-th interface hyperplane
`(Wᵀ *ᵥ x₀ + b) j = 0`: along any direction `v` with `(Wᵀ *ᵥ v) j > 0`, as `t → 0⁻`,
`deltaLayer σ W b α (x₀ + t • v) j` converges to `σ 0`. -/
theorem tendsto_deltaLayer_ray_nhdsLT {nIn nOut : ℕ} {σ : ℝ → ℝ}
    (W : Matrix (Fin nIn) (Fin nOut) ℝ) (b α : Fin nOut → ℝ)
    {x₀ v : Fin nIn → ℝ} {j : Fin nOut}
    (hσ : ContinuousAt σ 0) (hx₀ : (Wᵀ *ᵥ x₀ + b) j = 0) (hv : 0 < (Wᵀ *ᵥ v) j) :
    Filter.Tendsto (fun t : ℝ ↦ deltaLayer σ W b α (x₀ + t • v) j) (𝓝[<] 0) (𝓝 (σ 0)) := by
  have hcont : Continuous (fun t : ℝ ↦ t * (Wᵀ *ᵥ v) j) := by fun_prop
  have hmul : Filter.Tendsto (fun t : ℝ ↦ t * (Wᵀ *ᵥ v) j) (𝓝 0) (𝓝 0) := by
    simpa using hcont.tendsto 0
  have hσ_lim : Filter.Tendsto (fun t : ℝ ↦ σ (t * (Wᵀ *ᵥ v) j)) (𝓝[<] 0) (𝓝 (σ 0)) :=
    (hσ.tendsto.comp hmul).mono_left nhdsWithin_le_nhds
  refine hσ_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
  rw [deltaLayer_apply_ite, preAct_ray_eq hx₀]
  simp only [not_le.mpr (mul_neg_of_neg_of_pos ht hv), ↓reduceIte]

/-- Exact directional jump height across the `j`-th interface hyperplane `(Wᵀ *ᵥ x₀ + b) j = 0`:
`deltaLayer σ W b α (x₀ + t • v) j - deltaLayer σ W b α (x₀ - t • v) j` tends to `α j` as `t → 0⁺`.
-/
theorem tendsto_deltaLayer_jump_across_hyperplane {nIn nOut : ℕ} {σ : ℝ → ℝ}
    (W : Matrix (Fin nIn) (Fin nOut) ℝ) (b α : Fin nOut → ℝ)
    {x₀ v : Fin nIn → ℝ} {j : Fin nOut}
    (hσ : ContinuousAt σ 0) (hx₀ : (Wᵀ *ᵥ x₀ + b) j = 0) (hv : 0 < (Wᵀ *ᵥ v) j) :
    Filter.Tendsto
      (fun t : ℝ ↦ deltaLayer σ W b α (x₀ + t • v) j - deltaLayer σ W b α (x₀ - t • v) j)
      (𝓝[>] 0) (𝓝 (α j)) := by
  have hpos := tendsto_deltaLayer_ray_nhdsGT W b α hσ hx₀ hv
  have hneg_map : Filter.Tendsto (fun t : ℝ ↦ -t) (𝓝[>] 0) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact neg_lt_zero.mpr ht
  have hneg : Filter.Tendsto (fun t : ℝ ↦ deltaLayer σ W b α (x₀ - t • v) j)
      (𝓝[>] 0) (𝓝 (σ 0)) :=
    ((tendsto_deltaLayer_ray_nhdsLT W b α hσ hx₀ hv).comp hneg_map).congr fun t ↦ by
      simp [sub_eq_add_neg, neg_smul]
  simpa using hpos.sub hneg

/-- Sharp continuity characterization on the `j`-th interface hyperplane: when `ContinuousAt σ 0`,
`(Wᵀ *ᵥ x₀ + b) j = 0`, and column `j` of `W` is nonzero (`Wᵀ j ≠ 0`), unit `j` of
`deltaLayer σ W b α` is continuous at `x₀` if and only if `α j = 0`. -/
theorem continuousAt_deltaLayer_hyperplane_iff {nIn nOut : ℕ} {σ : ℝ → ℝ}
    (W : Matrix (Fin nIn) (Fin nOut) ℝ) (b α : Fin nOut → ℝ)
    {x₀ : Fin nIn → ℝ} {j : Fin nOut}
    (hσ : ContinuousAt σ 0) (hx₀ : (Wᵀ *ᵥ x₀ + b) j = 0) (hw : Wᵀ j ≠ 0) :
    ContinuousAt (fun x ↦ deltaLayer σ W b α x j) x₀ ↔ α j = 0 := by
  constructor
  · intro hc
    let v : Fin nIn → ℝ := Wᵀ j
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin nIn, v i₀ ≠ 0 := Function.ne_iff.mp hw
    have hv : 0 < (Wᵀ *ᵥ v) j := by
      change 0 < ∑ i : Fin nIn, v i * v i
      exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i))
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    have hray_cont : Continuous (fun t : ℝ ↦ x₀ + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hc0 : ContinuousAt (fun t : ℝ ↦ deltaLayer σ W b α (x₀ + t • v) j) 0 := by
      have h0 : x₀ + (0 : ℝ) • v = x₀ := by simp
      exact ContinuousAt.comp (h0.symm ▸ hc) hray_cont.continuousAt
    have heq₁ := tendsto_nhds_unique (tendsto_deltaLayer_ray_nhdsGT W b α hσ hx₀ hv)
      (hc0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    have heq₂ := tendsto_nhds_unique (tendsto_deltaLayer_ray_nhdsLT W b α hσ hx₀ hv)
      (hc0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0)))
    linarith
  · intro hα
    have hfun : (fun x ↦ deltaLayer σ W b α x j) = fun x ↦ σ ((Wᵀ *ᵥ x + b) j) := by
      ext x; simp [hα]
    rw [hfun]
    have haff : Continuous (fun x : Fin nIn → ℝ ↦ (Wᵀ *ᵥ x + b) j) :=
      (continuous_apply j).comp
        ({ weight := Wᵀ, bias := b } : NeuralNetwork.AffineLayer nIn nOut).continuous_eval
    exact ContinuousAt.comp (hx₀.symm ▸ hσ) haff.continuousAt

/-- Sharp discontinuity characterization on the `j`-th interface hyperplane: when
`ContinuousAt σ 0`, `(Wᵀ *ᵥ x₀ + b) j = 0`, and column `j` of `W` is nonzero (`Wᵀ j ≠ 0`), unit
`j` of `deltaLayer σ W b α` is discontinuous at `x₀` if and only if `α j ≠ 0`. -/
theorem not_continuousAt_deltaLayer_hyperplane_iff {nIn nOut : ℕ} {σ : ℝ → ℝ}
    (W : Matrix (Fin nIn) (Fin nOut) ℝ) (b α : Fin nOut → ℝ)
    {x₀ : Fin nIn → ℝ} {j : Fin nOut}
    (hσ : ContinuousAt σ 0) (hx₀ : (Wᵀ *ᵥ x₀ + b) j = 0) (hw : Wᵀ j ≠ 0) :
    ¬ ContinuousAt (fun x ↦ deltaLayer σ W b α x j) x₀ ↔ α j ≠ 0 :=
  (continuousAt_deltaLayer_hyperplane_iff W b α hσ hx₀ hw).not

/-- Bundled discontinuous neural network layer storing weight matrix `weight ∈ ℝ^{nIn × nOut}`,
bias vector `bias ∈ ℝ^{nOut}`, and trainable discontinuity jump vector `jump ∈ ℝ^{nOut}`. -/
@[ext]
structure DiscontinuousLayer (nIn nOut : ℕ) where
  /-- Weight matrix `W ∈ ℝ^{nIn × nOut}` determining the interface hyperplanes. -/
  weight : Matrix (Fin nIn) (Fin nOut) ℝ
  /-- Bias vector `b ∈ ℝ^{nOut}` determining the interface hyperplane offsets. -/
  bias : Fin nOut → ℝ
  /-- Trainable jump-height vector `α ∈ ℝ^{nOut}`. -/
  jump : Fin nOut → ℝ

namespace DiscontinuousLayer

/-- Scalar parameter dimension `nOut * (nIn + 2)` of a `DiscontinuousLayer nIn nOut`. -/
def paramDim (nIn nOut : ℕ) : ℕ := nOut * (nIn + 2)

@[simp, grind =] lemma paramDim_eq (nIn nOut : ℕ) : paramDim nIn nOut = nOut * (nIn + 2) := rfl

/-- Total number of scalar parameters `nOut * (nIn + 2)` in a `DiscontinuousLayer`. -/
def paramCount {nIn nOut : ℕ} (_ : DiscontinuousLayer nIn nOut) : ℕ := nOut * (nIn + 2)

@[simp, grind =] lemma paramCount_eq {nIn nOut : ℕ} (L : DiscontinuousLayer nIn nOut) :
    L.paramCount = nOut * (nIn + 2) := rfl

/-- Evaluate a `DiscontinuousLayer` with scalar activation `σ : ℝ → ℝ`. -/
noncomputable def eval {nIn nOut : ℕ} (L : DiscontinuousLayer nIn nOut) (σ : ℝ → ℝ)
    (x : Fin nIn → ℝ) : Fin nOut → ℝ := deltaLayer σ L.weight L.bias L.jump x

lemma eval_def {nIn nOut : ℕ} (L : DiscontinuousLayer nIn nOut) (σ : ℝ → ℝ) (x : Fin nIn → ℝ) :
    L.eval σ x = deltaLayer σ L.weight L.bias L.jump x := rfl

@[simp, grind =] lemma eval_apply {nIn nOut : ℕ} (L : DiscontinuousLayer nIn nOut) (σ : ℝ → ℝ)
    (x : Fin nIn → ℝ) (j : Fin nOut) :
    L.eval σ x j =
      σ ((L.weightᵀ *ᵥ x + L.bias) j) +
        L.jump j * heavisideStep ((L.weightᵀ *ᵥ x + L.bias) j) := rfl

/-- When `L.jump = 0`, `L.eval σ` agrees with `fcLayer σ L.weight L.bias`. -/
theorem eval_eq_fcLayer_of_jump_eq_zero {nIn nOut : ℕ} {L : DiscontinuousLayer nIn nOut}
    (hjump : L.jump = 0) (σ : ℝ → ℝ) : L.eval σ = fcLayer σ L.weight L.bias := by
  ext x j; simp [hjump]

/-- Continuity of `L.eval σ` when `L.jump = 0` and `σ` is continuous. -/
theorem continuous_eval_of_jump_eq_zero {nIn nOut : ℕ} {L : DiscontinuousLayer nIn nOut}
    (hjump : L.jump = 0) {σ : ℝ → ℝ} (hσ : Continuous σ) : Continuous (L.eval σ) := by
  rw [L.eval_eq_fcLayer_of_jump_eq_zero hjump σ]; exact continuous_fcLayer hσ L.weight L.bias

/-- Smoothness (`ContDiff ℝ k`) of `L.eval σ` when `L.jump = 0` and `σ` is `ContDiff ℝ k`. -/
theorem contDiff_eval_of_jump_eq_zero {nIn nOut : ℕ} {L : DiscontinuousLayer nIn nOut}
    (hjump : L.jump = 0) {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ) :
    ContDiff ℝ k (L.eval σ) := by
  rw [L.eval_eq_fcLayer_of_jump_eq_zero hjump σ]; exact contDiff_fcLayer hσ L.weight L.bias

/-- Construct a `DiscontinuousLayer nIn nOut` from a flat parameter vector
`θ : Fin (nOut * (nIn + 2)) → ℝ`. -/
def ofParams {nIn nOut : ℕ} (θ : Fin (nOut * (nIn + 2)) → ℝ) : DiscontinuousLayer nIn nOut where
  weight i j := θ (finProdFinEquiv (j, i.castSucc.castSucc))
  bias j := θ (finProdFinEquiv (j, (Fin.last nIn).castSucc))
  jump j := θ (finProdFinEquiv (j, Fin.last (nIn + 1)))

@[simp, grind =] lemma weight_ofParams {nIn nOut : ℕ} (θ : Fin (nOut * (nIn + 2)) → ℝ)
    (i : Fin nIn) (j : Fin nOut) :
    (ofParams θ).weight i j = θ (finProdFinEquiv (j, i.castSucc.castSucc)) := rfl

@[simp, grind =] lemma bias_ofParams {nIn nOut : ℕ} (θ : Fin (nOut * (nIn + 2)) → ℝ)
    (j : Fin nOut) : (ofParams θ).bias j = θ (finProdFinEquiv (j, (Fin.last nIn).castSucc)) := rfl

@[simp, grind =] lemma jump_ofParams {nIn nOut : ℕ} (θ : Fin (nOut * (nIn + 2)) → ℝ)
    (j : Fin nOut) : (ofParams θ).jump j = θ (finProdFinEquiv (j, Fin.last (nIn + 1))) := rfl

/-- Every `DiscontinuousLayer nIn nOut` is realized by a flat parameter vector in
`Fin (nOut * (nIn + 2)) → ℝ`. -/
theorem ofParams_surjective {nIn nOut : ℕ} :
    Function.Surjective (ofParams (nIn := nIn) (nOut := nOut)) := by
  intro L
  let θ : Fin (nOut * (nIn + 2)) → ℝ := fun p ↦
    Fin.lastCases (L.jump (finProdFinEquiv.symm p).1)
      (Fin.lastCases (L.bias (finProdFinEquiv.symm p).1)
        (fun i ↦ L.weight i (finProdFinEquiv.symm p).1))
      (finProdFinEquiv.symm p).2
  refine ⟨θ, ?_⟩
  ext i j
  · simp only [weight_ofParams, θ, Equiv.symm_apply_apply, Fin.lastCases_castSucc]
  · simp only [bias_ofParams, θ, Equiv.symm_apply_apply, Fin.lastCases_castSucc,
      Fin.lastCases_last]
  · simp only [jump_ofParams, θ, Equiv.symm_apply_apply, Fin.lastCases_last]

end DiscontinuousLayer

end Layers

/-! ### 3. Residual Blocks, Discontinuous Stages, and Multi-Layer $\delta$NN Chains -/

section Architecture

/-- Width-`w` residual block combining a nonlinear `FCLayer w w` with activation `σ` and a linear
skip `FCLayer w w`, followed by coordinatewise activation `σ`. -/
@[ext]
structure ResidualBlock (w : ℕ) where
  /-- Nonlinear branch fully-connected layer (`w → w`). -/
  layer₁ : FCLayer w w
  /-- Linear skip branch fully-connected layer (`w → w`). -/
  layer₂ : FCLayer w w

namespace ResidualBlock

/-- Scalar parameter dimension of a `ResidualBlock w`. -/
def paramDim (w : ℕ) : ℕ := FCLayer.paramDim w w + FCLayer.paramDim w w

@[simp, grind =] lemma paramDim_eq (w : ℕ) : paramDim w = w * (w + 1) + w * (w + 1) := rfl

/-- Evaluate a `ResidualBlock w` with activation `σ`:
`u ↦ σ.(fcLayer σ B.layer₁.weight B.layer₁.bias u + fcLayer id B.layer₂.weight B.layer₂.bias u)`.
-/
def eval {w : ℕ} (B : ResidualBlock w) (σ : ℝ → ℝ) (u : Fin w → ℝ) : Fin w → ℝ :=
  NeuralNetwork.multidimAct σ
    (fcLayer σ B.layer₁.weight B.layer₁.bias u + fcLayer id B.layer₂.weight B.layer₂.bias u)

lemma eval_def {w : ℕ} (B : ResidualBlock w) (σ : ℝ → ℝ) (u : Fin w → ℝ) :
    B.eval σ u =
      NeuralNetwork.multidimAct σ
        (fcLayer σ B.layer₁.weight B.layer₁.bias u +
          fcLayer id B.layer₂.weight B.layer₂.bias u) := rfl

@[simp, grind =] lemma eval_apply {w : ℕ} (B : ResidualBlock w) (σ : ℝ → ℝ)
    (u : Fin w → ℝ) (j : Fin w) :
    B.eval σ u j =
      σ (σ ((B.layer₁.weightᵀ *ᵥ u + B.layer₁.bias) j) +
        (B.layer₂.weightᵀ *ᵥ u + B.layer₂.bias) j) := rfl

/-- Continuity of `ResidualBlock.eval` for continuous `σ`. -/
theorem continuous_eval {w : ℕ} (B : ResidualBlock w) {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous (B.eval σ) :=
  (NeuralNetwork.continuous_multidimAct hσ).comp
    ((continuous_fcLayer hσ B.layer₁.weight B.layer₁.bias).add
      (continuous_fcLayer continuous_id B.layer₂.weight B.layer₂.bias))

/-- Smoothness (`ContDiff ℝ k`) of `ResidualBlock.eval` for `ContDiff ℝ k` activations `σ`. -/
theorem contDiff_eval {w : ℕ} (B : ResidualBlock w) {k : WithTop ℕ∞}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ) : ContDiff ℝ k (B.eval σ) :=
  (NeuralNetwork.contDiff_multidimAct hσ).comp
    ((contDiff_fcLayer hσ B.layer₁.weight B.layer₁.bias).add
      (contDiff_fcLayer contDiff_id B.layer₂.weight B.layer₂.bias))

/-- Construct a `ResidualBlock w` from a flat parameter vector `θ : Fin (paramDim w) → ℝ`. -/
def ofParams {w : ℕ} (θ : Fin (paramDim w) → ℝ) : ResidualBlock w where
  layer₁ := FCLayer.ofParams fun i ↦ θ (Fin.castAdd (FCLayer.paramDim w w) i)
  layer₂ := FCLayer.ofParams fun j ↦ θ (Fin.natAdd (FCLayer.paramDim w w) j)

/-- Every `ResidualBlock w` is realized by a flat parameter vector. -/
theorem ofParams_surjective {w : ℕ} : Function.Surjective (ofParams (w := w)) := by
  intro B
  obtain ⟨θ₁, h₁⟩ := FCLayer.ofParams_surjective B.layer₁
  obtain ⟨θ₂, h₂⟩ := FCLayer.ofParams_surjective B.layer₂
  refine ⟨Fin.append θ₁ θ₂, ?_⟩
  simp only [ofParams, FCLayer.paramDim_eq, Fin.append_left, Fin.append_right, h₁, h₂]

end ResidualBlock

/-- Three-component $\delta$NN stage consisting of an `inW → w` fully-connected layer, a width-`w`
residual block, and a `w → dW` discontinuous layer. -/
@[ext]
structure DeltaBlockStage (inW w dW : ℕ) where
  /-- Entry fully-connected layer (`inW → w`). -/
  fc : FCLayer inW w
  /-- Intermediate residual block (`w → w`). -/
  res : ResidualBlock w
  /-- Output discontinuous layer (`w → dW`). -/
  disc : DiscontinuousLayer w dW

namespace DeltaBlockStage

/-- Scalar parameter dimension of a `DeltaBlockStage inW w dW`. -/
def paramDim (inW w dW : ℕ) : ℕ :=
  (FCLayer.paramDim inW w + ResidualBlock.paramDim w) + DiscontinuousLayer.paramDim w dW

@[simp, grind =] lemma paramDim_eq (inW w dW : ℕ) :
    paramDim inW w dW = (w * (inW + 1) + (w * (w + 1) + w * (w + 1))) + dW * (w + 2) := rfl

/-- Evaluate a `DeltaBlockStage` with activation `σ : ℝ → ℝ`. -/
noncomputable def eval {inW w dW : ℕ} (S : DeltaBlockStage inW w dW) (σ : ℝ → ℝ)
    (u : Fin inW → ℝ) : Fin dW → ℝ :=
  S.disc.eval σ (S.res.eval σ (S.fc.eval σ u))

lemma eval_def {inW w dW : ℕ} (S : DeltaBlockStage inW w dW) (σ : ℝ → ℝ) (u : Fin inW → ℝ) :
    S.eval σ u = S.disc.eval σ (S.res.eval σ (S.fc.eval σ u)) := rfl

@[simp, grind =] lemma eval_apply {inW w dW : ℕ} (S : DeltaBlockStage inW w dW) (σ : ℝ → ℝ)
    (u : Fin inW → ℝ) (j : Fin dW) :
    S.eval σ u j = S.disc.eval σ (S.res.eval σ (S.fc.eval σ u)) j := rfl

/-- Continuity of `DeltaBlockStage.eval` when `S.disc.jump = 0` and `σ` is continuous. -/
theorem continuous_eval_of_jump_eq_zero {inW w dW : ℕ} {S : DeltaBlockStage inW w dW}
    (hjump : S.disc.jump = 0) {σ : ℝ → ℝ} (hσ : Continuous σ) : Continuous (S.eval σ) :=
  (S.disc.continuous_eval_of_jump_eq_zero hjump hσ).comp
    ((S.res.continuous_eval hσ).comp (S.fc.continuous_eval hσ))

/-- Smoothness (`ContDiff ℝ k`) of `DeltaBlockStage.eval` when `S.disc.jump = 0` and `σ` is
`ContDiff ℝ k`. -/
theorem contDiff_eval_of_jump_eq_zero {inW w dW : ℕ} {S : DeltaBlockStage inW w dW}
    (hjump : S.disc.jump = 0) {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ) :
    ContDiff ℝ k (S.eval σ) :=
  (S.disc.contDiff_eval_of_jump_eq_zero hjump hσ).comp
    ((S.res.contDiff_eval hσ).comp (S.fc.contDiff_eval hσ))

/-- Construct a `DeltaBlockStage inW w dW` from a flat parameter vector. -/
def ofParams {inW w dW : ℕ} (θ : Fin (paramDim inW w dW) → ℝ) : DeltaBlockStage inW w dW :=
  let θL : Fin (FCLayer.paramDim inW w + ResidualBlock.paramDim w) → ℝ :=
    fun i ↦ θ (Fin.castAdd (DiscontinuousLayer.paramDim w dW) i)
  { fc := FCLayer.ofParams fun i ↦ θL (Fin.castAdd (ResidualBlock.paramDim w) i)
    res := ResidualBlock.ofParams fun j ↦ θL (Fin.natAdd (FCLayer.paramDim inW w) j)
    disc := DiscontinuousLayer.ofParams fun j ↦
      θ (Fin.natAdd (FCLayer.paramDim inW w + ResidualBlock.paramDim w) j) }

/-- Every `DeltaBlockStage inW w dW` is realized by a flat parameter vector. -/
theorem ofParams_surjective {inW w dW : ℕ} :
    Function.Surjective (ofParams (inW := inW) (w := w) (dW := dW)) := by
  intro S
  obtain ⟨θ₁, h₁⟩ := FCLayer.ofParams_surjective S.fc
  obtain ⟨θ₂, h₂⟩ := ResidualBlock.ofParams_surjective S.res
  obtain ⟨θ₃, h₃⟩ := DiscontinuousLayer.ofParams_surjective S.disc
  refine ⟨Fin.append (Fin.append θ₁ θ₂) θ₃, ?_⟩
  simp only [ofParams, FCLayer.paramDim_eq, DiscontinuousLayer.paramDim_eq,
    Fin.append_left, Fin.append_right, h₁, h₂, h₃]

end DeltaBlockStage

/-- General dimension-typed inductive $\delta$NN chain supporting fully-connected layers with
arbitrary per-layer activations, discontinuous layers, and residual skip blocks. -/
inductive DeltaChain : ℕ → ℕ → Type
  /-- Single terminal fully-connected layer with scalar activation `σ`. -/
  | singleFC {m n : ℕ} (σ : ℝ → ℝ) (layer : FCLayer m n) : DeltaChain m n
  /-- Prepend a fully-connected layer `head : ℝ^m → ℝ^k` with activation `σ`. -/
  | consFC {m k n : ℕ} (σ : ℝ → ℝ) (head : FCLayer m k) (tail : DeltaChain k n) : DeltaChain m n
  /-- Prepend a discontinuous layer `head : ℝ^m → ℝ^k` with activation `σ`. -/
  | consDisc {m k n : ℕ} (σ : ℝ → ℝ) (head : DiscontinuousLayer m k)
      (tail : DeltaChain k n) : DeltaChain m n
  /-- Prepend a residual block `head : ℝ^m → ℝ^m` with activation `σ`. -/
  | consRes {m n : ℕ} (σ : ℝ → ℝ) (head : ResidualBlock m)
      (tail : DeltaChain m n) : DeltaChain m n

namespace DeltaChain

/-- Coordinate realization `(Fin m → ℝ) → (Fin n → ℝ)` of a `DeltaChain m n`. -/
noncomputable def eval : {m n : ℕ} → DeltaChain m n → (Fin m → ℝ) → (Fin n → ℝ)
  | _, _, singleFC σ L, x => L.eval σ x
  | _, _, consFC σ head tail, x => tail.eval (head.eval σ x)
  | _, _, consDisc σ head tail, x => tail.eval (head.eval σ x)
  | _, _, consRes σ head tail, x => tail.eval (head.eval σ x)

@[simp, grind =] lemma eval_singleFC {m n : ℕ} (σ : ℝ → ℝ) (L : FCLayer m n) (x : Fin m → ℝ) :
    (singleFC σ L).eval x = L.eval σ x := rfl

@[simp, grind =] lemma eval_consFC {m k n : ℕ} (σ : ℝ → ℝ) (head : FCLayer m k)
    (tail : DeltaChain k n) (x : Fin m → ℝ) :
    (consFC σ head tail).eval x = tail.eval (head.eval σ x) := rfl

@[simp, grind =] lemma eval_consDisc {m k n : ℕ} (σ : ℝ → ℝ) (head : DiscontinuousLayer m k)
    (tail : DeltaChain k n) (x : Fin m → ℝ) :
    (consDisc σ head tail).eval x = tail.eval (head.eval σ x) := rfl

@[simp, grind =] lemma eval_consRes {m n : ℕ} (σ : ℝ → ℝ) (head : ResidualBlock m)
    (tail : DeltaChain m n) (x : Fin m → ℝ) :
    (consRes σ head tail).eval x = tail.eval (head.eval σ x) := rfl

/-- Total number of scalar trainable parameters across all layers of a `DeltaChain`. -/
def paramCount : {m n : ℕ} → DeltaChain m n → ℕ
  | m, n, singleFC _ _ => FCLayer.paramDim m n
  | m, _, @consFC _ k _ _ _ tail => FCLayer.paramDim m k + tail.paramCount
  | m, _, @consDisc _ k _ _ _ tail => DiscontinuousLayer.paramDim m k + tail.paramCount
  | m, _, consRes _ _ tail => ResidualBlock.paramDim m + tail.paramCount

/-- Predicate asserting that every `DiscontinuousLayer` in a `DeltaChain` has `jump = 0`. -/
def HasZeroJumps : {m n : ℕ} → DeltaChain m n → Prop
  | _, _, singleFC _ _ => True
  | _, _, consFC _ _ tail => tail.HasZeroJumps
  | _, _, consDisc _ head tail => head.jump = 0 ∧ tail.HasZeroJumps
  | _, _, consRes _ _ tail => tail.HasZeroJumps

@[simp, grind =] lemma hasZeroJumps_singleFC {m n : ℕ} (σ : ℝ → ℝ) (L : FCLayer m n) :
    (singleFC σ L).HasZeroJumps ↔ True := Iff.rfl

@[simp, grind =] lemma hasZeroJumps_consFC {m k n : ℕ} (σ : ℝ → ℝ) (head : FCLayer m k)
    (tail : DeltaChain k n) : (consFC σ head tail).HasZeroJumps ↔ tail.HasZeroJumps := Iff.rfl

@[simp, grind =] lemma hasZeroJumps_consDisc {m k n : ℕ} (σ : ℝ → ℝ)
    (head : DiscontinuousLayer m k) (tail : DeltaChain k n) :
    (consDisc σ head tail).HasZeroJumps ↔ head.jump = 0 ∧ tail.HasZeroJumps := Iff.rfl

@[simp, grind =] lemma hasZeroJumps_consRes {m n : ℕ} (σ : ℝ → ℝ) (head : ResidualBlock m)
    (tail : DeltaChain m n) : (consRes σ head tail).HasZeroJumps ↔ tail.HasZeroJumps := Iff.rfl

/-- Predicate asserting that every scalar activation `σ` occurring in a `DeltaChain` satisfies `P`.
-/
def AllActivations (P : (ℝ → ℝ) → Prop) : {m n : ℕ} → DeltaChain m n → Prop
  | _, _, singleFC σ _ => P σ
  | _, _, consFC σ _ tail => P σ ∧ tail.AllActivations P
  | _, _, consDisc σ _ tail => P σ ∧ tail.AllActivations P
  | _, _, consRes σ _ tail => P σ ∧ tail.AllActivations P

@[simp, grind =] lemma allActivations_singleFC (P : (ℝ → ℝ) → Prop) {m n : ℕ} (σ : ℝ → ℝ)
    (L : FCLayer m n) : (singleFC σ L).AllActivations P ↔ P σ := Iff.rfl

@[simp, grind =] lemma allActivations_consFC (P : (ℝ → ℝ) → Prop) {m k n : ℕ} (σ : ℝ → ℝ)
    (head : FCLayer m k) (tail : DeltaChain k n) :
    (consFC σ head tail).AllActivations P ↔ P σ ∧ tail.AllActivations P := Iff.rfl

@[simp, grind =] lemma allActivations_consDisc (P : (ℝ → ℝ) → Prop) {m k n : ℕ} (σ : ℝ → ℝ)
    (head : DiscontinuousLayer m k) (tail : DeltaChain k n) :
    (consDisc σ head tail).AllActivations P ↔ P σ ∧ tail.AllActivations P := Iff.rfl

@[simp, grind =] lemma allActivations_consRes (P : (ℝ → ℝ) → Prop) {m n : ℕ} (σ : ℝ → ℝ)
    (head : ResidualBlock m) (tail : DeltaChain m n) :
    (consRes σ head tail).AllActivations P ↔ P σ ∧ tail.AllActivations P := Iff.rfl

/-- Every zero-jump `DeltaChain` whose activations are continuous defines a continuous map. -/
theorem continuous_eval_of_hasZeroJumps {m n : ℕ} {c : DeltaChain m n}
    (hjump : c.HasZeroJumps) (hact : c.AllActivations Continuous) : Continuous c.eval := by
  induction c with
  | singleFC σ L => exact L.continuous_eval hact
  | consFC σ head tail ih => exact (ih hjump hact.2).comp (head.continuous_eval hact.1)
  | consDisc σ head tail ih =>
    exact (ih hjump.2 hact.2).comp (head.continuous_eval_of_jump_eq_zero hjump.1 hact.1)
  | consRes σ head tail ih => exact (ih hjump hact.2).comp (head.continuous_eval hact.1)

/-- Every zero-jump `DeltaChain` whose activations are `ContDiff ℝ k` defines a `ContDiff ℝ k` map.
-/
theorem contDiff_eval_of_hasZeroJumps {m n : ℕ} {k : WithTop ℕ∞} {c : DeltaChain m n}
    (hjump : c.HasZeroJumps) (hact : c.AllActivations (ContDiff ℝ k)) :
    ContDiff ℝ k c.eval := by
  induction c with
  | singleFC σ L => exact L.contDiff_eval hact
  | consFC σ head tail ih => exact (ih hjump hact.2).comp (head.contDiff_eval hact.1)
  | consDisc σ head tail ih =>
    exact (ih hjump.2 hact.2).comp (head.contDiff_eval_of_jump_eq_zero hjump.1 hact.1)
  | consRes σ head tail ih => exact (ih hjump hact.2).comp (head.contDiff_eval hact.1)

/-- Populate a `DeltaChain m n` of the same architectural template as `c₀` from a flat parameter
vector `θ : Fin c₀.paramCount → ℝ`. -/
def ofParams : {m n : ℕ} → (c₀ : DeltaChain m n) → (Fin c₀.paramCount → ℝ) → DeltaChain m n
  | _, _, singleFC σ _, θ => singleFC σ (FCLayer.ofParams θ)
  | m, _, @consFC _ k _ σ _ tail₀, θ =>
      consFC σ (FCLayer.ofParams fun i ↦ θ (Fin.castAdd tail₀.paramCount i))
        (tail₀.ofParams fun j ↦ θ (Fin.natAdd (FCLayer.paramDim m k) j))
  | m, _, @consDisc _ k _ σ _ tail₀, θ =>
      consDisc σ (DiscontinuousLayer.ofParams fun i ↦ θ (Fin.castAdd tail₀.paramCount i))
        (tail₀.ofParams fun j ↦ θ (Fin.natAdd (DiscontinuousLayer.paramDim m k) j))
  | m, _, consRes σ _ tail₀, θ =>
      consRes σ (ResidualBlock.ofParams fun i ↦ θ (Fin.castAdd tail₀.paramCount i))
        (tail₀.ofParams fun j ↦ θ (Fin.natAdd (ResidualBlock.paramDim m) j))

/-- Parametric Euclidean scaling family `f̄_θ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)`
realized by a template `DeltaChain m n`. -/
noncomputable def fBarParam {m n : ℕ} (c₀ : DeltaChain m n) (θ : Fin c₀.paramCount → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((c₀.ofParams θ).eval x.ofLp)

lemma fBarParam_def {m n : ℕ} (c₀ : DeltaChain m n) (θ : Fin c₀.paramCount → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    c₀.fBarParam θ x = WithLp.toLp 2 ((c₀.ofParams θ).eval x.ofLp) := rfl

end DeltaChain

/-! ### 4. Appendix A Residual $\delta$NN Architecture and Smooth vs Discontinuous Regimes -/

/-- Residual $\delta$NN architecture parameterized by input dimension `dIn`, hidden width `w`,
discontinuous-layer width `dW`, and output dimension `dOut`: two `elu` input fully-connected layers,
one `elu` residual block, three `elu` `DeltaBlockStage` blocks, one `elu` penultimate
fully-connected layer, and a final linear (`id`) output fully-connected layer. -/
@[ext]
structure ResidualDeltaNet (dIn w dW dOut : ℕ) where
  /-- First input fully-connected layer (`dIn → w`, `elu`). -/
  inFc₁ : FCLayer dIn w
  /-- Second input fully-connected layer (`w → w`, `elu`). -/
  inFc₂ : FCLayer w w
  /-- Initial residual block (`w → w`, `elu`). -/
  inRes : ResidualBlock w
  /-- First discontinuous stage (`w → w → dW`, `elu`). -/
  stage₁ : DeltaBlockStage w w dW
  /-- Second discontinuous stage (`dW → w → dW`, `elu`). -/
  stage₂ : DeltaBlockStage dW w dW
  /-- Third discontinuous stage (`dW → w → dW`, `elu`). -/
  stage₃ : DeltaBlockStage dW w dW
  /-- Penultimate fully-connected layer (`dW → w`, `elu`). -/
  penultFc : FCLayer dW w
  /-- Final linear output layer (`w → dOut`, `id`). -/
  outFc : FCLayer w dOut

/-- Planar residual $\delta$NN architecture (`ℝ² → ℝ` with hidden width `128` and
discontinuous-layer width `16`). -/
abbrev AppendixADeltaNet : Type := ResidualDeltaNet 2 128 16 1

namespace ResidualDeltaNet

/-- Total scalar parameter dimension of `ResidualDeltaNet dIn w dW dOut`. -/
def paramDim (dIn w dW dOut : ℕ) : ℕ :=
  (((FCLayer.paramDim dIn w + FCLayer.paramDim w w) +
    (ResidualBlock.paramDim w + DeltaBlockStage.paramDim w w dW)) +
   ((DeltaBlockStage.paramDim dW w dW + DeltaBlockStage.paramDim dW w dW) +
    (FCLayer.paramDim dW w + FCLayer.paramDim w dOut)))

/-- Total scalar parameter count of `net : ResidualDeltaNet dIn w dW dOut`. -/
def paramCount {dIn w dW dOut : ℕ} (_ : ResidualDeltaNet dIn w dW dOut) : ℕ :=
  paramDim dIn w dW dOut

@[simp, grind =] lemma paramCount_eq {dIn w dW dOut : ℕ} (net : ResidualDeltaNet dIn w dW dOut) :
    net.paramCount = paramDim dIn w dW dOut := rfl

/-- Predicate asserting that all three discontinuous stages of `net` have `jump = 0`. -/
def HasZeroJumps {dIn w dW dOut : ℕ} (net : ResidualDeltaNet dIn w dW dOut) : Prop :=
  net.stage₁.disc.jump = 0 ∧ net.stage₂.disc.jump = 0 ∧ net.stage₃.disc.jump = 0

lemma hasZeroJumps_def {dIn w dW dOut : ℕ} (net : ResidualDeltaNet dIn w dW dOut) :
    net.HasZeroJumps ↔
      net.stage₁.disc.jump = 0 ∧ net.stage₂.disc.jump = 0 ∧ net.stage₃.disc.jump = 0 := Iff.rfl

@[simp, grind =] lemma hasZeroJumps_iff {dIn w dW dOut : ℕ} (net : ResidualDeltaNet dIn w dW dOut) :
    net.HasZeroJumps ↔
      net.stage₁.disc.jump = 0 ∧ net.stage₂.disc.jump = 0 ∧ net.stage₃.disc.jump = 0 := Iff.rfl

/-- Coordinate-space evaluation `(Fin dIn → ℝ) → (Fin dOut → ℝ)` of `ResidualDeltaNet`. -/
noncomputable def evalCoord {dIn w dW dOut : ℕ} (net : ResidualDeltaNet dIn w dW dOut)
    (x : Fin dIn → ℝ) : Fin dOut → ℝ :=
  net.outFc.eval id
    (net.penultFc.eval elu
      (net.stage₃.eval elu
        (net.stage₂.eval elu
          (net.stage₁.eval elu
            (net.inRes.eval elu (net.inFc₂.eval elu (net.inFc₁.eval elu x)))))))

lemma evalCoord_def {dIn w dW dOut : ℕ} (net : ResidualDeltaNet dIn w dW dOut) (x : Fin dIn → ℝ) :
    net.evalCoord x =
      net.outFc.eval id
        (net.penultFc.eval elu
          (net.stage₃.eval elu
            (net.stage₂.eval elu
              (net.stage₁.eval elu
                (net.inRes.eval elu (net.inFc₂.eval elu (net.inFc₁.eval elu x))))))) := rfl

/-- Euclidean vector evaluation `EuclideanSpace ℝ (Fin dIn) → EuclideanSpace ℝ (Fin dOut)` of
`ResidualDeltaNet`. -/
noncomputable def evalEuclid {dIn w dW dOut : ℕ} (net : ResidualDeltaNet dIn w dW dOut)
    (x : EuclideanSpace ℝ (Fin dIn)) : EuclideanSpace ℝ (Fin dOut) :=
  WithLp.toLp 2 (net.evalCoord x.ofLp)

lemma evalEuclid_def {dIn w dW dOut : ℕ} (net : ResidualDeltaNet dIn w dW dOut)
    (x : EuclideanSpace ℝ (Fin dIn)) : net.evalEuclid x = WithLp.toLp 2 (net.evalCoord x.ofLp) :=
  rfl

@[simp, grind =] lemma evalEuclid_apply {dIn w dW dOut : ℕ} (net : ResidualDeltaNet dIn w dW dOut)
    (x : EuclideanSpace ℝ (Fin dIn)) (j : Fin dOut) :
    net.evalEuclid x j = net.evalCoord x.ofLp j := rfl

/-- Scalar evaluation `EuclideanSpace ℝ (Fin dIn) → ℝ` of `ResidualDeltaNet dIn w dW 1`. -/
noncomputable def evalScalar {dIn w dW : ℕ} (net : ResidualDeltaNet dIn w dW 1)
    (x : EuclideanSpace ℝ (Fin dIn)) : ℝ := net.evalCoord x.ofLp 0

lemma evalScalar_def {dIn w dW : ℕ} (net : ResidualDeltaNet dIn w dW 1)
    (x : EuclideanSpace ℝ (Fin dIn)) : net.evalScalar x = net.evalCoord x.ofLp 0 := rfl

@[simp, grind =] lemma evalScalar_apply {dIn w dW : ℕ}
    (net : ResidualDeltaNet dIn w dW 1) (x : EuclideanSpace ℝ (Fin dIn)) :
    net.evalScalar x = net.evalCoord x.ofLp 0 := rfl

/-- Scalar evaluation agrees with coordinate `0` of `evalEuclid`. -/
lemma evalScalar_eq_evalEuclid_zero {dIn w dW : ℕ}
    (net : ResidualDeltaNet dIn w dW 1) (x : EuclideanSpace ℝ (Fin dIn)) :
    net.evalScalar x = net.evalEuclid x 0 := rfl

/-- Canonical embedding of a `ResidualDeltaNet dIn w dW dOut` into `DeltaChain dIn dOut`. -/
noncomputable def toDeltaChain {dIn w dW dOut : ℕ} (net : ResidualDeltaNet dIn w dW dOut) :
    DeltaChain dIn dOut :=
  DeltaChain.consFC elu net.inFc₁ <| DeltaChain.consFC elu net.inFc₂ <|
  DeltaChain.consRes elu net.inRes <|
  DeltaChain.consFC elu net.stage₁.fc <| DeltaChain.consRes elu net.stage₁.res <|
  DeltaChain.consDisc elu net.stage₁.disc <|
  DeltaChain.consFC elu net.stage₂.fc <| DeltaChain.consRes elu net.stage₂.res <|
  DeltaChain.consDisc elu net.stage₂.disc <|
  DeltaChain.consFC elu net.stage₃.fc <| DeltaChain.consRes elu net.stage₃.res <|
  DeltaChain.consDisc elu net.stage₃.disc <|
  DeltaChain.consFC elu net.penultFc <| DeltaChain.singleFC id net.outFc

@[simp, grind =] theorem eval_toDeltaChain {dIn w dW dOut : ℕ}
    (net : ResidualDeltaNet dIn w dW dOut) (x : Fin dIn → ℝ) :
    net.toDeltaChain.eval x = net.evalCoord x := rfl

@[simp, grind =] theorem hasZeroJumps_toDeltaChain_iff {dIn w dW dOut : ℕ}
    (net : ResidualDeltaNet dIn w dW dOut) :
    net.toDeltaChain.HasZeroJumps ↔ net.HasZeroJumps := by simp [toDeltaChain, HasZeroJumps]

/-- Whenever all three discontinuous layers in `net` have `jump = 0`, `net.evalCoord` is `C^1` on
`Fin dIn → ℝ`. -/
theorem contDiff_one_evalCoord_of_hasZeroJumps {dIn w dW dOut : ℕ}
    {net : ResidualDeltaNet dIn w dW dOut} (hjump : net.HasZeroJumps) :
    ContDiff ℝ 1 net.evalCoord :=
  DeltaChain.contDiff_eval_of_hasZeroJumps
    (net.hasZeroJumps_toDeltaChain_iff.mpr hjump)
    (by simp [toDeltaChain, contDiff_one_elu, contDiff_id])

/-- Whenever all three discontinuous layers in `net` have `jump = 0`, `net.evalEuclid` is `C^1` on
`EuclideanSpace ℝ (Fin dIn)`. -/
theorem contDiff_one_evalEuclid_of_hasZeroJumps {dIn w dW dOut : ℕ}
    {net : ResidualDeltaNet dIn w dW dOut} (hjump : net.HasZeroJumps) :
    ContDiff ℝ 1 net.evalEuclid :=
  (PiLp.contDiff_toLp (p := 2)).comp
    ((contDiff_one_evalCoord_of_hasZeroJumps hjump).comp (PiLp.contDiff_ofLp (p := 2)))

/-- Whenever all three discontinuous layers in `net` have `jump = 0`, `net.evalScalar` is `C^1` on
`EuclideanSpace ℝ (Fin dIn)`. -/
theorem contDiff_one_evalScalar_of_hasZeroJumps {dIn w dW : ℕ}
    {net : ResidualDeltaNet dIn w dW 1} (hjump : net.HasZeroJumps) :
    ContDiff ℝ 1 net.evalScalar :=
  (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
    ((contDiff_one_evalCoord_of_hasZeroJumps hjump).comp (PiLp.contDiff_ofLp (p := 2)))

/-- Whenever all three discontinuous layers in `net` have `jump = 0`, `net.evalScalar` is
continuous on `EuclideanSpace ℝ (Fin dIn)`. -/
theorem continuous_evalScalar_of_hasZeroJumps {dIn w dW : ℕ}
    {net : ResidualDeltaNet dIn w dW 1} (hjump : net.HasZeroJumps) :
    Continuous net.evalScalar :=
  (contDiff_one_evalScalar_of_hasZeroJumps hjump).continuous

/-- Construct a `ResidualDeltaNet dIn w dW dOut` from a flat parameter vector
`θ : Fin (paramDim dIn w dW dOut) → ℝ`. -/
def ofParams {dIn w dW dOut : ℕ} (θ : Fin (paramDim dIn w dW dOut) → ℝ) :
    ResidualDeltaNet dIn w dW dOut :=
  let p₁ := FCLayer.paramDim dIn w
  let p₂ := FCLayer.paramDim w w
  let p₃ := ResidualBlock.paramDim w
  let p₄ := DeltaBlockStage.paramDim w w dW
  let p₅ := DeltaBlockStage.paramDim dW w dW
  let p₆ := DeltaBlockStage.paramDim dW w dW
  let p₇ := FCLayer.paramDim dW w
  let p₈ := FCLayer.paramDim w dOut
  let θL : Fin ((p₁ + p₂) + (p₃ + p₄)) → ℝ := fun i ↦ θ (Fin.castAdd ((p₅ + p₆) + (p₇ + p₈)) i)
  let θR : Fin ((p₅ + p₆) + (p₇ + p₈)) → ℝ := fun j ↦ θ (Fin.natAdd ((p₁ + p₂) + (p₃ + p₄)) j)
  let θLL : Fin (p₁ + p₂) → ℝ := fun i ↦ θL (Fin.castAdd (p₃ + p₄) i)
  let θLR : Fin (p₃ + p₄) → ℝ := fun j ↦ θL (Fin.natAdd (p₁ + p₂) j)
  let θRL : Fin (p₅ + p₆) → ℝ := fun i ↦ θR (Fin.castAdd (p₇ + p₈) i)
  let θRR : Fin (p₇ + p₈) → ℝ := fun j ↦ θR (Fin.natAdd (p₅ + p₆) j)
  { inFc₁ := FCLayer.ofParams fun i ↦ θLL (Fin.castAdd p₂ i)
    inFc₂ := FCLayer.ofParams fun j ↦ θLL (Fin.natAdd p₁ j)
    inRes := ResidualBlock.ofParams fun i ↦ θLR (Fin.castAdd p₄ i)
    stage₁ := DeltaBlockStage.ofParams fun j ↦ θLR (Fin.natAdd p₃ j)
    stage₂ := DeltaBlockStage.ofParams fun i ↦ θRL (Fin.castAdd p₆ i)
    stage₃ := DeltaBlockStage.ofParams fun j ↦ θRL (Fin.natAdd p₅ j)
    penultFc := FCLayer.ofParams fun i ↦ θRR (Fin.castAdd p₈ i)
    outFc := FCLayer.ofParams fun j ↦ θRR (Fin.natAdd p₇ j) }

/-- Every `ResidualDeltaNet dIn w dW dOut` is realized by a flat parameter vector in
`Fin (paramDim dIn w dW dOut) → ℝ`. -/
theorem ofParams_surjective {dIn w dW dOut : ℕ} :
    Function.Surjective (ofParams (dIn := dIn) (w := w) (dW := dW) (dOut := dOut)) := by
  intro net
  obtain ⟨θ₁, h₁⟩ := FCLayer.ofParams_surjective net.inFc₁
  obtain ⟨θ₂, h₂⟩ := FCLayer.ofParams_surjective net.inFc₂
  obtain ⟨θ₃, h₃⟩ := ResidualBlock.ofParams_surjective net.inRes
  obtain ⟨θ₄, h₄⟩ := DeltaBlockStage.ofParams_surjective net.stage₁
  obtain ⟨θ₅, h₅⟩ := DeltaBlockStage.ofParams_surjective net.stage₂
  obtain ⟨θ₆, h₆⟩ := DeltaBlockStage.ofParams_surjective net.stage₃
  obtain ⟨θ₇, h₇⟩ := FCLayer.ofParams_surjective net.penultFc
  obtain ⟨θ₈, h₈⟩ := FCLayer.ofParams_surjective net.outFc
  refine ⟨Fin.append (Fin.append (Fin.append θ₁ θ₂) (Fin.append θ₃ θ₄))
    (Fin.append (Fin.append θ₅ θ₆) (Fin.append θ₇ θ₈)), ?_⟩
  simp only [ofParams, FCLayer.paramDim_eq, Fin.append_left, Fin.append_right,
    h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]

/-- Parametric $\delta$NN scaling map
`f̄_θ : EuclideanSpace ℝ (Fin dIn) → EuclideanSpace ℝ (Fin dOut)` realized by
`ResidualDeltaNet.ofParams θ`. -/
noncomputable def fBarParam {dIn w dW dOut : ℕ} (θ : Fin (paramDim dIn w dW dOut) → ℝ)
    (x : EuclideanSpace ℝ (Fin dIn)) : EuclideanSpace ℝ (Fin dOut) :=
  (ofParams θ).evalEuclid x

lemma fBarParam_def {dIn w dW dOut : ℕ} (θ : Fin (paramDim dIn w dW dOut) → ℝ)
    (x : EuclideanSpace ℝ (Fin dIn)) : fBarParam θ x = (ofParams θ).evalEuclid x := rfl

end ResidualDeltaNet

/-- Parametric scalar scaling function `f̄_θ : EuclideanSpace ℝ (Fin 2) → ℝ` realized by
`AppendixADeltaNet` (`ResidualDeltaNet 2 128 16 1`) at flat parameter vector `θ`. -/
noncomputable def appendixAScalingParam (θ : Fin (ResidualDeltaNet.paramDim 2 128 16 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (ResidualDeltaNet.ofParams θ).evalScalar x

lemma appendixAScalingParam_def (θ : Fin (ResidualDeltaNet.paramDim 2 128 16 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    appendixAScalingParam θ x = (ResidualDeltaNet.ofParams θ).evalScalar x := rfl

/-- Continuous/$C^1$ regime for `AppendixADeltaNet`: whenever all three discontinuous layers have
`jump = 0`, `net.evalScalar : EuclideanSpace ℝ (Fin 2) → ℝ` is `ContDiff ℝ 1` on all of
`EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_one_evalScalar_appendixA_of_zero_jumps (net : AppendixADeltaNet)
    (h₁ : net.stage₁.disc.jump = 0) (h₂ : net.stage₂.disc.jump = 0)
    (h₃ : net.stage₃.disc.jump = 0) : ContDiff ℝ 1 net.evalScalar :=
  ResidualDeltaNet.contDiff_one_evalScalar_of_hasZeroJumps ⟨h₁, h₂, h₃⟩

/-- Continuous regime for `AppendixADeltaNet`: whenever all three discontinuous layers have
`jump = 0`, `net.evalScalar : EuclideanSpace ℝ (Fin 2) → ℝ` is continuous on all of
`EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_evalScalar_appendixA_of_zero_jumps (net : AppendixADeltaNet)
    (h₁ : net.stage₁.disc.jump = 0) (h₂ : net.stage₂.disc.jump = 0)
    (h₃ : net.stage₃.disc.jump = 0) : Continuous net.evalScalar :=
  (contDiff_one_evalScalar_appendixA_of_zero_jumps net h₁ h₂ h₃).continuous

end Architecture

end Papers.arxiv_2407_10651.DiscontinuousNeuralNetwork

end

public section

open scoped Matrix Topology

namespace Papers.arxiv_2407_10651.DiscontinuousNeuralNetwork

/-! #### Explicit Discontinuous `AppendixADeltaNet` Witness on `[0, 1]^2` -/

private def coordZeroVec (n : ℕ) [NeZero n] (val : ℝ) : Fin n → ℝ :=
  fun j ↦ if j = 0 then val else 0

@[simp] private lemma coordZeroVec_zero {n : ℕ} [NeZero n] (val : ℝ) :
    coordZeroVec n val 0 = val := by simp [coordZeroVec]

private def coordZeroMat (m n : ℕ) [NeZero m] [NeZero n] : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

private lemma transpose_coordZeroMat_mulVec {m n : ℕ} [NeZero m] [NeZero n] (u : Fin m → ℝ) :
    (coordZeroMat m n)ᵀ *ᵥ u = coordZeroVec n (u 0) := by
  ext j
  change (∑ i : Fin m, (if i = 0 ∧ j = 0 then (1 : ℝ) else 0) * u i) =
    if j = 0 then u 0 else 0
  rw [Finset.sum_eq_single (0 : Fin m)]
  · by_cases hj : j = 0 <;> simp [hj]
  · intro i _ hi; simp [hi]
  · intro h0; exact absurd (Finset.mem_univ (0 : Fin m)) h0

private def passFC (m n : ℕ) [NeZero m] [NeZero n] : FCLayer m n := ⟨coordZeroMat m n, 0⟩

private lemma eval_passFC {m n : ℕ} [NeZero m] [NeZero n] {σ : ℝ → ℝ} (hσ0 : σ 0 = 0)
    (u : Fin m → ℝ) : (passFC m n).eval σ u = coordZeroVec n (σ (u 0)) := by
  ext j
  rw [FCLayer.eval_apply, passFC, add_zero, transpose_coordZeroMat_mulVec]
  by_cases hj : j = 0 <;> simp [coordZeroVec, hj, hσ0]

private def passRes (w : ℕ) [NeZero w] : ResidualBlock w := ⟨⟨0, 0⟩, passFC w w⟩

private lemma eval_passRes {w : ℕ} [NeZero w] (u : Fin w → ℝ) :
    (passRes w).eval elu u = coordZeroVec w (elu (u 0)) := by
  ext j
  rw [ResidualBlock.eval_apply, passRes]
  have h1 : ((0 : Matrix (Fin w) (Fin w) ℝ)ᵀ *ᵥ u + 0) j = 0 := by simp
  have h2 : ((passFC w w).weightᵀ *ᵥ u + (passFC w w).bias) j = coordZeroVec w (u 0) j := by
    rw [passFC, add_zero, transpose_coordZeroMat_mulVec]
  rw [h1, elu_zero, zero_add, h2]
  by_cases hj : j = 0 <;> simp [coordZeroVec, hj]

private def passStage (inW w dW : ℕ) [NeZero inW] [NeZero w] [NeZero dW] :
    DeltaBlockStage inW w dW := ⟨passFC inW w, passRes w, ⟨coordZeroMat w dW, 0, 0⟩⟩

private lemma eval_passStage {inW w dW : ℕ} [NeZero inW] [NeZero w] [NeZero dW] (u : Fin inW → ℝ) :
    (passStage inW w dW).eval elu u = coordZeroVec dW (elu (elu (elu (u 0)))) := by
  rw [DeltaBlockStage.eval_def, passStage, eval_passFC elu_zero, eval_passRes]
  ext j
  rw [DiscontinuousLayer.eval_apply]
  simp only [coordZeroVec_zero, add_zero, Pi.zero_apply, zero_mul, transpose_coordZeroMat_mulVec]
  by_cases hj : j = 0 <;> simp [coordZeroVec, hj]

private def jumpStage (inW w dW : ℕ) [NeZero inW] [NeZero w] [NeZero dW] (b₀ α₀ : ℝ) :
    DeltaBlockStage inW w dW :=
  ⟨passFC inW w, passRes w, ⟨coordZeroMat w dW, coordZeroVec dW b₀, coordZeroVec dW α₀⟩⟩

private lemma eval_jumpStage {inW w dW : ℕ} [NeZero inW] [NeZero w] [NeZero dW]
    (b₀ α₀ : ℝ) (u : Fin inW → ℝ) :
    (jumpStage inW w dW b₀ α₀).eval elu u =
      coordZeroVec dW
        (elu (elu (elu (u 0)) + b₀) + α₀ * heavisideStep (elu (elu (u 0)) + b₀)) := by
  rw [DeltaBlockStage.eval_def, jumpStage, eval_passFC elu_zero, eval_passRes]
  ext j
  rw [DiscontinuousLayer.eval_apply]
  simp only [coordZeroVec_zero]
  have hpre : ((coordZeroMat w dW)ᵀ *ᵥ coordZeroVec w (elu (elu (u 0))) +
      coordZeroVec dW b₀) j = if j = 0 then elu (elu (u 0)) + b₀ else 0 := by
    rw [Pi.add_apply, transpose_coordZeroMat_mulVec]
    by_cases hj : j = 0 <;> simp [coordZeroVec, hj]
  rw [hpre]
  by_cases hj : j = 0 <;> simp [coordZeroVec, hj]

/-- Explicit `AppendixADeltaNet` witness propagating the first Euclidean coordinate `x 0` across
hidden width `128` and jump width `16`, introducing a unit-height discontinuity across the vertical
line `x 0 = 1 / 2` in the third discontinuous stage. -/
noncomputable def stepAppendixANet : AppendixADeltaNet where
  inFc₁ := passFC 2 128
  inFc₂ := passFC 128 128
  inRes := passRes 128
  stage₁ := passStage 128 128 16
  stage₂ := passStage 16 128 16
  stage₃ := jumpStage 16 128 16 (-(1 / 2 : ℝ)) 1
  penultFc := passFC 16 128
  outFc := passFC 128 1

/-- Closed-form evaluation of `stepAppendixANet.evalScalar` on `0 ≤ x 0`: all pre-jump `elu` layers
act as the identity on `x 0 ≥ 0`, giving `elu (elu (x 0 - 1 / 2) + heavisideStep (x 0 - 1 / 2))`.
-/
theorem stepAppendixANet_evalScalar_of_nonneg {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 ≤ x 0) :
    stepAppendixANet.evalScalar x =
      elu (elu (x 0 - 1 / 2) + heavisideStep (x 0 - 1 / 2)) := by
  rw [ResidualDeltaNet.evalScalar_def, ResidualDeltaNet.evalCoord_def, stepAppendixANet]
  have hx' : 0 ≤ x.ofLp 0 := hx
  rw [eval_passFC elu_zero, eval_passFC elu_zero, eval_passRes, eval_passStage, eval_passStage,
    eval_jumpStage, eval_passFC elu_zero, eval_passFC rfl]
  simp [elu_of_nonneg hx', sub_eq_add_neg]

/-- Positive-side limit of `stepAppendixANet.evalScalar` across any point `x₀` on `x₀ 0 = 1 / 2`:
as `t → 0⁺` along `EuclideanSpace.single 0 1`, `evalScalar` converges to `1`. -/
theorem tendsto_stepAppendixANet_nhdsGT {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ 0 = 1 / 2) :
    Filter.Tendsto
      (fun t : ℝ ↦ stepAppendixANet.evalScalar (x₀ + t • EuclideanSpace.single 0 1))
      (𝓝[>] 0) (𝓝 1) := by
  have hlim : Filter.Tendsto (fun t : ℝ ↦ t + 1) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Filter.Tendsto (fun t : ℝ ↦ t + 1) (𝓝 0) (𝓝 (0 + 1)) :=
      (by fun_prop : Continuous fun t : ℝ ↦ t + 1).tendsto 0
    simpa using h0.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hcoord : (x₀ + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 / 2 + t := by
    simp [hx₀]
  rw [stepAppendixANet_evalScalar_of_nonneg (by linarith [hcoord]), hcoord]
  have hsub : 1 / 2 + t - 1 / 2 = t := by ring
  rw [hsub, elu_of_nonneg ht.le, heavisideStep_of_nonneg ht.le,
    elu_of_nonneg (by linarith : 0 ≤ t + 1)]

/-- Negative-side limit of `stepAppendixANet.evalScalar` across any point `x₀` on `x₀ 0 = 1 / 2`:
as `t → 0⁻` along `EuclideanSpace.single 0 1`, `evalScalar` converges to `0`. -/
theorem tendsto_stepAppendixANet_nhdsLT {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ 0 = 1 / 2) :
    Filter.Tendsto
      (fun t : ℝ ↦ stepAppendixANet.evalScalar (x₀ + t • EuclideanSpace.single 0 1))
      (𝓝[<] 0) (𝓝 0) := by
  have hlim : Filter.Tendsto (fun t : ℝ ↦ elu (elu t)) (𝓝[<] 0) (𝓝 0) := by
    have h0 : Filter.Tendsto (fun t : ℝ ↦ elu (elu t)) (𝓝 0) (𝓝 (elu (elu 0))) :=
      (continuous_elu.comp continuous_elu).tendsto 0
    simpa using h0.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : -(1 / 2 : ℝ) < 0)] with t ht
  have hcoord : (x₀ + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 / 2 + t := by
    simp [hx₀]
  rw [stepAppendixANet_evalScalar_of_nonneg (by linarith [hcoord, ht.1]), hcoord]
  have hsub : 1 / 2 + t - 1 / 2 = t := by ring
  rw [hsub, heavisideStep_of_neg ht.2, add_zero]

/-- Discontinuous regime for `AppendixADeltaNet`: `stepAppendixANet.evalScalar` has a genuine jump
discontinuity across `x 0 = 1 / 2` inside the unit square `[0, 1]^2` and is therefore not
continuous on `[0, 1]^2`. -/
theorem not_continuousOn_stepAppendixANet_unitSquare :
    ¬ ContinuousOn stepAppendixANet.evalScalar
        {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1} := by
  intro hcont
  let s : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1}
  let x₀ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single 0 1
  have hx₀_coord0 : x₀ 0 = 1 / 2 := by simp [x₀]
  have hx₀_coord1 : x₀ 1 = 0 := by simp [x₀]
  have hx₀_mem : x₀ ∈ s := by simp [s, hx₀_coord0, hx₀_coord1]; norm_num
  have hval0 : stepAppendixANet.evalScalar x₀ = 1 := by
    rw [stepAppendixANet_evalScalar_of_nonneg (by linarith [hx₀_coord0]), hx₀_coord0]
    norm_num [elu_of_nonneg]
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x₀ + t • EuclideanSpace.single 0 1
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_maps : ∀ᶠ t in 𝓝[<] (0 : ℝ), γ t ∈ s := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : -(1 / 2 : ℝ) < 0)] with t ht
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp [γ, hx₀_coord0]; linarith [ht.1]
    · simp [γ, hx₀_coord0]; linarith [ht.2]
    · simp [γ, hx₀_coord1]
  have hγ_tendsto : Filter.Tendsto γ (𝓝[<] 0) (𝓝[s] x₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hγ_maps⟩
    have h0 : γ 0 = x₀ := by simp [γ]
    exact h0 ▸ hγ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim1 : Filter.Tendsto (stepAppendixANet.evalScalar ∘ γ) (𝓝[<] 0) (𝓝 1) := by
    rw [← hval0]
    exact (hcont x₀ hx₀_mem).tendsto.comp hγ_tendsto
  have hlim0 : Filter.Tendsto (stepAppendixANet.evalScalar ∘ γ) (𝓝[<] 0) (𝓝 0) :=
    tendsto_stepAppendixANet_nhdsLT hx₀_coord0
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hlim0 hlim1
  norm_num at h01

end Papers.arxiv_2407_10651.DiscontinuousNeuralNetwork

end
