module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananth Balashankar, Ziteng Sun, Jonathan
   Berant, Jacob Eisenstein, Michael Collins, Adrian Hutter, Jong Lee, Chirag Nagpal, Flavien
   Prost, Aradhana Sinha, Ananda Theertha Suresh, Ahmad Beirami, "InfAlign: Inference-aware
   language model alignment", arXiv:2412.19792 (v5), https://arxiv.org/abs/2412.19792. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Role of KL Divergence in Model Alignment (Appendix C, `arXiv:2412.19792v5`)

Formalizes Appendix C (`app:role-KL`, `main.tex:731-793`) of Balashankar et al.,
*InfAlign: Inference-aware language model alignment* (`arXiv:2412.19792v5`), on finite prompt
and response alphabets with a log-linear exponential family parameterized over
`EuclideanSpace ℝ (Fin d)`:

- **Log-linear exponential family**: partition function `logLinearPartition`, conditional
  probabilities `logLinearProb`, associated measure `logLinearMeasure`, KL divergence formula
  `toReal_klDiv_logLinearMeasure`, and objectives `sftLoss`, `roLoss`, `expectedKLReverse`,
  `expectedKLForward`, `bilevelLossReverseKL`, `bilevelLossForwardKL`, and `multitaskLoss`.
- **SFT first-order optimality (`lem:sft`)**: gradient of `logLinearPartition`, gradient of
  `sftLoss`, and the first-order optimality condition `lem_sft`.
- **Bregman divergence identities**: reverse-KL and forward-KL Bregman representations
  `klDiv_logLinear_eq_bregman_reverse` and `klDiv_logLinear_eq_bregman_forward`.
- **Role of KL in bilevel vs. multi-task alignment (`prop:role-of-KL`) — Reverse-KL
  Counterexample & Sharp Forward-KL Repair**:
  - `disproof_role_of_KL_reverse`: counterexample on a 1D Bernoulli log-linear model (`β = 1`,
    `θ_sft = 0`, `θ_bilevel = e₀`, `θ_multitask = log (√2 + 1) • e₀`) showing the literal
    reverse-KL bilevel objective `D_KL(π_θ ‖ p)` has a unique minimizer distinct from the
    multitask minimizer.
  - `bilevelLossForwardKL_eq_multitaskLoss_sub_sft` and `thm_role_of_KL_forward_repair`: sharp
    repair replacing reverse KL with forward KL `D_KL(p ‖ π_θ)` (and correcting the sign of
    `L_sft(θ*_sft)`), establishing equivalence of global minimizers for all `β ≠ 0`, together
    with `nonvacuity_role_of_KL_forward`.
-/

public section

namespace Papers.arxiv_2412_19792

open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open scoped RealInnerProductSpace ENNReal

section LogLinearFamily

variable {X Y : Type*} {d : ℕ}

/-- Log-partition function `A(θ; x) = log ∑_y exp(⟨θ, g(x, y)⟩)` of a log-linear model
(`main.tex:738-741`). -/
noncomputable def logLinearPartition [Fintype Y]
    (g : X → Y → EuclideanSpace ℝ (Fin d)) (x : X) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.log (∑ y : Y, Real.exp (inner ℝ θ (g x y)))

/-- Unfolding formula for `logLinearPartition`. -/
theorem logLinearPartition_def [Fintype Y]
    (g : X → Y → EuclideanSpace ℝ (Fin d)) (x : X) (θ : EuclideanSpace ℝ (Fin d)) :
    logLinearPartition g x θ = Real.log (∑ y : Y, Real.exp (inner ℝ θ (g x y))) := by
  rfl

private lemma sum_exp_inner_pos [Fintype Y] [Nonempty Y]
    (g : X → Y → EuclideanSpace ℝ (Fin d)) (x : X) (θ : EuclideanSpace ℝ (Fin d)) :
    0 < ∑ y : Y, Real.exp (inner ℝ θ (g x y)) :=
  Finset.sum_pos (fun y _ ↦ Real.exp_pos (inner ℝ θ (g x y))) Finset.univ_nonempty

/-- Conditional probability `π_θ(y | x) = exp(⟨θ, g(x, y)⟩ - A(θ; x))` of a log-linear model
(`main.tex:738`). -/
noncomputable def logLinearProb [Fintype Y]
    (g : X → Y → EuclideanSpace ℝ (Fin d)) (x : X) (θ : EuclideanSpace ℝ (Fin d)) (y : Y) : ℝ :=
  Real.exp (inner ℝ θ (g x y) - logLinearPartition g x θ)

/-- Unfolding formula for `logLinearProb`. -/
theorem logLinearProb_def [Fintype Y]
    (g : X → Y → EuclideanSpace ℝ (Fin d)) (x : X) (θ : EuclideanSpace ℝ (Fin d)) (y : Y) :
    logLinearProb g x θ y = Real.exp (inner ℝ θ (g x y) - logLinearPartition g x θ) := by
  rfl

/-- Ratio representation `π_θ(y | x) = exp(⟨θ, g(x, y)⟩) / ∑_{y'} exp(⟨θ, g(x, y')⟩)`. -/
theorem logLinearProb_eq_div [Fintype Y] [Nonempty Y]
    (g : X → Y → EuclideanSpace ℝ (Fin d)) (x : X) (θ : EuclideanSpace ℝ (Fin d)) (y : Y) :
    logLinearProb g x θ y =
      Real.exp (inner ℝ θ (g x y)) / ∑ y' : Y, Real.exp (inner ℝ θ (g x y')) := by
  rw [logLinearProb_def, Real.exp_sub, logLinearPartition_def,
    Real.exp_log (sum_exp_inner_pos g x θ)]

/-- Every log-linear conditional probability is strictly positive. -/
theorem logLinearProb_pos [Fintype Y]
    (g : X → Y → EuclideanSpace ℝ (Fin d)) (x : X) (θ : EuclideanSpace ℝ (Fin d)) (y : Y) :
    0 < logLinearProb g x θ y :=
  Real.exp_pos _

/-- Every log-linear conditional probability is nonnegative. -/
theorem logLinearProb_nonneg [Fintype Y]
    (g : X → Y → EuclideanSpace ℝ (Fin d)) (x : X) (θ : EuclideanSpace ℝ (Fin d)) (y : Y) :
    0 ≤ logLinearProb g x θ y :=
  (logLinearProb_pos g x θ y).le

/-- Logarithm of a log-linear conditional probability:
`log π_θ(y | x) = ⟨θ, g(x, y)⟩ - A(θ; x)`. -/
theorem log_logLinearProb [Fintype Y]
    (g : X → Y → EuclideanSpace ℝ (Fin d)) (x : X) (θ : EuclideanSpace ℝ (Fin d)) (y : Y) :
    Real.log (logLinearProb g x θ y) = inner ℝ θ (g x y) - logLinearPartition g x θ := by
  rw [logLinearProb_def, Real.log_exp]

/-- The log-linear conditional probabilities sum to `1` over a nonempty finite alphabet. -/
@[simp]
theorem sum_logLinearProb_eq_one [Fintype Y] [Nonempty Y]
    (g : X → Y → EuclideanSpace ℝ (Fin d)) (x : X) (θ : EuclideanSpace ℝ (Fin d)) :
    ∑ y : Y, logLinearProb g x θ y = 1 := by
  simp_rw [logLinearProb_eq_div, ← Finset.sum_div]
  exact div_self (sum_exp_inner_pos g x θ).ne'

/-- The log-linear conditional probabilities define a `ProbabilityTheory.IsProbDist`. -/
theorem isProbDist_logLinearProb [Fintype Y] [Nonempty Y]
    (g : X → Y → EuclideanSpace ℝ (Fin d)) (x : X) (θ : EuclideanSpace ℝ (Fin d)) :
    IsProbDist (logLinearProb g x θ) :=
  isProbDist_iff.mpr ⟨logLinearProb_nonneg g x θ, sum_logLinearProb_eq_one g x θ⟩

/-- The probability measure on `Y` induced by `logLinearProb g x θ`. -/
noncomputable def logLinearMeasure [Fintype Y] [Nonempty Y] [MeasurableSpace Y]
    (g : X → Y → EuclideanSpace ℝ (Fin d)) (x : X) (θ : EuclideanSpace ℝ (Fin d)) : Measure Y :=
  (isProbDist_logLinearProb g x θ).toPMF.toMeasure

/-- Unfolding formula for `logLinearMeasure`. -/
theorem logLinearMeasure_def [Fintype Y] [Nonempty Y] [MeasurableSpace Y]
    (g : X → Y → EuclideanSpace ℝ (Fin d)) (x : X) (θ : EuclideanSpace ℝ (Fin d)) :
    logLinearMeasure g x θ = (isProbDist_logLinearProb g x θ).toPMF.toMeasure := by
  rfl

instance instIsProbabilityMeasureLogLinearMeasure [Fintype Y] [Nonempty Y] [MeasurableSpace Y]
    (g : X → Y → EuclideanSpace ℝ (Fin d)) (x : X) (θ : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (logLinearMeasure g x θ) := by
  rw [logLinearMeasure_def]
  infer_instance

/-- Measure of a singleton under `logLinearMeasure`. -/
@[simp]
theorem logLinearMeasure_apply_singleton [Fintype Y] [Nonempty Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y]
    (g : X → Y → EuclideanSpace ℝ (Fin d)) (x : X) (θ : EuclideanSpace ℝ (Fin d)) (y : Y) :
    logLinearMeasure g x θ {y} = ENNReal.ofReal (logLinearProb g x θ y) := by
  rw [logLinearMeasure_def,
    (isProbDist_logLinearProb g x θ).toPMF.toMeasure_apply_singleton y (measurableSet_singleton y),
    IsProbDist.toPMF_apply]

/-- Real-valued measure of a singleton under `logLinearMeasure`. -/
@[simp]
theorem logLinearMeasure_real_singleton [Fintype Y] [Nonempty Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y]
    (g : X → Y → EuclideanSpace ℝ (Fin d)) (x : X) (θ : EuclideanSpace ℝ (Fin d)) (y : Y) :
    (logLinearMeasure g x θ).real {y} = logLinearProb g x θ y := by
  rw [Measure.real, logLinearMeasure_apply_singleton,
    ENNReal.toReal_ofReal (logLinearProb_nonneg g x θ y)]

/-- Finite-sum formula for `(klDiv (logLinearMeasure g x θ₁) (logLinearMeasure g x θ₂)).toReal`. -/
theorem toReal_klDiv_logLinearMeasure [Fintype Y] [Nonempty Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y]
    (g : X → Y → EuclideanSpace ℝ (Fin d)) (x : X) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    (klDiv (logLinearMeasure g x θ₁) (logLinearMeasure g x θ₂)).toReal =
      ∑ y : Y, logLinearProb g x θ₁ y *
        Real.log (logLinearProb g x θ₁ y / logLinearProb g x θ₂ y) := by
  have hpos : ∀ y : Y, logLinearMeasure g x θ₂ {y} ≠ 0 := by
    intro y
    rw [logLinearMeasure_apply_singleton]
    exact (ENNReal.ofReal_pos.mpr (logLinearProb_pos g x θ₂ y)).ne'
  have hac : logLinearMeasure g x θ₁ ≪ logLinearMeasure g x θ₂ :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hpos
  rw [toReal_klDiv_of_measure_eq hac (by simp only [measure_univ]),
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [smul_eq_mul, Measure.llr_eq_log_real_div_real_singleton _ _ y (hpos y) (measure_ne_top _ _),
    logLinearMeasure_real_singleton, logLinearMeasure_real_singleton]

/-- Difference-of-logs formula for
`(klDiv (logLinearMeasure g x θ₁) (logLinearMeasure g x θ₂)).toReal`. -/
theorem toReal_klDiv_logLinearMeasure_eq_sub [Fintype Y] [Nonempty Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y]
    (g : X → Y → EuclideanSpace ℝ (Fin d)) (x : X) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    (klDiv (logLinearMeasure g x θ₁) (logLinearMeasure g x θ₂)).toReal =
      ∑ y : Y, logLinearProb g x θ₁ y *
        (Real.log (logLinearProb g x θ₁ y) - Real.log (logLinearProb g x θ₂ y)) := by
  rw [toReal_klDiv_logLinearMeasure]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Real.log_div (logLinearProb_pos g x θ₁ y).ne' (logLinearProb_pos g x θ₂ y).ne']

/-- Supervised fine-tuning (SFT) loss
`L_sft(θ) = E_{(x, y) ~ D_sft}[A(θ; x) - ⟨θ, g(x, y)⟩]` (`main.tex:747`). -/
noncomputable def sftLoss [Fintype X] [Fintype Y] (μ_x : X → ℝ) (p_sft : X → Y → ℝ)
    (g : X → Y → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ x : X, μ_x x * ∑ y : Y, p_sft x y * (logLinearPartition g x θ - inner ℝ θ (g x y))

/-- Unfolding formula for `sftLoss`. -/
theorem sftLoss_def [Fintype X] [Fintype Y] (μ_x : X → ℝ) (p_sft : X → Y → ℝ)
    (g : X → Y → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) :
    sftLoss μ_x p_sft g θ =
      ∑ x : X, μ_x x * ∑ y : Y, p_sft x y * (logLinearPartition g x θ - inner ℝ θ (g x y)) := by
  rfl

/-- Reward optimization (RO) loss `L_ro(θ) = -E_{x ~ μ} E_{y ~ π_θ}[r(x, y)]`
(`main.tex:762`). -/
noncomputable def roLoss [Fintype X] [Fintype Y] (μ_x : X → ℝ) (r : X → Y → ℝ)
    (g : X → Y → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -∑ x : X, μ_x x * ∑ y : Y, logLinearProb g x θ y * r x y

/-- Unfolding formula for `roLoss`. -/
theorem roLoss_def [Fintype X] [Fintype Y] (μ_x : X → ℝ) (r : X → Y → ℝ)
    (g : X → Y → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) :
    roLoss μ_x r g θ = -∑ x : X, μ_x x * ∑ y : Y, logLinearProb g x θ y * r x y := by
  rfl

/-- Expected reverse KL divergence `E_{x ~ μ}[D_KL(π_θ(· | x) ‖ π_{θ₀}(· | x))]`
(`main.tex:764-766`). -/
noncomputable def expectedKLReverse [Fintype X] [Fintype Y] [Nonempty Y] [MeasurableSpace Y]
    (μ_x : X → ℝ) (g : X → Y → EuclideanSpace ℝ (Fin d))
    (θ θ₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ x : X, μ_x x * (klDiv (logLinearMeasure g x θ) (logLinearMeasure g x θ₀)).toReal

/-- Unfolding formula for `expectedKLReverse`. -/
theorem expectedKLReverse_def [Fintype X] [Fintype Y] [Nonempty Y] [MeasurableSpace Y]
    (μ_x : X → ℝ) (g : X → Y → EuclideanSpace ℝ (Fin d))
    (θ θ₀ : EuclideanSpace ℝ (Fin d)) :
    expectedKLReverse μ_x g θ θ₀ =
      ∑ x : X, μ_x x * (klDiv (logLinearMeasure g x θ) (logLinearMeasure g x θ₀)).toReal := by
  rfl

/-- Expected forward KL divergence `E_{x ~ μ}[D_KL(π_{θ₀}(· | x) ‖ π_θ(· | x))]`
(used in the Bregman calculation at `main.tex:781`). -/
noncomputable def expectedKLForward [Fintype X] [Fintype Y] [Nonempty Y] [MeasurableSpace Y]
    (μ_x : X → ℝ) (g : X → Y → EuclideanSpace ℝ (Fin d))
    (θ₀ θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ x : X, μ_x x * (klDiv (logLinearMeasure g x θ₀) (logLinearMeasure g x θ)).toReal

/-- Unfolding formula for `expectedKLForward`. -/
theorem expectedKLForward_def [Fintype X] [Fintype Y] [Nonempty Y] [MeasurableSpace Y]
    (μ_x : X → ℝ) (g : X → Y → EuclideanSpace ℝ (Fin d))
    (θ₀ θ : EuclideanSpace ℝ (Fin d)) :
    expectedKLForward μ_x g θ₀ θ =
      ∑ x : X, μ_x x * (klDiv (logLinearMeasure g x θ₀) (logLinearMeasure g x θ)).toReal := by
  rfl

/-- Paper's literal bilevel loss with reverse KL:
`L_{bilevel, β}(θ) = D_KL(π_θ ‖ π_{θ_sft}) + β⁻¹ L_ro(θ)` (`main.tex:764`). -/
noncomputable def bilevelLossReverseKL [Fintype X] [Fintype Y] [Nonempty Y] [MeasurableSpace Y]
    (μ_x : X → ℝ) (g : X → Y → EuclideanSpace ℝ (Fin d)) (θ_sft : EuclideanSpace ℝ (Fin d))
    (r : X → Y → ℝ) (β : ℝ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  expectedKLReverse μ_x g θ θ_sft + β⁻¹ * roLoss μ_x r g θ

/-- Unfolding formula for `bilevelLossReverseKL`. -/
theorem bilevelLossReverseKL_def [Fintype X] [Fintype Y] [Nonempty Y] [MeasurableSpace Y]
    (μ_x : X → ℝ) (g : X → Y → EuclideanSpace ℝ (Fin d)) (θ_sft : EuclideanSpace ℝ (Fin d))
    (r : X → Y → ℝ) (β : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    bilevelLossReverseKL μ_x g θ_sft r β θ =
      expectedKLReverse μ_x g θ θ_sft + β⁻¹ * roLoss μ_x r g θ := by
  rfl

/-- Repaired bilevel loss with forward KL:
`D_KL(π_{θ_sft} ‖ π_θ) + β⁻¹ L_ro(θ)`. -/
noncomputable def bilevelLossForwardKL [Fintype X] [Fintype Y] [Nonempty Y] [MeasurableSpace Y]
    (μ_x : X → ℝ) (g : X → Y → EuclideanSpace ℝ (Fin d)) (θ_sft : EuclideanSpace ℝ (Fin d))
    (r : X → Y → ℝ) (β : ℝ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  expectedKLForward μ_x g θ_sft θ + β⁻¹ * roLoss μ_x r g θ

/-- Unfolding formula for `bilevelLossForwardKL`. -/
theorem bilevelLossForwardKL_def [Fintype X] [Fintype Y] [Nonempty Y] [MeasurableSpace Y]
    (μ_x : X → ℝ) (g : X → Y → EuclideanSpace ℝ (Fin d)) (θ_sft : EuclideanSpace ℝ (Fin d))
    (r : X → Y → ℝ) (β : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    bilevelLossForwardKL μ_x g θ_sft r β θ =
      expectedKLForward μ_x g θ_sft θ + β⁻¹ * roLoss μ_x r g θ := by
  rfl

/-- Multi-task SFT + RO loss `L_{multitask, β}(θ) = L_sft(θ) + β⁻¹ L_ro(θ)`
(`main.tex:770`). -/
noncomputable def multitaskLoss [Fintype X] [Fintype Y]
    (μ_x : X → ℝ) (p_sft : X → Y → ℝ) (g : X → Y → EuclideanSpace ℝ (Fin d))
    (r : X → Y → ℝ) (β : ℝ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sftLoss μ_x p_sft g θ + β⁻¹ * roLoss μ_x r g θ

/-- Unfolding formula for `multitaskLoss`. -/
theorem multitaskLoss_def [Fintype X] [Fintype Y]
    (μ_x : X → ℝ) (p_sft : X → Y → ℝ) (g : X → Y → EuclideanSpace ℝ (Fin d))
    (r : X → Y → ℝ) (β : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    multitaskLoss μ_x p_sft g r β θ = sftLoss μ_x p_sft g θ + β⁻¹ * roLoss μ_x r g θ := by
  rfl

end LogLinearFamily

section GradientsAndSFT

variable {X Y : Type*} {d : ℕ}

private lemma hasFDerivAt_inner_left (w θ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ inner ℝ z w)
      (toDual ℝ (EuclideanSpace ℝ (Fin d)) w) θ := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ inner ℝ z w) =
      ⇑(toDual ℝ (EuclideanSpace ℝ (Fin d)) w) := by
    ext z
    rw [real_inner_comm, toDual_apply_apply]
  rw [hfun]
  exact (toDual ℝ (EuclideanSpace ℝ (Fin d)) w).hasFDerivAt

/-- Gradient of the log-partition function `A(·; x)` at `θ`:
`∇_θ A(θ; x) = ∑_y π_θ(y | x) g(x, y)`. -/
theorem hasGradientAt_logLinearPartition [Fintype Y] [Nonempty Y]
    (g : X → Y → EuclideanSpace ℝ (Fin d)) (x : X) (θ : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (logLinearPartition g x) (∑ y : Y, logLinearProb g x θ y • g x y) θ := by
  have hterm : ∀ y : Y,
      HasFDerivAt (fun z ↦ Real.exp (inner ℝ z (g x y)))
        (Real.exp (inner ℝ θ (g x y)) • toDual ℝ (EuclideanSpace ℝ (Fin d)) (g x y)) θ :=
    fun y ↦ (hasFDerivAt_inner_left (g x y) θ).exp
  have hsum :
      HasFDerivAt (fun z ↦ ∑ y : Y, Real.exp (inner ℝ z (g x y)))
        (∑ y : Y, Real.exp (inner ℝ θ (g x y)) • toDual ℝ (EuclideanSpace ℝ (Fin d)) (g x y)) θ :=
    HasFDerivAt.fun_sum (fun y _ ↦ hterm y)
  have hlog :
      HasFDerivAt (logLinearPartition g x)
        ((∑ y : Y, Real.exp (inner ℝ θ (g x y)))⁻¹ •
          ∑ y : Y, Real.exp (inner ℝ θ (g x y)) • toDual ℝ (EuclideanSpace ℝ (Fin d)) (g x y)) θ :=
    hsum.log (sum_exp_inner_pos g x θ).ne'
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hlog.congr_fderiv ?_
  ext h
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
    toDual_apply_apply, smul_eq_mul, sum_inner, inner_smul_left, RCLike.conj_to_real]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [logLinearProb_eq_div, div_eq_inv_mul, mul_assoc]

/-- Exact formula for `gradient (logLinearPartition g x) θ`. -/
theorem gradient_logLinearPartition [Fintype Y] [Nonempty Y]
    (g : X → Y → EuclideanSpace ℝ (Fin d)) (x : X) (θ : EuclideanSpace ℝ (Fin d)) :
    gradient (logLinearPartition g x) θ = ∑ y : Y, logLinearProb g x θ y • g x y :=
  (hasGradientAt_logLinearPartition g x θ).gradient

/-- Gradient of the SFT loss `L_sft` at `θ` (`lem:sft`, `main.tex:759`):
`∇_θ L_sft(θ) = ∑_x μ(x) ∇_θ A(θ; x) - ∑_x μ(x) ∑_y p_sft(y | x) g(x, y)`. -/
theorem hasGradientAt_sftLoss [Fintype X] [Fintype Y] [Nonempty Y]
    (μ_x : X → ℝ) {p_sft : X → Y → ℝ} (hp : ∀ x, IsProbDist (p_sft x))
    (g : X → Y → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (sftLoss μ_x p_sft g)
      (∑ x : X, μ_x x • gradient (logLinearPartition g x) θ -
        ∑ x : X, μ_x x • ∑ y : Y, p_sft x y • g x y) θ := by
  have hrewrite :
      sftLoss μ_x p_sft g =
        fun z ↦ ∑ x : X, μ_x x * (logLinearPartition g x z -
          inner ℝ z (∑ y : Y, p_sft x y • g x y)) := by
    ext z
    rw [sftLoss_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hp x).sum_eq_one, one_mul,
      inner_sum, inner_smul_right]
  rw [hrewrite, hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ x : X,
      HasFDerivAt
        (fun z ↦ μ_x x * (logLinearPartition g x z - inner ℝ z (∑ y : Y, p_sft x y • g x y)))
        (μ_x x • (toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient (logLinearPartition g x) θ) -
          toDual ℝ (EuclideanSpace ℝ (Fin d)) (∑ y : Y, p_sft x y • g x y))) θ := by
    intro x
    have hA : HasFDerivAt (logLinearPartition g x)
        (toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient (logLinearPartition g x) θ)) θ := by
      rw [← hasGradientAt_iff_hasFDerivAt, gradient_logLinearPartition]
      exact hasGradientAt_logLinearPartition g x θ
    exact (hA.sub (hasFDerivAt_inner_left (∑ y : Y, p_sft x y • g x y) θ)).const_mul (μ_x x)
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) (fun x _ ↦ hterm x)
  refine hsum.congr_fderiv ?_
  simp only [← map_sub, ← map_smul, ← map_sum, smul_sub, Finset.sum_sub_distrib]

/-- **SFT First-Order Optimality** (`lem:sft`, `main.tex:750-760`): any local minimizer `θ_sft`
of `sftLoss` satisfies the moment-matching equation
`∑_x μ(x) ∇_θ A(θ_sft; x) = ∑_x μ(x) ∑_y p_sft(y | x) g(x, y)`. -/
theorem lem_sft [Fintype X] [Fintype Y] [Nonempty Y]
    {μ_x : X → ℝ} {p_sft : X → Y → ℝ} (hp : ∀ x, IsProbDist (p_sft x))
    {g : X → Y → EuclideanSpace ℝ (Fin d)} {θ_sft : EuclideanSpace ℝ (Fin d)}
    (hmin : IsLocalMin (sftLoss μ_x p_sft g) θ_sft) :
    ∑ x : X, μ_x x • gradient (logLinearPartition g x) θ_sft =
      ∑ x : X, μ_x x • ∑ y : Y, p_sft x y • g x y := by
  have hf := (hasGradientAt_sftLoss μ_x hp g θ_sft).hasFDerivAt
  have hzero := hmin.hasFDerivAt_eq_zero hf
  exact sub_eq_zero.mp ((toDual ℝ (EuclideanSpace ℝ (Fin d))).injective (by simpa using hzero))

/-- SFT first-order optimality (`lem:sft`) for global minimizers
`IsMinOn (sftLoss μ_x p_sft g) Set.univ θ_sft`. -/
theorem lem_sft_of_isMinOn [Fintype X] [Fintype Y] [Nonempty Y]
    {μ_x : X → ℝ} {p_sft : X → Y → ℝ} (hp : ∀ x, IsProbDist (p_sft x))
    {g : X → Y → EuclideanSpace ℝ (Fin d)} {θ_sft : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (sftLoss μ_x p_sft g) Set.univ θ_sft) :
    ∑ x : X, μ_x x • gradient (logLinearPartition g x) θ_sft =
      ∑ x : X, μ_x x • ∑ y : Y, p_sft x y • g x y :=
  lem_sft hp (hmin.isLocalMin Filter.univ_mem)

end GradientsAndSFT

section BregmanIdentities

variable {X Y : Type*} {d : ℕ}

/-- Reverse-KL Bregman divergence identity for log-linear exponential families:
`D_KL(π_θ(· | x) ‖ π_{θ₀}(· | x)) = A(θ₀; x) - A(θ; x) - ⟨θ₀ - θ, ∇_θ A(θ; x)⟩`. -/
theorem klDiv_logLinear_eq_bregman_reverse [Fintype Y] [Nonempty Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y]
    (g : X → Y → EuclideanSpace ℝ (Fin d)) (x : X) (θ θ₀ : EuclideanSpace ℝ (Fin d)) :
    (klDiv (logLinearMeasure g x θ) (logLinearMeasure g x θ₀)).toReal =
      logLinearPartition g x θ₀ - logLinearPartition g x θ -
        inner ℝ (θ₀ - θ) (gradient (logLinearPartition g x) θ) := by
  rw [toReal_klDiv_logLinearMeasure_eq_sub, gradient_logLinearPartition]
  have hterm : ∀ y : Y,
      logLinearProb g x θ y *
          (Real.log (logLinearProb g x θ y) - Real.log (logLinearProb g x θ₀ y)) =
        logLinearProb g x θ y * (logLinearPartition g x θ₀ - logLinearPartition g x θ) -
          logLinearProb g x θ y * inner ℝ (θ₀ - θ) (g x y) := by
    intro y
    rw [log_logLinearProb, log_logLinearProb, inner_sub_left]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_logLinearProb_eq_one, one_mul,
    inner_sum, inner_smul_right]

/-- Forward-KL Bregman divergence identity for log-linear exponential families (`main.tex:781`):
`D_KL(π_{θ₀}(· | x) ‖ π_θ(· | x)) = A(θ; x) - A(θ₀; x) - ⟨θ - θ₀, ∇_θ A(θ₀; x)⟩`. -/
theorem klDiv_logLinear_eq_bregman_forward [Fintype Y] [Nonempty Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y]
    (g : X → Y → EuclideanSpace ℝ (Fin d)) (x : X) (θ₀ θ : EuclideanSpace ℝ (Fin d)) :
    (klDiv (logLinearMeasure g x θ₀) (logLinearMeasure g x θ)).toReal =
      logLinearPartition g x θ - logLinearPartition g x θ₀ -
        inner ℝ (θ - θ₀) (gradient (logLinearPartition g x) θ₀) :=
  klDiv_logLinear_eq_bregman_reverse g x θ₀ θ

end BregmanIdentities

section Theorem4DisproofAndRepair

variable {X Y : Type*}

private noncomputable def bernoulliE0 : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

private def bernoulliMu : Unit → ℝ := fun _ ↦ 1

private noncomputable def bernoulliPSft : Unit → Bool → ℝ := fun _ _ ↦ 1 / 2

private noncomputable def bernoulliG : Unit → Bool → EuclideanSpace ℝ (Fin 1) :=
  fun _ b ↦ if b then bernoulliE0 else 0

private def bernoulliR : Unit → Bool → ℝ := fun _ b ↦ if b then 1 else 0

private lemma bernoulliMu_isProbDist : IsProbDist bernoulliMu :=
  isProbDist_const_one

private lemma bernoulliPSft_isProbDist (x : Unit) : IsProbDist (bernoulliPSft x) := by
  rw [isProbDist_iff, Fintype.sum_bool]
  refine ⟨fun _ ↦ by dsimp [bernoulliPSft]; norm_num, ?_⟩
  dsimp [bernoulliPSft]
  norm_num

private lemma bernoulli_inner_e0 (θ : EuclideanSpace ℝ (Fin 1)) :
    inner ℝ θ bernoulliE0 = θ 0 := by
  rw [bernoulliE0, EuclideanSpace.inner_single_right]
  simp

private lemma bernoulli_eq_smul_e0 (θ : EuclideanSpace ℝ (Fin 1)) :
    θ = (θ 0) • bernoulliE0 := by
  ext i
  fin_cases i
  simp [bernoulliE0]

private lemma bernoulli_partition (x : Unit) (θ : EuclideanSpace ℝ (Fin 1)) :
    logLinearPartition bernoulliG x θ = Real.log (1 + Real.exp (θ 0)) := by
  rw [logLinearPartition_def, Fintype.sum_bool]
  simp [bernoulliG, bernoulli_inner_e0, add_comm]

private lemma bernoulli_prob_true (x : Unit) (θ : EuclideanSpace ℝ (Fin 1)) :
    logLinearProb bernoulliG x θ true = Real.exp (θ 0) / (1 + Real.exp (θ 0)) := by
  rw [logLinearProb_eq_div, Fintype.sum_bool]
  simp [bernoulliG, bernoulli_inner_e0, add_comm]

private lemma bernoulli_prob_false (x : Unit) (θ : EuclideanSpace ℝ (Fin 1)) :
    logLinearProb bernoulliG x θ false = 1 / (1 + Real.exp (θ 0)) := by
  rw [logLinearProb_eq_div, Fintype.sum_bool]
  simp [bernoulliG, bernoulli_inner_e0, add_comm]

private lemma bernoulli_sftLoss_eq (θ : EuclideanSpace ℝ (Fin 1)) :
    sftLoss bernoulliMu bernoulliPSft bernoulliG θ =
      Real.log (1 + Real.exp (θ 0)) - (1 / 2 : ℝ) * θ 0 := by
  rw [sftLoss_def, Fintype.sum_unique, Fintype.sum_bool]
  simp [bernoulliMu, bernoulliPSft, bernoulliG, bernoulli_partition, bernoulli_inner_e0]
  ring

private lemma bernoulli_sftLoss_min (θ : EuclideanSpace ℝ (Fin 1)) :
    sftLoss bernoulliMu bernoulliPSft bernoulliG 0 ≤
      sftLoss bernoulliMu bernoulliPSft bernoulliG θ := by
  rw [bernoulli_sftLoss_eq, bernoulli_sftLoss_eq]
  simp only [PiLp.zero_apply, Real.exp_zero, mul_zero, sub_zero]
  norm_num only
  have hsq : 0 ≤ (Real.exp (θ 0 / 2) - 1) ^ 2 := sq_nonneg _
  have h2 : 2 * Real.exp (θ 0 / 2) ≤ 1 + Real.exp (θ 0) := by
    have hexp : Real.exp (θ 0 / 2) ^ 2 = Real.exp (θ 0) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    nlinarith [hsq, hexp]
  have hlog : Real.log (2 * Real.exp (θ 0 / 2)) ≤ Real.log (1 + Real.exp (θ 0)) :=
    Real.log_le_log (by positivity) h2
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
  linarith

private lemma bernoulli_bilevelReverse_eq (θ : EuclideanSpace ℝ (Fin 1)) :
    bilevelLossReverseKL bernoulliMu bernoulliG 0 bernoulliR 1 θ =
      Real.log 2 - Real.log (1 + Real.exp (θ 0)) +
        (θ 0 - 1) * (Real.exp (θ 0) / (1 + Real.exp (θ 0))) := by
  rw [bilevelLossReverseKL_def, expectedKLReverse_def, roLoss_def, Fintype.sum_unique,
    Fintype.sum_unique, klDiv_logLinear_eq_bregman_reverse, gradient_logLinearPartition,
    Fintype.sum_bool]
  simp only [bernoulliMu, one_mul, inv_one, Fintype.sum_bool, bernoulliR, Bool.false_eq_true,
    ↓reduceIte, mul_one, zero_sub, bernoulliG, bernoulli_partition, PiLp.zero_apply,
    Real.exp_zero, bernoulli_prob_true, inner_neg_left, inner_add_right,
    inner_smul_right, bernoulli_inner_e0, inner_zero_right]
  norm_num only
  ring

private lemma bernoulli_multitask_eq (θ : EuclideanSpace ℝ (Fin 1)) :
    multitaskLoss bernoulliMu bernoulliPSft bernoulliG bernoulliR 1 θ =
      Real.log (1 + Real.exp (θ 0)) - (1 / 2 : ℝ) * θ 0 -
        Real.exp (θ 0) / (1 + Real.exp (θ 0)) := by
  rw [multitaskLoss_def, bernoulli_sftLoss_eq, roLoss_def, Fintype.sum_unique, Fintype.sum_bool]
  simp [bernoulliMu, bernoulliR, bernoulli_prob_true]
  ring

private lemma unique_min_of_deriv_sign_change {φ φ' : ℝ → ℝ} {t₀ : ℝ}
    (hderiv : ∀ t, HasDerivAt φ (φ' t) t)
    (hneg : ∀ t < t₀, φ' t < 0)
    (hpos : ∀ t > t₀, 0 < φ' t) (t : ℝ) :
    φ t₀ ≤ φ t ∧ (φ t = φ t₀ → t = t₀) := by
  have hcont : Continuous φ := continuous_iff_continuousAt.mpr fun s ↦ (hderiv s).continuousAt
  have hanti : StrictAntiOn φ (Set.Iic t₀) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Iic t₀) hcont.continuousOn
      (fun x _ ↦ (hderiv x).hasDerivWithinAt) (fun x hx ↦ hneg x (by simpa [interior_Iic] using hx))
  have hmono : StrictMonoOn φ (Set.Ici t₀) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici t₀) hcont.continuousOn
      (fun x _ ↦ (hderiv x).hasDerivWithinAt) (fun x hx ↦ hpos x (by simpa [interior_Ici] using hx))
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · have hstrict : φ t₀ < φ t := hanti hlt.le le_rfl hlt
    exact ⟨hstrict.le, fun heq ↦ absurd heq hstrict.ne'⟩
  · exact ⟨le_rfl, fun _ ↦ rfl⟩
  · have hstrict : φ t₀ < φ t := hmono le_rfl hgt.le hgt
    exact ⟨hstrict.le, fun heq ↦ absurd heq hstrict.ne'⟩

private lemma hasDerivAt_sigmoid (t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp s / (1 + Real.exp s))
      (Real.exp t / (1 + Real.exp t) ^ 2) t := by
  have hden : 1 + Real.exp t ≠ 0 := by positivity
  have h := (Real.hasDerivAt_exp t).fun_div
    ((hasDerivAt_const t (1 : ℝ)).fun_add (Real.hasDerivAt_exp t)) hden
  convert h using 1
  ring

private lemma hasDerivAt_log_one_add_exp (t : ℝ) :
    HasDerivAt (fun s ↦ Real.log (1 + Real.exp s)) (Real.exp t / (1 + Real.exp t)) t := by
  have hpos : 0 < 1 + Real.exp t := by positivity
  exact ((hasDerivAt_const t (1 : ℝ)).fun_add (Real.hasDerivAt_exp t)).log hpos.ne'
    |>.congr_deriv (by ring)

private lemma bernoulli_bilevelReverse_min (θ : EuclideanSpace ℝ (Fin 1)) :
    bilevelLossReverseKL bernoulliMu bernoulliG 0 bernoulliR 1 bernoulliE0 ≤
      bilevelLossReverseKL bernoulliMu bernoulliG 0 bernoulliR 1 θ ∧
    (bilevelLossReverseKL bernoulliMu bernoulliG 0 bernoulliR 1 θ =
      bilevelLossReverseKL bernoulliMu bernoulliG 0 bernoulliR 1 bernoulliE0 →
      θ = bernoulliE0) := by
  let φ : ℝ → ℝ := fun t ↦
    Real.log 2 - Real.log (1 + Real.exp t) + (t - 1) * (Real.exp t / (1 + Real.exp t))
  let φ' : ℝ → ℝ := fun t ↦ (t - 1) * Real.exp t / (1 + Real.exp t) ^ 2
  have hderiv : ∀ t, HasDerivAt φ (φ' t) t := fun t ↦ by
    have h1 := (hasDerivAt_const t (Real.log 2)).fun_sub (hasDerivAt_log_one_add_exp t)
    have h2 := ((hasDerivAt_id t).fun_sub (hasDerivAt_const t (1 : ℝ))).fun_mul
      (hasDerivAt_sigmoid t)
    refine (h1.fun_add h2).congr_deriv ?_
    dsimp only [φ', id]
    have hden : 1 + Real.exp t ≠ 0 := by positivity
    field_simp
    ring
  have hneg : ∀ t < 1, φ' t < 0 := fun t ht ↦ by
    dsimp only [φ']
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr ht) (Real.exp_pos t))
      (by positivity)
  have hpos : ∀ t > 1, 0 < φ' t := fun t ht ↦ by
    dsimp only [φ']
    exact div_pos (mul_pos (sub_pos.mpr ht) (Real.exp_pos t)) (by positivity)
  have hmin := unique_min_of_deriv_sign_change hderiv hneg hpos (θ 0)
  have he0 : bernoulliE0 0 = 1 := by simp [bernoulliE0]
  rw [bernoulli_bilevelReverse_eq, bernoulli_bilevelReverse_eq, he0]
  change φ 1 ≤ φ (θ 0) ∧ (φ (θ 0) = φ 1 → θ = bernoulliE0)
  refine ⟨hmin.1, fun heq ↦ ?_⟩
  rw [bernoulli_eq_smul_e0 θ, hmin.2 heq, one_smul]

private lemma bernoulli_multitask_min (θ : EuclideanSpace ℝ (Fin 1)) :
    let θ_m : EuclideanSpace ℝ (Fin 1) := Real.log (Real.sqrt 2 + 1) • bernoulliE0
    multitaskLoss bernoulliMu bernoulliPSft bernoulliG bernoulliR 1 θ_m ≤
      multitaskLoss bernoulliMu bernoulliPSft bernoulliG bernoulliR 1 θ ∧
    (multitaskLoss bernoulliMu bernoulliPSft bernoulliG bernoulliR 1 θ =
      multitaskLoss bernoulliMu bernoulliPSft bernoulliG bernoulliR 1 θ_m → θ = θ_m) := by
  intro θ_m
  let t₀ : ℝ := Real.log (Real.sqrt 2 + 1)
  let φ : ℝ → ℝ := fun t ↦
    Real.log (1 + Real.exp t) - (1 / 2 : ℝ) * t - Real.exp t / (1 + Real.exp t)
  let φ' : ℝ → ℝ := fun t ↦
    (Real.exp t ^ 2 - 2 * Real.exp t - 1) / (2 * (1 + Real.exp t) ^ 2)
  have hderiv : ∀ t, HasDerivAt φ (φ' t) t := fun t ↦ by
    have h1 := (hasDerivAt_log_one_add_exp t).fun_sub ((hasDerivAt_id t).const_mul (1 / 2 : ℝ))
    have h2 := h1.fun_sub (hasDerivAt_sigmoid t)
    refine h2.congr_deriv ?_
    dsimp only [φ']
    have hden : 1 + Real.exp t ≠ 0 := by positivity
    field_simp
    ring
  have hfac : ∀ t, Real.exp t ^ 2 - 2 * Real.exp t - 1 =
      (Real.exp t - (Real.sqrt 2 + 1)) * (Real.exp t + (Real.sqrt 2 - 1)) := fun t ↦ by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [hsq]
  have hpos_fac : ∀ t, 0 < Real.exp t + (Real.sqrt 2 - 1) := fun t ↦ by
    have hgt : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith [Real.exp_pos t, hgt]
  have hexp_t₀ : Real.exp t₀ = Real.sqrt 2 + 1 :=
    Real.exp_log (by positivity)
  have hneg : ∀ t < t₀, φ' t < 0 := fun t ht ↦ by
    dsimp only [φ']
    rw [hfac t]
    refine div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ?_ (hpos_fac t)) (by positivity)
    rw [sub_neg, ← hexp_t₀]
    exact Real.exp_lt_exp.mpr ht
  have hpos : ∀ t > t₀, 0 < φ' t := fun t ht ↦ by
    dsimp only [φ']
    rw [hfac t]
    refine div_pos (mul_pos ?_ (hpos_fac t)) (by positivity)
    rw [sub_pos, ← hexp_t₀]
    exact Real.exp_lt_exp.mpr ht
  have hmin := unique_min_of_deriv_sign_change hderiv hneg hpos (θ 0)
  have hθm0 : θ_m 0 = t₀ := by
    dsimp only [θ_m]
    simp [t₀, bernoulliE0]
  rw [bernoulli_multitask_eq, bernoulli_multitask_eq, hθm0]
  change φ t₀ ≤ φ (θ 0) ∧ (φ (θ 0) = φ t₀ → θ = θ_m)
  refine ⟨hmin.1, fun heq ↦ ?_⟩
  rw [bernoulli_eq_smul_e0 θ, hmin.2 heq]

/-- **Reverse-KL Counterexample (`prop:role-of-KL`, `main.tex:764,773-787`)**:
using the paper's literal reverse KL `D_KL(π_θ ‖ π_{θ_sft})` in `bilevelLossReverseKL`,
the bilevel minimizer and the multitask minimizer need not coincide. On the 1D Bernoulli
log-linear model with `β = 1`, `θ_sft = 0` minimizes `sftLoss`, `θ_b = e₀` uniquely minimizes
`bilevelLossReverseKL`, `θ_m = log(√2 + 1) • e₀` uniquely minimizes `multitaskLoss`, and
`θ_b ≠ θ_m`. -/
theorem disproof_role_of_KL_reverse :
    ∃ (μ_x : Unit → ℝ) (p_sft : Unit → Bool → ℝ)
      (g : Unit → Bool → EuclideanSpace ℝ (Fin 1)) (r : Unit → Bool → ℝ)
      (β : ℝ) (θ_sft θ_b θ_m : EuclideanSpace ℝ (Fin 1)),
      IsProbDist μ_x ∧
      (∀ x, IsProbDist (p_sft x)) ∧
      0 < β ∧
      (∀ θ, sftLoss μ_x p_sft g θ_sft ≤ sftLoss μ_x p_sft g θ) ∧
      (∀ θ, bilevelLossReverseKL μ_x g θ_sft r β θ_b ≤ bilevelLossReverseKL μ_x g θ_sft r β θ ∧
        (bilevelLossReverseKL μ_x g θ_sft r β θ = bilevelLossReverseKL μ_x g θ_sft r β θ_b →
          θ = θ_b)) ∧
      (∀ θ, multitaskLoss μ_x p_sft g r β θ_m ≤ multitaskLoss μ_x p_sft g r β θ ∧
        (multitaskLoss μ_x p_sft g r β θ = multitaskLoss μ_x p_sft g r β θ_m → θ = θ_m)) ∧
      θ_b ≠ θ_m := by
  refine ⟨bernoulliMu, bernoulliPSft, bernoulliG, bernoulliR, 1, 0, bernoulliE0,
    Real.log (Real.sqrt 2 + 1) • bernoulliE0,
    bernoulliMu_isProbDist, bernoulliPSft_isProbDist, one_pos, bernoulli_sftLoss_min,
    bernoulli_bilevelReverse_min, bernoulli_multitask_min, ?_⟩
  intro hne
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hne
  simp only [PiLp.smul_apply, smul_eq_mul, bernoulliE0, PiLp.single_apply, ite_true, mul_one] at h0
  have hsqrt : Real.sqrt 2 < 3 / 2 := by
    rw [show (3 / 2 : ℝ) = Real.sqrt (9 / 4) by
      rw [Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hexp : Real.sqrt 2 + 1 < Real.exp 1 := by
    linarith [hsqrt, Real.exp_one_gt_d9]
  have hlog : Real.log (Real.sqrt 2 + 1) < 1 := by
    conv_rhs => rw [← Real.log_exp 1]
    exact Real.log_lt_log (by positivity) hexp
  linarith

/-- **Sharp Forward-KL Identity (`prop:role-of-KL` repair, `main.tex:781-785`)**:
replacing reverse KL with forward KL `D_KL(π_{θ_sft} ‖ π_θ)` at an SFT local minimizer `θ_sft`
yields `L_{bilevel, forward, β}(θ) = L_{multitask, β}(θ) - L_sft(θ_sft)` (also correcting the
sign of `L_sft(θ*_sft)` in `eq:last_ineq`). -/
theorem bilevelLossForwardKL_eq_multitaskLoss_sub_sft
    [Fintype X] [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {d : ℕ} {μ_x : X → ℝ} {p_sft : X → Y → ℝ}
    {g : X → Y → EuclideanSpace ℝ (Fin d)} {r : X → Y → ℝ}
    {θ_sft : EuclideanSpace ℝ (Fin d)}
    (hp : ∀ x, IsProbDist (p_sft x))
    (hmin : IsLocalMin (sftLoss μ_x p_sft g) θ_sft) :
    ∀ (β : ℝˣ) (θ : EuclideanSpace ℝ (Fin d)),
      bilevelLossForwardKL μ_x g θ_sft r (β : ℝ) θ =
        multitaskLoss μ_x p_sft g r (β : ℝ) θ - sftLoss μ_x p_sft g θ_sft := by
  intro β θ
  rw [bilevelLossForwardKL_def, expectedKLForward_def, multitaskLoss_def]
  have hlem := lem_sft hp hmin
  have hsft : ∀ z : EuclideanSpace ℝ (Fin d),
      sftLoss μ_x p_sft g z =
        ∑ x : X, μ_x x * logLinearPartition g x z -
          ∑ x : X, μ_x x * ∑ y : Y, p_sft x y * inner ℝ z (g x y) := by
    intro z
    rw [sftLoss_def]
    simp only [mul_sub, Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_mul, (hp _).sum_eq_one, one_mul]
  have hgrad :
      ∑ x : X, μ_x x * inner ℝ (θ - θ_sft) (gradient (logLinearPartition g x) θ_sft) =
        ∑ x : X, μ_x x * ∑ y : Y, p_sft x y * inner ℝ θ (g x y) -
          ∑ x : X, μ_x x * ∑ y : Y, p_sft x y * inner ℝ θ_sft (g x y) := by
    calc
      ∑ x : X, μ_x x * inner ℝ (θ - θ_sft) (gradient (logLinearPartition g x) θ_sft)
        = inner ℝ (θ - θ_sft) (∑ x : X, μ_x x • gradient (logLinearPartition g x) θ_sft) := by
          simp_rw [inner_sum, inner_smul_right]
      _ = inner ℝ (θ - θ_sft) (∑ x : X, μ_x x • ∑ y : Y, p_sft x y • g x y) := by
          rw [hlem]
      _ = ∑ x : X, μ_x x * ∑ y : Y, p_sft x y * (inner ℝ θ (g x y) - inner ℝ θ_sft (g x y)) := by
          simp only [inner_sum, inner_smul_right, inner_sub_left]
      _ = ∑ x : X, μ_x x * ∑ y : Y, p_sft x y * inner ℝ θ (g x y) -
            ∑ x : X, μ_x x * ∑ y : Y, p_sft x y * inner ℝ θ_sft (g x y) := by
          simp only [mul_sub, Finset.sum_sub_distrib]
  have hkl :
      ∑ x : X, μ_x x * (klDiv (logLinearMeasure g x θ_sft) (logLinearMeasure g x θ)).toReal =
        sftLoss μ_x p_sft g θ - sftLoss μ_x p_sft g θ_sft := by
    simp_rw [klDiv_logLinear_eq_bregman_forward, mul_sub, Finset.sum_sub_distrib]
    rw [hgrad, hsft θ, hsft θ_sft]
    ring
  rw [hkl]
  ring

/-- **Forward-KL Bilevel Equivalence (`prop:role-of-KL`, `main.tex:773-787`)**:
with forward KL regularization `D_KL(π_{θ_sft} ‖ π_θ)` around an SFT local minimizer `θ_sft`,
the global minimizers of the bilevel and multitask objectives coincide for every nonzero
`β : ℝˣ`. -/
theorem thm_role_of_KL_forward_repair
    [Fintype X] [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {d : ℕ} {μ_x : X → ℝ} {p_sft : X → Y → ℝ}
    {g : X → Y → EuclideanSpace ℝ (Fin d)} {r : X → Y → ℝ}
    {θ_sft : EuclideanSpace ℝ (Fin d)}
    (hp : ∀ x, IsProbDist (p_sft x))
    (hmin : IsLocalMin (sftLoss μ_x p_sft g) θ_sft)
    (β : ℝˣ) (θStar : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (bilevelLossForwardKL μ_x g θ_sft r (β : ℝ)) Set.univ θStar ↔
      IsMinOn (multitaskLoss μ_x p_sft g r (β : ℝ)) Set.univ θStar := by
  have hid := bilevelLossForwardKL_eq_multitaskLoss_sub_sft (r := r) hp hmin β
  simp only [isMinOn_univ_iff, hid, sub_le_sub_iff_right]

/-- Non-vacuity witness for SFT optimality (`lem:sft`) and forward-KL bilevel equivalence
(`prop:role-of-KL`): the 1D Bernoulli log-linear model simultaneously satisfies `IsProbDist μ_x`,
`∀ x, IsProbDist (p_sft x)`, nonzero `β : ℝˣ`, `IsLocalMin (sftLoss μ_x p_sft g) θ_sft`, and
admits a joint global minimizer `θStar` of `bilevelLossForwardKL` and `multitaskLoss`. -/
theorem nonvacuity_role_of_KL_forward :
    ∃ (μ_x : Unit → ℝ) (p_sft : Unit → Bool → ℝ)
      (g : Unit → Bool → EuclideanSpace ℝ (Fin 1)) (r : Unit → Bool → ℝ)
      (β : ℝˣ) (θ_sft θStar : EuclideanSpace ℝ (Fin 1)),
      IsProbDist μ_x ∧
      (∀ x, IsProbDist (p_sft x)) ∧
      IsLocalMin (sftLoss μ_x p_sft g) θ_sft ∧
      IsMinOn (bilevelLossForwardKL μ_x g θ_sft r (β : ℝ)) Set.univ θStar ∧
      IsMinOn (multitaskLoss μ_x p_sft g r (β : ℝ)) Set.univ θStar := by
  let θ_m : EuclideanSpace ℝ (Fin 1) := Real.log (Real.sqrt 2 + 1) • bernoulliE0
  have hsft : IsLocalMin (sftLoss bernoulliMu bernoulliPSft bernoulliG) 0 :=
    Filter.Eventually.of_forall bernoulli_sftLoss_min
  have hmul :
      IsMinOn (multitaskLoss bernoulliMu bernoulliPSft bernoulliG bernoulliR ((1 : ℝˣ) : ℝ))
        Set.univ θ_m :=
    fun θ _ ↦ (bernoulli_multitask_min θ).1
  have hbi :
      IsMinOn (bilevelLossForwardKL bernoulliMu bernoulliG 0 bernoulliR ((1 : ℝˣ) : ℝ))
        Set.univ θ_m :=
    (thm_role_of_KL_forward_repair bernoulliPSft_isProbDist hsft 1 θ_m).mpr hmul
  exact ⟨bernoulliMu, bernoulliPSft, bernoulliG, bernoulliR, 1, 0, θ_m,
    bernoulliMu_isProbDist, bernoulliPSft_isProbDist, hsft, hbi, hmul⟩

end Theorem4DisproofAndRepair

end Papers.arxiv_2412_19792

end
