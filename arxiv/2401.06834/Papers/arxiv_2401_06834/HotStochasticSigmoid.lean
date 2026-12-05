module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrei Beinarovich, Sergey Stepanov, Alexander Zaslavsky, "Optimization of Discrete Parameters
Using the Adaptive Gradient Method and Directed Evolution", arXiv:2401.06834 (v1, 2024-01-12),
https://arxiv.org/abs/2401.06834. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Probability.Distributions.Gumbel.Basic
public import TauCeti.Probability.Distributions.Logistic.Basic

import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Logistic.Gumbel

/-!
# The Hot Sigmoid and the Stochastic Sigmoid

This module formalizes the deterministic and stochastic relaxations of binary parameters via the
Heaviside step function, the temperature-scaled hot sigmoid, the IEEE-754 round-half-to-even
straight-through estimator, and logistic/Gumbel noise perturbations from `arXiv:2401.06834v1`.

## Main declarations

* `Papers.arxiv_2401_06834.heaviside` : the step function $H(t) = \mathbf{1}_{(0, \infty)}(t)$
  mapping real
  logits to $\{0, 1\}$, together with its vanishing derivative off the origin
  (`Papers.arxiv_2401_06834.hasDerivAt_heaviside_of_ne_zero`), discontinuity and
  non-differentiability at `0`
  (`Papers.arxiv_2401_06834.not_continuousAt_heaviside_zero`,
  `Papers.arxiv_2401_06834.not_differentiableAt_heaviside_zero` ), and vanishing multivariate
  composite
  gradient (`Papers.arxiv_2401_06834.hasGradientAt_comp_heaviside_of_forall_ne_zero`).
* `Papers.arxiv_2401_06834.hotSigmoid` : the temperature-scaled sigmoid $\sigma(t / \tau)$, its
  monotonicity,
  reflection identity, derivative formulas and global maximum $(4\tau)^{-1}$ at $t = 0$
  (`Papers.arxiv_2401_06834.hasDerivAt_hotSigmoid`,
  `Papers.arxiv_2401_06834.deriv_hotSigmoid_eq_exp` ,
  `Papers.arxiv_2401_06834.deriv_hotSigmoid_pos` ,
  `Papers.arxiv_2401_06834.deriv_hotSigmoid_le_inv_four_mul` ), and
  zero-temperature $\tau \to 0^+$ limits
  (`Papers.arxiv_2401_06834.tendsto_hotSigmoid_nhdsGT_zero_of_ne_zero`,
  `Papers.arxiv_2401_06834.tendsto_deriv_hotSigmoid_nhdsGT_zero_of_ne_zero`,
  `Papers.arxiv_2401_06834.tendsto_deriv_hotSigmoid_zero_nhdsGT_zero`).
* `Papers.arxiv_2401_06834.roundHalfToEven` and `Papers.arxiv_2401_06834.straightThroughSigmoid`
  : IEEE-754
  round-half-to-even rounding, the exact identity
  `Papers.arxiv_2401_06834.roundHalfToEven_hotSigmoid_eq_heaviside` matching PyTorch's
  `x_soft.detach().round()` to `H(t)` at every real logit (including the tie at $t = 0$), and the
  straight-through detach surrogate
  `Papers.arxiv_2401_06834.hasGradientAt_comp_straightThroughSigmoid` .
* `Papers.arxiv_2401_06834.logisticPDFReal_zero_neg` ,
  `Papers.arxiv_2401_06834.integral_logisticPDFReal_zero_Iic` ,
  `Papers.arxiv_2401_06834.map_neg_logisticMeasure_zero` : symmetry and cumulative integral of the
  centered
  logistic law $\mathcal{L}(0, s)$.
* `Papers.arxiv_2401_06834.erratum_eq4_unnormalized_logistic_integral` and
  `Papers.arxiv_2401_06834.erratum_eq4_counterexample` : exact cumulative integral $s\,\sigma(t /
  s)$ of the
  unnormalized density written in Equation (4) and concrete witness at $s = 2, t = 0$.
* `Papers.arxiv_2401_06834.hasLaw_heaviside_sub_logisticMeasure`,
  `Papers.arxiv_2401_06834.hasLaw_heaviside_add_logisticMeasure`,
  `Papers.arxiv_2401_06834.hasLaw_heaviside_add_logit_uniformMeasure`, and
  `Papers.arxiv_2401_06834.hasLaw_heaviside_add_sub_gumbelMeasure` : exact
  $\mathrm{Bernoulli}(\sigma(t / s))$
  distribution of the stochastic sigmoid under logistic noise, uniform inverse-CDF logit sampling,
  and independent Gumbel differences.

## Source correspondence

* Section 3.1 (The Hot Sigmoid, Equation (3), Figures `\label{sigmoid}` and `\label{sigmoid-df}`):
  `Papers.arxiv_2401_06834.heaviside` ,
  `Papers.arxiv_2401_06834.hasGradientAt_comp_heaviside_of_forall_ne_zero` ,
  `Papers.arxiv_2401_06834.hotSigmoid`, `Papers.arxiv_2401_06834.hasDerivAt_hotSigmoid`,
  `Papers.arxiv_2401_06834.deriv_hotSigmoid_pos` ,
  `Papers.arxiv_2401_06834.tendsto_hotSigmoid_nhdsGT_zero_of_ne_zero` ,
  `Papers.arxiv_2401_06834.tendsto_deriv_hotSigmoid_nhdsGT_zero_of_ne_zero`.
* Section 3.2 (The Stochastic Sigmoid, Equations (4)–(5)):
  `Papers.arxiv_2401_06834.logisticPDFReal_zero_neg` ,
  `Papers.arxiv_2401_06834.integral_logisticPDFReal_zero_Iic` ,
  `Papers.arxiv_2401_06834.map_neg_logisticMeasure_zero`,
  `Papers.arxiv_2401_06834.hasLaw_heaviside_sub_logisticMeasure`,
  `Papers.arxiv_2401_06834.hasLaw_heaviside_add_logisticMeasure`,
  `Papers.arxiv_2401_06834.probReal_heaviside_sub_eq_one` ,
  `Papers.arxiv_2401_06834.probReal_heaviside_sub_eq_zero` ,
  `Papers.arxiv_2401_06834.integral_heaviside_sub_logisticMeasure`,
  `Papers.arxiv_2401_06834.hasLaw_heaviside_add_sub_gumbelMeasure`.
* Appendix A (`\label{AppC}`, Code Implementation for Hot Sigmoid):
  `Papers.arxiv_2401_06834.roundHalfToEven` ,
  `Papers.arxiv_2401_06834.roundHalfToEven_hotSigmoid_eq_heaviside` ,
  `Papers.arxiv_2401_06834.straightThroughSigmoid` ,
  `Papers.arxiv_2401_06834.straightThroughSigmoid_eq_round_detach` ,
  `Papers.arxiv_2401_06834.hasDerivAt_straightThroughSigmoid`,
  `Papers.arxiv_2401_06834.hasGradientAt_comp_straightThroughSigmoid`,
  `Papers.arxiv_2401_06834.hasLaw_heaviside_add_logit_uniformMeasure`.

## Formalization Notes

* Equation (4) in Section 3.2 writes the centered logistic density with dispersion $s > 0$ as
  $f(t) = e^{-t/s} / (1 + e^{-t/s})^2$ alongside $F(t) = \int_{-\infty}^t f(z)\,dz = \sigma(t/s)$.
  Omitting the scale normalization factor $1/s$ multiplies the integral by $s$: for every $s > 0$
  and $t \in \mathbb{R}$, $\int_{-\infty}^t e^{-z/s} / (1 + e^{-z/s})^2\,dz = s\,\sigma(t/s)$,
  which differs from $\sigma(t/s)$ whenever $s \neq 1$
  (`Papers.arxiv_2401_06834.erratum_eq4_unnormalized_logistic_integral`,
  `Papers.arxiv_2401_06834.erratum_eq4_unnormalized_logistic_integral_ne`,
  `Papers.arxiv_2401_06834.erratum_eq4_counterexample` ). The normalized $\mathcal{L}(0, s)$
  density
  $f(t) = e^{-t/s} / (s\,(1 + e^{-t/s})^2)$ (`TauCeti.Probability.logisticPDFReal 0 s`) satisfies
  $\int_{-\infty}^t f(z)\,dz = \sigma(t/s)$
  (`Papers.arxiv_2401_06834.integral_logisticPDFReal_zero_Iic`),
  and all downstream distribution statements in Equation (5) and Appendix A hold unchanged.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology unitInterval

namespace Papers.arxiv_2401_06834

/-! ### Section 3.1: Heaviside step function and vanishing composite gradient -/

/-- The Heaviside step function `H(t)` on real logits, equal to `1` when `0 < t` and `0` when
`t ≤ 0`. -/
def heaviside (t : ℝ) : ℝ :=
  if 0 < t then 1 else 0

/-- Definitional unfolding of `heaviside`. -/
theorem heaviside_def (t : ℝ) : heaviside t = if 0 < t then 1 else 0 := by
  rfl

@[simp, grind =]
theorem heaviside_of_pos {t : ℝ} (ht : 0 < t) : heaviside t = 1 := by
  rw [heaviside_def, ite_eq_left ht]

@[simp, grind =]
theorem heaviside_of_nonpos {t : ℝ} (ht : t ≤ 0) : heaviside t = 0 := by
  rw [heaviside_def, ite_eq_right (not_lt.mpr ht)]

/-- At zero logit the Heaviside step function evaluates to `0`. -/
@[grind =]
theorem heaviside_zero : heaviside 0 = 0 :=
  heaviside_of_nonpos le_rfl

@[simp, grind =]
theorem heaviside_eq_one_iff {t : ℝ} : heaviside t = 1 ↔ 0 < t := by
  rw [heaviside_def]
  split_ifs with ht
  · exact iff_of_true rfl ht
  · exact iff_of_false zero_ne_one ht

@[simp, grind =]
theorem heaviside_eq_zero_iff {t : ℝ} : heaviside t = 0 ↔ t ≤ 0 := by
  rw [heaviside_def]
  split_ifs with ht
  · exact iff_of_false one_ne_zero (not_le.mpr ht)
  · exact iff_of_true rfl (not_lt.mp ht)

/-- Every value of `heaviside` lies in the binary set `{0, 1}`. -/
theorem heaviside_mem_zero_one (t : ℝ) : heaviside t = 0 ∨ heaviside t = 1 := by
  rcases le_or_gt t 0 with ht | ht
  · exact Or.inl (heaviside_of_nonpos ht)
  · exact Or.inr (heaviside_of_pos ht)

theorem heaviside_nonneg (t : ℝ) : 0 ≤ heaviside t := by
  rcases heaviside_mem_zero_one t with h | h <;> simp [h]

theorem heaviside_le_one (t : ℝ) : heaviside t ≤ 1 := by
  rcases heaviside_mem_zero_one t with h | h <;> simp [h]

/-- `heaviside` coincides with the indicator of `(0, ∞)`. -/
theorem heaviside_eq_indicator : heaviside = (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) := by
  ext t
  simp [heaviside_def, indicator_apply]

/-- The Heaviside step function is Borel measurable. -/
@[fun_prop]
theorem measurable_heaviside : Measurable heaviside := by
  rw [heaviside_eq_indicator]
  exact measurable_const.indicator measurableSet_Ioi

private lemma eventuallyEq_heaviside_const_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    heaviside =ᶠ[𝓝 t] fun _ ↦ heaviside t := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · filter_upwards [isOpen_Iio.mem_nhds hneg] with u hu
    rw [heaviside_of_nonpos (le_of_lt hu), heaviside_of_nonpos (le_of_lt hneg)]
  · filter_upwards [isOpen_Ioi.mem_nhds hpos] with u hu
    rw [heaviside_of_pos hu, heaviside_of_pos hpos]

/-- Away from the jump at `t = 0`, `heaviside` is locally constant and has derivative `0`. -/
theorem hasDerivAt_heaviside_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt heaviside 0 t :=
  (hasDerivAt_const t (heaviside t)).congr_of_eventuallyEq
    (eventuallyEq_heaviside_const_of_ne_zero ht)

/-- Away from `t = 0`, the derivative of `heaviside` vanishes. -/
theorem deriv_heaviside_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    deriv heaviside t = 0 :=
  (hasDerivAt_heaviside_of_ne_zero ht).deriv

/-- The Heaviside step function is discontinuous at `0`. -/
theorem not_continuousAt_heaviside_zero : ¬ ContinuousAt heaviside 0 := by
  intro hc
  have hseq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim₀ : Tendsto (fun n : ℕ ↦ heaviside (((n : ℝ) + 1)⁻¹)) atTop (𝓝 (heaviside 0)) :=
    hc.tendsto.comp hseq
  have hpos : ∀ n : ℕ, heaviside (((n : ℝ) + 1)⁻¹) = 1 := fun n ↦
    heaviside_of_pos (by positivity)
  have hlim₁ : Tendsto (fun n : ℕ ↦ heaviside (((n : ℝ) + 1)⁻¹)) atTop (𝓝 1) := by
    simp [hpos]
  have heq : (1 : ℝ) = heaviside 0 := tendsto_nhds_unique hlim₁ hlim₀
  rw [heaviside_zero] at heq
  exact one_ne_zero heq

/-- The Heaviside step function is not differentiable at `0`. -/
theorem not_differentiableAt_heaviside_zero : ¬ DifferentiableAt ℝ heaviside 0 :=
  fun hd ↦ not_continuousAt_heaviside_zero hd.continuousAt

section VanishingCompositeLocallyConstant

variable {ι : Type*} [Finite ι]

/-- If every coordinate of `t : EuclideanSpace ℝ ι` is nonzero, composing any objective
`L : EuclideanSpace ℝ ι → ℝ` with coordinatewise `heaviside` yields a function that is locally
constant in a neighborhood of `t`. -/
theorem eventuallyEq_comp_heaviside_of_forall_ne_zero (L : EuclideanSpace ℝ ι → ℝ)
    {t : EuclideanSpace ℝ ι} (ht : ∀ i, t.ofLp i ≠ 0) :
    (fun u : EuclideanSpace ℝ ι ↦ L (WithLp.toLp 2 (fun i ↦ heaviside (u.ofLp i)))) =ᶠ[𝓝 t]
      fun _ ↦ L (WithLp.toLp 2 (fun i ↦ heaviside (t.ofLp i))) := by
  have hcoord : ∀ i : ι,
      ∀ᶠ u : EuclideanSpace ℝ ι in 𝓝 t, heaviside (u.ofLp i) = heaviside (t.ofLp i) := by
    intro i
    have hcont : ContinuousAt (fun u : EuclideanSpace ℝ ι ↦ u.ofLp i) t :=
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 fun _ : ι ↦ ℝ)).continuousAt
    exact hcont.eventually (eventuallyEq_heaviside_const_of_ne_zero (ht i))
  filter_upwards [eventually_all.mpr hcoord] with u hu
  congr 1
  ext i
  exact hu i

/-- When every logit coordinate `t.ofLp i` is nonzero, substituting `x_i = heaviside (t_i)` into
any loss `L : EuclideanSpace ℝ ι → ℝ` has zero Fréchet derivative at `t`. -/
theorem hasFDerivAt_comp_heaviside_of_forall_ne_zero (L : EuclideanSpace ℝ ι → ℝ)
    {t : EuclideanSpace ℝ ι} (ht : ∀ i, t.ofLp i ≠ 0) :
    HasFDerivAt
      (fun u : EuclideanSpace ℝ ι ↦ L (WithLp.toLp 2 (fun i ↦ heaviside (u.ofLp i))))
      (0 : EuclideanSpace ℝ ι →L[ℝ] ℝ) t := by
  refine HasFDerivAt.congr_of_eventuallyEq ?_ (eventuallyEq_comp_heaviside_of_forall_ne_zero L ht)
  exact hasFDerivAt_const (𝕜 := ℝ) (L (WithLp.toLp 2 (fun i ↦ heaviside (t.ofLp i)))) t

end VanishingCompositeLocallyConstant

section VanishingCompositeGradient

variable {ι : Type*} [Fintype ι]

/-- When every logit coordinate `t.ofLp i` is nonzero, substituting `x_i = heaviside (t_i)` into
any loss `L : EuclideanSpace ℝ ι → ℝ` yields a vanishing Euclidean gradient at `t`. -/
theorem hasGradientAt_comp_heaviside_of_forall_ne_zero (L : EuclideanSpace ℝ ι → ℝ)
    {t : EuclideanSpace ℝ ι} (ht : ∀ i, t.ofLp i ≠ 0) :
    HasGradientAt
      (fun u : EuclideanSpace ℝ ι ↦ L (WithLp.toLp 2 (fun i ↦ heaviside (u.ofLp i)))) 0 t := by
  rw [hasGradientAt_iff_hasFDerivAt, map_zero]
  exact hasFDerivAt_comp_heaviside_of_forall_ne_zero L ht

/-- When every logit coordinate `t.ofLp i` is nonzero, the gradient of `u ↦ L(H(u))` at `t` is
`0`. -/
theorem gradient_comp_heaviside_of_forall_ne_zero (L : EuclideanSpace ℝ ι → ℝ)
    {t : EuclideanSpace ℝ ι} (ht : ∀ i, t.ofLp i ≠ 0) :
    gradient
      (fun u : EuclideanSpace ℝ ι ↦ L (WithLp.toLp 2 (fun i ↦ heaviside (u.ofLp i)))) t = 0 :=
  (hasGradientAt_comp_heaviside_of_forall_ne_zero L ht).gradient

end VanishingCompositeGradient

/-! ### Section 3.1: The hot sigmoid with temperature `τ` and zero-temperature limits -/

/-- The hot sigmoid with temperature parameter `τ`, defined by `σ(t / τ) = (1 + exp(-t / τ))⁻¹`. -/
def hotSigmoid (τ t : ℝ) : ℝ :=
  Real.sigmoid (t / τ)

/-- Definitional unfolding of `hotSigmoid`. -/
theorem hotSigmoid_def (τ t : ℝ) : hotSigmoid τ t = Real.sigmoid (t / τ) := by
  rfl

@[simp, grind =]
theorem hotSigmoid_one (t : ℝ) : hotSigmoid 1 t = Real.sigmoid t := by
  simp [hotSigmoid]

@[simp, grind =]
theorem hotSigmoid_zero_right (τ : ℝ) : hotSigmoid τ 0 = 2⁻¹ := by
  simp [hotSigmoid]

/-- For every temperature `τ` and logit `t`, `hotSigmoid τ t` is strictly positive. -/
theorem hotSigmoid_pos (τ t : ℝ) : 0 < hotSigmoid τ t :=
  Real.sigmoid_pos (t / τ)

theorem hotSigmoid_nonneg (τ t : ℝ) : 0 ≤ hotSigmoid τ t :=
  Real.sigmoid_nonneg (t / τ)

/-- For every temperature `τ` and logit `t`, `hotSigmoid τ t` is strictly less than `1`. -/
theorem hotSigmoid_lt_one (τ t : ℝ) : hotSigmoid τ t < 1 :=
  Real.sigmoid_lt_one (t / τ)

theorem hotSigmoid_le_one (τ t : ℝ) : hotSigmoid τ t ≤ 1 :=
  Real.sigmoid_le_one (t / τ)

/-- For positive temperature `τ > 0`, `hotSigmoid τ` is strictly increasing in the logit `t`. -/
theorem strictMono_hotSigmoid {τ : ℝ} (hτ : 0 < τ) : StrictMono (hotSigmoid τ) :=
  fun _ _ hab ↦ Real.sigmoid_strictMono (div_lt_div_of_pos_right hab hτ)

/-- Reflection symmetry `σ(-t / τ) = 1 - σ(t / τ)` of the hot sigmoid. -/
theorem hotSigmoid_neg (τ t : ℝ) : hotSigmoid τ (-t) = 1 - hotSigmoid τ t := by
  rw [hotSigmoid, neg_div, Real.sigmoid_neg, ← hotSigmoid]

/-- For positive temperature `τ > 0`, `hotSigmoid τ t` exceeds `1 / 2` if and only if `0 < t`. -/
theorem hotSigmoid_gt_half_iff {τ t : ℝ} (hτ : 0 < τ) :
    2⁻¹ < hotSigmoid τ t ↔ 0 < t := by
  rw [← hotSigmoid_zero_right τ, (strictMono_hotSigmoid hτ).lt_iff_lt]

/-- For positive temperature `τ > 0`, `hotSigmoid τ t` lies below `1 / 2` if and only if `t < 0`. -/
theorem hotSigmoid_lt_half_iff {τ t : ℝ} (hτ : 0 < τ) :
    hotSigmoid τ t < 2⁻¹ ↔ t < 0 := by
  rw [← hotSigmoid_zero_right τ, (strictMono_hotSigmoid hτ).lt_iff_lt]

/-- For positive temperature `τ > 0`, `hotSigmoid τ t` equals `1 / 2` if and only if `t = 0`. -/
theorem hotSigmoid_eq_half_iff {τ t : ℝ} (hτ : 0 < τ) :
    hotSigmoid τ t = 2⁻¹ ↔ t = 0 := by
  rw [← hotSigmoid_zero_right τ, (strictMono_hotSigmoid hτ).injective.eq_iff]

/-- Derivative of `hotSigmoid τ` with respect to the logit `t`:
`d/dt σ(t / τ) = σ(t / τ) * (1 - σ(t / τ)) / τ`. -/
theorem hasDerivAt_hotSigmoid (τ t : ℝ) :
    HasDerivAt (hotSigmoid τ) (hotSigmoid τ t * (1 - hotSigmoid τ t) / τ) t := by
  have h := (Real.hasDerivAt_sigmoid (t / τ)).comp t ((hasDerivAt_id t).div_const τ)
  rw [hotSigmoid, div_eq_mul_one_div]
  exact h

/-- Pointwise derivative formula `deriv (hotSigmoid τ) t = σ(t / τ) * (1 - σ(t / τ)) / τ`. -/
theorem deriv_hotSigmoid (τ t : ℝ) :
    deriv (hotSigmoid τ) t = hotSigmoid τ t * (1 - hotSigmoid τ t) / τ :=
  (hasDerivAt_hotSigmoid τ t).deriv

/-- Exponential form of the hot sigmoid derivative:
`deriv (hotSigmoid τ) t = exp(-t / τ) / (τ * (1 + exp(-t / τ)) ^ 2)`. -/
theorem deriv_hotSigmoid_eq_exp (τ t : ℝ) :
    deriv (hotSigmoid τ) t = Real.exp (-t / τ) / (τ * (1 + Real.exp (-t / τ)) ^ 2) := by
  rw [deriv_hotSigmoid, hotSigmoid_def, Real.sigmoid_mul_one_sub_sigmoid, neg_div, div_div,
    mul_comm _ τ]

/-- For positive temperature `τ > 0`, the derivative of `hotSigmoid τ` is strictly positive at
every real logit `t`. -/
theorem deriv_hotSigmoid_pos {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    0 < deriv (hotSigmoid τ) t := by
  rw [deriv_hotSigmoid]
  have hlt : 0 < 1 - hotSigmoid τ t := sub_pos.mpr (hotSigmoid_lt_one τ t)
  exact div_pos (mul_pos (hotSigmoid_pos τ t) hlt) hτ

/-- The derivative of `hotSigmoid τ` is an even function of the logit `t`. -/
theorem deriv_hotSigmoid_neg (τ t : ℝ) :
    deriv (hotSigmoid τ) (-t) = deriv (hotSigmoid τ) t := by
  rw [deriv_hotSigmoid, deriv_hotSigmoid, hotSigmoid_neg]
  ring

/-- For positive temperature `τ > 0`, `deriv (hotSigmoid τ) t` is bounded above by `(4 * τ)⁻¹`. -/
theorem deriv_hotSigmoid_le_inv_four_mul {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    deriv (hotSigmoid τ) t ≤ (4 * τ)⁻¹ := by
  have hinv : (4 * τ)⁻¹ = (4 : ℝ)⁻¹ / τ := by ring
  rw [deriv_hotSigmoid, hinv]
  refine div_le_div_of_nonneg_right ?_ hτ.le
  nlinarith [sq_nonneg (hotSigmoid τ t - 2⁻¹)]

/-- For positive temperature `τ > 0`, `deriv (hotSigmoid τ) t` attains its global upper bound
`(4 * τ)⁻¹` if and only if `t = 0`. -/
theorem deriv_hotSigmoid_eq_inv_four_mul_iff {τ t : ℝ} (hτ : 0 < τ) :
    deriv (hotSigmoid τ) t = (4 * τ)⁻¹ ↔ t = 0 := by
  have hinv : (4 * τ)⁻¹ = (4 : ℝ)⁻¹ / τ := by ring
  rw [deriv_hotSigmoid, hinv, div_left_inj₀ hτ.ne', ← hotSigmoid_eq_half_iff hτ]
  constructor
  · intro h
    have hsq : (hotSigmoid τ t - 2⁻¹) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h
    rw [h]
    norm_num

/-- Zero-temperature pointwise convergence: for every nonzero logit `t ≠ 0`, `hotSigmoid τ t`
converges to `heaviside t` as `τ → 0⁺`. -/
theorem tendsto_hotSigmoid_nhdsGT_zero_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun τ ↦ hotSigmoid τ t) (𝓝[>] 0) (𝓝 (heaviside t)) := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · rw [heaviside_of_nonpos hneg.le]
    have htop : Tendsto (fun τ : ℝ ↦ (-t) * τ⁻¹) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop (neg_pos.mpr hneg) tendsto_inv_nhdsGT_zero
    have hbot : Tendsto (fun τ : ℝ ↦ t / τ) (𝓝[>] 0) atBot :=
      (tendsto_neg_atTop_atBot.comp htop).congr fun τ ↦ by simp [div_eq_mul_inv]
    exact Real.tendsto_sigmoid_atBot.comp hbot
  · rw [heaviside_of_pos hpos]
    have htop : Tendsto (fun τ : ℝ ↦ t / τ) (𝓝[>] 0) atTop :=
      (Tendsto.const_mul_atTop hpos tendsto_inv_nhdsGT_zero).congr fun τ ↦ by simp [div_eq_mul_inv]
    exact Real.tendsto_sigmoid_atTop.comp htop

private lemma tendsto_deriv_hotSigmoid_nhdsGT_zero_of_pos {t : ℝ} (ht : 0 < t) :
    Tendsto (fun τ ↦ deriv (hotSigmoid τ) t) (𝓝[>] 0) (𝓝 0) := by
  have htop : Tendsto (fun τ : ℝ ↦ t / τ) (𝓝[>] 0) atTop :=
    (Tendsto.const_mul_atTop ht tendsto_inv_nhdsGT_zero).congr fun τ ↦ by simp [div_eq_mul_inv]
  have hexp : Tendsto (fun τ : ℝ ↦ t⁻¹ * ((t / τ) * Real.exp (-(t / τ)))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp htop |>.const_mul t⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (deriv_hotSigmoid_pos hτ t).le
  · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    have hle : Real.sigmoid (t / τ) * (1 - Real.sigmoid (t / τ)) ≤ Real.exp (-(t / τ)) := by
      rw [Real.sigmoid_mul_one_sub_sigmoid]
      refine div_le_self (Real.exp_pos _).le ?_
      nlinarith [Real.exp_pos (-(t / τ))]
    have hrew : deriv (hotSigmoid τ) t =
        t⁻¹ * ((t / τ) * (Real.sigmoid (t / τ) * (1 - Real.sigmoid (t / τ)))) := by
      rw [deriv_hotSigmoid, hotSigmoid_def]
      field_simp [ht.ne', hτ.ne']
    rw [hrew]
    gcongr

/-- Zero-temperature derivative decay away from the origin: for every nonzero logit `t ≠ 0`,
`deriv (hotSigmoid τ) t` tends to `0` as `τ → 0⁺`. -/
theorem tendsto_deriv_hotSigmoid_nhdsGT_zero_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun τ ↦ deriv (hotSigmoid τ) t) (𝓝[>] 0) (𝓝 0) := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · simpa only [deriv_hotSigmoid_neg] using
      tendsto_deriv_hotSigmoid_nhdsGT_zero_of_pos (neg_pos.mpr hneg)
  · exact tendsto_deriv_hotSigmoid_nhdsGT_zero_of_pos hpos

/-- At the threshold `t = 0`, the derivative `deriv (hotSigmoid τ) 0 = (4 * τ)⁻¹` diverges to
`+∞` as `τ → 0⁺`. -/
theorem tendsto_deriv_hotSigmoid_zero_nhdsGT_zero :
    Tendsto (fun τ ↦ deriv (hotSigmoid τ) 0) (𝓝[>] 0) atTop := by
  have hrew : (fun τ : ℝ ↦ deriv (hotSigmoid τ) 0) = fun τ ↦ (4⁻¹ : ℝ) * τ⁻¹ := by
    ext τ
    rw [deriv_hotSigmoid, hotSigmoid_zero_right]
    ring
  rw [hrew]
  exact Tendsto.const_mul_atTop (by positivity) tendsto_inv_nhdsGT_zero

/-! ### Appendix A: IEEE-754 round-half-to-even and straight-through estimator -/

/-- IEEE-754 round-half-to-even rounding of a real number `x` to the nearest integer, breaking
halfway ties `⌊x⌋ + 1 / 2` toward the unique even integer among `⌊x⌋` and `⌊x⌋ + 1`. -/
def roundHalfToEven (x : ℝ) : ℤ :=
  let n := ⌊x⌋
  if x - n < 1 / 2 then n
  else if 1 / 2 < x - n then n + 1
  else if Even n then n else n + 1

/-- Definitional unfolding of `roundHalfToEven`. -/
theorem roundHalfToEven_def (x : ℝ) :
    roundHalfToEven x =
      let n := ⌊x⌋
      if x - n < 1 / 2 then n
      else if 1 / 2 < x - n then n + 1
      else if Even n then n else n + 1 := by
  rfl

@[simp, grind =]
theorem roundHalfToEven_intCast (n : ℤ) : roundHalfToEven (n : ℝ) = n := by
  rw [roundHalfToEven_def]
  simp

/-- Halfway value `1 / 2` rounds to the even integer `0` under IEEE-754 round-half-to-even. -/
@[simp, grind =]
theorem roundHalfToEven_half : roundHalfToEven (2⁻¹ : ℝ) = 0 := by
  have hfl : ⌊(2⁻¹ : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [roundHalfToEven_def]
  simp [hfl]

/-- Halfway value `3 / 2` rounds up to the even integer `2` under IEEE-754 round-half-to-even. -/
theorem roundHalfToEven_three_halves : roundHalfToEven (3 / 2 : ℝ) = 2 := by
  have hfl : ⌊(3 / 2 : ℝ)⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [roundHalfToEven_def]
  simp [hfl]
  norm_num

/-- At every half-integer tie `x - ⌊x⌋ = 1 / 2`, `roundHalfToEven x` is even. -/
theorem even_roundHalfToEven_of_sub_floor_eq_half {x : ℝ} (h : x - ⌊x⌋ = 1 / 2) :
    Even (roundHalfToEven x) := by
  rw [roundHalfToEven_def]
  simp only [h, lt_self_iff_false, ↓reduceIte]
  split_ifs with he
  · exact he
  · exact (Int.not_even_iff_odd.mp he).add_one

/-- Every real number `x` lies within distance `1 / 2` of `roundHalfToEven x`. -/
theorem abs_sub_roundHalfToEven_le_half (x : ℝ) :
    |x - (roundHalfToEven x : ℝ)| ≤ 1 / 2 := by
  have hle : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hlt : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  rw [roundHalfToEven_def]
  dsimp only
  split_ifs with h₁ h₂
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · push_cast
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · push_cast
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- If `x` is strictly closer than `1 / 2` to an integer `m`, then `roundHalfToEven x = m`. -/
theorem roundHalfToEven_eq_of_abs_sub_lt_half {x : ℝ} {m : ℤ} (h : |x - (m : ℝ)| < 1 / 2) :
    roundHalfToEven x = m := by
  have hbound : |((roundHalfToEven x - m : ℤ) : ℝ)| < 1 := by
    calc
      |((roundHalfToEven x - m : ℤ) : ℝ)| =
          |(x - (m : ℝ)) - (x - (roundHalfToEven x : ℝ))| := by push_cast; ring_nf
      _ ≤ |x - (m : ℝ)| + |x - (roundHalfToEven x : ℝ)| := abs_sub _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add_of_lt_of_le h (abs_sub_roundHalfToEven_le_half x)
      _ = 1 := by norm_num
  have hcast : |(roundHalfToEven x - m : ℤ)| < (1 : ℤ) := by
    exact_mod_cast hbound
  have hlt := abs_lt.mp hcast
  omega

/-- Exact equivalence of the PyTorch rounding trick and the Heaviside step function: for every
positive temperature `τ > 0` and every real logit `t` (including the tie `t = 0`, where
`σ(0) = 1 / 2` rounds to the even integer `0 = H(0)`), rounding `hotSigmoid τ t` via
`roundHalfToEven` equals `heaviside t`. -/
theorem roundHalfToEven_hotSigmoid_eq_heaviside {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    (roundHalfToEven (hotSigmoid τ t) : ℝ) = heaviside t := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · have hlt : hotSigmoid τ t < 2⁻¹ := (hotSigmoid_lt_half_iff hτ).mpr hneg
    have hpos_sig : 0 < hotSigmoid τ t := hotSigmoid_pos τ t
    have hr : roundHalfToEven (hotSigmoid τ t) = 0 := by
      refine roundHalfToEven_eq_of_abs_sub_lt_half ?_
      rw [Int.cast_zero, sub_zero, abs_of_pos hpos_sig]
      linarith
    rw [hr, Int.cast_zero, heaviside_of_nonpos hneg.le]
  · rw [hotSigmoid_zero_right, roundHalfToEven_half, Int.cast_zero, heaviside_zero]
  · have hgt : 2⁻¹ < hotSigmoid τ t := (hotSigmoid_gt_half_iff hτ).mpr hpos
    have hlt_one : hotSigmoid τ t < 1 := hotSigmoid_lt_one τ t
    have hr : roundHalfToEven (hotSigmoid τ t) = 1 := by
      refine roundHalfToEven_eq_of_abs_sub_lt_half ?_
      rw [Int.cast_one, abs_lt]
      exact ⟨by linarith, by linarith⟩
    rw [hr, Int.cast_one, heaviside_of_pos hpos]

/-- Straight-through estimator surrogate `H(t₀) + (σ(t / τ) - σ(t₀ / τ))` corresponding to the
PyTorch expression `x_hard + (x_soft - x_soft.detach())` anchored at detached logit `t₀`. -/
def straightThroughSigmoid (τ t₀ t : ℝ) : ℝ :=
  heaviside t₀ + (hotSigmoid τ t - hotSigmoid τ t₀)

/-- Definitional unfolding of `straightThroughSigmoid`. -/
theorem straightThroughSigmoid_def (τ t₀ t : ℝ) :
    straightThroughSigmoid τ t₀ t = heaviside t₀ + (hotSigmoid τ t - hotSigmoid τ t₀) := by
  rfl

/-- For `τ > 0`, `straightThroughSigmoid τ t₀ t` coincides identically with the rounded detach
expression `roundHalfToEven(σ(t₀ / τ)) + (σ(t / τ) - σ(t₀ / τ))`. -/
theorem straightThroughSigmoid_eq_round_detach {τ : ℝ} (hτ : 0 < τ) (t₀ t : ℝ) :
    straightThroughSigmoid τ t₀ t =
      (roundHalfToEven (hotSigmoid τ t₀) : ℝ) + (hotSigmoid τ t - hotSigmoid τ t₀) := by
  rw [straightThroughSigmoid_def, roundHalfToEven_hotSigmoid_eq_heaviside hτ]

/-- Forward-pass identity: when evaluated at `t = t₀`, the detached difference cancels and
`straightThroughSigmoid τ t₀ t₀` evaluates to the discrete step `heaviside t₀`. -/
@[simp, grind =]
theorem straightThroughSigmoid_self (τ t₀ : ℝ) :
    straightThroughSigmoid τ t₀ t₀ = heaviside t₀ := by
  simp [straightThroughSigmoid]

/-- Backward-pass identity: differentiating `straightThroughSigmoid τ t₀` with respect to the
active variable `t` at `t₀` yields the smooth hot-sigmoid derivative `deriv (hotSigmoid τ) t₀`. -/
theorem hasDerivAt_straightThroughSigmoid (τ t₀ : ℝ) :
    HasDerivAt (straightThroughSigmoid τ t₀) (deriv (hotSigmoid τ) t₀) t₀ := by
  rw [deriv_hotSigmoid]
  exact ((hasDerivAt_hotSigmoid τ t₀).sub_const (hotSigmoid τ t₀)).const_add (heaviside t₀)

@[simp, grind =]
theorem deriv_straightThroughSigmoid_self (τ t₀ : ℝ) :
    deriv (straightThroughSigmoid τ t₀) t₀ = deriv (hotSigmoid τ) t₀ :=
  (hasDerivAt_straightThroughSigmoid τ t₀).deriv

section StraightThroughMultivariate

variable {ι : Type*} [Fintype ι]

/-- Multivariate straight-through chain rule on `EuclideanSpace ℝ ι`: if `L` has Euclidean
gradient `g` at the discrete forward point `x = H(t₀)`, then composing `L` with coordinatewise
`straightThroughSigmoid τ (t₀.ofLp i)` has gradient `i ↦ g_i * deriv (hotSigmoid τ) (t₀_i)` at
`t₀`. -/
theorem hasGradientAt_comp_straightThroughSigmoid {L : EuclideanSpace ℝ ι → ℝ}
    {g t₀ : EuclideanSpace ℝ ι} (τ : ℝ)
    (hL : HasGradientAt L g (WithLp.toLp 2 (fun i ↦ heaviside (t₀.ofLp i)))) :
    HasGradientAt
      (fun t : EuclideanSpace ℝ ι ↦
        L (WithLp.toLp 2 (fun i ↦ straightThroughSigmoid τ (t₀.ofLp i) (t.ofLp i))))
      (WithLp.toLp 2 (fun i ↦ g.ofLp i * deriv (hotSigmoid τ) (t₀.ofLp i)))
      t₀ := by
  let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) := PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℝ
  have hcoord : ∀ i : ι,
      HasFDerivAt (fun t : EuclideanSpace ℝ ι ↦ straightThroughSigmoid τ (t₀.ofLp i) (t.ofLp i))
        (deriv (hotSigmoid τ) (t₀.ofLp i) •
          ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)) t₀ := by
    intro i
    have hproj : HasFDerivAt (fun t : EuclideanSpace ℝ ι ↦ t.ofLp i)
        ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap) t₀ :=
      ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap).hasFDerivAt
    exact HasDerivAt.comp_hasFDerivAt (f := fun t : EuclideanSpace ℝ ι ↦ t.ofLp i) t₀
      (hasDerivAt_straightThroughSigmoid τ (t₀.ofLp i)) hproj
  have hpi : HasFDerivAt
      (fun (t : EuclideanSpace ℝ ι) (i : ι) ↦ straightThroughSigmoid τ (t₀.ofLp i) (t.ofLp i))
      (ContinuousLinearMap.pi fun i ↦
        deriv (hotSigmoid τ) (t₀.ofLp i) •
          ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)) t₀ :=
    hasFDerivAt_pi.mpr hcoord
  have hΦ : HasFDerivAt
      (fun t : EuclideanSpace ℝ ι ↦
        WithLp.toLp 2 (fun i ↦ straightThroughSigmoid τ (t₀.ofLp i) (t.ofLp i)))
      (e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun i ↦
        deriv (hotSigmoid τ) (t₀.ofLp i) •
          ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap))) t₀ :=
    e.symm.toContinuousLinearMap.hasFDerivAt.comp t₀ hpi
  have hpt : WithLp.toLp 2 (fun i ↦ straightThroughSigmoid τ (t₀.ofLp i) (t₀.ofLp i)) =
      WithLp.toLp 2 (fun i ↦ heaviside (t₀.ofLp i)) := by
    ext i
    simp
  have hL' : HasFDerivAt L (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) g)
      (WithLp.toLp 2 (fun i ↦ straightThroughSigmoid τ (t₀.ofLp i) (t₀.ofLp i))) := by
    rwa [hpt]
  have hcomp : HasFDerivAt
      (fun t : EuclideanSpace ℝ ι ↦
        L (WithLp.toLp 2 (fun i ↦ straightThroughSigmoid τ (t₀.ofLp i) (t.ofLp i))))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) g).comp
        (e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun i ↦
          deriv (hotSigmoid τ) (t₀.ofLp i) •
            ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)))) t₀ :=
    hL'.comp t₀ hΦ
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext u
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, e,
    PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply,
    smul_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Gradient formula for a differentiable objective `L` composed with coordinatewise
`straightThroughSigmoid`. -/
theorem gradient_comp_straightThroughSigmoid {L : EuclideanSpace ℝ ι → ℝ}
    {t₀ : EuclideanSpace ℝ ι} (τ : ℝ)
    (hL : DifferentiableAt ℝ L (WithLp.toLp 2 (fun i ↦ heaviside (t₀.ofLp i)))) :
    gradient
      (fun t : EuclideanSpace ℝ ι ↦
        L (WithLp.toLp 2 (fun i ↦ straightThroughSigmoid τ (t₀.ofLp i) (t.ofLp i)))) t₀ =
      WithLp.toLp 2 (fun i ↦
        (gradient L (WithLp.toLp 2 (fun i ↦ heaviside (t₀.ofLp i)))).ofLp i *
          deriv (hotSigmoid τ) (t₀.ofLp i)) :=
  (hasGradientAt_comp_straightThroughSigmoid τ hL.hasGradientAt).gradient

end StraightThroughMultivariate

/-! ### Section 3.2 & Appendix A: The stochastic sigmoid, logistic law, and Gumbel difference -/

/-- The centered logistic density `TauCeti.Probability.logisticPDFReal 0 s` is symmetric around
`0`. -/
theorem logisticPDFReal_zero_neg (s t : ℝ) :
    TauCeti.Probability.logisticPDFReal 0 s (-t) =
      TauCeti.Probability.logisticPDFReal 0 s t := by
  rcases le_or_gt s 0 with hs | hs
  · rw [TauCeti.Probability.logisticPDFReal_of_nonpos hs,
      TauCeti.Probability.logisticPDFReal_of_nonpos hs]
  · rw [TauCeti.Probability.logisticPDFReal_eq_sigmoid hs,
      TauCeti.Probability.logisticPDFReal_eq_sigmoid hs, sub_zero, sub_zero, neg_div,
      Real.sigmoid_neg]
    ring

/-- For positive dispersion `s > 0`, integrating the normalized centered logistic density
`TauCeti.Probability.logisticPDFReal 0 s` over `(-∞, t]` yields `Real.sigmoid (t / s)`. -/
theorem integral_logisticPDFReal_zero_Iic {s : ℝ} (hs : 0 < s) (t : ℝ) :
    ∫ z in Iic t, TauCeti.Probability.logisticPDFReal 0 s z = Real.sigmoid (t / s) := by
  simpa only [sub_zero] using TauCeti.Probability.integral_logisticPDFReal_Iic hs 0 t

/-- The centered logistic measure `TauCeti.Probability.logisticMeasure 0 s` is invariant under
negation. -/
theorem map_neg_logisticMeasure_zero (s : ℝ) :
    (TauCeti.Probability.logisticMeasure 0 s).map Neg.neg =
      TauCeti.Probability.logisticMeasure 0 s := by
  have hneg : (Neg.neg : ℝ → ℝ) = fun x ↦ 0 + (-1 : ℝ) * x := by
    ext x
    ring
  rw [hneg, TauCeti.Probability.map_affine_logisticMeasure 0 s (by norm_num)]
  simp

/-- Integrating the unnormalized kernel `z ↦ exp(-z / s) / (1 + exp(-z / s)) ^ 2` over `(-∞, t]`
yields `s * Real.sigmoid (t / s)` for every `s > 0` and `t : ℝ`. -/
theorem erratum_eq4_unnormalized_logistic_integral {s : ℝ} (hs : 0 < s) (t : ℝ) :
    (∫ z in Iic t, Real.exp (-z / s) / (1 + Real.exp (-z / s)) ^ 2) =
      s * Real.sigmoid (t / s) := by
  have hfun : (fun z : ℝ ↦ Real.exp (-z / s) / (1 + Real.exp (-z / s)) ^ 2) =
      fun z ↦ s * TauCeti.Probability.logisticPDFReal 0 s z := by
    ext z
    rw [TauCeti.Probability.logisticPDFReal_of_pos hs, sub_zero, neg_div]
    field_simp [hs.ne']
  rw [hfun, integral_const_mul, integral_logisticPDFReal_zero_Iic hs]

/-- Whenever `s > 0` and `s ≠ 1`, the cumulative integral of the unnormalized kernel
`z ↦ exp(-z / s) / (1 + exp(-z / s)) ^ 2` over `(-∞, t]` is strictly unequal to
`Real.sigmoid (t / s)` at every `t : ℝ`. -/
theorem erratum_eq4_unnormalized_logistic_integral_ne {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1)
    (t : ℝ) :
    (∫ z in Iic t, Real.exp (-z / s) / (1 + Real.exp (-z / s)) ^ 2) ≠
      Real.sigmoid (t / s) := by
  rw [erratum_eq4_unnormalized_logistic_integral hs]
  intro heq
  have hpos : Real.sigmoid (t / s) ≠ 0 := (Real.sigmoid_pos (t / s)).ne'
  apply hs1
  exact mul_right_cancel₀ hpos (heq.trans (one_mul _).symm)

/-- Concrete witness at `s = 2` and `t = 0`: the cumulative integral of the unnormalized kernel
`exp(-z / 2) / (1 + exp(-z / 2)) ^ 2` over `(-∞, 0]` equals `1`, whereas `Real.sigmoid (0 / 2)`
equals `1 / 2`. -/
theorem erratum_eq4_counterexample :
    (∫ z in Iic (0 : ℝ), Real.exp (-z / 2) / (1 + Real.exp (-z / 2)) ^ 2) = 1 ∧
      Real.sigmoid ((0 : ℝ) / 2) = 2⁻¹ ∧
      (∫ z in Iic (0 : ℝ), Real.exp (-z / 2) / (1 + Real.exp (-z / 2)) ^ 2) ≠
        Real.sigmoid ((0 : ℝ) / 2) := by
  have hint : (∫ z in Iic (0 : ℝ), Real.exp (-z / 2) / (1 + Real.exp (-z / 2)) ^ 2) = 1 := by
    rw [erratum_eq4_unnormalized_logistic_integral (by norm_num : (0 : ℝ) < 2), zero_div,
      Real.sigmoid_zero]
    norm_num
  have hsig : Real.sigmoid ((0 : ℝ) / 2) = 2⁻¹ := by
    rw [zero_div, Real.sigmoid_zero]
  refine ⟨hint, hsig, ?_⟩
  rw [hint, hsig]
  norm_num

/-- Pushing `TauCeti.Probability.logisticMeasure 0 s` (`s > 0`) forward under
`z ↦ heaviside (t + z)` gives `Ber(1, 0, unitInterval.sigmoid (t / s))`. -/
theorem map_heaviside_add_logisticMeasure {s : ℝ} (hs : 0 < s) (t : ℝ) :
    (TauCeti.Probability.logisticMeasure 0 s).map (fun z ↦ heaviside (t + z)) =
      bernoulliMeasure (1 : ℝ) 0 (unitInterval.sigmoid (t / s)) := by
  let hprob : IsProbabilityMeasure (TauCeti.Probability.logisticMeasure 0 s) :=
    TauCeti.Probability.isProbabilityMeasure_logisticMeasure hs 0
  have hind : (fun z : ℝ ↦ heaviside (t + z)) = (Ioi (-t)).indicator (1 : ℝ → ℝ) := by
    ext z
    simp only [heaviside_def, indicator_apply, mem_Ioi, Pi.one_apply]
    congr 1
    exact propext ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hlaw := hasLaw_indicator_one_bernoulliMeasure
    (P := TauCeti.Probability.logisticMeasure 0 s) (M := ℝ)
    (measurableSet_Ioi (a := -t)).nullMeasurableSet
  have hmass : (TauCeti.Probability.logisticMeasure 0 s).real (Ioi (-t)) =
      Real.sigmoid (t / s) := by
    rw [TauCeti.Probability.logisticMeasure 0 s |>.measureReal_Ioi_eq_one_sub_cdf (-t),
      TauCeti.Probability.cdf_logisticMeasure_eq hs, sub_zero, neg_div, Real.sigmoid_neg,
      sub_sub_cancel]
  have hp : (⟨(TauCeti.Probability.logisticMeasure 0 s).real (Ioi (-t)), by simp⟩ : I) =
      unitInterval.sigmoid (t / s) := by
    ext
    exact hmass
  rw [hind, hlaw.map_eq, hp]

/-- Pushing `TauCeti.Probability.logisticMeasure 0 s` (`s > 0`) forward under
`z ↦ heaviside (t - z)` gives `Ber(1, 0, unitInterval.sigmoid (t / s))`. -/
theorem map_heaviside_sub_logisticMeasure {s : ℝ} (hs : 0 < s) (t : ℝ) :
    (TauCeti.Probability.logisticMeasure 0 s).map (fun z ↦ heaviside (t - z)) =
      bernoulliMeasure (1 : ℝ) 0 (unitInterval.sigmoid (t / s)) := by
  have hcomp : (fun z : ℝ ↦ heaviside (t - z)) = (fun z : ℝ ↦ heaviside (t + z)) ∘ Neg.neg := by
    ext z
    simp [sub_eq_add_neg]
  rw [hcomp, ← Measure.map_map (by fun_prop) measurable_neg, map_neg_logisticMeasure_zero,
    map_heaviside_add_logisticMeasure hs]

section StochasticSigmoid

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- If `ε` has law `TauCeti.Probability.logisticMeasure 0 s` with `s > 0`, then the additive
stochastic sigmoid `ω ↦ heaviside (t + ε ω)` has Bernoulli law
`Ber(1, 0, unitInterval.sigmoid (t / s))`. -/
theorem hasLaw_heaviside_add_logisticMeasure {ε : Ω → ℝ} {s : ℝ} (hs : 0 < s) (t : ℝ)
    (hε : HasLaw ε (TauCeti.Probability.logisticMeasure 0 s) P) :
    HasLaw (fun ω ↦ heaviside (t + ε ω))
      (bernoulliMeasure (1 : ℝ) 0 (unitInterval.sigmoid (t / s))) P := by
  have hstep : HasLaw (fun z : ℝ ↦ heaviside (t + z))
      (bernoulliMeasure (1 : ℝ) 0 (unitInterval.sigmoid (t / s)))
      (TauCeti.Probability.logisticMeasure 0 s) :=
    ⟨(measurable_heaviside.comp (measurable_const.add measurable_id)).aemeasurable,
      map_heaviside_add_logisticMeasure hs t⟩
  exact hstep.comp hε

/-- Stochastic sigmoid Bernoulli theorem: if `ε` has law `TauCeti.Probability.logisticMeasure 0 s`
with `s > 0`, then `ω ↦ heaviside (t - ε ω)` has Bernoulli law
`Ber(1, 0, unitInterval.sigmoid (t / s))`. -/
theorem hasLaw_heaviside_sub_logisticMeasure {ε : Ω → ℝ} {s : ℝ} (hs : 0 < s) (t : ℝ)
    (hε : HasLaw ε (TauCeti.Probability.logisticMeasure 0 s) P) :
    HasLaw (fun ω ↦ heaviside (t - ε ω))
      (bernoulliMeasure (1 : ℝ) 0 (unitInterval.sigmoid (t / s))) P := by
  have hstep : HasLaw (fun z : ℝ ↦ heaviside (t - z))
      (bernoulliMeasure (1 : ℝ) 0 (unitInterval.sigmoid (t / s)))
      (TauCeti.Probability.logisticMeasure 0 s) :=
    ⟨(measurable_heaviside.comp (measurable_const.sub measurable_id)).aemeasurable,
      map_heaviside_sub_logisticMeasure hs t⟩
  exact hstep.comp hε

/-- For `ε ~ L(0, s)` with `s > 0`, the probability that `heaviside (t - ε ω) = 1` equals
`Real.sigmoid (t / s)`. -/
theorem probReal_heaviside_sub_eq_one {ε : Ω → ℝ} {s : ℝ} (hs : 0 < s) (t : ℝ)
    (hε : HasLaw ε (TauCeti.Probability.logisticMeasure 0 s) P) :
    P.real {ω | heaviside (t - ε ω) = 1} = Real.sigmoid (t / s) := by
  have hlaw := hasLaw_heaviside_sub_logisticMeasure hs t hε
  have hpre : {ω | heaviside (t - ε ω) = 1} = (fun ω ↦ heaviside (t - ε ω)) ⁻¹' {(1 : ℝ)} := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable
    (measurableSet_singleton (1 : ℝ)), hlaw.map_eq, ← measureReal_def,
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton 1) rfl
      (by simp : (0 : ℝ) ∉ {(1 : ℝ)})]
  rfl

/-- For `ε ~ L(0, s)` with `s > 0`, the probability that `heaviside (t - ε ω) = 0` equals
`1 - Real.sigmoid (t / s)`. -/
theorem probReal_heaviside_sub_eq_zero {ε : Ω → ℝ} {s : ℝ} (hs : 0 < s) (t : ℝ)
    (hε : HasLaw ε (TauCeti.Probability.logisticMeasure 0 s) P) :
    P.real {ω | heaviside (t - ε ω) = 0} = 1 - Real.sigmoid (t / s) := by
  have hlaw := hasLaw_heaviside_sub_logisticMeasure hs t hε
  have hpre : {ω | heaviside (t - ε ω) = 0} = (fun ω ↦ heaviside (t - ε ω)) ⁻¹' {(0 : ℝ)} := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable
    (measurableSet_singleton (0 : ℝ)), hlaw.map_eq, ← measureReal_def,
    bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton 0)
      (by simp : (1 : ℝ) ∉ {(0 : ℝ)}) rfl]
  rfl

/-- Expectation of the stochastic sigmoid: for `ε ~ L(0, s)` with `s > 0`,
`𝔼[heaviside (t - ε)] = Real.sigmoid (t / s)`. -/
theorem integral_heaviside_sub_logisticMeasure {ε : Ω → ℝ} {s : ℝ} (hs : 0 < s) (t : ℝ)
    (hε : HasLaw ε (TauCeti.Probability.logisticMeasure 0 s) P) :
    ∫ ω, heaviside (t - ε ω) ∂P = Real.sigmoid (t / s) :=
  TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
    (hasLaw_heaviside_sub_logisticMeasure hs t hε)

/-- Inverse-CDF uniform sampling identity from the code implementation: if `U` has standard
uniform law `TauCeti.Probability.uniformMeasure 0 1` and `s > 0`, then
`ω ↦ heaviside (t + s * log (U ω / (1 - U ω)))` has Bernoulli law
`Ber(1, 0, unitInterval.sigmoid (t / s))`. -/
theorem hasLaw_heaviside_add_logit_uniformMeasure {U : Ω → ℝ} {s : ℝ} (hs : 0 < s) (t : ℝ)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ heaviside (t + s * Real.log (U ω / (1 - U ω))))
      (bernoulliMeasure (1 : ℝ) 0 (unitInterval.sigmoid (t / s))) P := by
  have hlog : HasLaw (fun ω ↦ s * Real.log (U ω / (1 - U ω)))
      (TauCeti.Probability.logisticMeasure 0 s) P := by
    simpa only [zero_add] using
      TauCeti.Probability.hasLaw_logisticMeasure_of_hasLaw_uniformMeasure hs 0 hU
  exact hasLaw_heaviside_add_logisticMeasure hs t hlog

/-- Binary Gumbel-Max / Concrete equivalence: if `G₁` and `G₀` are independent random variables
with common law `TauCeti.Probability.gumbelMeasure 0 s` (`s > 0`), then
`ω ↦ heaviside (t + (G₁ ω - G₀ ω))` has Bernoulli law
`Ber(1, 0, unitInterval.sigmoid (t / s))`. -/
theorem hasLaw_heaviside_add_sub_gumbelMeasure {G₁ G₀ : Ω → ℝ} {s : ℝ} (hs : 0 < s) (t : ℝ)
    (hG : IndepFun G₁ G₀ P)
    (hG₁ : HasLaw G₁ (TauCeti.Probability.gumbelMeasure 0 s) P)
    (hG₀ : HasLaw G₀ (TauCeti.Probability.gumbelMeasure 0 s) P) :
    HasLaw (fun ω ↦ heaviside (t + (G₁ ω - G₀ ω)))
      (bernoulliMeasure (1 : ℝ) 0 (unitInterval.sigmoid (t / s))) P := by
  have hdiff : HasLaw (fun ω ↦ G₁ ω - G₀ ω) (TauCeti.Probability.logisticMeasure 0 s) P := by
    simpa only [sub_self] using hG.hasLaw_sub_gumbelMeasure hs hG₁ hG₀
  exact hasLaw_heaviside_add_logisticMeasure hs t hdiff

end StochasticSigmoid

end Papers.arxiv_2401_06834
