module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wang, Mirko Pasquini, Kévin Colin,
   Håkan Hjalmarsson, "Regret Minimization in Scalar, Static, Non-linear Optimization Problems",
   arXiv:2403.15344 (v2), https://arxiv.org/abs/2403.15344. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_15344/README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2403_15344.OptimalExploration
public import Papers.arxiv_2403_15344.RegretAndFisher

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Quadratic Cost and Measurement Example, Fourth-Moment Expansions, and Witnesses

Formalizes Example 1 and Section V of Wang, Pasquini, Colin, and Hjalmarsson
(`arXiv:2403.15344v2`), together with concrete witnesses for the formalization notes:

1. **Quadratic cost and measurement model (Example 1)**:
   `quadCost`, `quadOptimalInput`, and `quadOutput`, proving global optimality of
   `U(θ) = -(θ + 1)` (`quadOptimalInput_isOptimalInputMap`), stationarity `J_u = 0`
   (`deriv_quadCost_at_opt`), curvature `H_u = 2` (`second_deriv_quadCost`), and sensitivity
   `J_θ = -1` (`deriv_quadOptimalInput`).
2. **Fourth-moment expansions (Example 1, eq. (10), Section V)**: `quadIncrementalInfo`,
   `quadGaussianInfoFunc`, `quadBinaryInfoFunc`, and exact expectation identities for
   independent zero-mean fourth-moment processes
   (`integral_fourth_moment_gaussian_expansion`, `integral_fourth_moment_binary_expansion`),
   together with concrete Gaussian realizations via
   `TauCeti.Probability.Distributions.Gaussian.Moments`.
3. **Assumption 2 and Theorem 1 instantiations (Section III-B, Section IV, Section V)**:
   `quadIncrementalInfo_satisfiesAssumptions`, `quadGaussianInfoFunc_properties`,
   `quadBinaryInfoFunc_properties`, Theorem 1 instantiations for Gaussian and binary exploration,
   a `T = 50` benchmark immediate-exploration witness (`\theta_0 = -0.5`, `i_0 = 1`), and
   concrete lazy-exploration witnesses (`u_0^* = 0`).
4. **Formalization notes counterexamples**: `erratum_eq14_strict_ineq_counterexample` (weak vs.
   strict inequality in the unnumbered display after Assumption 2, line 397) and
   `erratum_eq22_strict_ineq_counterexample` (weak vs. strict KKT multiplier inequality in the
   unnumbered Appendix B display, line 809, when `i'(x_1^*) = 0`).

## Main declarations

- `Papers.arxiv_2403_15344.quadCost`, `quadOptimalInput`, `quadOutput`,
  `quadOptimalInput_isOptimalInputMap`, `deriv_quadCost_at_opt`, `second_deriv_quadCost`,
  `deriv_quadOptimalInput`.
- `Papers.arxiv_2403_15344.quadIncrementalInfo`, `quadGaussianInfoFunc`,
  `quadBinaryInfoFunc`, `integral_fourth_moment_gaussian_expansion`,
  `integral_fourth_moment_gaussianReal`, `integral_fourth_moment_binary_expansion`.
- `Papers.arxiv_2403_15344.quadIncrementalInfo_satisfiesAssumptions`,
  `quadGaussianInfoFunc_properties`, `quadBinaryInfoFunc_properties`,
  `quadGaussian_optimal_excitation_lazy_or_immediate`,
  `quadBinary_optimal_excitation_lazy_or_immediate`,
  `quadGaussian_optimal_excitation_immediate_of_sum_gt_one`,
  `quadBinary_optimal_excitation_immediate_of_sum_gt_one`,
  `benchmark_T50_immediate_witness`, `quad_lazy_witness`.
- `Papers.arxiv_2403_15344.erratum_eq14_strict_ineq_counterexample`,
  `erratum_eq22_strict_ineq_counterexample`.

## Source correspondence

Anchored to `main_cdc_latex.tex` (`arXiv:2403.15344v2`):

- Example 1 (lines 250–260): `quadCost`, `quadOptimalInput`,
  `quadOutput`, `quadOptimalInput_isOptimalInputMap`, `deriv_quadCost_at_opt`,
  `second_deriv_quadCost`, `deriv_quadOptimalInput`.
- Example 1 fourth-moment expansion, eq. (10) (lines 294–341):
  `quadIncrementalInfo`, `integral_fourth_moment_gaussian_expansion`,
  `integral_fourth_moment_gaussianReal`.
- Assumption 2 (`\label{as1}`, lines 391–398): `quadIncrementalInfo_satisfiesAssumptions`,
  `erratum_eq14_strict_ineq_counterexample`.
- Theorem 1 and Section V (lines 445–465, 498–534, 809): `quadGaussianInfoFunc`,
  `quadBinaryInfoFunc`, `integral_fourth_moment_binary_expansion`,
  `quadGaussianInfoFunc_properties`, `quadBinaryInfoFunc_properties`,
  `quadGaussian_optimal_excitation_lazy_or_immediate`,
  `quadBinary_optimal_excitation_lazy_or_immediate`,
  `quadGaussian_optimal_excitation_immediate_of_sum_gt_one`,
  `quadBinary_optimal_excitation_immediate_of_sum_gt_one`,
  `benchmark_T50_immediate_witness`, `quad_lazy_witness`,
  `erratum_eq22_strict_ineq_counterexample`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators NNReal

namespace Papers.arxiv_2403_15344

/-! ### 1. Quadratic Cost and Measurement Model (`\label{example}`, `\eqref{eq:eg}`) -/

/-- Quadratic stage cost `\Phi(u, \theta_0) = u^2 + 2(\theta_0 + 1)u` (`\eqref{eq:eg}`). -/
def quadCost (u θ₀ : ℝ) : ℝ :=
  u ^ 2 + 2 * (θ₀ + 1) * u

/-- Definitional unfolding of `quadCost`. -/
theorem quadCost_def (u θ₀ : ℝ) : quadCost u θ₀ = u ^ 2 + 2 * (θ₀ + 1) * u :=
  rfl

@[simp, grind =] theorem quadCost_apply (u θ₀ : ℝ) :
    quadCost u θ₀ = u ^ 2 + 2 * (θ₀ + 1) * u :=
  rfl

/-- Certainty-equivalence optimal policy `U(\theta) = -(\theta + 1)` for `quadCost`
(`\label{example}`, line 259). -/
def quadOptimalInput (θ : ℝ) : ℝ :=
  -(θ + 1)

/-- Definitional unfolding of `quadOptimalInput`. -/
theorem quadOptimalInput_def (θ : ℝ) : quadOptimalInput θ = -(θ + 1) :=
  rfl

@[simp, grind =] theorem quadOptimalInput_apply (θ : ℝ) : quadOptimalInput θ = -(θ + 1) :=
  rfl

/-- Nonlinear noise-free output map `h(u, \theta_0) = \theta_0 u^2` (`\eqref{eq:eg}`). -/
def quadOutput (u θ₀ : ℝ) : ℝ :=
  θ₀ * u ^ 2

/-- Definitional unfolding of `quadOutput`. -/
theorem quadOutput_def (u θ₀ : ℝ) : quadOutput u θ₀ = θ₀ * u ^ 2 :=
  rfl

@[simp, grind =] theorem quadOutput_apply (u θ₀ : ℝ) : quadOutput u θ₀ = θ₀ * u ^ 2 :=
  rfl

/-- `U(\theta) = -(\theta + 1)` globally minimizes `u \mapsto \Phi(u, \theta)` for every
`\theta \in \mathbb{R}` (`\label{example}`, line 259). -/
theorem quadOptimalInput_isOptimalInputMap : IsOptimalInputMap quadCost quadOptimalInput := by
  rw [isOptimalInputMap_iff]
  intro θ u _
  simp only [quadCost_apply, quadOptimalInput_apply]
  change (-(θ + 1)) ^ 2 + 2 * (θ + 1) * -(θ + 1) ≤ u ^ 2 + 2 * (θ + 1) * u
  have hsq : 0 ≤ (u + (θ + 1)) ^ 2 := sq_nonneg _
  have h1 : (-(θ + 1)) ^ 2 + 2 * (θ + 1) * -(θ + 1) = -((θ + 1) ^ 2) := by ring
  have h2 : u ^ 2 + 2 * (θ + 1) * u = (u + (θ + 1)) ^ 2 - (θ + 1) ^ 2 := by ring
  rw [h1, h2]
  linarith

/-- First derivative of `u \mapsto \Phi(u, \theta_0)` is `2u + 2(\theta_0 + 1)`. -/
theorem hasDerivAt_quadCost (u θ₀ : ℝ) :
    HasDerivAt (fun x ↦ quadCost x θ₀) (2 * u + 2 * (θ₀ + 1)) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
    simpa using hasDerivAt_pow 2 u
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * (θ₀ + 1) * x) (2 * (θ₀ + 1)) u := by
    simpa using (hasDerivAt_id u).const_mul (2 * (θ₀ + 1))
  convert h1.add h2 using 1
  ext x
  rfl

/-- Stationarity `J_u = \partial \Phi / \partial u |_{u = u_0^*} = 0` at
`u_0^* = -(\theta_0 + 1)`. -/
theorem deriv_quadCost_at_opt (θ₀ : ℝ) :
    deriv (fun u ↦ quadCost u θ₀) (quadOptimalInput θ₀) = 0 := by
  rw [(hasDerivAt_quadCost (quadOptimalInput θ₀) θ₀).deriv]
  simp only [quadOptimalInput_apply]
  ring

/-- Second derivative `H_u = \partial^2 \Phi / \partial u^2 = 2 > 0` everywhere. -/
theorem second_deriv_quadCost (u θ₀ : ℝ) :
    deriv (deriv (fun x ↦ quadCost x θ₀)) u = 2 := by
  have hfn : deriv (fun x ↦ quadCost x θ₀) = fun x ↦ 2 * x + 2 * (θ₀ + 1) := by
    ext x
    exact (hasDerivAt_quadCost x θ₀).deriv
  rw [hfn]
  have hd : HasDerivAt (fun x : ℝ ↦ 2 * x + 2 * (θ₀ + 1)) 2 u := by
    simpa using ((hasDerivAt_id u).const_mul (2 : ℝ)).add_const (2 * (θ₀ + 1))
  exact hd.deriv

/-- Derivative of `U(\theta) = -(\theta + 1)` is `J_\theta = -1` (`\label{example}`, line 259). -/
theorem hasDerivAt_quadOptimalInput (θ : ℝ) : HasDerivAt quadOptimalInput (-1) θ := by
  have hd : HasDerivAt (fun x : ℝ ↦ -(x + 1)) (-1) θ := by
    convert ((hasDerivAt_id θ).add_const (1 : ℝ)).neg using 1
    ext x
    simp
  convert hd using 1
  ext x
  rfl

/-- Sensitivity `J_\theta = dU(\theta)/d\theta = -1` (`\label{example}`, line 259). -/
theorem deriv_quadOptimalInput (θ : ℝ) : deriv quadOptimalInput θ = -1 :=
  (hasDerivAt_quadOptimalInput θ).deriv

/-- Squared policy sensitivity `J_\theta^2 = 1` for `quadOptimalInput`. -/
theorem deriv_quadOptimalInput_sq (θ : ℝ) : deriv quadOptimalInput θ ^ 2 = 1 := by
  rw [deriv_quadOptimalInput]
  norm_num

/-- Parameter derivative `\partial h / \partial \theta` of `quadOutput u \theta = \theta u^2`
equals `u^2`, yielding fourth-moment Fisher increments (`\eqref{eq:final_eq}`). -/
theorem deriv_quadOutput_param (u θ : ℝ) :
    deriv (fun θ' ↦ quadOutput u θ') θ = u ^ 2 := by
  have hd : HasDerivAt (fun θ' : ℝ ↦ θ' * u ^ 2) (u ^ 2) θ := by
    simpa using (hasDerivAt_id θ).mul_const (u ^ 2)
  exact hd.deriv

/-! ### 2. Fourth-Moment Expansions
(`\eqref{eq:fi_eg}`–`\eqref{eq:last_expansion_example_information}`, Section V) -/

/-- Incremental information function `\mathcal{I}(x, v)` for the quadratic example with Gaussian
exploration variance `x` and prior error variance `v`
(`\eqref{eq:last_expansion_example_information}`, line 318). -/
def quadIncrementalInfo (u₀Star x v : ℝ) : ℝ :=
  3 * x ^ 2 + (6 * v + 6 * u₀Star ^ 2) * x + 3 * v ^ 2 + 6 * u₀Star ^ 2 * v + u₀Star ^ 4

/-- Definitional unfolding of `quadIncrementalInfo`. -/
theorem quadIncrementalInfo_def (u₀Star x v : ℝ) :
    quadIncrementalInfo u₀Star x v =
      3 * x ^ 2 + (6 * v + 6 * u₀Star ^ 2) * x + 3 * v ^ 2 + 6 * u₀Star ^ 2 * v + u₀Star ^ 4 :=
  rfl

@[simp, grind =] theorem quadIncrementalInfo_apply (u₀Star x v : ℝ) :
    quadIncrementalInfo u₀Star x v =
      3 * x ^ 2 + (6 * v + 6 * u₀Star ^ 2) * x + 3 * v ^ 2 + 6 * u₀Star ^ 2 * v + u₀Star ^ 4 :=
  rfl

/-- Reduced single-argument information function `i(x) = 3x^2 + 6(u_0^*)^2 x + (u_0^*)^4` for
Gaussian exploration (`\label{sec:example}`, line 500). -/
def quadGaussianInfoFunc (u₀Star x : ℝ) : ℝ :=
  3 * x ^ 2 + 6 * u₀Star ^ 2 * x + u₀Star ^ 4

/-- Definitional unfolding of `quadGaussianInfoFunc`. -/
theorem quadGaussianInfoFunc_def (u₀Star x : ℝ) :
    quadGaussianInfoFunc u₀Star x = 3 * x ^ 2 + 6 * u₀Star ^ 2 * x + u₀Star ^ 4 :=
  rfl

@[simp, grind =] theorem quadGaussianInfoFunc_apply (u₀Star x : ℝ) :
    quadGaussianInfoFunc u₀Star x = 3 * x ^ 2 + 6 * u₀Star ^ 2 * x + u₀Star ^ 4 :=
  rfl

/-- Reduced single-argument information function `i(x) = x^2 + 6(u_0^*)^2 x + (u_0^*)^4` for
binary exploration (`\label{sec:example}`, line 501). -/
def quadBinaryInfoFunc (u₀Star x : ℝ) : ℝ :=
  x ^ 2 + 6 * u₀Star ^ 2 * x + u₀Star ^ 4

/-- Definitional unfolding of `quadBinaryInfoFunc`. -/
theorem quadBinaryInfoFunc_def (u₀Star x : ℝ) :
    quadBinaryInfoFunc u₀Star x = x ^ 2 + 6 * u₀Star ^ 2 * x + u₀Star ^ 4 :=
  rfl

@[simp, grind =] theorem quadBinaryInfoFunc_apply (u₀Star x : ℝ) :
    quadBinaryInfoFunc u₀Star x = x ^ 2 + 6 * u₀Star ^ 2 * x + u₀Star ^ 4 :=
  rfl

/-- When `J_\theta^2 = 1`, `reducedInfoFunc (quadIncrementalInfo u₀Star) J_θ` equals
`quadGaussianInfoFunc u₀Star` (`\label{sec:example}`, line 500). -/
theorem reducedInfoFunc_quadIncrementalInfo_eq (u₀Star : ℝ) {J_θ : ℝ} (hJ : J_θ ^ 2 = 1) :
    reducedInfoFunc (quadIncrementalInfo u₀Star) J_θ = quadGaussianInfoFunc u₀Star := by
  ext x
  simp only [reducedInfoFunc_apply, quadIncrementalInfo_apply, quadGaussianInfoFunc_apply, hJ]
  ring

/-- When `J_\theta^2 = 1`, `reducedInitInfo I₀ J_θ` equals `I₀`. -/
theorem reducedInitInfo_eq_of_sq_eq_one (I₀ : ℝ) {J_θ : ℝ} (hJ : J_θ ^ 2 = 1) :
    reducedInitInfo I₀ J_θ = I₀ := by
  simp [reducedInitInfo_apply, hJ]

private lemma integrable_pow_mul_pow_of_indep {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {δ α : Ω → ℝ} (hindep : IndepFun δ α P)
    {j k : ℕ} (hδj : Integrable (fun ω ↦ δ ω ^ j) P) (hαk : Integrable (fun ω ↦ α ω ^ k) P) :
    Integrable (fun ω ↦ δ ω ^ j * α ω ^ k) P :=
  (hindep.comp (measurable_id.pow_const j) (measurable_id.pow_const k)).integrable_mul hδj hαk

private lemma integral_pow_mul_pow_of_indep {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {δ α : Ω → ℝ} (hindep : IndepFun δ α P)
    {j k : ℕ} (hδj : Integrable (fun ω ↦ δ ω ^ j) P) (hαk : Integrable (fun ω ↦ α ω ^ k) P) :
    ∫ ω, δ ω ^ j * α ω ^ k ∂P = (∫ ω, δ ω ^ j ∂P) * (∫ ω, α ω ^ k ∂P) :=
  (hindep.comp (measurable_id.pow_const j)
    (measurable_id.pow_const k)).integral_fun_mul_eq_mul_integral
    hδj.aestronglyMeasurable hαk.aestronglyMeasurable

private lemma integral_pi_add {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
    ∫ ω, (f + g) ω ∂P = (∫ ω, f ω ∂P) + ∫ ω, g ω ∂P :=
  integral_add hf hg

private lemma integral_fourth_moment_monomial_expansion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {δ α : Ω → ℝ}
    (hindep : IndepFun δ α P)
    (hδ1 : Integrable δ P) (hδ2 : Integrable (fun ω ↦ δ ω ^ 2) P)
    (hδ3 : Integrable (fun ω ↦ δ ω ^ 3) P) (hδ4 : Integrable (fun ω ↦ δ ω ^ 4) P)
    (hα1 : Integrable α P) (hα2 : Integrable (fun ω ↦ α ω ^ 2) P)
    (hα3 : Integrable (fun ω ↦ α ω ^ 3) P) (hα4 : Integrable (fun ω ↦ α ω ^ 4) P)
    (u₀Star J_θ : ℝ) :
    ∫ ω, (u₀Star + J_θ * δ ω + α ω) ^ 4 ∂P =
      u₀Star ^ 4 + 4 * u₀Star ^ 3 * J_θ * (∫ ω, δ ω ∂P) +
      6 * u₀Star ^ 2 * J_θ ^ 2 * (∫ ω, δ ω ^ 2 ∂P) +
      4 * u₀Star * J_θ ^ 3 * (∫ ω, δ ω ^ 3 ∂P) +
      J_θ ^ 4 * (∫ ω, δ ω ^ 4 ∂P) +
      4 * u₀Star ^ 3 * (∫ ω, α ω ∂P) +
      12 * u₀Star ^ 2 * J_θ * ((∫ ω, δ ω ∂P) * (∫ ω, α ω ∂P)) +
      12 * u₀Star * J_θ ^ 2 * ((∫ ω, δ ω ^ 2 ∂P) * (∫ ω, α ω ∂P)) +
      4 * J_θ ^ 3 * ((∫ ω, δ ω ^ 3 ∂P) * (∫ ω, α ω ∂P)) +
      6 * u₀Star ^ 2 * (∫ ω, α ω ^ 2 ∂P) +
      12 * u₀Star * J_θ * ((∫ ω, δ ω ∂P) * (∫ ω, α ω ^ 2 ∂P)) +
      6 * J_θ ^ 2 * ((∫ ω, δ ω ^ 2 ∂P) * (∫ ω, α ω ^ 2 ∂P)) +
      4 * u₀Star * (∫ ω, α ω ^ 3 ∂P) +
      4 * J_θ * ((∫ ω, δ ω ∂P) * (∫ ω, α ω ^ 3 ∂P)) +
      (∫ ω, α ω ^ 4 ∂P) := by
  have hδ1' : Integrable (fun ω ↦ δ ω ^ 1) P := by simpa using hδ1
  have hα1' : Integrable (fun ω ↦ α ω ^ 1) P := by simpa using hα1
  have hi11 := integrable_pow_mul_pow_of_indep P hindep hδ1' hα1'
  have hi21 := integrable_pow_mul_pow_of_indep P hindep hδ2 hα1'
  have hi31 := integrable_pow_mul_pow_of_indep P hindep hδ3 hα1'
  have hi12 := integrable_pow_mul_pow_of_indep P hindep hδ1' hα2
  have hi22 := integrable_pow_mul_pow_of_indep P hindep hδ2 hα2
  have hi13 := integrable_pow_mul_pow_of_indep P hindep hδ1' hα3
  have ht0 : Integrable (fun _ : Ω ↦ u₀Star ^ 4) P := integrable_const _
  have ht1 := hδ1.const_mul (4 * u₀Star ^ 3 * J_θ)
  have ht2 := hδ2.const_mul (6 * u₀Star ^ 2 * J_θ ^ 2)
  have ht3 := hδ3.const_mul (4 * u₀Star * J_θ ^ 3)
  have ht4 := hδ4.const_mul (J_θ ^ 4)
  have ht5 := hα1.const_mul (4 * u₀Star ^ 3)
  have ht6 := hi11.const_mul (12 * u₀Star ^ 2 * J_θ)
  have ht7 := hi21.const_mul (12 * u₀Star * J_θ ^ 2)
  have ht8 := hi31.const_mul (4 * J_θ ^ 3)
  have ht9 := hα2.const_mul (6 * u₀Star ^ 2)
  have ht10 := hi12.const_mul (12 * u₀Star * J_θ)
  have ht11 := hi22.const_mul (6 * J_θ ^ 2)
  have ht12 := hα3.const_mul (4 * u₀Star)
  have ht13 := hi13.const_mul (4 * J_θ)
  have hs1 := ht0.add ht1
  have hs2 := hs1.add ht2
  have hs3 := hs2.add ht3
  have hs4 := hs3.add ht4
  have hs5 := hs4.add ht5
  have hs6 := hs5.add ht6
  have hs7 := hs6.add ht7
  have hs8 := hs7.add ht8
  have hs9 := hs8.add ht9
  have hs10 := hs9.add ht10
  have hs11 := hs10.add ht11
  have hs12 := hs11.add ht12
  have hs13 := hs12.add ht13
  have hexpand :
      (fun ω ↦ (u₀Star + J_θ * δ ω + α ω) ^ 4) =
      ((((((((((((((fun _ : Ω ↦ u₀Star ^ 4) +
        fun ω ↦ 4 * u₀Star ^ 3 * J_θ * δ ω) +
        fun ω ↦ 6 * u₀Star ^ 2 * J_θ ^ 2 * δ ω ^ 2) +
        fun ω ↦ 4 * u₀Star * J_θ ^ 3 * δ ω ^ 3) +
        fun ω ↦ J_θ ^ 4 * δ ω ^ 4) +
        fun ω ↦ 4 * u₀Star ^ 3 * α ω) +
        fun ω ↦ 12 * u₀Star ^ 2 * J_θ * (δ ω ^ 1 * α ω ^ 1)) +
        fun ω ↦ 12 * u₀Star * J_θ ^ 2 * (δ ω ^ 2 * α ω ^ 1)) +
        fun ω ↦ 4 * J_θ ^ 3 * (δ ω ^ 3 * α ω ^ 1)) +
        fun ω ↦ 6 * u₀Star ^ 2 * α ω ^ 2) +
        fun ω ↦ 12 * u₀Star * J_θ * (δ ω ^ 1 * α ω ^ 2)) +
        fun ω ↦ 6 * J_θ ^ 2 * (δ ω ^ 2 * α ω ^ 2)) +
        fun ω ↦ 4 * u₀Star * α ω ^ 3) +
        fun ω ↦ 4 * J_θ * (δ ω ^ 1 * α ω ^ 3)) +
        fun ω ↦ α ω ^ 4 := by
    ext ω
    simp only [Pi.add_apply]
    ring
  rw [hexpand, integral_pi_add P hs13 hα4, integral_pi_add P hs12 ht13,
    integral_pi_add P hs11 ht12, integral_pi_add P hs10 ht11,
    integral_pi_add P hs9 ht10, integral_pi_add P hs8 ht9,
    integral_pi_add P hs7 ht8, integral_pi_add P hs6 ht7,
    integral_pi_add P hs5 ht6, integral_pi_add P hs4 ht5,
    integral_pi_add P hs3 ht4, integral_pi_add P hs2 ht3,
    integral_pi_add P hs1 ht2, integral_pi_add P ht0 ht1]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
  have hm11 := integral_pow_mul_pow_of_indep P hindep hδ1' hα1'
  have hm21 := integral_pow_mul_pow_of_indep P hindep hδ2 hα1'
  have hm31 := integral_pow_mul_pow_of_indep P hindep hδ3 hα1'
  have hm12 := integral_pow_mul_pow_of_indep P hindep hδ1' hα2
  have hm22 := integral_pow_mul_pow_of_indep P hindep hδ2 hα2
  have hm13 := integral_pow_mul_pow_of_indep P hindep hδ1' hα3
  simp only [pow_one] at hm11 hm21 hm31 hm12 hm22 hm13 ⊢
  rw [hm11, hm21, hm31, hm12, hm22, hm13]

/-- **Fourth-moment Gaussian expansion
(`\eqref{eq:fi_eg}`–`\eqref{eq:last_expansion_example_information}`, lines 309–319)**: for
independent zero-mean fourth-moment processes `\delta` (with variance `v` and fourth moment
`3v^2`) and `\alpha` (with variance `x` and fourth moment `3x^2`),
`\mathbb{E}[(u_0^* + J_\theta \delta + \alpha)^4] = \mathcal{I}(x, v)` whenever `J_\theta^2 = 1`. -/
theorem integral_fourth_moment_gaussian_expansion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {δ α : Ω → ℝ}
    (hindep : IndepFun δ α P)
    (hδ1 : Integrable δ P) (hδ2 : Integrable (fun ω ↦ δ ω ^ 2) P)
    (hδ3 : Integrable (fun ω ↦ δ ω ^ 3) P) (hδ4 : Integrable (fun ω ↦ δ ω ^ 4) P)
    (hα1 : Integrable α P) (hα2 : Integrable (fun ω ↦ α ω ^ 2) P)
    (hα3 : Integrable (fun ω ↦ α ω ^ 3) P) (hα4 : Integrable (fun ω ↦ α ω ^ 4) P)
    {u₀Star J_θ x v : ℝ} (hJ : J_θ ^ 2 = 1)
    (hδ_m1 : ∫ ω, δ ω ∂P = 0) (hδ_m2 : ∫ ω, δ ω ^ 2 ∂P = v)
    (hδ_m3 : ∫ ω, δ ω ^ 3 ∂P = 0) (hδ_m4 : ∫ ω, δ ω ^ 4 ∂P = 3 * v ^ 2)
    (hα_m1 : ∫ ω, α ω ∂P = 0) (hα_m2 : ∫ ω, α ω ^ 2 ∂P = x)
    (hα_m3 : ∫ ω, α ω ^ 3 ∂P = 0) (hα_m4 : ∫ ω, α ω ^ 4 ∂P = 3 * x ^ 2) :
    ∫ ω, (u₀Star + J_θ * δ ω + α ω) ^ 4 ∂P = quadIncrementalInfo u₀Star x v := by
  rw [integral_fourth_moment_monomial_expansion P hindep hδ1 hδ2 hδ3 hδ4 hα1 hα2 hα3 hα4,
    hδ_m1, hδ_m2, hδ_m3, hδ_m4, hα_m1, hα_m2, hα_m3, hα_m4, quadIncrementalInfo_apply]
  have hJ4 : J_θ ^ 4 = 1 := by
    calc J_θ ^ 4 = (J_θ ^ 2) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [hJ]
      _ = 1 := one_pow 2
  linear_combination (6 * u₀Star ^ 2 * v + 6 * v * x) * hJ + (3 * v ^ 2) * hJ4

private lemma integrable_pow_gaussianReal (v : ℝ≥0) (k : ℕ) (hk : k ≠ 0) :
    Integrable (fun z : ℝ ↦ z ^ k) (gaussianReal 0 v) := by
  have hmem : MemLp id (k : ℝ≥0) (gaussianReal 0 v) :=
    memLp_id_gaussianReal' (k : ℝ≥0) ENNReal.coe_ne_top
  have h := hmem.integrable_norm_rpow (by exact_mod_cast hk) ENNReal.coe_ne_top
  refine h.mono' (by fun_prop) (Filter.Eventually.of_forall fun z ↦ ?_)
  simp [Real.rpow_natCast]

/-- Concrete Gaussian product-measure realization of
`integral_fourth_moment_gaussian_expansion` using `gaussianReal 0 v` and `gaussianReal 0 x`
(`\eqref{eq:last_expansion_example_information}`). -/
theorem integral_fourth_moment_gaussianReal (v x : ℝ≥0) {u₀Star J_θ : ℝ} (hJ : J_θ ^ 2 = 1) :
    ∫ p : ℝ × ℝ, (u₀Star + J_θ * p.1 + p.2) ^ 4
      ∂((gaussianReal 0 v).prod (gaussianReal 0 x)) =
      quadIncrementalInfo u₀Star (x : ℝ) (v : ℝ) := by
  set P := (gaussianReal 0 v).prod (gaussianReal 0 x)
  have hfst_map : P.map Prod.fst = gaussianReal 0 v := by
    simp [P, Measure.map_fst_prod]
  have hsnd_map : P.map Prod.snd = gaussianReal 0 x := by
    simp [P, Measure.map_snd_prod]
  have hindep : IndepFun Prod.fst Prod.snd P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable]
    have hid : (fun p : ℝ × ℝ ↦ (p.1, p.2)) = id := rfl
    rw [hid, Measure.map_id, hfst_map, hsnd_map]
  have hint_fst : ∀ k : ℕ, k ≠ 0 → Integrable (fun p : ℝ × ℝ ↦ p.1 ^ k) P := by
    intro k hk
    have h1 : Integrable (fun z : ℝ ↦ z ^ k) (P.map Prod.fst) := by
      rw [hfst_map]; exact integrable_pow_gaussianReal v k hk
    exact h1.comp_measurable measurable_fst
  have hint_snd : ∀ k : ℕ, k ≠ 0 → Integrable (fun p : ℝ × ℝ ↦ p.2 ^ k) P := by
    intro k hk
    have h1 : Integrable (fun z : ℝ ↦ z ^ k) (P.map Prod.snd) := by
      rw [hsnd_map]; exact integrable_pow_gaussianReal x k hk
    exact h1.comp_measurable measurable_snd
  have hint_fst1 : Integrable (Prod.fst : ℝ × ℝ → ℝ) P := by
    simpa using hint_fst 1 one_ne_zero
  have hint_snd1 : Integrable (Prod.snd : ℝ × ℝ → ℝ) P := by
    simpa using hint_snd 1 one_ne_zero
  have hm_fst : ∀ k : ℕ, ∫ p : ℝ × ℝ, p.1 ^ k ∂P = ∫ z : ℝ, z ^ k ∂gaussianReal 0 v := by
    intro k
    rw [← hfst_map, integral_map measurable_fst.aemeasurable (by fun_prop)]
  have hm_snd : ∀ k : ℕ, ∫ p : ℝ × ℝ, p.2 ^ k ∂P = ∫ z : ℝ, z ^ k ∂gaussianReal 0 x := by
    intro k
    rw [← hsnd_map, integral_map measurable_snd.aemeasurable (by fun_prop)]
  have h_m1 : ∀ w : ℝ≥0, ∫ z : ℝ, z ^ 1 ∂gaussianReal 0 w = 0 := by
    intro w
    simp
  have h_m2 : ∀ w : ℝ≥0, ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 w = (w : ℝ) := by
    intro w
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 w
  have h_m3 : ∀ w : ℝ≥0, ∫ z : ℝ, z ^ 3 ∂gaussianReal 0 w = 0 := by
    intro w
    simpa [centralMoment] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 w 1
  have h_m4 : ∀ w : ℝ≥0, ∫ z : ℝ, z ^ 4 ∂gaussianReal 0 w = 3 * (w : ℝ) ^ 2 := by
    intro w
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 w
  refine integral_fourth_moment_gaussian_expansion P hindep
    hint_fst1 (hint_fst 2 (by norm_num)) (hint_fst 3 (by norm_num)) (hint_fst 4 (by norm_num))
    hint_snd1 (hint_snd 2 (by norm_num)) (hint_snd 3 (by norm_num)) (hint_snd 4 (by norm_num))
    hJ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa using (hm_fst 1).trans (h_m1 v)
  · exact (hm_fst 2).trans (h_m2 v)
  · exact (hm_fst 3).trans (h_m3 v)
  · exact (hm_fst 4).trans (h_m4 v)
  · simpa using (hm_snd 1).trans (h_m1 x)
  · exact (hm_snd 2).trans (h_m2 x)
  · exact (hm_snd 3).trans (h_m3 x)
  · exact (hm_snd 4).trans (h_m4 x)

/-- **Fourth-moment binary expansion (`\label{sec:example}`, lines 488 & 501)**: when `\delta`
has zero mean and variance `0` (so `v = 0` and `\mathbb{E}[\delta^k] = 0` for `k = 1, 2, 3, 4`) and
`\alpha = \sqrt{x}\,\bar{\alpha}` where `\bar{\alpha} \in \{-1, 1\}` has zero mean (so
`\mathbb{E}[\alpha^2] = x` and `\mathbb{E}[\alpha^4] = x^2`), the fourth moment equals
`quadBinaryInfoFunc u₀Star x = x^2 + 6(u_0^*)^2 x + (u_0^*)^4`. -/
theorem integral_fourth_moment_binary_expansion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {δ αBar : Ω → ℝ}
    (hindep : IndepFun δ αBar P)
    (hδ1 : Integrable δ P) (hδ2 : Integrable (fun ω ↦ δ ω ^ 2) P)
    (hδ3 : Integrable (fun ω ↦ δ ω ^ 3) P) (hδ4 : Integrable (fun ω ↦ δ ω ^ 4) P)
    (hαBar1 : Integrable αBar P)
    {u₀Star J_θ x : ℝ} (hx : 0 ≤ x)
    (hδ_m1 : ∫ ω, δ ω ∂P = 0) (hδ_m2 : ∫ ω, δ ω ^ 2 ∂P = 0)
    (hδ_m3 : ∫ ω, δ ω ^ 3 ∂P = 0) (hδ_m4 : ∫ ω, δ ω ^ 4 ∂P = 0)
    (hαBar_m1 : ∫ ω, αBar ω ∂P = 0)
    (hαBar_pm1 : ∀ ω, αBar ω ^ 2 = 1) :
    ∫ ω, (u₀Star + J_θ * δ ω + Real.sqrt x * αBar ω) ^ 4 ∂P =
      quadBinaryInfoFunc u₀Star x := by
  set α : Ω → ℝ := fun ω ↦ Real.sqrt x * αBar ω
  have hindep' : IndepFun δ α P :=
    hindep.comp measurable_id (measurable_const.mul measurable_id)
  have hα_sq_eq : ∀ ω, α ω ^ 2 = x := by
    intro ω
    simp only [α]
    calc (Real.sqrt x * αBar ω) ^ 2
        = Real.sqrt x ^ 2 * αBar ω ^ 2 := by ring
      _ = x * 1 := by rw [Real.sq_sqrt hx, hαBar_pm1 ω]
      _ = x := mul_one x
  have hα_cube_eq : ∀ ω, α ω ^ 3 = (Real.sqrt x * x) * αBar ω := by
    intro ω
    calc α ω ^ 3 = α ω ^ 2 * α ω := by ring
      _ = x * (Real.sqrt x * αBar ω) := by rw [hα_sq_eq ω]
      _ = (Real.sqrt x * x) * αBar ω := by ring
  have hα_four_eq : ∀ ω, α ω ^ 4 = x ^ 2 := by
    intro ω
    calc α ω ^ 4 = (α ω ^ 2) ^ 2 := by ring
      _ = x ^ 2 := by rw [hα_sq_eq ω]
  have hα1 : Integrable α P := hαBar1.const_mul (Real.sqrt x)
  have hα2 : Integrable (fun ω ↦ α ω ^ 2) P :=
    (integrable_const x).congr (Filter.Eventually.of_forall fun ω ↦ (hα_sq_eq ω).symm)
  have hα3 : Integrable (fun ω ↦ α ω ^ 3) P :=
    (hαBar1.const_mul (Real.sqrt x * x)).congr
      (Filter.Eventually.of_forall fun ω ↦ (hα_cube_eq ω).symm)
  have hα4 : Integrable (fun ω ↦ α ω ^ 4) P :=
    (integrable_const (x ^ 2)).congr (Filter.Eventually.of_forall fun ω ↦ (hα_four_eq ω).symm)
  have hα_m1 : ∫ ω, α ω ∂P = 0 := by
    simp only [α, integral_const_mul, hαBar_m1, mul_zero]
  have hα_m2 : ∫ ω, α ω ^ 2 ∂P = x := by
    simp [hα_sq_eq]
  have hα_m3 : ∫ ω, α ω ^ 3 ∂P = 0 := by
    simp [hα_cube_eq, integral_const_mul, hαBar_m1]
  have hα_m4 : ∫ ω, α ω ^ 4 ∂P = x ^ 2 := by
    simp [hα_four_eq]
  change ∫ ω, (u₀Star + J_θ * δ ω + α ω) ^ 4 ∂P = quadBinaryInfoFunc u₀Star x
  rw [integral_fourth_moment_monomial_expansion P hindep' hδ1 hδ2 hδ3 hδ4 hα1 hα2 hα3 hα4,
    hδ_m1, hδ_m2, hδ_m3, hδ_m4, hα_m1, hα_m2, hα_m3, hα_m4, quadBinaryInfoFunc_apply]
  ring

/-! ### 3. Assumption 2 and Information-Function Properties (Section V) -/

/-- `quadIncrementalInfo u₀Star` satisfies Assumption 2 (`\label{as1}`): it is non-negative on
`[0, ∞) × [0, ∞)`, monotonically increasing and convex in `x` on `[0, ∞)`, and monotonically
increasing in `v` on `[0, ∞)` (`main_cdc_latex.tex`, line 390). -/
theorem quadIncrementalInfo_satisfiesAssumptions (u₀Star : ℝ) :
    SatisfiesIncrementalInfoAssumptions (quadIncrementalInfo u₀Star) := by
  rw [satisfiesIncrementalInfoAssumptions_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx v hv
    simp only [mem_Ici] at hx hv
    simp only [quadIncrementalInfo_apply]
    have h1 : 0 ≤ 3 * x ^ 2 := by positivity
    have h2 : 0 ≤ (6 * v + 6 * u₀Star ^ 2) * x := by positivity
    have h3 : 0 ≤ 3 * v ^ 2 := by positivity
    have h4 : 0 ≤ 6 * u₀Star ^ 2 * v := by positivity
    have h5 : 0 ≤ u₀Star ^ 4 := by positivity
    linarith
  · intro v hv x₁ hx₁ x₂ hx₂ hle
    simp only [mem_Ici] at hv hx₁ hx₂
    simp only [quadIncrementalInfo_apply]
    have hdiff :
        3 * x₂ ^ 2 + (6 * v + 6 * u₀Star ^ 2) * x₂ + 3 * v ^ 2 + 6 * u₀Star ^ 2 * v + u₀Star ^ 4 -
        (3 * x₁ ^ 2 + (6 * v + 6 * u₀Star ^ 2) * x₁ + 3 * v ^ 2 + 6 * u₀Star ^ 2 * v +
          u₀Star ^ 4) =
        (x₂ - x₁) * (3 * (x₂ + x₁) + 6 * v + 6 * u₀Star ^ 2) := by
      ring
    have hnonneg : 0 ≤ (x₂ - x₁) * (3 * (x₂ + x₁) + 6 * v + 6 * u₀Star ^ 2) := by
      refine mul_nonneg (sub_nonneg.2 hle) ?_
      positivity
    linarith
  · intro v _
    refine ⟨convex_Ici (0 : ℝ), fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [quadIncrementalInfo_apply, smul_eq_mul]
    have ha_eq : a = 1 - b := by linarith
    have hid :
        a * (3 * x ^ 2 + (6 * v + 6 * u₀Star ^ 2) * x + 3 * v ^ 2 + 6 * u₀Star ^ 2 * v +
          u₀Star ^ 4) +
        b * (3 * y ^ 2 + (6 * v + 6 * u₀Star ^ 2) * y + 3 * v ^ 2 + 6 * u₀Star ^ 2 * v +
          u₀Star ^ 4) -
        (3 * (a * x + b * y) ^ 2 + (6 * v + 6 * u₀Star ^ 2) * (a * x + b * y) +
          3 * v ^ 2 + 6 * u₀Star ^ 2 * v + u₀Star ^ 4) =
        3 * a * b * (x - y) ^ 2 := by
      rw [ha_eq]
      ring
    have hsq : 0 ≤ 3 * a * b * (x - y) ^ 2 := by positivity
    linarith
  · intro x hx v₁ hv₁ v₂ hv₂ hle
    simp only [mem_Ici] at hx hv₁ hv₂
    simp only [quadIncrementalInfo_apply]
    have hdiff :
        3 * x ^ 2 + (6 * v₂ + 6 * u₀Star ^ 2) * x + 3 * v₂ ^ 2 + 6 * u₀Star ^ 2 * v₂ + u₀Star ^ 4 -
        (3 * x ^ 2 + (6 * v₁ + 6 * u₀Star ^ 2) * x + 3 * v₁ ^ 2 + 6 * u₀Star ^ 2 * v₁ +
          u₀Star ^ 4) =
        (v₂ - v₁) * (3 * (v₂ + v₁) + 6 * x + 6 * u₀Star ^ 2) := by
      ring
    have hnonneg : 0 ≤ (v₂ - v₁) * (3 * (v₂ + v₁) + 6 * x + 6 * u₀Star ^ 2) := by
      refine mul_nonneg (sub_nonneg.2 hle) ?_
      positivity
    linarith

/-- Properties of `quadGaussianInfoFunc u₀Star` required by Theorem 1 (`\label{sec:example}`,
line 502): non-negativity, monotonicity, convexity on `[0, ∞)`, and derivative `6x + 6(u_0^*)^2`. -/
theorem quadGaussianInfoFunc_properties (u₀Star : ℝ) :
    (∀ x ∈ Ici (0 : ℝ), 0 ≤ quadGaussianInfoFunc u₀Star x) ∧
    MonotoneOn (quadGaussianInfoFunc u₀Star) (Ici (0 : ℝ)) ∧
    ConvexOn ℝ (Ici (0 : ℝ)) (quadGaussianInfoFunc u₀Star) ∧
    (∀ x : ℝ, HasDerivAt (quadGaussianInfoFunc u₀Star) (6 * x + 6 * u₀Star ^ 2) x) := by
  have hI := quadIncrementalInfo_satisfiesAssumptions u₀Star
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_, ?_, fun x ↦ ?_⟩
  · simpa [quadGaussianInfoFunc_apply, quadIncrementalInfo_apply] using
      hI.1 x hx 0 (le_refl 0)
  · simpa [quadGaussianInfoFunc_apply, quadIncrementalInfo_apply] using
      hI.2.1 0 (le_refl 0) hx hy hxy
  · convert hI.2.2.1 0 (le_refl 0) using 1
    ext x
    simp [quadGaussianInfoFunc_apply, quadIncrementalInfo_apply]
  · have h1 : HasDerivAt (fun z : ℝ ↦ 3 * z ^ 2) (6 * x) x := by
      have hp : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      convert hp.const_mul (3 : ℝ) using 1
      ring
    have h2 : HasDerivAt (fun z : ℝ ↦ 6 * u₀Star ^ 2 * z) (6 * u₀Star ^ 2) x := by
      simpa using (hasDerivAt_id x).const_mul (6 * u₀Star ^ 2)
    convert (h1.add h2).add_const (u₀Star ^ 4) using 1
    ext z
    rfl

/-- Properties of `quadBinaryInfoFunc u₀Star` required by Theorem 1 (`\label{sec:example}`,
line 502): non-negativity, monotonicity, convexity on `[0, ∞)`, and derivative
`2x + 6(u_0^*)^2`. -/
theorem quadBinaryInfoFunc_properties (u₀Star : ℝ) :
    (∀ x ∈ Ici (0 : ℝ), 0 ≤ quadBinaryInfoFunc u₀Star x) ∧
    MonotoneOn (quadBinaryInfoFunc u₀Star) (Ici (0 : ℝ)) ∧
    ConvexOn ℝ (Ici (0 : ℝ)) (quadBinaryInfoFunc u₀Star) ∧
    (∀ x : ℝ, HasDerivAt (quadBinaryInfoFunc u₀Star) (2 * x + 6 * u₀Star ^ 2) x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [mem_Ici] at hx
    simp only [quadBinaryInfoFunc_apply]
    positivity
  · intro x₁ hx₁ x₂ hx₂ hle
    simp only [mem_Ici] at hx₁ hx₂
    simp only [quadBinaryInfoFunc_apply]
    have hdiff :
        x₂ ^ 2 + 6 * u₀Star ^ 2 * x₂ + u₀Star ^ 4 -
        (x₁ ^ 2 + 6 * u₀Star ^ 2 * x₁ + u₀Star ^ 4) =
        (x₂ - x₁) * (x₂ + x₁ + 6 * u₀Star ^ 2) := by
      ring
    have hnonneg : 0 ≤ (x₂ - x₁) * (x₂ + x₁ + 6 * u₀Star ^ 2) := by
      refine mul_nonneg (sub_nonneg.2 hle) ?_
      positivity
    linarith
  · refine ⟨convex_Ici (0 : ℝ), fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [quadBinaryInfoFunc_apply, smul_eq_mul]
    have ha_eq : a = 1 - b := by linarith
    have hid :
        a * (x ^ 2 + 6 * u₀Star ^ 2 * x + u₀Star ^ 4) +
        b * (y ^ 2 + 6 * u₀Star ^ 2 * y + u₀Star ^ 4) -
        ((a * x + b * y) ^ 2 + 6 * u₀Star ^ 2 * (a * x + b * y) + u₀Star ^ 4) =
        a * b * (x - y) ^ 2 := by
      rw [ha_eq]
      ring
    have hsq : 0 ≤ a * b * (x - y) ^ 2 := by positivity
    linarith
  · intro x
    have h1 : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun z : ℝ ↦ 6 * u₀Star ^ 2 * z) (6 * u₀Star ^ 2) x := by
      simpa using (hasDerivAt_id x).const_mul (6 * u₀Star ^ 2)
    convert (h1.add h2).add_const (u₀Star ^ 4) using 1
    ext z
    rfl

/-! ### 4. Theorem 1 Instantiations and Benchmark Witnesses
(`\label{th1}`, `\label{sec:example}`) -/

/-- Theorem 1 (`\label{th1}`) applied to Gaussian exploration `quadGaussianInfoFunc u₀Star`
(`\label{sec:example}`, line 503): every minimizer is lazy or immediate. -/
theorem quadGaussian_optimal_excitation_lazy_or_immediate (u₀Star : ℝ) {i₀ : ℝ} (hi₀ : 0 < i₀)
    {T : ℕ} {xStar : Fin (T - 1) → ℝ} (hxStar_feas : xStar ∈ feasibleExcitationSet T)
    (hxStar_min :
      IsMinOn (explorationObjective (quadGaussianInfoFunc u₀Star) i₀ T)
        (feasibleExcitationSet T) xStar) :
    IsLazyExcitation xStar ∨ IsImmediateExcitation xStar := by
  have hp := quadGaussianInfoFunc_properties u₀Star
  exact optimal_excitation_lazy_or_immediate hi₀ hp.1 hp.2.1 hp.2.2.1
    (fun x _ ↦ (hp.2.2.2 x).hasDerivWithinAt) hxStar_feas hxStar_min

/-- Theorem 1 applied to binary exploration `quadBinaryInfoFunc u₀Star`
(Section V, line 503): every minimizer is lazy or immediate. -/
theorem quadBinary_optimal_excitation_lazy_or_immediate (u₀Star : ℝ) {i₀ : ℝ} (hi₀ : 0 < i₀)
    {T : ℕ} {xStar : Fin (T - 1) → ℝ} (hxStar_feas : xStar ∈ feasibleExcitationSet T)
    (hxStar_min :
      IsMinOn (explorationObjective (quadBinaryInfoFunc u₀Star) i₀ T)
        (feasibleExcitationSet T) xStar) :
    IsLazyExcitation xStar ∨ IsImmediateExcitation xStar := by
  have hp := quadBinaryInfoFunc_properties u₀Star
  exact optimal_excitation_lazy_or_immediate hi₀ hp.1 hp.2.1 hp.2.2.1
    (fun x _ ↦ (hp.2.2.2 x).hasDerivWithinAt) hxStar_feas hxStar_min

/-- Sufficient immediate-exploration condition (eq. (18)) specialized to
`quadGaussianInfoFunc u₀Star`. -/
theorem quadGaussian_optimal_excitation_immediate_of_sum_gt_one (u₀Star : ℝ) {i₀ : ℝ}
    (hi₀ : 0 < i₀) {T : ℕ} {xStar : Fin (T - 1) → ℝ}
    (hxStar_feas : xStar ∈ feasibleExcitationSet T)
    (hxStar_min :
      IsMinOn (explorationObjective (quadGaussianInfoFunc u₀Star) i₀ T)
        (feasibleExcitationSet T) xStar)
    (hsum_gt :
      1 < ∑ t : Fin (T - 1),
        (6 * u₀Star ^ 2) / (i₀ + ((t.1 : ℝ) + 1) * quadGaussianInfoFunc u₀Star 0) ^ 2) :
    IsImmediateExcitation xStar := by
  have hp := quadGaussianInfoFunc_properties u₀Star
  refine optimal_excitation_immediate_of_sum_gt_one hi₀ hp.1 hp.2.1 hp.2.2.1
    (fun x _ ↦ (hp.2.2.2 x).hasDerivWithinAt) hxStar_feas hxStar_min ?_
  simpa using hsum_gt

/-- Sufficient immediate-exploration condition (eq. (18)) specialized to
`quadBinaryInfoFunc u₀Star`. -/
theorem quadBinary_optimal_excitation_immediate_of_sum_gt_one (u₀Star : ℝ) {i₀ : ℝ}
    (hi₀ : 0 < i₀) {T : ℕ} {xStar : Fin (T - 1) → ℝ}
    (hxStar_feas : xStar ∈ feasibleExcitationSet T)
    (hxStar_min :
      IsMinOn (explorationObjective (quadBinaryInfoFunc u₀Star) i₀ T)
        (feasibleExcitationSet T) xStar)
    (hsum_gt :
      1 < ∑ t : Fin (T - 1),
        (6 * u₀Star ^ 2) / (i₀ + ((t.1 : ℝ) + 1) * quadBinaryInfoFunc u₀Star 0) ^ 2) :
    IsImmediateExcitation xStar := by
  have hp := quadBinaryInfoFunc_properties u₀Star
  refine optimal_excitation_immediate_of_sum_gt_one hi₀ hp.1 hp.2.1 hp.2.2.1
    (fun x _ ↦ (hp.2.2.2 x).hasDerivWithinAt) hxStar_feas hxStar_min ?_
  simpa using hsum_gt

/-- **Concrete `T = 50` benchmark witness (`\label{sec:example}`, lines 508–530)**: for horizon
`T = 50`, initial information `i_0 = 1`, and benchmark parameter `\theta_0 = -0.5`
(`u_0^* = U(-0.5) = -0.5`, `i(0) = 1/16`, `i'(0) = 3/2`), the sufficient condition
`\eqref{eq:immed_condition}` holds (`384/289 > 1` already at `t = 0`), so every minimizer
for either Gaussian or binary exploration is an immediate excitation. -/
theorem benchmark_T50_immediate_witness :
    let θ₀ : ℝ := -0.5
    let u₀Star : ℝ := quadOptimalInput θ₀
    (∃ xG ∈ feasibleExcitationSet 50,
      IsMinOn (explorationObjective (quadGaussianInfoFunc u₀Star) 1 50)
        (feasibleExcitationSet 50) xG ∧
      IsImmediateExcitation xG) ∧
    (∃ xB ∈ feasibleExcitationSet 50,
      IsMinOn (explorationObjective (quadBinaryInfoFunc u₀Star) 1 50)
        (feasibleExcitationSet 50) xB ∧
      IsImmediateExcitation xB) := by
  dsimp only
  set u₀Star : ℝ := quadOptimalInput (-0.5)
  have hu : u₀Star = -0.5 := by
    simp only [u₀Star, quadOptimalInput_apply]
    norm_num
  have hsum_gaussian :
      1 < ∑ t : Fin (50 - 1),
        (6 * u₀Star ^ 2) / (1 + ((t.1 : ℝ) + 1) * quadGaussianInfoFunc u₀Star 0) ^ 2 := by
    have h0 : (⟨0, by decide⟩ : Fin (50 - 1)) ∈ (Finset.univ : Finset (Fin (50 - 1))) :=
      Finset.mem_univ _
    have hle :
        (6 * u₀Star ^ 2) / (1 + (((⟨0, by decide⟩ : Fin (50 - 1)).1 : ℝ) + 1) *
          quadGaussianInfoFunc u₀Star 0) ^ 2 ≤
        ∑ t : Fin (50 - 1),
          (6 * u₀Star ^ 2) / (1 + ((t.1 : ℝ) + 1) * quadGaussianInfoFunc u₀Star 0) ^ 2 :=
      Finset.single_le_sum (fun t _ ↦ by
        have h1 : 0 ≤ 6 * u₀Star ^ 2 := by positivity
        have h2 : 0 ≤ (1 + ((t.1 : ℝ) + 1) * quadGaussianInfoFunc u₀Star 0) ^ 2 := sq_nonneg _
        exact div_nonneg h1 h2) h0
    have hfirst :
        1 < (6 * u₀Star ^ 2) / (1 + (((⟨0, by decide⟩ : Fin (50 - 1)).1 : ℝ) + 1) *
          quadGaussianInfoFunc u₀Star 0) ^ 2 := by
      simp only [hu, quadGaussianInfoFunc_apply]
      norm_num
    linarith
  have hsum_binary :
      1 < ∑ t : Fin (50 - 1),
        (6 * u₀Star ^ 2) / (1 + ((t.1 : ℝ) + 1) * quadBinaryInfoFunc u₀Star 0) ^ 2 := by
    have h0 : (⟨0, by decide⟩ : Fin (50 - 1)) ∈ (Finset.univ : Finset (Fin (50 - 1))) :=
      Finset.mem_univ _
    have hle :
        (6 * u₀Star ^ 2) / (1 + (((⟨0, by decide⟩ : Fin (50 - 1)).1 : ℝ) + 1) *
          quadBinaryInfoFunc u₀Star 0) ^ 2 ≤
        ∑ t : Fin (50 - 1),
          (6 * u₀Star ^ 2) / (1 + ((t.1 : ℝ) + 1) * quadBinaryInfoFunc u₀Star 0) ^ 2 :=
      Finset.single_le_sum (fun t _ ↦ by
        have h1 : 0 ≤ 6 * u₀Star ^ 2 := by positivity
        have h2 : 0 ≤ (1 + ((t.1 : ℝ) + 1) * quadBinaryInfoFunc u₀Star 0) ^ 2 := sq_nonneg _
        exact div_nonneg h1 h2) h0
    have hfirst :
        1 < (6 * u₀Star ^ 2) / (1 + (((⟨0, by decide⟩ : Fin (50 - 1)).1 : ℝ) + 1) *
          quadBinaryInfoFunc u₀Star 0) ^ 2 := by
      simp only [hu, quadBinaryInfoFunc_apply]
      norm_num
    linarith
  have hpG := quadGaussianInfoFunc_properties u₀Star
  have hpB := quadBinaryInfoFunc_properties u₀Star
  have hcontG : ContinuousOn (quadGaussianInfoFunc u₀Star) (Ici (0 : ℝ)) :=
    fun x _ ↦ (hpG.2.2.2 x).continuousAt.continuousWithinAt
  have hcontB : ContinuousOn (quadBinaryInfoFunc u₀Star) (Ici (0 : ℝ)) :=
    fun x _ ↦ (hpB.2.2.2 x).continuousAt.continuousWithinAt
  obtain ⟨xG, hxG_feas, hxG_min⟩ :=
    exists_isMinOn_explorationObjective zero_lt_one hpG.1 hcontG 50
  obtain ⟨xB, hxB_feas, hxB_min⟩ :=
    exists_isMinOn_explorationObjective zero_lt_one hpB.1 hcontB 50
  exact ⟨⟨xG, hxG_feas, hxG_min,
      quadGaussian_optimal_excitation_immediate_of_sum_gt_one u₀Star zero_lt_one
        hxG_feas hxG_min hsum_gaussian⟩,
    ⟨xB, hxB_feas, hxB_min,
      quadBinary_optimal_excitation_immediate_of_sum_gt_one u₀Star zero_lt_one
        hxB_feas hxB_min hsum_binary⟩⟩

/-- **Concrete lazy-exploration witness**: for `T = 2`, `i_0 = 10`, and `\theta_0 = -1`
(`u_0^* = U(-1) = 0`, where `i(0) = 0` and `i'(0) = 0`), the zero vector `x^* = 0` is a global
minimizer of `explorationObjective` for both `quadGaussianInfoFunc 0` and
`quadBinaryInfoFunc 0` and satisfies `IsLazyExcitation`. -/
theorem quad_lazy_witness :
    let u₀Star : ℝ := quadOptimalInput (-1)
    let xZero : Fin (2 - 1) → ℝ := 0
    IsLazyExcitation xZero ∧
    xZero ∈ feasibleExcitationSet 2 ∧
    IsMinOn (explorationObjective (quadGaussianInfoFunc u₀Star) 10 2)
      (feasibleExcitationSet 2) xZero ∧
    IsMinOn (explorationObjective (quadBinaryInfoFunc u₀Star) 10 2)
      (feasibleExcitationSet 2) xZero := by
  dsimp only
  set u₀Star : ℝ := quadOptimalInput (-1)
  have hu : u₀Star = 0 := by simp [u₀Star, quadOptimalInput_apply]
  refine ⟨fun _ ↦ rfl, fun _ ↦ le_refl 0, ?_, ?_⟩
  · intro x hx
    suffices h : (10 : ℝ)⁻¹ ≤ (10 + 3 * x 0 ^ 2)⁻¹ + x 0 by
      simpa [explorationObjective_apply, hu, quadGaussianInfoFunc_apply] using h
    have ha : 0 ≤ x 0 := hx 0
    set a : ℝ := x 0
    have hden : 0 < 10 + 3 * a ^ 2 := by positivity
    rw [← one_div, ← one_div, div_le_iff₀ (by norm_num), add_mul, one_div_mul_eq_div,
      ← sub_le_iff_le_add, le_div_iff₀ hden]
    nlinarith [sq_nonneg (a - 1 / 20)]
  · intro x hx
    suffices h : (10 : ℝ)⁻¹ ≤ (10 + x 0 ^ 2)⁻¹ + x 0 by
      simpa [explorationObjective_apply, hu, quadBinaryInfoFunc_apply] using h
    have ha : 0 ≤ x 0 := hx 0
    set a : ℝ := x 0
    have hden : 0 < 10 + a ^ 2 := by positivity
    rw [← one_div, ← one_div, div_le_iff₀ (by norm_num), add_mul, one_div_mul_eq_div,
      ← sub_le_iff_le_add, le_div_iff₀ hden]
    nlinarith [sq_nonneg (a - 1 / 20)]

/-! ### 5. Formalization Notes Counterexamples (`README.md#formalization-notes`) -/

/-- **Counterexample to the strict inequality after Assumption 2 (`main_cdc_latex.tex`, line 397,
unnumbered display)**: under Assumption 2 (`SatisfiesIncrementalInfoAssumptions I`), the
incremental information function `I(x, v) = x` is weakly increasing in `v`, so
`\tilde{\mathbb{I}}_1 = \mathbb{I}_0 + I(x_0, v_0)` equals `\mathbb{I}_0 + I(x_0, 0)` when
`x_0 = 0`, `v_0 = 1`, `I_0 = 1`, refuting strict `>`. -/
theorem erratum_eq14_strict_ineq_counterexample :
    let I : ℝ → ℝ → ℝ := fun x _ ↦ x
    let x : ℕ → ℝ := fun _ ↦ 0
    let v : ℕ → ℝ := fun _ ↦ 1
    SatisfiesIncrementalInfoAssumptions I ∧
    (∀ s, 0 ≤ x s) ∧
    (∀ s, 0 ≤ v s) ∧
    approxFisherInfo I 1 x v 1 = 1 + ∑ s ∈ Finset.range 1, I (x s) 0 ∧
    ¬ (1 + ∑ s ∈ Finset.range 1, I (x s) 0 < approxFisherInfo I 1 x v 1) := by
  refine ⟨?_, fun _ ↦ le_refl 0, fun _ ↦ zero_le_one, ?_, ?_⟩
  · rw [satisfiesIncrementalInfoAssumptions_iff]
    refine ⟨fun x hx _ _ ↦ hx, fun _ _ _ _ _ _ hle ↦ hle, ?_, fun _ _ _ _ _ _ _ ↦ le_refl _⟩
    intro _ _
    refine ⟨convex_Ici (0 : ℝ), fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp [smul_eq_mul]
  · simp [approxFisherInfo_apply]
  · simp [approxFisherInfo_apply]

/-- **Counterexample to the strict KKT multiplier inequality in Appendix B (`main_cdc_latex.tex`,
line 809, unnumbered display)**: for the constant information function `i(x) = 1` (which is
non-negative, monotonically increasing, convex, and differentiable on `[0, ∞)` with `i'(x) = 0`),
at `T = 3`, `i_0 = 1`, and minimizer `x^* = 0`, both `1 - ∑_{t=k}^{T-1} i'(x_k^*) / (...)^2` and
`1 - ∑_{t=1}^{T-1} i'(x_1^*) / (...)^2` equal `1`, refuting strict `>`. -/
theorem erratum_eq22_strict_ineq_counterexample :
    let i : ℝ → ℝ := fun _ ↦ 1
    let i' : ℝ → ℝ := fun _ ↦ 0
    let xStar : Fin (3 - 1) → ℝ := 0
    let k0 : Fin (3 - 1) := ⟨0, by decide⟩
    let k1 : Fin (3 - 1) := ⟨1, by decide⟩
    (∀ x ∈ Ici (0 : ℝ), 0 ≤ i x) ∧
    MonotoneOn i (Ici (0 : ℝ)) ∧
    ConvexOn ℝ (Ici (0 : ℝ)) i ∧
    (∀ x ∈ Ici (0 : ℝ), HasDerivAt i (i' x) x) ∧
    xStar ∈ feasibleExcitationSet 3 ∧
    IsMinOn (explorationObjective i 1 3) (feasibleExcitationSet 3) xStar ∧
    (1 - ∑ t ∈ Finset.univ.filter (k1 ≤ ·),
      i' (xStar k1) / (1 + ∑ s ∈ Finset.univ.filter (· ≤ t), i (xStar s)) ^ 2 =
     1 - ∑ t ∈ Finset.univ.filter (k0 ≤ ·),
      i' (xStar k0) / (1 + ∑ s ∈ Finset.univ.filter (· ≤ t), i (xStar s)) ^ 2) ∧
    ¬ (1 - ∑ t ∈ Finset.univ.filter (k0 ≤ ·),
        i' (xStar k0) / (1 + ∑ s ∈ Finset.univ.filter (· ≤ t), i (xStar s)) ^ 2 <
       1 - ∑ t ∈ Finset.univ.filter (k1 ≤ ·),
        i' (xStar k1) / (1 + ∑ s ∈ Finset.univ.filter (· ≤ t), i (xStar s)) ^ 2) := by
  refine ⟨fun _ _ ↦ zero_le_one, fun _ _ _ _ _ ↦ le_rfl,
    convexOn_const 1 (convex_Ici (0 : ℝ)), fun x _ ↦ hasDerivAt_const x (1 : ℝ),
    fun _ ↦ le_refl 0, ?_, ?_, ?_⟩
  · intro x hx
    simp only [explorationObjective_apply, Pi.zero_apply, Finset.sum_const, nsmul_zero]
    exact add_le_add_right (Finset.sum_nonneg fun t _ ↦ hx t) _
  · simp
  · simp

end Papers.arxiv_2403_15344
