module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananda Theertha Suresh, Andrew Thangaraj,
   Aditya Nanda Kishore Khandavally, "Rate of Model Collapse in Recursive Training",
   arXiv:2412.17646 (v1), https://arxiv.org/abs/2412.17646. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2412_17646.IteratedExp
public import Papers.arxiv_2412_17646.RecursiveTraining
public import TauCeti.MeasureTheory.MeasurableSpace.StdSimplex
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.Distributions.Multinomial.Basic
public import TauCeti.Probability.Distributions.Multinomial.Marginal
public import TauCeti.Probability.Distributions.Poisson.Measurability

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.BorelSpace.StdSimplex
import TauCeti.Probability.Distributions.Multinomial.Measurability
import TauCeti.Probability.Distributions.Multinomial.Sampling
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Discrete Distribution Recursive Training under Multinomial and Poisson Sampling

This module formalizes recursive training of discrete distributions over finite alphabets
`{0, ..., m - 1}` (`Fin m`) on the probability simplex `Convexity.StdSimplex ℝ≥0 (Fin m)`
under both fixed-size multinomial sampling and Poissonized sampling from `arXiv:2412.17646v1`,
proved under standard Lean axioms:

1. **Multinomial recursive training**: categorical sampling kernel `discreteSamplingKernel`,
   empirical maximum-likelihood estimator `discreteMLEstimator`, transition kernel
   `discreteTrainKernel`, Markov chain `discreteTrainChain`, exact multinomial one-step law,
   binomial coordinate marginals, coordinate martingale and almost sure convergence properties,
   `k`-step coordinate survival probability bounds, and expectation bounds for the distinct symbol
   count `distinctSymbolCount`.
2. **Poissonized discrete recursive training**: Poissonized categorical sampling identity,
   count-space Markov chain `poissonDiscreteCountChain` and rate-space Markov chain
   `poissonDiscreteProcess`, exact `k`-step survival probability formula and harmonic rate
   envelope, almost sure coordinate collapse to zero, exact expected distinct symbol count
   formula (with the missing minus sign inside `exp` restored), and a counterexample on the
   probability simplex demonstrating that the literal un-negated source formula is strictly
   negative and unequal to the true expectation.

## Main declarations
- `discreteSamplingKernel`, `empiricalCount`, `discreteMLEstimator`, `discreteTrainKernel`,
  `discreteTrainChain`, `discreteTrainChain_eq_recursiveTrainChain`.
- `discreteTrainKernel_eq_map_multinomialMeasure`, `map_weights_discreteTrainKernel`,
  `map_scaled_weights_discreteTrainKernel`.
- `martingale_weights_discreteTrainChain`, `ae_tendsto_weights_discreteTrainChain`.
- `discreteTrainChain_weights_eq_zero_bounds`, `discreteTrainChain_weights_ne_zero_bounds`.
- `distinctSymbolCount`, `integral_distinctSymbolCount`, `corollary_discrete_uniq_bounds`.
- `poissonDiscreteInitLaw`, `map_card_filter_poisson_categorical_eq_initLaw`.
- `poissonDiscreteCountKernel`, `poissonDiscreteCountChain`, `poissonDiscreteRateKernel`,
  `poissonDiscreteProcess`, `map_eval_poissonDiscreteProcess_eq_poissonCountChain`.
- `poissonDiscreteProcess_eval_eq_zero_real`, `poissonDiscreteProcess_eval_ne_zero_real`,
  `poissonDiscreteProcess_eval_ne_zero_bounds`, `collapsesToZeroAE_poissonDiscreteProcess`,
  `poissonCountChain_eval_ne_zero_real`.
- `poissonDistinctCount`, `poissonNormalizedWeights`, `corollary_poisson_discrete_uniq_eq`,
  `corollary_poissonCountChain_uniq_eq`, `poissonCountChain_dirac_uniq_eq`.
- `poisson_discrete_unnegated_formula_lt_zero_and_ne`,
  `exists_counterexample_poisson_discrete_unnegated`.

## Source correspondence
- `arXiv:2412.17646v1` (`content_arxiv.tex`):
  - `\label{sec:discrete_main}` (lines 256–282): `discreteSamplingKernel`, `discreteMLEstimator`,
    `discreteTrainKernel`, `discreteTrainChain`, `map_weights_discreteTrainKernel`,
    `map_scaled_weights_discreteTrainKernel`, `discreteTrainChain_weights_ne_zero_bounds`,
    `distinctSymbolCount`, `corollary_discrete_uniq_bounds`.
  - `\label{sec:poisson_discrete}` (lines 660–673): `poissonDiscreteInitLaw`,
    `map_card_filter_poisson_categorical_eq_initLaw`, `poissonDiscreteCountKernel`,
    `poissonDiscreteCountChain`, `poissonDiscreteRateKernel`, `poissonDiscreteProcess`,
    `poissonDiscreteProcess_eval_ne_zero_real`, `poissonCountChain_eval_ne_zero_real`,
    `collapsesToZeroAE_poissonDiscreteProcess`, `corollary_poisson_discrete_uniq_eq`,
    `corollary_poissonCountChain_uniq_eq`, `poissonCountChain_dirac_uniq_eq`.

## Formalization notes
- In `\label{sec:poisson_discrete}` (`content_arxiv.tex:670`), the displayed corollary writes
  `\sum_{i=1}^m (1 - \exp(n \cdot \theta_{0,i} \cdot g_k))`, omitting the minus sign inside the
  exponential from `\label{thm:poisson}` (`1 - \exp(-n \cdot \theta_{0,i} \cdot g_k)`). Without
  the minus sign, the right-hand side is strictly negative whenever `1 ≤ n` and `1 ≤ k`, whereas
  `\mathbb{E}[\mathrm{uniq}_k] > 0`; see `corollary_poisson_discrete_uniq_eq` for the sharp
  repaired identity and `poisson_discrete_unnegated_formula_lt_zero_and_ne` /
  `exists_counterexample_poisson_discrete_unnegated` for genuine-simplex counterexamples.
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2412_17646

/-! ### 1. Markov Kernel Iterate Helpers -/

private theorem comp_dirac_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (η : Kernel α β) (x : α) :
    η ∘ₘ Measure.dirac x = η x := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.bind_apply hs η.measurable.aemeasurable, lintegral_dirac' _ (η.measurable_coe hs)]

private theorem kernel_pow_succ_real_apply {Θ : Type*} [MeasurableSpace Θ]
    (κ : Kernel Θ Θ) [IsMarkovKernel κ] (j : ℕ) (θ : Θ) {s : Set Θ} (hs : MeasurableSet s) :
    ((κ ^ (j + 1)) θ).real s = ∫ θ', ((κ ^ j) θ').real s ∂κ θ := by
  have hm : AEMeasurable (fun θ' : Θ ↦ (κ ^ j) θ' s) (κ θ) :=
    ((κ ^ j).measurable_coe hs).aemeasurable
  have hlt : ∀ᵐ θ' ∂κ θ, (κ ^ j) θ' s < ⊤ :=
    Filter.Eventually.of_forall fun θ' ↦ measure_lt_top ((κ ^ j) θ') s
  change (((κ ^ j) ∘ₖ κ) θ s).toReal = ∫ θ', ((κ ^ j) θ' s).toReal ∂κ θ
  rw [Kernel.comp_apply' _ _ _ hs, integral_toReal hm hlt]

private theorem integrable_kernel_real_apply {Θ : Type*} [MeasurableSpace Θ]
    (η : Kernel Θ Θ) [IsMarkovKernel η] (μ : Measure Θ) [IsFiniteMeasure μ]
    {s : Set Θ} (hs : MeasurableSet s) :
    Integrable (fun θ' : Θ ↦ (η θ').real s) μ := by
  refine ⟨(η.measurable_coe hs).ennreal_toReal.aestronglyMeasurable, ?_⟩
  refine .of_bounded (C := 1) (Filter.Eventually.of_forall fun θ' ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  have hle1 : η θ' s ≤ 1 := (measure_mono (Set.subset_univ s)).trans_eq measure_univ
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle1)

/-- Measurability of coordinatewise coercion from `Fin m → ℕ` to `Fin m → ℝ≥0`. -/
theorem measurable_pi_natCast_nnreal {m : ℕ} :
    Measurable fun (cnt : Fin m → ℕ) (i : Fin m) ↦ (cnt i : ℝ≥0) :=
  measurable_pi_iff.mpr fun i ↦
    (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ≥0)).comp (measurable_pi_apply i)

/-! ### 2. Discrete Distribution Recursive Training under Multinomial Sampling -/

/-- Categorical sampling kernel mapping a simplex parameter `θ : StdSimplex ℝ≥0 (Fin m)` to the
categorical probability measure on `Fin m` with cell probabilities `θ.weights`. -/
def discreteSamplingKernel (m : ℕ) : Kernel (StdSimplex ℝ≥0 (Fin m)) (Fin m) where
  toFun θ := TauCeti.Probability.categoricalMeasure θ
  measurable' := TauCeti.Probability.measurable_categoricalMeasure

/-- Unapplied definition of `discreteSamplingKernel`. -/
theorem discreteSamplingKernel_def (m : ℕ) :
    discreteSamplingKernel m =
      ⟨fun θ ↦ TauCeti.Probability.categoricalMeasure θ,
        TauCeti.Probability.measurable_categoricalMeasure⟩ := by rfl

@[simp]
theorem discreteSamplingKernel_apply {m : ℕ} (θ : StdSimplex ℝ≥0 (Fin m)) :
    discreteSamplingKernel m θ = TauCeti.Probability.categoricalMeasure θ := by rfl

/-- `discreteSamplingKernel m` is a Markov kernel. -/
instance instIsMarkovKernelDiscreteSamplingKernel (m : ℕ) :
    IsMarkovKernel (discreteSamplingKernel m) :=
  ⟨fun θ ↦ TauCeti.Probability.isProbabilityMeasure_categoricalMeasure θ⟩

/-- Empirical symbol-count vector for an `n`-sample tuple `x : Fin n → Fin m`. -/
def empiricalCount {m n : ℕ} (x : Fin n → Fin m) : Fin m → ℕ :=
  fun i ↦ (Finset.univ.filter fun j : Fin n ↦ x j = i).card

/-- Unapplied definition of `empiricalCount`. -/
theorem empiricalCount_def {m n : ℕ} :
    empiricalCount (m := m) (n := n) =
      fun x i ↦ (Finset.univ.filter fun j : Fin n ↦ x j = i).card := by rfl

@[simp]
theorem empiricalCount_apply {m n : ℕ} (x : Fin n → Fin m) (i : Fin m) :
    empiricalCount x i = (Finset.univ.filter fun j : Fin n ↦ x j = i).card := by rfl

/-- Total empirical count across all symbols in `Fin m` equals the sample size `n`. -/
theorem sum_empiricalCount {m n : ℕ} (x : Fin n → Fin m) :
    ∑ i : Fin m, empiricalCount x i = n := by
  simp only [empiricalCount_apply, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

private theorem sum_empiricalCount_div_eq_one {m n : ℕ} (hn : 1 ≤ n) (x : Fin n → Fin m) :
    ∑ i : Fin m, (empiricalCount x i : ℝ≥0) / (n : ℝ≥0) = 1 := by
  have hn0 : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    ∑ i : Fin m, (empiricalCount x i : ℝ≥0) / (n : ℝ≥0)
      = (∑ i : Fin m, (empiricalCount x i : ℝ≥0)) / (n : ℝ≥0) := (Finset.sum_div _ _ _).symm
    _ = (n : ℝ≥0) / (n : ℝ≥0) := by
        exact_mod_cast congrArg (fun c : ℕ ↦ (c : ℝ≥0) / (n : ℝ≥0)) (sum_empiricalCount x)
    _ = 1 := div_self hn0

/-- Maximum-likelihood empirical distribution estimator on `Fin n → Fin m` valued in the
probability simplex `StdSimplex ℝ≥0 (Fin m)` for `1 ≤ n`. -/
def discreteMLEstimator {m n : ℕ} (hn : 1 ≤ n) (x : Fin n → Fin m) :
    StdSimplex ℝ≥0 (Fin m) where
  weights := Finsupp.equivFunOnFinite.symm fun i ↦ (empiricalCount x i : ℝ≥0) / (n : ℝ≥0)
  nonneg := by simp
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simpa using sum_empiricalCount_div_eq_one hn x

/-- Unapplied definition of `discreteMLEstimator`. -/
theorem discreteMLEstimator_def {m n : ℕ} (hn : 1 ≤ n) :
    discreteMLEstimator (m := m) hn = fun x ↦
      { weights := Finsupp.equivFunOnFinite.symm fun i ↦ (empiricalCount x i : ℝ≥0) / (n : ℝ≥0)
        nonneg := by simp
        total := by
          rw [Finsupp.sum_fintype _ _ (by simp)]
          simpa using sum_empiricalCount_div_eq_one hn x } := by rfl

@[simp]
theorem discreteMLEstimator_weights_apply {m n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → Fin m) (i : Fin m) :
    (discreteMLEstimator hn x).weights i = (empiricalCount x i : ℝ≥0) / (n : ℝ≥0) := by
  simp [discreteMLEstimator_def]

/-- Measurability of `discreteMLEstimator`. -/
theorem measurable_discreteMLEstimator {m n : ℕ} (hn : 1 ≤ n) :
    Measurable (discreteMLEstimator (m := m) hn) :=
  Measurable.of_discrete

/-- One-step transition kernel on `StdSimplex ℝ≥0 (Fin m)` for discrete recursive training with
`n` i.i.d. categorical samples per round (`1 ≤ n`). -/
def discreteTrainKernel {m n : ℕ} (hn : 1 ≤ n) :
    Kernel (StdSimplex ℝ≥0 (Fin m)) (StdSimplex ℝ≥0 (Fin m)) :=
  recursiveTrainKernel n (discreteSamplingKernel m)
    (discreteMLEstimator hn) (measurable_discreteMLEstimator hn)

/-- Unapplied definition of `discreteTrainKernel`. -/
theorem discreteTrainKernel_def {m n : ℕ} (hn : 1 ≤ n) :
    discreteTrainKernel (m := m) hn =
      recursiveTrainKernel n (discreteSamplingKernel m)
        (discreteMLEstimator hn) (measurable_discreteMLEstimator hn) := by rfl

/-- `discreteTrainKernel hn` is a Markov kernel. -/
instance instIsMarkovKernelDiscreteTrainKernel {m n : ℕ} (hn : 1 ≤ n) :
    IsMarkovKernel (discreteTrainKernel (m := m) hn) := by
  rw [discreteTrainKernel_def]
  infer_instance

@[simp]
theorem discreteTrainKernel_apply {m n : ℕ} (hn : 1 ≤ n) (θ : StdSimplex ℝ≥0 (Fin m)) :
    discreteTrainKernel hn θ =
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.categoricalMeasure θ).map
        (discreteMLEstimator hn) := by
  rw [discreteTrainKernel_def, recursiveTrainKernel_apply]
  simp

/-- Path law on `ℕ → StdSimplex ℝ≥0 (Fin m)` of the discrete distribution recursive training
process under multinomial sampling from initial law `ν`. -/
def discreteTrainChain {m n : ℕ} (hn : 1 ≤ n) (ν : Measure (StdSimplex ℝ≥0 (Fin m))) :
    Measure (ℕ → StdSimplex ℝ≥0 (Fin m)) :=
  TauCeti.Probability.markovChainLaw ν (discreteTrainKernel hn)

/-- Unapplied definition of `discreteTrainChain`. -/
theorem discreteTrainChain_def {m n : ℕ} (hn : 1 ≤ n) (ν : Measure (StdSimplex ℝ≥0 (Fin m))) :
    discreteTrainChain hn ν =
      TauCeti.Probability.markovChainLaw ν (discreteTrainKernel hn) := by rfl

/-- Compatibility of `discreteTrainChain` with the general `recursiveTrainChain` interface. -/
theorem discreteTrainChain_eq_recursiveTrainChain {m n : ℕ} (hn : 1 ≤ n)
    (ν : Measure (StdSimplex ℝ≥0 (Fin m))) :
    discreteTrainChain hn ν =
      recursiveTrainChain ν n (discreteSamplingKernel m)
        (discreteMLEstimator hn) (measurable_discreteMLEstimator hn) := by
  rw [recursiveTrainChain_def]
  rfl

/-- `discreteTrainChain hn ν` is a probability measure whenever `ν` is a probability measure. -/
instance instIsProbabilityMeasureDiscreteTrainChain {m n : ℕ} (hn : 1 ≤ n)
    (ν : Measure (StdSimplex ℝ≥0 (Fin m))) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (discreteTrainChain hn ν) := by
  rw [discreteTrainChain_def]
  infer_instance

/-- `discreteTrainChain hn ν` is a finite measure whenever `ν` is finite. -/
instance instIsFiniteMeasureDiscreteTrainChain {m n : ℕ} (hn : 1 ≤ n)
    (ν : Measure (StdSimplex ℝ≥0 (Fin m))) [IsFiniteMeasure ν] :
    IsFiniteMeasure (discreteTrainChain hn ν) := by
  rw [discreteTrainChain_def]
  infer_instance

/-- Homogeneous Markov property of `discreteTrainChain` with respect to `Filtration.piLE`. -/
theorem isMarkovChain_discreteTrainChain {m n : ℕ} (hn : 1 ≤ n)
    (ν : Measure (StdSimplex ℝ≥0 (Fin m))) [IsFiniteMeasure ν] :
    TauCeti.Probability.IsMarkovChain Filtration.piLE
      (fun k (ω : ℕ → StdSimplex ℝ≥0 (Fin m)) ↦ ω k)
      (discreteTrainKernel hn) (discreteTrainChain hn ν) := by
  rw [discreteTrainChain_def]
  exact TauCeti.Probability.isMarkovChain_markovChainLaw ν (discreteTrainKernel hn)

@[simp]
theorem map_eval_zero_discreteTrainChain {m n : ℕ} (hn : 1 ≤ n)
    (ν : Measure (StdSimplex ℝ≥0 (Fin m))) :
    (discreteTrainChain hn ν).map (fun ω ↦ ω 0) = ν := by
  rw [discreteTrainChain_def]
  exact TauCeti.Probability.markovChainLaw_map_eval_zero ν (discreteTrainKernel hn)

/-- Time-`k` marginal of `discreteTrainChain` equals `(discreteTrainKernel hn ^ k) ∘ₘ ν`. -/
theorem map_eval_discreteTrainChain {m n : ℕ} (hn : 1 ≤ n)
    (ν : Measure (StdSimplex ℝ≥0 (Fin m))) (k : ℕ) :
    (discreteTrainChain hn ν).map (fun ω ↦ ω k) =
      ((discreteTrainKernel hn ^ k : Kernel _ _) ∘ₘ ν) := by
  rw [discreteTrainChain_def]
  exact Measure.markovChainLaw_map_eval ν (discreteTrainKernel hn) k

/-! ### 3. Multinomial One-Step Law, Binomial Marginals, and Coordinate Martingales -/

private theorem measurable_weights_apply {m : ℕ} (i : Fin m) :
    Measurable fun θ : StdSimplex ℝ≥0 (Fin m) ↦ θ.weights i :=
  (measurable_pi_apply i).comp StdSimplex.measurable_toFun_comp_weights

private theorem measurable_real_weights_apply {m : ℕ} (i : Fin m) :
    Measurable fun θ : StdSimplex ℝ≥0 (Fin m) ↦ (θ.weights i : ℝ) :=
  (show Measurable ((↑) : ℝ≥0 → ℝ) by fun_prop).comp (measurable_weights_apply i)

private theorem weights_le_one {m : ℕ} (θ : StdSimplex ℝ≥0 (Fin m)) (i : Fin m) :
    θ.weights i ≤ 1 := by
  rw [← θ.total_of_fintype]
  exact Finset.single_le_sum (fun _ _ ↦ by simp) (Finset.mem_univ i)

/-- Pushing `n` i.i.d. categorical draws forward along `empiricalCount` yields the canonical
multinomial distribution `multinomialMeasure n θ`. -/
theorem map_empiricalCount_pi_categoricalMeasure {m n : ℕ} (θ : StdSimplex ℝ≥0 (Fin m)) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.categoricalMeasure θ).map empiricalCount =
      TauCeti.Probability.multinomialMeasure n θ := by
  have h := TauCeti.Probability.map_card_filter_pi_categoricalMeasure (J := Fin n) θ
  simpa only [empiricalCount_def, Fintype.card_fin] using h

/-- One step of `discreteTrainKernel` equals the pushforward of `multinomialMeasure n θ` by
dividing the count vector by `n` inside the simplex. -/
theorem discreteTrainKernel_eq_map_multinomialMeasure {m n : ℕ} (hn : 1 ≤ n)
    (θ : StdSimplex ℝ≥0 (Fin m)) :
    discreteTrainKernel hn θ =
      (TauCeti.Probability.multinomialMeasure n θ).map
        (fun cnt : Fin m → ℕ ↦ θ.extendWeights fun i ↦ (cnt i : ℝ≥0) / (n : ℝ≥0)) := by
  have hm_div_pi : Measurable fun (cnt : Fin m → ℕ) (i : Fin m) ↦ (cnt i : ℝ≥0) / (n : ℝ≥0) :=
    measurable_pi_iff.mpr fun i ↦
      (Measurable.of_discrete : Measurable fun c : ℕ ↦ (c : ℝ≥0) / (n : ℝ≥0)).comp
        (measurable_pi_apply i)
  have hm_ext : Measurable
      (fun cnt : Fin m → ℕ ↦ θ.extendWeights fun i ↦ (cnt i : ℝ≥0) / (n : ℝ≥0)) :=
    θ.measurable_extendWeights.comp hm_div_pi
  have hm_emp : Measurable (empiricalCount (m := m) (n := n)) := Measurable.of_discrete
  rw [discreteTrainKernel_apply, ← map_empiricalCount_pi_categoricalMeasure θ,
    Measure.map_map hm_ext hm_emp]
  congr 1
  ext x
  have hfun : (fun i : Fin m ↦ (empiricalCount x i : ℝ≥0) / (n : ℝ≥0)) =
      ((discreteMLEstimator hn x).weights : Fin m → ℝ≥0) := by
    ext i
    simp
  rw [Function.comp_apply, hfun, θ.extendWeights_weights]

/-- Coordinate marginal of `discreteTrainKernel`: given current parameter `θ`, the next-step
weight of symbol `i` has the law of `Binomial(n, θ_i) / n` in `ℝ≥0`. -/
theorem map_weights_discreteTrainKernel {m n : ℕ} (hn : 1 ≤ n)
    (θ : StdSimplex ℝ≥0 (Fin m)) (i : Fin m) :
    (discreteTrainKernel hn θ).map (fun θ' ↦ θ'.weights i) =
      (binomial n (θ.multinomialCellProbability i)).map
        (fun c : ℕ ↦ (c : ℝ≥0) / (n : ℝ≥0)) := by
  have hm_w : Measurable fun θ' : StdSimplex ℝ≥0 (Fin m) ↦ θ'.weights i :=
    measurable_weights_apply i
  have hm_ml : Measurable (discreteMLEstimator (m := m) hn) := measurable_discreteMLEstimator hn
  have hm_div : Measurable fun c : ℕ ↦ (c : ℝ≥0) / (n : ℝ≥0) := Measurable.of_discrete
  have hm_ev : Measurable fun cnt : Fin m → ℕ ↦ cnt i := measurable_pi_apply i
  have hm_emp : Measurable (empiricalCount (m := m) (n := n)) := Measurable.of_discrete
  rw [discreteTrainKernel_apply, Measure.map_map hm_w hm_ml,
    ← TauCeti.Probability.map_eval_multinomialMeasure n θ i,
    ← map_empiricalCount_pi_categoricalMeasure θ,
    Measure.map_map hm_div hm_ev, Measure.map_map (hm_div.comp hm_ev) hm_emp]
  rfl

/-- Scaled coordinate marginal of `discreteTrainKernel`: `n * Θ'_{i}` has law
`Binomial(ℝ, n, θ_i)`. -/
theorem map_scaled_weights_discreteTrainKernel {m n : ℕ} (hn : 1 ≤ n)
    (θ : StdSimplex ℝ≥0 (Fin m)) (i : Fin m) :
    (discreteTrainKernel hn θ).map (fun θ' ↦ (n : ℝ) * (θ'.weights i : ℝ)) =
      (binomial n (θ.multinomialCellProbability i)).map (Nat.cast : ℕ → ℝ) := by
  have hm_mul : Measurable fun w : ℝ≥0 ↦ (n : ℝ) * (w : ℝ) := by fun_prop
  have hm_w : Measurable fun θ' : StdSimplex ℝ≥0 (Fin m) ↦ θ'.weights i :=
    measurable_weights_apply i
  have hm_div : Measurable fun c : ℕ ↦ (c : ℝ≥0) / (n : ℝ≥0) := Measurable.of_discrete
  have hcomp : ((fun w : ℝ≥0 ↦ (n : ℝ) * (w : ℝ)) ∘ fun c : ℕ ↦ (c : ℝ≥0) / (n : ℝ≥0)) =
      (Nat.cast : ℕ → ℝ) := by
    ext c
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [NNReal.coe_div, mul_div_cancel₀ _ hn0]
  calc
    (discreteTrainKernel hn θ).map (fun θ' ↦ (n : ℝ) * (θ'.weights i : ℝ))
      = ((discreteTrainKernel hn θ).map (fun θ' ↦ θ'.weights i)).map
          (fun w : ℝ≥0 ↦ (n : ℝ) * (w : ℝ)) :=
        (Measure.map_map hm_mul hm_w).symm
    _ = ((binomial n (θ.multinomialCellProbability i)).map
          (fun c : ℕ ↦ (c : ℝ≥0) / (n : ℝ≥0))).map (fun w : ℝ≥0 ↦ (n : ℝ) * (w : ℝ)) := by
        rw [map_weights_discreteTrainKernel hn θ i]
    _ = (binomial n (θ.multinomialCellProbability i)).map (Nat.cast : ℕ → ℝ) := by
        rw [Measure.map_map hm_mul hm_div, hcomp]

/-- Integral of any bounded measurable function of `(n : ℝ) * (θ'.weights i : ℝ)` under one step
of `discreteTrainKernel` equals its binomial expectation. -/
theorem integral_scaled_weights_discreteTrainKernel {m n : ℕ} (hn : 1 ≤ n)
    (θ : StdSimplex ℝ≥0 (Fin m)) (i : Fin m) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ θ', g ((n : ℝ) * (θ'.weights i : ℝ)) ∂discreteTrainKernel hn θ =
      ∑ c ∈ Finset.range (n + 1),
        (n.choose c : ℝ) * (θ.weights i : ℝ) ^ c *
          (1 - (θ.weights i : ℝ)) ^ (n - c) * g (c : ℝ) := by
  have hm_sc : Measurable fun θ' : StdSimplex ℝ≥0 (Fin m) ↦ (n : ℝ) * (θ'.weights i : ℝ) :=
    measurable_const.mul (measurable_real_weights_apply i)
  have hm_cast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  calc
    ∫ θ', g ((n : ℝ) * (θ'.weights i : ℝ)) ∂discreteTrainKernel hn θ
      = ∫ x, g x ∂(discreteTrainKernel hn θ).map (fun θ' ↦ (n : ℝ) * (θ'.weights i : ℝ)) :=
        (integral_map hm_sc.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ x, g x ∂(binomial n (θ.multinomialCellProbability i)).map (Nat.cast : ℕ → ℝ) := by
        rw [map_scaled_weights_discreteTrainKernel hn θ i]
    _ = ∫ c : ℕ, g (c : ℝ) ∂binomial n (θ.multinomialCellProbability i) := by
        rw [integral_map hm_cast.aemeasurable hg.aestronglyMeasurable]
    _ = ∑ c ∈ Finset.range (n + 1),
          (n.choose c : ℝ) * (θ.weights i : ℝ) ^ c *
            (1 - (θ.weights i : ℝ)) ^ (n - c) * g (c : ℝ) := by
        rw [integral_binomial, Nat.range_succ_eq_Iic, StdSimplex.coe_multinomialCellProbability]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp [smul_eq_mul]

/-- Unbiasedness of each coordinate weight under `discreteTrainKernel`. -/
theorem integral_weights_discreteTrainKernel {m n : ℕ} (hn : 1 ≤ n)
    (θ : StdSimplex ℝ≥0 (Fin m)) (i : Fin m) :
    ∫ θ', (θ'.weights i : ℝ) ∂discreteTrainKernel hn θ = (θ.weights i : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlaw : HasLaw (fun θ' : StdSimplex ℝ≥0 (Fin m) ↦ (n : ℝ) * (θ'.weights i : ℝ))
      ((binomial n (θ.multinomialCellProbability i)).map (Nat.cast : ℕ → ℝ))
      (discreteTrainKernel hn θ) :=
    { aemeasurable := (measurable_const.mul (measurable_real_weights_apply i)).aemeasurable
      map_eq := map_scaled_weights_discreteTrainKernel hn θ i }
  have hmean : ∫ θ', (n : ℝ) * (θ'.weights i : ℝ) ∂discreteTrainKernel hn θ =
      (θ.weights i : ℝ) * (n : ℝ) := by
    simpa [StdSimplex.coe_multinomialCellProbability] using integral_of_hasLaw_binomial hlaw
  rw [integral_const_mul] at hmean
  exact mul_left_cancel₀ hn0 (by linarith)

/-- Each coordinate process `k ↦ ((ω k).weights i : ℝ)` is a martingale with respect to
`Filtration.piLE` under `discreteTrainChain hn ν`. -/
theorem martingale_weights_discreteTrainChain {m n : ℕ} (hn : 1 ≤ n)
    (ν : Measure (StdSimplex ℝ≥0 (Fin m))) [IsFiniteMeasure ν] (i : Fin m) :
    Martingale (fun k (ω : ℕ → StdSimplex ℝ≥0 (Fin m)) ↦ ((ω k).weights i : ℝ))
      Filtration.piLE (discreteTrainChain hn ν) := by
  rw [discreteTrainChain_def]
  exact martingale_of_kernel_unbiased (discreteTrainKernel hn) ν
    (measurable_real_weights_apply i)
    (fun θ ↦ NNReal.coe_nonneg _)
    ⟨1, fun θ ↦ by exact_mod_cast weights_le_one θ i⟩
    (fun θ ↦ integral_weights_discreteTrainKernel hn θ i)

/-- Every coordinate weight converges almost surely along sample paths of `discreteTrainChain`. -/
theorem ae_tendsto_weights_discreteTrainChain {m n : ℕ} (hn : 1 ≤ n)
    (ν : Measure (StdSimplex ℝ≥0 (Fin m))) [IsFiniteMeasure ν] (i : Fin m) :
    ∀ᵐ ω ∂discreteTrainChain hn ν,
      ∃ c : ℝ, Tendsto (fun k ↦ ((ω k).weights i : ℝ)) atTop (𝓝 c) := by
  rw [discreteTrainChain_def]
  exact ae_tendsto_of_kernel_unbiased (discreteTrainKernel hn) ν
    (measurable_real_weights_apply i)
    (fun θ ↦ NNReal.coe_nonneg _)
    ⟨1, fun θ ↦ by exact_mod_cast weights_le_one θ i⟩
    (fun θ ↦ integral_weights_discreteTrainKernel hn θ i)

/-! ### 4. Coordinate Survival Bounds and Distinct Symbol Count (Multinomial) -/

private theorem measurableSet_weights_eq_zero {m : ℕ} (i : Fin m) :
    MeasurableSet {θ : StdSimplex ℝ≥0 (Fin m) | θ.weights i = 0} :=
  (measurableSet_singleton (0 : ℝ≥0)).preimage (measurable_weights_apply i)

private theorem discreteTrainKernel_real_weights_eq_zero {m n : ℕ} (hn : 1 ≤ n)
    (θ : StdSimplex ℝ≥0 (Fin m)) (i : Fin m) :
    (discreteTrainKernel hn θ).real {θ' | θ'.weights i = 0} =
      (1 - (θ.weights i : ℝ)) ^ n := by
  have hn0 : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_w : Measurable fun θ' : StdSimplex ℝ≥0 (Fin m) ↦ θ'.weights i :=
    measurable_weights_apply i
  have hm_div : Measurable fun c : ℕ ↦ (c : ℝ≥0) / (n : ℝ≥0) := Measurable.of_discrete
  have hpre : (fun c : ℕ ↦ (c : ℝ≥0) / (n : ℝ≥0)) ⁻¹' {(0 : ℝ≥0)} = {(0 : ℕ)} := by
    ext c
    simp [div_eq_zero_iff, hn0]
  calc
    (discreteTrainKernel hn θ).real {θ' | θ'.weights i = 0}
      = ((discreteTrainKernel hn θ).map (fun θ' ↦ θ'.weights i)).real {0} :=
        (map_measureReal_apply hm_w (measurableSet_singleton 0)).symm
    _ = ((binomial n (θ.multinomialCellProbability i)).map
          (fun c : ℕ ↦ (c : ℝ≥0) / (n : ℝ≥0))).real {0} := by
        rw [map_weights_discreteTrainKernel hn θ i]
    _ = (binomial n (θ.multinomialCellProbability i)).real {0} := by
        rw [map_measureReal_apply hm_div (measurableSet_singleton 0), hpre]
    _ = (1 - (θ.weights i : ℝ)) ^ n := by
        rw [binomial_real_zero, StdSimplex.coe_multinomialCellProbability]

private theorem kernel_pow_weights_eq_zero_ind {m n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (θ : StdSimplex ℝ≥0 (Fin m)) (i : Fin m) :
    Real.exp (-((n : ℝ) * (θ.weights i : ℝ)) * gSeq k) *
        (1 - (((n : ℝ) * (θ.weights i : ℝ)) ^ 2 +
            (k : ℝ) * ((n : ℝ) * (θ.weights i : ℝ))) / (n : ℝ) *
          ∑ r ∈ Finset.Icc 1 k, gSeq r ^ 2) ≤
      ((discreteTrainKernel hn ^ k) θ).real {θ' | θ'.weights i = 0} ∧
    ((discreteTrainKernel hn ^ k) θ).real {θ' | θ'.weights i = 0} ≤
      Real.exp (-((n : ℝ) * (θ.weights i : ℝ)) * gSeq k) := by
  induction k, hk using Nat.le_induction generalizing θ with
  | base =>
    have hp0 : 0 ≤ (θ.weights i : ℝ) := NNReal.coe_nonneg _
    have hp1 : (θ.weights i : ℝ) ≤ 1 := by exact_mod_cast weights_le_one θ i
    have hn_pos : (0 : ℝ) < n := by positivity
    have hab := lemma_a_bound n hn hp0 hp1
    have hz : ((discreteTrainKernel hn ^ 1) θ).real {θ' | θ'.weights i = 0} =
        (1 - (θ.weights i : ℝ)) ^ n := by
      rw [pow_one, discreteTrainKernel_real_weights_eq_zero hn θ i]
    rw [hz, gSeq_one, mul_one, Finset.Icc_self, Finset.sum_singleton, gSeq_one, one_pow, mul_one,
      Nat.cast_one, one_mul]
    have hexp_eq : -(θ.weights i : ℝ) * (n : ℝ) = -((n : ℝ) * (θ.weights i : ℝ)) := by ring
    refine ⟨?_, by simpa [hexp_eq] using hab.2⟩
    have hquad_le : 1 - (((n : ℝ) * (θ.weights i : ℝ)) ^ 2 +
          (n : ℝ) * (θ.weights i : ℝ)) / (n : ℝ) ≤
        1 - (n : ℝ) * (θ.weights i : ℝ) ^ 2 := by
      have hid : (((n : ℝ) * (θ.weights i : ℝ)) ^ 2 +
            (n : ℝ) * (θ.weights i : ℝ)) / (n : ℝ) =
          (n : ℝ) * (θ.weights i : ℝ) ^ 2 + (θ.weights i : ℝ) := by
        field_simp
      rw [hid]
      linarith
    calc
      Real.exp (-((n : ℝ) * (θ.weights i : ℝ))) *
          (1 - (((n : ℝ) * (θ.weights i : ℝ)) ^ 2 +
            (n : ℝ) * (θ.weights i : ℝ)) / (n : ℝ))
        ≤ Real.exp (-((n : ℝ) * (θ.weights i : ℝ))) *
            (1 - (n : ℝ) * (θ.weights i : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hquad_le (Real.exp_pos _).le
      _ ≤ (1 - (θ.weights i : ℝ)) ^ n := by simpa [hexp_eq] using hab.1
  | succ j hj ih =>
    let S : ℝ := ∑ r ∈ Finset.Icc 1 j, gSeq r ^ 2
    let lam : ℝ := (n : ℝ) * (θ.weights i : ℝ)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlam0 : 0 ≤ lam := by dsimp [lam]; positivity
    have hlamn : lam ≤ n := by
      have hp1 : (θ.weights i : ℝ) ≤ 1 := by exact_mod_cast weights_le_one θ i
      dsimp [lam]
      nlinarith [show (0 : ℝ) ≤ n by positivity]
    have hlam_div : lam / (n : ℝ) = (θ.weights i : ℝ) := by
      dsimp [lam]
      exact mul_div_cancel_left₀ _ hn0
    have hs : MeasurableSet {θ' : StdSimplex ℝ≥0 (Fin m) | θ'.weights i = 0} :=
      measurableSet_weights_eq_zero i
    rw [kernel_pow_succ_real_apply (discreteTrainKernel hn) j θ hs]
    let gU : ℝ → ℝ := fun x ↦ Real.exp (-x * gSeq j)
    let gL : ℝ → ℝ := fun x ↦
      Real.exp (-x * gSeq j) * (1 - (x ^ 2 + (j : ℝ) * x) / (n : ℝ) * S)
    have hgU_meas : Measurable gU := by fun_prop
    have hgL_meas : Measurable gL := by fun_prop
    have hint_Z : Integrable
        (fun θ' : StdSimplex ℝ≥0 (Fin m) ↦
          ((discreteTrainKernel hn ^ j) θ').real {θ'' | θ''.weights i = 0})
        (discreteTrainKernel hn θ) :=
      integrable_kernel_real_apply (discreteTrainKernel hn ^ j) (discreteTrainKernel hn θ) hs
    have hint_U : Integrable
        (fun θ' : StdSimplex ℝ≥0 (Fin m) ↦ gU ((n : ℝ) * (θ'.weights i : ℝ)))
        (discreteTrainKernel hn θ) := by
      refine ⟨(hgU_meas.comp
          (measurable_const.mul (measurable_real_weights_apply i))).aestronglyMeasurable, ?_⟩
      refine .of_bounded (C := 1) (Filter.Eventually.of_forall fun θ' ↦ ?_)
      change ‖Real.exp (-((n : ℝ) * (θ'.weights i : ℝ)) * gSeq j)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (gSeq_nonneg j))
    have hint_L : Integrable
        (fun θ' : StdSimplex ℝ≥0 (Fin m) ↦ gL ((n : ℝ) * (θ'.weights i : ℝ)))
        (discreteTrainKernel hn θ) := by
      let C : ℝ := 1 + ((n : ℝ) ^ 2 + (j : ℝ) * (n : ℝ)) / (n : ℝ) * |S|
      refine ⟨(hgL_meas.comp
          (measurable_const.mul (measurable_real_weights_apply i))).aestronglyMeasurable, ?_⟩
      refine .of_bounded (C := C) (Filter.Eventually.of_forall fun θ' ↦ ?_)
      let x : ℝ := (n : ℝ) * (θ'.weights i : ℝ)
      have hx0 : 0 ≤ x := by dsimp [x]; positivity
      have hxn : x ≤ n := by
        have hp1 : (θ'.weights i : ℝ) ≤ 1 := by exact_mod_cast weights_le_one θ' i
        dsimp [x]
        nlinarith [show (0 : ℝ) ≤ n by positivity]
      have hexp1 : Real.exp (-x * gSeq j) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx0) (gSeq_nonneg j))
      have hfrac : |(x ^ 2 + (j : ℝ) * x) / (n : ℝ) * S| ≤
          ((n : ℝ) ^ 2 + (j : ℝ) * (n : ℝ)) / (n : ℝ) * |S| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg S)
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hsq : x ^ 2 ≤ (n : ℝ) ^ 2 := sq_le_sq' (by linarith) hxn
        have hlin : (j : ℝ) * x ≤ (j : ℝ) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hxn (Nat.cast_nonneg j)
        linarith
      change ‖Real.exp (-x * gSeq j) * (1 - (x ^ 2 + (j : ℝ) * x) / (n : ℝ) * S)‖ ≤ C
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
      have habs1 : |1 - (x ^ 2 + (j : ℝ) * x) / (n : ℝ) * S| ≤
          1 + |(x ^ 2 + (j : ℝ) * x) / (n : ℝ) * S| := by
        have hsub := abs_sub (1 : ℝ) ((x ^ 2 + (j : ℝ) * x) / (n : ℝ) * S)
        rwa [abs_one] at hsub
      calc
        Real.exp (-x * gSeq j) * |1 - (x ^ 2 + (j : ℝ) * x) / (n : ℝ) * S|
          ≤ 1 * (1 + |(x ^ 2 + (j : ℝ) * x) / (n : ℝ) * S|) :=
            mul_le_mul hexp1 habs1 (abs_nonneg _) zero_le_one
        _ ≤ C := by dsimp [C]; linarith
    constructor
    · have hlow := lemma_lower_lambda hn hj (c₁ := 1) (c₂ := (j : ℝ))
        le_rfl (Nat.cast_nonneg j) hlam0 hlamn
      have hlhs : Real.exp (-lam * gSeq (j + 1)) *
            (1 - (1 * lam ^ 2 + (1 + (j : ℝ)) * lam) / (n : ℝ) *
              ∑ r ∈ Finset.Icc 1 j.succ, gSeq r ^ 2) =
          Real.exp (-lam * gSeq (j + 1)) *
            (1 - (lam ^ 2 + ((j + 1 : ℕ) : ℝ) * lam) / (n : ℝ) *
              ∑ r ∈ Finset.Icc 1 (j + 1), gSeq r ^ 2) := by
        push_cast
        ring
      have hrhs : (∑ c ∈ Finset.range (n + 1),
            (n.choose c : ℝ) * (lam / (n : ℝ)) ^ c * (1 - lam / (n : ℝ)) ^ (n - c) *
              Real.exp (-(c : ℝ) * gSeq j) *
              (1 - (1 * (c : ℝ) ^ 2 + (j : ℝ) * (c : ℝ)) / (n : ℝ) *
                ∑ r ∈ Finset.Icc 1 j, gSeq r ^ 2)) =
          ∑ c ∈ Finset.range (n + 1),
            (n.choose c : ℝ) * (lam / (n : ℝ)) ^ c *
              (1 - lam / (n : ℝ)) ^ (n - c) * gL (c : ℝ) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        dsimp [gL, S]
        ring
      rw [hlhs, hrhs] at hlow
      calc
        Real.exp (-lam * gSeq (j + 1)) *
            (1 - (lam ^ 2 + ((j + 1 : ℕ) : ℝ) * lam) / (n : ℝ) *
              ∑ r ∈ Finset.Icc 1 (j + 1), gSeq r ^ 2)
          ≤ ∑ c ∈ Finset.range (n + 1),
              (n.choose c : ℝ) * (lam / (n : ℝ)) ^ c *
                (1 - lam / (n : ℝ)) ^ (n - c) * gL (c : ℝ) := hlow
        _ = ∫ θ', gL ((n : ℝ) * (θ'.weights i : ℝ)) ∂discreteTrainKernel hn θ := by
            rw [integral_scaled_weights_discreteTrainKernel hn θ i hgL_meas, hlam_div]
        _ ≤ ∫ θ', ((discreteTrainKernel hn ^ j) θ').real {θ'' | θ''.weights i = 0}
              ∂discreteTrainKernel hn θ :=
            integral_mono hint_L hint_Z fun θ' ↦ (ih θ').1
    · calc
        ∫ θ', ((discreteTrainKernel hn ^ j) θ').real {θ'' | θ''.weights i = 0}
            ∂discreteTrainKernel hn θ
          ≤ ∫ θ', gU ((n : ℝ) * (θ'.weights i : ℝ)) ∂discreteTrainKernel hn θ :=
            integral_mono hint_Z hint_U fun θ' ↦ (ih θ').2
        _ = ∑ c ∈ Finset.range (n + 1),
              (n.choose c : ℝ) * (lam / (n : ℝ)) ^ c *
                (1 - lam / (n : ℝ)) ^ (n - c) * gU (c : ℝ) := by
            rw [integral_scaled_weights_discreteTrainKernel hn θ i hgU_meas, hlam_div]
        _ ≤ Real.exp (-lam * gSeq (j + 1)) := by
            simpa [gU] using lemma_upper_lambda hn hj hlam0 hlamn

/-- Two-sided extinction probability bounds for symbol `i` at round `k ≥ 1` under
`discreteTrainChain hn (Measure.dirac θ₀)`. -/
theorem discreteTrainChain_weights_eq_zero_bounds {m n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (θ₀ : StdSimplex ℝ≥0 (Fin m)) (i : Fin m) :
    Real.exp (-(n : ℝ) * (θ₀.weights i : ℝ) * gSeq k) *
        max (1 - 3 * (n : ℝ) * (θ₀.weights i : ℝ) ^ 2 - 3 * (k : ℝ) * (θ₀.weights i : ℝ)) 0 ≤
      (discreteTrainChain hn (Measure.dirac θ₀)).real {ω | (ω k).weights i = 0} ∧
    (discreteTrainChain hn (Measure.dirac θ₀)).real {ω | (ω k).weights i = 0} ≤
      Real.exp (-(n : ℝ) * (θ₀.weights i : ℝ) * gSeq k) := by
  have hs : MeasurableSet {θ' : StdSimplex ℝ≥0 (Fin m) | θ'.weights i = 0} :=
    measurableSet_weights_eq_zero i
  have hm_ev : Measurable fun ω : ℕ → StdSimplex ℝ≥0 (Fin m) ↦ ω k := measurable_pi_apply k
  have heval : (discreteTrainChain hn (Measure.dirac θ₀)).real {ω | (ω k).weights i = 0} =
      ((discreteTrainKernel hn ^ k) θ₀).real {θ' | θ'.weights i = 0} := by
    calc
      (discreteTrainChain hn (Measure.dirac θ₀)).real {ω | (ω k).weights i = 0}
        = ((discreteTrainChain hn (Measure.dirac θ₀)).map (fun ω ↦ ω k)).real
            {θ' | θ'.weights i = 0} := (map_measureReal_apply hm_ev hs).symm
      _ = (((discreteTrainKernel hn ^ k : Kernel _ _) ∘ₘ Measure.dirac θ₀)).real
            {θ' | θ'.weights i = 0} := by rw [map_eval_discreteTrainChain]
      _ = ((discreteTrainKernel hn ^ k) θ₀).real {θ' | θ'.weights i = 0} := by
            rw [comp_dirac_eq]
  rw [heval]
  have hind := kernel_pow_weights_eq_zero_ind hn hk θ₀ i
  have hexp_eq : -((n : ℝ) * (θ₀.weights i : ℝ)) * gSeq k =
      -(n : ℝ) * (θ₀.weights i : ℝ) * gSeq k := by ring
  rw [hexp_eq] at hind
  refine ⟨?_, hind.2⟩
  rcases le_total (1 - 3 * (n : ℝ) * (θ₀.weights i : ℝ) ^ 2 -
      3 * (k : ℝ) * (θ₀.weights i : ℝ)) 0 with hneg | hpos
  · rw [max_eq_right hneg, mul_zero]
    exact measureReal_nonneg
  · rw [max_eq_left hpos]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum3 : ∑ r ∈ Finset.Icc 1 k, gSeq r ^ 2 ≤ 3 := sum_gSeq_sq_le_three k
    have hcoeff_nonneg : 0 ≤ (((n : ℝ) * (θ₀.weights i : ℝ)) ^ 2 +
        (k : ℝ) * ((n : ℝ) * (θ₀.weights i : ℝ))) / (n : ℝ) := by positivity
    have hprod_le : (((n : ℝ) * (θ₀.weights i : ℝ)) ^ 2 +
          (k : ℝ) * ((n : ℝ) * (θ₀.weights i : ℝ))) / (n : ℝ) *
          (∑ r ∈ Finset.Icc 1 k, gSeq r ^ 2) ≤
        3 * (n : ℝ) * (θ₀.weights i : ℝ) ^ 2 + 3 * (k : ℝ) * (θ₀.weights i : ℝ) := by
      calc
        (((n : ℝ) * (θ₀.weights i : ℝ)) ^ 2 +
            (k : ℝ) * ((n : ℝ) * (θ₀.weights i : ℝ))) / (n : ℝ) *
            (∑ r ∈ Finset.Icc 1 k, gSeq r ^ 2)
          ≤ (((n : ℝ) * (θ₀.weights i : ℝ)) ^ 2 +
              (k : ℝ) * ((n : ℝ) * (θ₀.weights i : ℝ))) / (n : ℝ) * 3 :=
            mul_le_mul_of_nonneg_left hsum3 hcoeff_nonneg
        _ = 3 * (n : ℝ) * (θ₀.weights i : ℝ) ^ 2 + 3 * (k : ℝ) * (θ₀.weights i : ℝ) := by
            field_simp
    refine (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le).trans hind.1

/-- Two-sided survival probability bounds for symbol `i` at round `k ≥ 1` under
`discreteTrainChain hn (Measure.dirac θ₀)`. -/
theorem discreteTrainChain_weights_ne_zero_bounds {m n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (θ₀ : StdSimplex ℝ≥0 (Fin m)) (i : Fin m) :
    1 - Real.exp (-(n : ℝ) * (θ₀.weights i : ℝ) * gSeq k) ≤
      (discreteTrainChain hn (Measure.dirac θ₀)).real {ω | (ω k).weights i ≠ 0} ∧
    (discreteTrainChain hn (Measure.dirac θ₀)).real {ω | (ω k).weights i ≠ 0} ≤
      1 - Real.exp (-(n : ℝ) * (θ₀.weights i : ℝ) * gSeq k) *
        max (1 - 3 * (n : ℝ) * (θ₀.weights i : ℝ) ^ 2 -
          3 * (k : ℝ) * (θ₀.weights i : ℝ)) 0 := by
  let P := discreteTrainChain hn (Measure.dirac θ₀)
  have hs0 : MeasurableSet {ω : ℕ → StdSimplex ℝ≥0 (Fin m) | (ω k).weights i = 0} :=
    (measurableSet_weights_eq_zero i).preimage (measurable_pi_apply k)
  have hcompl : {ω : ℕ → StdSimplex ℝ≥0 (Fin m) | (ω k).weights i ≠ 0} =
      {ω : ℕ → StdSimplex ℝ≥0 (Fin m) | (ω k).weights i = 0}ᶜ := rfl
  have hprob : P.real {ω | (ω k).weights i ≠ 0} = 1 - P.real {ω | (ω k).weights i = 0} := by
    rw [hcompl, probReal_compl_eq_one_sub hs0]
  have hb := discreteTrainChain_weights_eq_zero_bounds hn hk θ₀ i
  change 1 - _ ≤ P.real _ ∧ P.real _ ≤ _
  rw [hprob]
  exact ⟨by linarith [hb.2], by linarith [hb.1]⟩

/-- Number of distinct symbols with positive weight in `θ : StdSimplex ℝ≥0 (Fin m)`. -/
def distinctSymbolCount {m : ℕ} (θ : StdSimplex ℝ≥0 (Fin m)) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ θ.weights i ≠ 0).card

/-- Unapplied definition of `distinctSymbolCount`. -/
theorem distinctSymbolCount_def {m : ℕ} :
    distinctSymbolCount (m := m) =
      fun θ ↦ (Finset.univ.filter fun i : Fin m ↦ θ.weights i ≠ 0).card := by
  rfl

@[simp]
theorem distinctSymbolCount_apply {m : ℕ} (θ : StdSimplex ℝ≥0 (Fin m)) :
    distinctSymbolCount θ = (Finset.univ.filter fun i : Fin m ↦ θ.weights i ≠ 0).card := by
  rfl

/-- Real-valued indicator-sum representation of `distinctSymbolCount`. -/
theorem distinctSymbolCount_cast_eq_sum {m : ℕ} (θ : StdSimplex ℝ≥0 (Fin m)) :
    (distinctSymbolCount θ : ℝ) =
      ∑ i : Fin m, {θ' : StdSimplex ℝ≥0 (Fin m) | θ'.weights i ≠ 0}.indicator
        (fun _ ↦ (1 : ℝ)) θ := by
  rw [distinctSymbolCount_apply, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : θ.weights i ≠ 0 <;> simp [h]

/-- Expected number of distinct symbols at round `k` equals the sum of coordinate survival
probabilities. -/
theorem integral_distinctSymbolCount {m : ℕ}
    (P : Measure (ℕ → StdSimplex ℝ≥0 (Fin m))) [IsFiniteMeasure P] (k : ℕ) :
    ∫ ω, (distinctSymbolCount (ω k) : ℝ) ∂P =
      ∑ i : Fin m, P.real {ω | (ω k).weights i ≠ 0} := by
  have hfun : (fun ω : ℕ → StdSimplex ℝ≥0 (Fin m) ↦ (distinctSymbolCount (ω k) : ℝ)) =
      fun ω ↦ ∑ i : Fin m,
        {ω' : ℕ → StdSimplex ℝ≥0 (Fin m) | (ω' k).weights i ≠ 0}.indicator
          (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    rw [distinctSymbolCount_cast_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : (ω k).weights i ≠ 0 <;> simp [h]
  have hs : ∀ i : Fin m,
      MeasurableSet {ω : ℕ → StdSimplex ℝ≥0 (Fin m) | (ω k).weights i ≠ 0} :=
    fun i ↦ ((measurableSet_weights_eq_zero i).preimage (measurable_pi_apply k)).compl
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      Integrable
        (fun ω : ℕ → StdSimplex ℝ≥0 (Fin m) ↦
          {ω' | (ω' k).weights i ≠ 0}.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hs i)
  rw [hfun, integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_indicator_const _ (hs i), smul_eq_mul, mul_one]

/-- Two-sided expectation bounds for the number of distinct surviving symbols after `k` rounds
of discrete recursive training under multinomial sampling (`1 ≤ n`, `1 ≤ k`). -/
theorem corollary_discrete_uniq_bounds {m n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (θ₀ : StdSimplex ℝ≥0 (Fin m)) :
    ∑ i : Fin m, (1 - Real.exp (-(n : ℝ) * (θ₀.weights i : ℝ) * gSeq k)) ≤
      ∫ ω, (distinctSymbolCount (ω k) : ℝ) ∂discreteTrainChain hn (Measure.dirac θ₀) ∧
    ∫ ω, (distinctSymbolCount (ω k) : ℝ) ∂discreteTrainChain hn (Measure.dirac θ₀) ≤
      ∑ i : Fin m,
        (1 - Real.exp (-(n : ℝ) * (θ₀.weights i : ℝ) * gSeq k) *
          max (1 - 3 * (n : ℝ) * (θ₀.weights i : ℝ) ^ 2 -
            3 * (k : ℝ) * (θ₀.weights i : ℝ)) 0) := by
  rw [integral_distinctSymbolCount]
  exact ⟨Finset.sum_le_sum fun i _ ↦ (discreteTrainChain_weights_ne_zero_bounds hn hk θ₀ i).1,
    Finset.sum_le_sum fun i _ ↦ (discreteTrainChain_weights_ne_zero_bounds hn hk θ₀ i).2⟩

/-! ### 5. Discrete Distribution under Poisson Sampling -/

/-- Product Poisson count law `⨂ i : Fin m, Poisson(n * θ_{0,i})` generated in the first round
of `Poisson(n)` sampling from a discrete distribution `θ₀ : StdSimplex ℝ≥0 (Fin m)`. -/
def poissonDiscreteInitLaw {m : ℕ} (n : ℕ) (θ₀ : StdSimplex ℝ≥0 (Fin m)) :
    Measure (Fin m → ℕ) :=
  Measure.pi fun i : Fin m ↦ poissonMeasure ((n : ℝ≥0) * θ₀.weights i)

/-- Unapplied definition of `poissonDiscreteInitLaw`. -/
theorem poissonDiscreteInitLaw_def {m : ℕ} (n : ℕ) (θ₀ : StdSimplex ℝ≥0 (Fin m)) :
    poissonDiscreteInitLaw n θ₀ =
      Measure.pi fun i : Fin m ↦ poissonMeasure ((n : ℝ≥0) * θ₀.weights i) := by rfl

/-- `poissonDiscreteInitLaw n θ₀` is a probability measure. -/
instance instIsProbabilityMeasurePoissonDiscreteInitLaw {m : ℕ} (n : ℕ)
    (θ₀ : StdSimplex ℝ≥0 (Fin m)) :
    IsProbabilityMeasure (poissonDiscreteInitLaw n θ₀) := by
  rw [poissonDiscreteInitLaw_def]
  infer_instance

/-- Drawing a `Poisson(n)` sample count together with an independent stream of i.i.d. categorical
draws from `θ₀` produces independent `Poisson(n * θ_{0,i})` symbol counts
(`poissonDiscreteInitLaw`). -/
theorem map_card_filter_poisson_categorical_eq_initLaw {m : ℕ} (n : ℕ)
    (θ₀ : StdSimplex ℝ≥0 (Fin m)) :
    ((poissonMeasure (n : ℝ≥0)).prod
      (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure θ₀)).map
        (fun z i ↦ ((Finset.range z.1).filter fun j ↦ z.2 j = i).card) =
      poissonDiscreteInitLaw n θ₀ := by
  rw [poissonDiscreteInitLaw_def]
  exact TauCeti.Probability.map_card_filter_prod_poissonMeasure (n : ℝ≥0) θ₀

/-- Integer-count transition kernel `cnt ↦ ⨂ i : Fin m, Poisson(cnt i)` on `Fin m → ℕ` for
recursive Poisson sampling of a discrete distribution. -/
def poissonDiscreteCountKernel (m : ℕ) : Kernel (Fin m → ℕ) (Fin m → ℕ) where
  toFun cnt := Measure.pi fun i : Fin m ↦ poissonMeasure (cnt i : ℝ≥0)
  measurable' :=
    TauCeti.Probability.measurable_pi_poissonMeasure.comp measurable_pi_natCast_nnreal

/-- Unapplied definition of `poissonDiscreteCountKernel`. -/
theorem poissonDiscreteCountKernel_def (m : ℕ) :
    poissonDiscreteCountKernel m =
      ⟨fun cnt ↦ Measure.pi fun i : Fin m ↦ poissonMeasure (cnt i : ℝ≥0),
        TauCeti.Probability.measurable_pi_poissonMeasure.comp
          measurable_pi_natCast_nnreal⟩ := by rfl

@[simp]
theorem poissonDiscreteCountKernel_apply {m : ℕ} (cnt : Fin m → ℕ) :
    poissonDiscreteCountKernel m cnt =
      Measure.pi fun i : Fin m ↦ poissonMeasure (cnt i : ℝ≥0) := by rfl

/-- `poissonDiscreteCountKernel m` is a Markov kernel. -/
instance instIsMarkovKernelPoissonDiscreteCountKernel (m : ℕ) :
    IsMarkovKernel (poissonDiscreteCountKernel m) :=
  ⟨fun cnt ↦ by rw [poissonDiscreteCountKernel_apply]; infer_instance⟩

/-- Homogeneous Markov chain on `ℕ → Fin m → ℕ` driven by `poissonDiscreteCountKernel m` from
initial count distribution `ν`. -/
def poissonDiscreteCountChain {m : ℕ} (ν : Measure (Fin m → ℕ)) : Measure (ℕ → Fin m → ℕ) :=
  TauCeti.Probability.markovChainLaw ν (poissonDiscreteCountKernel m)

/-- Unapplied definition of `poissonDiscreteCountChain`. -/
theorem poissonDiscreteCountChain_def {m : ℕ} (ν : Measure (Fin m → ℕ)) :
    poissonDiscreteCountChain ν =
      TauCeti.Probability.markovChainLaw ν (poissonDiscreteCountKernel m) := by rfl

/-- `poissonDiscreteCountChain ν` is a probability measure whenever `ν` is a probability measure. -/
instance instIsProbabilityMeasurePoissonDiscreteCountChain {m : ℕ} (ν : Measure (Fin m → ℕ))
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (poissonDiscreteCountChain ν) := by
  rw [poissonDiscreteCountChain_def]
  infer_instance

/-- Nonnegative-rate transition kernel `r ↦ (⨂ i, Poisson(r i)).map Nat.cast` on `Fin m → ℝ≥0`,
allowing initialization at the deterministic rate vector `i ↦ n * θ₀.weights i` at step `0` so
that step `1` has law `poissonDiscreteInitLaw n θ₀` and steps `k ≥ 1` evolve via
`poissonDiscreteCountKernel m`. -/
def poissonDiscreteRateKernel (m : ℕ) : Kernel (Fin m → ℝ≥0) (Fin m → ℝ≥0) where
  toFun r := (Measure.pi fun i : Fin m ↦ poissonMeasure (r i)).map (fun cnt i ↦ (cnt i : ℝ≥0))
  measurable' :=
    (Measure.measurable_map _ measurable_pi_natCast_nnreal).comp
      TauCeti.Probability.measurable_pi_poissonMeasure

/-- Unapplied definition of `poissonDiscreteRateKernel`. -/
theorem poissonDiscreteRateKernel_def (m : ℕ) :
    poissonDiscreteRateKernel m =
      ⟨fun r ↦ (Measure.pi fun i : Fin m ↦ poissonMeasure (r i)).map (fun cnt i ↦ (cnt i : ℝ≥0)),
        (Measure.measurable_map _ measurable_pi_natCast_nnreal).comp
          TauCeti.Probability.measurable_pi_poissonMeasure⟩ := by rfl

@[simp]
theorem poissonDiscreteRateKernel_apply {m : ℕ} (r : Fin m → ℝ≥0) :
    poissonDiscreteRateKernel m r =
      (Measure.pi fun i : Fin m ↦ poissonMeasure (r i)).map
        (fun cnt i ↦ (cnt i : ℝ≥0)) := by rfl

/-- `poissonDiscreteRateKernel m` is a Markov kernel. -/
instance instIsMarkovKernelPoissonDiscreteRateKernel (m : ℕ) :
    IsMarkovKernel (poissonDiscreteRateKernel m) :=
  ⟨fun r ↦
    { measure_univ := by
        rw [poissonDiscreteRateKernel_apply,
          Measure.map_apply measurable_pi_natCast_nnreal MeasurableSet.univ,
          Set.preimage_univ, measure_univ] }⟩

/-- Path law on `ℕ → Fin m → ℝ≥0` of recursive Poisson sampling of a discrete distribution
`θ₀ : StdSimplex ℝ≥0 (Fin m)` with expected sample size `n`, initialized deterministically at
`i ↦ (n : ℝ≥0) * θ₀.weights i`. -/
def poissonDiscreteProcess {m : ℕ} (n : ℕ) (θ₀ : StdSimplex ℝ≥0 (Fin m)) :
    Measure (ℕ → Fin m → ℝ≥0) :=
  TauCeti.Probability.markovChainLaw
    (Measure.dirac fun i : Fin m ↦ (n : ℝ≥0) * θ₀.weights i)
    (poissonDiscreteRateKernel m)

/-- Unapplied definition of `poissonDiscreteProcess`. -/
theorem poissonDiscreteProcess_def {m : ℕ} (n : ℕ) (θ₀ : StdSimplex ℝ≥0 (Fin m)) :
    poissonDiscreteProcess n θ₀ =
      TauCeti.Probability.markovChainLaw
        (Measure.dirac fun i : Fin m ↦ (n : ℝ≥0) * θ₀.weights i)
        (poissonDiscreteRateKernel m) := by rfl

/-- `poissonDiscreteProcess n θ₀` is a probability measure. -/
instance instIsProbabilityMeasurePoissonDiscreteProcess {m : ℕ} (n : ℕ)
    (θ₀ : StdSimplex ℝ≥0 (Fin m)) :
    IsProbabilityMeasure (poissonDiscreteProcess n θ₀) := by
  rw [poissonDiscreteProcess_def]
  infer_instance

/-- Coordinate marginal of one step of `poissonDiscreteRateKernel m` is `Poisson(r i)` coerced to
`ℝ≥0`. -/
theorem map_eval_poissonDiscreteRateKernel {m : ℕ} (r : Fin m → ℝ≥0) (i : Fin m) :
    (poissonDiscreteRateKernel m r).map (fun r' ↦ r' i) =
      (poissonMeasure (r i)).map (Nat.cast : ℕ → ℝ≥0) := by
  have hm_ev : Measurable fun r' : Fin m → ℝ≥0 ↦ r' i := measurable_pi_apply i
  have hm_c : Measurable (Nat.cast : ℕ → ℝ≥0) := Measurable.of_discrete
  have hm_ev_nat : Measurable fun cnt : Fin m → ℕ ↦ cnt i := measurable_pi_apply i
  have hmp := measurePreserving_eval (fun j : Fin m ↦ poissonMeasure (r j)) i
  rw [poissonDiscreteRateKernel_apply, Measure.map_map hm_ev measurable_pi_natCast_nnreal]
  change (Measure.pi fun j : Fin m ↦ poissonMeasure (r j)).map
      ((Nat.cast : ℕ → ℝ≥0) ∘ Function.eval i) = _
  rw [← Measure.map_map hm_c hm_ev_nat, hmp.map_eq]

private theorem deterministic_comp_poissonCountKernel (m : ℕ) :
    Kernel.deterministic (fun (cnt : Fin m → ℕ) (i : Fin m) ↦ (cnt i : ℝ≥0))
        measurable_pi_natCast_nnreal ∘ₖ poissonDiscreteCountKernel m =
      poissonDiscreteRateKernel m ∘ₖ
        Kernel.deterministic (fun (cnt : Fin m → ℕ) (i : Fin m) ↦ (cnt i : ℝ≥0))
          measurable_pi_natCast_nnreal := by
  ext cnt : 1
  rw [Kernel.deterministic_comp_eq_map, Kernel.map_apply _ measurable_pi_natCast_nnreal,
    Kernel.comp_deterministic_eq_comap, Kernel.comap_apply,
    poissonDiscreteCountKernel_apply, poissonDiscreteRateKernel_apply]

/-- Exact equivalence between round `k ≥ 1` of `poissonDiscreteProcess n θ₀` and step `k - 1` of
the integer-count chain `poissonDiscreteCountChain (poissonDiscreteInitLaw n θ₀)`. -/
theorem map_eval_poissonDiscreteProcess_eq_poissonCountChain {m k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) (θ₀ : StdSimplex ℝ≥0 (Fin m)) :
    (poissonDiscreteProcess n θ₀).map (fun ω ↦ ω k) =
      ((poissonDiscreteCountChain (poissonDiscreteInitLaw n θ₀)).map (fun η ↦ η (k - 1))).map
        (fun cnt i ↦ (cnt i : ℝ≥0)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  let ιNat : (Fin m → ℕ) → (Fin m → ℝ≥0) := fun cnt i ↦ (cnt i : ℝ≥0)
  let e : Kernel (Fin m → ℕ) (Fin m → ℝ≥0) :=
    Kernel.deterministic ιNat measurable_pi_natCast_nnreal
  have hpow := Kernel.comp_pow_eq_pow_comp_of_comp_eq (deterministic_comp_poissonCountKernel m) d
  let r₀ : Fin m → ℝ≥0 := fun i ↦ (n : ℝ≥0) * θ₀.weights i
  have h1 : (poissonDiscreteRateKernel m) r₀ = e ∘ₘ poissonDiscreteInitLaw n θ₀ := by
    rw [poissonDiscreteRateKernel_apply, poissonDiscreteInitLaw_def,
      Measure.deterministic_comp_eq_map]
  rw [poissonDiscreteProcess_def, Measure.markovChainLaw_map_eval,
    poissonDiscreteCountChain_def, Measure.markovChainLaw_map_eval]
  calc
    ((poissonDiscreteRateKernel m ^ (d + 1) : Kernel _ _) ∘ₘ Measure.dirac r₀)
      = (poissonDiscreteRateKernel m ^ (d + 1)) r₀ := comp_dirac_eq _ _
    _ = (poissonDiscreteRateKernel m ^ d : Kernel _ _) ∘ₘ ((poissonDiscreteRateKernel m) r₀) := by
        change (((poissonDiscreteRateKernel m ^ d) ∘ₖ poissonDiscreteRateKernel m) r₀) = _
        rw [Kernel.comp_apply]
    _ = ((poissonDiscreteRateKernel m ^ d) ∘ₖ e) ∘ₘ poissonDiscreteInitLaw n θ₀ := by
        rw [h1, Measure.comp_assoc]
    _ = (e ∘ₖ (poissonDiscreteCountKernel m ^ d)) ∘ₘ poissonDiscreteInitLaw n θ₀ := by rw [← hpow]
    _ = (((poissonDiscreteCountKernel m ^ d : Kernel _ _) ∘ₘ
          poissonDiscreteInitLaw n θ₀)).map ιNat := by
        rw [← Measure.comp_assoc, Measure.deterministic_comp_eq_map]

/-! ### 6. Exact Survival Formula, Model Collapse, Repaired Corollary, and Counterexample -/

private theorem measurableSet_eval_rate_eq_zero {m : ℕ} (k : ℕ) (i : Fin m) :
    MeasurableSet {ω : ℕ → Fin m → ℝ≥0 | ω k i = 0} :=
  (measurableSet_singleton (0 : ℝ≥0)).preimage
    ((measurable_pi_apply i).comp (measurable_pi_apply k))

private theorem kernel_pow_poissonDiscreteRateKernel_eval_eq_zero {m k : ℕ} (hk : 1 ≤ k)
    (r : Fin m → ℝ≥0) (i : Fin m) :
    ((poissonDiscreteRateKernel m ^ k) r).real {r' | r' i = 0} =
      Real.exp (-(r i : ℝ) * gSeq k) := by
  induction k, hk using Nat.le_induction generalizing r with
  | base =>
    have hm_ev : Measurable fun r' : Fin m → ℝ≥0 ↦ r' i := measurable_pi_apply i
    have hm_c : Measurable (Nat.cast : ℕ → ℝ≥0) := Measurable.of_discrete
    have hpre : (Nat.cast : ℕ → ℝ≥0) ⁻¹' {(0 : ℝ≥0)} = {(0 : ℕ)} := by
      ext c
      simp
    rw [pow_one, gSeq_one, mul_one]
    calc
      (poissonDiscreteRateKernel m r).real {r' | r' i = 0}
        = ((poissonDiscreteRateKernel m r).map (fun r' ↦ r' i)).real {0} :=
          (map_measureReal_apply hm_ev (measurableSet_singleton 0)).symm
      _ = ((poissonMeasure (r i)).map (Nat.cast : ℕ → ℝ≥0)).real {0} := by
          rw [map_eval_poissonDiscreteRateKernel]
      _ = (poissonMeasure (r i)).real {0} := by
          rw [map_measureReal_apply hm_c (measurableSet_singleton 0), hpre]
      _ = Real.exp (-(r i : ℝ)) := TauCeti.Probability.poissonMeasure_real_singleton_zero (r i)
  | succ j hj ih =>
    have hs : MeasurableSet {r' : Fin m → ℝ≥0 | r' i = 0} :=
      (measurableSet_singleton (0 : ℝ≥0)).preimage (measurable_pi_apply i)
    rw [kernel_pow_succ_real_apply (poissonDiscreteRateKernel m) j r hs]
    simp_rw [ih]
    let f : ℝ≥0 → ℝ := fun w ↦ Real.exp (-(w : ℝ) * gSeq j)
    have hf : Measurable f := by fun_prop
    have hm_ev : Measurable fun r' : Fin m → ℝ≥0 ↦ r' i := measurable_pi_apply i
    have hm_c : Measurable (Nat.cast : ℕ → ℝ≥0) := Measurable.of_discrete
    calc
      ∫ r', f (r' i) ∂poissonDiscreteRateKernel m r
        = ∫ w, f w ∂(poissonDiscreteRateKernel m r).map (fun r' ↦ r' i) :=
          (integral_map hm_ev.aemeasurable hf.aestronglyMeasurable).symm
      _ = ∫ w, f w ∂(poissonMeasure (r i)).map (Nat.cast : ℕ → ℝ≥0) := by
          rw [map_eval_poissonDiscreteRateKernel]
      _ = ∫ c : ℕ, Real.exp (-(c : ℝ) * gSeq j) ∂poissonMeasure (r i) := by
          rw [integral_map hm_c.aemeasurable hf.aestronglyMeasurable]
          simp [f]
      _ = ∑' c : ℕ,
            (Real.exp (-(r i : ℝ)) * (r i : ℝ) ^ c / (c.factorial : ℝ)) *
              (Real.exp (-gSeq j)) ^ c := by
          rw [integral_poissonMeasure]
          refine tsum_congr fun c ↦ ?_
          have hpow : Real.exp (-(c : ℝ) * gSeq j) = (Real.exp (-gSeq j)) ^ c := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
          rw [smul_eq_mul, hpow]
      _ = Real.exp ((Real.exp (-gSeq j) - 1) * (r i : ℝ)) :=
          (TauCeti.Probability.hasSum_pow_poissonMeasure (r i) (Real.exp (-gSeq j))).tsum_eq
      _ = Real.exp (-(r i : ℝ) * gSeq (j + 1)) := by
          rw [gSeq_succ_of_pos hj]
          congr 1
          ring

/-- Exact extinction probability for symbol `i` at round `k ≥ 1` under
`poissonDiscreteProcess n θ₀`. -/
theorem poissonDiscreteProcess_eval_eq_zero_real {m k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (θ₀ : StdSimplex ℝ≥0 (Fin m)) (i : Fin m) :
    (poissonDiscreteProcess n θ₀).real {ω | ω k i = 0} =
      Real.exp (-(n : ℝ) * (θ₀.weights i : ℝ) * gSeq k) := by
  have hs : MeasurableSet {r' : Fin m → ℝ≥0 | r' i = 0} :=
    (measurableSet_singleton (0 : ℝ≥0)).preimage (measurable_pi_apply i)
  have hm_ev : Measurable fun ω : ℕ → Fin m → ℝ≥0 ↦ ω k := measurable_pi_apply k
  calc
    (poissonDiscreteProcess n θ₀).real {ω | ω k i = 0}
      = ((poissonDiscreteProcess n θ₀).map (fun ω ↦ ω k)).real {r' | r' i = 0} :=
        (map_measureReal_apply hm_ev hs).symm
    _ = ((poissonDiscreteRateKernel m ^ k) (fun j ↦ (n : ℝ≥0) * θ₀.weights j)).real
          {r' | r' i = 0} := by
        rw [poissonDiscreteProcess_def, Measure.markovChainLaw_map_eval, comp_dirac_eq]
    _ = Real.exp (-(n : ℝ) * (θ₀.weights i : ℝ) * gSeq k) := by
        rw [kernel_pow_poissonDiscreteRateKernel_eval_eq_zero hk]
        congr 1
        push_cast
        ring

/-- Exact survival probability for symbol `i` at round `k ≥ 1` under
`poissonDiscreteProcess n θ₀`. -/
theorem poissonDiscreteProcess_eval_ne_zero_real {m k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (θ₀ : StdSimplex ℝ≥0 (Fin m)) (i : Fin m) :
    (poissonDiscreteProcess n θ₀).real {ω | ω k i ≠ 0} =
      1 - Real.exp (-(n : ℝ) * (θ₀.weights i : ℝ) * gSeq k) := by
  have hs0 : MeasurableSet {ω : ℕ → Fin m → ℝ≥0 | ω k i = 0} :=
    measurableSet_eval_rate_eq_zero k i
  have hcompl : {ω : ℕ → Fin m → ℝ≥0 | ω k i ≠ 0} =
      {ω : ℕ → Fin m → ℝ≥0 | ω k i = 0}ᶜ := rfl
  rw [hcompl, probReal_compl_eq_one_sub hs0, poissonDiscreteProcess_eval_eq_zero_real hk]

/-- Harmonic rate envelope `[1 - exp(-n θ_{0,i} / k), 1 - exp(-3 n θ_{0,i} / k)]` for the
coordinate survival probability at round `k ≥ 1` under `poissonDiscreteProcess n θ₀`. -/
theorem poissonDiscreteProcess_eval_ne_zero_bounds {m k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (θ₀ : StdSimplex ℝ≥0 (Fin m)) (i : Fin m) :
    1 - Real.exp (-(n : ℝ) * (θ₀.weights i : ℝ) / (k : ℝ)) ≤
      (poissonDiscreteProcess n θ₀).real {ω | ω k i ≠ 0} ∧
    (poissonDiscreteProcess n θ₀).real {ω | ω k i ≠ 0} ≤
      1 - Real.exp (-3 * (n : ℝ) * (θ₀.weights i : ℝ) / (k : ℝ)) := by
  rw [poissonDiscreteProcess_eval_ne_zero_real hk]
  have hgk := lemma_poisson1 hk
  have hc : 0 ≤ (n : ℝ) * (θ₀.weights i : ℝ) := by positivity
  have h1 : -(n : ℝ) * (θ₀.weights i : ℝ) * gSeq k ≤
      -(n : ℝ) * (θ₀.weights i : ℝ) / (k : ℝ) := by
    calc
      -(n : ℝ) * (θ₀.weights i : ℝ) * gSeq k
        = -((n : ℝ) * (θ₀.weights i : ℝ) * gSeq k) := by ring
      _ ≤ -((n : ℝ) * (θ₀.weights i : ℝ) * (1 / (k : ℝ))) :=
          neg_le_neg (mul_le_mul_of_nonneg_left hgk.1 hc)
      _ = -(n : ℝ) * (θ₀.weights i : ℝ) / (k : ℝ) := by ring
  have h2 : -3 * (n : ℝ) * (θ₀.weights i : ℝ) / (k : ℝ) ≤
      -(n : ℝ) * (θ₀.weights i : ℝ) * gSeq k := by
    calc
      -3 * (n : ℝ) * (θ₀.weights i : ℝ) / (k : ℝ)
        = -((n : ℝ) * (θ₀.weights i : ℝ) * (3 / (k : ℝ))) := by ring
      _ ≤ -((n : ℝ) * (θ₀.weights i : ℝ) * gSeq k) :=
          neg_le_neg (mul_le_mul_of_nonneg_left hgk.2 hc)
      _ = -(n : ℝ) * (θ₀.weights i : ℝ) * gSeq k := by ring
  exact ⟨by linarith [Real.exp_le_exp.mpr h1], by linarith [Real.exp_le_exp.mpr h2]⟩

/-- Every symbol coordinate `k ↦ (ω k i : ℝ)` under `poissonDiscreteProcess n θ₀` collapses to
`0` almost surely as `k → ∞`. -/
theorem collapsesToZeroAE_poissonDiscreteProcess {m : ℕ} (n : ℕ)
    (θ₀ : StdSimplex ℝ≥0 (Fin m)) (i : Fin m) :
    CollapsesToZeroAE (poissonDiscreteProcess n θ₀) (fun k ω ↦ (ω k i : ℝ)) := by
  rw [collapsesToZeroAE_iff]
  let P := poissonDiscreteProcess n θ₀
  let κ := poissonDiscreteRateKernel m
  let r₀ : Fin m → ℝ≥0 := fun j ↦ (n : ℝ≥0) * θ₀.weights j
  have hzero_meas : MeasurableSet {r : Fin m → ℝ≥0 | r i = 0} :=
    (measurableSet_singleton (0 : ℝ≥0)).preimage (measurable_pi_apply i)
  -- Zero is an absorbing coordinate state.
  have habsorb : ∀ k : ℕ, ∀ᵐ ω ∂P, ω k i = 0 → ω (k + 1) i = 0 := by
    intro k
    let Sbad : Set ((Fin m → ℝ≥0) × (Fin m → ℝ≥0)) := {z | z.1 i = 0 ∧ z.2 i ≠ 0}
    have hSbad : MeasurableSet Sbad :=
      (hzero_meas.preimage measurable_fst).inter (hzero_meas.compl.preimage measurable_snd)
    have hpair : Measurable fun ω : ℕ → Fin m → ℝ≥0 ↦ (ω k, ω (k + 1)) :=
      (measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))
    have hnull : P {ω | ω k i = 0 ∧ ω (k + 1) i ≠ 0} = 0 := by
      have hpre : {ω : ℕ → Fin m → ℝ≥0 | ω k i = 0 ∧ ω (k + 1) i ≠ 0} =
          (fun ω ↦ (ω k, ω (k + 1))) ⁻¹' Sbad := rfl
      dsimp only [P]
      rw [hpre, ← Measure.map_apply hpair hSbad, poissonDiscreteProcess_def,
        TauCeti.Probability.markovChainLaw_map_pair_succ (Measure.dirac r₀) κ k,
        Measure.compProd_apply hSbad]
      refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hSbad)).mpr ?_
      refine Filter.Eventually.of_forall fun r ↦ ?_
      dsimp only
      rw [Pi.zero_apply]
      by_cases hr0 : r i = 0
      · have hf0 : Prod.mk r ⁻¹' Sbad = {r' : Fin m → ℝ≥0 | r' i ≠ 0} := by
          ext r'; simp [Sbad, hr0]
        rw [hf0]
        have hm_ev : Measurable fun r' : Fin m → ℝ≥0 ↦ r' i := measurable_pi_apply i
        have hm_c : Measurable (Nat.cast : ℕ → ℝ≥0) := Measurable.of_discrete
        have hpre0 : (fun r' : Fin m → ℝ≥0 ↦ r' i) ⁻¹' {(0 : ℝ≥0)}ᶜ =
            {r' : Fin m → ℝ≥0 | r' i ≠ 0} := rfl
        rw [← hpre0, ← Measure.map_apply hm_ev (measurableSet_singleton 0).compl]
        dsimp only [κ]
        rw [map_eval_poissonDiscreteRateKernel, hr0, TauCeti.Probability.poissonMeasure_zero,
          Measure.map_dirac' hm_c, Measure.dirac_apply' _ (measurableSet_singleton 0).compl]
        simp
      · have hfne : Prod.mk r ⁻¹' Sbad = ∅ := by
          ext r'; simp [Sbad, hr0]
        rw [hfne, measure_empty]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ω hω
    simpa [not_and, not_not] using hω
  -- Every sample path hits zero at some positive step almost surely.
  let B : Set (ℕ → Fin m → ℝ≥0) := ⋂ k : ℕ, {ω | ω (k + 1) i ≠ 0}
  have hB_zero : P B = 0 := by
    have hreal_le : ∀ k : ℕ,
        P.real B ≤ 1 - Real.exp (-3 * (n : ℝ) * (θ₀.weights i : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      intro k
      calc
        P.real B ≤ P.real {ω | ω (k + 1) i ≠ 0} :=
          measureReal_mono (Set.iInter_subset _ k)
        _ ≤ 1 - Real.exp (-3 * (n : ℝ) * (θ₀.weights i : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
          (poissonDiscreteProcess_eval_ne_zero_bounds (Nat.succ_pos k) n θ₀ i).2
    have htend_div : Tendsto
        (fun k : ℕ ↦ -3 * (n : ℝ) * (θ₀.weights i : ℝ) / ((k + 1 : ℕ) : ℝ))
        atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := -3 * (n : ℝ) * (θ₀.weights i : ℝ))).mul
          (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    have htend : Tendsto
        (fun k : ℕ ↦ 1 - Real.exp (-3 * (n : ℝ) * (θ₀.weights i : ℝ) / ((k + 1 : ℕ) : ℝ)))
        atTop (𝓝 0) := by
      rw [show (0 : ℝ) = 1 - Real.exp 0 by simp]
      exact (tendsto_const_nhds (x := (1 : ℝ))).sub
        (Real.continuous_exp.continuousAt.tendsto.comp htend_div)
    have hle0 : P.real B ≤ 0 := ge_of_tendsto htend (Filter.Eventually.of_forall hreal_le)
    have heq0 : (P B).toReal = 0 := le_antisymm hle0 ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff (P B)).mp heq0 |>.resolve_right (measure_ne_top P B)
  have hhit : ∀ᵐ ω ∂P, ∃ k : ℕ, ω (k + 1) i = 0 := by
    have hcomp : Bᶜ = {ω : ℕ → Fin m → ℝ≥0 | ∃ k : ℕ, ω (k + 1) i = 0} := by
      ext ω
      simp [B]
    have hae : ∀ᵐ ω ∂P, ω ∈ Bᶜ := compl_mem_ae_iff.mpr hB_zero
    rwa [hcomp] at hae
  filter_upwards [hhit, ae_all_iff.mpr habsorb] with ω ⟨k₀, hk₀⟩ hstab
  have hconst : ∀ k ≥ k₀ + 1, ω k i = 0 := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => exact hk₀
    | succ d ih =>
      exact hstab (k₀ + 1 + d) (ih (Nat.le_add_right _ d))
  refine tendsto_atTop_of_eventually_const (i₀ := k₀ + 1) fun k hk ↦ ?_
  simp [hconst k hk]

/-- Normalized empirical weights `r i / ∑ j, r j` associated with a nonnegative symbol-rate/count
vector `r : Fin m → ℝ≥0` (evaluating to `0` when all counts vanish). -/
def poissonNormalizedWeights {m : ℕ} (r : Fin m → ℝ≥0) (i : Fin m) : ℝ≥0 :=
  r i / ∑ j : Fin m, r j

/-- Unapplied definition of `poissonNormalizedWeights`. -/
theorem poissonNormalizedWeights_def {m : ℕ} :
    poissonNormalizedWeights (m := m) = fun r i ↦ r i / ∑ j : Fin m, r j := by
  rfl

@[simp]
theorem poissonNormalizedWeights_apply {m : ℕ} (r : Fin m → ℝ≥0) (i : Fin m) :
    poissonNormalizedWeights r i = r i / ∑ j : Fin m, r j := by
  rfl

/-- Normalized weight `poissonNormalizedWeights r i` is nonzero if and only if `r i ≠ 0`. -/
theorem poissonNormalizedWeights_ne_zero_iff {m : ℕ} (r : Fin m → ℝ≥0) (i : Fin m) :
    poissonNormalizedWeights r i ≠ 0 ↔ r i ≠ 0 := by
  rw [poissonNormalizedWeights_apply, div_ne_zero_iff]
  refine ⟨fun h ↦ h.1, fun hri ↦ ⟨hri, ?_⟩⟩
  have hle : r i ≤ ∑ j : Fin m, r j :=
    Finset.single_le_sum (fun _ _ ↦ by simp) (Finset.mem_univ i)
  exact ne_of_gt ((pos_iff_ne_zero.mpr hri).trans_le hle)

/-- Number of distinct symbols with nonzero count/rate in `r : Fin m → ℝ≥0` (equivalently with
nonzero normalized weight `poissonNormalizedWeights r i ≠ 0`). -/
def poissonDistinctCount {m : ℕ} (r : Fin m → ℝ≥0) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ r i ≠ 0).card

/-- Unapplied definition of `poissonDistinctCount`. -/
theorem poissonDistinctCount_def {m : ℕ} :
    poissonDistinctCount (m := m) =
      fun r ↦ (Finset.univ.filter fun i : Fin m ↦ r i ≠ 0).card := by
  rfl

@[simp]
theorem poissonDistinctCount_apply {m : ℕ} (r : Fin m → ℝ≥0) :
    poissonDistinctCount r = (Finset.univ.filter fun i : Fin m ↦ r i ≠ 0).card := by
  rfl

/-- `poissonDistinctCount` coincides with counting nonzero coordinates of
`poissonNormalizedWeights`. -/
theorem poissonDistinctCount_eq_filter_normalizedWeights {m : ℕ} (r : Fin m → ℝ≥0) :
    poissonDistinctCount r =
      (Finset.univ.filter fun i : Fin m ↦ poissonNormalizedWeights r i ≠ 0).card := by
  simp only [poissonDistinctCount_apply, poissonNormalizedWeights_ne_zero_iff]

/-- Number of distinct symbols with nonzero count in an integer count vector `cnt : Fin m → ℕ`. -/
def poissonNatDistinctCount {m : ℕ} (cnt : Fin m → ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ cnt i ≠ 0).card

/-- Unapplied definition of `poissonNatDistinctCount`. -/
theorem poissonNatDistinctCount_def {m : ℕ} :
    poissonNatDistinctCount (m := m) =
      fun cnt ↦ (Finset.univ.filter fun i : Fin m ↦ cnt i ≠ 0).card := by
  rfl

@[simp]
theorem poissonNatDistinctCount_apply {m : ℕ} (cnt : Fin m → ℕ) :
    poissonNatDistinctCount cnt = (Finset.univ.filter fun i : Fin m ↦ cnt i ≠ 0).card := by
  rfl

private theorem integral_poissonDistinctCount {m : ℕ}
    (P : Measure (ℕ → Fin m → ℝ≥0)) [IsFiniteMeasure P] (k : ℕ) :
    ∫ ω, (poissonDistinctCount (ω k) : ℝ) ∂P =
      ∑ i : Fin m, P.real {ω | ω k i ≠ 0} := by
  have hfun : (fun ω : ℕ → Fin m → ℝ≥0 ↦ (poissonDistinctCount (ω k) : ℝ)) =
      fun ω ↦ ∑ i : Fin m,
        {ω' : ℕ → Fin m → ℝ≥0 | ω' k i ≠ 0}.indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    rw [poissonDistinctCount_apply, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : ω k i ≠ 0 <;> simp [h]
  have hs : ∀ i : Fin m, MeasurableSet {ω : ℕ → Fin m → ℝ≥0 | ω k i ≠ 0} :=
    fun i ↦ (measurableSet_eval_rate_eq_zero k i).compl
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      Integrable
        (fun ω : ℕ → Fin m → ℝ≥0 ↦ {ω' | ω' k i ≠ 0}.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hs i)
  rw [hfun, integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_indicator_const _ (hs i), smul_eq_mul, mul_one]

/-- Repaired exact formula for the expected number of distinct surviving symbols after `k ≥ 1`
steps of discrete recursive training under `Poisson(n)` sampling, with the minus sign inside
`exp(-(n : ℝ) * (θ₀.weights i : ℝ) * gSeq k)` restored. -/
theorem corollary_poisson_discrete_uniq_eq {m k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (θ₀ : StdSimplex ℝ≥0 (Fin m)) :
    ∫ ω, (poissonDistinctCount (ω k) : ℝ) ∂poissonDiscreteProcess n θ₀ =
      ∑ i : Fin m, (1 - Real.exp (-(n : ℝ) * (θ₀.weights i : ℝ) * gSeq k)) := by
  rw [integral_poissonDistinctCount]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact poissonDiscreteProcess_eval_ne_zero_real hk n θ₀ i

/-- Equivalent exact expected distinct-count identity expressed directly on the integer-count
Markov chain `poissonDiscreteCountChain (poissonDiscreteInitLaw n θ₀)` at round `k ≥ 1`. -/
theorem corollary_poissonCountChain_uniq_eq {m k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (θ₀ : StdSimplex ℝ≥0 (Fin m)) :
    ∫ η, (poissonNatDistinctCount (η (k - 1)) : ℝ)
        ∂poissonDiscreteCountChain (poissonDiscreteInitLaw n θ₀) =
      ∑ i : Fin m, (1 - Real.exp (-(n : ℝ) * (θ₀.weights i : ℝ) * gSeq k)) := by
  rw [← corollary_poisson_discrete_uniq_eq hk n θ₀]
  have hm_ev1 : Measurable fun ω : ℕ → Fin m → ℝ≥0 ↦ ω k := measurable_pi_apply k
  have hm_ev2 : Measurable fun η : ℕ → Fin m → ℕ ↦ η (k - 1) := measurable_pi_apply (k - 1)
  have hm_ι : Measurable fun (cnt : Fin m → ℕ) (i : Fin m) ↦ (cnt i : ℝ≥0) :=
    measurable_pi_natCast_nnreal
  have hm_cnt : Measurable fun r : Fin m → ℝ≥0 ↦ (poissonDistinctCount r : ℝ) := by
    have hfun : (fun r : Fin m → ℝ≥0 ↦ (poissonDistinctCount r : ℝ)) =
        fun r ↦ ∑ i : Fin m, {r' : Fin m → ℝ≥0 | r' i ≠ 0}.indicator (fun _ ↦ (1 : ℝ)) r := by
      ext r
      rw [poissonDistinctCount_apply, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : r i ≠ 0 <;> simp [h]
    rw [hfun]
    refine Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator ?_
    exact ((measurableSet_singleton (0 : ℝ≥0)).preimage (measurable_pi_apply i)).compl
  calc
    ∫ η, (poissonNatDistinctCount (η (k - 1)) : ℝ)
        ∂poissonDiscreteCountChain (poissonDiscreteInitLaw n θ₀)
      = ∫ cnt, (poissonDistinctCount (fun i ↦ (cnt i : ℝ≥0)) : ℝ)
          ∂(poissonDiscreteCountChain (poissonDiscreteInitLaw n θ₀)).map (fun η ↦ η (k - 1)) := by
        have hcast : ∀ cnt : Fin m → ℕ,
            poissonNatDistinctCount cnt = poissonDistinctCount (fun i ↦ (cnt i : ℝ≥0)) := by
          intro cnt
          simp [poissonNatDistinctCount_apply, poissonDistinctCount_apply]
        simp_rw [hcast]
        exact (integral_map hm_ev2.aemeasurable (hm_cnt.comp hm_ι).aestronglyMeasurable).symm
    _ = ∫ r, (poissonDistinctCount r : ℝ)
          ∂((poissonDiscreteCountChain (poissonDiscreteInitLaw n θ₀)).map (fun η ↦ η (k - 1))).map
            (fun cnt i ↦ (cnt i : ℝ≥0)) :=
        (integral_map hm_ι.aemeasurable hm_cnt.aestronglyMeasurable).symm
    _ = ∫ r, (poissonDistinctCount r : ℝ) ∂(poissonDiscreteProcess n θ₀).map (fun ω ↦ ω k) := by
        rw [← map_eval_poissonDiscreteProcess_eq_poissonCountChain hk n θ₀]
    _ = ∫ ω, (poissonDistinctCount (ω k) : ℝ) ∂poissonDiscreteProcess n θ₀ :=
        integral_map hm_ev1.aemeasurable hm_cnt.aestronglyMeasurable

/-- Exact coordinate survival probability at step `k ≥ 1` for the integer-count chain
`poissonDiscreteCountChain (Measure.dirac n₀)` initialized at `n₀ : Fin m → ℕ`. -/
theorem poissonCountChain_eval_ne_zero_real {m k : ℕ} (hk : 1 ≤ k)
    (n₀ : Fin m → ℕ) (i : Fin m) :
    (poissonDiscreteCountChain (Measure.dirac n₀)).real {η | η k i ≠ 0} =
      1 - Real.exp (-(n₀ i : ℝ) * gSeq k) := by
  let ιNat : (Fin m → ℕ) → (Fin m → ℝ≥0) := fun cnt j ↦ (cnt j : ℝ≥0)
  have hm_ι : Measurable ιNat := measurable_pi_natCast_nnreal
  let e : Kernel (Fin m → ℕ) (Fin m → ℝ≥0) := Kernel.deterministic ιNat hm_ι
  have hpow := Kernel.comp_pow_eq_pow_comp_of_comp_eq (deterministic_comp_poissonCountKernel m) k
  have hmap_k : ((poissonDiscreteCountChain (Measure.dirac n₀)).map (fun η ↦ η k)).map ιNat =
      (poissonDiscreteRateKernel m ^ k) (ιNat n₀) := by
    calc
      ((poissonDiscreteCountChain (Measure.dirac n₀)).map (fun η ↦ η k)).map ιNat
        = e ∘ₘ ((poissonDiscreteCountChain (Measure.dirac n₀)).map (fun η ↦ η k)) := by
          rw [Measure.deterministic_comp_eq_map]
      _ = e ∘ₘ ((poissonDiscreteCountKernel m ^ k) n₀) := by
          rw [poissonDiscreteCountChain_def, Measure.markovChainLaw_map_eval, comp_dirac_eq]
      _ = (e ∘ₖ (poissonDiscreteCountKernel m ^ k)) n₀ := (Kernel.comp_apply _ _ _).symm
      _ = ((poissonDiscreteRateKernel m ^ k) ∘ₖ e) n₀ := by rw [hpow]
      _ = (poissonDiscreteRateKernel m ^ k) (ιNat n₀) := by
          rw [Kernel.comp_deterministic_eq_comap, Kernel.comap_apply]
  have hs_nat0 : MeasurableSet {η : ℕ → Fin m → ℕ | η k i = 0} :=
    (measurableSet_singleton 0).preimage ((measurable_pi_apply i).comp (measurable_pi_apply k))
  have hs_r0 : MeasurableSet {r : Fin m → ℝ≥0 | r i = 0} :=
    (measurableSet_singleton (0 : ℝ≥0)).preimage (measurable_pi_apply i)
  have hm_ev : Measurable fun η : ℕ → Fin m → ℕ ↦ η k := measurable_pi_apply k
  have hpre : ιNat ⁻¹' {r : Fin m → ℝ≥0 | r i = 0} = {cnt : Fin m → ℕ | cnt i = 0} := by
    ext cnt
    simp [ιNat]
  have hz : (poissonDiscreteCountChain (Measure.dirac n₀)).real {η | η k i = 0} =
      Real.exp (-(n₀ i : ℝ) * gSeq k) := by
    calc
      (poissonDiscreteCountChain (Measure.dirac n₀)).real {η | η k i = 0}
        = ((poissonDiscreteCountChain (Measure.dirac n₀)).map (fun η ↦ η k)).real
            {cnt | cnt i = 0} :=
          (map_measureReal_apply hm_ev ((measurableSet_singleton 0).preimage
            (measurable_pi_apply i))).symm
      _ = (((poissonDiscreteCountChain (Measure.dirac n₀)).map (fun η ↦ η k)).map ιNat).real
            {r | r i = 0} := by
          rw [map_measureReal_apply hm_ι hs_r0, hpre]
      _ = ((poissonDiscreteRateKernel m ^ k) (ιNat n₀)).real {r | r i = 0} := by rw [hmap_k]
      _ = Real.exp (-(n₀ i : ℝ) * gSeq k) := by
          simpa [ιNat] using kernel_pow_poissonDiscreteRateKernel_eval_eq_zero hk (ιNat n₀) i
  have hcompl : {η : ℕ → Fin m → ℕ | η k i ≠ 0} = {η : ℕ → Fin m → ℕ | η k i = 0}ᶜ := rfl
  rw [hcompl, probReal_compl_eq_one_sub hs_nat0, hz]

/-- Exact expected number of distinct surviving symbols at step `k ≥ 1` for the integer-count
chain `poissonDiscreteCountChain (Measure.dirac n₀)` initialized at `n₀ : Fin m → ℕ`. -/
theorem poissonCountChain_dirac_uniq_eq {m k : ℕ} (hk : 1 ≤ k) (n₀ : Fin m → ℕ) :
    ∫ η, (poissonNatDistinctCount (η k) : ℝ) ∂poissonDiscreteCountChain (Measure.dirac n₀) =
      ∑ i : Fin m, (1 - Real.exp (-(n₀ i : ℝ) * gSeq k)) := by
  let P := poissonDiscreteCountChain (Measure.dirac n₀)
  have hfun : (fun η : ℕ → Fin m → ℕ ↦ (poissonNatDistinctCount (η k) : ℝ)) =
      fun η ↦ ∑ i : Fin m, {η' : ℕ → Fin m → ℕ | η' k i ≠ 0}.indicator (fun _ ↦ (1 : ℝ)) η := by
    ext η
    rw [poissonNatDistinctCount_apply, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : η k i ≠ 0 <;> simp [h]
  have hs : ∀ i : Fin m, MeasurableSet {η : ℕ → Fin m → ℕ | η k i ≠ 0} := fun i ↦
    ((measurableSet_singleton 0).preimage
      ((measurable_pi_apply i).comp (measurable_pi_apply k))).compl
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      Integrable
        (fun η : ℕ → Fin m → ℕ ↦ {η' | η' k i ≠ 0}.indicator (fun _ ↦ (1 : ℝ)) η) P :=
    fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hs i)
  change ∫ η, (poissonNatDistinctCount (η k) : ℝ) ∂P = _
  rw [hfun, integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_indicator_const _ (hs i), smul_eq_mul, mul_one]
  exact poissonCountChain_eval_ne_zero_real hk n₀ i

/-- For every `1 ≤ n`, `1 ≤ k`, and `θ₀ : StdSimplex ℝ≥0 (Fin m)`, the un-negated sum
`∑ i, (1 - exp(n * θ_{0,i} * g_k))` is strictly negative, whereas the true expected distinct
count is strictly positive; hence the un-negated expression never equals the expectation. -/
theorem poisson_discrete_unnegated_formula_lt_zero_and_ne {m n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (θ₀ : StdSimplex ℝ≥0 (Fin m)) :
    (∑ i : Fin m, (1 - Real.exp ((n : ℝ) * (θ₀.weights i : ℝ) * gSeq k)) < 0) ∧
    (0 < ∫ ω, (poissonDistinctCount (ω k) : ℝ) ∂poissonDiscreteProcess n θ₀) ∧
    (∫ ω, (poissonDistinctCount (ω k) : ℝ) ∂poissonDiscreteProcess n θ₀ ≠
      ∑ i : Fin m, (1 - Real.exp ((n : ℝ) * (θ₀.weights i : ℝ) * gSeq k))) := by
  obtain ⟨i₀, hi₀⟩ := θ₀.support_weights_nonempty
  rw [Finsupp.mem_support_iff] at hi₀
  have hw_pos : 0 < (θ₀.weights i₀ : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hi₀
  have hn_pos : (0 : ℝ) < n := by positivity
  have hg_pos : 0 < gSeq k := gSeq_pos hk
  have hprod_pos : 0 < (n : ℝ) * (θ₀.weights i₀ : ℝ) * gSeq k := by positivity
  have hlt0 : ∑ i : Fin m, (1 - Real.exp ((n : ℝ) * (θ₀.weights i : ℝ) * gSeq k)) < 0 := by
    have hpos_neg : 0 < ∑ i : Fin m, (Real.exp ((n : ℝ) * (θ₀.weights i : ℝ) * gSeq k) - 1) := by
      refine Finset.sum_pos' ?_ ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · intro i _
        have hexp1 : 1 ≤ Real.exp ((n : ℝ) * (θ₀.weights i : ℝ) * gSeq k) :=
          Real.one_le_exp (by positivity)
        linarith
      · have hexp_gt : 1 < Real.exp ((n : ℝ) * (θ₀.weights i₀ : ℝ) * gSeq k) :=
          Real.one_lt_exp_iff.mpr hprod_pos
        linarith
    have hsum_neg : ∑ i : Fin m, (1 - Real.exp ((n : ℝ) * (θ₀.weights i : ℝ) * gSeq k)) =
        -∑ i : Fin m, (Real.exp ((n : ℝ) * (θ₀.weights i : ℝ) * gSeq k) - 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hgt0 : 0 < ∫ ω, (poissonDistinctCount (ω k) : ℝ) ∂poissonDiscreteProcess n θ₀ := by
    rw [corollary_poisson_discrete_uniq_eq hk n θ₀]
    refine Finset.sum_pos' ?_ ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · intro i _
      have hexp_le : Real.exp (-(n : ℝ) * (θ₀.weights i : ℝ) * gSeq k) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn_pos.le) (NNReal.coe_nonneg _))
            hg_pos.le)
      linarith
    · have hexp_lt : Real.exp (-(n : ℝ) * (θ₀.weights i₀ : ℝ) * gSeq k) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith)
      linarith
  exact ⟨hlt0, hgt0, ne_of_gt (hlt0.trans hgt0)⟩

/-- Concrete non-degenerate binary-alphabet counterexample (`m = 2`, uniform distribution
`θ₀ = (1/2, 1/2)`, `n = 1`, `k = 1`) witnessing that the un-negated sum
`∑ i, (1 - exp(n * θ_{0,i} * g_k))` disagrees with the true expected distinct count. -/
theorem exists_counterexample_poisson_discrete_unnegated :
    ∃ (m n k : ℕ) (θ₀ : StdSimplex ℝ≥0 (Fin m)),
      1 ≤ m ∧ 1 ≤ n ∧ 1 ≤ k ∧
      (∀ i : Fin m, 0 < θ₀.weights i) ∧
      ∫ ω, (poissonDistinctCount (ω k) : ℝ) ∂poissonDiscreteProcess n θ₀ ≠
        ∑ i : Fin m, (1 - Real.exp ((n : ℝ) * (θ₀.weights i : ℝ) * gSeq k)) := by
  let θ₀ : StdSimplex ℝ≥0 (Fin 2) :=
    { weights := Finsupp.equivFunOnFinite.symm fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0)
      nonneg := by simp
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        norm_num }
  refine ⟨2, 1, 1, θ₀, by omega, by omega, by omega, ?_, ?_⟩
  · intro i
    simp [θ₀]
  · exact (poisson_discrete_unnegated_formula_lt_zero_and_ne
      (n := 1) (k := 1) le_rfl le_rfl θ₀).2.2

end Papers.arxiv_2412_17646
