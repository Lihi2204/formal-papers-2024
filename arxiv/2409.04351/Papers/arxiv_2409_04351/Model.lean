module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunus Emre Demirci, Ali Devran Kara, Serdar
   Yüksel, "Refined Bounds on Near Optimality Finite Window Policies in POMDPs and Their
   Reinforcement Learning", arXiv:2409.04351, https://arxiv.org/abs/2409.04351v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.BoltzmannGibbs
public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# POMDP Model, Belief Reduction, and Probability Metrics

Formalizes the partially observable Markov decision process (POMDP) specification, the belief-MDP
reduction (prediction step, Bayesian filtering update, one-step observation distribution, and
expected stage cost), and the probability-measure convergence notions (total variation, bounded-
Lipschitz metric, Wasserstein-1 distance, and Dobrushin coefficient) used throughout the paper.

## Main declarations

- `Papers.«arxiv-2409-04351».POMDPModel`: POMDP with Markov state-transition kernel, Markov
  observation channel, and measurable stage-wise cost.
- `Papers.«arxiv-2409-04351».BeliefSpace`: belief space $\mathcal{Z} = \mathcal{P}(\mathbb{X})$.
- `Papers.«arxiv-2409-04351».initObsProb`, `Papers.«arxiv-2409-04351».bayesFilter0`,
  `Papers.«arxiv-2409-04351».beliefStep`, `Papers.«arxiv-2409-04351».predictorUpdate`,
  `Papers.«arxiv-2409-04351».obsProb`, `Papers.«arxiv-2409-04351».bayesFilter`,
  `Papers.«arxiv-2409-04351».beliefCost`: belief-MDP operators and exact Bayes product identity.
- `Papers.«arxiv-2409-04351».boundedLipschitzDist`, `Papers.«arxiv-2409-04351».wassersteinOneDist`,
  `Papers.«arxiv-2409-04351».dobrushinErgodicCoeff`: bounded-Lipschitz metric, Wasserstein-1
  metric, and Dobrushin coefficient $\delta(K) = 1 - \tau_{\mathrm{TV}}(K)$.

## Source correspondence

Labels refer to `Refined_Window_L.tex` (`arXiv:2409.04351v1`):
- Section 3.1 (`L347–397`): `POMDPModel`, `BeliefSpace`, `obsProb`, `bayesFilter`, `beliefCost`.
- Section 3.2 (`L409–422`): `bayesFilter0`, `predictorUpdate`.
- Equation `\label{BLD}` (`L550`): `boundedLipschitzDist`.
- Equation `\label{defkappanorm}` (`L561`): `wassersteinOneDist`.
- Definition `\label{Dobrushincoefficient}` (`L565`): `dobrushinErgodicCoeff`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_04351

/-! ### POMDP Specification and Belief Operators -/

/-- A discrete-time partially observable Markov decision process (POMDP) with hidden state space
`X`, observation space `Y`, and action space `U`, specified by a Markov transition kernel
$\mathcal{T}(\cdot \mid x, u)$, a Markov observation channel $Q(\cdot \mid x)$, and a measurable
stage-wise cost $c(x, u)$. -/
structure POMDPModel (X Y U : Type*) [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] where
  /-- Controlled state transition kernel $\mathcal{T}(\cdot \mid x, u)$. -/
  transKernel : Kernel (X × U) X
  /-- Markov property for the controlled state transition kernel. -/
  isMarkovKernel_trans : IsMarkovKernel transKernel
  /-- Observation channel $Q(\cdot \mid x)$. -/
  obsKernel : Kernel X Y
  /-- Markov property for the observation channel. -/
  isMarkovKernel_obs : IsMarkovKernel obsKernel
  /-- Stage-wise cost function $c : \mathbb{X} \times \mathbb{U} \to \mathbb{R}$. -/
  cost : X → U → ℝ
  /-- Joint measurability of the stage-wise cost function. -/
  measurable_cost : Measurable (Function.uncurry cost)

instance instIsMarkovKernelPOMDPTrans {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (m : POMDPModel X Y U) : IsMarkovKernel m.transKernel :=
  m.isMarkovKernel_trans

instance instIsMarkovKernelPOMDPObs {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (m : POMDPModel X Y U) : IsMarkovKernel m.obsKernel :=
  m.isMarkovKernel_obs

/-- The belief space $\mathcal{Z} = \mathcal{P}(\mathbb{X})$ of Borel probability measures on
`X`. -/
abbrev BeliefSpace (X : Type*) [MeasurableSpace X] := ProbabilityMeasure X

section BeliefOperators

variable {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]

/-- Action-sliced state transition kernel
$\mathcal{T}_u(\cdot \mid x) = \mathcal{T}(\cdot \mid x, u)$. -/
noncomputable def actionKernel (m : POMDPModel X Y U) (u : U) : Kernel X X :=
  m.transKernel.comap (fun x ↦ (x, u)) (measurable_id.prodMk measurable_const)

instance instIsMarkovKernelActionKernel (m : POMDPModel X Y U) (u : U) :
    IsMarkovKernel (actionKernel m u) := by
  unfold actionKernel
  infer_instance

/-- Definitional unfolding of `actionKernel`. -/
lemma actionKernel_def (m : POMDPModel X Y U) (u : U) :
    actionKernel m u = m.transKernel.comap (fun x ↦ (x, u))
      (measurable_id.prodMk measurable_const) := rfl

/-- Evaluation of `actionKernel` at a state `x`. -/
@[simp] lemma actionKernel_apply (m : POMDPModel X Y U) (u : U) (x : X) :
    actionKernel m u x = m.transKernel (x, u) := rfl

/-- Observation likelihood $x \mapsto Q(\{y\} \mid x)$ as a bounded measurable potential. -/
noncomputable def obsLikelihood (m : POMDPModel X Y U) (y : Y) (x : X) : ℝ :=
  (m.obsKernel x).real {y}

/-- Definitional unfolding of `obsLikelihood`. -/
lemma obsLikelihood_def (m : POMDPModel X Y U) (y : Y) :
    obsLikelihood m y = fun x ↦ (m.obsKernel x).real {y} := rfl

/-- Evaluation of `obsLikelihood`. -/
@[simp] lemma obsLikelihood_apply (m : POMDPModel X Y U) (y : Y) (x : X) :
    obsLikelihood m y x = (m.obsKernel x).real {y} := rfl

lemma obsLikelihood_nonneg (m : POMDPModel X Y U) (y : Y) (x : X) :
    0 ≤ obsLikelihood m y x :=
  measureReal_nonneg

lemma obsLikelihood_le_one (m : POMDPModel X Y U) (y : Y) (x : X) :
    obsLikelihood m y x ≤ 1 := by
  rw [obsLikelihood_apply, measureReal_def]
  exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

lemma measurable_obsLikelihood [MeasurableSingletonClass Y] (m : POMDPModel X Y U) (y : Y) :
    Measurable (obsLikelihood m y) := by
  have hmeas : Measurable fun x : X ↦ m.obsKernel x {y} :=
    Kernel.measurable_coe m.obsKernel (measurableSet_singleton y)
  exact hmeas.ennreal_toReal

lemma isBoundedMeasurable_obsLikelihood [MeasurableSingletonClass Y]
    (m : POMDPModel X Y U) (y : Y) :
    IsBoundedMeasurable (obsLikelihood m y) :=
  ⟨measurable_obsLikelihood m y, 1, fun x ↦ by
    rw [abs_of_nonneg (obsLikelihood_nonneg m y x)]
    exact obsLikelihood_le_one m y x⟩

lemma integrable_obsLikelihood [MeasurableSingletonClass Y]
    (m : POMDPModel X Y U) (z : BeliefSpace X) (y : Y) :
    Integrable (obsLikelihood m y) (z : Measure X) :=
  Integrable.of_bound (measurable_obsLikelihood m y).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (obsLikelihood_nonneg m y x)]
      exact obsLikelihood_le_one m y x)

/-- Marginal probability $\int_{\mathbb{X}} Q(\{y\} \mid x)\, z(dx)$ of observing `y` under
prior `z`. -/
noncomputable def initObsProb (m : POMDPModel X Y U) (z : BeliefSpace X) (y : Y) : ℝ :=
  measureEval (z : Measure X) (obsLikelihood m y)

/-- Definitional unfolding of `initObsProb`. -/
lemma initObsProb_def (m : POMDPModel X Y U) (z : BeliefSpace X) (y : Y) :
    initObsProb m z y = measureEval (z : Measure X) (obsLikelihood m y) := rfl

lemma initObsProb_nonneg (m : POMDPModel X Y U) (z : BeliefSpace X) (y : Y) :
    0 ≤ initObsProb m z y := by
  rw [initObsProb_def, measureEval_apply]
  exact integral_nonneg (obsLikelihood_nonneg m y)

lemma sum_initObsProb [Fintype Y] [MeasurableSingletonClass Y]
    (m : POMDPModel X Y U) (z : BeliefSpace X) :
    ∑ y : Y, initObsProb m z y = 1 := by
  have hint : ∀ y : Y, Integrable (obsLikelihood m y) (z : Measure X) :=
    integrable_obsLikelihood m z
  have hsum_int : ∀ s : Finset Y,
      Integrable (fun x ↦ ∑ y ∈ s, obsLikelihood m y x) (z : Measure X) ∧
        ∑ y ∈ s, ∫ x, obsLikelihood m y x ∂(z : Measure X) =
          ∫ x, ∑ y ∈ s, obsLikelihood m y x ∂(z : Measure X) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
        refine ⟨integrable_zero _ _ _, by simp⟩
    | @insert a s ha ih =>
        have hcongr : (fun x ↦ ∑ y ∈ insert a s, obsLikelihood m y x) =
            fun x ↦ obsLikelihood m a x + ∑ y ∈ s, obsLikelihood m y x := by
          ext x; exact Finset.sum_insert ha
        refine ⟨?_, ?_⟩
        · rw [hcongr]
          exact (hint a).add ih.1
        · rw [Finset.sum_insert ha, ih.2, ← integral_add (hint a) ih.1]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          exact congrFun hcongr.symm x
  have hsum_fn : (fun x ↦ ∑ y : Y, obsLikelihood m y x) = fun _ ↦ (1 : ℝ) := by
    ext x
    have hunion := measureReal_biUnion_finset (μ := m.obsKernel x)
      (s := (Finset.univ : Finset Y)) (f := fun y : Y ↦ ({y} : Set Y))
      (fun y _ y' _ hyy' ↦ disjoint_singleton.mpr hyy')
      (fun y _ ↦ measurableSet_singleton y)
      (fun y _ ↦ measure_ne_top (m.obsKernel x) {y})
    have huniv : (⋃ b ∈ (Finset.univ : Finset Y), ({b} : Set Y)) = Set.univ := by
      ext y; simp
    rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one] at hunion
    exact hunion.symm
  calc
    ∑ y : Y, initObsProb m z y
        = ∑ y : Y, ∫ x, obsLikelihood m y x ∂(z : Measure X) := by
            simp only [initObsProb_def, measureEval_apply]
    _ = ∫ x, ∑ y : Y, obsLikelihood m y x ∂(z : Measure X) := (hsum_int Finset.univ).2
    _ = ∫ _ : X, (1 : ℝ) ∂(z : Measure X) := by simp only [hsum_fn]
    _ = 1 := by simp

/-- Initial Bayesian measurement update $P^z(X_0 \in \cdot \mid Y_0 = y)$, defaulting to `z` when
`initObsProb m z y = 0`. -/
noncomputable def bayesFilter0 [MeasurableSingletonClass Y]
    (m : POMDPModel X Y U) (z : BeliefSpace X) (y : Y) : BeliefSpace X :=
  if h : 0 < initObsProb m z y then
    have : IsProbabilityMeasure (boltzmannGibbs (obsLikelihood m y) (z : Measure X)) :=
      isProbabilityMeasure_boltzmannGibbs (obsLikelihood_nonneg m y)
        (integrable_obsLikelihood m z y) h
    ⟨boltzmannGibbs (obsLikelihood m y) (z : Measure X), inferInstance⟩
  else z

/-- Definitional unfolding of `bayesFilter0`. -/
lemma bayesFilter0_def [MeasurableSingletonClass Y]
    (m : POMDPModel X Y U) (z : BeliefSpace X) (y : Y) :
    bayesFilter0 m z y =
      if h : 0 < initObsProb m z y then
        have : IsProbabilityMeasure (boltzmannGibbs (obsLikelihood m y) (z : Measure X)) :=
          isProbabilityMeasure_boltzmannGibbs (obsLikelihood_nonneg m y)
            (integrable_obsLikelihood m z y) h
        ⟨boltzmannGibbs (obsLikelihood m y) (z : Measure X), inferInstance⟩
      else z := rfl

/-- Underlying measure of `bayesFilter0` when `0 < initObsProb m z y`. -/
lemma bayesFilter0_coe_of_pos [MeasurableSingletonClass Y]
    {m : POMDPModel X Y U} {z : BeliefSpace X} {y : Y} (h : 0 < initObsProb m z y) :
    ((bayesFilter0 m z y : BeliefSpace X) : Measure X) =
      boltzmannGibbs (obsLikelihood m y) (z : Measure X) := by
  simp only [bayesFilter0_def, h, ↓reduceDIte, ProbabilityMeasure.coe_mk]

/-- Unconditional Bayes product identity for `bayesFilter0`:
$\mathbb{P}^z(X_0 \in A \mid Y_0 = y)\,\mathbb{P}^z(Y_0 = y) = \int_A Q(\{y\} \mid x)\,z(dx)$
for every measurable set $A \subseteq \mathbb{X}$ and every $y \in \mathbb{Y}$. -/
theorem bayesFilter0_measureReal_mul_initObsProb [MeasurableSingletonClass Y]
    (m : POMDPModel X Y U) (z : BeliefSpace X) (y : Y) {A : Set X} (hA : MeasurableSet A) :
    ((bayesFilter0 m z y : BeliefSpace X) : Measure X).real A * initObsProb m z y =
      ∫ x in A, obsLikelihood m y x ∂(z : Measure X) := by
  by_cases hpos : 0 < initObsProb m z y
  · rw [bayesFilter0_coe_of_pos hpos,
      boltzmannGibbs_measureReal_apply (obsLikelihood_nonneg m y)
        (integrable_obsLikelihood m z y) hpos hA,
      initObsProb_def, div_mul_cancel₀ _ (by rw [← initObsProb_def]; exact hpos.ne')]
  · have hzero : initObsProb m z y = 0 :=
      le_antisymm (not_lt.mp hpos) (initObsProb_nonneg m z y)
    rw [hzero, mul_zero]
    have h0 : ∫ x, obsLikelihood m y x ∂(z : Measure X) = 0 := by
      simpa [initObsProb_def, measureEval_apply] using hzero
    have hae : obsLikelihood m y =ᵐ[(z : Measure X)] 0 :=
      (integral_eq_zero_iff_of_nonneg (obsLikelihood_nonneg m y)
        (integrable_obsLikelihood m z y)).mp h0
    symm
    exact setIntegral_eq_zero_of_ae_eq_zero (hae.mono fun _ hx _ ↦ hx)

/-- One-step predicted state belief $\mathcal{T}_u \circ_m z \in \mathcal{P}(\mathbb{X})$. -/
noncomputable def beliefStep (m : POMDPModel X Y U) (z : BeliefSpace X) (u : U) : BeliefSpace X :=
  ⟨actionKernel m u ∘ₘ (z : Measure X), inferInstance⟩

/-- Definitional unfolding of `beliefStep`. -/
lemma beliefStep_def (m : POMDPModel X Y U) (z : BeliefSpace X) (u : U) :
    beliefStep m z u = ⟨actionKernel m u ∘ₘ (z : Measure X), inferInstance⟩ := rfl

/-- Underlying measure of `beliefStep`. -/
@[simp] lemma beliefStep_coe (m : POMDPModel X Y U) (z : BeliefSpace X) (u : U) :
    ((beliefStep m z u : BeliefSpace X) : Measure X) = actionKernel m u ∘ₘ (z : Measure X) := rfl

/-- One-step predictor update $z_1^-(z_0^-, y_0, u_0)$ before observing $Y_1$. -/
noncomputable def predictorUpdate [MeasurableSingletonClass Y]
    (m : POMDPModel X Y U) (zMinus : BeliefSpace X) (y : Y) (u : U) : BeliefSpace X :=
  beliefStep m (bayesFilter0 m zMinus y) u

/-- Definitional unfolding of `predictorUpdate`. -/
lemma predictorUpdate_def [MeasurableSingletonClass Y]
    (m : POMDPModel X Y U) (zMinus : BeliefSpace X) (y : Y) (u : U) :
    predictorUpdate m zMinus y u = beliefStep m (bayesFilter0 m zMinus y) u := rfl

/-- One-step marginal observation probability $P(Y_{n+1} = y \mid Z_n = z, U_n = u)$. -/
noncomputable def obsProb (m : POMDPModel X Y U) (z : BeliefSpace X) (u : U) (y : Y) : ℝ :=
  initObsProb m (beliefStep m z u) y

/-- Definitional unfolding of `obsProb`. -/
lemma obsProb_def (m : POMDPModel X Y U) (z : BeliefSpace X) (u : U) (y : Y) :
    obsProb m z u y = initObsProb m (beliefStep m z u) y := rfl

lemma obsProb_nonneg (m : POMDPModel X Y U) (z : BeliefSpace X) (u : U) (y : Y) :
    0 ≤ obsProb m z u y :=
  initObsProb_nonneg m (beliefStep m z u) y

lemma sum_obsProb [Fintype Y] [MeasurableSingletonClass Y]
    (m : POMDPModel X Y U) (z : BeliefSpace X) (u : U) :
    ∑ y : Y, obsProb m z u y = 1 :=
  sum_initObsProb m (beliefStep m z u)

/-- Bayesian belief filter update $F(z, u, y) = \mathbb{P}(X_{n+1} \in \cdot \mid Z_n = z, U_n = u,
Y_{n+1} = y)$. -/
noncomputable def bayesFilter [MeasurableSingletonClass Y]
    (m : POMDPModel X Y U) (z : BeliefSpace X) (u : U) (y : Y) : BeliefSpace X :=
  bayesFilter0 m (beliefStep m z u) y

/-- Definitional unfolding of `bayesFilter`. -/
lemma bayesFilter_def [MeasurableSingletonClass Y]
    (m : POMDPModel X Y U) (z : BeliefSpace X) (u : U) (y : Y) :
    bayesFilter m z u y = bayesFilter0 m (beliefStep m z u) y := rfl

/-- Exact commutation between `bayesFilter0`, `predictorUpdate`, and `bayesFilter`:
conditioning `predictorUpdate m zMinus y₀ u₀` on `y₁` equals `bayesFilter m (bayesFilter0 m
zMinus y₀) u₀ y₁`. -/
theorem bayesFilter0_predictorUpdate_eq_bayesFilter [MeasurableSingletonClass Y]
    (m : POMDPModel X Y U) (zMinus : BeliefSpace X) (y₀ y₁ : Y) (u₀ : U) :
    bayesFilter0 m (predictorUpdate m zMinus y₀ u₀) y₁ =
      bayesFilter m (bayesFilter0 m zMinus y₀) u₀ y₁ := rfl

/-- Expected one-stage belief cost $\tilde{c}(z, u) = \int_{\mathbb{X}} c(x, u)\,z(dx)$. -/
noncomputable def beliefCost (m : POMDPModel X Y U) (z : BeliefSpace X) (u : U) : ℝ :=
  ∫ x, m.cost x u ∂(z : Measure X)

/-- Definitional unfolding of `beliefCost`. -/
lemma beliefCost_def (m : POMDPModel X Y U) (z : BeliefSpace X) (u : U) :
    beliefCost m z u = ∫ x, m.cost x u ∂(z : Measure X) := rfl

lemma abs_beliefCost_le (m : POMDPModel X Y U) (z : BeliefSpace X) (u : U)
    {C : ℝ} (hbound : ∀ x, |m.cost x u| ≤ C) :
    |beliefCost m z u| ≤ C := by
  rw [beliefCost_def]
  calc
    |∫ x, m.cost x u ∂(z : Measure X)|
        ≤ ∫ x, |m.cost x u| ∂(z : Measure X) := abs_integral_le_integral_abs
    _ ≤ ∫ _ : X, C ∂(z : Measure X) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (integrable_const C) (Filter.Eventually.of_forall hbound)
    _ = C := by simp

end BeliefOperators

/-! ### Probability Metrics and Dobrushin Coefficient -/

section ProbabilityMetrics

variable {X : Type*} [MeasurableSpace X]

/-- Wasserstein-1 distance $W_1(\mu, \nu) \in \mathbb{R}$ between two probability measures on a
pseudometric space `(X, d)`. -/
noncomputable def wassersteinOneDist [PseudoMetricSpace X] (μ ν : BeliefSpace X) : ℝ :=
  (TauCeti.wassersteinEDist 1 (μ : Measure X) (ν : Measure X)).toReal

/-- Definitional unfolding of `wassersteinOneDist`. -/
lemma wassersteinOneDist_def [PseudoMetricSpace X] (μ ν : BeliefSpace X) :
    wassersteinOneDist μ ν =
      (TauCeti.wassersteinEDist 1 (μ : Measure X) (ν : Measure X)).toReal := rfl

lemma wassersteinOneDist_nonneg [PseudoMetricSpace X] (μ ν : BeliefSpace X) :
    0 ≤ wassersteinOneDist μ ν :=
  ENNReal.toReal_nonneg

lemma wassersteinOneDist_self [PseudoMetricSpace X] [MeasurableEq X] (μ : BeliefSpace X) :
    wassersteinOneDist μ μ = 0 := by
  rw [wassersteinOneDist_def, TauCeti.wassersteinEDist_self, ENNReal.toReal_zero]

lemma wassersteinOneDist_comm [PseudoMetricSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] (μ ν : BeliefSpace X) :
    wassersteinOneDist μ ν = wassersteinOneDist ν μ := by
  rw [wassersteinOneDist_def, wassersteinOneDist_def,
    TauCeti.wassersteinEDist_comm (by fun_prop)]

/-- On a nonempty compact metric space, any 1-Lipschitz function can be shifted by a constant so
its supremum norm is at most `diam(univ) / 2`. -/
private lemma exists_shift_abs_le_half_diam {α : Type*} [MetricSpace α] [CompactSpace α]
    [Nonempty α] {f : α → ℝ} (hf : LipschitzWith 1 f) :
    ∃ c : ℝ, ∀ x : α, |f x - c| ≤ Metric.diam (Set.univ : Set α) / 2 := by
  obtain ⟨xmin, _, hmin⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuous.continuousOn
  obtain ⟨xmax, _, hmax⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuous.continuousOn
  refine ⟨(f xmin + f xmax) / 2, fun x ↦ ?_⟩
  have hlo : f xmin ≤ f x := hmin (mem_univ x)
  have hhi : f x ≤ f xmax := hmax (mem_univ x)
  have hspan : f xmax - f xmin ≤ Metric.diam (Set.univ : Set α) := by
    calc
      f xmax - f xmin ≤ |f xmax - f xmin| := le_abs_self _
      _ = dist (f xmax) (f xmin) := (Real.dist_eq _ _).symm
      _ ≤ 1 * dist xmax xmin := by simpa using hf.dist_le_mul xmax xmin
      _ = dist xmax xmin := one_mul _
      _ ≤ Metric.diam (Set.univ : Set α) :=
        Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace (mem_univ _) (mem_univ _)
  rw [abs_le]
  constructor <;> linarith

/-- Uniform upper bound on `⨆ (f : X → ℝ) (_ : LipschitzWith 1 f), ENNReal.ofReal (∫ f dμ - ∫ f dν)`
on a compact metric space by `ENNReal.ofReal (diam univ)`. -/
private lemma iSup_lipschitz_ofReal_sub_le_diam [MetricSpace X] [CompactSpace X] [BorelSpace X]
    (μ ν : BeliefSpace X) :
    (⨆ (f : X → ℝ) (_ : LipschitzWith 1 f),
      ENNReal.ofReal (∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X))) ≤
      ENNReal.ofReal (Metric.diam (Set.univ : Set X)) := by
  refine iSup_le fun f ↦ iSup_le fun hf ↦ ENNReal.ofReal_le_ofReal ?_
  have : Nonempty X := nonempty_of_isProbabilityMeasure (μ : Measure X)
  obtain ⟨c, hc⟩ := exists_shift_abs_le_half_diam hf
  have hint_μ : Integrable f (μ : Measure X) :=
    hf.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hint_ν : Integrable f (ν : Measure X) :=
    hf.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hsub : ∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X) =
      ∫ x, (f x - c) ∂(μ : Measure X) - ∫ x, (f x - c) ∂(ν : Measure X) := by
    rw [integral_sub hint_μ (integrable_const _), integral_sub hint_ν (integrable_const _)]
    simp
  have h1 : |∫ x, (f x - c) ∂(μ : Measure X)| ≤ Metric.diam (Set.univ : Set X) / 2 := by
    calc
      |∫ x, (f x - c) ∂(μ : Measure X)|
          ≤ ∫ x, |f x - c| ∂(μ : Measure X) := abs_integral_le_integral_abs
      _ ≤ ∫ _ : X, Metric.diam (Set.univ : Set X) / 2 ∂(μ : Measure X) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall hc)
      _ = Metric.diam (Set.univ : Set X) / 2 := by simp
  have h2 : |∫ x, (f x - c) ∂(ν : Measure X)| ≤ Metric.diam (Set.univ : Set X) / 2 := by
    calc
      |∫ x, (f x - c) ∂(ν : Measure X)|
          ≤ ∫ x, |f x - c| ∂(ν : Measure X) := abs_integral_le_integral_abs
      _ ≤ ∫ _ : X, Metric.diam (Set.univ : Set X) / 2 ∂(ν : Measure X) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall hc)
      _ = Metric.diam (Set.univ : Set X) / 2 := by simp
  rw [hsub]
  calc
    ∫ x, (f x - c) ∂(μ : Measure X) - ∫ x, (f x - c) ∂(ν : Measure X)
        ≤ |∫ x, (f x - c) ∂(μ : Measure X)| + |∫ x, (f x - c) ∂(ν : Measure X)| :=
        sub_le_iff_le_add.mpr (by
          linarith [le_abs_self (∫ x, (f x - c) ∂(μ : Measure X)),
            neg_le_abs (∫ x, (f x - c) ∂(ν : Measure X))])
    _ ≤ Metric.diam (Set.univ : Set X) / 2 + Metric.diam (Set.univ : Set X) / 2 := add_le_add h1 h2
    _ = Metric.diam (Set.univ : Set X) := add_halves _

/-- On a compact metric space, `wassersteinEDist 1 μ ν` is finite (`≠ ⊤`). -/
lemma wassersteinEDist_one_ne_top_of_compactSpace [MetricSpace X] [CompactSpace X]
    [BorelSpace X] (μ ν : BeliefSpace X) :
    TauCeti.wassersteinEDist 1 (μ : Measure X) (ν : Measure X) ≠ ⊤ := by
  rw [TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace]
  exact ((iSup_lipschitz_ofReal_sub_le_diam μ ν).trans_lt ENNReal.ofReal_lt_top).ne

/-- Kantorovich–Rubinstein upper bound: for any `K`-Lipschitz function `f : X → ℝ` (`0 ≤ K`) on
a compact metric space, `|∫ f dμ - ∫ f dν| ≤ K * wassersteinOneDist μ ν`. -/
theorem abs_integral_sub_integral_le_mul_wassersteinOneDist [MetricSpace X] [CompactSpace X]
    [BorelSpace X] (μ ν : BeliefSpace X) {K : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith K f) :
    |∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X)| ≤
      (K : ℝ) * wassersteinOneDist μ ν := by
  by_cases hK : K = 0
  · subst hK
    have hconst : ∀ x y : X, f x = f y := fun x y ↦ by
      have hd := hf.dist_le_mul x y
      simpa using hd
    have : Nonempty X := nonempty_of_isProbabilityMeasure (μ : Measure X)
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hfeq : f = fun _ ↦ f x₀ := funext fun x ↦ hconst x x₀
    rw [hfeq]
    simp
  · have hKpos : (0 : ℝ) < (K : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK)
    have hbound_dir : ∀ (α β : BeliefSpace X),
        ∫ x, f x ∂(α : Measure X) - ∫ x, f x ∂(β : Measure X) ≤
          (K : ℝ) * wassersteinOneDist α β := by
      intro α β
      have hlip1 : LipschitzWith 1 (fun x ↦ (K : ℝ)⁻¹ * f x) := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro x y
        rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
          abs_of_pos (inv_pos.mpr hKpos), ← Real.dist_eq]
        calc
          (K : ℝ)⁻¹ * dist (f x) (f y) ≤ (K : ℝ)⁻¹ * ((K : ℝ) * dist x y) :=
            mul_le_mul_of_nonneg_left (hf.dist_le_mul x y) (inv_nonneg.mpr hKpos.le)
          _ = dist x y := inv_mul_cancel_left₀ hKpos.ne' _
      have hint_α : Integrable (fun x ↦ (K : ℝ)⁻¹ * f x) (α : Measure X) :=
        hlip1.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_β : Integrable (fun x ↦ (K : ℝ)⁻¹ * f x) (β : Measure X) :=
        hlip1.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
        (μ := (α : Measure X)) (ν := (β : Measure X)) hlip1 hint_α hint_β
      have hreal : ∫ x, (K : ℝ)⁻¹ * f x ∂(α : Measure X) -
          ∫ x, (K : ℝ)⁻¹ * f x ∂(β : Measure X) ≤ wassersteinOneDist α β := by
        have ht := ENNReal.toReal_mono (wassersteinEDist_one_ne_top_of_compactSpace α β) hkr
        rcases le_total 0 (∫ x, (K : ℝ)⁻¹ * f x ∂(α : Measure X) -
            ∫ x, (K : ℝ)⁻¹ * f x ∂(β : Measure X)) with hnonneg | hnonpos
        · rwa [ENNReal.toReal_ofReal hnonneg] at ht
        · exact hnonpos.trans (wassersteinOneDist_nonneg α β)
      rw [integral_const_mul, integral_const_mul, ← mul_sub] at hreal
      exact (inv_mul_le_iff₀ hKpos).mp hreal
    rw [abs_le]
    refine ⟨?_, hbound_dir μ ν⟩
    have hswap := hbound_dir ν μ
    rw [wassersteinOneDist_comm] at hswap
    linarith

/-- Wasserstein-1 diameter bound $W_1(\mu, \nu) \le \mathrm{diam}(\mathbb{X})$ on a compact
metric space. -/
theorem wassersteinOneDist_le_diam [MetricSpace X] [CompactSpace X] [BorelSpace X]
    (μ ν : BeliefSpace X) :
    wassersteinOneDist μ ν ≤ Metric.diam (Set.univ : Set X) := by
  rw [wassersteinOneDist_def, TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace]
  have ht := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne (iSup_lipschitz_ofReal_sub_le_diam μ ν)
  rwa [ENNReal.toReal_ofReal Metric.diam_nonneg] at ht

/-- Bounded-Lipschitz distance $\rho_{BL}(\mu, \nu) = \sup_{\|f\|_{BL} \le 1} |\int f\,d\mu -
\int f\,d\nu|$, where $\|f\|_{BL} = \|f\|_\infty + \|f\|_L$. -/
noncomputable def boundedLipschitzDist [PseudoMetricSpace X] (μ ν : BeliefSpace X) : ℝ :=
  sSup {r : ℝ | ∃ f : X → ℝ, Measurable f ∧ (∀ x, |f x| ≤ 1) ∧
    ∃ L : ℝ≥0, LipschitzWith L f ∧ (∀ x, |f x| + (L : ℝ) ≤ 1) ∧
      r = |∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X)|}

/-- Definitional unfolding of `boundedLipschitzDist`. -/
lemma boundedLipschitzDist_def [PseudoMetricSpace X] (μ ν : BeliefSpace X) :
    boundedLipschitzDist μ ν =
      sSup {r : ℝ | ∃ f : X → ℝ, Measurable f ∧ (∀ x, |f x| ≤ 1) ∧
        ∃ L : ℝ≥0, LipschitzWith L f ∧ (∀ x, |f x| + (L : ℝ) ≤ 1) ∧
          r = |∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X)|} := rfl

private lemma boundedLipschitzDist_set_nonempty [PseudoMetricSpace X] (μ ν : BeliefSpace X) :
    ({r : ℝ | ∃ f : X → ℝ, Measurable f ∧ (∀ x, |f x| ≤ 1) ∧
      ∃ L : ℝ≥0, LipschitzWith L f ∧ (∀ x, |f x| + (L : ℝ) ≤ 1) ∧
        r = |∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X)|}).Nonempty :=
  ⟨0, fun _ ↦ 0, measurable_const, fun _ ↦ by norm_num, 0, LipschitzWith.const 0,
    fun _ ↦ by norm_num, by simp⟩

private lemma boundedLipschitzDist_mem_le_two [PseudoMetricSpace X] (μ ν : BeliefSpace X)
    {r : ℝ} (hr : r ∈ {r : ℝ | ∃ f : X → ℝ, Measurable f ∧ (∀ x, |f x| ≤ 1) ∧
      ∃ L : ℝ≥0, LipschitzWith L f ∧ (∀ x, |f x| + (L : ℝ) ≤ 1) ∧
        r = |∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X)|}) : r ≤ 2 := by
  rcases hr with ⟨f, _, hf1, _, _, _, rfl⟩
  have hint_le : ∀ α : BeliefSpace X, |∫ x, f x ∂(α : Measure X)| ≤ 1 := fun α ↦ by
    calc
      |∫ x, f x ∂(α : Measure X)| ≤ ∫ x, |f x| ∂(α : Measure X) := abs_integral_le_integral_abs
      _ ≤ ∫ _ : X, (1 : ℝ) ∂(α : Measure X) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const 1) (Filter.Eventually.of_forall hf1)
      _ = 1 := by simp
  exact (abs_sub _ _).trans (by linarith [hint_le μ, hint_le ν])

private lemma boundedLipschitzDist_set_bddAbove [PseudoMetricSpace X] (μ ν : BeliefSpace X) :
    BddAbove {r : ℝ | ∃ f : X → ℝ, Measurable f ∧ (∀ x, |f x| ≤ 1) ∧
      ∃ L : ℝ≥0, LipschitzWith L f ∧ (∀ x, |f x| + (L : ℝ) ≤ 1) ∧
        r = |∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X)|} :=
  ⟨2, fun _ hr ↦ boundedLipschitzDist_mem_le_two μ ν hr⟩

lemma boundedLipschitzDist_nonneg [PseudoMetricSpace X] (μ ν : BeliefSpace X) :
    0 ≤ boundedLipschitzDist μ ν := by
  rw [boundedLipschitzDist_def]
  exact le_csSup (boundedLipschitzDist_set_bddAbove μ ν)
    ⟨fun _ ↦ 0, measurable_const, fun _ ↦ by norm_num, 0, LipschitzWith.const 0,
      fun _ ↦ by norm_num, by simp⟩

lemma boundedLipschitzDist_le_two [PseudoMetricSpace X] (μ ν : BeliefSpace X) :
    boundedLipschitzDist μ ν ≤ 2 := by
  rw [boundedLipschitzDist_def]
  exact csSup_le (boundedLipschitzDist_set_nonempty μ ν) fun _ hr ↦
    boundedLipschitzDist_mem_le_two μ ν hr

lemma boundedLipschitzDist_self [PseudoMetricSpace X] (μ : BeliefSpace X) :
    boundedLipschitzDist μ μ = 0 := by
  refine le_antisymm ?_ (boundedLipschitzDist_nonneg μ μ)
  rw [boundedLipschitzDist_def]
  refine csSup_le (boundedLipschitzDist_set_nonempty μ μ) fun r hr ↦ ?_
  rcases hr with ⟨_, _, _, _, _, _, rfl⟩
  simp

lemma boundedLipschitzDist_comm [PseudoMetricSpace X] (μ ν : BeliefSpace X) :
    boundedLipschitzDist μ ν = boundedLipschitzDist ν μ := by
  rw [boundedLipschitzDist_def, boundedLipschitzDist_def]
  refine congrArg sSup (Set.ext fun r ↦ ?_)
  constructor <;> rintro ⟨f, hf, hb, L, hL, hbl, rfl⟩ <;>
    exact ⟨f, hf, hb, L, hL, hbl, abs_sub_comm _ _⟩

lemma boundedLipschitzDist_triangle [PseudoMetricSpace X] (μ ν ρ : BeliefSpace X) :
    boundedLipschitzDist μ ρ ≤ boundedLipschitzDist μ ν + boundedLipschitzDist ν ρ := by
  rw [boundedLipschitzDist_def]
  refine csSup_le (boundedLipschitzDist_set_nonempty μ ρ) fun r hr ↦ ?_
  rcases hr with ⟨f, hf, hb, L, hL, hbl, rfl⟩
  have h1 : |∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X)| ≤
      boundedLipschitzDist μ ν :=
    le_csSup (boundedLipschitzDist_set_bddAbove μ ν) ⟨f, hf, hb, L, hL, hbl, rfl⟩
  have h2 : |∫ x, f x ∂(ν : Measure X) - ∫ x, f x ∂(ρ : Measure X)| ≤
      boundedLipschitzDist ν ρ :=
    le_csSup (boundedLipschitzDist_set_bddAbove ν ρ) ⟨f, hf, hb, L, hL, hbl, rfl⟩
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

/-- Integral difference bound under the bounded-Lipschitz metric: if `f : X → ℝ` is measurable
with `|f x| ≤ M` everywhere and `LipschitzWith L f`, then
`|∫ f dμ - ∫ f dν| ≤ (M + L) * boundedLipschitzDist μ ν`. -/
theorem abs_integral_sub_integral_le_mul_boundedLipschitzDist [PseudoMetricSpace X]
    (μ ν : BeliefSpace X) {M : ℝ} {L : ℝ≥0} {f : X → ℝ} (hf_meas : Measurable f)
    (hf_bound : ∀ x, |f x| ≤ M) (hf_lip : LipschitzWith L f) :
    |∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X)| ≤
      (M + (L : ℝ)) * boundedLipschitzDist μ ν := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure (μ : Measure X)
  have hM0 : 0 ≤ M := (abs_nonneg (f (Classical.arbitrary X))).trans (hf_bound _)
  rcases eq_or_lt_of_le (add_nonneg hM0 L.coe_nonneg) with h0 | hpos
  · have hM_zero : M = 0 := by linarith [L.coe_nonneg]
    have hf0 : f = fun _ ↦ 0 := funext fun x ↦ by
      have hx := hf_bound x
      rw [hM_zero] at hx
      exact abs_nonpos_iff.mp hx
    rw [hf0]
    simp [h0.symm]
  · set c : ℝ := M + (L : ℝ)
    let g : X → ℝ := fun x ↦ c⁻¹ * f x
    let L' : ℝ≥0 := ⟨c⁻¹ * (L : ℝ), by positivity⟩
    have hg_meas : Measurable g := measurable_const.mul hf_meas
    have hg_bl : ∀ x, |g x| + (L' : ℝ) ≤ 1 := fun x ↦ by
      change |c⁻¹ * f x| + c⁻¹ * (L : ℝ) ≤ 1
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le), ← mul_add]
      calc
        c⁻¹ * (|f x| + (L : ℝ)) ≤ c⁻¹ * c :=
          mul_le_mul_of_nonneg_left (add_le_add (hf_bound x) le_rfl) (inv_nonneg.mpr hpos.le)
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    have hg_bound : ∀ x, |g x| ≤ 1 := fun x ↦ by linarith [hg_bl x, L'.coe_nonneg]
    have hg_lip : LipschitzWith L' g := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      rw [Real.dist_eq, show g x - g y = c⁻¹ * (f x - f y) by dsimp only [g]; ring,
        abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le), ← Real.dist_eq]
      calc
        c⁻¹ * dist (f x) (f y) ≤ c⁻¹ * ((L : ℝ) * dist x y) :=
          mul_le_mul_of_nonneg_left (hf_lip.dist_le_mul x y) (inv_nonneg.mpr hpos.le)
        _ = (L' : ℝ) * dist x y := (mul_assoc _ _ _).symm
    have hsup : |∫ x, g x ∂(μ : Measure X) - ∫ x, g x ∂(ν : Measure X)| ≤
        boundedLipschitzDist μ ν :=
      le_csSup (boundedLipschitzDist_set_bddAbove μ ν)
        ⟨g, hg_meas, hg_bound, L', hg_lip, hg_bl, rfl⟩
    rw [show (∫ x, g x ∂(μ : Measure X)) = c⁻¹ * ∫ x, f x ∂(μ : Measure X) from
        integral_const_mul c⁻¹ f,
      show (∫ x, g x ∂(ν : Measure X)) = c⁻¹ * ∫ x, f x ∂(ν : Measure X) from
        integral_const_mul c⁻¹ f,
      ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le)] at hsup
    exact (inv_mul_le_iff₀ hpos).mp hsup

end ProbabilityMetrics

section DobrushinCoefficient

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

/-- Dobrushin ergodic coefficient $\delta(K) = 1 - \tau_{\mathrm{TV}}(K) \in [0, 1]$ of a
stochastic kernel $K$ (Dobrushin 1956, eq. 1.16). -/
noncomputable def dobrushinErgodicCoeff (K : Kernel S T) : ℝ :=
  1 - ProbabilityTheory.dobrushinCoeff K

/-- Definitional unfolding of `dobrushinErgodicCoeff`. -/
lemma dobrushinErgodicCoeff_def (K : Kernel S T) :
    dobrushinErgodicCoeff K = 1 - ProbabilityTheory.dobrushinCoeff K := rfl

lemma dobrushinErgodicCoeff_nonneg (K : Kernel S T) [IsMarkovKernel K] :
    0 ≤ dobrushinErgodicCoeff K :=
  sub_nonneg.mpr (ProbabilityTheory.dobrushinCoeff_le_one K)

lemma dobrushinErgodicCoeff_le_one (K : Kernel S T) :
    dobrushinErgodicCoeff K ≤ 1 :=
  sub_le_self 1 (ProbabilityTheory.dobrushinCoeff_nonneg K)

theorem tvDist_bind_le_one_sub_dobrushinErgodicCoeff
    (K : Kernel S T) [IsMarkovKernel K] (μ ν : BeliefSpace S) :
    tvDist (K ∘ₘ (μ : Measure S)) (K ∘ₘ (ν : Measure S)) ≤
      (1 - dobrushinErgodicCoeff K) * tvDist (μ : Measure S) (ν : Measure S) := by
  have h1 : 1 - dobrushinErgodicCoeff K = ProbabilityTheory.dobrushinCoeff K := by
    rw [dobrushinErgodicCoeff_def]; ring
  rw [h1]
  exact ProbabilityTheory.tvDist_comp_le_mul_dobrushinCoeff K
    (by simp only [IsProbabilityMeasure.measure_univ])

end DobrushinCoefficient

end Papers.arxiv_2409_04351
