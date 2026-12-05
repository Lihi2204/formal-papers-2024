module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Yu, Minheng Xiao, Lei Ying, "On the
   Approximation and Convergence of Distributional Policy Gradient Algorithms for Risk-Sensitive
   Reinforcement Learning", arXiv:2405.14749 (v3), https://arxiv.org/abs/2405.14749. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.MeasureTheory.OptimalTransport.SignedWasserstein
public import PaperLib.Probability.Decision.MarkovDecisionProcess.HistoryPolicy
public import PaperLib.Probability.Decision.MarkovDecisionProcess.SoftBellman
public import PaperLib.Probability.Decision.RiskMeasure
public import PaperLib.Probability.Decision.TotalVariationAmbiguity
public import PaperLib.Probability.Moments.MeanStdRisk
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import TauCeti.Probability.ProbabilityMassFunction.Finite

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional

/-!
# MDP Setup, Coherent Risk Measures, and Pushforward Measure Calculus (`arXiv:2405.14749v3`)

Foundational structures and preliminary theorems for the formalization of Yu, Xiao, and Ying
(`arXiv:2405.14749v3`, Sections 2, 4.2, and 5, and Appendices A and B):

1. **Discounted finite MDPs and return laws**: `FiniteMDP`, trajectory return random variable
   `stateReturnRV`, induced return laws `stateReturnMeasure` and `actionReturnMeasure` built on
   `ProbabilityTheory.MDP.trajMeasure` and `ProbabilityTheory.MDP.discountedReturn`, compact
   support `[zMin, zMax]` (`stateReturnMeasure_ae_mem_Icc`, `actionReturnMeasure_ae_mem_Icc`),
   and expectation identification (`integral_stateReturnRV_eq_randPolicyValue`).
2. **Parametric and softmax policies**: `ParamPolicy`, `softmaxPolicy` (via
   `ProbabilityTheory.gibbsPMF`), `linearSoftmaxPolicy` on `EuclideanSpace ℝ (Fin d)`, and
   exact Fréchet differentiability `hasFDerivAt_linearSoftmaxPolicy_prob`.
3. **Coherent risk measures and standing assumptions**: upper-tail CVaR (`upperTailCVaR`,
   `finUpperTailCVaR`), Rockafellar–Uryasev variational characterizations, mean–semideviation
   (`meanSemideviation`), `L₁`-Lipschitz risk continuity (`IsL1LipschitzRisk`) with the sharp
   `α⁻¹` constant for CVaR (`isL1LipschitzRisk_upperTailCVaR`), PDF gradient boundedness
   (`PdfGradientBound`), and Lagrangian risk envelopes (`RiskEnvelopeSpec`).
4. **Affine pushforward, signed-measure derivatives, and discrete projection**:
   `affineBootstrap`, `affinePushforward`, `signedAffinePushforward`, `HasMeasureDeriv`,
   `HasMeasureGrad`, derivative commutation and linearity (Appendix A Proposition 3), and discrete
   signed-measure projection linearity and gradient commutation (Appendix A Propositions 4 and 5).
5. **Non-degenerate concrete witness**: a two-state, two-action `FiniteMDP Bool Bool` with
   stochastic transitions and linear softmax policy instantiating every structure and bound.

## Main declarations

- `Papers.«arxiv-2405.14749».FiniteMDP`, `Papers.«arxiv-2405.14749».stateReturnRV`,
  `Papers.«arxiv-2405.14749».stateReturnMeasure`, `Papers.«arxiv-2405.14749».actionReturnMeasure`,
  `Papers.«arxiv-2405.14749».stateReturnMeasure_ae_mem_Icc`,
  `Papers.«arxiv-2405.14749».actionReturnMeasure_ae_mem_Icc`,
  `Papers.«arxiv-2405.14749».integral_stateReturnRV_eq_randPolicyValue`.
- `Papers.«arxiv-2405.14749».ParamPolicy`, `Papers.«arxiv-2405.14749».softmaxPolicy`,
  `Papers.«arxiv-2405.14749».linearSoftmaxPolicy`,
  `Papers.«arxiv-2405.14749».hasFDerivAt_linearSoftmaxPolicy_prob`.
- `Papers.«arxiv-2405.14749».upperTailCVaR`, `Papers.«arxiv-2405.14749».finUpperTailCVaR`,
  `Papers.«arxiv-2405.14749».upperTailCVaR_eq_sInf_rockafellarUryasev`,
  `Papers.«arxiv-2405.14749».finUpperTailCVaR_eq_sInf_rockafellarUryasev`,
  `Papers.«arxiv-2405.14749».IsL1LipschitzRisk`,
  `Papers.«arxiv-2405.14749».isL1LipschitzRisk_upperTailCVaR`,
  `Papers.«arxiv-2405.14749».PdfGradientBound`, `Papers.«arxiv-2405.14749».RiskEnvelopeSpec`.
- `Papers.«arxiv-2405.14749».affineBootstrap`, `Papers.«arxiv-2405.14749».affinePushforward`,
  `Papers.«arxiv-2405.14749».signedAffinePushforward`,
  `Papers.«arxiv-2405.14749».HasMeasureDeriv`, `Papers.«arxiv-2405.14749».HasMeasureGrad`,
  `Papers.«arxiv-2405.14749».hasMeasureDeriv_affinePushforward`,
  `Papers.«arxiv-2405.14749».hasMeasureGrad_affinePushforward`,
  `Papers.«arxiv-2405.14749».discreteSignedProj`,
  `Papers.«arxiv-2405.14749».hasMeasureDeriv_discreteProbProj`,
  `Papers.«arxiv-2405.14749».hasMeasureGrad_discreteProbProj`.

## Source correspondence

Corresponds to `root.tex` (`arXiv:2405.14749v3`): Sections 2, 4.2,
and 5, and Appendices A and B (`def:pushforward`, `remark:Categorical-other`,
`prop: pushforward props`, `prop: projected props`, `prop: projected pushforward props`, and
`lemma:OptimGap` proof `root.tex:989`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_14749

open Filter MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

universe u

/-! ### 1. Finite Discounted MDPs and Trajectory Return Distributions -/

section MDPDefinitions

/-- A finite discounted infinite-horizon Markov decision process `(S, A, P, C, γ)` with
bounded immediate costs `cost s a ∈ [cMin, cMax]` and discount factor `γ ∈ [0, 1)`. -/
@[ext]
structure FiniteMDP (S A : Type u) [Fintype S] [Fintype A] where
  /-- State transition probability kernel `P(s' ∣ s, a)`. -/
  trans : S → A → PMF S
  /-- Deterministic immediate stage cost `C(s, a)`. -/
  cost : S → A → ℝ
  /-- Discount factor `γ ∈ [0, 1)`. -/
  gamma : ℝ
  /-- Lower bound `cMin` on immediate costs. -/
  cMin : ℝ
  /-- Upper bound `cMax` on immediate costs. -/
  cMax : ℝ
  /-- Nonnegativity of the discount factor (`0 ≤ γ`). -/
  gamma_nonneg : 0 ≤ gamma
  /-- Strict upper bound on the discount factor (`γ < 1`). -/
  gamma_lt_one : gamma < 1
  /-- Uniform cost range containment `cost s a ∈ [cMin, cMax]`. -/
  cost_mem_Icc : ∀ s a, cost s a ∈ Set.Icc cMin cMax

namespace FiniteMDP

variable {S A : Type u} [Fintype S] [Fintype A] (M : FiniteMDP S A)

/-- Lower bound `zMin = cMin / (1 - γ)` on discounted cumulative returns. -/
def zMin : ℝ := M.cMin / (1 - M.gamma)
lemma zMin_def : M.zMin = M.cMin / (1 - M.gamma) := by rfl
/-- Upper bound `zMax = cMax / (1 - γ)` on discounted cumulative returns. -/
def zMax : ℝ := M.cMax / (1 - M.gamma)
lemma zMax_def : M.zMax = M.cMax / (1 - M.gamma) := by rfl
lemma one_sub_gamma_pos : 0 < 1 - M.gamma := sub_pos.mpr M.gamma_lt_one
lemma cMin_le_cost (s : S) (a : A) : M.cMin ≤ M.cost s a := (M.cost_mem_Icc s a).1
lemma cost_le_cMax (s : S) (a : A) : M.cost s a ≤ M.cMax := (M.cost_mem_Icc s a).2
lemma cMin_le_cMax [Nonempty S] [Nonempty A] : M.cMin ≤ M.cMax := by
  obtain ⟨s⟩ := ‹Nonempty S›; obtain ⟨a⟩ := ‹Nonempty A›
  exact (M.cMin_le_cost s a).trans (M.cost_le_cMax s a)
lemma zMin_le_zMax_of_le (h : M.cMin ≤ M.cMax) : M.zMin ≤ M.zMax := by
  rw [zMin_def, zMax_def]; exact div_le_div_of_nonneg_right h M.one_sub_gamma_pos.le
lemma zMin_le_zMax [Nonempty S] [Nonempty A] : M.zMin ≤ M.zMax :=
  M.zMin_le_zMax_of_le M.cMin_le_cMax
lemma abs_cost_le (s : S) (a : A) : |M.cost s a| ≤ max |M.cMin| |M.cMax| := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · exact le_trans (neg_le_neg (le_max_left _ _))
      (le_trans (neg_abs_le M.cMin) (M.cMin_le_cost s a))
  · exact le_trans (M.cost_le_cMax s a) (le_trans (le_abs_self M.cMax) (le_max_right _ _))
lemma cMin_add_gamma_mul_zMin : M.cMin + M.gamma * M.zMin = M.zMin := by
  rw [zMin_def]; have hne : 1 - M.gamma ≠ 0 := M.one_sub_gamma_pos.ne'; field_simp; ring
lemma cMax_add_gamma_mul_zMax : M.cMax + M.gamma * M.zMax = M.zMax := by
  rw [zMax_def]; have hne : 1 - M.gamma ≠ 0 := M.one_sub_gamma_pos.ne'; field_simp; ring

end FiniteMDP

section ReturnMeasures

variable {S A : Type u} [Fintype S] [Fintype A]

/-- Discounted cumulative cost random variable `Z(ω) = ∑' t, γ^t * C(s_t, a_t)` on
infinite state-action trajectories `ω : ℕ → S × A`. -/
def stateReturnRV (M : FiniteMDP S A) (ω : ℕ → S × A) : ℝ :=
  MDP.discountedReturn M.cost M.gamma ω

@[simp, grind =]
lemma stateReturnRV_apply (M : FiniteMDP S A) (ω : ℕ → S × A) :
    stateReturnRV M ω = MDP.discountedReturn M.cost M.gamma ω := by rfl

/-- Uniform compact-interval containment `stateReturnRV M ω ∈ [M.zMin, M.zMax]`. -/
theorem stateReturnRV_mem_Icc (M : FiniteMDP S A) (ω : ℕ → S × A) :
    stateReturnRV M ω ∈ Set.Icc M.zMin M.zMax := by
  have hsum := MDP.summable_discountedReturn M.gamma_nonneg M.gamma_lt_one M.abs_cost_le ω
  have hgeom : Summable (fun t : ℕ ↦ M.gamma ^ t) :=
    summable_geometric_of_lt_one M.gamma_nonneg M.gamma_lt_one
  have htsum_geom : ∑' t : ℕ, M.gamma ^ t = (1 - M.gamma)⁻¹ :=
    tsum_geometric_of_lt_one M.gamma_nonneg M.gamma_lt_one
  rw [stateReturnRV_apply, MDP.discountedReturn_apply, Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · have hle := (hgeom.mul_right M.cMin).tsum_le_tsum
      (fun t ↦ mul_le_mul_of_nonneg_left (M.cMin_le_cost _ _) (pow_nonneg M.gamma_nonneg t)) hsum
    rw [tsum_mul_right, htsum_geom, inv_mul_eq_div] at hle; rwa [FiniteMDP.zMin_def]
  · have hle := hsum.tsum_le_tsum
      (fun t ↦ mul_le_mul_of_nonneg_left (M.cost_le_cMax _ _) (pow_nonneg M.gamma_nonneg t))
      (hgeom.mul_right M.cMax)
    rw [tsum_mul_right, htsum_geom, inv_mul_eq_div] at hle; rwa [FiniteMDP.zMax_def]

variable [MeasurableSpace S] [MeasurableSpace A]
  [MeasurableSingletonClass S] [MeasurableSingletonClass A]

@[fun_prop]
theorem measurable_stateReturnRV (M : FiniteMDP S A) : Measurable (stateReturnRV M) :=
  MDP.measurable_discountedReturn_of_countable M.gamma_nonneg M.gamma_lt_one M.abs_cost_le

/-- State return distribution `η^s` induced by pushing `MDP.trajMeasure` forward along
`stateReturnRV M`. -/
def stateReturnMeasure (M : FiniteMDP S A) (π : S → PMF A) (s : S) : Measure ℝ :=
  (MDP.trajMeasure M.trans (MDP.StationaryPolicy.toHistoryPolicy π) s).map (stateReturnRV M)

lemma stateReturnMeasure_def (M : FiniteMDP S A) (π : S → PMF A) (s : S) :
    stateReturnMeasure M π s =
      (MDP.trajMeasure M.trans (MDP.StationaryPolicy.toHistoryPolicy π) s).map
        (stateReturnRV M) := by rfl

scoped instance instIsProbabilityMeasureStateReturnMeasure (M : FiniteMDP S A) (π : S → PMF A)
    (s : S) : IsProbabilityMeasure (stateReturnMeasure M π s) := by
  rw [stateReturnMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_stateReturnRV M).aemeasurable).mpr
    inferInstance

theorem isProbabilityMeasure_stateReturnMeasure (M : FiniteMDP S A) (π : S → PMF A)
    (s : S) : IsProbabilityMeasure (stateReturnMeasure M π s) :=
  inferInstance

/-- Almost every sample of `stateReturnMeasure M π s` lies in `[M.zMin, M.zMax]`. -/
theorem stateReturnMeasure_ae_mem_Icc (M : FiniteMDP S A) (π : S → PMF A) (s : S) :
    ∀ᵐ z ∂stateReturnMeasure M π s, z ∈ Set.Icc M.zMin M.zMax := by
  rw [stateReturnMeasure_def]
  exact (ae_map_iff (measurable_stateReturnRV M).aemeasurable measurableSet_Icc).mpr
    (ae_of_all _ (stateReturnRV_mem_Icc M))

/-- Expectation of the identity under `stateReturnMeasure M π s` equals `randPolicyValue`. -/
theorem integral_stateReturnRV_eq_randPolicyValue (M : FiniteMDP S A) (π : S → PMF A)
    (s : S) :
    ∫ z, z ∂stateReturnMeasure M π s =
      randPolicyValue M.trans M.cost M.gamma_nonneg M.gamma_lt_one π s := by
  rw [stateReturnMeasure_def]
  change ∫ z, id z ∂(MDP.trajMeasure M.trans (MDP.StationaryPolicy.toHistoryPolicy π) s).map
    (stateReturnRV M) = _
  rw [integral_map (measurable_stateReturnRV M).aemeasurable aestronglyMeasurable_id]
  exact MDP.integral_discountedReturn_stationary_eq_randPolicyValue M.trans M.cost
    M.gamma_nonneg M.gamma_lt_one π s

/-- State-action return distribution `η^(s, a)` defined by sampling `s' ~ P(· ∣ s, a)` and
pushing `stateReturnMeasure M π s'` forward by `z ↦ cost s a + γ * z`. -/
def actionReturnMeasure (M : FiniteMDP S A) (π : S → PMF A) (s : S) (a : A) :
    Measure ℝ :=
  (M.trans s a).toMeasure.bind fun s' ↦
    (stateReturnMeasure M π s').map (fun z ↦ M.cost s a + M.gamma * z)

lemma actionReturnMeasure_def (M : FiniteMDP S A) (π : S → PMF A) (s : S) (a : A) :
    actionReturnMeasure M π s a =
      (M.trans s a).toMeasure.bind fun s' ↦
        (stateReturnMeasure M π s').map (fun z ↦ M.cost s a + M.gamma * z) := by rfl

private lemma measurable_actionKernel (M : FiniteMDP S A) (π : S → PMF A) (s : S) (a : A) :
    Measurable fun s' : S ↦
      (stateReturnMeasure M π s').map (fun z ↦ M.cost s a + M.gamma * z) :=
  measurable_of_countable _

scoped instance instIsProbabilityMeasureActionReturnMeasure (M : FiniteMDP S A) (π : S → PMF A)
    (s : S) (a : A) : IsProbabilityMeasure (actionReturnMeasure M π s a) := by
  refine ⟨?_⟩
  rw [actionReturnMeasure_def,
    Measure.bind_apply MeasurableSet.univ (measurable_actionKernel M π s a).aemeasurable]
  have h1 : ∀ s' : S,
      ((stateReturnMeasure M π s').map (fun z ↦ M.cost s a + M.gamma * z)) Set.univ = 1 := by
    intro s'
    have _ : IsProbabilityMeasure
        ((stateReturnMeasure M π s').map (fun z ↦ M.cost s a + M.gamma * z)) :=
      (Measure.isProbabilityMeasure_map_iff
        (by fun_prop : Measurable fun z : ℝ ↦ M.cost s a + M.gamma * z).aemeasurable).mpr
        inferInstance
    exact measure_univ
  simp [h1]

theorem isProbabilityMeasure_actionReturnMeasure (M : FiniteMDP S A) (π : S → PMF A)
    (s : S) (a : A) : IsProbabilityMeasure (actionReturnMeasure M π s a) :=
  inferInstance

/-- Almost every sample of `actionReturnMeasure M π s a` lies in `[M.zMin, M.zMax]`. -/
theorem actionReturnMeasure_ae_mem_Icc (M : FiniteMDP S A) (π : S → PMF A)
    (s : S) (a : A) :
    ∀ᵐ z ∂actionReturnMeasure M π s a, z ∈ Set.Icc M.zMin M.zMax := by
  rw [ae_iff, actionReturnMeasure_def]
  change (((fun s' ↦ (stateReturnMeasure M π s').map (fun z ↦ M.cost s a + M.gamma * z)) ∘ₘ
    (M.trans s a).toMeasure) (Set.Icc M.zMin M.zMax)ᶜ) = 0
  rw [Measure.bind_apply measurableSet_Icc.compl (measurable_actionKernel M π s a).aemeasurable]
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun s' ↦ ?_)
  dsimp only
  have hmap : Measurable (fun z : ℝ ↦ M.cost s a + M.gamma * z) := by fun_prop
  rw [Measure.map_apply hmap measurableSet_Icc.compl]
  change (stateReturnMeasure M π s')
    {z | ¬ (M.cost s a + M.gamma * z ∈ Set.Icc M.zMin M.zMax)} = 0
  rw [← ae_iff]
  filter_upwards [stateReturnMeasure_ae_mem_Icc M π s'] with z hz
  exact ⟨by calc M.zMin = M.cMin + M.gamma * M.zMin := M.cMin_add_gamma_mul_zMin.symm
      _ ≤ M.cost s a + M.gamma * z :=
        add_le_add (M.cMin_le_cost s a) (mul_le_mul_of_nonneg_left hz.1 M.gamma_nonneg),
    by calc M.cost s a + M.gamma * z ≤ M.cMax + M.gamma * M.zMax :=
        add_le_add (M.cost_le_cMax s a) (mul_le_mul_of_nonneg_left hz.2 M.gamma_nonneg)
      _ = M.zMax := M.cMax_add_gamma_mul_zMax⟩

/-- Any finite measure on `ℝ` supported a.e. on `[a, b]` has integrable identity. -/
lemma integrable_id_of_ae_mem_Icc {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) : Integrable (fun x : ℝ ↦ x) μ := by
  refine Integrable.of_bound aestronglyMeasurable_id (max |a| |b|) ?_
  filter_upwards [hμ] with x hx
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le a) hx.1),
    le_trans hx.2 (le_trans (le_abs_self b) (le_max_right _ _))⟩

theorem integrable_id_stateReturnMeasure (M : FiniteMDP S A) (π : S → PMF A) (s : S) :
    Integrable (fun x : ℝ ↦ x) (stateReturnMeasure M π s) :=
  integrable_id_of_ae_mem_Icc (stateReturnMeasure_ae_mem_Icc M π s)

theorem integrable_id_actionReturnMeasure (M : FiniteMDP S A) (π : S → PMF A)
    (s : S) (a : A) :
    Integrable (fun x : ℝ ↦ x) (actionReturnMeasure M π s a) :=
  integrable_id_of_ae_mem_Icc (actionReturnMeasure_ae_mem_Icc M π s a)

end ReturnMeasures

end MDPDefinitions

/-! ### 2. Parametric and Softmax Policies -/

section ParametricPolicies

/-- A parametric stationary policy family `π_θ(· ∣ s) ∈ PMF A` indexed by `θ ∈ Θ`. -/
@[ext]
structure ParamPolicy (Θ S A : Type*) where
  /-- Stationary policy assigned to parameter `θ`. -/
  policy : Θ → S → PMF A

namespace ParamPolicy

variable {Θ S A : Type*} (π : ParamPolicy Θ S A)

/-- Stationary policy induced at parameter `θ`. -/
def toStationaryPolicy (θ : Θ) : MDP.StationaryPolicy S A := π.policy θ

@[simp, grind =]
lemma toStationaryPolicy_apply (θ : Θ) (s : S) : π.toStationaryPolicy θ s = π.policy θ s := by
  rfl

/-- Real-valued action probability `π_θ(a ∣ s)`. -/
def prob (θ : Θ) (s : S) (a : A) : ℝ := (π.policy θ s a).toReal

@[simp, grind =]
lemma prob_apply (θ : Θ) (s : S) (a : A) : π.prob θ s a = (π.policy θ s a).toReal := by rfl

lemma prob_nonneg (θ : Θ) (s : S) (a : A) : 0 ≤ π.prob θ s a := ENNReal.toReal_nonneg

@[grind =]
lemma sum_prob_eq_one [Fintype A] (θ : Θ) (s : S) : ∑ a : A, π.prob θ s a = 1 :=
  (π.policy θ s).isProbDist_toProbDist.sum_eq_one

lemma isProbDist_prob [Fintype A] (θ : Θ) (s : S) : IsProbDist (π.prob θ s) :=
  (π.policy θ s).isProbDist_toProbDist

end ParamPolicy

/-- General Boltzmann–softmax parametric policy with temperature `τ` and score function
`score : Θ → S → A → ℝ`, constructed via `ProbabilityTheory.gibbsPMF`. -/
def softmaxPolicy {Θ S A : Type*} [Fintype A] [Nonempty A] (τ : ℝ)
    (score : Θ → S → A → ℝ) : ParamPolicy Θ S A where
  policy θ s := gibbsPMF τ (score θ s)

@[grind =]
lemma softmaxPolicy_prob {Θ S A : Type*} [Fintype A] [Nonempty A] (τ : ℝ)
    (score : Θ → S → A → ℝ) (θ : Θ) (s : S) (a : A) :
    (softmaxPolicy τ score).prob θ s a = gibbsWeight τ (score θ s) a := by
  rw [ParamPolicy.prob_apply, softmaxPolicy, toReal_gibbsPMF_apply]

lemma softmaxPolicy_prob_pos {Θ S A : Type*} [Fintype A] [Nonempty A] (τ : ℝ)
    (score : Θ → S → A → ℝ) (θ : Θ) (s : S) (a : A) :
    0 < (softmaxPolicy τ score).prob θ s a := by
  rw [softmaxPolicy_prob]; exact gibbsWeight_pos τ (score θ s) a

/-- Linear-feature softmax policy on `EuclideanSpace ℝ (Fin d)` with feature map
`φ : S → A → EuclideanSpace ℝ (Fin d)` and temperature `τ`. -/
def linearSoftmaxPolicy {S A : Type*} [Fintype A] [Nonempty A] {d : ℕ} (τ : ℝ)
    (φ : S → A → EuclideanSpace ℝ (Fin d)) :
    ParamPolicy (EuclideanSpace ℝ (Fin d)) S A :=
  softmaxPolicy τ (fun θ s a ↦ ⟪θ, φ s a⟫_ℝ)

@[grind =]
lemma linearSoftmaxPolicy_prob {S A : Type*} [Fintype A] [Nonempty A] {d : ℕ} (τ : ℝ)
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d))
    (s : S) (a : A) :
    (linearSoftmaxPolicy τ φ).prob θ s a = gibbsWeight τ (fun b ↦ ⟪θ, φ s b⟫_ℝ) a := by
  rw [linearSoftmaxPolicy, softmaxPolicy_prob]

/-- Exact Fréchet derivative of `θ ↦ (linearSoftmaxPolicy τ φ).prob θ s a` for `τ ≠ 0`,
given by `innerSL ℝ ((π_θ(a ∣ s) / τ) • (φ s a - ∑ b, π_θ(b ∣ s) • φ s b))`. -/
theorem hasFDerivAt_linearSoftmaxPolicy_prob {S A : Type*} [Fintype A] [Nonempty A]
    {d : ℕ} {τ : ℝ} (hτ : τ ≠ 0) (φ : S → A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (s : S) (a : A) :
    HasFDerivAt (fun θ' ↦ (linearSoftmaxPolicy τ φ).prob θ' s a)
      (innerSL ℝ (((linearSoftmaxPolicy τ φ).prob θ s a / τ) •
        (φ s a - ∑ b : A, (linearSoftmaxPolicy τ φ).prob θ s b • φ s b))) θ := by
  let u : A → EuclideanSpace ℝ (Fin d) → ℝ := fun b θ' ↦ Real.exp (⟪θ', φ s b⟫_ℝ / τ)
  let Z : EuclideanSpace ℝ (Fin d) → ℝ := fun θ' ↦ ∑ b : A, u b θ'
  have hu_deriv : ∀ b θ', HasFDerivAt (u b) ((u b θ' / τ) • innerSL ℝ (φ s b)) θ' := by
    intro b θ'
    have hinner : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin d) ↦ ⟪η, φ s b⟫_ℝ)
        (innerSL ℝ (φ s b)) θ' := by
      have heq : (fun η : EuclideanSpace ℝ (Fin d) ↦ ⟪η, φ s b⟫_ℝ) =
          (innerSL ℝ (φ s b) : EuclideanSpace ℝ (Fin d) → ℝ) := by
        ext η; exact (real_inner_comm η (φ s b)).symm
      rw [heq]; exact (innerSL ℝ (φ s b)).hasFDerivAt
    have hdiv : HasFDerivAt (fun η ↦ ⟪η, φ s b⟫_ℝ / τ) (τ⁻¹ • innerSL ℝ (φ s b)) θ' := by
      simpa only [div_eq_inv_mul] using hinner.const_mul τ⁻¹
    convert hdiv.exp using 1
    ext v; simp only [u, smul_apply, smul_eq_mul, innerSL_apply_apply, div_eq_inv_mul]; ring
  have hZ_deriv : HasFDerivAt Z (∑ b : A, (u b θ / τ) • innerSL ℝ (φ s b)) θ :=
    HasFDerivAt.fun_sum fun b _ ↦ hu_deriv b θ
  have hZ_pos : 0 < Z θ := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hZ_inv : HasFDerivAt (fun θ' ↦ (Z θ')⁻¹)
      (-(Z θ ^ 2)⁻¹ • ∑ b : A, (u b θ / τ) • innerSL ℝ (φ s b)) θ :=
    (hasDerivAt_inv hZ_pos.ne').comp_hasFDerivAt θ hZ_deriv
  have hprod := (hu_deriv a θ).mul hZ_inv
  have hfun_eq : (fun θ' ↦ (linearSoftmaxPolicy τ φ).prob θ' s a) =
      fun θ' ↦ u a θ' * (Z θ')⁻¹ := by
    ext θ'; rw [linearSoftmaxPolicy_prob, gibbsWeight_def, div_eq_mul_inv]
  rw [hfun_eq]
  convert hprod using 1
  ext v
  have hp_eq : ∀ b, (linearSoftmaxPolicy τ φ).prob θ s b = u b θ / Z θ := fun b ↦ by
    rw [linearSoftmaxPolicy_prob, gibbsWeight_def]
  simp only [add_apply, sub_apply, smul_apply, FunLike.coe_sum,
    Finset.sum_apply, smul_eq_mul, innerSL_apply_apply, map_smul, map_sub, map_sum,
    hp_eq, div_mul_eq_mul_div, ← Finset.sum_div]
  have hZ_ne : Z θ ≠ 0 := hZ_pos.ne'
  field_simp [hZ_ne, hτ]; ring

end ParametricPolicies

/-! ### 3. Coherent Risk Measures, Upper-Tail CVaR, and Standing Assumptions -/

section CoherentRiskAndCVaR

/-- Upper `α`-tail Conditional Value-at-Risk `ρ_CVaR(μ; α) = ES_{1 - α}(μ)` on `Measure ℝ`,
bridging the loss-tail convention of `ProbabilityTheory.expectedShortfall`. -/
def upperTailCVaR (μ : Measure ℝ) (α : ℝ) : ℝ :=
  expectedShortfall μ (1 - α)

@[simp, grind =]
lemma upperTailCVaR_apply (μ : Measure ℝ) (α : ℝ) :
    upperTailCVaR μ α = expectedShortfall μ (1 - α) := by rfl

/-- At `α = 1`, `upperTailCVaR μ 1` equals the expectation `∫ x, x ∂μ`. -/
theorem upperTailCVaR_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    upperTailCVaR μ 1 = ∫ x, x ∂μ := by
  rw [upperTailCVaR_apply, sub_self, expectedShortfall_zero]

/-- **Rockafellar–Uryasev variational formula** for `upperTailCVaR`: for `α ∈ (0, 1)`,
`upperTailCVaR μ α = inf_{t ∈ ℝ} { t + α⁻¹ * ∫ x, max (x - t) 0 ∂μ }`. -/
theorem upperTailCVaR_eq_sInf_rockafellarUryasev {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ ↦ x) μ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    upperTailCVaR μ α =
      sInf (Set.range fun t : ℝ ↦ t + α⁻¹ * ∫ x, max (x - t) 0 ∂μ) := by
  have hβ : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  have hleast := isLeast_range_rockafellarUryasevObj hμ hβ
  have hrange : Set.range (rockafellarUryasevObj μ (1 - α)) =
      Set.range fun t : ℝ ↦ t + α⁻¹ * ∫ x, max (x - t) 0 ∂μ := by
    ext y; simp only [Set.mem_range, rockafellarUryasevObj_apply, sub_sub_cancel]
  rw [upperTailCVaR_apply, ← hrange, hleast.csInf_eq]

/-- `Lp ℝ 1 P` upper-tail CVaR is a coherent risk measure (`IsCoherentRiskMeasure`) for
`α ∈ (0, 1)`. -/
theorem isCoherentRiskMeasure_l1UpperTailCVaR {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsCoherentRiskMeasure (Lp.const 1 P (1 : ℝ)) (l1ExpectedShortfall P (1 - α)) :=
  isCoherentRiskMeasure_l1ExpectedShortfall ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩

/-- Finite-support upper `α`-tail Conditional Value-at-Risk `finCVaR p (1 - α) Z`. -/
def finUpperTailCVaR {Ω : Type*} [Fintype Ω] [Nonempty Ω] (p : Ω → ℝ) (α : ℝ)
    (Z : Ω → ℝ) : ℝ :=
  finCVaR p (1 - α) Z

@[simp, grind =]
lemma finUpperTailCVaR_apply {Ω : Type*} [Fintype Ω] [Nonempty Ω] (p : Ω → ℝ) (α : ℝ)
    (Z : Ω → ℝ) :
    finUpperTailCVaR p α Z = finCVaR p (1 - α) Z := by rfl

theorem finUpperTailCVaR_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] (p : Ω → ℝ)
    (Z : Ω → ℝ) : finUpperTailCVaR p 1 Z = ∑ ω : Ω, p ω * Z ω := by
  rw [finUpperTailCVaR_apply, sub_self, finCVaR_of_nonpos _ le_rfl]

theorem finUpperTailCVaR_zero {Ω : Type*} [Fintype Ω] [Nonempty Ω] (p : Ω → ℝ)
    (Z : Ω → ℝ) : finUpperTailCVaR p 0 Z = Finset.univ.sup' Finset.univ_nonempty Z := by
  rw [finUpperTailCVaR_apply, sub_zero, finCVaR_of_one_le _ le_rfl]

/-- Bridge identifying `finUpperTailCVaR p α Z` with `upperTailCVaR` of the pushforward law
`hp.toPMF.toMeasure.map Z` for `α ∈ (0, 1)`. -/
theorem finUpperTailCVaR_eq_upperTailCVaR {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {p : Ω → ℝ} (hp : IsProbDist p)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (Z : Ω → ℝ) :
    finUpperTailCVaR p α Z = upperTailCVaR (hp.toPMF.toMeasure.map Z) α := by
  have hβ : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  rw [finUpperTailCVaR_apply, finCVaR_eq_rvExpectedShortfall hp hβ Z,
    rvExpectedShortfall_apply, upperTailCVaR_apply]

/-- **Rockafellar–Uryasev variational formula** for `finUpperTailCVaR` when `α ∈ (0, 1)`. -/
theorem finUpperTailCVaR_eq_sInf_rockafellarUryasev {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {p : Ω → ℝ} (hp : IsProbDist p) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (Z : Ω → ℝ) :
    finUpperTailCVaR p α Z =
      sInf (Set.range fun t : ℝ ↦ t + α⁻¹ * ∑ ω : Ω, p ω * max (Z ω - t) 0) := by
  have hβ : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  rw [finUpperTailCVaR_apply, finCVaR_eq_sInf_rockafellarUryasev hp hβ Z]
  simp only [sub_sub_cancel]

/-- Upper mean–semideviation risk functional
`ρ_MSD(μ; α) =
  E[Z] + α * (E[(Z - E[Z])_+^2])^(1/2)` (`remark:Categorical-other`, `root.tex:484`). -/
def meanSemideviation (μ : Measure ℝ) (α : ℝ) : ℝ :=
  (∫ x, x ∂μ) + α * Real.sqrt (∫ x, (max (x - ∫ y, y ∂μ) 0) ^ 2 ∂μ)

@[simp, grind =]
lemma meanSemideviation_apply (μ : Measure ℝ) (α : ℝ) :
    meanSemideviation μ α =
      (∫ x, x ∂μ) + α * Real.sqrt (∫ x, (max (x - ∫ y, y ∂μ) 0) ^ 2 ∂μ) := by rfl

/-- Mean–semideviation is bounded above by mean–standard-deviation `meanStdRisk α id μ`
when `0 ≤ α` and `μ` has finite second moment. -/
theorem meanSemideviation_le_meanStdRisk {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 ≤ α) (hμ : MemLp (fun x : ℝ ↦ x) 2 μ) :
    meanSemideviation μ α ≤ meanStdRisk α (fun x : ℝ ↦ x) μ := by
  rw [meanSemideviation_apply, meanStdRisk_def]
  have hint_sq : Integrable (fun x : ℝ ↦ (x - ∫ y, y ∂μ) ^ 2) μ :=
    (hμ.sub (memLp_const (∫ y, y ∂μ))).integrable_sq
  have hint_pos : Integrable (fun x : ℝ ↦ (max (x - ∫ y, y ∂μ) 0) ^ 2) μ := by
    refine hint_sq.mono (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    rcases le_total (x - ∫ y, y ∂μ) 0 with h | h
    · rw [max_eq_right h, zero_pow two_ne_zero]; exact sq_nonneg _
    · rw [max_eq_left h]
  have hle : ∫ x, (max (x - ∫ y, y ∂μ) 0) ^ 2 ∂μ ≤ variance (fun x : ℝ ↦ x) μ := by
    rw [variance_eq_integral hμ.aemeasurable]
    refine integral_mono hint_pos hint_sq fun x ↦ ?_
    rcases le_total (x - ∫ y, y ∂μ) 0 with h | h
    · rw [max_eq_right h, zero_pow two_ne_zero]; exact sq_nonneg _
    · rw [max_eq_left h]
  gcongr

/-- **L₁-Lipschitz risk continuity** (`lemma:OptimGap` proof, `root.tex:989`):
`|ρ μ - ρ ν| ≤ L₁ * ∫ x in [zMin, zMax], |cdf μ x - cdf ν x|` for probability measures
supported a.e. in `[zMin, zMax]`. -/
def IsL1LipschitzRisk (zMin zMax L₁ : ℝ) (ρ : Measure ℝ → ℝ) : Prop :=
  0 ≤ L₁ ∧ ∀ ⦃μ ν : Measure ℝ⦄ [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    (∀ᵐ x ∂μ, x ∈ Set.Icc zMin zMax) → (∀ᵐ x ∂ν, x ∈ Set.Icc zMin zMax) →
    |ρ μ - ρ ν| ≤
      L₁ * ∫ x in Set.Icc zMin zMax, |ProbabilityTheory.cdf μ x - ProbabilityTheory.cdf ν x|

@[simp, grind =]
lemma isL1LipschitzRisk_iff {zMin zMax L₁ : ℝ} {ρ : Measure ℝ → ℝ} :
    IsL1LipschitzRisk zMin zMax L₁ ρ ↔
      0 ≤ L₁ ∧ ∀ ⦃μ ν : Measure ℝ⦄ [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        (∀ᵐ x ∂μ, x ∈ Set.Icc zMin zMax) → (∀ᵐ x ∂ν, x ∈ Set.Icc zMin zMax) →
        |ρ μ - ρ ν| ≤
          L₁ * ∫ x in Set.Icc zMin zMax,
            |ProbabilityTheory.cdf μ x - ProbabilityTheory.cdf ν x| := Iff.rfl

private lemma cdf_sub_eq_zero_of_notMem_Icc {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {zMin zMax : ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc zMin zMax)
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc zMin zMax) {x : ℝ} (hx : x ∉ Set.Icc zMin zMax) :
    ProbabilityTheory.cdf μ x - ProbabilityTheory.cdf ν x = 0 := by
  rcases lt_or_ge x zMin with hlt | hge
  · rw [Measure.cdf_eq_zero_of_ae_lt μ (hμ.mono fun _ hy ↦ hlt.trans_le hy.1),
      Measure.cdf_eq_zero_of_ae_lt ν (hν.mono fun _ hy ↦ hlt.trans_le hy.1), sub_self]
  · have hgt : zMax < x := by by_contra hle; exact hx ⟨hge, not_lt.mp hle⟩
    rw [Measure.cdf_eq_one_of_ae_le μ (hμ.mono fun _ hy ↦ hy.2.trans hgt.le),
      Measure.cdf_eq_one_of_ae_le ν (hν.mono fun _ hy ↦ hy.2.trans hgt.le), sub_self]

private lemma integral_quantile_sub_eq_setIntegral_cdf_sub {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {zMin zMax : ℝ}
    (hμ_supp : ∀ᵐ x ∂μ, x ∈ Set.Icc zMin zMax) (hν_supp : ∀ᵐ x ∂ν, x ∈ Set.Icc zMin zMax)
    (hdiff_int01 : Integrable (fun u ↦ μ.quantile u - ν.quantile u)
      (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ∫ u in Set.Ioo (0 : ℝ) 1, |μ.quantile u - ν.quantile u| =
      ∫ x in Set.Icc zMin zMax, |ProbabilityTheory.cdf μ x - ProbabilityTheory.cdf ν x| := by
  have hcdf_meas : Measurable (fun x : ℝ ↦
      |ProbabilityTheory.cdf μ x - ProbabilityTheory.cdf ν x|) :=
    continuous_abs.measurable.comp ((monotone_cdf μ).measurable.sub (monotone_cdf ν).measurable)
  have hcdf_int_Icc : IntegrableOn (fun x : ℝ ↦
      |ProbabilityTheory.cdf μ x - ProbabilityTheory.cdf ν x|) (Set.Icc zMin zMax) := by
    refine IntegrableOn.of_bound measure_Icc_lt_top hcdf_meas.aestronglyMeasurable 2
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    calc |ProbabilityTheory.cdf μ x - ProbabilityTheory.cdf ν x|
        ≤ |ProbabilityTheory.cdf μ x| + |ProbabilityTheory.cdf ν x| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add
          (by rw [abs_of_nonneg (cdf_nonneg μ x)]; exact cdf_le_one μ x)
          (by rw [abs_of_nonneg (cdf_nonneg ν x)]; exact cdf_le_one ν x)
      _ = 2 := by norm_num
  have hlhs : ENNReal.ofReal (∫ u in Set.Ioo (0 : ℝ) 1, |μ.quantile u - ν.quantile u|) =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖μ.quantile u - ν.quantile u‖ₑ := by
    rw [ofReal_integral_eq_lintegral_ofReal hdiff_int01.abs (ae_of_all _ fun _ ↦ abs_nonneg _)]
    exact lintegral_congr fun u ↦ (Real.eNorm_eq_ofReal_abs _).symm
  have hrhs : ENNReal.ofReal
      (∫ x in Set.Icc zMin zMax, |ProbabilityTheory.cdf μ x - ProbabilityTheory.cdf ν x|) =
      ∫⁻ x, ‖ProbabilityTheory.cdf μ x - ProbabilityTheory.cdf ν x‖ₑ := by
    rw [ofReal_integral_eq_lintegral_ofReal hcdf_int_Icc (ae_of_all _ fun _ ↦ abs_nonneg _),
      ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ Set.Icc zMin zMax
    · simp [hx, Real.eNorm_eq_ofReal_abs]
    · simp [hx, cdf_sub_eq_zero_of_notMem_Icc hμ_supp hν_supp hx]
  have heq_enn : ENNReal.ofReal (∫ u in Set.Ioo (0 : ℝ) 1, |μ.quantile u - ν.quantile u|) =
      ENNReal.ofReal (∫ x in Set.Icc zMin zMax,
        |ProbabilityTheory.cdf μ x - ProbabilityTheory.cdf ν x|) := by
    rw [hlhs, hrhs]; exact TauCeti.lintegral_enorm_quantile_sub_eq_lintegral_enorm_cdf_sub μ ν
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ ↦ abs_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _)).mp heq_enn

/-- **Upper-tail CVaR at level `α ∈ (0, 1)` is `α⁻¹`-Lipschitz in the `L¹`-CDF distance**
on `[zMin, zMax]`. -/
theorem isL1LipschitzRisk_upperTailCVaR {zMin zMax α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsL1LipschitzRisk zMin zMax α⁻¹ (fun μ ↦ upperTailCVaR μ α) := by
  refine ⟨inv_nonneg.mpr hα.1.le, fun μ ν _ _ hμ_supp hν_supp ↦ ?_⟩
  have hqμ := (Measure.integrableOn_quantile_iff μ).mpr (integrable_id_of_ae_mem_Icc hμ_supp)
  have hqν := (Measure.integrableOn_quantile_iff ν).mpr (integrable_id_of_ae_mem_Icc hν_supp)
  have hsub_oo : Set.Ioo (1 - α) 1 ⊆ Set.Ioo (0 : ℝ) 1 :=
    Set.Ioo_subset_Ioo (sub_nonneg.mpr hα.2.le) le_rfl
  have hdiff_int01 := hqμ.sub hqν
  have hstep1 : |upperTailCVaR μ α - upperTailCVaR ν α| ≤
      α⁻¹ * ∫ u in Set.Ioo (0 : ℝ) 1, |μ.quantile u - ν.quantile u| := by
    rw [upperTailCVaR_apply, upperTailCVaR_apply, expectedShortfall_apply,
      expectedShortfall_apply, sub_sub_cancel, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr hα.1), ← integral_sub (hqμ.mono_set hsub_oo)
        (hqν.mono_set hsub_oo)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hα.1.le)
    calc |∫ u in Set.Ioo (1 - α) 1, (μ.quantile u - ν.quantile u)|
        = ‖∫ u in Set.Ioo (1 - α) 1, (μ.quantile u - ν.quantile u)‖ := rfl
      _ ≤ ∫ u in Set.Ioo (1 - α) 1, ‖μ.quantile u - ν.quantile u‖ :=
          norm_integral_le_integral_norm (fun u ↦ μ.quantile u - ν.quantile u)
      _ ≤ ∫ u in Set.Ioo (0 : ℝ) 1, ‖μ.quantile u - ν.quantile u‖ :=
          setIntegral_mono_set hdiff_int01.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
            (ae_of_all _ hsub_oo)
  rw [← integral_quantile_sub_eq_setIntegral_cdf_sub hμ_supp hν_supp hdiff_int01]
  exact hstep1

/-- Expectation `μ ↦ ∫ x, x ∂μ` is `1`-Lipschitz in the `L¹`-CDF distance on `[zMin, zMax]`. -/
theorem isL1LipschitzRisk_mean (zMin zMax : ℝ) :
    IsL1LipschitzRisk zMin zMax 1 (fun μ ↦ ∫ x, x ∂μ) := by
  refine ⟨zero_le_one, fun μ ν _ _ hμ_supp hν_supp ↦ ?_⟩
  dsimp only
  have hqμ := (Measure.integrableOn_quantile_iff μ).mpr (integrable_id_of_ae_mem_Icc hμ_supp)
  have hqν := (Measure.integrableOn_quantile_iff ν).mpr (integrable_id_of_ae_mem_Icc hν_supp)
  have hdiff_int01 := hqμ.sub hqν
  rw [one_mul, ← integral_quantile_sub_eq_setIntegral_cdf_sub hμ_supp hν_supp hdiff_int01,
    ← Measure.setIntegral_quantile_eq_integral μ, ← Measure.setIntegral_quantile_eq_integral ν,
    ← integral_sub hqμ hqν]
  exact norm_integral_le_integral_norm (fun u ↦ μ.quantile u - ν.quantile u)

/-- **PDF gradient boundedness** (density-regularity interface for §2.2, `root.tex:214`):
parametric family of probability densities `density θ` on `(Ω, μ₀)` whose parameter derivative
exists `μ₀`-a.e. and is uniformly bounded in norm. -/
structure PdfGradientBound (Θ Ω : Type*) [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [MeasurableSpace Ω] (μ₀ : Measure Ω) where
  /-- Probability density `f_{Z_θ}(ω)` with respect to `μ₀`. -/
  density : Θ → Ω → ℝ
  /-- Parameter Fréchet derivative `∂_θ f_{Z_θ}(ω)`. -/
  gradDensity : Θ → Ω → Θ →L[ℝ] ℝ
  /-- Uniform gradient norm bound `M ≥ 0`. -/
  bound : ℝ
  /-- Nonnegativity of the gradient bound. -/
  bound_nonneg : 0 ≤ bound
  /-- Measurability of each density `density θ`. -/
  measurable_density : ∀ θ, Measurable (density θ)
  /-- Nonnegativity of each density `density θ`. -/
  density_nonneg : ∀ θ ω, 0 ≤ density θ ω
  /-- Normalization `∫ ω, density θ ω ∂μ₀ = 1`. -/
  integral_density : ∀ θ, ∫ ω, density θ ω ∂μ₀ = 1
  /-- Almost-everywhere Fréchet differentiability in `θ`. -/
  hasFDerivAt_density :
    ∀ᵐ ω ∂μ₀, ∀ θ, HasFDerivAt (fun θ' ↦ density θ' ω) (gradDensity θ ω) θ
  /-- Uniform bound `‖gradDensity θ ω‖ ≤ bound` almost everywhere. -/
  norm_gradDensity_le : ∀ᵐ ω ∂μ₀, ∀ θ, ‖gradDensity θ ω‖ ≤ bound

namespace PdfGradientBound

variable {Θ Ω : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [MeasurableSpace Ω] {μ₀ : Measure Ω} (P : PdfGradientBound Θ Ω μ₀)

/-- Induced probability measure `μ₀.withDensity (ofReal ∘ density θ)`. -/
def law (θ : Θ) : Measure Ω :=
  μ₀.withDensity fun ω ↦ ENNReal.ofReal (P.density θ ω)

lemma law_def (θ : Θ) :
    P.law θ = μ₀.withDensity fun ω ↦ ENNReal.ofReal (P.density θ ω) := by rfl

lemma law_absolutelyContinuous (θ : Θ) : P.law θ ≪ μ₀ :=
  withDensity_absolutelyContinuous _ _

theorem ae_law_hasFDerivAt_density (θ : Θ) :
    ∀ᵐ ω ∂(P.law θ), HasFDerivAt (fun θ' ↦ P.density θ' ω) (P.gradDensity θ ω) θ :=
  (P.law_absolutelyContinuous θ).ae_le (P.hasFDerivAt_density.mono fun _ h ↦ h θ)

theorem ae_law_norm_gradDensity_le (θ : Θ) :
    ∀ᵐ ω ∂(P.law θ), ‖P.gradDensity θ ω‖ ≤ P.bound :=
  (P.law_absolutelyContinuous θ).ae_le (P.norm_gradDensity_le.mono fun _ h ↦ h θ)

end PdfGradientBound

/-- **General risk envelope constraints** (`remark:Categorical-other`, `root.tex:475–482`):
equality constraints `eqCon` (affine in `ξ`) and inequality constraints `ineqCon` (convex in
`ξ`), with a Slater strictly feasible point `ξ_bar` at each parameter `θ` and uniformly bounded
constraint parameter gradients. -/
structure RiskEnvelopeSpec (Θ Ω E I : Type*) [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [MeasurableSpace Ω] (μ₀ : Measure Ω) where
  /-- Underlying density family `f_{Z_θ}`. -/
  density : Θ → Ω → ℝ
  /-- Equality constraints `g_e(ξ, f)`. -/
  eqCon : E → (Ω → ℝ) → (Ω → ℝ) → ℝ
  /-- Inequality constraints `h_i(ξ, f)`. -/
  ineqCon : I → (Ω → ℝ) → (Ω → ℝ) → ℝ
  /-- Parameter derivatives of `θ ↦ g_e(ξ, f_{Z_θ})`. -/
  gradEqCon : E → (Ω → ℝ) → Θ → Θ →L[ℝ] ℝ
  /-- Parameter derivatives of `θ ↦ h_i(ξ, f_{Z_θ})`. -/
  gradIneqCon : I → (Ω → ℝ) → Θ → Θ →L[ℝ] ℝ
  /-- Uniform constraint gradient bound `M > 0`. -/
  gradBound : ℝ
  /-- Strict positivity `0 < gradBound`. -/
  gradBound_pos : 0 < gradBound
  /-- Affinity of each equality constraint `g_e(·, f)` in `ξ`. -/
  eqCon_affine : ∀ e f (ξ₁ ξ₂ : Ω → ℝ) {a b : ℝ}, a + b = 1 →
    eqCon e (a • ξ₁ + b • ξ₂) f = a * eqCon e ξ₁ f + b * eqCon e ξ₂ f
  /-- Convexity of each inequality constraint `h_i(·, f)` in `ξ`. -/
  ineqCon_convex : ∀ i f (ξ₁ ξ₂ : Ω → ℝ) {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
    ineqCon i (a • ξ₁ + b • ξ₂) f ≤ a * ineqCon i ξ₁ f + b * ineqCon i ξ₂ f
  /-- Existence of a strictly feasible Slater point `ξ_bar` at every `θ`. -/
  exists_slater : ∀ θ, ∃ ξ : Ω → ℝ, (∀ ω, 0 ≤ ξ ω) ∧
    (∫ ω, ξ ω * density θ ω ∂μ₀ = 1) ∧
    (∀ e, eqCon e ξ (density θ) = 0) ∧ (∀ i, ineqCon i ξ (density θ) < 0)
  /-- Fréchet differentiability of equality constraints in `θ`. -/
  hasFDerivAt_eqCon : ∀ e ξ θ, (∀ ω, 0 ≤ ξ ω) → (∫ ω, ξ ω * density θ ω ∂μ₀ = 1) →
    HasFDerivAt (fun θ' ↦ eqCon e ξ (density θ')) (gradEqCon e ξ θ) θ
  /-- Fréchet differentiability of inequality constraints in `θ`. -/
  hasFDerivAt_ineqCon : ∀ i ξ θ, (∀ ω, 0 ≤ ξ ω) → (∫ ω, ξ ω * density θ ω ∂μ₀ = 1) →
    HasFDerivAt (fun θ' ↦ ineqCon i ξ (density θ')) (gradIneqCon i ξ θ) θ
  /-- Uniform bound on equality-constraint gradients. -/
  norm_gradEqCon_le : ∀ e ξ θ, (∀ ω, 0 ≤ ξ ω) → (∫ ω, ξ ω * density θ ω ∂μ₀ = 1) →
    ‖gradEqCon e ξ θ‖ ≤ gradBound
  /-- Uniform bound on inequality-constraint gradients. -/
  norm_gradIneqCon_le : ∀ i ξ θ, (∀ ω, 0 ≤ ξ ω) → (∫ ω, ξ ω * density θ ω ∂μ₀ = 1) →
    ‖gradIneqCon i ξ θ‖ ≤ gradBound

namespace RiskEnvelopeSpec

variable {Θ Ω E I : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [MeasurableSpace Ω] {μ₀ : Measure Ω} (R : RiskEnvelopeSpec Θ Ω E I μ₀)

/-- Risk envelope `U(f)` of feasible Radon–Nikodym weights `ξ ≥ 0` satisfying `∫ ξ f dμ₀ = 1`
and all equality/inequality constraints. -/
def envelope (f : Ω → ℝ) : Set (Ω → ℝ) :=
  {ξ | (∀ ω, 0 ≤ ξ ω) ∧ (∫ ω, ξ ω * f ω ∂μ₀ = 1) ∧
    (∀ e, R.eqCon e ξ f = 0) ∧ (∀ i, R.ineqCon i ξ f ≤ 0)}

@[simp, grind =]
lemma mem_envelope_iff {f ξ : Ω → ℝ} :
    ξ ∈ R.envelope f ↔ (∀ ω, 0 ≤ ξ ω) ∧ (∫ ω, ξ ω * f ω ∂μ₀ = 1) ∧
      (∀ e, R.eqCon e ξ f = 0) ∧ (∀ i, R.ineqCon i ξ f ≤ 0) := Iff.rfl

/-- At every parameter `θ`, `R.envelope (R.density θ)` is nonempty (via the Slater point). -/
theorem envelope_nonempty (θ : Θ) : (R.envelope (R.density θ)).Nonempty := by
  obtain ⟨ξ, hnn, hint, heq, hineq⟩ := R.exists_slater θ
  exact ⟨ξ, hnn, hint, heq, fun i ↦ (hineq i).le⟩

/-- At every parameter `θ`, `R.envelope (R.density θ)` is convex. -/
theorem convex_envelope (θ : Θ) : Convex ℝ (R.envelope (R.density θ)) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ a b ha hb hab
  refine ⟨fun ω ↦ add_nonneg (mul_nonneg ha (hξ₁.1 ω)) (mul_nonneg hb (hξ₂.1 ω)), ?_,
    fun e ↦ ?_, fun i ↦ ?_⟩
  · have hfun : (fun ω ↦ (a • ξ₁ + b • ξ₂) ω * R.density θ ω) =
        fun ω ↦ a * (ξ₁ ω * R.density θ ω) + b * (ξ₂ ω * R.density θ ω) := by
      ext ω; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hi₁ := integrable_of_integral_eq_one hξ₁.2.1
    have hi₂ := integrable_of_integral_eq_one hξ₂.2.1
    rw [hfun, integral_add (hi₁.const_mul a) (hi₂.const_mul b),
      integral_const_mul, integral_const_mul, hξ₁.2.1, hξ₂.2.1, mul_one, mul_one, hab]
  · rw [R.eqCon_affine e (R.density θ) ξ₁ ξ₂ hab, hξ₁.2.2.1 e, hξ₂.2.2.1 e]; ring
  · have h1 : a * R.ineqCon i ξ₁ (R.density θ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ha (hξ₁.2.2.2 i)
    have h2 : b * R.ineqCon i ξ₂ (R.density θ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hb (hξ₂.2.2.2 i)
    linarith [R.ineqCon_convex i (R.density θ) ξ₁ ξ₂ ha hb hab]

end RiskEnvelopeSpec

end CoherentRiskAndCVaR

/-! ### 4. Affine Bootstrap, Signed-Measure Derivatives, and Discrete Projections -/

section PushforwardAndDerivatives

/-- Affine bootstrap map `b_{c, γ}(z) = c + γ * z` (`Section 2.3`, `root.tex:236`). -/
def affineBootstrap (c γ z : ℝ) : ℝ := c + γ * z

@[simp, grind =]
lemma affineBootstrap_apply (c γ z : ℝ) : affineBootstrap c γ z = c + γ * z := by rfl

@[fun_prop]
lemma continuous_affineBootstrap (c γ : ℝ) : Continuous (affineBootstrap c γ) := by
  unfold affineBootstrap; fun_prop

@[fun_prop]
lemma measurable_affineBootstrap (c γ : ℝ) : Measurable (affineBootstrap c γ) :=
  (continuous_affineBootstrap c γ).measurable

/-- Composition law `b_{c₁, γ₁} ∘ b_{c₂, γ₂} = b_{c₁ + γ₁ * c₂, γ₁ * γ₂}`. -/
theorem affineBootstrap_comp (c₁ γ₁ c₂ γ₂ : ℝ) :
    affineBootstrap c₁ γ₁ ∘ affineBootstrap c₂ γ₂ =
      affineBootstrap (c₁ + γ₁ * c₂) (γ₁ * γ₂) := by
  ext z; simp only [Function.comp_apply, affineBootstrap_apply]; ring

/-- Affine pushforward operator `(b_{c, γ})_# ν` on positive Borel measures `Measure ℝ`. -/
def affinePushforward (c γ : ℝ) (ν : Measure ℝ) : Measure ℝ := ν.map (affineBootstrap c γ)

lemma affinePushforward_def (c γ : ℝ) (ν : Measure ℝ) :
    affinePushforward c γ ν = ν.map (affineBootstrap c γ) := by rfl

@[simp, grind =]
lemma affinePushforward_apply (c γ : ℝ) (ν : Measure ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    affinePushforward c γ ν A = ν (affineBootstrap c γ ⁻¹' A) :=
  Measure.map_apply (measurable_affineBootstrap c γ) hA

scoped instance instIsProbabilityMeasureAffinePushforward (c γ : ℝ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (affinePushforward c γ ν) := by
  rw [affinePushforward_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_affineBootstrap c γ).aemeasurable).mpr
    inferInstance

theorem isProbabilityMeasure_affinePushforward (c γ : ℝ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (affinePushforward c γ ν) := inferInstance

@[simp]
theorem affinePushforward_dirac (c γ x : ℝ) :
    affinePushforward c γ (Measure.dirac x) = Measure.dirac (affineBootstrap c γ x) :=
  Measure.map_dirac' (measurable_affineBootstrap c γ) x

/-- Pushforward of a signed measure along any measurable map (`Definition 1`,
`def:pushforward`, `root.tex:231–234`). -/
def signedMap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (f : α → β)
    (ν : SignedMeasure α) : SignedMeasure β := ν.map f

lemma signedMap_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (ν : SignedMeasure α) {A : Set β}
    (hA : MeasurableSet A) : signedMap f ν A = ν (f ⁻¹' A) := VectorMeasure.map_apply ν hf hA

/-- Affine pushforward `(b_{c, γ})_#` on signed Borel measures `SignedMeasure ℝ`. -/
def signedAffinePushforward (c γ : ℝ) (ν : SignedMeasure ℝ) : SignedMeasure ℝ :=
  signedMap (affineBootstrap c γ) ν

@[simp, grind =]
lemma signedAffinePushforward_apply (c γ : ℝ) (ν : SignedMeasure ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) :
    signedAffinePushforward c γ ν A = ν (affineBootstrap c γ ⁻¹' A) :=
  signedMap_apply (measurable_affineBootstrap c γ) ν hA

scoped instance instIsFiniteMeasureAffinePushforward (c γ : ℝ) (ν : Measure ℝ)
    [IsFiniteMeasure ν] : IsFiniteMeasure (affinePushforward c γ ν) := by
  rw [affinePushforward_def]
  exact (Measure.isFiniteMeasure_map_iff (measurable_affineBootstrap c γ).aemeasurable).mpr
    inferInstance

/-- Compatibility of `signedAffinePushforward` and `affinePushforward` via `toSignedMeasure`. -/
theorem signedAffinePushforward_toSignedMeasure (c γ : ℝ) (ν : Measure ℝ)
    [IsFiniteMeasure ν] :
    signedAffinePushforward c γ ν.toSignedMeasure =
      (affinePushforward c γ ν).toSignedMeasure := by
  ext A hA
  rw [signedAffinePushforward_apply c γ ν.toSignedMeasure hA,
    Measure.toSignedMeasure_apply_measurable ((measurable_affineBootstrap c γ) hA),
    Measure.toSignedMeasure_apply_measurable hA,
    affinePushforward_def, map_measureReal_apply (measurable_affineBootstrap c γ) hA]

@[simp]
theorem signedAffinePushforward_zero (c γ : ℝ) : signedAffinePushforward c γ 0 = 0 :=
  VectorMeasure.map_zero _

@[simp]
theorem signedAffinePushforward_add (c γ : ℝ) (μ ν : SignedMeasure ℝ) :
    signedAffinePushforward c γ (μ + ν) =
      signedAffinePushforward c γ μ + signedAffinePushforward c γ ν :=
  VectorMeasure.map_add μ ν (affineBootstrap c γ)

@[simp]
theorem signedAffinePushforward_smul (c γ w : ℝ) (ν : SignedMeasure ℝ) :
    signedAffinePushforward c γ (w • ν) = w • signedAffinePushforward c γ ν :=
  VectorMeasure.map_smul w

/-- **Appendix A Proposition 3 (`prop: pushforward props`, `root.tex:696–718`, linearity)**:
`(b_{c, γ})_# (∑ i ∈ s, w i • μ i) = ∑ i ∈ s, w i • (b_{c, γ})_# (μ i)`. -/
theorem signedAffinePushforward_sum {ι : Type*} (s : Finset ι) (c γ : ℝ) (w : ι → ℝ)
    (μ : ι → SignedMeasure ℝ) :
    signedAffinePushforward c γ (∑ i ∈ s, w i • μ i) =
      ∑ i ∈ s, w i • signedAffinePushforward c γ (μ i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, signedAffinePushforward_add, signedAffinePushforward_smul,
        ih, Finset.sum_insert ha]

/-- Scalar `1`-parameter measure derivative `HasMeasureDeriv η dη θ₀`: for every measurable
set `A`, `θ ↦ (η θ).real A` has derivative `dη A` at `θ₀`. -/
def HasMeasureDeriv {α : Type*} [MeasurableSpace α] (η : ℝ → Measure α)
    (dη : SignedMeasure α) (θ₀ : ℝ) : Prop :=
  ∀ A : Set α, MeasurableSet A → HasDerivAt (fun θ ↦ (η θ).real A) (dη A) θ₀

@[simp, grind =]
lemma hasMeasureDeriv_iff {α : Type*} [MeasurableSpace α] {η : ℝ → Measure α}
    {dη : SignedMeasure α} {θ₀ : ℝ} :
    HasMeasureDeriv η dη θ₀ ↔
      ∀ A : Set α, MeasurableSet A → HasDerivAt (fun θ ↦ (η θ).real A) (dη A) θ₀ := Iff.rfl

/-- Multi-parameter measure gradient `HasMeasureGrad η dη θ₀`: for every measurable set `A`,
`θ ↦ (η θ).real A` has Fréchet derivative `v ↦ dη v A` at `θ₀`. -/
def HasMeasureGrad {Θ α : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [MeasurableSpace α] (η : Θ → Measure α) (dη : Θ → SignedMeasure α) (θ₀ : Θ) : Prop :=
  ∀ A : Set α, MeasurableSet A →
    ∃ L : Θ →L[ℝ] ℝ, (∀ v : Θ, L v = dη v A) ∧ HasFDerivAt (fun θ ↦ (η θ).real A) L θ₀

@[simp, grind =]
lemma hasMeasureGrad_iff {Θ α : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [MeasurableSpace α] {η : Θ → Measure α} {dη : Θ → SignedMeasure α} {θ₀ : Θ} :
    HasMeasureGrad η dη θ₀ ↔
      ∀ A : Set α, MeasurableSet A →
        ∃ L : Θ →L[ℝ] ℝ, (∀ v : Θ, L v = dη v A) ∧
          HasFDerivAt (fun θ ↦ (η θ).real A) L θ₀ := Iff.rfl

/-- Directional specialization of `HasMeasureGrad` to `HasMeasureDeriv` along `t ↦ θ₀ + t • v`. -/
theorem HasMeasureGrad.hasMeasureDeriv_line {Θ α : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [MeasurableSpace α] {η : Θ → Measure α}
    {dη : Θ → SignedMeasure α} {θ₀ : Θ} (h : HasMeasureGrad η dη θ₀) (v : Θ) :
    HasMeasureDeriv (fun t : ℝ ↦ η (θ₀ + t • v)) (dη v) 0 := by
  intro A hA
  obtain ⟨L, hL_eq, hL_deriv⟩ := h A hA
  have hline : HasDerivAt (fun t : ℝ ↦ θ₀ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ₀
  have hL0 : HasFDerivAt (fun θ ↦ (η θ).real A) L (θ₀ + (0 : ℝ) • v) := by simpa using hL_deriv
  have hcomp := hL0.comp_hasDerivAt 0 hline
  rw [hL_eq v] at hcomp
  exact hcomp

/-- **Appendix A Proposition 3 (`prop: pushforward props`, scalar derivative commutation)**:
`∇_θ ((b_{c, γ})_# η_θ) = (b_{c, γ})_# (∇_θ η_θ)`. -/
theorem hasMeasureDeriv_affinePushforward {η : ℝ → Measure ℝ} {dη : SignedMeasure ℝ}
    {θ₀ c γ : ℝ} (h : HasMeasureDeriv η dη θ₀) :
    HasMeasureDeriv (fun θ ↦ affinePushforward c γ (η θ))
      (signedAffinePushforward c γ dη) θ₀ := by
  intro A hA
  have hderiv := h (affineBootstrap c γ ⁻¹' A) ((measurable_affineBootstrap c γ) hA)
  have heq : (fun θ ↦ (affinePushforward c γ (η θ)).real A) =
      fun θ ↦ (η θ).real (affineBootstrap c γ ⁻¹' A) := by
    ext θ; rw [affinePushforward_def, map_measureReal_apply (measurable_affineBootstrap c γ) hA]
  rw [heq, signedAffinePushforward_apply c γ dη hA]; exact hderiv

/-- **Appendix A Proposition 3 (`prop: pushforward props`, Fréchet gradient commutation)**:
`∇_θ ((b_{c, γ})_# η_θ) = (b_{c, γ})_# (∇_θ η_θ)` for multi-dimensional `θ ∈ Θ`. -/
theorem hasMeasureGrad_affinePushforward {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {η : Θ → Measure ℝ} {dη : Θ → SignedMeasure ℝ} {θ₀ : Θ} {c γ : ℝ}
    (h : HasMeasureGrad η dη θ₀) :
    HasMeasureGrad (fun θ ↦ affinePushforward c γ (η θ))
      (fun v ↦ signedAffinePushforward c γ (dη v)) θ₀ := by
  intro A hA
  have hpre : MeasurableSet (affineBootstrap c γ ⁻¹' A) :=
    (measurable_affineBootstrap c γ) hA
  obtain ⟨L, hL_eq, hL_deriv⟩ := h (affineBootstrap c γ ⁻¹' A) hpre
  refine ⟨L, fun v ↦ ?_, ?_⟩
  · rw [signedAffinePushforward_apply c γ (dη v) hA, hL_eq v]
  · have heq : (fun θ ↦ (affinePushforward c γ (η θ)).real A) =
        fun θ ↦ (η θ).real (affineBootstrap c γ ⁻¹' A) := by
      ext θ; rw [affinePushforward_def, map_measureReal_apply (measurable_affineBootstrap c γ) hA]
    rwa [heq]

private lemma signedMeasure_finset_sum_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → SignedMeasure α) (A : Set α) :
    (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih => simp [Finset.sum_insert ha, ih]

private lemma finset_sum_ofReal_smul_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (w : ι → ℝ) (η : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, ENNReal.ofReal (w i) • η i) A = ∑ i ∈ s, ENNReal.ofReal (w i) * η i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih => simp [Finset.sum_insert ha, ih]

private lemma finset_sum_ofReal_smul_real {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) {η : ι → Measure α}
    (hη : ∀ i ∈ s, IsFiniteMeasure (η i)) (A : Set α) :
    (∑ i ∈ s, ENNReal.ofReal (w i) • η i).real A = ∑ i ∈ s, w i * (η i).real A := by
  rw [measureReal_def, finset_sum_ofReal_smul_apply,
    ENNReal.toReal_sum (fun i hi ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (@measure_ne_top _ _ (η i) (hη i hi) A))]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw i hi), measureReal_def]

/-- Mixture product rule for `HasMeasureDeriv`: differentiating
`θ ↦ ∑ i ∈ s, ENNReal.ofReal (w θ i) • η i θ` yields
`∑ i ∈ s, (dw i • (η i θ₀).toSignedMeasure + w θ₀ i • dη i)`. -/
theorem hasMeasureDeriv_finset_sum_smul {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    {w : ℝ → ι → ℝ} {dw : ι → ℝ} {η : ι → ℝ → Measure α} {dη : ι → SignedMeasure α}
    {θ₀ : ℝ} (hw_nn : ∀ θ, ∀ i ∈ s, 0 ≤ w θ i)
    (hw_deriv : ∀ i ∈ s, HasDerivAt (fun θ ↦ w θ i) (dw i) θ₀)
    [hη_fin : ∀ i θ, IsFiniteMeasure (η i θ)]
    (hη_deriv : ∀ i ∈ s, HasMeasureDeriv (η i) (dη i) θ₀) :
    HasMeasureDeriv (fun θ ↦ ∑ i ∈ s, ENNReal.ofReal (w θ i) • η i θ)
      (∑ i ∈ s, (dw i • (η i θ₀).toSignedMeasure + w θ₀ i • dη i)) θ₀ := by
  intro A hA
  have hfun : (fun θ ↦ (∑ i ∈ s, ENNReal.ofReal (w θ i) • η i θ).real A) =
      fun θ ↦ ∑ i ∈ s, w θ i * (η i θ).real A :=
    funext fun θ ↦ finset_sum_ofReal_smul_real s (hw_nn θ) (fun i _ ↦ hη_fin i θ) A
  have hval : (∑ i ∈ s, (dw i • (η i θ₀).toSignedMeasure + w θ₀ i • dη i)) A =
      ∑ i ∈ s, (dw i * (η i θ₀).real A + w θ₀ i * dη i A) := by
    rw [signedMeasure_finset_sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.toSignedMeasure_apply_measurable hA]
  rw [hfun, hval]
  exact HasDerivAt.fun_sum fun i hi ↦ (hw_deriv i hi).mul (hη_deriv i hi A hA)

/-- Mixture product rule for `HasMeasureGrad`: differentiating
`θ ↦ ∑ i ∈ s, ENNReal.ofReal (w θ i) • η i θ` yields
`v ↦ ∑ i ∈ s, (dw i v • (η i θ₀).toSignedMeasure + w θ₀ i • dη i v)`. -/
theorem hasMeasureGrad_finset_sum_smul {Θ ι α : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [MeasurableSpace α] (s : Finset ι) {w : Θ → ι → ℝ}
    {dw : ι → Θ →L[ℝ] ℝ} {η : ι → Θ → Measure α} {dη : ι → Θ → SignedMeasure α}
    {θ₀ : Θ} (hw_nn : ∀ θ, ∀ i ∈ s, 0 ≤ w θ i)
    (hw_deriv : ∀ i ∈ s, HasFDerivAt (fun θ ↦ w θ i) (dw i) θ₀)
    [hη_fin : ∀ i θ, IsFiniteMeasure (η i θ)]
    (hη_deriv : ∀ i ∈ s, HasMeasureGrad (η i) (dη i) θ₀) :
    HasMeasureGrad (fun θ ↦ ∑ i ∈ s, ENNReal.ofReal (w θ i) • η i θ)
      (fun v ↦ ∑ i ∈ s, (dw i v • (η i θ₀).toSignedMeasure + w θ₀ i • dη i v)) θ₀ := by
  classical
  intro A hA
  choose L hL_eq hL_deriv using fun i (hi : i ∈ s) ↦ hη_deriv i hi A hA
  refine ⟨∑ i ∈ s.attach, ((η i.1 θ₀).real A • dw i.1 + w θ₀ i.1 • L i.1 i.2),
    fun v ↦ ?_, ?_⟩
  · simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul]
    rw [← Finset.sum_attach (s := s)
      (f := fun i ↦ dw i v * (η i θ₀).toSignedMeasure A + w θ₀ i * dη i v A)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Measure.toSignedMeasure_apply_measurable hA, hL_eq i.1 i.2 v]
    ring
  · have hfun : (fun θ ↦ (∑ i ∈ s, ENNReal.ofReal (w θ i) • η i θ).real A) =
        fun θ ↦ ∑ i ∈ s.attach, w θ i.1 * (η i.1 θ).real A := funext fun θ ↦ by
      rw [finset_sum_ofReal_smul_real s (hw_nn θ) (fun i _ ↦ hη_fin i θ) A,
        ← Finset.sum_attach (s := s)]
    rw [hfun]
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    convert (hw_deriv i.1 i.2).mul (hL_deriv i.1 i.2) using 1
    ext v; simp [add_comm]

end PushforwardAndDerivatives

/-! ### 5. Discrete Signed Measures and Projection Commutation -/

section DiscreteSignedProjection

/-- Finitely supported real signed measure `∑ i, w i • δ_{y i}` on `ℝ`. -/
def realDiscreteSignedMeasure {ι : Type*} [Fintype ι] (y : ι → ℝ) (w : ι → ℝ) :
    SignedMeasure ℝ :=
  ∑ i : ι, w i • VectorMeasure.dirac (y i) 1

lemma realDiscreteSignedMeasure_def {ι : Type*} [Fintype ι] (y : ι → ℝ) (w : ι → ℝ) :
    realDiscreteSignedMeasure y w = ∑ i : ι, w i • VectorMeasure.dirac (y i) 1 := by rfl

@[simp, grind =]
theorem realDiscreteSignedMeasure_apply {ι : Type*} [Fintype ι] (y : ι → ℝ) (w : ι → ℝ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    realDiscreteSignedMeasure y w A = ∑ i : ι, w i * A.indicator (fun _ ↦ (1 : ℝ)) (y i) := by
  classical
  rw [realDiscreteSignedMeasure_def, signedMeasure_finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul]
  by_cases hi : y i ∈ A
  · simp [VectorMeasure.dirac_apply_of_mem hA hi, hi]
  · simp [VectorMeasure.dirac_apply_of_notMem hi, hi]

private lemma finiteProbMeasure_real_apply {ι : Type*} [Fintype ι] (y : ι → ℝ) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {A : Set ℝ} (hA : MeasurableSet A) :
    (finiteProbMeasure y w).real A = ∑ i : ι, w i * A.indicator (fun _ ↦ (1 : ℝ)) (y i) := by
  rw [measureReal_def, finiteProbMeasure_apply y w hA,
    ENNReal.toReal_sum (fun i _ ↦ by by_cases hi : y i ∈ A <;> simp [hi])]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : y i ∈ A <;> simp [hi, ENNReal.toReal_ofReal (hw i)]

/-- Bridge identifying `realDiscreteSignedMeasure y w` with
`(MeasureTheory.discreteSignedMeasure w).map y`. -/
theorem realDiscreteSignedMeasure_eq_map {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (y : ι → ℝ) (w : ι → ℝ) :
    realDiscreteSignedMeasure y w = (discreteSignedMeasure w).map y := by
  ext A hA
  rw [realDiscreteSignedMeasure_apply y w hA,
    VectorMeasure.map_apply _ (measurable_of_countable y) hA, discreteSignedMeasure_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : y i ∈ A <;> simp [hi]

/-- For nonnegative weights `w ≥ 0`, `realDiscreteSignedMeasure y w` equals
`(finiteProbMeasure y w).toSignedMeasure`. -/
theorem realDiscreteSignedMeasure_toSignedMeasure {ι : Type*} [Fintype ι] (y : ι → ℝ)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    realDiscreteSignedMeasure y w = (finiteProbMeasure y w).toSignedMeasure := by
  ext A hA
  rw [realDiscreteSignedMeasure_apply y w hA, Measure.toSignedMeasure_apply_measurable hA,
    finiteProbMeasure_real_apply y hw hA]

@[simp]
theorem realDiscreteSignedMeasure_zero {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    realDiscreteSignedMeasure y (0 : ι → ℝ) = 0 := by
  ext A hA; simp [realDiscreteSignedMeasure_apply y 0 hA]

@[simp]
theorem realDiscreteSignedMeasure_add {ι : Type*} [Fintype ι] (y : ι → ℝ) (w₁ w₂ : ι → ℝ) :
    realDiscreteSignedMeasure y (w₁ + w₂) =
      realDiscreteSignedMeasure y w₁ + realDiscreteSignedMeasure y w₂ := by
  ext A hA; simp [realDiscreteSignedMeasure_apply _ _ hA, add_mul, Finset.sum_add_distrib]

@[simp]
theorem realDiscreteSignedMeasure_smul {ι : Type*} [Fintype ι] (y : ι → ℝ) (c : ℝ) (w : ι → ℝ) :
    realDiscreteSignedMeasure y (c • w) = c • realDiscreteSignedMeasure y w := by
  ext A hA; simp [realDiscreteSignedMeasure_apply _ _ hA, mul_assoc, ← Finset.mul_sum]

/-- Linearity of `realDiscreteSignedMeasure` over arbitrary finite sums of weight vectors. -/
theorem realDiscreteSignedMeasure_sum {ι κ : Type*} [Fintype ι] (s : Finset κ) (y : ι → ℝ)
    (c : κ → ℝ) (w : κ → ι → ℝ) :
    realDiscreteSignedMeasure y (∑ r ∈ s, c r • w r) =
      ∑ r ∈ s, c r • realDiscreteSignedMeasure y (w r) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, realDiscreteSignedMeasure_add,
        realDiscreteSignedMeasure_smul, ih, Finset.sum_insert ha]

/-- Pushforward of `realDiscreteSignedMeasure y w` along `affineBootstrap c γ` shifts support
points by `affineBootstrap c γ`. -/
theorem signedAffinePushforward_realDiscreteSignedMeasure {ι : Type*} [Fintype ι]
    (c γ : ℝ) (y : ι → ℝ) (w : ι → ℝ) :
    signedAffinePushforward c γ (realDiscreteSignedMeasure y w) =
      realDiscreteSignedMeasure (affineBootstrap c γ ∘ y) w := by
  ext A hA
  rw [signedAffinePushforward_apply c γ _ hA,
    realDiscreteSignedMeasure_apply y w ((measurable_affineBootstrap c γ) hA),
    realDiscreteSignedMeasure_apply (affineBootstrap c γ ∘ y) w hA]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rfl

/-- Scalar derivative of a finite-support probability measure family
`θ ↦ finiteProbMeasure y (p θ)` with differentiable weights `p θ i ≥ 0`. -/
theorem hasMeasureDeriv_finiteProbMeasure {ι : Type*} [Fintype ι] (y : ι → ℝ)
    {p : ℝ → ι → ℝ} {dp : ι → ℝ} {θ₀ : ℝ} (hp_nn : ∀ θ i, 0 ≤ p θ i)
    (hp_deriv : ∀ i, HasDerivAt (fun θ ↦ p θ i) (dp i) θ₀) :
    HasMeasureDeriv (fun θ ↦ finiteProbMeasure y (p θ))
      (realDiscreteSignedMeasure y dp) θ₀ := by
  intro A hA
  have hfun : (fun θ ↦ (finiteProbMeasure y (p θ)).real A) =
      fun θ ↦ ∑ i : ι, p θ i * A.indicator (fun _ ↦ (1 : ℝ)) (y i) :=
    funext fun θ ↦ finiteProbMeasure_real_apply y (hp_nn θ) hA
  rw [hfun, realDiscreteSignedMeasure_apply y dp hA]
  exact HasDerivAt.fun_sum fun i _ ↦ (hp_deriv i).mul_const _

/-- Multi-parameter Fréchet gradient of a finite-support probability measure family
`θ ↦ finiteProbMeasure y (p θ)`. -/
theorem hasMeasureGrad_finiteProbMeasure {Θ ι : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [Fintype ι] (y : ι → ℝ) {p : Θ → ι → ℝ} {dp : ι → Θ →L[ℝ] ℝ}
    {θ₀ : Θ} (hp_nn : ∀ θ i, 0 ≤ p θ i)
    (hp_deriv : ∀ i, HasFDerivAt (fun θ ↦ p θ i) (dp i) θ₀) :
    HasMeasureGrad (fun θ ↦ finiteProbMeasure y (p θ))
      (fun v ↦ realDiscreteSignedMeasure y (fun i ↦ dp i v)) θ₀ := by
  intro A hA
  refine ⟨∑ i : ι, A.indicator (fun _ ↦ (1 : ℝ)) (y i) • dp i, fun v ↦ ?_, ?_⟩
  · rw [realDiscreteSignedMeasure_apply y _ hA]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · have hfun : (fun θ ↦ (finiteProbMeasure y (p θ)).real A) =
        fun θ ↦ ∑ i : ι, p θ i * A.indicator (fun _ ↦ (1 : ℝ)) (y i) :=
      funext fun θ ↦ finiteProbMeasure_real_apply y (hp_nn θ) hA
    rw [hfun]
    exact HasFDerivAt.fun_sum fun i _ ↦ (hp_deriv i).mul_const _

/-- Linear projection weights `∑ i, w i * projW (y i) j` onto target grid indices `κ`. -/
def discreteProjWeights {ι κ : Type*} [Fintype ι] (projW : ℝ → κ → ℝ) (y : ι → ℝ)
    (w : ι → ℝ) (j : κ) : ℝ :=
  ∑ i : ι, w i * projW (y i) j

@[simp, grind =]
lemma discreteProjWeights_apply {ι κ : Type*} [Fintype ι] (projW : ℝ → κ → ℝ) (y : ι → ℝ)
    (w : ι → ℝ) (j : κ) :
    discreteProjWeights projW y w j = ∑ i : ι, w i * projW (y i) j := by rfl

/-- Linearity of `discreteProjWeights` in the signed weight vector. -/
theorem discreteProjWeights_sum {ι κ r : Type*} [Fintype ι] (s : Finset r)
    (projW : ℝ → κ → ℝ) (y : ι → ℝ) (c : r → ℝ) (w : r → ι → ℝ) :
    discreteProjWeights projW y (∑ k ∈ s, c k • w k) =
      ∑ k ∈ s, c k • discreteProjWeights projW y (w k) := by
  ext j
  simp only [discreteProjWeights_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Projected discrete signed measure on target support `z : κ → ℝ`. -/
def discreteSignedProj {ι κ : Type*} [Fintype ι] [Fintype κ] (z : κ → ℝ)
    (projW : ℝ → κ → ℝ) (y : ι → ℝ) (w : ι → ℝ) : SignedMeasure ℝ :=
  realDiscreteSignedMeasure z (discreteProjWeights projW y w)

lemma discreteSignedProj_def {ι κ : Type*} [Fintype ι] [Fintype κ] (z : κ → ℝ)
    (projW : ℝ → κ → ℝ) (y : ι → ℝ) (w : ι → ℝ) :
    discreteSignedProj z projW y w =
      realDiscreteSignedMeasure z (discreteProjWeights projW y w) := by rfl

/-- Projected discrete probability measure on target support `z : κ → ℝ`. -/
def discreteProbProj {ι κ : Type*} [Fintype ι] [Fintype κ] (z : κ → ℝ)
    (projW : ℝ → κ → ℝ) (y : ι → ℝ) (w : ι → ℝ) : Measure ℝ :=
  finiteProbMeasure z (discreteProjWeights projW y w)

lemma discreteProbProj_def {ι κ : Type*} [Fintype ι] [Fintype κ] (z : κ → ℝ)
    (projW : ℝ → κ → ℝ) (y : ι → ℝ) (w : ι → ℝ) :
    discreteProbProj z projW y w =
      finiteProbMeasure z (discreteProjWeights projW y w) := by rfl

/-- **Appendix A Proposition 4 (`prop: projected props`, `root.tex:721–743`, linearity)**:
projected discrete signed measures are linear in finite linear combinations of weights. -/
theorem discreteSignedProj_sum {ι κ r : Type*} [Fintype ι] [Fintype κ] (s : Finset r)
    (z : κ → ℝ) (projW : ℝ → κ → ℝ) (y : ι → ℝ) (c : r → ℝ) (w : r → ι → ℝ) :
    discreteSignedProj z projW y (∑ k ∈ s, c k • w k) =
      ∑ k ∈ s, c k • discreteSignedProj z projW y (w k) := by
  rw [discreteSignedProj_def, discreteProjWeights_sum, realDiscreteSignedMeasure_sum]; rfl

/-- **Appendix A Proposition 4 (`prop: projected props`, scalar derivative commutation)**:
`∇_θ (Π_C η_θ) = Π_C (∇_θ η_θ)` on discrete probability measures. -/
theorem hasMeasureDeriv_discreteProbProj {ι κ : Type*} [Fintype ι] [Fintype κ]
    (z : κ → ℝ) (projW : ℝ → κ → ℝ) (y : ι → ℝ) {p : ℝ → ι → ℝ} {dp : ι → ℝ} {θ₀ : ℝ}
    (hp_nn : ∀ θ i, 0 ≤ p θ i) (hW_nn : ∀ u j, 0 ≤ projW u j)
    (hp_deriv : ∀ i, HasDerivAt (fun θ ↦ p θ i) (dp i) θ₀) :
    HasMeasureDeriv (fun θ ↦ discreteProbProj z projW y (p θ))
      (discreteSignedProj z projW y dp) θ₀ := by
  have hw_nn : ∀ θ j, 0 ≤ discreteProjWeights projW y (p θ) j := fun θ j ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp_nn θ i) (hW_nn (y i) j)
  have hw_deriv : ∀ j, HasDerivAt (fun θ ↦ discreteProjWeights projW y (p θ) j)
      (discreteProjWeights projW y dp j) θ₀ := fun j ↦
    HasDerivAt.fun_sum fun i _ ↦ (hp_deriv i).mul_const (projW (y i) j)
  exact hasMeasureDeriv_finiteProbMeasure z hw_nn hw_deriv

/-- **Appendix A Proposition 4 (`prop: projected props`, Fréchet gradient commutation)**:
`∇_θ (Π_C η_θ) = Π_C (∇_θ η_θ)` on discrete probability measures for multi-dimensional `θ`. -/
theorem hasMeasureGrad_discreteProbProj {Θ ι κ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [Fintype ι] [Fintype κ] (z : κ → ℝ) (projW : ℝ → κ → ℝ)
    (y : ι → ℝ) {p : Θ → ι → ℝ} {dp : ι → Θ →L[ℝ] ℝ} {θ₀ : Θ}
    (hp_nn : ∀ θ i, 0 ≤ p θ i) (hW_nn : ∀ u j, 0 ≤ projW u j)
    (hp_deriv : ∀ i, HasFDerivAt (fun θ ↦ p θ i) (dp i) θ₀) :
    HasMeasureGrad (fun θ ↦ discreteProbProj z projW y (p θ))
      (fun v ↦ discreteSignedProj z projW y (fun i ↦ dp i v)) θ₀ := by
  have hw_nn : ∀ θ j, 0 ≤ discreteProjWeights projW y (p θ) j := fun θ j ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp_nn θ i) (hW_nn (y i) j)
  have hw_deriv : ∀ j, HasFDerivAt (fun θ ↦ discreteProjWeights projW y (p θ) j)
      (∑ i : ι, projW (y i) j • dp i) θ₀ := fun j ↦
    HasFDerivAt.fun_sum fun i _ ↦ (hp_deriv i).mul_const (projW (y i) j)
  have hgrad := hasMeasureGrad_finiteProbMeasure z hw_nn hw_deriv
  have hwt : ∀ v, (fun j ↦ (∑ i : ι, projW (y i) j • dp i) v) =
      discreteProjWeights projW y (fun i ↦ dp i v) := fun v ↦ by
    ext j
    simp only [discreteProjWeights_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      smul_eq_mul, mul_comm (projW _ _)]
  change HasMeasureGrad (fun θ ↦ finiteProbMeasure z (discreteProjWeights projW y (p θ)))
    (fun v ↦ realDiscreteSignedMeasure z (discreteProjWeights projW y (fun i ↦ dp i v))) θ₀
  simp only [← hwt]
  exact hgrad

/-- **Appendix A Proposition 5 (`prop: projected pushforward props`, `root.tex:746–752`)**:
`Π_C (b_{c, γ})_# (∑ k, c_k w_k) = ∑ k, c_k Π_C (b_{c, γ})_# w_k`. -/
theorem discreteSignedProjPushforward_sum {ι κ r : Type*} [Fintype ι] [Fintype κ]
    (s : Finset r) (c γ : ℝ) (z : κ → ℝ) (projW : ℝ → κ → ℝ) (y : ι → ℝ)
    (α : r → ℝ) (w : r → ι → ℝ) :
    discreteSignedProj z projW (affineBootstrap c γ ∘ y) (∑ k ∈ s, α k • w k) =
      ∑ k ∈ s, α k • discreteSignedProj z projW (affineBootstrap c γ ∘ y) (w k) :=
  discreteSignedProj_sum s z projW (affineBootstrap c γ ∘ y) α w

/-- **Appendix A Proposition 5 (`prop: projected pushforward props`, scalar derivative)**:
`∇_θ (Π_C (b_{c, γ})_# η_θ) = Π_C (b_{c, γ})_# (∇_θ η_θ)`. -/
theorem hasMeasureDeriv_discreteProbProjPushforward {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c γ : ℝ) (z : κ → ℝ) (projW : ℝ → κ → ℝ) (y : ι → ℝ) {p : ℝ → ι → ℝ}
    {dp : ι → ℝ} {θ₀ : ℝ} (hp_nn : ∀ θ i, 0 ≤ p θ i) (hW_nn : ∀ u j, 0 ≤ projW u j)
    (hp_deriv : ∀ i, HasDerivAt (fun θ ↦ p θ i) (dp i) θ₀) :
    HasMeasureDeriv (fun θ ↦ discreteProbProj z projW (affineBootstrap c γ ∘ y) (p θ))
      (discreteSignedProj z projW (affineBootstrap c γ ∘ y) dp) θ₀ :=
  hasMeasureDeriv_discreteProbProj z projW (affineBootstrap c γ ∘ y) hp_nn hW_nn hp_deriv

/-- **Appendix A Proposition 5 (`prop: projected pushforward props`, Fréchet gradient)**:
`∇_θ (Π_C (b_{c, γ})_# η_θ) = Π_C (b_{c, γ})_# (∇_θ η_θ)` for multi-dimensional `θ`. -/
theorem hasMeasureGrad_discreteProbProjPushforward {Θ ι κ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [Fintype ι] [Fintype κ] (c γ : ℝ) (z : κ → ℝ)
    (projW : ℝ → κ → ℝ) (y : ι → ℝ) {p : Θ → ι → ℝ} {dp : ι → Θ →L[ℝ] ℝ} {θ₀ : Θ}
    (hp_nn : ∀ θ i, 0 ≤ p θ i) (hW_nn : ∀ u j, 0 ≤ projW u j)
    (hp_deriv : ∀ i, HasFDerivAt (fun θ ↦ p θ i) (dp i) θ₀) :
    HasMeasureGrad (fun θ ↦ discreteProbProj z projW (affineBootstrap c γ ∘ y) (p θ))
      (fun v ↦ discreteSignedProj z projW (affineBootstrap c γ ∘ y) (fun i ↦ dp i v)) θ₀ :=
  hasMeasureGrad_discreteProbProj z projW (affineBootstrap c γ ∘ y) hp_nn hW_nn hp_deriv

end DiscreteSignedProjection

/-! ### 6. Non-Degenerate Concrete Two-State, Two-Action Witness -/

section ConcreteWitness

/-- Non-degenerate 2-state, 2-action `FiniteMDP Bool Bool` with uniform stochastic transition
under action `true`, costs in `[10, 30]`, and discount `γ = 1 / 2` (`zMin = 20`, `zMax = 60`). -/
def twoStateMDP : FiniteMDP Bool Bool where
  trans _ a := if a then
      PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹) (by
        simp [ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)])
    else PMF.pure false
  cost s a := if s then (30 : ℝ) else if a then (20 : ℝ) else (10 : ℝ)
  gamma := 1 / 2; cMin := 10; cMax := 30
  gamma_nonneg := by norm_num
  gamma_lt_one := by norm_num
  cost_mem_Icc s a := by cases s <;> cases a <;> constructor <;> norm_num

theorem twoStateMDP_zMin : twoStateMDP.zMin = 20 := by
  rw [FiniteMDP.zMin_def]; simp [twoStateMDP]; norm_num
theorem twoStateMDP_zMax : twoStateMDP.zMax = 60 := by
  rw [FiniteMDP.zMax_def]; simp [twoStateMDP]; norm_num
theorem twoStateMDP_gamma : twoStateMDP.gamma = 1 / 2 := by simp [twoStateMDP]
theorem twoStateMDP_cMin : twoStateMDP.cMin = 10 := by simp [twoStateMDP]
theorem twoStateMDP_cMax : twoStateMDP.cMax = 30 := by simp [twoStateMDP]
theorem twoStateMDP_trans (s a : Bool) : twoStateMDP.trans s a = if a then
    PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹) (by
      simp [ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)])
  else PMF.pure false := by rfl
theorem twoStateMDP_cost (s a : Bool) :
    twoStateMDP.cost s a = if s then (30 : ℝ) else if a then (20 : ℝ) else (10 : ℝ) := by rfl

/-- Concrete feature-based `linearSoftmaxPolicy` on `twoStateMDP`. -/
def twoStateSoftmaxPolicy : ParamPolicy (EuclideanSpace ℝ (Fin 2)) Bool Bool :=
  linearSoftmaxPolicy 1 fun s a ↦
    WithLp.toLp 2 ![if s then (1 : ℝ) else 0, if a then (1 : ℝ) else 0]
theorem twoStateSoftmaxPolicy_def : twoStateSoftmaxPolicy = linearSoftmaxPolicy 1
    (fun (s a : Bool) ↦ WithLp.toLp 2 ![if s then (1 : ℝ) else 0, if a then (1 : ℝ) else 0]) := by
  rfl

/-- State return law of `twoStateMDP` under `twoStateSoftmaxPolicy` is a probability measure
supported a.e. in `[20, 60]`. -/
theorem twoStateMDP_stateReturnMeasure_witness (θ : EuclideanSpace ℝ (Fin 2)) (s : Bool) :
    let μ := stateReturnMeasure twoStateMDP (twoStateSoftmaxPolicy.toStationaryPolicy θ) s
    IsProbabilityMeasure μ ∧ ∀ᵐ z ∂μ, z ∈ Set.Icc (20 : ℝ) 60 :=
  ⟨isProbabilityMeasure_stateReturnMeasure _ _ _, by
    simpa only [twoStateMDP_zMin, twoStateMDP_zMax] using
      stateReturnMeasure_ae_mem_Icc twoStateMDP (twoStateSoftmaxPolicy.toStationaryPolicy θ) s⟩

/-- Action return law of `twoStateMDP` under `twoStateSoftmaxPolicy` is a probability measure
supported a.e. in `[20, 60]`. -/
theorem twoStateMDP_actionReturnMeasure_witness (θ : EuclideanSpace ℝ (Fin 2)) (s a : Bool) :
    let μ := actionReturnMeasure twoStateMDP (twoStateSoftmaxPolicy.toStationaryPolicy θ) s a
    IsProbabilityMeasure μ ∧ ∀ᵐ z ∂μ, z ∈ Set.Icc (20 : ℝ) 60 :=
  ⟨isProbabilityMeasure_actionReturnMeasure _ _ _ _, by
    simpa only [twoStateMDP_zMin, twoStateMDP_zMax] using
      actionReturnMeasure_ae_mem_Icc twoStateMDP (twoStateSoftmaxPolicy.toStationaryPolicy θ) s a⟩

/-- Upper-tail CVaR at `α = 1 / 2` on `twoStateMDP` lies in `[20, 60]` and satisfies
`IsL1LipschitzRisk 20 60 2`. -/
theorem twoStateMDP_cvar_witness (θ : EuclideanSpace ℝ (Fin 2)) (s : Bool) :
    let μ := stateReturnMeasure twoStateMDP (twoStateSoftmaxPolicy.toStationaryPolicy θ) s
    upperTailCVaR μ (1 / 2) ∈ Set.Icc (20 : ℝ) 60 ∧
      IsL1LipschitzRisk 20 60 2 (fun ν ↦ upperTailCVaR ν (1 / 2)) := by
  intro μ
  have hsupp := (twoStateMDP_stateReturnMeasure_witness θ s).2
  have hint : Integrable (fun x : ℝ ↦ x) μ := integrable_id_of_ae_mem_Icc hsupp
  have hlow : (20 : ℝ) ≤ upperTailCVaR μ (1 / 2) := by
    have hmean : (20 : ℝ) ≤ ∫ x, x ∂μ := by
      simpa using integral_mono_ae (integrable_const 20) hint (hsupp.mono fun _ hz ↦ hz.1)
    rw [upperTailCVaR_apply]
    exact hmean.trans (integral_le_expectedShortfall hint ⟨by norm_num, by norm_num⟩)
  have hhi : upperTailCVaR μ (1 / 2) ≤ 60 := by
    have hru := expectedShortfall_le_rockafellarUryasevObj hint
      (β := (1 - (1 / 2 : ℝ))) ⟨by norm_num, by norm_num⟩ 60
    have hzero : ∫ x, max (x - 60) 0 ∂μ = 0 :=
      integral_eq_zero_of_ae (hsupp.mono fun _ hx ↦ max_eq_right (sub_nonpos.mpr hx.2))
    rw [rockafellarUryasevObj_apply] at hru; rw [upperTailCVaR_apply]; linarith
  refine ⟨⟨hlow, hhi⟩, ?_⟩
  simpa only [inv_div, div_one] using isL1LipschitzRisk_upperTailCVaR (zMin := 20) (zMax := 60)
    (α := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩

private lemma logistic_pos (θ : ℝ) : 0 < (1 + Real.exp (-θ))⁻¹ := inv_pos.mpr (by positivity)

private lemma logistic_lt_one (θ : ℝ) : (1 + Real.exp (-θ))⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-θ)])

private lemma hasDerivAt_logistic (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹)
      (Real.exp (-θ) / (1 + Real.exp (-θ)) ^ 2) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (-Real.exp (-θ)) θ := by
    simpa using ((hasDerivAt_id θ).neg.exp).const_add 1
  convert h1.inv (by positivity : 1 + Real.exp (-θ) ≠ 0) using 1; ring

/-- Concrete instantiation of `PdfGradientBound` on `Bool` (with counting measure) for the
logistic Bernoulli family `f_θ(true) = σ(θ)`, `f_θ(false) = 1 - σ(θ)`. -/
def concretePdfGradientBound : PdfGradientBound ℝ Bool Measure.count where
  density θ b := if b then (1 + Real.exp (-θ))⁻¹ else 1 - (1 + Real.exp (-θ))⁻¹
  gradDensity θ b := ContinuousLinearMap.toSpanSingleton ℝ
    ((if b then 1 else (-1 : ℝ)) * (Real.exp (-θ) / (1 + Real.exp (-θ)) ^ 2))
  bound := 1
  bound_nonneg := zero_le_one
  measurable_density _ := measurable_of_countable _
  density_nonneg θ b := by
    cases b <;> [exact sub_nonneg.mpr (logistic_lt_one θ).le; exact (logistic_pos θ).le]
  integral_density θ := by rw [MeasureTheory.integral_fintype Integrable.of_finite]; simp
  hasFDerivAt_density := ae_of_all _ fun b θ ↦ by
    cases b
    · simpa using (hasDerivAt_logistic θ).const_sub 1 |>.hasFDerivAt
    · simpa using (hasDerivAt_logistic θ).hasFDerivAt
  norm_gradDensity_le := ae_of_all _ fun b θ ↦ by
    rw [ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, abs_mul]
    have hsign : |if b then (1 : ℝ) else -1| = 1 := by cases b <;> norm_num
    rw [hsign, one_mul, abs_of_nonneg (div_nonneg (Real.exp_pos _).le (sq_nonneg _)),
      div_le_one (sq_pos_of_pos (by positivity))]
    have hexp : 0 ≤ Real.exp (-θ) := (Real.exp_pos (-θ)).le
    nlinarith

/-- Concrete `RiskEnvelopeSpec` constructor for upper `α`-tail CVaR (`α ∈ (0, 1)`) on any
normalized probability density family `density : Θ → Ω → ℝ` over `(Ω, μ₀)`. -/
def cvarRiskEnvelopeSpec {Θ Ω : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [MeasurableSpace Ω] (μ₀ : Measure Ω) (density : Θ → Ω → ℝ)
    (hint : ∀ θ, ∫ ω, density θ ω ∂μ₀ = 1) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    RiskEnvelopeSpec Θ Ω Empty Ω μ₀ where
  density := density
  eqCon e _ _ := Empty.elim e
  ineqCon ω ξ _ := ξ ω - α⁻¹
  gradEqCon e _ _ := Empty.elim e
  gradIneqCon _ _ _ := 0
  gradBound := 1; gradBound_pos := zero_lt_one
  eqCon_affine e := Empty.elim e
  ineqCon_convex ω _ ξ₁ ξ₂ a b _ _ hab := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (calc a * ξ₁ ω + b * ξ₂ ω - α⁻¹
        = a * ξ₁ ω + b * ξ₂ ω - (a + b) * α⁻¹ := by rw [hab, one_mul]
      _ = a * (ξ₁ ω - α⁻¹) + b * (ξ₂ ω - α⁻¹) := by ring).le
  exists_slater θ := ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by simpa using hint θ,
    fun e ↦ Empty.elim e, fun _ ↦ sub_neg.mpr ((one_lt_inv₀ hα.1).mpr hα.2)⟩
  hasFDerivAt_eqCon e := Empty.elim e; hasFDerivAt_ineqCon _ _ θ _ _ := hasFDerivAt_const _ θ
  norm_gradEqCon_le e := Empty.elim e; norm_gradIneqCon_le _ _ _ _ _ := by simp

/-- Concrete CVaR (`α = 1 / 2`) instantiation of `RiskEnvelopeSpec` on
`concretePdfGradientBound`. -/
def concreteRiskEnvelopeSpec : RiskEnvelopeSpec ℝ Bool Empty Bool Measure.count :=
  cvarRiskEnvelopeSpec Measure.count concretePdfGradientBound.density
    concretePdfGradientBound.integral_density (α := 1 / 2) ⟨by norm_num, by norm_num⟩

/-- Verification that `concreteRiskEnvelopeSpec.envelope` characterizes the CVaR density
envelope `{ξ | (∀ b, 0 ≤ ξ b ∧ ξ b ≤ 2) ∧ ∫ b, ξ b * f b ∂count = 1}`. -/
theorem concreteRiskEnvelopeSpec_envelope_eq (f : Bool → ℝ) :
    concreteRiskEnvelopeSpec.envelope f =
      {ξ | (∀ b, 0 ≤ ξ b ∧ ξ b ≤ 2) ∧ ∫ b, ξ b * f b ∂Measure.count = 1} := by
  ext ξ
  simp only [RiskEnvelopeSpec.mem_envelope_iff, concreteRiskEnvelopeSpec,
    cvarRiskEnvelopeSpec, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hnn, hint, _, hineq⟩ ↦ ⟨fun b ↦ ⟨hnn b, ?_⟩, hint⟩,
    fun ⟨hb, hint⟩ ↦ ⟨fun b ↦ (hb b).1, hint, fun e ↦ Empty.elim e, fun b ↦ ?_⟩⟩
  · have hb := hineq b; norm_num at hb; linarith
  · norm_num; exact (hb b).2

/-- Concrete non-degenerate witness of `HasMeasureDeriv` commuting with `affinePushforward`
on a two-point Bernoulli family over `![20, 60]`. -/
theorem concrete_measureDeriv_commutation_witness :
    let y : Fin 2 → ℝ := ![20, 60]
    let p : ℝ → Fin 2 → ℝ := fun θ i ↦
      if i = 0 then (1 + Real.exp (-θ))⁻¹ else 1 - (1 + Real.exp (-θ))⁻¹
    let dp : Fin 2 → ℝ := fun i ↦
      if i = 0 then Real.exp 0 / (1 + Real.exp 0) ^ 2 else -(Real.exp 0 / (1 + Real.exp 0) ^ 2)
    HasMeasureDeriv (fun θ ↦ affinePushforward 10 (1 / 2) (finiteProbMeasure y (p θ)))
      (signedAffinePushforward 10 (1 / 2) (realDiscreteSignedMeasure y dp)) 0 := by
  intro y p dp
  refine hasMeasureDeriv_affinePushforward (hasMeasureDeriv_finiteProbMeasure y ?_ ?_)
  · intro θ i; dsimp only [p]
    fin_cases i <;> [exact (logistic_pos θ).le; exact sub_nonneg.mpr (logistic_lt_one θ).le]
  · intro i; dsimp only [p, dp]
    fin_cases i <;>
      [simpa using hasDerivAt_logistic 0; simpa using (hasDerivAt_logistic 0).const_sub 1]

end ConcreteWitness

end Papers.arxiv_2405_14749

end
