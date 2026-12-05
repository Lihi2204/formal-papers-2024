module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Adelman, Cagla Keceli, Alba V.
   Olivares-Nadal, "Thompson Sampling for Infinite-Horizon Discounted Decision Processes",
   arXiv:2405.08253 (v1), https://arxiv.org/abs/2405.08253. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Kernel.WithDensity

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Parametric Markov Decision Process Setup

This module formalizes the parametric infinite-horizon discounted Markov decision process (MDP)
framework on standard Borel state and control spaces with a finite parameter space, together with
Markov kernels for rewards and transitions, expected rewards, uniform reward bounds, Bellman
optimality, and joint Kullback-Leibler and Hellinger affinity interfaces.

## Main declarations

* `Papers.«arxiv-2405.08253».ParametricMDP`: parametric MDP model on standard Borel state and
  control spaces `𝒳`, `𝒰` and finite parameter space `P`, with compact nonnegative reward support
  `Rset`, compact nonempty admissible control sets `admissible`, continuous reward density `f`, and
  transition density `q`.
* `Papers.«arxiv-2405.08253».ParametricMDP.rewardKernel`,
  `Papers.«arxiv-2405.08253».ParametricMDP.transitionKernel`,
  `Papers.«arxiv-2405.08253».ParametricMDP.jointKernel`: Markov kernels for one-step rewards,
  state transitions, and their conditional product law, together with integral and
  Radon-Nikodym APIs.
* `Papers.«arxiv-2405.08253».ParametricMDP.expectedReward`,
  `Papers.«arxiv-2405.08253».ParametricMDP.rewardBound`,
  `Papers.«arxiv-2405.08253».ParametricMDP.exists_reward_abs_le`: one-step expected reward and its
  uniform bound on the compact reward support.
* `Papers.«arxiv-2405.08253».ParametricMDP.bellmanEval`,
  `Papers.«arxiv-2405.08253».ParametricMDP.IsBellmanOptimal`: one-step Bellman evaluation operator
  and stationary deterministic Markovian Bellman optimality, with supremum characterization,
  contraction uniqueness, nonnegativity, and uniform value bounds for discount factors in `[0, 1)`.
* `Papers.«arxiv-2405.08253».ParametricMDP.jointKL`: one-step joint Kullback-Leibler divergence,
  integral representation and measurability of joint Hellinger affinity, and strict affinity
  contraction under positive divergence.
* `Papers.«arxiv-2405.08253».exists_nondegenerate_parametricMDP_bellmanOptimal`: non-vacuity
  witness on `Bool` inhabiting `ParametricMDP`, `IsBellmanOptimal`, and positive joint KL.

## Source correspondence

* `TS_DIH_20260921_noformat.tex` (`arXiv:2405.08253v4`):
  Section 2.1 (MDP tuple, expected reward, unnumbered Remark on bounded expected rewards, Bellman
  equation, Assumption 0) and Section 4.1 (joint one-step probability measure and relative entropy).
  The uniform expected-reward bound `exists_reward_abs_le` is proved directly from compactness of
  `Rset` and the unit integral of `f`, without requiring the dominating measure `lam` to be finite.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2405_08253

/-! ### Parametric MDP structure and basic properties -/

/-- A parametric discrete-time Markov decision process on standard Borel state and control spaces
`𝒳`, `𝒰` and a finite parameter space `P`, equipped with compact nonnegative reward support `Rset`,
`σ`-finite dominating measures `lam` and `eta`, compact nonempty admissible control sets, and
nonnegative probability densities `f` and `q`. -/
structure ParametricMDP (𝒳 𝒰 P : Type*)
    [TopologicalSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳] [StandardBorelSpace 𝒳]
    [Nonempty 𝒳]
    [TopologicalSpace 𝒰] [MeasurableSpace 𝒰] [BorelSpace 𝒰] [StandardBorelSpace 𝒰]
    [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P] [Nonempty P] where
  /-- Compact nonnegative support set of one-step rewards. -/
  Rset : Set ℝ
  /-- Every reward in `Rset` is nonnegative. -/
  Rset_nonneg : ∀ r ∈ Rset, 0 ≤ r
  /-- The reward support `Rset` is compact. -/
  isCompact_Rset : IsCompact Rset
  /-- Dominating `σ`-finite measure on the reward support `↥Rset`. -/
  lam : Measure ↥Rset
  /-- `lam` is `σ`-finite. -/
  sigmaFinite_lam : SigmaFinite lam
  /-- Dominating `σ`-finite measure on the state space `𝒳`. -/
  eta : Measure 𝒳
  /-- `eta` is `σ`-finite. -/
  sigmaFinite_eta : SigmaFinite eta
  /-- Set of admissible controls in each state. -/
  admissible : 𝒳 → Set 𝒰
  /-- Every admissible control set is compact. -/
  isCompact_admissible : ∀ x, IsCompact (admissible x)
  /-- Every state admits at least one admissible control. -/
  admissible_nonempty : ∀ x, (admissible x).Nonempty
  /-- The union of all admissible control sets covers the control space. -/
  admissible_iUnion_eq_univ : (⋃ x, admissible x) = Set.univ
  /-- The set of admissible state-control pairs is measurable in `𝒳 × 𝒰`. -/
  measurableSet_admissiblePairs : MeasurableSet {p : 𝒳 × 𝒰 | p.2 ∈ admissible p.1}
  /-- Conditional reward density with respect to `lam`. -/
  f : P → 𝒳 → 𝒰 → ↥Rset → ℝ
  /-- Joint measurability of the reward density for each parameter. -/
  f_measurable : ∀ γ, Measurable (fun p : (𝒳 × 𝒰) × ↥Rset ↦ f γ p.1.1 p.1.2 p.2)
  /-- Continuity of the reward density in the reward variable. -/
  f_continuous : ∀ γ x u, Continuous (f γ x u)
  /-- Nonnegativity of the reward density. -/
  f_nonneg : ∀ γ x u r, 0 ≤ f γ x u r
  /-- Normalization of the reward density to a probability density with respect to `lam`. -/
  f_lintegral_eq_one : ∀ γ x u, ∫⁻ r, ENNReal.ofReal (f γ x u r) ∂lam = 1
  /-- Conditional state transition density with respect to `eta`. -/
  q : P → 𝒳 → 𝒰 → 𝒳 → ℝ
  /-- Joint measurability of the transition density for each parameter. -/
  q_measurable : ∀ γ, Measurable (fun p : (𝒳 × 𝒰) × 𝒳 ↦ q γ p.1.1 p.1.2 p.2)
  /-- Nonnegativity of the transition density. -/
  q_nonneg : ∀ γ x u y, 0 ≤ q γ x u y
  /-- Normalization of the transition density to a probability density with respect to `eta`. -/
  q_lintegral_eq_one : ∀ γ x u, ∫⁻ y, ENNReal.ofReal (q γ x u y) ∂eta = 1

namespace ParametricMDP

section Basic

variable {𝒳 𝒰 P : Type*}
  [TopologicalSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
  [TopologicalSpace 𝒰] [MeasurableSpace 𝒰] [BorelSpace 𝒰] [StandardBorelSpace 𝒰]
  [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P] [Nonempty P]
  (M : ParametricMDP 𝒳 𝒰 P)

/-- The dominating measure `M.lam` on the reward support is `σ`-finite. -/
instance instSigmaFiniteLam : SigmaFinite M.lam := M.sigmaFinite_lam

/-- The dominating measure `M.eta` on the state space is `σ`-finite. -/
instance instSigmaFiniteEta : SigmaFinite M.eta := M.sigmaFinite_eta

include M in
/-- The control space `𝒰` of a parametric MDP is nonempty. -/
theorem nonempty_control : Nonempty 𝒰 :=
  let ⟨u, _⟩ := M.admissible_nonempty (Classical.arbitrary 𝒳)
  ⟨u⟩

/-- The reward support `M.Rset` is nonempty. -/
theorem Rset_nonempty : M.Rset.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have : IsEmpty ↥M.Rset := Set.isEmpty_coe_sort.mpr h
  have ⟨u⟩ := M.nonempty_control
  have h0 := M.f_lintegral_eq_one (Classical.arbitrary P) (Classical.arbitrary 𝒳) u
  rw [lintegral_of_isEmpty] at h0
  exact zero_ne_one h0

/-- The subtype `↥M.Rset` of valid rewards is nonempty. -/
instance instNonemptyRset : Nonempty ↥M.Rset := M.Rset_nonempty.to_subtype

/-- The reward support `M.Rset` is Borel measurable in `ℝ`. -/
theorem measurableSet_Rset : MeasurableSet M.Rset :=
  M.isCompact_Rset.isClosed.measurableSet

/-- The reward support subtype `↥M.Rset` is a standard Borel space. -/
instance instStandardBorelSpaceRset : StandardBorelSpace ↥M.Rset :=
  M.measurableSet_Rset.standardBorel

/-- The set of admissible state-control pairs in `𝒳 × 𝒰`. -/
def admissiblePairs : Set (𝒳 × 𝒰) :=
  {p : 𝒳 × 𝒰 | p.2 ∈ M.admissible p.1}

/-- Definitional unfolding of `admissiblePairs`. -/
theorem admissiblePairs_def :
    M.admissiblePairs = {p : 𝒳 × 𝒰 | p.2 ∈ M.admissible p.1} := by rfl

/-- Membership characterization for `admissiblePairs`. -/
@[simp, grind =]
theorem mem_admissiblePairs {p : 𝒳 × 𝒰} :
    p ∈ M.admissiblePairs ↔ p.2 ∈ M.admissible p.1 := Iff.rfl

/-- The set of admissible state-control pairs is measurable. -/
theorem measurableSet_admissiblePairs_set : MeasurableSet M.admissiblePairs :=
  M.measurableSet_admissiblePairs

private lemma measurable_uncurry_ofReal_f (γ : P) :
    Measurable (Function.uncurry
      (fun (p : 𝒳 × 𝒰) (r : ↥M.Rset) ↦ ENNReal.ofReal (M.f γ p.1 p.2 r))) :=
  ENNReal.measurable_ofReal.comp (M.f_measurable γ)

private lemma measurable_uncurry_ofReal_q (γ : P) :
    Measurable (Function.uncurry
      (fun (p : 𝒳 × 𝒰) (y : 𝒳) ↦ ENNReal.ofReal (M.q γ p.1 p.2 y))) :=
  ENNReal.measurable_ofReal.comp (M.q_measurable γ)

/-- For fixed parameter, state, and control, the reward density is measurable. -/
theorem measurable_f (γ : P) (x : 𝒳) (u : 𝒰) : Measurable (M.f γ x u) :=
  (M.f_continuous γ x u).measurable

/-- For fixed parameter, state, and control, the transition density is measurable. -/
theorem measurable_q (γ : P) (x : 𝒳) (u : 𝒰) : Measurable (M.q γ x u) :=
  (M.q_measurable γ).comp ((measurable_const (a := (x, u))).prodMk measurable_id)

/-- For fixed parameter, state, and control, the reward density is integrable against `M.lam`. -/
theorem integrable_f (γ : P) (x : 𝒳) (u : 𝒰) : Integrable (M.f γ x u) M.lam := by
  refine ⟨(M.measurable_f γ x u).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have h1 : (∫⁻ r, ‖M.f γ x u r‖ₑ ∂M.lam) = ∫⁻ r, ENNReal.ofReal (M.f γ x u r) ∂M.lam := by
    refine lintegral_congr fun r ↦ ?_
    exact Real.eNorm_of_nonneg (M.f_nonneg γ x u r)
  rw [h1, M.f_lintegral_eq_one]
  exact ENNReal.one_lt_top

/-- For fixed parameter, state, and control, the transition density is integrable against
`M.eta`. -/
theorem integrable_q (γ : P) (x : 𝒳) (u : 𝒰) : Integrable (M.q γ x u) M.eta := by
  refine ⟨(M.measurable_q γ x u).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have h1 : (∫⁻ y, ‖M.q γ x u y‖ₑ ∂M.eta) = ∫⁻ y, ENNReal.ofReal (M.q γ x u y) ∂M.eta := by
    refine lintegral_congr fun y ↦ ?_
    exact Real.eNorm_of_nonneg (M.q_nonneg γ x u y)
  rw [h1, M.q_lintegral_eq_one]
  exact ENNReal.one_lt_top

end Basic

/-! ### Reward, transition, and joint Markov kernels -/

section Kernels

variable {𝒳 𝒰 P : Type*}
  [TopologicalSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
  [TopologicalSpace 𝒰] [MeasurableSpace 𝒰] [BorelSpace 𝒰] [StandardBorelSpace 𝒰]
  [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P] [Nonempty P]
  (M : ParametricMDP 𝒳 𝒰 P)

/-- The conditional reward Markov kernel on `↥M.Rset` given a state-control pair `(x, u)` under
parameter `γ`. -/
noncomputable def rewardKernel (γ : P) : Kernel (𝒳 × 𝒰) ↥M.Rset :=
  Kernel.withDensity (Kernel.const (𝒳 × 𝒰) M.lam)
    (fun p r ↦ ENNReal.ofReal (M.f γ p.1 p.2 r))

/-- Definitional formula for `rewardKernel`. -/
theorem rewardKernel_def (γ : P) :
    M.rewardKernel γ =
      Kernel.withDensity (Kernel.const (𝒳 × 𝒰) M.lam)
        (fun p r ↦ ENNReal.ofReal (M.f γ p.1 p.2 r)) := by rfl

/-- Evaluation of `rewardKernel` as a `withDensity` measure with respect to `M.lam`. -/
@[simp, grind =]
theorem rewardKernel_apply (γ : P) (p : 𝒳 × 𝒰) :
    M.rewardKernel γ p = M.lam.withDensity (fun r ↦ ENNReal.ofReal (M.f γ p.1 p.2 r)) := by
  rw [rewardKernel_def, Kernel.withDensity_apply _ (M.measurable_uncurry_ofReal_f γ),
    Kernel.const_apply]

/-- Set-measure evaluation of `rewardKernel`. -/
theorem rewardKernel_apply' (γ : P) (p : 𝒳 × 𝒰) (s : Set ↥M.Rset) :
    M.rewardKernel γ p s = ∫⁻ r in s, ENNReal.ofReal (M.f γ p.1 p.2 r) ∂M.lam := by
  rw [rewardKernel_apply, withDensity_apply' _ s]

/-- `M.rewardKernel γ` is a Markov kernel for every parameter `γ`. -/
instance isMarkovKernel_rewardKernel (γ : P) : IsMarkovKernel (M.rewardKernel γ) := by
  refine ⟨fun p ↦ ⟨?_⟩⟩
  rw [rewardKernel_apply', setLIntegral_univ]
  exact M.f_lintegral_eq_one γ p.1 p.2

/-- Lebesgue integral against `M.rewardKernel γ p`. -/
theorem lintegral_rewardKernel (γ : P) (p : 𝒳 × 𝒰) {g : ↥M.Rset → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ r, g r ∂M.rewardKernel γ p = ∫⁻ r, ENNReal.ofReal (M.f γ p.1 p.2 r) * g r ∂M.lam := by
  have hf : Measurable (fun r ↦ ENNReal.ofReal (M.f γ p.1 p.2 r)) :=
    ENNReal.measurable_ofReal.comp (M.measurable_f γ p.1 p.2)
  rw [rewardKernel_apply, lintegral_withDensity_eq_lintegral_mul _ hf hg]
  simp_rw [Pi.mul_apply]

/-- Bochner integral against `M.rewardKernel γ p` for Banach-space valued integrands. -/
theorem integral_rewardKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : P) (p : 𝒳 × 𝒰) (g : ↥M.Rset → E) :
    ∫ r, g r ∂M.rewardKernel γ p = ∫ r, M.f γ p.1 p.2 r • g r ∂M.lam := by
  have hf : Measurable (fun r ↦ ENNReal.ofReal (M.f γ p.1 p.2 r)) :=
    ENNReal.measurable_ofReal.comp (M.measurable_f γ p.1 p.2)
  rw [rewardKernel_apply,
    integral_withDensity_eq_integral_toReal_smul hf
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (M.f_nonneg γ p.1 p.2 r)]

/-- Bochner integral against `M.rewardKernel γ p` for real-valued integrands. -/
theorem integral_rewardKernel_real (γ : P) (p : 𝒳 × 𝒰) (g : ↥M.Rset → ℝ) :
    ∫ r, g r ∂M.rewardKernel γ p = ∫ r, M.f γ p.1 p.2 r * g r ∂M.lam :=
  M.integral_rewardKernel γ p g

/-- `M.rewardKernel γ p` is absolutely continuous with respect to `M.lam`. -/
theorem rewardKernel_ac (γ : P) (p : 𝒳 × 𝒰) : M.rewardKernel γ p ≪ M.lam := by
  rw [rewardKernel_apply]
  exact withDensity_absolutelyContinuous _ _

/-- Radon-Nikodym derivative of `M.rewardKernel γ p` with respect to `M.lam`. -/
theorem rnDeriv_rewardKernel (γ : P) (p : 𝒳 × 𝒰) :
    (M.rewardKernel γ p).rnDeriv M.lam =ᵐ[M.lam] fun r ↦ ENNReal.ofReal (M.f γ p.1 p.2 r) := by
  rw [rewardKernel_apply]
  exact Measure.rnDeriv_withDensity M.lam
    (ENNReal.measurable_ofReal.comp (M.measurable_f γ p.1 p.2))

/-- The conditional state transition Markov kernel on `𝒳` given `(x, u)` under parameter `γ`. -/
noncomputable def transitionKernel (γ : P) : Kernel (𝒳 × 𝒰) 𝒳 :=
  Kernel.withDensity (Kernel.const (𝒳 × 𝒰) M.eta)
    (fun p y ↦ ENNReal.ofReal (M.q γ p.1 p.2 y))

/-- Definitional formula for `transitionKernel`. -/
theorem transitionKernel_def (γ : P) :
    M.transitionKernel γ =
      Kernel.withDensity (Kernel.const (𝒳 × 𝒰) M.eta)
        (fun p y ↦ ENNReal.ofReal (M.q γ p.1 p.2 y)) := by rfl

/-- Evaluation of `transitionKernel` as a `withDensity` measure with respect to `M.eta`. -/
@[simp, grind =]
theorem transitionKernel_apply (γ : P) (p : 𝒳 × 𝒰) :
    M.transitionKernel γ p = M.eta.withDensity (fun y ↦ ENNReal.ofReal (M.q γ p.1 p.2 y)) := by
  rw [transitionKernel_def, Kernel.withDensity_apply _ (M.measurable_uncurry_ofReal_q γ),
    Kernel.const_apply]

/-- Set-measure evaluation of `transitionKernel`. -/
theorem transitionKernel_apply' (γ : P) (p : 𝒳 × 𝒰) (s : Set 𝒳) :
    M.transitionKernel γ p s = ∫⁻ y in s, ENNReal.ofReal (M.q γ p.1 p.2 y) ∂M.eta := by
  rw [transitionKernel_apply, withDensity_apply' _ s]

/-- `M.transitionKernel γ` is a Markov kernel for every parameter `γ`. -/
instance isMarkovKernel_transitionKernel (γ : P) : IsMarkovKernel (M.transitionKernel γ) := by
  refine ⟨fun p ↦ ⟨?_⟩⟩
  rw [transitionKernel_apply', setLIntegral_univ]
  exact M.q_lintegral_eq_one γ p.1 p.2

/-- Lebesgue integral against `M.transitionKernel γ p`. -/
theorem lintegral_transitionKernel (γ : P) (p : 𝒳 × 𝒰) {g : 𝒳 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂M.transitionKernel γ p = ∫⁻ y, ENNReal.ofReal (M.q γ p.1 p.2 y) * g y ∂M.eta := by
  have hq : Measurable (fun y ↦ ENNReal.ofReal (M.q γ p.1 p.2 y)) :=
    ENNReal.measurable_ofReal.comp (M.measurable_q γ p.1 p.2)
  rw [transitionKernel_apply, lintegral_withDensity_eq_lintegral_mul _ hq hg]
  simp_rw [Pi.mul_apply]

/-- Bochner integral against `M.transitionKernel γ p` for Banach-space valued integrands. -/
theorem integral_transitionKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : P) (p : 𝒳 × 𝒰) (g : 𝒳 → E) :
    ∫ y, g y ∂M.transitionKernel γ p = ∫ y, M.q γ p.1 p.2 y • g y ∂M.eta := by
  have hq : Measurable (fun y ↦ ENNReal.ofReal (M.q γ p.1 p.2 y)) :=
    ENNReal.measurable_ofReal.comp (M.measurable_q γ p.1 p.2)
  rw [transitionKernel_apply,
    integral_withDensity_eq_integral_toReal_smul hq
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (M.q_nonneg γ p.1 p.2 y)]

/-- Bochner integral against `M.transitionKernel γ p` for real-valued integrands. -/
theorem integral_transitionKernel_real (γ : P) (p : 𝒳 × 𝒰) (g : 𝒳 → ℝ) :
    ∫ y, g y ∂M.transitionKernel γ p = ∫ y, M.q γ p.1 p.2 y * g y ∂M.eta :=
  M.integral_transitionKernel γ p g

/-- `M.transitionKernel γ p` is absolutely continuous with respect to `M.eta`. -/
theorem transitionKernel_ac (γ : P) (p : 𝒳 × 𝒰) : M.transitionKernel γ p ≪ M.eta := by
  rw [transitionKernel_apply]
  exact withDensity_absolutelyContinuous _ _

/-- Radon-Nikodym derivative of `M.transitionKernel γ p` with respect to `M.eta`. -/
theorem rnDeriv_transitionKernel (γ : P) (p : 𝒳 × 𝒰) :
    (M.transitionKernel γ p).rnDeriv M.eta =ᵐ[M.eta] fun y ↦ ENNReal.ofReal (M.q γ p.1 p.2 y) := by
  rw [transitionKernel_apply]
  exact Measure.rnDeriv_withDensity M.eta
    (ENNReal.measurable_ofReal.comp (M.measurable_q γ p.1 p.2))

/-- The joint one-step reward and state transition kernel on `↥M.Rset × 𝒳`, given conditionally on
`(x, u)` as the independent product of `rewardKernel` and `transitionKernel`. -/
noncomputable def jointKernel (γ : P) : Kernel (𝒳 × 𝒰) (↥M.Rset × 𝒳) :=
  M.rewardKernel γ ×ₖ M.transitionKernel γ

/-- Definitional formula for `jointKernel`. -/
theorem jointKernel_def (γ : P) :
    M.jointKernel γ = M.rewardKernel γ ×ₖ M.transitionKernel γ := by rfl

/-- `M.jointKernel γ` is a Markov kernel for every parameter `γ`. -/
instance isMarkovKernel_jointKernel (γ : P) : IsMarkovKernel (M.jointKernel γ) := by
  rw [jointKernel_def]
  infer_instance

/-- Pointwise evaluation of `jointKernel` as a product measure. -/
@[simp, grind =]
theorem jointKernel_apply_eq_prod (γ : P) (p : 𝒳 × 𝒰) :
    M.jointKernel γ p = (M.rewardKernel γ p).prod (M.transitionKernel γ p) := by
  rw [jointKernel_def, Kernel.prod_apply]

/-- Evaluation of `jointKernel` on a measurable rectangle `s ×ˢ t`. -/
theorem jointKernel_apply_prod (γ : P) (p : 𝒳 × 𝒰) (s : Set ↥M.Rset) (t : Set 𝒳) :
    M.jointKernel γ p (s ×ˢ t) = M.rewardKernel γ p s * M.transitionKernel γ p t := by
  rw [jointKernel_def, Kernel.prod_apply_prod]

/-- Joint probability measure written explicitly as the `withDensity` of `M.lam.prod M.eta` with
respect to the product density `(r, y) ↦ f γ x u r * q γ x u y`. -/
theorem jointKernel_eq_withDensity_prod (γ : P) (p : 𝒳 × 𝒰) :
    M.jointKernel γ p =
      (M.lam.prod M.eta).withDensity
        (fun z ↦ ENNReal.ofReal (M.f γ p.1 p.2 z.1 * M.q γ p.1 p.2 z.2)) := by
  have hf : Measurable (fun r ↦ ENNReal.ofReal (M.f γ p.1 p.2 r)) :=
    ENNReal.measurable_ofReal.comp (M.measurable_f γ p.1 p.2)
  have hq : Measurable (fun y ↦ ENNReal.ofReal (M.q γ p.1 p.2 y)) :=
    ENNReal.measurable_ofReal.comp (M.measurable_q γ p.1 p.2)
  rw [jointKernel_apply_eq_prod, rewardKernel_apply, transitionKernel_apply,
    MeasureTheory.prod_withDensity hf hq]
  refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
  exact (ENNReal.ofReal_mul (M.f_nonneg γ p.1 p.2 z.1)).symm

/-- `M.jointKernel γ p` is absolutely continuous with respect to `M.lam.prod M.eta`. -/
theorem jointKernel_ac (γ : P) (p : 𝒳 × 𝒰) : M.jointKernel γ p ≪ M.lam.prod M.eta := by
  rw [jointKernel_eq_withDensity_prod]
  exact withDensity_absolutelyContinuous _ _

/-- Radon-Nikodym derivative of `M.jointKernel γ p` with respect to `M.lam.prod M.eta`. -/
theorem rnDeriv_jointKernel (γ : P) (p : 𝒳 × 𝒰) :
    (M.jointKernel γ p).rnDeriv (M.lam.prod M.eta) =ᵐ[M.lam.prod M.eta]
      fun z ↦ ENNReal.ofReal (M.f γ p.1 p.2 z.1 * M.q γ p.1 p.2 z.2) := by
  rw [jointKernel_eq_withDensity_prod]
  refine Measure.rnDeriv_withDensity (M.lam.prod M.eta) ?_
  exact ENNReal.measurable_ofReal.comp
    (((M.measurable_f γ p.1 p.2).comp measurable_fst).mul
      ((M.measurable_q γ p.1 p.2).comp measurable_snd))

/-- Iterated Lebesgue integral against `M.jointKernel γ p`. -/
theorem lintegral_jointKernel (γ : P) (p : 𝒳 × 𝒰) {g : ↥M.Rset × 𝒳 → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ z, g z ∂M.jointKernel γ p =
      ∫⁻ r, ∫⁻ y, g (r, y) ∂M.transitionKernel γ p ∂M.rewardKernel γ p := by
  rw [jointKernel_def, Kernel.lintegral_prod _ _ _ hg]

/-- Lebesgue integral against `M.jointKernel γ p` expressed against `M.lam.prod M.eta`. -/
theorem lintegral_jointKernel_eq_prod (γ : P) (p : 𝒳 × 𝒰) {g : ↥M.Rset × 𝒳 → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ z, g z ∂M.jointKernel γ p =
      ∫⁻ z, ENNReal.ofReal (M.f γ p.1 p.2 z.1 * M.q γ p.1 p.2 z.2) * g z
        ∂(M.lam.prod M.eta) := by
  have hfq : Measurable (fun z : ↥M.Rset × 𝒳 ↦
      ENNReal.ofReal (M.f γ p.1 p.2 z.1 * M.q γ p.1 p.2 z.2)) :=
    ENNReal.measurable_ofReal.comp
      (((M.measurable_f γ p.1 p.2).comp measurable_fst).mul
        ((M.measurable_q γ p.1 p.2).comp measurable_snd))
  rw [jointKernel_eq_withDensity_prod, lintegral_withDensity_eq_lintegral_mul _ hfq hg]
  simp_rw [Pi.mul_apply]

/-- Bochner integral against `M.jointKernel γ p` for Banach-space valued integrands. -/
theorem integral_jointKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : P) (p : 𝒳 × 𝒰) (g : ↥M.Rset × 𝒳 → E) :
    ∫ z, g z ∂M.jointKernel γ p =
      ∫ z, (M.f γ p.1 p.2 z.1 * M.q γ p.1 p.2 z.2) • g z ∂(M.lam.prod M.eta) := by
  have hfq : Measurable (fun z : ↥M.Rset × 𝒳 ↦
      ENNReal.ofReal (M.f γ p.1 p.2 z.1 * M.q γ p.1 p.2 z.2)) :=
    ENNReal.measurable_ofReal.comp
      (((M.measurable_f γ p.1 p.2).comp measurable_fst).mul
        ((M.measurable_q γ p.1 p.2).comp measurable_snd))
  rw [jointKernel_eq_withDensity_prod,
    integral_withDensity_eq_integral_toReal_smul hfq
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (mul_nonneg (M.f_nonneg γ p.1 p.2 z.1) (M.q_nonneg γ p.1 p.2 z.2))]

/-- Bochner integral against `M.jointKernel γ p` for real-valued integrands. -/
theorem integral_jointKernel_real (γ : P) (p : 𝒳 × 𝒰) (g : ↥M.Rset × 𝒳 → ℝ) :
    ∫ z, g z ∂M.jointKernel γ p =
      ∫ z, M.f γ p.1 p.2 z.1 * M.q γ p.1 p.2 z.2 * g z ∂(M.lam.prod M.eta) :=
  M.integral_jointKernel γ p g

end Kernels

/-! ### Expected one-step reward and uniform reward bound -/

section ExpectedReward

variable {𝒳 𝒰 P : Type*}
  [TopologicalSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
  [TopologicalSpace 𝒰] [MeasurableSpace 𝒰] [BorelSpace 𝒰] [StandardBorelSpace 𝒰]
  [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P] [Nonempty P]
  (M : ParametricMDP 𝒳 𝒰 P)

/-- Expected one-step reward at state `x` under control `u` and parameter `γ`. -/
noncomputable def expectedReward (γ : P) (x : 𝒳) (u : 𝒰) : ℝ :=
  ∫ r : ↥M.Rset, (r : ℝ) * M.f γ x u r ∂M.lam

/-- Definitional integral formula for `expectedReward`. -/
theorem expectedReward_def (γ : P) (x : 𝒳) (u : 𝒰) :
    M.expectedReward γ x u = ∫ r : ↥M.Rset, (r : ℝ) * M.f γ x u r ∂M.lam := by rfl

/-- Expected one-step reward expressed as an integral against `rewardKernel`. -/
theorem expectedReward_eq_integral_rewardKernel (γ : P) (x : 𝒳) (u : 𝒰) :
    M.expectedReward γ x u = ∫ r : ↥M.Rset, (r : ℝ) ∂M.rewardKernel γ (x, u) := by
  rw [M.integral_rewardKernel_real γ (x, u) (fun r ↦ (r : ℝ)), expectedReward_def]
  simp_rw [mul_comm]

/-- Expected one-step reward is nonnegative. -/
theorem expectedReward_nonneg (γ : P) (x : 𝒳) (u : 𝒰) : 0 ≤ M.expectedReward γ x u :=
  integral_nonneg fun r ↦ mul_nonneg (M.Rset_nonneg r.1 r.2) (M.f_nonneg γ x u r)

/-- Joint measurability of `expectedReward` as a function on `𝒳 × 𝒰`. -/
theorem measurable_expectedReward (γ : P) :
    Measurable (fun p : 𝒳 × 𝒰 ↦ M.expectedReward γ p.1 p.2) := by
  have heq : (fun p : 𝒳 × 𝒰 ↦ M.expectedReward γ p.1 p.2) =
      fun p : 𝒳 × 𝒰 ↦ ∫ r : ↥M.Rset, (r : ℝ) ∂M.rewardKernel γ p :=
    funext fun p ↦ M.expectedReward_eq_integral_rewardKernel γ p.1 p.2
  rw [heq]
  exact continuous_subtype_val.stronglyMeasurable.integral_kernel.measurable

/-- Uniform upper bound on the compact reward support `M.Rset`, defined as `sSup M.Rset`. -/
noncomputable def rewardBound : ℝ := sSup M.Rset

/-- Definitional formula for `rewardBound`. -/
theorem rewardBound_def : M.rewardBound = sSup M.Rset := by rfl

/-- `M.rewardBound` is nonnegative. -/
theorem rewardBound_nonneg : 0 ≤ M.rewardBound := by
  obtain ⟨r₀, hr₀⟩ := M.Rset_nonempty
  exact (M.Rset_nonneg r₀ hr₀).trans (le_csSup M.isCompact_Rset.bddAbove hr₀)

/-- Every reward in `↥M.Rset` is bounded above by `M.rewardBound`. -/
theorem coe_le_rewardBound (r : ↥M.Rset) : (r : ℝ) ≤ M.rewardBound :=
  le_csSup M.isCompact_Rset.bddAbove r.2

/-- Every reward in `↥M.Rset` has absolute value bounded by `M.rewardBound`. -/
theorem abs_coe_le_rewardBound (r : ↥M.Rset) : |(r : ℝ)| ≤ M.rewardBound := by
  rw [abs_of_nonneg (M.Rset_nonneg r.1 r.2)]
  exact M.coe_le_rewardBound r

/-- Every expected one-step reward is bounded above by `M.rewardBound`. -/
theorem expectedReward_le_rewardBound (γ : P) (x : 𝒳) (u : 𝒰) :
    M.expectedReward γ x u ≤ M.rewardBound := by
  rw [M.expectedReward_eq_integral_rewardKernel γ x u]
  have hint_id : Integrable (fun r : ↥M.Rset ↦ (r : ℝ)) (M.rewardKernel γ (x, u)) := by
    refine (integrable_const M.rewardBound).mono'
      continuous_subtype_val.stronglyMeasurable.aestronglyMeasurable
      (ae_of_all _ fun r ↦ ?_)
    rw [Real.norm_eq_abs]
    exact M.abs_coe_le_rewardBound r
  calc ∫ r : ↥M.Rset, (r : ℝ) ∂M.rewardKernel γ (x, u)
      ≤ ∫ _ : ↥M.Rset, M.rewardBound ∂M.rewardKernel γ (x, u) :=
          integral_mono hint_id (integrable_const M.rewardBound) M.coe_le_rewardBound
    _ = M.rewardBound := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Every expected one-step reward has absolute value bounded by `M.rewardBound`. -/
theorem abs_expectedReward_le_rewardBound (γ : P) (x : 𝒳) (u : 𝒰) :
    |M.expectedReward γ x u| ≤ M.rewardBound := by
  rw [abs_of_nonneg (M.expectedReward_nonneg γ x u)]
  exact M.expectedReward_le_rewardBound γ x u

/-- Existence of a uniform nonnegative bound on all expected one-step rewards. -/
theorem exists_reward_abs_le : ∃ B ≥ 0, ∀ γ x u, |M.expectedReward γ x u| ≤ B :=
  ⟨M.rewardBound, M.rewardBound_nonneg, M.abs_expectedReward_le_rewardBound⟩

end ExpectedReward

/-! ### Bellman evaluation operator and Bellman optimality -/

section Bellman

variable {𝒳 𝒰 P : Type*}
  [TopologicalSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
  [TopologicalSpace 𝒰] [MeasurableSpace 𝒰] [BorelSpace 𝒰] [StandardBorelSpace 𝒰]
  [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P] [Nonempty P]
  (M : ParametricMDP 𝒳 𝒰 P)

/-- One-step Bellman evaluation operator for value function `v : 𝒳 → ℝ` with discount factor `β`
under parameter `γ`. -/
noncomputable def bellmanEval (γ : P) (β : ℝ) (v : 𝒳 → ℝ) (x : 𝒳) (u : 𝒰) : ℝ :=
  M.expectedReward γ x u + β * ∫ y, v y ∂M.transitionKernel γ (x, u)

/-- Definitional formula for `bellmanEval`. -/
theorem bellmanEval_def (γ : P) (β : ℝ) (v : 𝒳 → ℝ) (x : 𝒳) (u : 𝒰) :
    M.bellmanEval γ β v x u =
      M.expectedReward γ x u + β * ∫ y, v y ∂M.transitionKernel γ (x, u) := by rfl

/-- Joint measurability of `bellmanEval` in `(x, u)` for any measurable value function `v`. -/
theorem measurable_bellmanEval (γ : P) (β : ℝ) {v : 𝒳 → ℝ} (hv : Measurable v) :
    Measurable (fun p : 𝒳 × 𝒰 ↦ M.bellmanEval γ β v p.1 p.2) := by
  simp_rw [bellmanEval_def]
  exact (M.measurable_expectedReward γ).add
    (measurable_const.mul hv.stronglyMeasurable.integral_kernel.measurable)

/-- Predicate stating that `(ν, μ)` solves the parametric Bellman optimality equations with
discount factor `β` via a measurable bounded value family `ν` and a stationary deterministic
Markovian admissible policy family `μ`. -/
structure IsBellmanOptimal (β : ℝ) (ν : P → 𝒳 → ℝ) (μ : P → 𝒳 → 𝒰) : Prop where
  /-- Each optimal value function `ν γ` is measurable. -/
  ν_measurable : ∀ γ, Measurable (ν γ)
  /-- Each optimal value function `ν γ` is uniformly bounded. -/
  ν_bdd : ∀ γ, ∃ C : ℝ, ∀ x, |ν γ x| ≤ C
  /-- Each stationary deterministic policy `μ γ` is measurable. -/
  μ_measurable : ∀ γ, Measurable (μ γ)
  /-- Each stationary deterministic policy `μ γ` selects admissible controls. -/
  μ_admissible : ∀ γ x, μ γ x ∈ M.admissible x
  /-- Bellman upper bound over all admissible controls. -/
  bellman_le : ∀ γ x u, u ∈ M.admissible x → M.bellmanEval γ β (ν γ) x u ≤ ν γ x
  /-- Attainment of the Bellman optimality value at the optimal policy `μ`. -/
  bellman_attain : ∀ γ x, M.bellmanEval γ β (ν γ) x (μ γ x) = ν γ x

namespace IsBellmanOptimal

variable {M} {β : ℝ} {ν : P → 𝒳 → ℝ} {μ : P → 𝒳 → 𝒰}

private lemma ν_integrable (h : M.IsBellmanOptimal β ν μ) (γ : P) (p : 𝒳 × 𝒰) :
    Integrable (ν γ) (M.transitionKernel γ p) := by
  obtain ⟨C, hC⟩ := h.ν_bdd γ
  refine (integrable_const C).mono' (h.ν_measurable γ).stronglyMeasurable.aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hC y

/-- The set of one-step Bellman evaluations over admissible controls at `(γ, x)` is bounded
above. -/
theorem bddAbove (h : M.IsBellmanOptimal β ν μ) (γ : P) (x : 𝒳) :
    BddAbove ((M.bellmanEval γ β (ν γ) x) '' M.admissible x) :=
  ⟨ν γ x, by rintro _ ⟨u, hu, rfl⟩; exact h.bellman_le γ x u hu⟩

/-- The optimal value `ν γ x` equals the supremum of one-step Bellman evaluations over
`M.admissible x`. -/
theorem eq_sSup (h : M.IsBellmanOptimal β ν μ) (γ : P) (x : 𝒳) :
    ν γ x = sSup ((M.bellmanEval γ β (ν γ) x) '' M.admissible x) := by
  refine le_antisymm ?_ ?_
  · rw [← h.bellman_attain γ x]
    exact le_csSup (h.bddAbove γ x) ⟨μ γ x, h.μ_admissible γ x, rfl⟩
  · exact csSup_le ((M.admissible_nonempty x).image _)
      (by rintro _ ⟨u, hu, rfl⟩; exact h.bellman_le γ x u hu)

/-- Uniqueness of the bounded measurable Bellman optimal value family for `0 ≤ β < 1`. -/
theorem unique_value {ν₁ ν₂ : P → 𝒳 → ℝ} {μ₁ μ₂ : P → 𝒳 → 𝒰}
    (h₁ : M.IsBellmanOptimal β ν₁ μ₁) (h₂ : M.IsBellmanOptimal β ν₂ μ₂)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) : ν₁ = ν₂ := by
  funext γ x
  obtain ⟨C₁, hC₁⟩ := h₁.ν_bdd γ
  obtain ⟨C₂, hC₂⟩ := h₂.ν_bdd γ
  let S : Set ℝ := Set.range (fun y ↦ |ν₁ γ y - ν₂ γ y|)
  have hS_ne : S.Nonempty := Set.range_nonempty _
  have hS_bdd : BddAbove S := ⟨C₁ + C₂, by
    rintro _ ⟨y, rfl⟩
    exact (abs_sub (ν₁ γ y) (ν₂ γ y)).trans (add_le_add (hC₁ y) (hC₂ y))⟩
  set D : ℝ := sSup S
  have hD_nonneg : 0 ≤ D :=
    (abs_nonneg _).trans (le_csSup hS_bdd ⟨Classical.arbitrary 𝒳, rfl⟩)
  have h_one_side :
      ∀ {νa νb : P → 𝒳 → ℝ} {μa μb : P → 𝒳 → 𝒰}
        (ha : M.IsBellmanOptimal β νa μa) (hb : M.IsBellmanOptimal β νb μb)
        (y : 𝒳),
        νa γ y - νb γ y ≤ β * sSup (Set.range (fun z ↦ |νa γ z - νb γ z|)) := by
    intro νa νb μa μb ha hb y
    set Pker := M.transitionKernel γ (y, μa γ y)
    have hle1 : νa γ y - νb γ y ≤
        M.bellmanEval γ β (νa γ) y (μa γ y) - M.bellmanEval γ β (νb γ) y (μa γ y) := by
      rw [ha.bellman_attain γ y]
      exact sub_le_sub_left (hb.bellman_le γ y (μa γ y) (ha.μ_admissible γ y)) _
    have hdiff :
        M.bellmanEval γ β (νa γ) y (μa γ y) - M.bellmanEval γ β (νb γ) y (μa γ y) =
          β * ∫ z, (νa γ z - νb γ z) ∂Pker := by
      rw [bellmanEval_def, bellmanEval_def,
        integral_sub (ha.ν_integrable γ (y, μa γ y)) (hb.ν_integrable γ (y, μa γ y))]
      ring
    have habs_int : Integrable (fun z ↦ |νa γ z - νb γ z|) Pker :=
      ((ha.ν_integrable γ (y, μa γ y)).sub (hb.ν_integrable γ (y, μa γ y))).abs
    have hD_bdd' : BddAbove (Set.range (fun z ↦ |νa γ z - νb γ z|)) := by
      obtain ⟨Ca, hCa⟩ := ha.ν_bdd γ
      obtain ⟨Cb, hCb⟩ := hb.ν_bdd γ
      exact ⟨Ca + Cb, by
        rintro _ ⟨z, rfl⟩; exact (abs_sub _ _).trans (add_le_add (hCa z) (hCb z))⟩
    calc νa γ y - νb γ y
        ≤ β * ∫ z, (νa γ z - νb γ z) ∂Pker := hdiff ▸ hle1
      _ ≤ β * ∫ z, |νa γ z - νb γ z| ∂Pker := by
          refine mul_le_mul_of_nonneg_left ?_ hβ0
          exact integral_mono ((ha.ν_integrable γ _).sub (hb.ν_integrable γ _)) habs_int
            (fun z ↦ le_abs_self _)
      _ ≤ β * ∫ _, sSup (Set.range (fun z ↦ |νa γ z - νb γ z|)) ∂Pker := by
          refine mul_le_mul_of_nonneg_left ?_ hβ0
          exact integral_mono habs_int (integrable_const _)
            (fun z ↦ le_csSup hD_bdd' ⟨z, rfl⟩)
      _ = β * sSup (Set.range (fun z ↦ |νa γ z - νb γ z|)) := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hD_le : D ≤ β * D := by
    refine csSup_le hS_ne ?_
    rintro _ ⟨y, rfl⟩
    refine abs_le.mpr ⟨?_, h_one_side h₁ h₂ y⟩
    have h21 := h_one_side h₂ h₁ y
    have hS_eq : Set.range (fun z ↦ |ν₂ γ z - ν₁ γ z|) = S := by
      ext r; simp only [Set.mem_range, S, abs_sub_comm]
    rw [hS_eq] at h21
    linarith
  have hD_zero : D = 0 := by nlinarith
  have hxy : |ν₁ γ x - ν₂ γ x| ≤ 0 := hD_zero ▸ le_csSup hS_bdd ⟨x, rfl⟩
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hxy)

/-- Pointwise uniqueness of the optimal value function for `0 ≤ β < 1`. -/
theorem unique_value_apply {ν₁ ν₂ : P → 𝒳 → ℝ} {μ₁ μ₂ : P → 𝒳 → 𝒰}
    (h₁ : M.IsBellmanOptimal β ν₁ μ₁) (h₂ : M.IsBellmanOptimal β ν₂ μ₂)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (γ : P) (x : 𝒳) : ν₁ γ x = ν₂ γ x :=
  congrFun (congrFun (h₁.unique_value h₂ hβ0 hβ1) γ) x

/-- Uniform bound on `|ν γ x|` in terms of any uniform bound `B` on `|expectedReward|`. -/
theorem abs_value_le_of_bound (h : M.IsBellmanOptimal β ν μ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {B : ℝ} (hB : ∀ γ x u, |M.expectedReward γ x u| ≤ B)
    (γ : P) (x : 𝒳) : |ν γ x| ≤ B / (1 - β) := by
  obtain ⟨C, hC⟩ := h.ν_bdd γ
  let S : Set ℝ := Set.range (fun y ↦ |ν γ y|)
  have hS_ne : S.Nonempty := Set.range_nonempty _
  have hS_bdd : BddAbove S := ⟨C, by rintro _ ⟨y, rfl⟩; exact hC y⟩
  set D : ℝ := sSup S
  have hD_le : D ≤ B + β * D := by
    refine csSup_le hS_ne ?_
    rintro _ ⟨y, rfl⟩
    set Pker := M.transitionKernel γ (y, μ γ y)
    have hint_abs : Integrable (fun z ↦ |ν γ z|) Pker := (h.ν_integrable γ (y, μ γ y)).abs
    calc |ν γ y|
        = |M.expectedReward γ y (μ γ y) + β * ∫ z, ν γ z ∂Pker| := by
            rw [← bellmanEval_def, h.bellman_attain γ y]
      _ ≤ |M.expectedReward γ y (μ γ y)| + |β * ∫ z, ν γ z ∂Pker| := abs_add_le _ _
      _ = |M.expectedReward γ y (μ γ y)| + β * |∫ z, ν γ z ∂Pker| := by
            rw [abs_mul, abs_of_nonneg hβ0]
      _ ≤ B + β * ∫ z, |ν γ z| ∂Pker := by
            refine add_le_add (hB γ y (μ γ y)) (mul_le_mul_of_nonneg_left ?_ hβ0)
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (ν γ)
      _ ≤ B + β * ∫ _, D ∂Pker := by
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hβ0)
            exact integral_mono hint_abs (integrable_const D) (fun z ↦ le_csSup hS_bdd ⟨z, rfl⟩)
      _ = B + β * D := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hD_div : D ≤ B / (1 - β) := (le_div_iff₀ h1β).mpr (by linarith)
  exact (le_csSup hS_bdd ⟨x, rfl⟩).trans hD_div

/-- Uniform bound on `|ν γ x|` in terms of `M.rewardBound`. -/
theorem abs_value_le (h : M.IsBellmanOptimal β ν μ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (γ : P) (x : 𝒳) :
    |ν γ x| ≤ M.rewardBound / (1 - β) :=
  h.abs_value_le_of_bound hβ0 hβ1 M.abs_expectedReward_le_rewardBound γ x

/-- Optimal value functions are nonnegative for `0 ≤ β < 1`. -/
theorem value_nonneg (h : M.IsBellmanOptimal β ν μ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (γ : P) (x : 𝒳) : 0 ≤ ν γ x := by
  obtain ⟨C, hC⟩ := h.ν_bdd γ
  let S : Set ℝ := Set.range (ν γ)
  have hS_ne : S.Nonempty := Set.range_nonempty _
  have hS_bdd : BddBelow S := ⟨-C, by
    rintro _ ⟨y, rfl⟩
    exact neg_le_of_abs_le (hC y)⟩
  set m : ℝ := sInf S
  have hm_le : β * m ≤ m := by
    refine le_csInf hS_ne ?_
    rintro _ ⟨y, rfl⟩
    set Pker := M.transitionKernel γ (y, μ γ y)
    have hm_int : β * m ≤ β * ∫ z, ν γ z ∂Pker := by
      refine mul_le_mul_of_nonneg_left ?_ hβ0
      calc m = ∫ _, m ∂Pker := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
        _ ≤ ∫ z, ν γ z ∂Pker :=
            integral_mono (integrable_const m) (h.ν_integrable γ (y, μ γ y))
              (fun z ↦ csInf_le hS_bdd ⟨z, rfl⟩)
    calc β * m ≤ M.expectedReward γ y (μ γ y) + β * ∫ z, ν γ z ∂Pker := by
          linarith [M.expectedReward_nonneg γ y (μ γ y)]
      _ = ν γ y := by rw [← bellmanEval_def, h.bellman_attain γ y]
  have hm_nonneg : 0 ≤ m := by nlinarith
  exact hm_nonneg.trans (csInf_le hS_bdd ⟨x, rfl⟩)

end IsBellmanOptimal

end Bellman

/-! ### Joint KL divergence and Hellinger affinity -/

section JointDivergence

variable {𝒳 𝒰 P : Type*}
  [TopologicalSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
  [TopologicalSpace 𝒰] [MeasurableSpace 𝒰] [BorelSpace 𝒰] [StandardBorelSpace 𝒰]
  [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P] [Nonempty P]
  (M : ParametricMDP 𝒳 𝒰 P)

/-- One-step Kullback-Leibler divergence between the joint reward-transition kernels of parameters
`θ` and `γ` at state-control pair `(x, u)`. -/
noncomputable def jointKL (θ γ : P) (x : 𝒳) (u : 𝒰) : ℝ≥0∞ :=
  InformationTheory.klDiv (M.jointKernel θ (x, u)) (M.jointKernel γ (x, u))

/-- Definitional formula for `jointKL`. -/
theorem jointKL_def (θ γ : P) (x : 𝒳) (u : 𝒰) :
    M.jointKL θ γ x u =
      InformationTheory.klDiv (M.jointKernel θ (x, u)) (M.jointKernel γ (x, u)) := by rfl

/-- The joint Kullback-Leibler divergence from any parameter to itself is zero. -/
@[simp, grind =]
theorem jointKL_self (θ : P) (x : 𝒳) (u : 𝒰) : M.jointKL θ θ x u = 0 := by
  rw [jointKL_def, InformationTheory.klDiv_self]

/-- Joint Kullback-Leibler divergence vanishes if and only if the joint kernels agree at
`(x, u)`. -/
theorem jointKL_eq_zero_iff (θ γ : P) (x : 𝒳) (u : 𝒰) :
    M.jointKL θ γ x u = 0 ↔ M.jointKernel θ (x, u) = M.jointKernel γ (x, u) := by
  rw [jointKL_def, InformationTheory.klDiv_eq_zero_iff]

/-- Integral representation of the Hellinger affinity between `M.jointKernel θ (x, u)` and
`M.jointKernel γ (x, u)` with respect to the dominating product measure `M.lam.prod M.eta`. -/
theorem hellingerAffinity_jointKernel_eq_integral (θ γ : P) (x : 𝒳) (u : 𝒰) :
    InformationTheory.hellingerAffinity (M.jointKernel θ (x, u)) (M.jointKernel γ (x, u)) =
      ∫ p : ↥M.Rset × 𝒳,
        √(M.f θ x u p.1 * M.q θ x u p.2 * (M.f γ x u p.1 * M.q γ x u p.2))
          ∂(M.lam.prod M.eta) := by
  rw [InformationTheory.hellingerAffinity_eq_integral_of_ac
    (M.jointKernel_ac θ (x, u)) (M.jointKernel_ac γ (x, u))]
  refine integral_congr_ae ?_
  filter_upwards [M.rnDeriv_jointKernel θ (x, u), M.rnDeriv_jointKernel γ (x, u)]
    with p hpθ hpγ
  rw [hpθ, hpγ,
    ENNReal.toReal_ofReal (mul_nonneg (M.f_nonneg θ x u p.1) (M.q_nonneg θ x u p.2)),
    ENNReal.toReal_ofReal (mul_nonneg (M.f_nonneg γ x u p.1) (M.q_nonneg γ x u p.2))]

/-- Measurability of the Hellinger affinity between `M.jointKernel θ p` and `M.jointKernel γ p` as
a function of the state-control pair `p : 𝒳 × 𝒰`. -/
theorem measurable_hellingerAffinity_jointKernel (θ γ : P) :
    Measurable (fun p : 𝒳 × 𝒰 ↦
      InformationTheory.hellingerAffinity (M.jointKernel θ p) (M.jointKernel γ p)) := by
  have heq : (fun p : 𝒳 × 𝒰 ↦
      InformationTheory.hellingerAffinity (M.jointKernel θ p) (M.jointKernel γ p)) =
      fun p : 𝒳 × 𝒰 ↦ ∫ z : ↥M.Rset × 𝒳,
        √(M.f θ p.1 p.2 z.1 * M.q θ p.1 p.2 z.2 * (M.f γ p.1 p.2 z.1 * M.q γ p.1 p.2 z.2))
          ∂(M.lam.prod M.eta) :=
    funext fun p ↦ M.hellingerAffinity_jointKernel_eq_integral θ γ p.1 p.2
  rw [heq]
  have hfθ : Measurable (fun u : (𝒳 × 𝒰) × (↥M.Rset × 𝒳) ↦ M.f θ u.1.1 u.1.2 u.2.1) :=
    (M.f_measurable θ).comp (measurable_fst.prodMk measurable_snd.fst)
  have hqθ : Measurable (fun u : (𝒳 × 𝒰) × (↥M.Rset × 𝒳) ↦ M.q θ u.1.1 u.1.2 u.2.2) :=
    (M.q_measurable θ).comp (measurable_fst.prodMk measurable_snd.snd)
  have hfγ : Measurable (fun u : (𝒳 × 𝒰) × (↥M.Rset × 𝒳) ↦ M.f γ u.1.1 u.1.2 u.2.1) :=
    (M.f_measurable γ).comp (measurable_fst.prodMk measurable_snd.fst)
  have hqγ : Measurable (fun u : (𝒳 × 𝒰) × (↥M.Rset × 𝒳) ↦ M.q γ u.1.1 u.1.2 u.2.2) :=
    (M.q_measurable γ).comp (measurable_fst.prodMk measurable_snd.snd)
  have hunc : Measurable (Function.uncurry fun (p : 𝒳 × 𝒰) (z : ↥M.Rset × 𝒳) ↦
      √(M.f θ p.1 p.2 z.1 * M.q θ p.1 p.2 z.2 * (M.f γ p.1 p.2 z.1 * M.q γ p.1 p.2 z.2))) :=
    Real.continuous_sqrt.measurable.comp ((hfθ.mul hqθ).mul (hfγ.mul hqγ))
  exact hunc.stronglyMeasurable.integral_prod_right.measurable

/-- If the joint Kullback-Leibler divergence at `(x, u)` is strictly positive, then the
corresponding Hellinger affinity is strictly less than `1`. -/
theorem hellingerAffinity_jointKernel_lt_one_of_kl_pos {θ γ : P} {x : 𝒳} {u : 𝒰}
    (hkl : 0 < M.jointKL θ γ x u) :
    InformationTheory.hellingerAffinity (M.jointKernel θ (x, u)) (M.jointKernel γ (x, u)) < 1 := by
  have hle :
      InformationTheory.hellingerAffinity (M.jointKernel θ (x, u)) (M.jointKernel γ (x, u)) ≤ 1 :=
    InformationTheory.hellingerAffinity_le_one _ _
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hsq :
      InformationTheory.hellingerSq (M.jointKernel θ (x, u)) (M.jointKernel γ (x, u)) = 0 := by
    rw [InformationTheory.hellingerSq_eq_two_mul_one_sub_hellingerAffinity, heq]
    ring
  have hker : M.jointKernel θ (x, u) = M.jointKernel γ (x, u) :=
    InformationTheory.hellingerSq_eq_zero_iff.mp hsq
  have hkl0 : M.jointKL θ γ x u = 0 := (M.jointKL_eq_zero_iff θ γ x u).mpr hker
  exact hkl.ne' hkl0

end JointDivergence

end ParametricMDP

/-! ### Non-vacuity witness -/

section Witnesses

/-- Non-degenerate two-state, two-control, two-parameter witness simultaneously inhabiting
`ParametricMDP`, `IsBellmanOptimal` at discount factor `1 / 2`, strict positivity of both
densities, strictly positive joint Kullback-Leibler divergence, and a parameter-dependent
optimal policy. -/
theorem exists_nondegenerate_parametricMDP_bellmanOptimal :
    ∃ (M : ParametricMDP Bool Bool Bool) (ν : Bool → Bool → ℝ) (μ : Bool → Bool → Bool),
      M.IsBellmanOptimal (1 / 2) ν μ ∧
      (∀ γ x u r, 0 < M.f γ x u r) ∧
      (∀ γ x u y, 0 < M.q γ x u y) ∧
      0 < M.jointKL false true false false ∧
      μ false false ≠ μ true false := by
  let Rset : Set ℝ := {(0 : ℝ), 1}
  have hRset_nonneg : ∀ r ∈ Rset, (0 : ℝ) ≤ r := by
    intro r hr
    rcases hr with rfl | rfl <;> norm_num
  have hRset_compact : IsCompact Rset := ((Set.finite_singleton (1 : ℝ)).insert 0).isCompact
  let r₀ : ↥Rset := ⟨0, by simp [Rset]⟩
  let r₁ : ↥Rset := ⟨1, by simp [Rset]⟩
  have hr₀_ne_r₁ : r₀ ≠ r₁ := by
    intro h
    have hv := congrArg Subtype.val h
    norm_num [r₀, r₁] at hv
  let lam : Measure ↥Rset := Measure.dirac r₀ + Measure.dirac r₁
  let eta : Measure Bool := Measure.dirac false + Measure.dirac true
  let f : Bool → Bool → Bool → ↥Rset → ℝ := fun γ _ u r ↦
    if γ == u then 1 / 4 + (1 / 2) * (r : ℝ) else 3 / 4 - (1 / 2) * (r : ℝ)
  let q : Bool → Bool → Bool → Bool → ℝ := fun _ _ u y ↦
    if y == u then 3 / 4 else 1 / 4
  have hf_meas : ∀ γ, Measurable (fun p : (Bool × Bool) × ↥Rset ↦ f γ p.1.1 p.1.2 p.2) := by
    intro γ
    have hset : MeasurableSet {p : (Bool × Bool) × ↥Rset | (γ == p.1.2) = true} :=
      (measurableSet_singleton true).preimage (Measurable.of_discrete.comp measurable_fst.snd)
    refine Measurable.ite hset ?_ ?_
    · exact measurable_const.add
        (measurable_const.mul (continuous_subtype_val.measurable.comp measurable_snd))
    · exact measurable_const.sub
        (measurable_const.mul (continuous_subtype_val.measurable.comp measurable_snd))
  have hf_cont : ∀ γ x u, Continuous (f γ x u) := by
    intro γ x u
    dsimp [f]
    split_ifs
    · exact continuous_const.add (continuous_const.mul continuous_subtype_val)
    · exact continuous_const.sub (continuous_const.mul continuous_subtype_val)
  have hf_pos : ∀ γ x u r, 0 < f γ x u r := by
    intro γ x u r
    have hr := r.2
    simp only [Rset, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    dsimp [f]
    rcases hr with hr | hr
    · split_ifs <;> norm_num [hr]
    · split_ifs <;> norm_num [hr]
  have hf_nonneg : ∀ γ x u r, 0 ≤ f γ x u r := fun γ x u r ↦ (hf_pos γ x u r).le
  have hf_lint : ∀ γ x u, ∫⁻ r, ENNReal.ofReal (f γ x u r) ∂lam = 1 := by
    intro γ x u
    rw [lintegral_add_measure, lintegral_dirac, lintegral_dirac]
    dsimp [f, r₀, r₁]
    split_ifs <;>
      · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
  have hq_meas : ∀ γ, Measurable (fun p : (Bool × Bool) × Bool ↦ q γ p.1.1 p.1.2 p.2) := by
    intro γ
    exact Measurable.of_discrete
  have hq_pos : ∀ γ x u y, 0 < q γ x u y := by
    intro γ x u y
    dsimp [q]
    split_ifs <;> norm_num
  have hq_nonneg : ∀ γ x u y, 0 ≤ q γ x u y := fun γ x u y ↦ (hq_pos γ x u y).le
  have hq_lint : ∀ γ x u, ∫⁻ y, ENNReal.ofReal (q γ x u y) ∂eta = 1 := by
    intro γ x u
    rw [lintegral_add_measure, lintegral_dirac, lintegral_dirac]
    dsimp [q]
    cases u
    · simp only [beq_self_eq_true, Bool.true_beq, ↓reduceIte]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    · simp only [Bool.false_beq, beq_self_eq_true, ↓reduceIte]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
  let M : ParametricMDP Bool Bool Bool :=
    { Rset := Rset
      Rset_nonneg := hRset_nonneg
      isCompact_Rset := hRset_compact
      lam := lam
      sigmaFinite_lam := inferInstance
      eta := eta
      sigmaFinite_eta := inferInstance
      admissible := fun _ ↦ Set.univ
      isCompact_admissible := fun _ ↦ isCompact_univ
      admissible_nonempty := fun _ ↦ ⟨false, trivial⟩
      admissible_iUnion_eq_univ := by ext x; simp
      measurableSet_admissiblePairs := by
        rw [show {p : Bool × Bool | p.2 ∈ (Set.univ : Set Bool)} = Set.univ from by simp]
        exact MeasurableSet.univ
      f := f
      f_measurable := hf_meas
      f_continuous := hf_cont
      f_nonneg := hf_nonneg
      f_lintegral_eq_one := hf_lint
      q := q
      q_measurable := hq_meas
      q_nonneg := hq_nonneg
      q_lintegral_eq_one := hq_lint }
  let ν : Bool → Bool → ℝ := fun _ _ ↦ 3 / 2
  let μ : Bool → Bool → Bool := fun γ _ ↦ γ
  have hexp_r : ∀ γ x u, M.expectedReward γ x u = if γ == u then 3 / 4 else 1 / 4 := by
    intro γ x u
    rw [ParametricMDP.expectedReward_def]
    change ∫ r : ↥Rset, (r : ℝ) * f γ x u r ∂(Measure.dirac r₀ + Measure.dirac r₁) = _
    rw [integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
      integral_dirac, integral_dirac]
    dsimp [f, r₀, r₁]
    split_ifs <;> norm_num
  have hbell : ∀ γ x u, M.bellmanEval γ (1 / 2) (ν γ) x u =
      (if γ == u then 3 / 4 else 1 / 4) + 3 / 4 := by
    intro γ x u
    rw [ParametricMDP.bellmanEval_def, hexp_r]
    have hconst : ∫ y : Bool, ν γ y ∂M.transitionKernel γ (x, u) = 3 / 2 := by
      dsimp [ν]
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [hconst]
    ring
  have hopt : M.IsBellmanOptimal (1 / 2) ν μ :=
    { ν_measurable := fun _ ↦ measurable_const
      ν_bdd := fun _ ↦ ⟨3 / 2, fun _ ↦ by norm_num [ν]⟩
      μ_measurable := fun _ ↦ measurable_const
      μ_admissible := fun _ _ ↦ trivial
      bellman_le := fun γ x u _ ↦ by
        rw [hbell]
        dsimp [ν]
        split_ifs <;> norm_num
      bellman_attain := fun γ x ↦ by
        rw [hbell]
        simp [μ, ν]
        norm_num }
  have hkl : 0 < M.jointKL false true false false := by
    rw [pos_iff_ne_zero, ne_eq, M.jointKL_eq_zero_iff]
    intro heq
    have hs := congrArg (fun m : Measure (↥Rset × Bool) ↦ m ({r₀} ×ˢ Set.univ)) heq
    rw [M.jointKernel_apply_prod, M.jointKernel_apply_prod,
      measure_univ, measure_univ, mul_one, mul_one] at hs
    rw [M.rewardKernel_apply', M.rewardKernel_apply',
      ← lintegral_indicator (measurableSet_singleton r₀),
      ← lintegral_indicator (measurableSet_singleton r₀)] at hs
    change ∫⁻ r, ({r₀} : Set ↥Rset).indicator (fun r ↦ ENNReal.ofReal (M.f false false false r)) r
        ∂(Measure.dirac r₀ + Measure.dirac r₁) =
      ∫⁻ r, ({r₀} : Set ↥Rset).indicator (fun r ↦ ENNReal.ofReal (M.f true false false r)) r
        ∂(Measure.dirac r₀ + Measure.dirac r₁) at hs
    rw [lintegral_add_measure, lintegral_add_measure,
      lintegral_dirac, lintegral_dirac, lintegral_dirac, lintegral_dirac] at hs
    simp only [Set.mem_singleton_iff, Set.indicator_of_mem, hr₀_ne_r₁.symm,
      not_false_eq_true, Set.indicator_of_notMem, add_zero] at hs
    have hf0 : M.f false false false r₀ = 1 / 4 := by simp [M, f, r₀]
    have hf1 : M.f true false false r₀ = 3 / 4 := by simp [M, f, r₀]
    rw [hf0, hf1] at hs
    have hr := congrArg ENNReal.toReal hs
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at hr
    norm_num at hr
  refine ⟨M, ν, μ, hopt, hf_pos, hq_pos, hkl, ?_⟩
  simp [μ]

end Witnesses

end Papers.arxiv_2405_08253
