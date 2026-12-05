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

public import Papers.arxiv_2405_08253.RegretDecomposition
public import Papers.arxiv_2405_08253.ThompsonSampling

import Mathlib.Topology.DiscreteSubset

/-!
# Motivating Counterexamples for Standard, State, and Residual Regret

This module formalizes the deterministic counterexamples illustrating limitations of standard
infinite-horizon and finite-horizon regret versus expected residual regret in non-trivial
absorbing Markov decision processes (`ParametricMDP`):

* `finitePenaltyMDP`: two-branch absorbing three-state MDP where an initial guess at `t = 0`
  permanently locks in either reward `1` forever (if correct) or `0` forever (if wrong),
  violating uniform identifiability and producing exponential (`β^{-n}`) period-`n` regret
  divergence (`0 < β < 1`) and linear (`(n - 1) * (1 - π₀(θ | x₀))`) undiscounted regret growth
  (`β = 1`).
* `superlinearPenaltyMDP`: horizon-`N` compact-reward realization (`ThreeState × Fin (N + 2)`) of
  the time-growing variant in which a correct initial guess yields reward `t` in period `t ≥ 1`
  (`1 ≤ t ≤ N + 1`), producing exact quadratic undiscounted finite-horizon regret
  `(n * (n - 1) / 2) * (1 - π₀(θ | (x₀, 0)))` for `1 ≤ n ≤ N + 2` and `regret(n) / n → +∞`.
* `statePenaltyMDP`: four-control absorbing three-state MDP where Thompson sampling collapses
  to the true posterior almost surely for `n ≥ 2` (`expectedResidualRegret = 0`), while
  incurring strictly positive constant discounted state regret `π₀(A | x₀) * (1 / 2) / (1 - β)`
  and linear `0.5`-per-period undiscounted continuation gap from `n ≥ 2` onward.

## Main declarations

* `Papers.«arxiv-2405.08253».ThreeState`, `Papers.«arxiv-2405.08253».TwoParam`,
  `Papers.«arxiv-2405.08253».StatePenaltyControl`: finite discrete state, parameter, and control
  types.
* `Papers.«arxiv-2405.08253».finitePenaltyMDP`,
  `Papers.«arxiv-2405.08253».isBellmanOptimal_finitePenaltyMDP`,
  `Papers.«arxiv-2405.08253».expectedRegretN_finitePenaltyMDP`,
  `Papers.«arxiv-2405.08253».tendsto_expectedRegretN_finitePenaltyMDP_atTop`,
  `Papers.«arxiv-2405.08253».expectedFiniteRegretN_finitePenaltyMDP`,
  `Papers.«arxiv-2405.08253».tendsto_expectedFiniteRegretN_finitePenaltyMDP_atTop`,
  `Papers.«arxiv-2405.08253».undiscounted_finiteRegret_finitePenaltyMDP`,
  `Papers.«arxiv-2405.08253».not_isUniformlyIdentifiable_finitePenaltyMDP`: constant-reward
  divergent-regret MDP and theorems.
* `Papers.«arxiv-2405.08253».superlinearPenaltyMDP`,
  `Papers.«arxiv-2405.08253».isBellmanOptimal_superlinearPenaltyMDP`,
  `Papers.«arxiv-2405.08253».undiscounted_finiteRegret_superlinearPenaltyMDP`,
  `Papers.«arxiv-2405.08253».tendsto_undiscounted_finiteRegret_superlinearPenaltyMDP_div_atTop`:
  horizon-`N` time-growing-reward MDP, quadratic undiscounted finite-horizon regret, and
  super-linear (`regret(n) / n → +∞`) divergence.
* `Papers.«arxiv-2405.08253».statePenaltyMDP`,
  `Papers.«arxiv-2405.08253».isBellmanOptimal_statePenaltyMDP`,
  `Papers.«arxiv-2405.08253».ae_posterior_paramB_eq_one_statePenaltyMDP`,
  `Papers.«arxiv-2405.08253».expectedResidualRegret_statePenaltyMDP_eq_zero`,
  `Papers.«arxiv-2405.08253».expectedStateRegret_statePenaltyMDP`,
  `Papers.«arxiv-2405.08253».expectedStateRegret_statePenaltyMDP_pos`,
  `Papers.«arxiv-2405.08253».mul_expectedStateRegret_statePenaltyMDP`,
  `Papers.«arxiv-2405.08253».undiscounted_continuationGap_statePenaltyMDP`: positive state
  regret with zero residual regret for `n ≥ 2` and linear `0.5`-per-period undiscounted
  continuation gap.

## Source correspondence

* `TS_DIH_20260921_noformat.tex` (`arXiv:2405.08253v4`):
  Appendix A (Example A.1 and standard/state/residual regret examples, including the super-linear
  variant) and Section 5 (Assumption 2).
* **Formalization notes on `0 < β` and compact reward support**:
  - Because period-`n` rescaling `β^{-n}` requires `β ≠ 0`, `expectedRegretN_finitePenaltyMDP` and
    `expectedFiniteRegretN_finitePenaltyMDP` carry the sharp `0 < β < 1` guard (at `β = 0`,
    period-`0` standard regret is `0`).
  - In the super-linear variant, rewards after a correct initial guess equal the number of periods
    spent in the absorbing branch (`1, 2, ...`). Because `ParametricMDP` requires compact reward
    support `Rset ⊂ ℝ_+`, `superlinearPenaltyMDP N` caps the period counter at `N + 1`, matching
    the untruncated process identically across all horizons `n ≤ N + 2` within the `ParametricMDP`
    framework.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2405_08253

/-- Three-state absorbing chain state space `{x0, xA, xB}`. -/
inductive ThreeState : Type
  | /-- Initial decision state `x_0`. -/ x0
  | /-- Absorbing branch `x_A`. -/ xA
  | /-- Absorbing branch `x_B`. -/ xB
  deriving DecidableEq

/-- Binary parameter space `{paramA, paramB}`. -/
inductive TwoParam : Type
  | /-- Parameter value `A`. -/ paramA
  | /-- Parameter value `B`. -/ paramB
  deriving DecidableEq

/-- Four-control space `{ctrlA, ctrlB, ctrl1, ctrl2}` for the absorbing-branch state-penalty MDP. -/
inductive StatePenaltyControl : Type
  | /-- Initial transition control `A` from `x_0` to `x_A`. -/ ctrlA
  | /-- Initial transition control `B` from `x_0` to `x_B`. -/ ctrlB
  | /-- Absorbing-branch control `1`. -/ ctrl1
  | /-- Absorbing-branch control `2`. -/ ctrl2
  deriving DecidableEq

private lemma discrete_borel_eq {α : Type*} [TopologicalSpace α] [DiscreteTopology α] :
    (⊤ : MeasurableSpace α) = borel α :=
  (eq_top_iff.mpr fun s _ ↦ MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)).symm

/-- Fintype instance on `ThreeState`. -/
instance instFintypeThreeState : Fintype ThreeState :=
  ⟨{.x0, .xA, .xB}, by rintro (_ | _ | _) <;> simp⟩
/-- Fintype instance on `TwoParam`. -/
instance instFintypeTwoParam : Fintype TwoParam := ⟨{.paramA, .paramB}, by rintro (_ | _) <;> simp⟩
/-- Fintype instance on `StatePenaltyControl`. -/
instance instFintypeStatePenaltyControl : Fintype StatePenaltyControl :=
  ⟨{.ctrlA, .ctrlB, .ctrl1, .ctrl2}, by rintro (_ | _ | _ | _) <;> simp⟩
/-- Nonemptiness of `ThreeState`. -/
instance instNonemptyThreeState : Nonempty ThreeState := ⟨.x0⟩
/-- Nonemptiness of `TwoParam`. -/
instance instNonemptyTwoParam : Nonempty TwoParam := ⟨.paramA⟩
/-- Nonemptiness of `StatePenaltyControl`. -/
instance instNonemptyStatePenaltyControl : Nonempty StatePenaltyControl := ⟨.ctrlA⟩
/-- Discrete topology on `ThreeState`. -/
instance instTopologicalSpaceThreeState : TopologicalSpace ThreeState := ⊥
/-- `ThreeState` has the discrete topology. -/
instance instDiscreteTopologyThreeState : DiscreteTopology ThreeState := ⟨rfl⟩
/-- Discrete measurable space on `ThreeState`. -/
instance instMeasurableSpaceThreeState : MeasurableSpace ThreeState := ⊤
/-- `ThreeState` has discrete measurable sets. -/
instance instDiscreteMeasurableSpaceThreeState : DiscreteMeasurableSpace ThreeState :=
  ⟨fun _ ↦ trivial⟩
/-- Borel space instance on `ThreeState`. -/
instance instBorelSpaceThreeState : BorelSpace ThreeState := ⟨discrete_borel_eq⟩
/-- Discrete topology on `TwoParam`. -/
instance instTopologicalSpaceTwoParam : TopologicalSpace TwoParam := ⊥
/-- `TwoParam` has the discrete topology. -/
instance instDiscreteTopologyTwoParam : DiscreteTopology TwoParam := ⟨rfl⟩
/-- Discrete measurable space on `TwoParam`. -/
instance instMeasurableSpaceTwoParam : MeasurableSpace TwoParam := ⊤
/-- `TwoParam` has discrete measurable sets. -/
instance instDiscreteMeasurableSpaceTwoParam : DiscreteMeasurableSpace TwoParam := ⟨fun _ ↦ trivial⟩
/-- Borel space instance on `TwoParam`. -/
instance instBorelSpaceTwoParam : BorelSpace TwoParam := ⟨discrete_borel_eq⟩
/-- Discrete topology on `StatePenaltyControl`. -/
instance instTopologicalSpaceStatePenaltyControl : TopologicalSpace StatePenaltyControl := ⊥
/-- `StatePenaltyControl` has the discrete topology. -/
instance instDiscreteTopologyStatePenaltyControl : DiscreteTopology StatePenaltyControl := ⟨rfl⟩
/-- Discrete measurable space on `StatePenaltyControl`. -/
instance instMeasurableSpaceStatePenaltyControl : MeasurableSpace StatePenaltyControl := ⊤
/-- `StatePenaltyControl` has discrete measurable sets. -/
instance instDiscreteMeasurableSpaceStatePenaltyControl :
    DiscreteMeasurableSpace StatePenaltyControl := ⟨fun _ ↦ trivial⟩
/-- Borel space instance on `StatePenaltyControl`. -/
instance instBorelSpaceStatePenaltyControl : BorelSpace StatePenaltyControl := ⟨discrete_borel_eq⟩

private lemma withDensity_eq_dirac_of_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : Measure α) (s : α) (hν : ν {s} = 1) :
    ν.withDensity (fun y ↦ ENNReal.ofReal (({s} : Set α).indicator (fun _ ↦ (1 : ℝ)) y)) =
      Measure.dirac s := by
  classical
  ext A hA; rw [withDensity_apply _ hA, Measure.dirac_apply' s hA]
  have hind : (fun y ↦ ENNReal.ofReal (({s} : Set α).indicator (fun _ ↦ (1 : ℝ)) y)) =
      ({s} : Set α).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by ext y; by_cases hy : y = s <;> simp [hy]
  rw [hind, setLIntegral_indicator (measurableSet_singleton s), lintegral_const,
    Measure.restrict_apply_univ, one_mul]
  by_cases hs : s ∈ A
  · rw [Set.singleton_inter_of_mem hs, hν, Set.indicator_of_mem hs, Pi.one_apply]
  · rw [Set.singleton_inter_of_notMem hs, measure_empty, Set.indicator_of_notMem hs]

private lemma isFiniteMeasure_sum_dirac {α β : Type*} [Finite α] [MeasurableSpace β]
    (g : α → β) : IsFiniteMeasure (Measure.sum fun x : α ↦ Measure.dirac (g x)) := by
  let := Fintype.ofFinite α
  exact ⟨by rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]; simp⟩

private lemma sum_dirac_singleton_eq_one {α β : Type*} [Finite α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {g : α → β} (hg : Function.Injective g) (a : α) :
    (Measure.sum fun x : α ↦ Measure.dirac (g x)) {g a} = 1 := by
  let := Fintype.ofFinite α
  classical
  rw [Measure.sum_apply _ (measurableSet_singleton (g a)), tsum_fintype,
    Finset.sum_eq_single a]
  · simp
  · intro x _ hx
    simp [Measure.dirac_apply' _ (measurableSet_singleton (g a)), (hg.ne hx).symm]
  · intro ha; exact absurd (Finset.mem_univ a) ha

section DeterministicHelpers

variable {𝒳 𝒰 : Type*}
  [TopologicalSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
  [TopologicalSpace 𝒰] [MeasurableSpace 𝒰] [BorelSpace 𝒰] [StandardBorelSpace 𝒰]

private noncomputable def mkDetMDP [Finite 𝒳] [DiscreteMeasurableSpace 𝒳] [Finite 𝒰]
    (Rset : Set ℝ) (hR0 : ∀ r ∈ Rset, 0 ≤ r) (hRfin : Rset.Finite) (lam : Measure ↥Rset)
    [SigmaFinite lam] (adm : 𝒳 → Set 𝒰) (hadm_ne : ∀ x, (adm x).Nonempty)
    (hadm_univ : ∀ u, ∃ x, u ∈ adm x) (rew : TwoParam → 𝒳 → 𝒰 → ↥Rset)
    (hlam : ∀ γ x u, lam {rew γ x u} = 1) (next : 𝒳 → 𝒰 → 𝒳) :
    ParametricMDP 𝒳 𝒰 TwoParam :=
  have : IsFiniteMeasure (Measure.sum fun y : 𝒳 ↦ Measure.dirac y) :=
    isFiniteMeasure_sum_dirac id
  { Rset, Rset_nonneg := hR0, isCompact_Rset := hRfin.isCompact, lam,
    sigmaFinite_lam := inferInstance,
    eta := Measure.sum fun y : 𝒳 ↦ Measure.dirac y,
    sigmaFinite_eta := inferInstance, admissible := adm,
    isCompact_admissible := fun x ↦ (Set.toFinite (adm x)).isCompact,
    admissible_nonempty := hadm_ne,
    admissible_iUnion_eq_univ :=
      Set.eq_univ_iff_forall.mpr fun u ↦ Set.mem_iUnion.mpr (hadm_univ u),
    measurableSet_admissiblePairs := (Set.toFinite _).countable.measurableSet,
    f := fun γ x u r ↦ ({rew γ x u} : Set ↥Rset).indicator (fun _ ↦ (1 : ℝ)) r,
    f_measurable := fun γ ↦ measurable_from_prod_countable_right fun xu ↦ by
      classical
      exact measurable_const.indicator (measurableSet_singleton (rew γ xu.1 xu.2)),
    f_continuous := fun _ _ _ ↦ by
      have : Finite ↥Rset := hRfin.to_subtype
      have : DiscreteTopology ↥Rset := Finite.instDiscreteTopology
      exact continuous_of_discreteTopology,
    f_nonneg := fun _ _ _ _ ↦ by classical rw [Set.indicator_apply]; split_ifs <;> norm_num,
    f_lintegral_eq_one := fun γ x u ↦ by
      have hwd := congrArg (· Set.univ)
        (withDensity_eq_dirac_of_singleton lam (rew γ x u) (hlam γ x u))
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _),
        Pi.one_apply] at hwd
      exact hwd,
    q := fun _ x u y ↦ ({next x u} : Set 𝒳).indicator (fun _ ↦ (1 : ℝ)) y,
    q_measurable := fun _ ↦ measurable_from_prod_countable_right fun _ ↦ Measurable.of_discrete,
    q_nonneg := fun _ _ _ _ ↦ by classical rw [Set.indicator_apply]; split_ifs <;> norm_num,
    q_lintegral_eq_one := fun _ x u ↦ by
      simpa [withDensity_apply _ MeasurableSet.univ] using
        congrArg (· Set.univ) (withDensity_eq_dirac_of_singleton
          (Measure.sum fun y : 𝒳 ↦ Measure.dirac y) (next x u)
          (sum_dirac_singleton_eq_one Function.injective_id (next x u))) }

private lemma mkDetMDP_kernels [Finite 𝒳] [DiscreteMeasurableSpace 𝒳] [Finite 𝒰]
    {Rset : Set ℝ} {hR0 : ∀ r ∈ Rset, 0 ≤ r}
    {hRfin : Rset.Finite} {lam : Measure ↥Rset} [SigmaFinite lam] {adm : 𝒳 → Set 𝒰}
    {hadm_ne : ∀ x, (adm x).Nonempty} {hadm_univ : ∀ u, ∃ x, u ∈ adm x}
    {rew : TwoParam → 𝒳 → 𝒰 → ↥Rset} {hlam : ∀ γ x u, lam {rew γ x u} = 1}
    {next : 𝒳 → 𝒰 → 𝒳} (γ : TwoParam) (x : 𝒳) (u : 𝒰) :
    let M := mkDetMDP Rset hR0 hRfin lam adm hadm_ne hadm_univ rew hlam next
    M.rewardKernel γ (x, u) = Measure.dirac ⟨(rew γ x u : ℝ), (rew γ x u).2⟩ ∧
      M.transitionKernel γ (x, u) = Measure.dirac (next x u) ∧
      M.expectedReward γ x u = (rew γ x u : ℝ) := by
  classical
  intro M; let r0 : ↥M.Rset := ⟨(rew γ x u : ℝ), (rew γ x u).2⟩
  have hr0 : r0 = rew γ x u := Subtype.ext rfl
  have hr : M.rewardKernel γ (x, u) = Measure.dirac r0 := by
    rw [M.rewardKernel_apply, hr0]
    exact withDensity_eq_dirac_of_singleton lam (rew γ x u) (hlam γ x u)
  have hq : M.transitionKernel γ (x, u) = Measure.dirac (next x u) := by
    rw [M.transitionKernel_apply]; dsimp only [M, mkDetMDP]
    exact withDensity_eq_dirac_of_singleton
      (Measure.sum fun y : 𝒳 ↦ Measure.dirac y) (next x u)
      (sum_dirac_singleton_eq_one Function.injective_id _)
  exact ⟨hr, hq, by rw [M.expectedReward_eq_integral_rewardKernel, hr, integral_dirac]⟩

private lemma isBellmanOptimal_of_det [Finite 𝒳] [DiscreteMeasurableSpace 𝒳] [Finite 𝒰]
    {Rset : Set ℝ} {hR0 : ∀ r ∈ Rset, 0 ≤ r}
    {hRfin : Rset.Finite} {lam : Measure ↥Rset} [SigmaFinite lam] {adm : 𝒳 → Set 𝒰}
    {hadm_ne : ∀ x, (adm x).Nonempty} {hadm_univ : ∀ u, ∃ x, u ∈ adm x}
    {rew : TwoParam → 𝒳 → 𝒰 → ↥Rset} {hlam : ∀ γ x u, lam {rew γ x u} = 1}
    {next : 𝒳 → 𝒰 → 𝒳} (β C : ℝ) (ν : TwoParam → 𝒳 → ℝ)
    (μ_opt : TwoParam → 𝒳 → 𝒰) (hbdd : ∀ γ x, |ν γ x| ≤ C)
    (hadm : ∀ γ x, μ_opt γ x ∈ adm x)
    (hle : ∀ γ x u, u ∈ adm x → (rew γ x u : ℝ) + β * ν γ (next x u) ≤ ν γ x)
    (hatt : ∀ γ x, (rew γ x (μ_opt γ x) : ℝ) + β * ν γ (next x (μ_opt γ x)) = ν γ x) :
    (mkDetMDP Rset hR0 hRfin lam adm hadm_ne hadm_univ rew hlam next).IsBellmanOptimal
      β ν μ_opt := by
  let M := mkDetMDP Rset hR0 hRfin lam adm hadm_ne hadm_univ rew hlam next
  refine ⟨fun _ ↦ Measurable.of_discrete, fun γ ↦ ⟨C, hbdd γ⟩,
    fun _ ↦ Measurable.of_discrete, hadm, fun γ x u hu ↦ ?_, fun γ x ↦ ?_⟩
  · have hk := mkDetMDP_kernels (hR0 := hR0) (hRfin := hRfin) (hadm_ne := hadm_ne)
      (hadm_univ := hadm_univ) (hlam := hlam) (next := next) γ x u
    rw [M.bellmanEval_def, hk.2.2, hk.2.1, integral_dirac]; exact hle γ x u hu
  · have hk := mkDetMDP_kernels (hR0 := hR0) (hRfin := hRfin) (hadm_ne := hadm_ne)
      (hadm_univ := hadm_univ) (hlam := hlam) (next := next) γ x (μ_opt γ x)
    rw [M.bellmanEval_def, hk.2.2, hk.2.1, integral_dirac]; exact hatt γ x

variable (M : ParametricMDP 𝒳 𝒰 TwoParam)

private lemma prob_paramVar_zero_eq_prior (π₀ : Kernel 𝒳 TwoParam) [IsMarkovKernel π₀]
    (μ : RandomizedPolicy M) (θ : TwoParam) (x₀ : 𝒳) (γ : TwoParam) :
    (trajMeasure M (bayesPosterior M π₀) μ θ x₀).real {ω | paramVar 0 ω = γ} =
      (π₀ x₀).real {γ} := by
  rw [← expectedPosterior_eq_prob_paramVar_eq, expectedPosterior_def]
  have hae : ∀ᵐ ω ∂trajMeasure M (bayesPosterior M π₀) μ θ x₀,
      ((bayesPosterior M π₀).kernel 0 (historyProj 0 ω)).real {γ} = (π₀ x₀).real {γ} := by
    filter_upwards [ae_stateVar_zero M (bayesPosterior M π₀) μ θ x₀] with ω hω
    rw [historyProj_zero, hω, bayesPosterior_zero_apply]
  rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma ae_oneStep_stationary_dirac [Finite 𝒳] [DiscreteMeasurableSpace 𝒳]
    [DiscreteMeasurableSpace 𝒰] (π : PosteriorRule M)
    (μ_det : TwoParam → 𝒳 → 𝒰) (h_meas : ∀ γ, Measurable (μ_det γ))
    (h_adm : ∀ γ x, μ_det γ x ∈ M.admissible x) (θ : TwoParam) (x₀ : 𝒳)
    (next : 𝒳 → 𝒰 → 𝒳)
    (hq : ∀ x u, M.transitionKernel θ (x, u) = Measure.dirac (next x u))
    (rew : 𝒳 → 𝒰 → ↥M.Rset)
    (hf : ∀ x u, M.rewardKernel θ (x, u) = Measure.dirac (rew x u)) (t : ℕ) :
    ∀ᵐ ω ∂trajMeasure M π (stationaryPolicy M μ_det h_meas h_adm) θ x₀,
      controlVar t ω = μ_det (paramVar t ω) (stateVar t ω) ∧
        rewardVar t ω = rew (stateVar t ω) (controlVar t ω) ∧
        stateVar (t + 1) ω = next (stateVar t ω) (controlVar t ω) := by
  let μ := stationaryPolicy M μ_det h_meas h_adm
  have hm_μ : Measurable (Function.uncurry μ_det) :=
    measurable_from_prod_countable_right fun _ ↦ Measurable.of_discrete
  have hm_next : Measurable (Function.uncurry next) :=
    measurable_from_prod_countable_right fun _ ↦ Measurable.of_discrete
  have hm_rew : Measurable (Function.uncurry rew) :=
    measurable_from_prod_countable_right fun _ ↦ Measurable.of_discrete
  let E : Set (SampleSpace 𝒳 𝒰 TwoParam M.Rset) :=
    {ω | controlVar t ω = μ_det (paramVar t ω) (stateVar t ω) ∧
      rewardVar t ω = rew (stateVar t ω) (controlVar t ω) ∧
      stateVar (t + 1) ω = next (stateVar t ω) (controlVar t ω)}
  have hS : MeasurableSet Eᶜ := ((measurableSet_eq_fun (measurable_controlVar t)
    (hm_μ.comp ((measurable_paramVar t).prodMk (measurable_stateVar t)))).inter
    ((measurableSet_eq_fun (measurable_rewardVar t)
      (hm_rew.comp ((measurable_stateVar t).prodMk (measurable_controlVar t)))).inter
      (measurableSet_eq_fun (measurable_stateVar (t + 1))
        (hm_next.comp ((measurable_stateVar t).prodMk (measurable_controlVar t)))))).compl
  let A : Set (History 𝒳 𝒰 TwoParam M.Rset t × TwoParam × 𝒰 × ↥M.Rset × 𝒳) :=
    {p | p.2.2.1 = μ_det p.2.1 p.1.2 ∧ p.2.2.2.1 = rew p.1.2 p.2.2.1 ∧
      p.2.2.2.2 = next p.1.2 p.2.2.1}
  have hA : MeasurableSet A := (measurableSet_eq_fun measurable_snd.snd.fst
    (hm_μ.comp (measurable_snd.fst.prodMk measurable_fst.snd))).inter
    ((measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp
      (measurable_snd.comp measurable_snd))) (hm_rew.comp (measurable_fst.snd.prodMk
        measurable_snd.snd.fst))).inter (measurableSet_eq_fun measurable_snd.snd.snd.snd
      (hm_next.comp (measurable_fst.snd.prodMk measurable_snd.snd.fst))))
  let g (h' : History 𝒳 𝒰 TwoParam M.Rset t) (z : TwoParam × 𝒰 × ↥M.Rset × 𝒳) :
      ℝ≥0∞ := Aᶜ.indicator 1 (h', z)
  have hg : Measurable (Function.uncurry g) := measurable_const.indicator hA.compl
  have hae : (trajMeasure M π μ θ x₀) Eᶜ = 0 := by
    rw [← lintegral_indicator_one hS]
    have hind (ω : SampleSpace 𝒳 𝒰 TwoParam M.Rset) : Eᶜ.indicator 1 ω = g
        (historyProj t ω) (paramVar t ω, controlVar t ω, rewardVar t ω, stateVar (t + 1) ω) := by
      have hiff : ω ∈ E ↔ (historyProj t ω,
          (paramVar t ω, controlVar t ω, rewardVar t ω, stateVar (t + 1) ω)) ∈ A := by
        simp only [E, A, Set.mem_ofPred_eq, historyProj_eq_snd]
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_notMem (not_not.mpr hω)]; symm
        exact Set.indicator_of_notMem (not_not.mpr (hiff.mp hω)) _
      · rw [Set.indicator_of_mem hω, Pi.one_apply]; symm
        exact Set.indicator_of_mem (Set.mem_compl (mt hiff.mpr hω)) _
    simp_rw [hind]; rw [lintegral_one_step_eq_lintegral_periodKernel M π μ θ x₀ t hg]
    have h0 (h' : History 𝒳 𝒰 TwoParam M.Rset t) :
        ∫⁻ z, g h' z ∂periodKernel M π μ θ t h' = 0 := by
      have hm : Measurable (g h') := hg.comp (measurable_prodMk_left (x := h'))
      rw [lintegral_periodKernel M π μ θ t h' hm]
      have hγ (γ : TwoParam) : ∫⁻ u, ∫⁻ r, ∫⁻ x', g h' (γ, u, r, x')
          ∂M.transitionKernel θ (h'.2, u) ∂M.rewardKernel θ (h'.2, u)
          ∂(stationaryPolicy M μ_det h_meas h_adm).kernel t (h', γ) = 0 := by
        have hstep (u : 𝒰) : ∫⁻ r, ∫⁻ x', g h' (γ, u, r, x') ∂M.transitionKernel θ (h'.2, u)
            ∂M.rewardKernel θ (h'.2, u) = g h' (γ, u, rew h'.2 u, next h'.2 u) := by
          have hmr : Measurable (fun r ↦ g h' (γ, u, r, next h'.2 u)) := hm.comp
            (measurable_const.prodMk (measurable_const.prodMk
              (measurable_id.prodMk measurable_const)))
          rw [hq, hf]; simp_rw [lintegral_dirac' _ Measurable.of_discrete]
          exact lintegral_dirac' _ hmr
        simp_rw [hstep]
        rw [stationaryPolicy_kernel_apply, lintegral_dirac' _ Measurable.of_discrete]
        exact Set.indicator_of_notMem (not_not.mpr ⟨rfl, rfl, rfl⟩) _
      rw [funext hγ, lintegral_zero]
    simp_rw [h0, lintegral_zero]
  exact ae_iff.mpr hae

private lemma ae_absorbing_stateVar [Finite 𝒳] [DiscreteMeasurableSpace 𝒳]
    [DiscreteMeasurableSpace 𝒰] (π : PosteriorRule M)
    {μ_det : TwoParam → 𝒳 → 𝒰} (h_meas : ∀ γ, Measurable (μ_det γ))
    (h_adm : ∀ γ x, μ_det γ x ∈ M.admissible x) (θ : TwoParam) (x₀ : 𝒳)
    (next : 𝒳 → 𝒰 → 𝒳)
    (hq : ∀ x u, M.transitionKernel θ (x, u) = Measure.dirac (next x u))
    (rew : 𝒳 → 𝒰 → ↥M.Rset)
    (hf : ∀ x u, M.rewardKernel θ (x, u) = Measure.dirac (rew x u))
    (habs : ∀ u v, next (next x₀ u) v = next x₀ u) (t : ℕ) :
    ∀ᵐ ω ∂trajMeasure M π (stationaryPolicy M μ_det h_meas h_adm) θ x₀,
      stateVar (t + 1) ω = next x₀ (μ_det (paramVar 0 ω) x₀) := by
  let μ := stationaryPolicy M μ_det h_meas h_adm
  induction t with
  | zero =>
    filter_upwards [ae_stateVar_zero M π μ θ x₀,
      ae_oneStep_stationary_dirac M π μ_det h_meas h_adm θ x₀ next hq rew hf 0]
      with ω h0 ⟨hc, _, hs⟩; rw [hs, hc, h0]
  | succ k ih =>
    filter_upwards [ih, ae_oneStep_stationary_dirac M π μ_det h_meas h_adm θ x₀ next hq
      rew hf (k + 1)] with ω hih ⟨_, _, hs⟩; rw [hs, hih, habs]

private lemma expectedFiniteReward_eq_sum_integral (π : PosteriorRule M) (μ : RandomizedPolicy M)
    (θ : TwoParam) (β : ℝ) (x₀ : 𝒳) (n : ℕ) :
    expectedFiniteReward M π μ θ β x₀ n =
      ∑ t ∈ Finset.range n, β ^ t * ∫ ω, (rewardVar t ω : ℝ) ∂trajMeasure M π μ θ x₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [expectedFiniteReward_def, Finset.sum_range_succ, ← ih, expectedFiniteReward_def]
    simp_rw [discountedFiniteSum_succ]
    have hint : Integrable (fun ω ↦ (rewardVar n ω : ℝ)) (trajMeasure M π μ θ x₀) :=
      (integrable_const M.rewardBound).mono'
        (continuous_subtype_val.measurable.comp (measurable_rewardVar n)).aestronglyMeasurable
        (ae_of_all _ fun _ ↦ M.abs_coe_le_rewardBound _)
    rw [integral_add (integrable_discountedFiniteSum M β n) (hint.const_mul (β ^ n)),
      integral_const_mul]

end DeterministicHelpers

/-! ### Part 1: Constant-reward divergent-regret three-state MDP -/

private def finitePenaltyRset : Set ℝ := {(0 : ℝ), 1}
private def fpR0 : ↥finitePenaltyRset := ⟨0, by simp [finitePenaltyRset]⟩
private def fpR1 : ↥finitePenaltyRset := ⟨1, by simp [finitePenaltyRset]⟩
private lemma fpR0_ne_fpR1 : fpR0 ≠ fpR1 := by
  intro h; have hv := congrArg Subtype.val h; norm_num [fpR0, fpR1] at hv
private def finitePenaltyNext : ThreeState → TwoParam → ThreeState
  | .x0, .paramA => .xA | .x0, .paramB => .xB | .xA, _ => .xA | .xB, _ => .xB
private def finitePenaltyRew : TwoParam → ThreeState → ↥finitePenaltyRset
  | .paramA, .xA => fpR1 | .paramB, .xB => fpR1 | _, _ => fpR0
private def finitePenaltyAdmissible : ThreeState → Set TwoParam
  | .x0 => Set.univ | .xA => {.paramA} | .xB => {.paramB}

/-- Three-state absorbing `ParametricMDP` where from `x_0`, control `paramA` absorbs at `x_A`
(reward `1` iff `θ = paramA`) and control `paramB` absorbs at `x_B`
(reward `1` iff `θ = paramB`). -/
noncomputable def finitePenaltyMDP : ParametricMDP ThreeState TwoParam TwoParam :=
  mkDetMDP finitePenaltyRset (by rintro r (rfl | rfl) <;> norm_num)
    ((Set.finite_singleton (1 : ℝ)).insert 0) (Measure.dirac fpR0 + Measure.dirac fpR1)
    finitePenaltyAdmissible (fun x ↦ by cases x <;> simp [finitePenaltyAdmissible])
    (fun _ ↦ ⟨.x0, trivial⟩) (fun γ x _ ↦ finitePenaltyRew γ x)
    (fun γ x _ ↦ by
      cases γ <;> cases x <;> simp [finitePenaltyRew, fpR0_ne_fpR1, fpR0_ne_fpR1.symm])
    finitePenaltyNext

private noncomputable def fpMDPRew (γ : TwoParam) (x : ThreeState) : ↥finitePenaltyMDP.Rset :=
  ⟨(finitePenaltyRew γ x : ℝ), (finitePenaltyRew γ x).2⟩
private lemma finitePenaltyMDP_kernels (γ : TwoParam) (x : ThreeState) (u : TwoParam) :
    finitePenaltyMDP.rewardKernel γ (x, u) = Measure.dirac (fpMDPRew γ x) ∧
      finitePenaltyMDP.transitionKernel γ (x, u) = Measure.dirac (finitePenaltyNext x u) ∧
      finitePenaltyMDP.expectedReward γ x u = (finitePenaltyRew γ x : ℝ) := mkDetMDP_kernels γ x u

/-- Optimal discounted value function for `finitePenaltyMDP`. -/
noncomputable def finitePenaltyValue (β : ℝ) : TwoParam → ThreeState → ℝ
  | _, .x0 => β / (1 - β) | .paramA, .xA => 1 / (1 - β)
  | .paramB, .xB => 1 / (1 - β) | _, _ => 0
/-- Definitional formula for `finitePenaltyValue`. -/
theorem finitePenaltyValue_def (β : ℝ) (θ : TwoParam) (x : ThreeState) :
    finitePenaltyValue β θ x = match θ, x with
      | _, .x0 => β / (1 - β) | .paramA, .xA => 1 / (1 - β)
      | .paramB, .xB => 1 / (1 - β) | _, _ => 0 := by rfl
/-- Evaluation of `finitePenaltyValue` at the initial state `x_0`. -/
@[simp] theorem finitePenaltyValue_x0 (β : ℝ) (θ : TwoParam) :
    finitePenaltyValue β θ .x0 = β / (1 - β) := by cases θ <;> rfl
/-- Stationary optimal policy for `finitePenaltyMDP`. -/
def finitePenaltyOptPolicy : TwoParam → ThreeState → TwoParam
  | θ, .x0 => θ | _, .xA => .paramA | _, .xB => .paramB
/-- Definitional formula for `finitePenaltyOptPolicy`. -/
theorem finitePenaltyOptPolicy_def (θ : TwoParam) (x : ThreeState) :
    finitePenaltyOptPolicy θ x = match θ, x with
      | θ, .x0 => θ | _, .xA => .paramA | _, .xB => .paramB := by rfl

/-- Bellman optimality of `(finitePenaltyValue β, finitePenaltyOptPolicy)` on `finitePenaltyMDP`
for any `0 ≤ β < 1`. -/
theorem isBellmanOptimal_finitePenaltyMDP {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    finitePenaltyMDP.IsBellmanOptimal β (finitePenaltyValue β) finitePenaltyOptPolicy :=
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  isBellmanOptimal_of_det β (1 / (1 - β)) (finitePenaltyValue β) finitePenaltyOptPolicy
    (fun γ x ↦ by
      cases γ <;> cases x <;> dsimp only [finitePenaltyValue] <;>
        rw [abs_of_nonneg (by positivity)]
      all_goals first | exact div_le_div_of_nonneg_right hβ1.le h1β.le | positivity)
    (fun γ x ↦ by cases x <;> simp [finitePenaltyAdmissible, finitePenaltyOptPolicy])
    (fun γ x u hu ↦ by
      cases γ <;> cases x <;> cases u <;> simp [finitePenaltyAdmissible] at hu <;>
        dsimp only [finitePenaltyRew, fpR0, fpR1, finitePenaltyNext, finitePenaltyValue]
      all_goals (rw [← sub_nonneg]; field_simp [h1β.ne']; nlinarith))
    (fun γ x ↦ by
      cases γ <;> cases x <;> dsimp only [finitePenaltyRew, fpR0, fpR1, finitePenaltyNext,
        finitePenaltyValue, finitePenaltyOptPolicy] <;> field_simp [h1β.ne'] <;> ring)

private lemma integral_rewardVar_stationary_fp {π : PosteriorRule finitePenaltyMDP}
    {μ_det : TwoParam → ThreeState → TwoParam} (h_meas : ∀ γ, Measurable (μ_det γ))
    (h_adm : ∀ γ x, μ_det γ x ∈ finitePenaltyMDP.admissible x) (θ : TwoParam) :
    let Q := trajMeasure finitePenaltyMDP π (stationaryPolicy finitePenaltyMDP μ_det h_meas h_adm)
      θ .x0
    (∫ ω, (rewardVar 0 ω : ℝ) ∂Q = 0) ∧ ∀ t : ℕ, ∫ ω, (rewardVar (t + 1) ω : ℝ) ∂Q =
      Q.real {ω | μ_det (paramVar 0 ω) .x0 = θ} := by
  intro Q; let μ := stationaryPolicy finitePenaltyMDP μ_det h_meas h_adm
  let rew : ThreeState → TwoParam → ↥finitePenaltyMDP.Rset := fun x _ ↦ fpMDPRew θ x
  have hq := fun x u ↦ (finitePenaltyMDP_kernels θ x u).2.1
  have hf := fun x u ↦ (finitePenaltyMDP_kernels θ x u).1
  refine ⟨?_, fun t ↦ ?_⟩
  · have hae : ∀ᵐ ω ∂Q, (rewardVar 0 ω : ℝ) = 0 := by
      filter_upwards [ae_stateVar_zero finitePenaltyMDP π μ θ .x0,
        ae_oneStep_stationary_dirac finitePenaltyMDP π μ_det h_meas h_adm θ .x0 finitePenaltyNext
          hq rew hf 0] with ω hx ⟨_, hr, _⟩; rw [hr, hx]; cases θ <;> rfl
    rw [integral_congr_ae hae, integral_zero]
  · have hA : MeasurableSet ({ω : SampleSpace ThreeState TwoParam TwoParam finitePenaltyMDP.Rset |
        μ_det (paramVar 0 ω) .x0 = θ}) := measurableSet_eq_fun
      ((Measurable.of_discrete (f := fun γ ↦ μ_det γ .x0)).comp (measurable_paramVar 0))
      measurable_const
    have hae : (fun ω ↦ (rewardVar (t + 1) ω : ℝ)) =ᵐ[Q]
        ({ω | μ_det (paramVar 0 ω) .x0 = θ} : Set _).indicator 1 := by
      filter_upwards [ae_absorbing_stateVar finitePenaltyMDP π h_meas h_adm θ .x0 finitePenaltyNext
        hq rew hf (fun u _ ↦ by cases u <;> rfl) t,
        ae_oneStep_stationary_dirac finitePenaltyMDP π μ_det h_meas h_adm θ .x0 finitePenaltyNext
          hq rew hf (t + 1)] with ω hs ⟨_, hr, _⟩
      rw [hr, hs]; by_cases hm : μ_det (paramVar 0 ω) .x0 = θ
      · rw [Set.indicator_of_mem hm, Pi.one_apply]
        cases θ <;> cases h : μ_det (paramVar 0 ω) .x0 <;>
          simp_all [rew, fpMDPRew, finitePenaltyRew, fpR1, finitePenaltyNext]
      · rw [Set.indicator_of_notMem hm]
        cases θ <;> cases h : μ_det (paramVar 0 ω) .x0 <;>
          simp_all [rew, fpMDPRew, finitePenaltyRew, fpR0, finitePenaltyNext]
    rw [integral_congr_ae hae, integral_indicator_one hA]

private lemma expectedFiniteReward_stationary_fp {π : PosteriorRule finitePenaltyMDP}
    {μ_det : TwoParam → ThreeState → TwoParam} (h_meas : ∀ γ, Measurable (μ_det γ))
    (h_adm : ∀ γ x, μ_det γ x ∈ finitePenaltyMDP.admissible x) (θ : TwoParam) (β : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    let μ := stationaryPolicy finitePenaltyMDP μ_det h_meas h_adm
    expectedFiniteReward finitePenaltyMDP π μ θ β .x0 n =
      (trajMeasure finitePenaltyMDP π μ θ .x0).real {ω | μ_det (paramVar 0 ω) .x0 = θ} *
        (β * ∑ k ∈ Finset.range (n - 1), β ^ k) := by
  intro μ; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have hi := integral_rewardVar_stationary_fp (π := π) h_meas h_adm θ
  rw [expectedFiniteReward_eq_sum_integral, Finset.sum_range_succ', hi.1, mul_zero, add_zero,
    Nat.succ_sub_one, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hi.2 k, pow_succ']; ring

private lemma expectedFiniteReward_diff_finitePenaltyMDP (π₀ : Kernel ThreeState TwoParam)
    [IsMarkovKernel π₀] (θ : TwoParam) {β₀ : ℝ} (hβ₀0 : 0 ≤ β₀) (hβ₀1 : β₀ < 1)
    (β : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    let hopt := isBellmanOptimal_finitePenaltyMDP hβ₀0 hβ₀1
    let μ_θ := stationaryPolicy finitePenaltyMDP (fun _ x ↦ finitePenaltyOptPolicy θ x)
      (fun _ ↦ hopt.μ_measurable θ) (fun _ x ↦ hopt.μ_admissible θ x)
    expectedFiniteReward finitePenaltyMDP (bayesPosterior finitePenaltyMDP π₀) μ_θ θ β .x0 n -
      expectedFiniteReward finitePenaltyMDP (bayesPosterior finitePenaltyMDP π₀)
        (thompsonPolicy finitePenaltyMDP hopt) θ β .x0 n =
      (1 - (π₀ .x0).real {θ}) * (β * ∑ k ∈ Finset.range (n - 1), β ^ k) := by
  intro hopt μ_θ; let π := bayesPosterior finitePenaltyMDP π₀
  have h1 := expectedFiniteReward_stationary_fp (π := π) (fun _ ↦ hopt.μ_measurable θ)
    (fun _ x ↦ hopt.μ_admissible θ x) θ β hn
  have h2 := expectedFiniteReward_stationary_fp (π := π)
    hopt.μ_measurable hopt.μ_admissible θ β hn
  rw [← thompsonPolicy_def finitePenaltyMDP hopt] at h2
  have hp1 : (trajMeasure finitePenaltyMDP π μ_θ θ .x0).real
      {ω | finitePenaltyOptPolicy θ .x0 = θ} = 1 := by
    simp only [finitePenaltyOptPolicy, Set.ofPred_true, probReal_univ]
  have hp2 := prob_paramVar_zero_eq_prior finitePenaltyMDP π₀
    (thompsonPolicy finitePenaltyMDP hopt) θ .x0 θ
  change (trajMeasure finitePenaltyMDP π (thompsonPolicy finitePenaltyMDP hopt) θ .x0).real
    {ω | finitePenaltyOptPolicy (paramVar 0 ω) .x0 = θ} = _ at hp2
  rw [h1, h2, hp1, hp2]; ring

/-- Exact period-`0` Thompson sampling value on `finitePenaltyMDP`:
`V_{x_0}^{τ,θ}(0) = π₀(θ | x_0) * (β / (1 - β))`. -/
theorem discountedValue0_finitePenaltyMDP (π₀ : Kernel ThreeState TwoParam) [IsMarkovKernel π₀]
    (θ : TwoParam) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    discountedValue0 finitePenaltyMDP (bayesPosterior finitePenaltyMDP π₀)
      (thompsonPolicy finitePenaltyMDP (isBellmanOptimal_finitePenaltyMDP hβ0 hβ1)) θ β .x0 =
      (π₀ .x0).real {θ} * (β / (1 - β)) := by
  let hopt := isBellmanOptimal_finitePenaltyMDP hβ0 hβ1
  let π := bayesPosterior finitePenaltyMDP π₀; let τ := thompsonPolicy finitePenaltyMDP hopt
  have hτ : τ = stationaryPolicy finitePenaltyMDP finitePenaltyOptPolicy hopt.μ_measurable
      hopt.μ_admissible := thompsonPolicy_def _ _
  have hi := integral_rewardVar_stationary_fp (π := π) hopt.μ_measurable hopt.μ_admissible θ
  have hp := prob_paramVar_zero_eq_prior finitePenaltyMDP π₀ τ θ .x0 θ
  change (trajMeasure finitePenaltyMDP π τ θ .x0).real
    {ω | finitePenaltyOptPolicy (paramVar 0 ω) .x0 = θ} = _ at hp
  rw [← discountedValueFrom_zero, discountedValueFrom_eq_tsum_integral finitePenaltyMDP π τ θ
    hβ0 hβ1 .x0 0]
  have hsum : Summable (fun k : ℕ ↦ β ^ k *
      ∫ ω, (rewardVar (k + 0) ω : ℝ) ∂trajMeasure finitePenaltyMDP π τ θ .x0) :=
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_right ((π₀ .x0).real {θ})).congr_atTop <| by
      filter_upwards [eventually_ge_atTop 1] with k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
      have hm := hi.2 m; rw [← hτ] at hm; simp only [Nat.add_zero, hm, hp]
  rw [hsum.tsum_eq_zero_add]
  have h0 := hi.1; rw [← hτ] at h0; simp only [pow_zero, one_mul, h0, zero_add]
  have htail : (fun k : ℕ ↦ β ^ (k + 1) *
      ∫ ω, (rewardVar (k + 1 + 0) ω : ℝ) ∂trajMeasure finitePenaltyMDP π τ θ .x0) =
      fun k : ℕ ↦ ((π₀ .x0).real {θ} * β) * β ^ k := by
    ext k; have hk := hi.2 k; rw [← hτ] at hk; simp only [Nat.add_zero, hk, hp, pow_succ']; ring
  rw [htail, tsum_mul_left, tsum_geometric_of_lt_one hβ0 hβ1]; ring

/-- Exact closed-form standard expected infinite-horizon regret in period-`n` dollars on
`finitePenaltyMDP` (`0 < β < 1`). -/
theorem expectedRegretN_finitePenaltyMDP (π₀ : Kernel ThreeState TwoParam) [IsMarkovKernel π₀]
    (θ : TwoParam) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) :
    expectedRegretN finitePenaltyMDP (bayesPosterior finitePenaltyMDP π₀)
      (thompsonPolicy finitePenaltyMDP (isBellmanOptimal_finitePenaltyMDP hβ0.le hβ1))
      θ β (finitePenaltyValue β) .x0 n = (1 - (π₀ .x0).real {θ}) * (β / (1 - β)) * (β ^ n)⁻¹ := by
  rw [expectedRegretN_def, expectedRegret0_def,
    discountedValue0_finitePenaltyMDP π₀ θ hβ0.le hβ1, finitePenaltyValue_x0]; ring

/-- Whenever the prior is non-degenerate on `θ` (`(π₀ x_0).real {θ} < 1`), the standard
infinite-horizon regret in period-`n` dollars diverges to `+∞` on `finitePenaltyMDP`. -/
theorem tendsto_expectedRegretN_finitePenaltyMDP_atTop (π₀ : Kernel ThreeState TwoParam)
    [IsMarkovKernel π₀] (θ : TwoParam) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hπ : (π₀ .x0).real {θ} < 1) :
    Tendsto (expectedRegretN finitePenaltyMDP (bayesPosterior finitePenaltyMDP π₀)
      (thompsonPolicy finitePenaltyMDP (isBellmanOptimal_finitePenaltyMDP hβ0.le hβ1))
      θ β (finitePenaltyValue β) .x0) atTop atTop := by
  rw [funext fun n ↦ expectedRegretN_finitePenaltyMDP π₀ θ hβ0 hβ1 n]
  exact (Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1,
      Eventually.of_forall fun n ↦ pow_pos hβ0 n⟩)).const_mul_atTop
    (mul_pos (sub_pos.mpr hπ) (div_pos hβ0 (sub_pos.mpr hβ1)))

/-- Exact closed-form expected finite-horizon regret in period-`n` dollars on `finitePenaltyMDP`
(`0 < β < 1`, `1 ≤ n`). -/
theorem expectedFiniteRegretN_finitePenaltyMDP (π₀ : Kernel ThreeState TwoParam)
    [IsMarkovKernel π₀] (θ : TwoParam) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    expectedFiniteRegretN finitePenaltyMDP (bayesPosterior finitePenaltyMDP π₀)
      (thompsonPolicy finitePenaltyMDP (isBellmanOptimal_finitePenaltyMDP hβ0.le hβ1))
      (isBellmanOptimal_finitePenaltyMDP hβ0.le hβ1) θ .x0 n =
      ((β ^ (n - 1))⁻¹ - 1) / (1 - β) * (1 - (π₀ .x0).real {θ}) := by
  rw [expectedFiniteRegretN_def, expectedFiniteRegret0_def,
    expectedFiniteReward_diff_finitePenaltyMDP π₀ θ hβ0.le hβ1 β hn, geom_sum_eq hβ1.ne]
  have hn1 : β ^ n = β * β ^ (n - 1) := by conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ']
  rw [hn1]; field_simp [(sub_pos.mpr hβ1).ne', sub_ne_zero.mpr hβ1.ne,
    pow_ne_zero (n - 1) hβ0.ne', hβ0.ne']; ring

/-- Divergence of `expectedFiniteRegretN` to `+∞` on `finitePenaltyMDP` when
`(π₀ x_0).real {θ} < 1`. -/
theorem tendsto_expectedFiniteRegretN_finitePenaltyMDP_atTop (π₀ : Kernel ThreeState TwoParam)
    [IsMarkovKernel π₀] (θ : TwoParam) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hπ : (π₀ .x0).real {θ} < 1) :
    Tendsto (expectedFiniteRegretN finitePenaltyMDP (bayesPosterior finitePenaltyMDP π₀)
      (thompsonPolicy finitePenaltyMDP (isBellmanOptimal_finitePenaltyMDP hβ0.le hβ1))
      (isBellmanOptimal_finitePenaltyMDP hβ0.le hβ1) θ .x0) atTop atTop := by
  rw [tendsto_congr' (eventually_atTop.mpr
    ⟨1, fun _ hn ↦ expectedFiniteRegretN_finitePenaltyMDP π₀ θ hβ0 hβ1 hn⟩)]
  have hinv : Tendsto (fun n : ℕ ↦ (β ^ (n - 1))⁻¹) atTop atTop :=
    (Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1,
        Eventually.of_forall fun k ↦ pow_pos hβ0 k⟩)).comp (tendsto_sub_atTop_nat 1)
  exact ((hinv.atTop_add tendsto_const_nhds).atTop_div_const (sub_pos.mpr hβ1)).atTop_mul_const
    (sub_pos.mpr hπ)

/-- Linear growth `(n - 1) * (1 - π₀(θ | x_0))` of the undiscounted (`β = 1`) expected
finite-horizon regret on `finitePenaltyMDP` (`1 ≤ n`). -/
theorem undiscounted_finiteRegret_finitePenaltyMDP (π₀ : Kernel ThreeState TwoParam)
    [IsMarkovKernel π₀] (θ : TwoParam) {n : ℕ} (hn : 1 ≤ n) :
    let hopt := isBellmanOptimal_finitePenaltyMDP (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    let μ_θ := stationaryPolicy finitePenaltyMDP (fun _ x ↦ finitePenaltyOptPolicy θ x)
      (fun _ ↦ hopt.μ_measurable θ) (fun _ x ↦ hopt.μ_admissible θ x)
    expectedFiniteReward finitePenaltyMDP (bayesPosterior finitePenaltyMDP π₀) μ_θ θ 1 .x0 n -
      expectedFiniteReward finitePenaltyMDP (bayesPosterior finitePenaltyMDP π₀)
        (thompsonPolicy finitePenaltyMDP hopt) θ 1 .x0 n =
      ((n : ℝ) - 1) * (1 - (π₀ .x0).real {θ}) := by
  intro hopt μ_θ; rw [expectedFiniteReward_diff_finitePenaltyMDP π₀ θ
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) 1 hn]
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul,
    Nat.cast_sub hn, Nat.cast_one]; ring

/-- `finitePenaltyMDP` violates `ParametricMDP.IsUniformlyIdentifiable`: the reward density
vanishes on unreachable reward values at `x_0`. -/
theorem not_isUniformlyIdentifiable_finitePenaltyMDP (θ : TwoParam) :
    ¬ finitePenaltyMDP.IsUniformlyIdentifiable θ := by
  intro h
  have hf : 0 < finitePenaltyMDP.f θ .x0 .paramA fpR1 := h.f_pos θ .x0 .paramA fpR1
  have hzero : finitePenaltyMDP.f θ .x0 .paramA fpR1 = 0 := by
    dsimp only [finitePenaltyMDP, mkDetMDP]
    rw [Set.indicator_of_notMem]
    cases θ <;> simp [finitePenaltyRew, fpR0_ne_fpR1.symm]
  linarith

/-! ### Part 1B: Time-growing super-linear undiscounted finite-horizon regret MDP -/

private def slBranch : TwoParam → ThreeState
  | .paramA => .xA | .paramB => .xB
private noncomputable def superlinearPenaltyRset (N : ℕ) : Set ℝ :=
  Nat.cast '' (Finset.range (N + 2) : Set ℕ)
private noncomputable def slR (N : ℕ) (k : Fin (N + 2)) : ↥(superlinearPenaltyRset N) :=
  ⟨(k.1 : ℝ), k.1, Finset.mem_coe.mpr (Finset.mem_range.mpr k.2), rfl⟩
private lemma slR_inj (N : ℕ) : Function.Injective (slR N) :=
  fun _ _ h ↦ Fin.ext (Nat.cast_injective (congrArg Subtype.val h))
private noncomputable def superlinearPenaltyLam (N : ℕ) :
    Measure ↥(superlinearPenaltyRset N) :=
  Measure.sum fun k : Fin (N + 2) ↦ Measure.dirac (slR N k)
private lemma superlinearPenaltyLam_singleton (N : ℕ) (k : Fin (N + 2)) :
    superlinearPenaltyLam N {slR N k} = 1 :=
  sum_dirac_singleton_eq_one (slR_inj N) k
private def superlinearPenaltyNext (N : ℕ) :
    ThreeState × Fin (N + 2) → TwoParam → ThreeState × Fin (N + 2)
  | (.x0, _), u => (slBranch u, ⟨1, by omega⟩)
  | (.xA, k), _ => (.xA, ⟨min (k.1 + 1) (N + 1), by omega⟩)
  | (.xB, k), _ => (.xB, ⟨min (k.1 + 1) (N + 1), by omega⟩)
private noncomputable def superlinearPenaltyRew (N : ℕ) :
    TwoParam → ThreeState × Fin (N + 2) → TwoParam → ↥(superlinearPenaltyRset N)
  | .paramA, (.xA, k), _ => slR N k
  | .paramB, (.xB, k), _ => slR N k
  | _, _, _ => slR N ⟨0, by omega⟩
private def superlinearPenaltyAdmissible (N : ℕ) :
    ThreeState × Fin (N + 2) → Set TwoParam
  | (.x0, _) => Set.univ | (.xA, _) => {.paramA} | (.xB, _) => {.paramB}

/-- Horizon-`N` compact-reward deterministic `ParametricMDP` on `ThreeState × Fin (N + 2)`:
starting from `(.x0, 0)`, an initial guess `u` at `t = 0` gives reward `0` and transitions to
`(x_u, 1)`; in each subsequent period `t ≥ 1`, staying in the branch matching `θ` yields reward
`min t (N + 1)` while the mismatched branch yields `0`. -/
noncomputable def superlinearPenaltyMDP (N : ℕ) :
    ParametricMDP (ThreeState × Fin (N + 2)) TwoParam TwoParam :=
  have : IsFiniteMeasure (superlinearPenaltyLam N) := isFiniteMeasure_sum_dirac (slR N)
  mkDetMDP (superlinearPenaltyRset N) (by rintro r ⟨k, _, rfl⟩; positivity)
    ((Finset.finite_toSet _).image _) (superlinearPenaltyLam N) (superlinearPenaltyAdmissible N)
    (fun x ↦ by rcases x with ⟨_ | _ | _, _⟩ <;> simp [superlinearPenaltyAdmissible])
    (fun _ ↦ ⟨(.x0, ⟨0, by omega⟩), trivial⟩) (superlinearPenaltyRew N)
    (fun γ x u ↦ by
      rcases x with ⟨_ | _ | _, k⟩ <;> cases γ <;>
        exact superlinearPenaltyLam_singleton N _)
    (superlinearPenaltyNext N)

private noncomputable def slMDPRew (N : ℕ) (γ : TwoParam) (x : ThreeState × Fin (N + 2))
    (u : TwoParam) : ↥(superlinearPenaltyMDP N).Rset :=
  ⟨(superlinearPenaltyRew N γ x u : ℝ), (superlinearPenaltyRew N γ x u).2⟩

private lemma superlinearPenaltyMDP_kernels (N : ℕ) (γ : TwoParam)
    (x : ThreeState × Fin (N + 2)) (u : TwoParam) :
    (superlinearPenaltyMDP N).rewardKernel γ (x, u) = Measure.dirac (slMDPRew N γ x u) ∧
      (superlinearPenaltyMDP N).transitionKernel γ (x, u) =
        Measure.dirac (superlinearPenaltyNext N x u) ∧
      (superlinearPenaltyMDP N).expectedReward γ x u =
        (superlinearPenaltyRew N γ x u : ℝ) := by
  have : IsFiniteMeasure (superlinearPenaltyLam N) := isFiniteMeasure_sum_dirac (slR N)
  dsimp only [superlinearPenaltyMDP]
  exact mkDetMDP_kernels (Rset := superlinearPenaltyRset N)
    (hRfin := (Finset.finite_toSet _).image _)
    (hadm_univ := fun _ ↦ ⟨(.x0, ⟨0, by omega⟩), trivial⟩)
    (hlam := fun γ x _ ↦ by
      rcases x with ⟨_ | _ | _, k⟩ <;> cases γ <;> exact superlinearPenaltyLam_singleton N _)
    γ x u

private noncomputable def slTailVal (N : ℕ) (β : ℝ) (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (N + 1 - k), β ^ j * ((k + j : ℕ) : ℝ)) +
    β ^ (N + 1 - k) * (((N + 1 : ℕ) : ℝ) / (1 - β))

private lemma slTailVal_nonneg {N : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (k : ℕ) :
    0 ≤ slTailVal N β k := by
  dsimp only [slTailVal]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (mul_nonneg (pow_nonneg hβ0 _) (div_nonneg (by positivity) (sub_pos.mpr hβ1).le))

private lemma slTailVal_le {N : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {k : ℕ}
    (hk : k ≤ N + 1) : slTailVal N β k ≤ ((N + 1 : ℕ) : ℝ) / (1 - β) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  dsimp only [slTailVal]
  have hsum_le : ∑ j ∈ Finset.range (N + 1 - k), β ^ j * ((k + j : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.range (N + 1 - k), β ^ j * ((N + 1 : ℕ) : ℝ) := by
    refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ0 j)
    have hjn := Finset.mem_range.mp hj
    exact Nat.cast_le.mpr (by omega)
  refine (add_le_add hsum_le le_rfl).trans_eq ?_
  rw [← Finset.sum_mul, geom_sum_eq hβ1.ne]
  field_simp [h1β.ne', sub_ne_zero.mpr hβ1.ne]
  ring

private lemma slTailVal_bellman {N : ℕ} {β : ℝ} (hβ1 : β < 1) {k : ℕ} (hk : k ≤ N + 1) :
    (k : ℝ) + β * slTailVal N β (min (k + 1) (N + 1)) = slTailVal N β k := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  by_cases htop : k = N + 1
  · subst htop; simp [slTailVal]; field_simp [h1β.ne']; ring
  · have hk_lt : k < N + 1 := lt_of_le_of_ne hk htop
    have hm : N + 1 - k = (N + 1 - (k + 1)) + 1 := by omega
    rw [min_eq_left hk_lt]
    dsimp only [slTailVal]
    rw [hm, Finset.sum_range_succ', pow_zero, one_mul, Nat.add_zero, mul_add, Finset.mul_sum]
    have hcong : ∑ j ∈ Finset.range (N + 1 - (k + 1)), β * (β ^ j * ((k + 1 + j : ℕ) : ℝ)) =
        ∑ j ∈ Finset.range (N + 1 - (k + 1)), β ^ (j + 1) * ((k + (j + 1) : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [show k + 1 + j = k + (j + 1) by omega, pow_succ']; ring
    rw [hcong, show β ^ (N + 1 - (k + 1) + 1) = β * β ^ (N + 1 - (k + 1)) from pow_succ' _ _]
    simp only [add_zero]; ring

/-- Optimal discounted value function for `superlinearPenaltyMDP N`. -/
noncomputable def superlinearPenaltyValue (N : ℕ) (β : ℝ) :
    TwoParam → ThreeState × Fin (N + 2) → ℝ
  | _, (.x0, _) => β * slTailVal N β 1
  | .paramA, (.xA, k) => slTailVal N β k.1
  | .paramB, (.xB, k) => slTailVal N β k.1
  | _, _ => 0

/-- Stationary optimal policy for `superlinearPenaltyMDP N`. -/
def superlinearPenaltyOptPolicy (N : ℕ) : TwoParam → ThreeState × Fin (N + 2) → TwoParam
  | θ, (.x0, _) => θ | _, (.xA, _) => .paramA | _, (.xB, _) => .paramB

/-- Bellman optimality of `(superlinearPenaltyValue N β, superlinearPenaltyOptPolicy N)` on
`superlinearPenaltyMDP N` for any `0 ≤ β < 1`. -/
theorem isBellmanOptimal_superlinearPenaltyMDP {N : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (superlinearPenaltyMDP N).IsBellmanOptimal β (superlinearPenaltyValue N β)
      (superlinearPenaltyOptPolicy N) := by
  have : IsFiniteMeasure (superlinearPenaltyLam N) := isFiniteMeasure_sum_dirac (slR N)
  dsimp only [superlinearPenaltyMDP]
  refine isBellmanOptimal_of_det (Rset := superlinearPenaltyRset N)
    (hRfin := (Finset.finite_toSet _).image _)
    (hadm_univ := fun _ ↦ ⟨(.x0, ⟨0, by omega⟩), trivial⟩)
    (hlam := fun γ x _ ↦ by
      rcases x with ⟨_ | _ | _, k⟩ <;> cases γ <;> exact superlinearPenaltyLam_singleton N _)
    β (((N + 1 : ℕ) : ℝ) / (1 - β))
    (superlinearPenaltyValue N β) (superlinearPenaltyOptPolicy N)
    (fun γ x ↦ by
      rcases x with ⟨_ | _ | _, k⟩ <;> cases γ <;> dsimp only [superlinearPenaltyValue]
      · rw [abs_of_nonneg (mul_nonneg hβ0 (slTailVal_nonneg hβ0 hβ1 1))]
        exact (mul_le_of_le_one_left (slTailVal_nonneg hβ0 hβ1 1) hβ1.le).trans
          (slTailVal_le hβ0 hβ1 (by omega))
      · rw [abs_of_nonneg (mul_nonneg hβ0 (slTailVal_nonneg hβ0 hβ1 1))]
        exact (mul_le_of_le_one_left (slTailVal_nonneg hβ0 hβ1 1) hβ1.le).trans
          (slTailVal_le hβ0 hβ1 (by omega))
      · rw [abs_of_nonneg (slTailVal_nonneg hβ0 hβ1 k.1)]
        exact slTailVal_le hβ0 hβ1 (Nat.lt_succ_iff.mp k.2)
      · rw [abs_zero]; positivity
      · rw [abs_zero]; positivity
      · rw [abs_of_nonneg (slTailVal_nonneg hβ0 hβ1 k.1)]
        exact slTailVal_le hβ0 hβ1 (Nat.lt_succ_iff.mp k.2))
    (fun γ x ↦ by
      rcases x with ⟨_ | _ | _, k⟩ <;>
        simp [superlinearPenaltyAdmissible, superlinearPenaltyOptPolicy])
    (fun γ x u hu ↦ by
      rcases x with ⟨_ | _ | _, k⟩ <;> cases γ <;> cases u <;>
        simp [superlinearPenaltyAdmissible] at hu <;>
        dsimp only [superlinearPenaltyRew, slR, superlinearPenaltyNext, slBranch,
          superlinearPenaltyValue]
      all_goals ((try rw [Nat.cast_zero]); (try rw [zero_add]); (try rw [mul_zero]))
      all_goals first
        | exact mul_nonneg hβ0 (slTailVal_nonneg hβ0 hβ1 1)
        | exact (slTailVal_bellman hβ1 (Nat.lt_succ_iff.mp k.2)).le)
    (fun γ x ↦ by
      rcases x with ⟨_ | _ | _, k⟩ <;> cases γ <;>
        dsimp only [superlinearPenaltyRew, slR, superlinearPenaltyNext, slBranch,
          superlinearPenaltyValue, superlinearPenaltyOptPolicy]
      all_goals ((try rw [Nat.cast_zero]); (try rw [zero_add]); (try rw [mul_zero]))
      all_goals exact slTailVal_bellman hβ1 (Nat.lt_succ_iff.mp k.2))

private lemma ae_stateVar_superlinearPenaltyMDP (N : ℕ)
    {π : PosteriorRule (superlinearPenaltyMDP N)}
    {μ_det : TwoParam → ThreeState × Fin (N + 2) → TwoParam}
    (h_meas : ∀ γ, Measurable (μ_det γ))
    (h_adm : ∀ γ x, μ_det γ x ∈ (superlinearPenaltyMDP N).admissible x) (θ : TwoParam) (t : ℕ) :
    let x₀ : ThreeState × Fin (N + 2) := (.x0, ⟨0, by omega⟩)
    ∀ᵐ ω ∂trajMeasure (superlinearPenaltyMDP N) π
        (stationaryPolicy (superlinearPenaltyMDP N) μ_det h_meas h_adm) θ x₀,
      stateVar (t + 1) ω =
        (slBranch (μ_det (paramVar 0 ω) x₀), ⟨min (t + 1) (N + 1), by omega⟩) := by
  intro x₀
  let μ := stationaryPolicy (superlinearPenaltyMDP N) μ_det h_meas h_adm
  have hq := fun x u ↦ (superlinearPenaltyMDP_kernels N θ x u).2.1
  have hf := fun x u ↦ (superlinearPenaltyMDP_kernels N θ x u).1
  induction t with
  | zero =>
    filter_upwards [ae_stateVar_zero (superlinearPenaltyMDP N) π μ θ x₀,
      ae_oneStep_stationary_dirac (superlinearPenaltyMDP N) π μ_det h_meas h_adm θ x₀
        (superlinearPenaltyNext N) hq (slMDPRew N θ) hf 0] with ω h0 ⟨hc, _, hs⟩
    rw [hs, hc, h0]; simp [x₀, superlinearPenaltyNext]
  | succ k ih =>
    filter_upwards [ih, ae_oneStep_stationary_dirac (superlinearPenaltyMDP N) π μ_det h_meas
      h_adm θ x₀ (superlinearPenaltyNext N) hq (slMDPRew N θ) hf (k + 1)] with ω hih ⟨_, _, hs⟩
    rw [hs, hih]
    cases μ_det (paramVar 0 ω) x₀ <;>
      simp [slBranch, superlinearPenaltyNext] <;> omega

private lemma integral_rewardVar_stationary_sl (N : ℕ)
    {π : PosteriorRule (superlinearPenaltyMDP N)}
    {μ_det : TwoParam → ThreeState × Fin (N + 2) → TwoParam}
    (h_meas : ∀ γ, Measurable (μ_det γ))
    (h_adm : ∀ γ x, μ_det γ x ∈ (superlinearPenaltyMDP N).admissible x) (θ : TwoParam) :
    let x₀ : ThreeState × Fin (N + 2) := (.x0, ⟨0, by omega⟩)
    let Q := trajMeasure (superlinearPenaltyMDP N) π
      (stationaryPolicy (superlinearPenaltyMDP N) μ_det h_meas h_adm) θ x₀
    (∫ ω, (rewardVar 0 ω : ℝ) ∂Q = 0) ∧ ∀ t : ℕ, ∫ ω, (rewardVar (t + 1) ω : ℝ) ∂Q =
      Q.real {ω | μ_det (paramVar 0 ω) x₀ = θ} * ((min (t + 1) (N + 1) : ℕ) : ℝ) := by
  intro x₀ Q
  let μ := stationaryPolicy (superlinearPenaltyMDP N) μ_det h_meas h_adm
  have hq := fun x u ↦ (superlinearPenaltyMDP_kernels N θ x u).2.1
  have hf := fun x u ↦ (superlinearPenaltyMDP_kernels N θ x u).1
  refine ⟨?_, fun t ↦ ?_⟩
  · have hae : ∀ᵐ ω ∂Q, (rewardVar 0 ω : ℝ) = 0 := by
      filter_upwards [ae_stateVar_zero (superlinearPenaltyMDP N) π μ θ x₀,
        ae_oneStep_stationary_dirac (superlinearPenaltyMDP N) π μ_det h_meas h_adm θ x₀
          (superlinearPenaltyNext N) hq (slMDPRew N θ) hf 0] with ω hx ⟨_, hr, _⟩
      rw [hr, hx]; cases θ <;> simp [x₀, slMDPRew, superlinearPenaltyRew, slR]
    rw [integral_congr_ae hae, integral_zero]
  · let A : Set (SampleSpace (ThreeState × Fin (N + 2)) TwoParam TwoParam
        (superlinearPenaltyMDP N).Rset) := {ω | μ_det (paramVar 0 ω) x₀ = θ}
    have hA : MeasurableSet A := measurableSet_eq_fun
      ((Measurable.of_discrete (f := fun γ ↦ μ_det γ x₀)).comp (measurable_paramVar 0))
      measurable_const
    have hae : (fun ω ↦ (rewardVar (t + 1) ω : ℝ)) =ᵐ[Q]
        fun ω ↦ ((min (t + 1) (N + 1) : ℕ) : ℝ) * A.indicator (fun _ ↦ (1 : ℝ)) ω := by
      filter_upwards [ae_stateVar_superlinearPenaltyMDP N h_meas h_adm θ t,
        ae_oneStep_stationary_dirac (superlinearPenaltyMDP N) π μ_det h_meas h_adm θ x₀
          (superlinearPenaltyNext N) hq (slMDPRew N θ) hf (t + 1)] with ω hs ⟨_, hr, _⟩
      rw [hr, hs]
      by_cases hm : μ_det (paramVar 0 ω) x₀ = θ
      · rw [Set.indicator_of_mem hm, mul_one]
        cases θ <;> cases h : μ_det (paramVar 0 ω) x₀ <;>
          simp_all [slBranch, slMDPRew, superlinearPenaltyRew, slR]
      · rw [Set.indicator_of_notMem hm, mul_zero]
        cases θ <;> cases h : μ_det (paramVar 0 ω) x₀ <;>
          simp_all [slBranch, slMDPRew, superlinearPenaltyRew, slR]
    rw [integral_congr_ae hae, integral_const_mul,
      show (fun _ : SampleSpace (ThreeState × Fin (N + 2)) TwoParam TwoParam
        (superlinearPenaltyMDP N).Rset ↦ (1 : ℝ)) = 1 from rfl,
      integral_indicator_one hA]; ring

private lemma expectedFiniteReward_stationary_sl (N : ℕ)
    {π : PosteriorRule (superlinearPenaltyMDP N)}
    {μ_det : TwoParam → ThreeState × Fin (N + 2) → TwoParam}
    (h_meas : ∀ γ, Measurable (μ_det γ))
    (h_adm : ∀ γ x, μ_det γ x ∈ (superlinearPenaltyMDP N).admissible x) (θ : TwoParam)
    {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ N + 2) :
    let x₀ : ThreeState × Fin (N + 2) := (.x0, ⟨0, by omega⟩)
    let μ := stationaryPolicy (superlinearPenaltyMDP N) μ_det h_meas h_adm
    expectedFiniteReward (superlinearPenaltyMDP N) π μ θ 1 x₀ n =
      (trajMeasure (superlinearPenaltyMDP N) π μ θ x₀).real {ω | μ_det (paramVar 0 ω) x₀ = θ} *
        ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
  intro x₀ μ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn1)
  have hi := integral_rewardVar_stationary_sl N (π := π) h_meas h_adm θ
  rw [expectedFiniteReward_eq_sum_integral, Finset.sum_range_succ', hi.1, pow_zero, one_mul,
    add_zero]
  have hterm : ∑ k ∈ Finset.range m, (1 : ℝ) ^ (k + 1) *
      ∫ ω, (rewardVar (k + 1) ω : ℝ) ∂trajMeasure (superlinearPenaltyMDP N) π μ θ x₀ =
      (trajMeasure (superlinearPenaltyMDP N) π μ θ x₀).real {ω | μ_det (paramVar 0 ω) x₀ = θ} *
        ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt := Finset.mem_range.mp hk
    rw [one_pow, one_mul, hi.2 k, min_eq_left (by omega : k + 1 ≤ N + 1)]
  have hsum_id : ∀ r : ℕ, ∑ k ∈ Finset.range r, ((k + 1 : ℕ) : ℝ) =
      ((r + 1 : ℕ) : ℝ) * (r : ℝ) / 2 := by
    intro r; induction r with
    | zero => simp
    | succ r ihr => rw [Finset.sum_range_succ, ihr]; push_cast; ring
  rw [hterm, hsum_id m]
  push_cast; ring

/-- Exact quadratic undiscounted (`β = 1`) expected finite-horizon regret
`(n * (n - 1) / 2) * (1 - π₀(θ | (x₀, 0)))` for `1 ≤ n ≤ N + 2` in `superlinearPenaltyMDP N`. -/
theorem undiscounted_finiteRegret_superlinearPenaltyMDP (N : ℕ)
    (π₀ : Kernel (ThreeState × Fin (N + 2)) TwoParam) [IsMarkovKernel π₀]
    (θ : TwoParam) {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ N + 2) :
    let hopt := isBellmanOptimal_superlinearPenaltyMDP (N := N)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    let μ_θ := stationaryPolicy (superlinearPenaltyMDP N)
      (fun _ x ↦ superlinearPenaltyOptPolicy N θ x)
      (fun _ ↦ hopt.μ_measurable θ) (fun _ x ↦ hopt.μ_admissible θ x)
    expectedFiniteReward (superlinearPenaltyMDP N)
        (bayesPosterior (superlinearPenaltyMDP N) π₀) μ_θ θ 1 (.x0, ⟨0, by omega⟩) n -
      expectedFiniteReward (superlinearPenaltyMDP N)
        (bayesPosterior (superlinearPenaltyMDP N) π₀)
        (thompsonPolicy (superlinearPenaltyMDP N) hopt) θ 1 (.x0, ⟨0, by omega⟩) n =
      ((n : ℝ) * ((n : ℝ) - 1) / 2) * (1 - (π₀ (.x0, ⟨0, by omega⟩)).real {θ}) := by
  intro hopt μ_θ
  let π := bayesPosterior (superlinearPenaltyMDP N) π₀
  let x₀ : ThreeState × Fin (N + 2) := (.x0, ⟨0, by omega⟩)
  have h1 := expectedFiniteReward_stationary_sl N (π := π) (fun _ ↦ hopt.μ_measurable θ)
    (fun _ x ↦ hopt.μ_admissible θ x) θ hn1 hn2
  have h2 := expectedFiniteReward_stationary_sl N (π := π)
    hopt.μ_measurable hopt.μ_admissible θ hn1 hn2
  rw [← thompsonPolicy_def (superlinearPenaltyMDP N) hopt] at h2
  have hp1 : (trajMeasure (superlinearPenaltyMDP N) π μ_θ θ x₀).real
      {ω | superlinearPenaltyOptPolicy N θ x₀ = θ} = 1 := by
    simp only [x₀, superlinearPenaltyOptPolicy, Set.ofPred_true, probReal_univ]
  have hp2 := prob_paramVar_zero_eq_prior (superlinearPenaltyMDP N) π₀
    (thompsonPolicy (superlinearPenaltyMDP N) hopt) θ x₀ θ
  change (trajMeasure (superlinearPenaltyMDP N) π
    (thompsonPolicy (superlinearPenaltyMDP N) hopt) θ x₀).real
    {ω | superlinearPenaltyOptPolicy N (paramVar 0 ω) x₀ = θ} = _ at hp2
  rw [h1, h2, hp1, hp2]; ring

/-- Whenever `π_init.real {θ} < 1`, the undiscounted `n`-period finite regret divided by `n`
diverges to `+∞` as `n → ∞`, proving super-linear expected regret growth. -/
theorem tendsto_undiscounted_finiteRegret_superlinearPenaltyMDP_div_atTop
    (π_init : Measure TwoParam) [IsProbabilityMeasure π_init] (θ : TwoParam)
    (hπ : π_init.real {θ} < 1) :
    Tendsto (fun n : ℕ ↦
      let M := superlinearPenaltyMDP n
      let hopt := isBellmanOptimal_superlinearPenaltyMDP (N := n)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      let π₀ : Kernel (ThreeState × Fin (n + 2)) TwoParam := Kernel.const _ π_init
      let μ_θ := stationaryPolicy M (fun _ x ↦ superlinearPenaltyOptPolicy n θ x)
        (fun _ ↦ hopt.μ_measurable θ) (fun _ x ↦ hopt.μ_admissible θ x)
      (expectedFiniteReward M (bayesPosterior M π₀) μ_θ θ 1 (.x0, ⟨0, by omega⟩) n -
        expectedFiniteReward M (bayesPosterior M π₀) (thompsonPolicy M hopt) θ 1
          (.x0, ⟨0, by omega⟩) n) / (n : ℝ)) atTop atTop := by
  have heq : ∀ᶠ n : ℕ in atTop,
      (let M := superlinearPenaltyMDP n
      let hopt := isBellmanOptimal_superlinearPenaltyMDP (N := n)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      let π₀ : Kernel (ThreeState × Fin (n + 2)) TwoParam := Kernel.const _ π_init
      let μ_θ := stationaryPolicy M (fun _ x ↦ superlinearPenaltyOptPolicy n θ x)
        (fun _ ↦ hopt.μ_measurable θ) (fun _ x ↦ hopt.μ_admissible θ x)
      (expectedFiniteReward M (bayesPosterior M π₀) μ_θ θ 1 (.x0, ⟨0, by omega⟩) n -
        expectedFiniteReward M (bayesPosterior M π₀) (thompsonPolicy M hopt) θ 1
          (.x0, ⟨0, by omega⟩) n) / (n : ℝ)) =
      (((n : ℝ) - 1) / 2) * (1 - π_init.real {θ}) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hreg := undiscounted_finiteRegret_superlinearPenaltyMDP n
      (Kernel.const _ π_init) θ hn (by omega : n ≤ n + 2)
    simp only [Kernel.const_apply] at hreg
    dsimp only; rw [hreg]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  rw [tendsto_congr' heq]
  exact (((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const
    zero_lt_two).atTop_mul_const (sub_pos.mpr hπ))

/-! ### Part 2: Four-control absorbing MDP with positive state regret and zero residual regret -/

private noncomputable def statePenaltyRset : Set ℝ := {(0 : ℝ), 1 / 10, 1 / 2, 1}
private noncomputable def spR0 : ↥statePenaltyRset := ⟨0, by simp [statePenaltyRset]⟩
private noncomputable def spR10 : ↥statePenaltyRset := ⟨1 / 10, by simp [statePenaltyRset]⟩
private noncomputable def spR50 : ↥statePenaltyRset := ⟨1 / 2, by simp [statePenaltyRset]⟩
private noncomputable def spR1 : ↥statePenaltyRset := ⟨1, by simp [statePenaltyRset]⟩
private lemma spR_pairwise : spR0 ≠ spR10 ∧ spR0 ≠ spR50 ∧ spR0 ≠ spR1 ∧
    spR10 ≠ spR50 ∧ spR10 ≠ spR1 ∧ spR50 ≠ spR1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Subtype.val h <;>
    norm_num [spR0, spR10, spR50, spR1] at hv
private def statePenaltyNext : ThreeState → StatePenaltyControl → ThreeState
  | .x0, .ctrlB => .xB | .x0, _ => .xA | .xA, _ => .xA | .xB, _ => .xB
private noncomputable def statePenaltyRew :
    TwoParam → ThreeState → StatePenaltyControl → ↥statePenaltyRset
  | .paramA, .xA, .ctrl1 => spR1 | .paramA, .xA, .ctrl2 => spR1
  | .paramB, .xA, .ctrl2 => spR50 | .paramB, .xB, .ctrl1 => spR1
  | .paramB, .xB, .ctrl2 => spR1 | .paramA, .xB, .ctrl2 => spR10 | _, _, _ => spR0
private def statePenaltyAdmissible : ThreeState → Set StatePenaltyControl
  | .x0 => {.ctrlA, .ctrlB} | .xA => {.ctrl1, .ctrl2} | .xB => {.ctrl1, .ctrl2}

/-- Four-control three-state absorbing `ParametricMDP`: from `x_0`, controls `ctrlA`/`ctrlB`
absorb at `x_A`/`x_B`, and thereafter controls `ctrl1`/`ctrl2` yield parameter-dependent
deterministic rewards in `{0, 1 / 10, 1 / 2, 1}`. -/
noncomputable def statePenaltyMDP : ParametricMDP ThreeState StatePenaltyControl TwoParam :=
  mkDetMDP statePenaltyRset (by rintro r (rfl | rfl | rfl | rfl) <;> norm_num)
    ((((Set.finite_singleton (1 : ℝ)).insert (1 / 2)).insert (1 / 10)).insert 0)
    (Measure.dirac spR0 + Measure.dirac spR10 + Measure.dirac spR50 + Measure.dirac spR1)
    statePenaltyAdmissible (fun x ↦ by cases x <;> simp [statePenaltyAdmissible])
    (fun u ↦ by cases u <;> [exact ⟨.x0, .inl rfl⟩; exact ⟨.x0, .inr rfl⟩;
      exact ⟨.xA, .inl rfl⟩; exact ⟨.xA, .inr rfl⟩])
    statePenaltyRew (fun γ x u ↦ by
      rcases spR_pairwise with ⟨h01, h02, h03, h12, h13, h23⟩
      cases γ <;> cases x <;> cases u <;> simp [statePenaltyRew, h01, h01.symm, h02, h02.symm,
        h03, h03.symm, h12, h12.symm, h13, h13.symm, h23, h23.symm]) statePenaltyNext

private noncomputable def spMDPRew (γ : TwoParam) (x : ThreeState) (u : StatePenaltyControl) :
    ↥statePenaltyMDP.Rset := ⟨(statePenaltyRew γ x u : ℝ), (statePenaltyRew γ x u).2⟩
private lemma statePenaltyMDP_kernels (γ : TwoParam) (x : ThreeState) (u : StatePenaltyControl) :
    statePenaltyMDP.rewardKernel γ (x, u) = Measure.dirac (spMDPRew γ x u) ∧
      statePenaltyMDP.transitionKernel γ (x, u) = Measure.dirac (statePenaltyNext x u) ∧
      statePenaltyMDP.expectedReward γ x u = (statePenaltyRew γ x u : ℝ) := mkDetMDP_kernels γ x u

/-- Optimal discounted value function for `statePenaltyMDP`. -/
noncomputable def statePenaltyValue (β : ℝ) : TwoParam → ThreeState → ℝ
  | _, .x0 => β / (1 - β) | .paramA, .xA => 1 / (1 - β) | .paramA, .xB => (1 / 10) / (1 - β)
  | .paramB, .xA => (1 / 2) / (1 - β) | .paramB, .xB => 1 / (1 - β)
/-- Definitional formula for `statePenaltyValue`. -/
theorem statePenaltyValue_def (β : ℝ) (θ : TwoParam) (x : ThreeState) :
    statePenaltyValue β θ x = match θ, x with
      | _, .x0 => β / (1 - β) | .paramA, .xA => 1 / (1 - β)
      | .paramA, .xB => (1 / 10) / (1 - β) | .paramB, .xA => (1 / 2) / (1 - β)
      | .paramB, .xB => 1 / (1 - β) := by rfl
/-- Stationary optimal policy for `statePenaltyMDP`. -/
def statePenaltyOptPolicy : TwoParam → ThreeState → StatePenaltyControl
  | .paramA, .x0 => .ctrlA | .paramA, .xA => .ctrl1 | .paramA, .xB => .ctrl2
  | .paramB, .x0 => .ctrlB | .paramB, .xA => .ctrl2 | .paramB, .xB => .ctrl1
/-- Definitional formula for `statePenaltyOptPolicy`. -/
theorem statePenaltyOptPolicy_def (θ : TwoParam) (x : ThreeState) :
    statePenaltyOptPolicy θ x = match θ, x with
      | .paramA, .x0 => .ctrlA | .paramA, .xA => .ctrl1 | .paramA, .xB => .ctrl2
      | .paramB, .x0 => .ctrlB | .paramB, .xA => .ctrl2 | .paramB, .xB => .ctrl1 := by rfl

/-- Bellman optimality of `(statePenaltyValue β, statePenaltyOptPolicy)` on `statePenaltyMDP`
for any `0 ≤ β < 1`. -/
theorem isBellmanOptimal_statePenaltyMDP {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    statePenaltyMDP.IsBellmanOptimal β (statePenaltyValue β) statePenaltyOptPolicy :=
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  isBellmanOptimal_of_det β (1 / (1 - β)) (statePenaltyValue β) statePenaltyOptPolicy
    (fun γ x ↦ by
      cases γ <;> cases x <;> dsimp only [statePenaltyValue] <;>
        rw [abs_of_nonneg (by positivity)]
      all_goals exact div_le_div_of_nonneg_right (by linarith) h1β.le)
    (fun γ x ↦ by cases γ <;> cases x <;> simp [statePenaltyAdmissible, statePenaltyOptPolicy])
    (fun γ x u hu ↦ by
      cases γ <;> cases x <;> cases u <;> simp [statePenaltyAdmissible] at hu <;>
        dsimp only [statePenaltyRew, spR0, spR10, spR50, spR1, statePenaltyNext,
          statePenaltyValue]
      all_goals (rw [← sub_nonneg]; field_simp [h1β.ne']; nlinarith))
    (fun γ x ↦ by
      cases γ <;> cases x <;> dsimp only [statePenaltyRew, spR0, spR10, spR50, spR1,
        statePenaltyNext, statePenaltyValue, statePenaltyOptPolicy] <;>
        field_simp [h1β.ne'] <;> ring)

private lemma ae_stateVar_statePenaltyMDP {π : PosteriorRule statePenaltyMDP}
    {μ_det : TwoParam → ThreeState → StatePenaltyControl} (h_meas : ∀ γ, Measurable (μ_det γ))
    (h_adm : ∀ γ x, μ_det γ x ∈ statePenaltyMDP.admissible x) (θ : TwoParam) {n : ℕ}
    (hn : 1 ≤ n) :
    ∀ᵐ ω ∂trajMeasure statePenaltyMDP π (stationaryPolicy statePenaltyMDP μ_det h_meas h_adm)
      θ .x0, stateVar n ω = statePenaltyNext .x0 (μ_det (paramVar 0 ω) .x0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  exact ae_absorbing_stateVar statePenaltyMDP π h_meas h_adm θ .x0 statePenaltyNext
    (fun x u ↦ (statePenaltyMDP_kernels θ x u).2.1) (spMDPRew θ)
    (fun x u ↦ (statePenaltyMDP_kernels θ x u).1) (fun u _ ↦ by cases u <;> rfl) m

/-- After one reward observation in `x_A` or `x_B` (`n ≥ 2`), under true parameter `paramB` and
positive prior weight on `paramB`, the Bayesian posterior collapses to probability `1` on
`paramB` almost surely. -/
theorem ae_posterior_paramB_eq_one_statePenaltyMDP (π₀ : Kernel ThreeState TwoParam)
    [IsMarkovKernel π₀] (hπ₀ : 0 < (π₀ .x0).real {.paramB}) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {n : ℕ} (hn : 2 ≤ n) :
    ∀ᵐ ω ∂trajMeasure statePenaltyMDP (bayesPosterior statePenaltyMDP π₀)
      (thompsonPolicy statePenaltyMDP (isBellmanOptimal_statePenaltyMDP hβ0 hβ1)) .paramB .x0,
      ((bayesPosterior statePenaltyMDP π₀).kernel n (historyProj n ω)).real {.paramB} = 1 := by
  let hopt := isBellmanOptimal_statePenaltyMDP hβ0 hβ1
  let π := bayesPosterior statePenaltyMDP π₀; let τ := thompsonPolicy statePenaltyMDP hopt
  have hae_x1 := ae_stateVar_statePenaltyMDP (π := π) hopt.μ_measurable hopt.μ_admissible
    .paramB (by omega : 1 ≤ 1)
  have hae_step1 := ae_oneStep_stationary_dirac statePenaltyMDP π statePenaltyOptPolicy
    hopt.μ_measurable hopt.μ_admissible .paramB .x0 statePenaltyNext
    (fun x u ↦ (statePenaltyMDP_kernels .paramB x u).2.1) (spMDPRew .paramB)
    (fun x u ↦ (statePenaltyMDP_kernels .paramB x u).1) 1
  rw [← thompsonPolicy_def statePenaltyMDP hopt] at hae_x1 hae_step1
  filter_upwards [ae_stateVar_zero statePenaltyMDP π τ .paramB .x0, hae_x1, hae_step1,
    ae_admissibleTraj statePenaltyMDP π τ .paramB .x0,
    ae_bayesPosterior_real_singleton statePenaltyMDP π₀ π τ hπ₀ n .paramB,
    ae_likelihood_pos statePenaltyMDP π τ .paramB .x0 n] with ω h0 hx1 ⟨_, hr1, _⟩ hadm hb hlb
  have hu1 : controlVar 1 ω ∈ statePenaltyAdmissible (stateVar 1 ω) := by
    have hm := (mem_admissibleTraj statePenaltyMDP ω).mp hadm 1
    rw [← stateVar_apply, ← controlVar_apply] at hm; exact hm
  have hlik_a : likelihood statePenaltyMDP .paramA n (historyProj n ω) = 0 := by
    rw [likelihood_historyProj]
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 1 < n)) ?_
    have hf0 : statePenaltyMDP.f .paramA (stateVar 1 ω) (controlVar 1 ω) (rewardVar 1 ω) = 0 := by
      rw [hr1]
      change ({statePenaltyRew .paramA (stateVar 1 ω) (controlVar 1 ω)} :
        Set ↥statePenaltyRset).indicator (fun _ ↦ (1 : ℝ))
        (statePenaltyRew .paramB (stateVar 1 ω) (controlVar 1 ω)) = 0
      rw [Set.indicator_of_notMem]
      rw [hx1] at hu1 ⊢; rcases spR_pairwise with ⟨_, _, h03, _, h13, h23⟩
      cases hγ : paramVar 0 ω <;> rw [hγ] at hu1 <;>
        dsimp only [statePenaltyOptPolicy, statePenaltyNext, statePenaltyAdmissible] at hu1 ⊢ <;>
        rcases hu1 with hc | hc <;> rw [hc] <;>
        simp [statePenaltyRew, h03, h23, h03.symm, h13.symm]
    rw [hf0, zero_mul]
  have hdenom : bayesDenom statePenaltyMDP π₀ n (historyProj n ω) =
      likelihood statePenaltyMDP .paramB n (historyProj n ω) * (π₀ .x0).real {.paramB} := by
    rw [bayesDenom_def, Fintype.sum_eq_add .paramA .paramB (by decide)
      (fun x hx ↦ by cases x <;> simp at hx),
      hlik_a, zero_mul, zero_add, historyInitState_historyProj, h0]
  rw [hb, hdenom, div_self (mul_pos hlb hπ₀).ne']

/-- For all `n ≥ 2` under true parameter `paramB` and positive prior weight on `paramB`, the
expected residual regret on `statePenaltyMDP` is identically `0`. -/
theorem expectedResidualRegret_statePenaltyMDP_eq_zero (π₀ : Kernel ThreeState TwoParam)
    [IsMarkovKernel π₀] (hπ₀ : 0 < (π₀ .x0).real {.paramB}) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {n : ℕ} (hn : 2 ≤ n) :
    expectedResidualRegret statePenaltyMDP (bayesPosterior statePenaltyMDP π₀)
      (thompsonPolicy statePenaltyMDP (isBellmanOptimal_statePenaltyMDP hβ0 hβ1))
      .paramB β (statePenaltyValue β) .x0 n = 0 := by
  let hopt := isBellmanOptimal_statePenaltyMDP hβ0 hβ1
  let π := bayesPosterior statePenaltyMDP π₀; let τ := thompsonPolicy statePenaltyMDP hopt
  let Q := trajMeasure statePenaltyMDP π τ .paramB .x0
  rw [expectedResidualRegret_eq_neg_tsum_tdError statePenaltyMDP π τ hβ0 hβ1 hopt .paramB .x0 n]
  have hterm (k : ℕ) : ∫ ω, statePenaltyMDP.tdError .paramB β (statePenaltyValue β)
      (stateVar (k + n) ω) (controlVar (k + n) ω) ∂Q = 0 := by
    have hprob : Q.real {ω | paramVar (k + n) ω ≠ .paramB} = 0 := by
      rw [← one_sub_expectedPosterior_eq_prob_paramVar_ne statePenaltyMDP π τ .paramB .x0 (k + n),
        expectedPosterior_def, integral_congr_ae (ae_posterior_paramB_eq_one_statePenaltyMDP π₀
          hπ₀ hβ0 hβ1 (by omega : 2 ≤ k + n)), integral_const, probReal_univ, smul_eq_mul,
        one_mul, sub_self]
    have hτ : τ = stationaryPolicy statePenaltyMDP statePenaltyOptPolicy hopt.μ_measurable
        hopt.μ_admissible := thompsonPolicy_def _ _
    dsimp only [Q]; rw [hτ, integral_tdError_stationaryOptimal_eq_prob_ne_mul_setAverage
      statePenaltyMDP π hβ0 hβ1 hopt .paramB .x0 (k + n), ← hτ, hprob, zero_mul]
  have hzero : (fun k : ℕ ↦ β ^ k * ∫ ω, statePenaltyMDP.tdError .paramB β (statePenaltyValue β)
      (stateVar (k + n) ω) (controlVar (k + n) ω) ∂Q) = 0 := by ext k; rw [hterm k, mul_zero]; rfl
  rw [hzero, Pi.zero_def, tsum_zero, neg_zero]

private lemma integral_statePenaltyValue_stationary {π : PosteriorRule statePenaltyMDP}
    {μ_det : TwoParam → ThreeState → StatePenaltyControl} (h_meas : ∀ γ, Measurable (μ_det γ))
    (h_adm : ∀ γ x, μ_det γ x ∈ statePenaltyMDP.admissible x) (β : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    let Q := trajMeasure statePenaltyMDP π (stationaryPolicy statePenaltyMDP μ_det h_meas h_adm)
      .paramB .x0
    ∫ ω, statePenaltyValue β .paramB (stateVar n ω) ∂Q =
      1 / (1 - β) - Q.real {ω | μ_det (paramVar 0 ω) .x0 ≠ .ctrlB} * ((1 / 2) / (1 - β)) := by
  intro Q
  let A : Set (SampleSpace ThreeState StatePenaltyControl TwoParam statePenaltyMDP.Rset) :=
    {ω | μ_det (paramVar 0 ω) .x0 ≠ .ctrlB}
  have hA : MeasurableSet A := ((Measurable.of_discrete (f := fun γ ↦ μ_det γ .x0)).comp
    (measurable_paramVar 0)) (measurableSet_singleton StatePenaltyControl.ctrlB).compl
  have hae : (fun ω ↦ statePenaltyValue β .paramB (stateVar n ω)) =ᵐ[Q]
      fun ω ↦ 1 / (1 - β) - ((1 / 2) / (1 - β)) * A.indicator (fun _ ↦ (1 : ℝ)) ω := by
    filter_upwards [ae_stateVar_statePenaltyMDP (π := π) h_meas h_adm .paramB hn] with ω hω
    rw [hω]; by_cases hc : μ_det (paramVar 0 ω) .x0 = .ctrlB
    · have hnot : ω ∉ A := fun h ↦ h hc
      rw [Set.indicator_of_notMem hnot, hc]
      dsimp only [statePenaltyNext, statePenaltyValue]; ring
    · rw [Set.indicator_of_mem hc]; cases hu : μ_det (paramVar 0 ω) .x0 <;>
        simp_all [statePenaltyNext, statePenaltyValue] <;> ring
  have hint1 : Integrable (fun _ ↦ (1 : ℝ)) Q := integrable_const (1 : ℝ)
  rw [integral_congr_ae hae, integral_sub (integrable_const _) ((hint1.indicator hA).const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    show (fun _ : SampleSpace ThreeState StatePenaltyControl TwoParam statePenaltyMDP.Rset ↦
      (1 : ℝ)) = 1 from rfl, integral_indicator_one hA]; ring

/-- Exact closed-form expected state regret on `statePenaltyMDP` (`n ≥ 1`):
`𝒮_{x_0}^{τ,paramB}(n) = π₀(paramA | x_0) * ((1 / 2) / (1 - β))`. -/
theorem expectedStateRegret_statePenaltyMDP (π₀ : Kernel ThreeState TwoParam)
    [IsMarkovKernel π₀] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {n : ℕ} (hn : 1 ≤ n) :
    expectedStateRegret statePenaltyMDP (bayesPosterior statePenaltyMDP π₀)
      (thompsonPolicy statePenaltyMDP (isBellmanOptimal_statePenaltyMDP hβ0 hβ1))
      (isBellmanOptimal_statePenaltyMDP hβ0 hβ1) .paramB .x0 n =
      (π₀ .x0).real {.paramA} * ((1 / 2) / (1 - β)) := by
  let hopt := isBellmanOptimal_statePenaltyMDP hβ0 hβ1
  let π := bayesPosterior statePenaltyMDP π₀; let τ := thompsonPolicy statePenaltyMDP hopt
  rw [expectedStateRegret_def]
  have h1 := integral_statePenaltyValue_stationary (π := π) (fun _ ↦ hopt.μ_measurable .paramB)
    (fun _ x ↦ hopt.μ_admissible .paramB x) β hn
  have h2 := integral_statePenaltyValue_stationary (π := π) hopt.μ_measurable hopt.μ_admissible
    β hn
  rw [← thompsonPolicy_def statePenaltyMDP hopt] at h2
  have hs1 : ({ω : SampleSpace ThreeState StatePenaltyControl TwoParam statePenaltyMDP.Rset |
      statePenaltyOptPolicy .paramB .x0 ≠ .ctrlB}) = ∅ := by ext; simp [statePenaltyOptPolicy]
  have hs2 : ({ω : SampleSpace ThreeState StatePenaltyControl TwoParam statePenaltyMDP.Rset |
      statePenaltyOptPolicy (paramVar 0 ω) .x0 ≠ .ctrlB}) = {ω | paramVar 0 ω = .paramA} := by
    ext ω; simp only [Set.mem_ofPred_eq]; cases h : paramVar 0 ω <;> simp [statePenaltyOptPolicy]
  rw [h1, h2, hs1, measureReal_empty, zero_mul, sub_zero, hs2,
    prob_paramVar_zero_eq_prior statePenaltyMDP π₀ τ .paramB .x0 .paramA]; ring

/-- Whenever `(π₀ x_0).real {paramA} > 0`, the expected state regret on `statePenaltyMDP` is
strictly positive for every `n ≥ 1`. -/
theorem expectedStateRegret_statePenaltyMDP_pos (π₀ : Kernel ThreeState TwoParam)
    [IsMarkovKernel π₀] (hπA : 0 < (π₀ .x0).real {.paramA}) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {n : ℕ} (hn : 1 ≤ n) :
    0 < expectedStateRegret statePenaltyMDP (bayesPosterior statePenaltyMDP π₀)
      (thompsonPolicy statePenaltyMDP (isBellmanOptimal_statePenaltyMDP hβ0 hβ1))
      (isBellmanOptimal_statePenaltyMDP hβ0 hβ1) .paramB .x0 n := by
  rw [expectedStateRegret_statePenaltyMDP π₀ hβ0 hβ1 hn]
  exact mul_pos hπA (div_pos (by norm_num) (sub_pos.mpr hβ1))

/-- Discount-normalized per-period expected state regret rate on `statePenaltyMDP` (`n ≥ 1`):
`(1 - β) * 𝒮_{x_0}^{τ,paramB}(n) = (π₀ x_0).real {paramA} * (1 / 2)`. -/
theorem mul_expectedStateRegret_statePenaltyMDP (π₀ : Kernel ThreeState TwoParam)
    [IsMarkovKernel π₀] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {n : ℕ} (hn : 1 ≤ n) :
    (1 - β) * expectedStateRegret statePenaltyMDP (bayesPosterior statePenaltyMDP π₀)
      (thompsonPolicy statePenaltyMDP (isBellmanOptimal_statePenaltyMDP hβ0 hβ1))
      (isBellmanOptimal_statePenaltyMDP hβ0 hβ1) .paramB .x0 n =
      (π₀ .x0).real {.paramA} * (1 / 2) := by
  rw [expectedStateRegret_statePenaltyMDP π₀ hβ0 hβ1 hn]
  field_simp [(sub_pos.mpr hβ1).ne']

/-- Linear `0.5 * π₀(paramA | x₀)`-per-period undiscounted continuation gap on `statePenaltyMDP`:
for any `n ≥ 2` and continuation horizon `T : ℕ` (assuming `0 < (π₀ x₀).real {paramB}`), the
difference between `T`-period undiscounted rewards from `n` to `n + T - 1` under the oracle
policy and under Thompson sampling equals `(T : ℝ) * ((1 / 2) * (π₀ x₀).real {paramA})`. -/
theorem undiscounted_continuationGap_statePenaltyMDP (π₀ : Kernel ThreeState TwoParam)
    [IsMarkovKernel π₀] (hπ₀ : 0 < (π₀ .x0).real {.paramB}) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {n : ℕ} (hn : 2 ≤ n) (T : ℕ) :
    let hopt := isBellmanOptimal_statePenaltyMDP hβ0 hβ1
    let π := bayesPosterior statePenaltyMDP π₀
    let τ := thompsonPolicy statePenaltyMDP hopt
    let μ_B := oraclePolicy statePenaltyMDP hopt .paramB
    (expectedFiniteReward statePenaltyMDP π μ_B .paramB 1 .x0 (n + T) -
        expectedFiniteReward statePenaltyMDP π μ_B .paramB 1 .x0 n) -
      (expectedFiniteReward statePenaltyMDP π τ .paramB 1 .x0 (n + T) -
        expectedFiniteReward statePenaltyMDP π τ .paramB 1 .x0 n) =
      (T : ℝ) * ((1 / 2) * (π₀ .x0).real {.paramA}) := by
  intro hopt π τ μ_B
  have hdiff_sum (μ : RandomizedPolicy statePenaltyMDP) :
      expectedFiniteReward statePenaltyMDP π μ .paramB 1 .x0 (n + T) -
        expectedFiniteReward statePenaltyMDP π μ .paramB 1 .x0 n =
        ∑ t ∈ Finset.Ico n (n + T),
          ∫ ω, (rewardVar t ω : ℝ) ∂trajMeasure statePenaltyMDP π μ .paramB .x0 := by
    rw [expectedFiniteReward_eq_sum_integral, expectedFiniteReward_eq_sum_integral]
    simp only [one_pow, one_mul]
    exact (Finset.sum_Ico_eq_sub _ (Nat.le_add_right n T)).symm
  have hB (t : ℕ) (ht : 2 ≤ t) :
      ∫ ω, (rewardVar t ω : ℝ) ∂trajMeasure statePenaltyMDP π μ_B .paramB .x0 = 1 := by
    have hae_x := ae_stateVar_statePenaltyMDP (π := π) (fun _ ↦ hopt.μ_measurable .paramB)
      (fun _ x ↦ hopt.μ_admissible .paramB x) .paramB (by omega : 1 ≤ t)
    have hae_step := ae_oneStep_stationary_dirac statePenaltyMDP π
      (fun _ x ↦ statePenaltyOptPolicy .paramB x) (fun _ ↦ hopt.μ_measurable .paramB)
      (fun _ x ↦ hopt.μ_admissible .paramB x) .paramB .x0 statePenaltyNext
      (fun x u ↦ (statePenaltyMDP_kernels .paramB x u).2.1) (spMDPRew .paramB)
      (fun x u ↦ (statePenaltyMDP_kernels .paramB x u).1) t
    rw [← oraclePolicy_def statePenaltyMDP hopt .paramB] at hae_x hae_step
    have hae1 : ∀ᵐ ω ∂trajMeasure statePenaltyMDP π μ_B .paramB .x0,
        (rewardVar t ω : ℝ) = 1 := by
      filter_upwards [hae_x, hae_step] with ω hx ⟨hc, hr, _⟩
      rw [hr, hc, hx]; simp [statePenaltyOptPolicy, statePenaltyNext, spMDPRew,
        statePenaltyRew, spR1]
    rw [integral_congr_ae hae1, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hT (t : ℕ) (ht : 2 ≤ t) :
      ∫ ω, (rewardVar t ω : ℝ) ∂trajMeasure statePenaltyMDP π τ .paramB .x0 =
        1 - (1 / 2) * (π₀ .x0).real {.paramA} := by
    let Q := trajMeasure statePenaltyMDP π τ .paramB .x0
    have hprob0 : Q.real {ω | paramVar t ω ≠ .paramB} = 0 := by
      rw [← one_sub_expectedPosterior_eq_prob_paramVar_ne statePenaltyMDP π τ .paramB .x0 t,
        expectedPosterior_def, integral_congr_ae (ae_posterior_paramB_eq_one_statePenaltyMDP π₀
          hπ₀ hβ0 hβ1 ht), integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
    have hmeas0 : Q {ω | paramVar t ω ≠ .paramB} = 0 := by
      rw [measureReal_def] at hprob0
      exact (ENNReal.toReal_eq_zero_iff _).mp hprob0 |>.resolve_right (measure_ne_top Q _)
    have hae_param : ∀ᵐ ω ∂Q, paramVar t ω = .paramB := ae_iff.mpr hmeas0
    have hae_x := ae_stateVar_statePenaltyMDP (π := π) hopt.μ_measurable hopt.μ_admissible
      .paramB (by omega : 1 ≤ t)
    have hae_step := ae_oneStep_stationary_dirac statePenaltyMDP π statePenaltyOptPolicy
      hopt.μ_measurable hopt.μ_admissible .paramB .x0 statePenaltyNext
      (fun x u ↦ (statePenaltyMDP_kernels .paramB x u).2.1) (spMDPRew .paramB)
      (fun x u ↦ (statePenaltyMDP_kernels .paramB x u).1) t
    rw [← thompsonPolicy_def statePenaltyMDP hopt] at hae_x hae_step
    let A : Set (SampleSpace ThreeState StatePenaltyControl TwoParam statePenaltyMDP.Rset) :=
      {ω | paramVar 0 ω = .paramA}
    have hA : MeasurableSet A := (measurable_paramVar 0) (measurableSet_singleton TwoParam.paramA)
    have hae_r : (fun ω ↦ (rewardVar t ω : ℝ)) =ᵐ[Q]
        fun ω ↦ 1 - (1 / 2 : ℝ) * A.indicator (fun _ ↦ (1 : ℝ)) ω := by
      filter_upwards [hae_param, hae_x, hae_step] with ω hp hx ⟨hc, hr, _⟩
      rw [hr, hc, hp, hx]
      cases h0 : paramVar 0 ω
      · have hm : ω ∈ A := h0
        rw [Set.indicator_of_mem hm]
        simp [statePenaltyOptPolicy, statePenaltyNext, spMDPRew, statePenaltyRew, spR50]
        ring
      · have hnm : ω ∉ A := by dsimp [A]; rw [h0]; decide
        rw [Set.indicator_of_notMem hnm]
        simp [statePenaltyOptPolicy, statePenaltyNext, spMDPRew, statePenaltyRew, spR1]
    rw [integral_congr_ae hae_r,
      integral_sub (integrable_const _) (((integrable_const (1 : ℝ)).indicator hA).const_mul _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      show (fun _ : SampleSpace ThreeState StatePenaltyControl TwoParam statePenaltyMDP.Rset ↦
        (1 : ℝ)) = 1 from rfl,
      integral_indicator_one hA,
      prob_paramVar_zero_eq_prior statePenaltyMDP π₀ τ .paramB .x0 .paramA]
  rw [hdiff_sum μ_B, hdiff_sum τ, ← Finset.sum_sub_distrib]
  have hsum_congr : ∑ t ∈ Finset.Ico n (n + T),
      ((∫ ω, (rewardVar t ω : ℝ) ∂trajMeasure statePenaltyMDP π μ_B .paramB .x0) -
        (∫ ω, (rewardVar t ω : ℝ) ∂trajMeasure statePenaltyMDP π τ .paramB .x0)) =
      ∑ _ ∈ Finset.Ico n (n + T), ((1 / 2 : ℝ) * (π₀ .x0).real {.paramA}) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht2 : 2 ≤ t := le_trans hn (Finset.mem_Ico.mp ht).1
    rw [hB t ht2, hT t ht2]; ring
  rw [hsum_congr, Finset.sum_const, Nat.card_Ico, show n + T - n = T by omega, nsmul_eq_mul]

end Papers.arxiv_2405_08253
