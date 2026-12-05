module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyue Liu, Jingze Li, Mathieu Dahan,
   Benoit Montreuil, "Multi-Period Stochastic Logistic Hub Capacity Planning for Relay
   Transportation", arXiv:2406.16010 (v1), https://arxiv.org/abs/2406.16010. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16010.StochasticValue
public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.SetBernoulli

/-!
# Stochastic Uncertainty Laws and Kantorovich Fast Forward Selection

Stochastic demand and disruption laws and Kantorovich fast forward selection scenario reduction in
standard Lean axioms for `arXiv:2406.16010v1` (*Multi-Period Stochastic Logistic Hub Capacity
Planning for Relay Transportation* by Xiaoyue Liu, Jingze Li, Mathieu Dahan, and Benoit Montreuil):

1. **Poisson demand & disruption monotonicity**: four-week convolution for `poissonMeasure`,
   marginal spoke and relay disruption probabilities under `setBernoulli`, and monotonicity of
   `disruptedTravelTime`, `totalObjective`, and `dynamicOptVal`.
2. **Fast forward selection & Kantorovich duality**: existence of nearest-scenario projections,
   probability-weight preservation, Heitsch--Römisch optimal redistribution duality with
   `TauCeti.wassersteinEDist 1` bridge, subset antitonicity, and Lipschitz recourse error bounds.

## Source correspondence

Corresponds to `final_version.tex` (`arXiv:2406.16010v1`):
`\label{Sec:model}`, `\label{Sec:er}`, and `\label{tab:results}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2406_16010

/-! ### 3. Stochastic Poisson demand and hub disruption monotonicity -/

section PoissonAndDisruptionLaws

/-- **Poisson four-week demand convolution**: when monthly arrival rate `yearlyDemand *
monthlyShare` (`ℝ≥0`) is divided evenly into four weekly Poisson arrival processes, their four-fold
measure convolution equals `poissonMeasure (yearlyDemand * monthlyShare)`. -/
theorem poissonMeasure_four_week_conv (yearlyDemand monthlyShare : ℝ≥0) :
    let rWeek : ℝ≥0 := yearlyDemand * monthlyShare / 4
    ((poissonMeasure rWeek ∗ poissonMeasure rWeek) ∗ poissonMeasure rWeek) ∗ poissonMeasure rWeek =
      poissonMeasure (yearlyDemand * monthlyShare) := by
  intro rWeek
  rw [poissonMeasure_conv_poissonMeasure, poissonMeasure_conv_poissonMeasure,
    poissonMeasure_conv_poissonMeasure]
  congr 1; ext; push_cast [rWeek]; ring

/-- Coercion compatibility between `weeklyArrivalRate` on `ℝ` and the `ℝ≥0` rate `yearlyDemand *
monthlyShare / 4`. -/
theorem coe_nnreal_div_four_eq_weeklyArrivalRate (yearlyDemand monthlyShare : ℝ≥0) :
    ((yearlyDemand * monthlyShare / 4 : ℝ≥0) : ℝ) =
      weeklyArrivalRate (yearlyDemand : ℝ) (monthlyShare : ℝ) := by
  rw [weeklyArrivalRate_def]; push_cast; rfl

section SetBernoulliDisruption

private lemma sum_powerset_rate_eq_one {V : Type*} (s : Finset V) (p : ℝ) :
    ∑ T ∈ s.powerset, p ^ T.card * (1 - p) ^ (s.card - T.card) = 1 := by
  rw [Finset.sum_powerset]
  have hCard : ∀ k ∈ Finset.range (s.card + 1),
      (∑ T ∈ s.powersetCard k, p ^ T.card * (1 - p) ^ (s.card - T.card)) =
        p ^ k * (1 - p) ^ (s.card - k) * (s.card.choose k : ℝ) := fun k _ ↦ by
    have hEq : ∀ T ∈ s.powersetCard k,
        p ^ T.card * (1 - p) ^ (s.card - T.card) = p ^ k * (1 - p) ^ (s.card - k) :=
      fun T hT ↦ by rw [(Finset.mem_powersetCard.mp hT).2]
    rw [Finset.sum_congr rfl hEq, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]; ring
  rw [Finset.sum_congr rfl hCard, ← add_pow]; ring

variable {V : Type*} [Countable V]

private lemma setBernoulli_real_compl_powerset {hubs rest : Finset V} (rate : unitInterval)
    (A : Set (Set V)) (hk : hubs.card = rest.card + (hubs.card - rest.card))
    (hSub : ∀ T ∈ rest.powerset, (T : Set V) ⊆ (hubs : Set V))
    (hComplSet : { S : Set V | S ⊆ (hubs : Set V) ∧ S ∉ A } =
      ⋃ T ∈ rest.powerset, ({(T : Set V)} : Set (Set V))) :
    (setBernoulli (hubs : Set V) rate).real A = 1 - (1 - (rate : ℝ)) ^ (hubs.card - rest.card) := by
  classical
  let μ := setBernoulli (hubs : Set V) rate
  have hFin : (hubs : Set V).Finite := hubs.finite_toSet
  have hSubAll : { S ∈ (Set.univ : Set (Set V)) | S ⊆ (hubs : Set V) } =
      { S ∈ A | S ⊆ (hubs : Set V) } ∪ { S : Set V | S ⊆ (hubs : Set V) ∧ S ∉ A } := by
    ext S; simp; tauto
  have hDisj : Disjoint { S ∈ A | S ⊆ (hubs : Set V) }
      { S : Set V | S ⊆ (hubs : Set V) ∧ S ∉ A } :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.1
  have hSubB : { S : Set V | S ⊆ (hubs : Set V) ∧ S ∉ A } ⊆ { S : Set V | S ⊆ (hubs : Set V) } :=
    fun _ hS ↦ hS.1
  have hMeasB : MeasurableSet { S : Set V | S ⊆ (hubs : Set V) ∧ S ∉ A } :=
    (hFin.finite_subsets.subset hSubB).measurableSet
  have hOne : μ { S ∈ A | S ⊆ (hubs : Set V) } + μ { S : Set V | S ⊆ (hubs : Set V) ∧ S ∉ A } =
      1 := by
    rw [← measure_union hDisj hMeasB, ← hSubAll,
      ← setBernoulli_apply_eq_apply_subsets (hubs : Set V) rate Set.univ, measure_univ]
  have hRealSum : μ.real A + μ.real { S : Set V | S ⊆ (hubs : Set V) ∧ S ∉ A } = 1 := by
    rw [measureReal_def, measureReal_def, setBernoulli_apply_eq_apply_subsets (hubs : Set V) rate A,
      ← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), hOne, ENNReal.toReal_one]
  have hCompl : μ.real { S : Set V | S ⊆ (hubs : Set V) ∧ S ∉ A } =
      (1 - (rate : ℝ)) ^ (hubs.card - rest.card) := by
    rw [hComplSet, measureReal_biUnion_finset
      (fun T₁ _ T₂ _ hne ↦ Set.disjoint_singleton.mpr (Finset.coe_inj.not.mpr hne))
      (fun _ _ ↦ measurableSet_singleton _)]
    have hTerm : ∀ T ∈ rest.powerset, μ.real {(T : Set V)} =
        (1 - (rate : ℝ)) ^ (hubs.card - rest.card) *
          ((rate : ℝ) ^ T.card * (1 - (rate : ℝ)) ^ (rest.card - T.card)) := by
      intro T hT; have hTSub := hSub T hT
      have hCardLe : T.card ≤ rest.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
      have hDiffCard : ((hubs : Set V) \ (T : Set V)).ncard =
          rest.card - T.card + (hubs.card - rest.card) := by
        rw [Set.ncard_sdiff' hTSub hFin, Set.ncard_coe_finset, Set.ncard_coe_finset]; omega
      rw [setBernoulli_real_singleton rate hTSub hFin, Set.ncard_coe_finset, hDiffCard, pow_add]
      ring
    rw [Finset.sum_congr rfl hTerm, ← Finset.mul_sum, sum_powerset_rate_eq_one, mul_one]
  linarith

/-- **Spoke arc disruption probability**: under `setBernoulli (hubs : Set V) rate`, any spoke arc
`(u, v)` from `u ∈ hubs` to `v ∉ hubs` is disrupted with probability `(rate : ℝ)`. -/
theorem setBernoulli_real_spoke_disrupted (hubs : Finset V) (rate : unitInterval)
    {u v : V} (hu : u ∈ hubs) (hv : v ∉ hubs) :
    (setBernoulli (hubs : Set V) rate).real { S : Set V | IsIncidentToDisruptedHub S (u, v) } =
      (rate : ℝ) := by
  classical
  let rest : Finset V := hubs.erase u
  have hCard : hubs.card = rest.card + 1 := (Finset.card_erase_add_one hu).symm
  have hDiff : hubs.card - rest.card = 1 := by omega
  have hOut := setBernoulli_real_compl_powerset (hubs := hubs) (rest := rest) rate
    { S : Set V | IsIncidentToDisruptedHub S (u, v) } (by omega)
    (fun T hT x hx ↦ Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_powerset.mp hT hx)))
    (by
      ext S
      simp only [Set.mem_ofPred_eq, isIncidentToDisruptedHub_iff, not_or, Set.mem_iUnion,
        Set.mem_singleton_iff, Finset.mem_powerset]
      constructor
      · rintro ⟨hSub, nu, _⟩; have hSFin : S.Finite := hubs.finite_toSet.subset hSub
        refine ⟨hSFin.toFinset, fun x hx ↦ ?_, hSFin.coe_toFinset.symm⟩
        have hxS : x ∈ S := hSFin.mem_toFinset.mp hx
        exact Finset.mem_erase.mpr ⟨fun hxu ↦ nu (hxu ▸ hxS), Finset.mem_coe.mp (hSub hxS)⟩
      · rintro ⟨T, hT, rfl⟩
        refine ⟨fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_of_mem_erase (hT hx)), ?_, ?_⟩
        · intro huT; exact (Finset.mem_erase.mp (hT huT)).1 rfl
        · intro hvT; exact hv (Finset.mem_of_mem_erase (hT hvT)))
  rw [hOut, hDiff, pow_one]; ring

/-- **Hub-to-hub relay arc disruption probability**: under `setBernoulli (hubs : Set V) rate`, any
relay arc `(h₁, h₂)` between distinct hubs `h₁, h₂ ∈ hubs` (`h₁ ≠ h₂`) is incident to at least
one disrupted hub with probability `1 - (1 - (rate : ℝ)) ^ 2`. -/
theorem setBernoulli_real_relay_disrupted (hubs : Finset V) (rate : unitInterval)
    {h₁ h₂ : V} (hh₁ : h₁ ∈ hubs) (hh₂ : h₂ ∈ hubs) (hne : h₁ ≠ h₂) :
    (setBernoulli (hubs : Set V) rate).real { S : Set V | IsIncidentToDisruptedHub S (h₁, h₂) } =
      1 - (1 - (rate : ℝ)) ^ 2 := by
  classical
  let rest : Finset V := (hubs.erase h₁).erase h₂
  have hh₂Mem : h₂ ∈ hubs.erase h₁ := Finset.mem_erase.mpr ⟨hne.symm, hh₂⟩
  have hCard : hubs.card = rest.card + 2 := by
    have c1 := Finset.card_erase_add_one hh₁; have c2 := Finset.card_erase_add_one hh₂Mem
    change rest.card + 1 = (hubs.erase h₁).card at c2; omega
  have hDiff : hubs.card - rest.card = 2 := by omega
  have hOut := setBernoulli_real_compl_powerset (hubs := hubs) (rest := rest) rate
    { S : Set V | IsIncidentToDisruptedHub S (h₁, h₂) } (by omega)
    (fun T hT x hx ↦ Finset.mem_coe.mpr
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_powerset.mp hT hx))))
    (by
      ext S
      simp only [Set.mem_ofPred_eq, isIncidentToDisruptedHub_iff, not_or, Set.mem_iUnion,
        Set.mem_singleton_iff, Finset.mem_powerset]
      constructor
      · rintro ⟨hSub, nh₁, nh₂⟩; have hSFin : S.Finite := hubs.finite_toSet.subset hSub
        refine ⟨hSFin.toFinset, fun x hx ↦ ?_, hSFin.coe_toFinset.symm⟩
        have hxS : x ∈ S := hSFin.mem_toFinset.mp hx
        exact Finset.mem_erase.mpr ⟨fun hxh₂ ↦ nh₂ (hxh₂ ▸ hxS),
          Finset.mem_erase.mpr ⟨fun hxh₁ ↦ nh₁ (hxh₁ ▸ hxS), Finset.mem_coe.mp (hSub hxS)⟩⟩
      · rintro ⟨T, hT, rfl⟩
        refine ⟨fun x hx ↦ Finset.mem_coe.mpr
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hT hx))), ?_, ?_⟩
        · intro hh₁T; exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hT hh₁T))).1 rfl
        · intro hh₂T; exact (Finset.mem_erase.mp (hT hh₂T)).1 rfl)
  rw [hOut, hDiff]

end SetBernoulliDisruption

section DisruptionMonotonicity

variable {V : Type*} {K L : ℕ} {Period Scenario : Fin (K + 1) → Type*}

/-- Pointwise monotonicity of `disruptedTravelTime` in `intensity` when `0 ≤ baseTime a`. -/
theorem disruptedTravelTime_mono_intensity {baseTime : V × V → ℝ} {intensity₁ intensity₂ : ℝ}
    (disrupted : Set V) {a : V × V} (hBase : 0 ≤ baseTime a) (hInt : intensity₁ ≤ intensity₂) :
    disruptedTravelTime baseTime intensity₁ disrupted a ≤
      disruptedTravelTime baseTime intensity₂ disrupted a := by
  by_cases hDis : IsIncidentToDisruptedHub disrupted a
  · rw [disruptedTravelTime_of_disrupted hDis, disruptedTravelTime_of_disrupted hDis]
    exact mul_le_mul_of_nonneg_right hInt hBase
  · rw [disruptedTravelTime_of_undisrupted hDis, disruptedTravelTime_of_undisrupted hDis]

/-- At unit disruption intensity `intensity = 1`, `disruptedTravelTime` equals `baseTime a`. -/
theorem disruptedTravelTime_one (baseTime : V × V → ℝ) (disrupted : Set V) (a : V × V) :
    disruptedTravelTime baseTime 1 disrupted a = baseTime a := by
  by_cases hDis : IsIncidentToDisruptedHub disrupted a
  · rw [disruptedTravelTime_of_disrupted hDis, one_mul]
  · exact disruptedTravelTime_of_undisrupted hDis

section DecidableMonotonicity

variable [DecidableEq V]

/-- Two `HubCapacityProgram`s sharing network, demands, hub capacities, and period duration have
identical two-stage feasible regions `IsMSHCRPFeasible`. -/
theorem isMSHCRPFeasible_iff_of_same_structure
    {P₁ P₂ : HubCapacityProgram V K L Period Scenario}
    (hNet : P₁.net = P₂.net) (hDem : P₁.demand = P₂.demand)
    (hCap : P₁.hubCap = P₂.hubCap) (hDays : P₁.periodDays = P₂.periodDays)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ)
    (rec : RecoursePlan V K Period Scenario) :
    IsMSHCRPFeasible P₁ X rec ↔ IsMSHCRPFeasible P₂ X rec := by
  simp only [isMSHCRPFeasible_iff, isPeriodProperFeasible_iff, isHubCapSatisfied_iff,
    contractedHubCap_apply, hNet, hDem, hCap, hDays]

section FinitePeriodScenarioMono

variable [∀ t, Fintype (Period t)] [∀ t, Fintype (Scenario t)]

/-- **Travel-time / disruption-intensity cost monotonicity**: if `P₁` and `P₂` agree except that
`P₁.travelTime t φ ω a ≤ P₂.travelTime t φ ω a` on `P₁.net.arcs`, with nonnegative weights and
`0 ≤ P₁.flowUnitCost`, then `totalObjective P₁ X rec ≤ totalObjective P₂ X rec`. -/
theorem totalObjective_le_of_travelTime_le
    {P₁ P₂ : HubCapacityProgram V K L Period Scenario}
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ}
    {rec : RecoursePlan V K Period Scenario}
    (hNet : P₁.net = P₂.net) (hHubCost : P₁.hubCost = P₂.hubCost)
    (hFlowCostEq : P₁.flowUnitCost = P₂.flowUnitCost)
    (hPenEq : P₁.extraCapPenalty = P₂.extraCapPenalty)
    (hProbEq : P₁.prob = P₂.prob) (hProbNonneg : ∀ t ω, 0 ≤ P₁.prob t ω)
    (hFlowNonneg : 0 ≤ P₁.flowUnitCost)
    (hTimeLe : ∀ t φ ω, ∀ a ∈ P₁.net.arcs, P₁.travelTime t φ ω a ≤ P₂.travelTime t φ ω a)
    (hFeas : IsMSHCRPLPFeasible P₁ X rec) :
    totalObjective P₁ X rec ≤ totalObjective P₂ X rec := by
  have hHubEq : firstStageHubCost P₁ X = firstStageHubCost P₂ X := by
    simp [firstStageHubCost_apply, hNet, hHubCost]
  rw [totalObjective_def, totalObjective_def, hHubEq]; refine add_le_add_right ?_ _
  rw [expectedSecondStageCost_def, expectedSecondStageCost_def]
  refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun ω _ ↦ Finset.sum_le_sum fun φ _ ↦ ?_
  rw [← hProbEq]; refine mul_le_mul_of_nonneg_left ?_ (hProbNonneg t ω)
  rw [periodRecourseCost_def, periodRecourseCost_def]
  have hExtraEq : periodExtraCapCost P₁ (rec.atPeriod t φ ω).extraCap =
      periodExtraCapCost P₂ (rec.atPeriod t φ ω).extraCap := by
    simp [periodExtraCapCost_apply, hNet, hPenEq]
  rw [hExtraEq]; refine add_le_add_left ?_ _
  rw [periodTransportCost_def, periodTransportCost_def, ← hNet, ← hFlowCostEq]
  have hFlowVarNonneg := (isPeriodRecourseNonneg_iff.mp
    (isPeriodProperFeasible_iff.mp ((isMSHCRPLPFeasible_iff.mp hFeas).2 t φ ω)).2.2).1
  exact Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hTimeLe t φ ω a ha) hFlowNonneg) (hFlowVarNonneg p hp a ha)

/-- Escalating arc travel times monotonically increases the optimal dynamic two-stage cost
`dynamicOptVal P₁ ≤ dynamicOptVal P₂`. -/
theorem dynamicOptVal_le_of_travelTime_le
    {P₁ P₂ : HubCapacityProgram V K L Period Scenario}
    (hFeasNe : ∃ X rec, IsMSHCRPFeasible P₁ X rec)
    (hNet : P₁.net = P₂.net) (hDem : P₁.demand = P₂.demand)
    (hHubCost : P₁.hubCost = P₂.hubCost) (hFlowCostEq : P₁.flowUnitCost = P₂.flowUnitCost)
    (hPenEq : P₁.extraCapPenalty = P₂.extraCapPenalty) (hCap : P₁.hubCap = P₂.hubCap)
    (hDays : P₁.periodDays = P₂.periodDays) (hProbEq : P₁.prob = P₂.prob)
    (hProbNonneg : ∀ t ω, 0 ≤ P₁.prob t ω)
    (hHubNonneg : ∀ h ∈ P₁.net.hubs, ∀ l₁ l₂, 0 ≤ P₁.hubCost h l₁ l₂)
    (hFlowNonneg : 0 ≤ P₁.flowUnitCost)
    (hTimeNonneg : ∀ t φ ω, ∀ a ∈ P₁.net.arcs, 0 ≤ P₁.travelTime t φ ω a)
    (hPenNonneg : ∀ h ∈ P₁.net.hubs, 0 ≤ P₁.extraCapPenalty h)
    (hTimeLe : ∀ t φ ω, ∀ a ∈ P₁.net.arcs, P₁.travelTime t φ ω a ≤ P₂.travelTime t φ ω a) :
    dynamicOptVal P₁ ≤ dynamicOptVal P₂ := by
  rcases hFeasNe with ⟨X₀, rec₀, hF₀⟩
  have hF₀_2 : IsMSHCRPFeasible P₂ X₀ rec₀ :=
    (isMSHCRPFeasible_iff_of_same_structure hNet hDem hCap hDays X₀ rec₀).mp hF₀
  have hBdd₁ := bddBelow_totalObjective_mshcrpFeasible hProbNonneg hHubNonneg hFlowNonneg
    hTimeNonneg hPenNonneg
  rw [dynamicOptVal_def, dynamicOptVal_def]
  refine le_csInf ⟨totalObjective P₂ X₀ rec₀, ⟨(X₀, rec₀), hF₀_2, rfl⟩⟩ ?_
  rintro _ ⟨⟨X, rec⟩, hF₂, rfl⟩
  have hF₁ : IsMSHCRPFeasible P₁ X rec :=
    (isMSHCRPFeasible_iff_of_same_structure hNet hDem hCap hDays X rec).mpr hF₂
  exact (csInf_le hBdd₁ ⟨(X, rec), hF₁, rfl⟩).trans
    (totalObjective_le_of_travelTime_le hNet hHubCost hFlowCostEq hPenEq hProbEq hProbNonneg
      hFlowNonneg hTimeLe hF₁.toLPFeasible)

end FinitePeriodScenarioMono

end DecidableMonotonicity

end DisruptionMonotonicity

end PoissonAndDisruptionLaws

/-! ### 4. Fast forward selection and Heitsch--Römisch Kantorovich scenario reduction -/

section FastForwardSelectionTheory

section NearestMapExistence

variable {Ω : Type*}

/-- Without metric assumptions on `c`, if `c ω ω ≤ c ω ω'` on `J`, there exists
`π : Ω → Ω` satisfying `IsNearestScenarioMap c J hJ π`. -/
theorem exists_isNearestScenarioMap_of_diag_le (c : Ω → Ω → ℝ) (J : Finset Ω) (hJ : J.Nonempty)
    (hDiag : ∀ ω ∈ J, ∀ ω' ∈ J, c ω ω ≤ c ω ω') :
    ∃ π : Ω → Ω, IsNearestScenarioMap c J hJ π := by
  classical
  have hMin : ∀ ω : Ω, ∃ ω' ∈ J, (J.inf' hJ fun z ↦ c ω z) = c ω ω' :=
    fun ω ↦ Finset.exists_mem_eq_inf' hJ (fun z ↦ c ω z)
  let π : Ω → Ω := fun ω ↦ if ω ∈ J then ω else (hMin ω).choose
  refine ⟨π, ?_⟩; rw [isNearestScenarioMap_iff]
  refine ⟨fun ω ↦ ?_, fun ω hω ↦ by simp [π, hω], fun ω ↦ ?_⟩
  · dsimp [π]; split_ifs with hω
    · exact hω
    · exact (hMin ω).choose_spec.1
  · dsimp [π]; split_ifs with hω
    · exact le_antisymm (Finset.le_inf' hJ _ fun z hz ↦ hDiag ω hω z hz)
        (Finset.inf'_le (fun z ↦ c ω z) hω)
    · exact (hMin ω).choose_spec.2.symm

/-- Existence of a nearest-scenario projection `π : Ω → Ω` onto nonempty `J : Finset Ω`
when `c` vanishes on the diagonal and is nonnegative. -/
theorem exists_isNearestScenarioMap (c : Ω → Ω → ℝ) (hc_diag : ∀ ω, c ω ω = 0)
    (hc_nonneg : ∀ ω₁ ω₂, 0 ≤ c ω₁ ω₂) (J : Finset Ω) (hJ : J.Nonempty) :
    ∃ π : Ω → Ω, IsNearestScenarioMap c J hJ π :=
  exists_isNearestScenarioMap_of_diag_le c J hJ fun ω _ ω' _ ↦
    (hc_diag ω).symm ▸ hc_nonneg ω ω'

end NearestMapExistence

section WeightVecEquiv

variable {Ω : Type*} [Fintype Ω]

/-- Equivalence between `Optimization.IsProbWeights` and `MeasureTheory.IsWeightVec` on `Ω`. -/
private lemma isWeightVec_iff_isProbWeights {w : Ω → ℝ} :
    MeasureTheory.IsWeightVec w ↔ Optimization.IsProbWeights w := by
  rw [MeasureTheory.isWeightVec_iff, Optimization.isProbWeights_iff]

end WeightVecEquiv

section FiniteDecidableFFS

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Whenever `π` maps every scenario into `J` and `p` satisfies `Optimization.IsProbWeights`,
`redistributedWeights p J π` satisfies `Optimization.IsProbWeights`. -/
theorem isProbWeights_redistributedWeights {p : Ω → ℝ} (hp : Optimization.IsProbWeights p)
    {J : Finset Ω} {π : Ω → Ω} (hπ : ∀ ω, π ω ∈ J) :
    Optimization.IsProbWeights (redistributedWeights p J π) := by
  rw [Optimization.isProbWeights_iff]; refine ⟨fun ω' ↦ ?_, ?_⟩
  · rw [redistributedWeights_apply]; split_ifs
    · exact Finset.sum_nonneg fun ω _ ↦ hp.nonneg ω
    · exact le_rfl
  · have hSplit : ∑ ω' : Ω, redistributedWeights p J π ω' =
        ∑ ω' ∈ J, ∑ ω ∈ Finset.univ.filter (fun ω ↦ π ω = ω'), p ω := by
      simp only [redistributedWeights_apply]; rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext ω'; simp) fun _ _ ↦ rfl
    rw [hSplit, Finset.sum_fiberwise_of_maps_to (fun ω _ ↦ hπ ω), hp.sum_eq_one]

/-- Whenever `π` maps every scenario into `J` and `p` satisfies `Optimization.IsProbWeights`,
`redistributedWeights p J π` is a `MeasureTheory.IsWeightVec`. -/
theorem isWeightVec_redistributedWeights {p : Ω → ℝ} (hp : Optimization.IsProbWeights p)
    {J : Finset Ω} {π : Ω → Ω} (hπ : ∀ ω, π ω ∈ J) :
    MeasureTheory.IsWeightVec (redistributedWeights p J π) :=
  isWeightVec_iff_isProbWeights.mpr (isProbWeights_redistributedWeights hp hπ)

/-- For nonnegative `p` and `π` taking values in `J`, `assignmentCoupling p π` is a discrete
coupling from `p` to `redistributedWeights p J π`. -/
theorem isDiscreteCoupling_assignmentCoupling {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {J : Finset Ω} {π : Ω → Ω} (hπ : ∀ ω, π ω ∈ J) :
    MeasureTheory.IsDiscreteCoupling p (redistributedWeights p J π) (assignmentCoupling p π) := by
  rw [MeasureTheory.isDiscreteCoupling_iff]
  refine ⟨fun ω₁ ω₂ ↦ ?_, fun ω₁ ↦ by simp [assignmentCoupling_apply], fun ω₂ ↦ ?_⟩
  · rw [assignmentCoupling_apply]; split_ifs
    · exact hp ω₁
    · exact le_rfl
  · simp only [assignmentCoupling_apply, redistributedWeights_apply]; split_ifs with hω₂
    · rw [Finset.sum_filter]
    · exact Finset.sum_eq_zero fun ω₁ _ ↦ ite_eq_right_iff.mpr fun hEq ↦ absurd (hEq ▸ hπ ω₁) hω₂

/-- Nonnegativity of `kantorovichReductionDist` under nonnegative weights and costs. -/
theorem kantorovichReductionDist_nonneg {p : Ω → ℝ} {c : Ω → Ω → ℝ} {J : Finset Ω}
    (hJ : J.Nonempty) (hp : ∀ ω, 0 ≤ p ω) (hc : ∀ ω₁ ω₂, 0 ≤ c ω₁ ω₂) :
    0 ≤ kantorovichReductionDist p c J hJ := by
  rw [kantorovichReductionDist_def]
  exact Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hp ω) (Finset.le_inf' hJ _ fun ω' _ ↦ hc ω ω')

/-- **Heitsch--Römisch Kantorovich scenario-reduction lower bound**: for any weight vector `q`
supported on `J` and discrete coupling `γ` from `p` to `q`, the transport cost of `γ` is bounded
below by `kantorovichReductionDist p c J hJ` whenever `0 ≤ c ω₁ ω₂` for `ω₁ ∈ J`. -/
theorem kantorovichReductionDist_le_discreteCoupling {p q : Ω → ℝ} {c : Ω → Ω → ℝ}
    {J : Finset Ω} (hJ : J.Nonempty) (hc_nonneg : ∀ ω₁ ∈ J, ∀ ω₂, 0 ≤ c ω₁ ω₂)
    (hq_supp : ∀ ω' ∉ J, q ω' = 0) {γ : Ω → Ω → ℝ}
    (hγ : MeasureTheory.IsDiscreteCoupling p q γ) :
    kantorovichReductionDist p c J hJ ≤ ∑ ω₁ : Ω, ∑ ω₂ : Ω, γ ω₁ ω₂ * c ω₁ ω₂ := by
  have hColZero : ∀ ω₁ : Ω, ∀ ω₂ ∉ J, γ ω₁ ω₂ = 0 := fun ω₁ ω₂ hω₂ ↦
    le_antisymm ((hγ.le_right ω₁ ω₂).trans_eq (hq_supp ω₂ hω₂)) (hγ.nonneg ω₁ ω₂)
  have hRowJ : ∀ ω₁ : Ω, ∑ ω₂ ∈ J, γ ω₁ ω₂ = p ω₁ := fun ω₁ ↦ by
    rw [← hγ.sum_snd ω₁]
    exact Finset.sum_subset (Finset.subset_univ J) fun ω₂ _ hω₂ ↦ hColZero ω₁ ω₂ hω₂
  have hRowCost : ∀ ω₁ : Ω, ∑ ω₂ : Ω, γ ω₁ ω₂ * c ω₁ ω₂ = ∑ ω₂ ∈ J, γ ω₁ ω₂ * c ω₁ ω₂ :=
    fun ω₁ ↦ (Finset.sum_subset (Finset.subset_univ J) fun ω₂ _ hω₂ ↦ by
      rw [hColZero ω₁ ω₂ hω₂, zero_mul]).symm
  rw [kantorovichReductionDist_def]
  calc
    ∑ ω₁ ∈ Finset.univ \ J, p ω₁ * J.inf' hJ (fun ω' ↦ c ω₁ ω')
        = ∑ ω₁ ∈ Finset.univ \ J, ∑ ω₂ ∈ J, γ ω₁ ω₂ * J.inf' hJ (fun ω' ↦ c ω₁ ω') :=
          Finset.sum_congr rfl fun ω₁ _ ↦ by rw [← Finset.sum_mul, hRowJ ω₁]
    _ ≤ ∑ ω₁ ∈ Finset.univ \ J, ∑ ω₂ ∈ J, γ ω₁ ω₂ * c ω₁ ω₂ :=
          Finset.sum_le_sum fun ω₁ _ ↦ Finset.sum_le_sum fun ω₂ hω₂ ↦
            mul_le_mul_of_nonneg_left (Finset.inf'_le (fun ω' ↦ c ω₁ ω') hω₂) (hγ.nonneg ω₁ ω₂)
    _ = ∑ ω₁ ∈ Finset.univ \ J, ∑ ω₂ : Ω, γ ω₁ ω₂ * c ω₁ ω₂ :=
          Finset.sum_congr rfl fun ω₁ _ ↦ (hRowCost ω₁).symm
    _ ≤ ∑ ω₁ : Ω, ∑ ω₂ : Ω, γ ω₁ ω₂ * c ω₁ ω₂ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ω₁ _ hNotMem ↦ ?_
          have hω₁ : ω₁ ∈ J := by
            by_contra hContra; exact hNotMem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ ω₁, hContra⟩)
          exact Finset.sum_nonneg fun ω₂ _ ↦ mul_nonneg (hγ.nonneg ω₁ ω₂) (hc_nonneg ω₁ hω₁ ω₂)

/-- **Heitsch--Römisch optimal redistribution attainment**: for any nearest-scenario map `π` and
diagonal-zero cost `c`, `assignmentCoupling p π` attains `kantorovichReductionDist p c J hJ`. -/
theorem assignmentCoupling_cost_eq_kantorovichReductionDist (p : Ω → ℝ) {c : Ω → Ω → ℝ}
    (hc_diag : ∀ ω, c ω ω = 0) {J : Finset Ω} {hJ : J.Nonempty} {π : Ω → Ω}
    (hπ : IsNearestScenarioMap c J hJ π) :
    (∑ ω₁ : Ω, ∑ ω₂ : Ω, assignmentCoupling p π ω₁ ω₂ * c ω₁ ω₂) =
      kantorovichReductionDist p c J hJ := by
  have hInner : ∀ ω₁ : Ω, ∑ ω₂ : Ω, assignmentCoupling p π ω₁ ω₂ * c ω₁ ω₂ = p ω₁ * c ω₁ (π ω₁) :=
    fun ω₁ ↦ by simp [assignmentCoupling_apply]
  simp_rw [hInner]
  rw [kantorovichReductionDist_def, ← Finset.sum_subset (Finset.subset_univ (Finset.univ \ J))]
  · exact Finset.sum_congr rfl fun ω₁ _ ↦ by rw [hπ.cost_eq_inf' ω₁]
  · intro ω₁ _ hNotSdiff
    have hω₁ : ω₁ ∈ J := by
      by_contra hContra; exact hNotSdiff (Finset.mem_sdiff.mpr ⟨Finset.mem_univ ω₁, hContra⟩)
    rw [hπ.apply_eq_self hω₁, hc_diag ω₁, mul_zero]

/-- **Heitsch--Römisch optimal redistribution duality**: for diagonal-zero nonnegative `c`, nonempty
`J`, and probability weights `p`, any nearest-scenario redistribution attains
`kantorovichReductionDist p c J hJ` and minimizes discrete Kantorovich transport cost over all
weight vectors `q` supported on `J` and discrete couplings `γ` between `p` and `q`. -/
theorem heitsch_romisch_optimal_redistribution {p : Ω → ℝ} (hp : Optimization.IsProbWeights p)
    {c : Ω → Ω → ℝ} (hc_diag : ∀ ω, c ω ω = 0) (hc_nonneg : ∀ ω₁ ω₂, 0 ≤ c ω₁ ω₂)
    {J : Finset Ω} (hJ : J.Nonempty) {π : Ω → Ω} (hπ : IsNearestScenarioMap c J hJ π) :
    MeasureTheory.IsWeightVec (redistributedWeights p J π) ∧
    (∀ ω' ∉ J, redistributedWeights p J π ω' = 0) ∧
    MeasureTheory.IsDiscreteCoupling p (redistributedWeights p J π) (assignmentCoupling p π) ∧
    (∑ ω₁ : Ω, ∑ ω₂ : Ω, assignmentCoupling p π ω₁ ω₂ * c ω₁ ω₂) =
      kantorovichReductionDist p c J hJ ∧
    ∀ (q : Ω → ℝ) (γ : Ω → Ω → ℝ), MeasureTheory.IsWeightVec q →
      (∀ ω' ∉ J, q ω' = 0) → MeasureTheory.IsDiscreteCoupling p q γ →
      kantorovichReductionDist p c J hJ ≤ ∑ ω₁ : Ω, ∑ ω₂ : Ω, γ ω₁ ω₂ * c ω₁ ω₂ :=
  ⟨isWeightVec_redistributedWeights hp hπ.apply_mem,
    fun _ hω' ↦ redistributedWeights_of_notMem p π hω',
    isDiscreteCoupling_assignmentCoupling hp.nonneg hπ.apply_mem,
    assignmentCoupling_cost_eq_kantorovichReductionDist p hc_diag hπ,
    fun _ _ _ hq_supp hγ ↦
      kantorovichReductionDist_le_discreteCoupling hJ (fun ω₁ _ ω₂ ↦ hc_nonneg ω₁ ω₂) hq_supp hγ⟩

/-- **Exact `1`-Wasserstein bridge**: on a finite pseudometric scenario space `Ω`, the
`1`-Wasserstein distance between `finiteProbMeasure id p` and
`finiteProbMeasure id (redistributedWeights p J π)` equals `kantorovichReductionDist p dist J hJ`,
minimizing `W₁(finiteProbMeasure id p, finiteProbMeasure id q)` over `q` supported on `J`. -/
theorem wassersteinEDist_one_toReal_eq_kantorovichReductionDist
    [PseudoMetricSpace Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {p : Ω → ℝ} (hp : Optimization.IsProbWeights p) {J : Finset Ω} (hJ : J.Nonempty)
    {π : Ω → Ω} (hπ : IsNearestScenarioMap dist J hJ π) :
    (TauCeti.wassersteinEDist 1 (MeasureTheory.finiteProbMeasure id p)
      (MeasureTheory.finiteProbMeasure id (redistributedWeights p J π))).toReal =
      kantorovichReductionDist p dist J hJ ∧
    ∀ q : Ω → ℝ, MeasureTheory.IsWeightVec q → (∀ ω' ∉ J, q ω' = 0) →
      kantorovichReductionDist p dist J hJ ≤
        (TauCeti.wassersteinEDist 1 (MeasureTheory.finiteProbMeasure id p)
          (MeasureTheory.finiteProbMeasure id q)).toReal := by
  have hpW : MeasureTheory.IsWeightVec p := isWeightVec_iff_isProbWeights.mpr hp
  have hqπW : MeasureTheory.IsWeightVec (redistributedWeights p J π) :=
    isWeightVec_redistributedWeights hp hπ.apply_mem
  have hSumEq : ∀ W : Ω → Ω → ℝ, (∀ ω₁ ω₂, 0 ≤ W ω₁ ω₂) →
      (∑ ω₁ : Ω, ∑ ω₂ : Ω, ENNReal.ofReal (W ω₁ ω₂) * edist ω₁ ω₂) =
      ENNReal.ofReal (∑ ω₁ : Ω, ∑ ω₂ : Ω, W ω₁ ω₂ * dist ω₁ ω₂) := by
    intro W hWNonneg; simp only [edist_dist]
    rw [ENNReal.ofReal_sum_of_nonneg (fun ω₁ _ ↦ Finset.sum_nonneg fun ω₂ _ ↦
      mul_nonneg (hWNonneg ω₁ ω₂) dist_nonneg)]
    refine Finset.sum_congr rfl fun ω₁ _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun ω₂ _ ↦ mul_nonneg (hWNonneg ω₁ ω₂) dist_nonneg)]
    exact Finset.sum_congr rfl fun ω₂ _ ↦ (ENNReal.ofReal_mul (hWNonneg ω₁ ω₂)).symm
  have hLowerAll : ∀ q : Ω → ℝ, MeasureTheory.IsWeightVec q → (∀ ω' ∉ J, q ω' = 0) →
      kantorovichReductionDist p dist J hJ ≤
        (TauCeti.wassersteinEDist 1 (MeasureTheory.finiteProbMeasure id p)
          (MeasureTheory.finiteProbMeasure id q)).toReal := by
    intro q hqW hqSupp
    obtain ⟨W, hW, hWEq⟩ := MeasureTheory.exists_isDiscreteCoupling_wassersteinEDist_rpow_eq
      one_ne_zero ENNReal.one_ne_top id id hpW hqW
    simp only [ENNReal.toReal_one, ENNReal.rpow_one, id_eq] at hWEq
    rw [hSumEq W hW.nonneg] at hWEq
    rw [hWEq, ENNReal.toReal_ofReal (Finset.sum_nonneg fun ω₁ _ ↦ Finset.sum_nonneg fun ω₂ _ ↦
      mul_nonneg (hW.nonneg ω₁ ω₂) dist_nonneg)]
    exact kantorovichReductionDist_le_discreteCoupling hJ (fun _ _ _ ↦ dist_nonneg) hqSupp hW
  refine ⟨le_antisymm ?_
    (hLowerAll _ hqπW (fun _ hω' ↦ redistributedWeights_of_notMem p π hω')), hLowerAll⟩
  have hAssignCoupling := isDiscreteCoupling_assignmentCoupling hp.nonneg hπ.apply_mem
  have hUpperENN := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
    one_ne_zero ENNReal.one_ne_top id id hAssignCoupling
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, id_eq] at hUpperENN
  rw [hSumEq _ hAssignCoupling.nonneg] at hUpperENN
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hUpperENN
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun ω₁ _ ↦ Finset.sum_nonneg fun ω₂ _ ↦
    mul_nonneg (hAssignCoupling.nonneg ω₁ ω₂) dist_nonneg),
    assignmentCoupling_cost_eq_kantorovichReductionDist p dist_self hπ] at hReal
  exact hReal

/-- **Scenario-set antitonicity of Kantorovich reduction distance**: enlarging `J₁ ⊆ J₂` cannot
increase `kantorovichReductionDist` when `p` and `c` are nonnegative. -/
theorem kantorovichReductionDist_antitone {p : Ω → ℝ} {c : Ω → Ω → ℝ}
    {J₁ J₂ : Finset Ω} (hJ₁ : J₁.Nonempty) (hJ₂ : J₂.Nonempty) (hSub : J₁ ⊆ J₂)
    (hp : ∀ ω, 0 ≤ p ω) (hc : ∀ ω₁ ω₂, 0 ≤ c ω₁ ω₂) :
    kantorovichReductionDist p c J₂ hJ₂ ≤ kantorovichReductionDist p c J₁ hJ₁ := by
  rw [kantorovichReductionDist_def, kantorovichReductionDist_def]
  calc
    ∑ ω ∈ Finset.univ \ J₂, p ω * J₂.inf' hJ₂ (fun ω' ↦ c ω ω')
        ≤ ∑ ω ∈ Finset.univ \ J₂, p ω * J₁.inf' hJ₁ (fun ω' ↦ c ω ω') :=
          Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
            (Finset.le_inf' hJ₁ _ fun ω' hω' ↦ Finset.inf'_le _ (hSub hω')) (hp ω)
    _ ≤ ∑ ω ∈ Finset.univ \ J₁, p ω * J₁.inf' hJ₁ (fun ω' ↦ c ω ω') :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset_sdiff Finset.Subset.rfl hSub)
            fun ω _ _ ↦ mul_nonneg (hp ω) (Finset.le_inf' hJ₁ _ fun ω' _ ↦ hc ω ω')

/-- **Fast forward selection step improvement**: augmenting `J` by `u` satisfies
`ffsCandidateCost p c J u ≤ kantorovichReductionDist p c J hJ`. -/
theorem ffsCandidateCost_le_kantorovichReductionDist {p : Ω → ℝ} {c : Ω → Ω → ℝ}
    {J : Finset Ω} (hJ : J.Nonempty) (u : Ω) (hp : ∀ ω, 0 ≤ p ω) (hc : ∀ ω₁ ω₂, 0 ≤ c ω₁ ω₂) :
    ffsCandidateCost p c J u ≤ kantorovichReductionDist p c J hJ := by
  rw [ffsCandidateCost_def]
  exact kantorovichReductionDist_antitone hJ (Finset.insert_nonempty u J)
    (Finset.subset_insert u J) hp hc

/-- Existence of an optimal next scenario `u* ∉ J` minimizing `ffsCandidateCost p c J` over
`Finset.univ \ J` whenever `J ≠ Finset.univ`. -/
theorem exists_min_ffsCandidateCost {p : Ω → ℝ} {c : Ω → Ω → ℝ} {J : Finset Ω}
    (hProper : (Finset.univ \ J).Nonempty) :
    ∃ uStar ∈ Finset.univ \ J, ∀ u ∈ Finset.univ \ J,
      ffsCandidateCost p c J uStar ≤ ffsCandidateCost p c J u :=
  Finset.exists_min_image (Finset.univ \ J) (ffsCandidateCost p c J) hProper

/-- **Full-set exactness**: `kantorovichReductionDist p c Finset.univ hUniv = 0`. -/
theorem kantorovichReductionDist_univ (p : Ω → ℝ) (c : Ω → Ω → ℝ)
    (hUniv : (Finset.univ : Finset Ω).Nonempty) :
    kantorovichReductionDist p c Finset.univ hUniv = 0 := by
  rw [kantorovichReductionDist_def, Finset.sdiff_self, Finset.sum_empty]

/-- Expectation preservation along a scenario projection `π` taking values in `J`. -/
theorem sum_redistributedWeights_mul_eq (p : Ω → ℝ) {J : Finset Ω} {π : Ω → Ω}
    (hπ : ∀ ω, π ω ∈ J) (g : Ω → ℝ) :
    ∑ ω' : Ω, redistributedWeights p J π ω' * g ω' = ∑ ω : Ω, p ω * g (π ω) := by
  have hSplit : ∑ ω' : Ω, redistributedWeights p J π ω' * g ω' =
      ∑ ω' ∈ J, (∑ ω ∈ Finset.univ.filter (fun ω ↦ π ω = ω'), p ω) * g ω' := by
    simp only [redistributedWeights_apply, ite_mul, zero_mul]; rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext ω'; simp) fun _ _ ↦ rfl
  rw [hSplit]
  have hInner : ∀ ω' ∈ J, (∑ ω ∈ Finset.univ.filter (fun ω ↦ π ω = ω'), p ω) * g ω' =
        ∑ ω ∈ Finset.univ.filter (fun ω ↦ π ω = ω'), p ω * g (π ω) := fun ω' _ ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ω hω ↦ by rw [(Finset.mem_filter.mp hω).2]
  rw [Finset.sum_congr rfl hInner, Finset.sum_fiberwise_of_maps_to (fun ω _ ↦ hπ ω)]

/-- **Lipschitz scenario-reduction recourse error bound**: if `|f ω₁ - f ω₂| ≤ L_lip * c ω₁ ω₂`,
`0 ≤ p ω`, `c ω ω = 0`, and `π` is a nearest-scenario map onto `J`, then the expectation error
is at most `L_lip * kantorovichReductionDist p c J hJ`. -/
theorem abs_expectation_sub_redistributed_le_lipschitz {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {c : Ω → Ω → ℝ} (hc_diag : ∀ ω, c ω ω = 0) {J : Finset Ω} {hJ : J.Nonempty}
    {π : Ω → Ω} (hπ : IsNearestScenarioMap c J hJ π)
    {f : Ω → ℝ} {L_lip : ℝ} (hLip : ∀ ω₁ ω₂ : Ω, |f ω₁ - f ω₂| ≤ L_lip * c ω₁ ω₂) :
    |(∑ ω : Ω, p ω * f ω) - (∑ ω' : Ω, redistributedWeights p J π ω' * f ω')| ≤
      L_lip * kantorovichReductionDist p c J hJ := by
  rw [sum_redistributedWeights_mul_eq p hπ.apply_mem f, ← Finset.sum_sub_distrib]
  have hRewrite : (∑ ω : Ω, (p ω * f ω - p ω * f (π ω))) = ∑ ω : Ω, p ω * (f ω - f (π ω)) :=
    Finset.sum_congr rfl fun ω _ ↦ (mul_sub (p ω) (f ω) (f (π ω))).symm
  rw [hRewrite]
  calc
    |∑ ω : Ω, p ω * (f ω - f (π ω))|
        ≤ ∑ ω : Ω, |p ω * (f ω - f (π ω))| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ω : Ω, p ω * |f ω - f (π ω)| :=
          Finset.sum_congr rfl fun ω _ ↦ by rw [abs_mul, abs_of_nonneg (hp ω)]
    _ ≤ ∑ ω : Ω, p ω * (L_lip * c ω (π ω)) :=
          Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hLip ω (π ω)) (hp ω)
    _ = L_lip * ∑ ω : Ω, p ω * c ω (π ω) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = L_lip * kantorovichReductionDist p c J hJ := by
          congr 1; rw [← assignmentCoupling_cost_eq_kantorovichReductionDist p hc_diag hπ]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp [assignmentCoupling_apply]

end FiniteDecidableFFS

end FastForwardSelectionTheory

end Papers.arxiv_2406_16010
