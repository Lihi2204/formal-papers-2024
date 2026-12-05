module

/- Source paper attribution (adapted work):
   Adapted from: Bahman Abolhassani, Atilla Eryilmaz, Tom Hou,
   "SwiftCache: Model-Based Learning for Dynamic Content Caching in CDNs",
   arXiv:2402.17111 (v1), https://arxiv.org/abs/2402.17111.
   Copyright (c) 2024 Bahman Abolhassani, Atilla Eryilmaz, Tom Hou, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4
   formalization adapted from the preprint; no endorsement by the original
   authors is implied.
-/

public import PaperLib.Probability.Renewal.Reward.Basic
public import PaperLib.Probability.Renewal.Reward.Witnesses
public import Papers.arxiv_2402_17111.OptimalPolicy

import TauCeti.MeasureTheory.MeasurableSpace.Eval
import TauCeti.Probability.Independence.InfinitePi

/-!
# Age-of-Version Dynamics, Poisson Renewal-Cycle Cost, and Stochastic Eviction Optimality

This module formalizes the stochastic continuous-time foundations of dynamic content caching for
`arXiv:2402.17111v1` under standard Lean axioms, connecting Poisson database update and request
arrival processes to the long-run average eviction cost and occupancy functionals and establishing
end-to-end stochastic constrained and unconstrained optimality of eviction-timer policies.

For a catalog of `N` dynamic items with sizes `b : Fin N → ℝ`, request probabilities
`p : Fin N → ℝ`, refresh rates `lam : Fin N → ℝ`, aggregate Poisson arrival intensity `β`,
fetching cost `cf`, and version-aging cost `ca`:

1. **Age-of-Version dynamics and expected freshness cost**: Modeling the database update process of
   item `n` via independent exponential interarrivals `T_upd`, `ageOfVersion T_upd elapsed` counts
   updates accrued over `elapsed : ℝ≥0`, follows `poissonMeasure (lam_n * elapsed)`, and has exact
   expected freshness cost `ca * lam_n * elapsed`.
2. **Campbell holding-phase arrival-age identity**: Over a holding timer `(0, τ]`, the sum
   `holdingArrivalAgeSum T_req τ` of request arrival epochs satisfies the pathwise Stieltjes
   complement identity relating `τ * renewalCountNat T_req τ ω - holdingArrivalAgeSum T_req τ ω`
   to `∫ u in Set.Icc 0 τ, renewalCountNat T_req (Real.toNNReal u) ω`, yielding exact expectation
   `(1 / 2) * r * τ ^ 2` by Fubini's theorem.
3. **Continuous-time eviction renewal cycles**: Under constant eviction timer `τ_n`, each cycle
   comprises a holding phase of duration `τ_n` followed by an exponential post-eviction waiting
   time `W k`. Both continuous-time cumulative occupied space-time `continuousOccupiedSpaceTime`
   and cumulative cost `continuousEvictionCost` are pathwise sandwiched between
   `completedRenewalReward` and `inclusiveRenewalReward`, converging almost surely and in
   expectation to `evictionAvgOccupancy` and `evictionAvgCost`.
4. **End-to-end stochastic optimality and canonical realization**: Combining the renewal-reward
   limits with KKT global optimality yields end-to-end stochastic constrained and
   unlimited-capacity optimality theorems, instantiated on `poissonCachingMeasure` and a
   three-item heterogeneous catalog in the active constrained regime.

## Main declarations

* `ageOfVersion`, `hasLaw_ageOfVersion_poissonMeasure`,
  `integral_freshnessCost_ageOfVersion`: Age-of-Version renewal count, Poisson
  distribution, and exact expected freshness cost.
* `Papers.arxiv_2402_17111.holdingArrivalAgeSum`,
  `Papers.arxiv_2402_17111.mul_renewalCountNat_sub_holdingArrivalAgeSum_eq_setIntegral`,
  `Papers.arxiv_2402_17111.integral_holdingArrivalAgeSum_of_expMeasure`: holding-phase arrival-age
  sum, pathwise Stieltjes complement identity, and Campbell expectation `(1 / 2) * r * τ ^ 2`.
* `Papers.arxiv_2402_17111.evictionCycleLength`, `Papers.arxiv_2402_17111.evictionCycleCost`,
  `Papers.arxiv_2402_17111.evictionCycleOccupancy`,
  `Papers.arxiv_2402_17111.continuousOccupiedSpaceTime`,
  `Papers.arxiv_2402_17111.continuousEvictionCost`: renewal-cycle primitives and continuous-time
  cumulative cache occupancy and cost processes.
* `Papers.arxiv_2402_17111.ae_tendsto_multiItemEvictionCost_div`,
  `Papers.arxiv_2402_17111.tendsto_integral_multiItemEvictionCost_div`,
  `Papers.arxiv_2402_17111.ae_tendsto_multiItemEvictionOccupancy_div`,
  `tendsto_integral_multiItemEvictionOccupancy_div`: almost-sure and expected
  long-run average convergence to `evictionAvgCost` and `evictionAvgOccupancy`.
* `Papers.arxiv_2402_17111.stochastic_eviction_optimal_policy`,
  `Papers.arxiv_2402_17111.stochastic_unlimited_optimal_cost`: end-to-end continuous-time stochastic
  constrained optimal eviction policy and unlimited-capacity benchmark theorems.
* `Papers.arxiv_2402_17111.poissonCachingMeasure`,
  `Papers.arxiv_2402_17111.exists_poisson_caching_realization`,
  `intended_domain_stochastic_witness`: canonical infinite-product probability
  space realization and three-item active-constraint stochastic witness.

## Source correspondence

* Section II (`arXiv:2402.17111v1`): `ageOfVersion`, `hasLaw_ageOfVersion_poissonMeasure`,
  `integral_ageOfVersion_of_expMeasure`, `integral_freshnessCost_ageOfVersion`.
* Sections II–III, Eq. (1), and Appendix Eqs. (17)–(19) (`arXiv:2402.17111v1`):
  `holdingArrivalAgeSum`, `mul_renewalCountNat_sub_holdingArrivalAgeSum_eq_setIntegral`,
  `integral_holdingArrivalAgeSum_of_expMeasure`, `evictionCycleLength`, `evictionCycleCost`,
  `evictionCycleOccupancy`, `continuousOccupiedSpaceTime`, `continuousEvictionCost`,
  `ae_tendsto_multiItemEvictionCost_div`, `tendsto_integral_multiItemEvictionCost_div`,
  `ae_tendsto_multiItemEvictionOccupancy_div`, `tendsto_integral_multiItemEvictionOccupancy_div`.
* Section III Theorem 1, Eq. (2), and Appendix (`arXiv:2402.17111v1`):
  `stochastic_eviction_optimal_policy`, `poissonCachingMeasure`,
  `exists_poisson_caching_realization`, `intended_domain_stochastic_witness`.
* Section III Proposition 1, Eq. (4) (`arXiv:2402.17111v1`): `stochastic_unlimited_optimal_cost`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function Topology TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2402_17111

/-! ### Section II: Age-of-Version dynamics and expected freshness cost -/

section AgeOfVersion

/-- The **Age-of-Version** `Δ_n(elapsed)` of a cached dynamic item after `elapsed : ℝ≥0` time units
since its last fetch, defined as the natural-valued renewal count `renewalCountNat T_upd elapsed ω`
of back-end database update interarrivals `T_upd`. -/
def ageOfVersion {Ω : Type*} (T_upd : ℕ → Ω → ℝ≥0) (elapsed : ℝ≥0) (ω : Ω) : ℕ :=
  renewalCountNat T_upd elapsed ω

/-- Definitional equation for `ageOfVersion`. -/
theorem ageOfVersion_def {Ω : Type*} (T_upd : ℕ → Ω → ℝ≥0) (elapsed : ℝ≥0) (ω : Ω) :
    ageOfVersion T_upd elapsed ω = renewalCountNat T_upd elapsed ω := (rfl)

/-- At `elapsed = 0`, `ageOfVersion` vanishes whenever `0 < T_upd 0 ω`. -/
@[simp, grind =]
theorem ageOfVersion_zero_of_pos {Ω : Type*} {T_upd : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hT0 : 0 < T_upd 0 ω) : ageOfVersion T_upd 0 ω = 0 :=
  renewalCountNat_zero_of_pos hT0

/-- Along every sample path `ω`, `elapsed ↦ ageOfVersion T_upd elapsed ω` is monotone on `ℝ≥0`. -/
theorem monotone_ageOfVersion {Ω : Type*} (T_upd : ℕ → Ω → ℝ≥0) (ω : Ω) :
    Monotone fun elapsed ↦ ageOfVersion T_upd elapsed ω :=
  monotone_renewalCountNat T_upd ω

/-- Measurability of `ageOfVersion T_upd elapsed` when update interarrivals are measurable. -/
@[fun_prop]
theorem measurable_ageOfVersion {Ω : Type*} [MeasurableSpace Ω] {T_upd : ℕ → Ω → ℝ≥0}
    (hT : ∀ k, Measurable (T_upd k)) (elapsed : ℝ≥0) : Measurable (ageOfVersion T_upd elapsed) :=
  measurable_renewalCountNat hT elapsed

/-- For mutually independent exponential database update interarrivals of rate `lam_n : ℝ≥0`,
`ageOfVersion T_upd elapsed` follows the Poisson law `poissonMeasure (lam_n * elapsed)`. -/
theorem hasLaw_ageOfVersion_poissonMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T_upd : ℕ → Ω → ℝ≥0} {lam_n : ℝ≥0} (_hT : ∀ k, Measurable (T_upd k))
    (hindep : iIndepFun T_upd P)
    (hlaw : ∀ k, HasLaw (fun ω ↦ (T_upd k ω : ℝ)) (expMeasure (lam_n : ℝ)) P) (elapsed : ℝ≥0) :
    HasLaw (ageOfVersion T_upd elapsed) (poissonMeasure (lam_n * elapsed)) P :=
  hasLaw_renewalCountNat_poissonMeasure hindep hlaw elapsed

private lemma integrable_renewalCountNat_of_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {r : ℝ≥0} (_hT : ∀ k, Measurable (T k))
    (hindep : iIndepFun T P)
    (hlaw : ∀ k, HasLaw (fun ω ↦ (T k ω : ℝ)) (expMeasure (r : ℝ)) P) (t : ℝ≥0) :
    Integrable (fun ω ↦ (renewalCountNat T t ω : ℝ)) P := by
  have hp : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure (r * t)) := by
    simpa only [Real.rpow_one] using
      integrable_natCast_rpow_poissonMeasure (r * t) (zero_le_one : (0 : ℝ) ≤ 1)
  exact (hasLaw_renewalCountNat_poissonMeasure hindep hlaw t).integrable_comp hp

/-- Integrability of the real-cast `ageOfVersion` under exponential update interarrivals. -/
theorem integrable_ageOfVersion_of_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T_upd : ℕ → Ω → ℝ≥0} {lam_n : ℝ≥0} (hT : ∀ k, Measurable (T_upd k))
    (hindep : iIndepFun T_upd P)
    (hlaw : ∀ k, HasLaw (fun ω ↦ (T_upd k ω : ℝ)) (expMeasure (lam_n : ℝ)) P) (elapsed : ℝ≥0) :
    Integrable (fun ω ↦ (ageOfVersion T_upd elapsed ω : ℝ)) P :=
  integrable_renewalCountNat_of_expMeasure hT hindep hlaw elapsed

/-- Expected Age-of-Version after `elapsed : ℝ≥0` under rate-`lam_n` exponential updates equals
`(lam_n : ℝ) * (elapsed : ℝ)`. -/
theorem integral_ageOfVersion_of_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T_upd : ℕ → Ω → ℝ≥0} {lam_n : ℝ≥0} (_hT : ∀ k, Measurable (T_upd k))
    (hindep : iIndepFun T_upd P)
    (hlaw : ∀ k, HasLaw (fun ω ↦ (T_upd k ω : ℝ)) (expMeasure (lam_n : ℝ)) P) (elapsed : ℝ≥0) :
    ∫ ω, (ageOfVersion T_upd elapsed ω : ℝ) ∂P = (lam_n : ℝ) * (elapsed : ℝ) :=
  integral_renewalCountNat_of_expMeasure hindep hlaw elapsed

/-- Expected freshness cost `∫ ω, ca * (ageOfVersion T_upd elapsed ω : ℝ) ∂P` incurred when serving
a cached item at elapsed age `elapsed : ℝ≥0` under rate-`lam_n` Poisson database updates equals
`ca * (lam_n : ℝ) * (elapsed : ℝ)`. -/
theorem integral_freshnessCost_ageOfVersion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T_upd : ℕ → Ω → ℝ≥0} {lam_n : ℝ≥0} (ca : ℝ) (hT : ∀ k, Measurable (T_upd k))
    (hindep : iIndepFun T_upd P)
    (hlaw : ∀ k, HasLaw (fun ω ↦ (T_upd k ω : ℝ)) (expMeasure (lam_n : ℝ)) P) (elapsed : ℝ≥0) :
    ∫ ω, ca * (ageOfVersion T_upd elapsed ω : ℝ) ∂P = ca * (lam_n : ℝ) * (elapsed : ℝ) := by
  rw [integral_const_mul, integral_ageOfVersion_of_expMeasure hT hindep hlaw elapsed, mul_assoc]

end AgeOfVersion

/-! ### Campbell's holding-phase Poisson arrival-age sum identity -/

section HoldingArrivalAgeSum

/-- Cumulative sum of elapsed cache ages `∑ j ∈ Finset.range (renewalCountNat T_req τ ω),
(arrival T_req (j + 1) ω : ℝ)` across all requests arriving during a holding phase `[0, τ]`. -/
def holdingArrivalAgeSum {Ω : Type*} (T_req : ℕ → Ω → ℝ≥0) (τ : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (renewalCountNat T_req τ ω), (arrival T_req (j + 1) ω : ℝ)

/-- Definitional equation for `holdingArrivalAgeSum`. -/
theorem holdingArrivalAgeSum_def {Ω : Type*} (T_req : ℕ → Ω → ℝ≥0) (τ : ℝ≥0) (ω : Ω) :
    holdingArrivalAgeSum T_req τ ω =
      ∑ j ∈ Finset.range (renewalCountNat T_req τ ω), (arrival T_req (j + 1) ω : ℝ) := (rfl)

/-- At zero holding timer `τ = 0`, `holdingArrivalAgeSum T_req 0 ω = 0` along every path. -/
@[simp, grind =]
theorem holdingArrivalAgeSum_zero {Ω : Type*} (T_req : ℕ → Ω → ℝ≥0) (ω : Ω) :
    holdingArrivalAgeSum T_req 0 ω = 0 := by
  rw [holdingArrivalAgeSum_def]
  by_cases hω : Tendsto (fun n ↦ arrival T_req n ω) atTop atTop
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp [nonpos_iff_eq_zero.1 ((le_renewalCountNat_iff hω).1 (Finset.mem_range.1 hj))]
  · simp [renewalCountNat_eq_zero_of_not_tendsto T_req hω]

@[simp]
theorem holdingArrivalAgeSum_comp {Ω Ω' : Type*} (T_req : ℕ → Ω → ℝ≥0) (f : Ω' → Ω)
    (τ : ℝ≥0) (ω : Ω') :
    holdingArrivalAgeSum (fun j ω' ↦ T_req j (f ω')) τ ω = holdingArrivalAgeSum T_req τ (f ω) := by
  simp [holdingArrivalAgeSum_def, arrival_def]

/-- `holdingArrivalAgeSum` is nonnegative everywhere. -/
theorem holdingArrivalAgeSum_nonneg {Ω : Type*} (T_req : ℕ → Ω → ℝ≥0) (τ : ℝ≥0) (ω : Ω) :
    0 ≤ holdingArrivalAgeSum T_req τ ω :=
  Finset.sum_nonneg fun j _ ↦ (arrival T_req (j + 1) ω).coe_nonneg

/-- Along every sample path `ω`, `τ ↦ holdingArrivalAgeSum T_req τ ω` is monotone nondecreasing. -/
theorem monotone_holdingArrivalAgeSum {Ω : Type*} (T_req : ℕ → Ω → ℝ≥0) (ω : Ω) :
    Monotone fun τ ↦ holdingArrivalAgeSum T_req τ ω := fun _ _ hle ↦
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (monotone_renewalCountNat T_req ω hle))
    fun j _ _ ↦ (arrival T_req (j + 1) ω).coe_nonneg

/-- Pathwise upper bound `holdingArrivalAgeSum T_req τ ω ≤ τ * renewalCountNat T_req τ ω`. -/
theorem holdingArrivalAgeSum_le_mul_renewalCountNat {Ω : Type*} (T_req : ℕ → Ω → ℝ≥0)
    (τ : ℝ≥0) (ω : Ω) :
    holdingArrivalAgeSum T_req τ ω ≤ (τ : ℝ) * (renewalCountNat T_req τ ω : ℝ) := by
  rw [holdingArrivalAgeSum_def]
  by_cases hω : Tendsto (fun n ↦ arrival T_req n ω) atTop atTop
  · calc ∑ j ∈ Finset.range (renewalCountNat T_req τ ω), (arrival T_req (j + 1) ω : ℝ)
        ≤ ∑ _j ∈ Finset.range (renewalCountNat T_req τ ω), (τ : ℝ) :=
          Finset.sum_le_sum fun j hj ↦
            by exact_mod_cast (le_renewalCountNat_iff hω).1 (Finset.mem_range.1 hj)
      _ = (τ : ℝ) * (renewalCountNat T_req τ ω : ℝ) := by simp [mul_comm]
  · simp [renewalCountNat_eq_zero_of_not_tendsto T_req hω]

/-- Measurability of `holdingArrivalAgeSum T_req τ` for measurable interarrivals `T_req`. -/
@[fun_prop]
theorem measurable_holdingArrivalAgeSum {Ω : Type*} [MeasurableSpace Ω]
    {T_req : ℕ → Ω → ℝ≥0} (hT : ∀ k, Measurable (T_req k)) (τ : ℝ≥0) :
    Measurable (holdingArrivalAgeSum T_req τ) := by
  have hsum : Measurable fun ω n ↦ ∑ j ∈ Finset.range n, (arrival T_req (j + 1) ω : ℝ) :=
    measurable_pi_iff.2 fun n ↦ Finset.measurable_sum _ fun j _ ↦
      measurable_coe_nnreal_real.comp (measurable_arrival hT (j + 1))
  exact hsum.eval_index (measurable_renewalCountNat hT τ)

private lemma setIntegral_indicator_Ici_one {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ u in Set.Icc (0 : ℝ) b, (Set.Ici a).indicator (fun _ : ℝ ↦ (1 : ℝ)) u = b - a := by
  rw [setIntegral_indicator measurableSet_Ici]
  have hinter : Set.Icc (0 : ℝ) b ∩ Set.Ici a = Set.Icc a b := by
    ext u
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨ha.trans h.1, h.2⟩, h.1⟩⟩
  rw [hinter, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.2 hab)]

/-- **Pathwise Stieltjes Complement Identity for `holdingArrivalAgeSum`.**
Along every trajectory `ω : Ω` and for every holding timer `τ : ℝ≥0`,
`(τ : ℝ) * (renewalCountNat T_req τ ω : ℝ) - holdingArrivalAgeSum T_req τ ω` equals the Lebesgue
integral `∫ u in Set.Icc (0 : ℝ) (τ : ℝ), (renewalCountNat T_req (Real.toNNReal u) ω : ℝ)`. -/
theorem mul_renewalCountNat_sub_holdingArrivalAgeSum_eq_setIntegral {Ω : Type*}
    (T_req : ℕ → Ω → ℝ≥0) (τ : ℝ≥0) (ω : Ω) :
    (τ : ℝ) * (renewalCountNat T_req τ ω : ℝ) - holdingArrivalAgeSum T_req τ ω =
      ∫ u in Set.Icc (0 : ℝ) (τ : ℝ), (renewalCountNat T_req (Real.toNNReal u) ω : ℝ) := by
  set N := renewalCountNat T_req τ ω
  let f : ℕ → ℝ → ℝ := fun j ↦ (Set.Ici (arrival T_req (j + 1) ω : ℝ)).indicator fun _ ↦ 1
  have hf_int (j : ℕ) : IntegrableOn (f j) (Set.Icc (0 : ℝ) (τ : ℝ)) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Ici
  have hcongr : EqOn (fun u : ℝ ↦ (renewalCountNat T_req (Real.toNNReal u) ω : ℝ))
      (fun u : ℝ ↦ ∑ j ∈ Finset.range N, f j u) (Set.Icc (0 : ℝ) (τ : ℝ)) := by
    intro u hu
    dsimp only
    rw [renewalCountNat_eq_sum_range_of_le (T := T_req) (ω := ω)
        (Real.toNNReal_le_iff_le_coe.2 hu.2), Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : arrival T_req (j + 1) ω ≤ Real.toNNReal u ↔
        (arrival T_req (j + 1) ω : ℝ) ≤ u := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal u hu.1]
    by_cases h : (arrival T_req (j + 1) ω : ℝ) ≤ u
    · simp [f, h, hiff.2 h]
    · simp [f, h, mt hiff.1 h]
  rw [setIntegral_congr_fun measurableSet_Icc hcongr,
    integral_finsetSum (Finset.range N) fun j _ ↦ hf_int j]
  by_cases hω : Tendsto (fun n ↦ arrival T_req n ω) atTop atTop
  · have hterm : ∀ j ∈ Finset.range N,
        ∫ u in Set.Icc (0 : ℝ) (τ : ℝ), f j u = (τ : ℝ) - (arrival T_req (j + 1) ω : ℝ) := by
      intro j hj
      exact setIntegral_indicator_Ici_one (arrival T_req (j + 1) ω).coe_nonneg
        (by exact_mod_cast (le_renewalCountNat_iff hω).1 (Finset.mem_range.1 hj))
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_comm (N : ℝ) (τ : ℝ), holdingArrivalAgeSum_def]
  · have hN0 : N = 0 := renewalCountNat_eq_zero_of_not_tendsto T_req hω τ
    simp [N, hN0, holdingArrivalAgeSum_def]

private lemma measurable_uncurry_renewalCountNat {Ω : Type*} [MeasurableSpace Ω]
    {T : ℕ → Ω → ℝ≥0} (hT : ∀ k, Measurable (T k)) :
    Measurable fun p : ℝ≥0 × Ω ↦ renewalCountNat T p.1 p.2 := by
  classical
  have hrc : Measurable fun p : ℝ≥0 × Ω ↦ renewalCount T p.1 p.2 := by
    have hfun : (fun p : ℝ≥0 × Ω ↦ renewalCount T p.1 p.2) =
        fun p ↦ ∑' n : ℕ, if arrival T (n + 1) p.2 ≤ p.1 then (1 : ℝ≥0∞) else 0 := by
      funext p; exact renewalCount_def T p.1 p.2
    rw [hfun]
    refine Measurable.tsum fun n ↦ Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le ((measurable_arrival hT (n + 1)).comp measurable_snd) measurable_fst
  have htend : MeasurableSet {p : ℝ≥0 × Ω | Tendsto (fun n ↦ arrival T n p.2) atTop atTop} :=
    (measurableSet_tendsto atTop (measurable_arrival hT)).preimage measurable_snd
  have hfun_nat : (fun p : ℝ≥0 × Ω ↦ renewalCountNat T p.1 p.2) =
      fun p ↦ if p ∈ {q : ℝ≥0 × Ω | Tendsto (fun n ↦ arrival T n q.2) atTop atTop} then
        ⌊(renewalCount T p.1 p.2).toReal⌋₊ else 0 := by
    funext p; exact renewalCountNat_def T p.1 p.2
  rw [hfun_nat]
  exact Measurable.ite htend hrc.ennreal_toReal.nat_floor measurable_const

/-- Under mutually independent exponential interarrivals of rate `r : ℝ≥0`, `holdingArrivalAgeSum`
is `P`-integrable for every holding timer `τ : ℝ≥0`. -/
theorem integrable_holdingArrivalAgeSum_of_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T_req : ℕ → Ω → ℝ≥0} {r : ℝ≥0} (hT : ∀ k, Measurable (T_req k))
    (hindep : iIndepFun T_req P)
    (hlaw : ∀ k, HasLaw (fun ω ↦ (T_req k ω : ℝ)) (expMeasure (r : ℝ)) P) (τ : ℝ≥0) :
    Integrable (holdingArrivalAgeSum T_req τ) P := by
  refine ((integrable_renewalCountNat_of_expMeasure hT hindep hlaw τ).const_mul (τ : ℝ)).mono'
    (measurable_holdingArrivalAgeSum hT τ).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (holdingArrivalAgeSum_nonneg T_req τ ω)]
  exact holdingArrivalAgeSum_le_mul_renewalCountNat T_req τ ω

/-- **Campbell Holding-Phase Expectation Identity.**
For mutually independent exponential request interarrivals `T_req` of rate `r : ℝ≥0` and any
holding timer `τ : ℝ≥0`, the expected cumulative arrival-age sum over `[0, τ]` equals
`(1 / 2) * (r : ℝ) * (τ : ℝ) ^ 2`. -/
theorem integral_holdingArrivalAgeSum_of_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T_req : ℕ → Ω → ℝ≥0} {r : ℝ≥0} (hT : ∀ k, Measurable (T_req k))
    (hindep : iIndepFun T_req P)
    (hlaw : ∀ k, HasLaw (fun ω ↦ (T_req k ω : ℝ)) (expMeasure (r : ℝ)) P) (τ : ℝ≥0) :
    ∫ ω, holdingArrivalAgeSum T_req τ ω ∂P = (1 / 2) * (r : ℝ) * (τ : ℝ) ^ 2 := by
  have := hindep.isProbabilityMeasure
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) (τ : ℝ))
  have hμ_fin : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  let g : Ω × ℝ → ℕ := fun p ↦ renewalCountNat T_req (min (Real.toNNReal p.2) τ) p.1
  have hg_meas : Measurable g := (measurable_uncurry_renewalCountNat hT).comp
    (((measurable_real_toNNReal.comp measurable_snd).min (measurable_const (a := τ))).prodMk
      measurable_fst)
  let f : Ω → ℝ → ℝ := fun ω u ↦ (g (ω, u) : ℝ)
  have hf_meas : Measurable (uncurry f) :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp hg_meas
  have hdom : Integrable (fun p : Ω × ℝ ↦ (renewalCountNat T_req τ p.1 : ℝ) * (1 : ℝ))
      (P.prod μ) :=
    (integrable_renewalCountNat_of_expMeasure hT hindep hlaw τ).mul_prod (integrable_const (1 : ℝ))
  have hf_int : Integrable (uncurry f) (P.prod μ) := by
    refine hdom.mono' hf_meas.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    dsimp only [uncurry, f, g]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), mul_one]
    exact Nat.cast_le.2 (monotone_renewalCountNat T_req p.1 (min_le_right _ _))
  have hswap : (∫ ω, ∫ u, f ω u ∂μ ∂P) = ∫ u, ∫ ω, f ω u ∂P ∂μ := integral_integral_swap hf_int
  have hinner : EqOn (fun u : ℝ ↦ ∫ ω, f ω u ∂P) (fun u : ℝ ↦ (r : ℝ) * u)
      (Set.Icc (0 : ℝ) (τ : ℝ)) := fun u hu ↦ by
    dsimp only [f, g]
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hu.2),
      integral_renewalCountNat_of_expMeasure hindep hlaw (Real.toNNReal u),
      Real.coe_toNNReal u hu.1]
  have hrhs : (∫ u, ∫ ω, f ω u ∂P ∂μ) = (1 / 2) * (r : ℝ) * (τ : ℝ) ^ 2 := by
    change (∫ u in Set.Icc (0 : ℝ) (τ : ℝ), ∫ ω, f ω u ∂P) = (1 / 2) * (r : ℝ) * (τ : ℝ) ^ 2
    rw [setIntegral_congr_fun measurableSet_Icc hinner, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le τ.coe_nonneg,
      intervalIntegral.integral_const_mul, integral_id]
    ring
  have hlhs : (∫ ω, ((τ : ℝ) * (renewalCountNat T_req τ ω : ℝ) -
      holdingArrivalAgeSum T_req τ ω) ∂P) =
      (τ : ℝ) * ((r : ℝ) * (τ : ℝ)) - ∫ ω, holdingArrivalAgeSum T_req τ ω ∂P := by
    rw [integral_sub
      ((integrable_renewalCountNat_of_expMeasure hT hindep hlaw τ).const_mul (τ : ℝ))
      (integrable_holdingArrivalAgeSum_of_expMeasure hT hindep hlaw τ),
      integral_const_mul, integral_renewalCountNat_of_expMeasure hindep hlaw τ]
  have heq : (∫ ω, ((τ : ℝ) * (renewalCountNat T_req τ ω : ℝ) -
      holdingArrivalAgeSum T_req τ ω) ∂P) = ∫ ω, ∫ u, f ω u ∂μ ∂P := by
    congr 1; funext ω
    rw [mul_renewalCountNat_sub_holdingArrivalAgeSum_eq_setIntegral T_req τ ω]
    exact setIntegral_congr_fun measurableSet_Icc fun u hu ↦ by
      dsimp only [f, g]; rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hu.2)]
  linarith [heq.trans (hswap.trans hrhs), hlhs]

end HoldingArrivalAgeSum

/-! ### Continuous-time eviction-timer renewal cycles, cost, and occupancy convergence -/

section EvictionRenewalCycles

private lemma tendsto_sum_fin {N : ℕ} {α : Type*} {l : Filter α} {f : Fin N → α → ℝ}
    {g : Fin N → ℝ} (hf : ∀ n, Tendsto (f n) l (𝓝 (g n))) :
    Tendsto (fun x ↦ ∑ n : Fin N, f n x) l (𝓝 (∑ n : Fin N, g n)) := by
  classical
  suffices ∀ s : Finset (Fin N),
      Tendsto (fun x ↦ ∑ n ∈ s, f n x) l (𝓝 (∑ n ∈ s, g n)) from this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using (hf a).add ih

/-- Duration `τ_n + W k ω` of the `k`-th eviction-timer renewal cycle under constant holding timer
`τ_n : ℝ≥0` and post-eviction miss waiting time `W k ω : ℝ≥0`. -/
def evictionCycleLength {Ω : Type*} (τ_n : ℝ≥0) (W : ℕ → Ω → ℝ≥0) (k : ℕ) (ω : Ω) : ℝ≥0 :=
  τ_n + W k ω

/-- Definitional equation for `evictionCycleLength`. -/
theorem evictionCycleLength_def {Ω : Type*} (τ_n : ℝ≥0) (W : ℕ → Ω → ℝ≥0) (k : ℕ) (ω : Ω) :
    evictionCycleLength τ_n W k ω = τ_n + W k ω := (rfl)

@[simp, grind =]
theorem evictionCycleLength_zero_timer {Ω : Type*} (W : ℕ → Ω → ℝ≥0) (k : ℕ) (ω : Ω) :
    evictionCycleLength 0 W k ω = W k ω := by simp [evictionCycleLength_def]

/-- Measurability of the `k`-th eviction-cycle duration `evictionCycleLength τ_n W k` given
measurable post-eviction waiting times `W`. -/
@[fun_prop]
theorem measurable_evictionCycleLength {Ω : Type*} [MeasurableSpace Ω] (τ_n : ℝ≥0)
    {W : ℕ → Ω → ℝ≥0} (hW : ∀ k, Measurable (W k)) (k : ℕ) :
    Measurable (evictionCycleLength τ_n W k) :=
  measurable_const.add (hW k)

private lemma integrable_of_hasLaw_expMeasure_real {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {r : ℝ} (hr : 0 < r) (hX : HasLaw X (expMeasure r) P) :
    Integrable X P := by
  have hint : Integrable (fun x : ℝ ↦ x) (expMeasure r) := by
    simpa only [pow_one] using integrable_pow_expMeasure hr 1
  exact hX.integrable_comp hint

/-- Mean duration of an eviction renewal cycle under rate-`r` (`0 < r`) exponential post-eviction
waiting time equals `(1 + r * τ_n) / r`. -/
theorem integral_evictionCycleLength_of_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (τ_n : ℝ≥0) {W : ℕ → Ω → ℝ≥0} {r : ℝ} (hr : 0 < r)
    (hlawW : HasLaw (fun ω ↦ (W 0 ω : ℝ)) (expMeasure r) P) :
    ∫ ω, (evictionCycleLength τ_n W 0 ω : ℝ) ∂P = (1 + r * (τ_n : ℝ)) / r := by
  have := isProbabilityMeasure_expMeasure hr
  have := hlawW.isProbabilityMeasure
  have hintW := integrable_of_hasLaw_expMeasure_real hr hlawW
  have hfun : (fun ω ↦ (evictionCycleLength τ_n W 0 ω : ℝ)) =
      fun ω ↦ (τ_n : ℝ) + (W 0 ω : ℝ) := funext fun ω ↦ by simp [evictionCycleLength_def]
  rw [hfun, integral_add (integrable_const _) hintW, integral_const, probReal_univ, one_smul,
    hlawW.integral_eq, integral_id_expMeasure hr]
  field_simp [hr.ne']; ring

/-- Total fetching and expected holding-phase freshness cost
`ca * lam_n * holdingArrivalAgeSum (T_hold k) τ_n ω + b_n * cf` of the `k`-th renewal cycle. -/
def evictionCycleCost {Ω : Type*} (cf ca b_n lam_n : ℝ) (τ_n : ℝ≥0)
    (T_hold : ℕ → ℕ → Ω → ℝ≥0) (k : ℕ) (ω : Ω) : ℝ :=
  ca * lam_n * holdingArrivalAgeSum (T_hold k) τ_n ω + b_n * cf

/-- Definitional equation for `evictionCycleCost`. -/
theorem evictionCycleCost_def {Ω : Type*} (cf ca b_n lam_n : ℝ) (τ_n : ℝ≥0)
    (T_hold : ℕ → ℕ → Ω → ℝ≥0) (k : ℕ) (ω : Ω) :
    evictionCycleCost cf ca b_n lam_n τ_n T_hold k ω =
      ca * lam_n * holdingArrivalAgeSum (T_hold k) τ_n ω + b_n * cf := (rfl)

@[simp, grind =]
theorem evictionCycleCost_zero_timer {Ω : Type*} (cf ca b_n lam_n : ℝ)
    (T_hold : ℕ → ℕ → Ω → ℝ≥0) (k : ℕ) (ω : Ω) :
    evictionCycleCost cf ca b_n lam_n 0 T_hold k ω = b_n * cf := by simp [evictionCycleCost_def]

/-- Nonnegativity of `evictionCycleCost` for nonnegative cost and item parameters. -/
theorem evictionCycleCost_nonneg {Ω : Type*} {cf ca b_n lam_n : ℝ}
    (hcf : 0 ≤ cf) (hca : 0 ≤ ca) (hb : 0 ≤ b_n) (hlam : 0 ≤ lam_n)
    (τ_n : ℝ≥0) (T_hold : ℕ → ℕ → Ω → ℝ≥0) (k : ℕ) (ω : Ω) :
    0 ≤ evictionCycleCost cf ca b_n lam_n τ_n T_hold k ω := by
  rw [evictionCycleCost_def]
  have hnn := holdingArrivalAgeSum_nonneg (T_hold k) τ_n ω
  positivity

/-- Measurability of the `k`-th eviction-cycle cost
`evictionCycleCost cf ca b_n lam_n τ_n T_hold k` given measurable holding-phase interarrivals. -/
@[fun_prop]
theorem measurable_evictionCycleCost {Ω : Type*} [MeasurableSpace Ω] (cf ca b_n lam_n : ℝ)
    (τ_n : ℝ≥0) {T_hold : ℕ → ℕ → Ω → ℝ≥0} (hT : ∀ k j, Measurable (T_hold k j)) (k : ℕ) :
    Measurable (evictionCycleCost cf ca b_n lam_n τ_n T_hold k) :=
  (measurable_const.mul (measurable_holdingArrivalAgeSum (hT k) τ_n)).add measurable_const

/-- Mean cost of an eviction renewal cycle under rate-`r` (`0 < r`) exponential holding-phase
request interarrivals equals `(1 / 2) * ca * lam_n * r * τ_n ^ 2 + b_n * cf`. -/
theorem integral_evictionCycleCost_of_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (cf ca b_n lam_n : ℝ) (τ_n : ℝ≥0) {T_hold : ℕ → ℕ → Ω → ℝ≥0} {r : ℝ} (hr : 0 < r)
    (hT0 : ∀ j, Measurable (T_hold 0 j)) (hindep0 : iIndepFun (T_hold 0) P)
    (hlaw0 : ∀ j, HasLaw (fun ω ↦ (T_hold 0 j ω : ℝ)) (expMeasure r) P) :
    ∫ ω, evictionCycleCost cf ca b_n lam_n τ_n T_hold 0 ω ∂P =
      (1 / 2) * ca * lam_n * r * (τ_n : ℝ) ^ 2 + b_n * cf := by
  have := hindep0.isProbabilityMeasure
  have hlaw0' (j : ℕ) :
      HasLaw (fun ω ↦ (T_hold 0 j ω : ℝ)) (expMeasure (Real.toNNReal r : ℝ)) P := by
    rw [Real.coe_toNNReal r hr.le]; exact hlaw0 j
  have hint_age := integrable_holdingArrivalAgeSum_of_expMeasure hT0 hindep0 hlaw0' τ_n
  have hfun : evictionCycleCost cf ca b_n lam_n τ_n T_hold 0 =
      fun ω ↦ (ca * lam_n) * holdingArrivalAgeSum (T_hold 0) τ_n ω + b_n * cf := rfl
  rw [hfun, integral_add (hint_age.const_mul _) (integrable_const _), integral_const_mul,
    integral_holdingArrivalAgeSum_of_expMeasure hT0 hindep0 hlaw0' τ_n,
    Real.coe_toNNReal r hr.le, integral_const, probReal_univ, one_smul]
  ring

/-- Deterministic size-weighted occupied cache space-time `b_n * τ_n` per completed cycle. -/
def evictionCycleOccupancy (b_n : ℝ) (τ_n : ℝ≥0) : ℝ := b_n * (τ_n : ℝ)

/-- Definitional equation for `evictionCycleOccupancy`. -/
theorem evictionCycleOccupancy_def (b_n : ℝ) (τ_n : ℝ≥0) :
    evictionCycleOccupancy b_n τ_n = b_n * (τ_n : ℝ) := (rfl)

@[simp, grind =]
theorem evictionCycleOccupancy_zero_timer (b_n : ℝ) : evictionCycleOccupancy b_n 0 = 0 := by
  simp [evictionCycleOccupancy_def]

/-- Nonnegativity of `evictionCycleOccupancy` for nonnegative item size `b_n`. -/
theorem evictionCycleOccupancy_nonneg {b_n : ℝ} (hb : 0 ≤ b_n) (τ_n : ℝ≥0) :
    0 ≤ evictionCycleOccupancy b_n τ_n :=
  mul_nonneg hb τ_n.coe_nonneg

/-- Continuous-time size-weighted occupied cache space-time of an item up to horizon `T : ℝ≥0`,
summing `b_n * τ_n` over all completed renewal cycles plus `b_n * min elapsed_cur τ_n` accrued in
the straddling cycle at epoch `T`. -/
def continuousOccupiedSpaceTime {Ω : Type*} (b_n : ℝ) (τ_n : ℝ≥0) (W : ℕ → Ω → ℝ≥0)
    (T : ℝ≥0) (ω : Ω) : ℝ :=
  completedRenewalReward (evictionCycleLength τ_n W)
    (fun _ _ ↦ evictionCycleOccupancy b_n τ_n) T ω +
    b_n * min ((T - arrival (evictionCycleLength τ_n W)
      (renewalCountNat (evictionCycleLength τ_n W) T ω) ω : ℝ≥0) : ℝ) (τ_n : ℝ)

/-- Definitional equation for `continuousOccupiedSpaceTime`. -/
theorem continuousOccupiedSpaceTime_def {Ω : Type*} (b_n : ℝ) (τ_n : ℝ≥0) (W : ℕ → Ω → ℝ≥0)
    (T : ℝ≥0) (ω : Ω) :
    continuousOccupiedSpaceTime b_n τ_n W T ω =
      completedRenewalReward (evictionCycleLength τ_n W)
        (fun _ _ ↦ evictionCycleOccupancy b_n τ_n) T ω +
        b_n * min ((T - arrival (evictionCycleLength τ_n W)
          (renewalCountNat (evictionCycleLength τ_n W) T ω) ω : ℝ≥0) : ℝ) (τ_n : ℝ) := (rfl)

@[simp, grind =]
theorem continuousOccupiedSpaceTime_zero_of_pos {Ω : Type*} (b_n : ℝ) (τ_n : ℝ≥0)
    {W : ℕ → Ω → ℝ≥0} {ω : Ω} (h0 : 0 < evictionCycleLength τ_n W 0 ω) :
    continuousOccupiedSpaceTime b_n τ_n W 0 ω = 0 := by
  simp [continuousOccupiedSpaceTime_def, completedRenewalReward_zero_of_pos h0]

/-- Pathwise lower renewal-reward bound for `continuousOccupiedSpaceTime` when `0 ≤ b_n`. -/
theorem completedRenewalReward_le_continuousOccupiedSpaceTime {Ω : Type*} {b_n : ℝ}
    (hb : 0 ≤ b_n) (τ_n : ℝ≥0) (W : ℕ → Ω → ℝ≥0) (T : ℝ≥0) (ω : Ω) :
    completedRenewalReward (evictionCycleLength τ_n W)
      (fun _ _ ↦ evictionCycleOccupancy b_n τ_n) T ω ≤
      continuousOccupiedSpaceTime b_n τ_n W T ω := by
  rw [continuousOccupiedSpaceTime_def]
  linarith [mul_nonneg hb (le_min (NNReal.coe_nonneg (T - arrival (evictionCycleLength τ_n W)
    (renewalCountNat (evictionCycleLength τ_n W) T ω) ω)) τ_n.coe_nonneg)]

/-- Pathwise upper renewal-reward bound for `continuousOccupiedSpaceTime` when `0 ≤ b_n`. -/
theorem continuousOccupiedSpaceTime_le_inclusiveRenewalReward {Ω : Type*} {b_n : ℝ}
    (hb : 0 ≤ b_n) (τ_n : ℝ≥0) (W : ℕ → Ω → ℝ≥0) (T : ℝ≥0) (ω : Ω) :
    continuousOccupiedSpaceTime b_n τ_n W T ω ≤
      inclusiveRenewalReward (evictionCycleLength τ_n W)
        (fun _ _ ↦ evictionCycleOccupancy b_n τ_n) T ω := by
  rw [continuousOccupiedSpaceTime_def, inclusiveRenewalReward_eq_add, evictionCycleOccupancy_def]
  linarith [mul_le_mul_of_nonneg_left (min_le_right ((T - arrival (evictionCycleLength τ_n W)
    (renewalCountNat (evictionCycleLength τ_n W) T ω) ω : ℝ≥0) : ℝ) (τ_n : ℝ)) hb]

private lemma measurable_elapsedInCurrentCycle {Ω : Type*} [MeasurableSpace Ω]
    {C : ℕ → Ω → ℝ≥0} (hC : ∀ k, Measurable (C k)) (T : ℝ≥0) :
    Measurable fun ω ↦ T - arrival C (renewalCountNat C T ω) ω :=
  measurable_const.sub
    ((measurable_pi_iff.2 (measurable_arrival hC)).eval_index (measurable_renewalCountNat hC T))

/-- Measurability of the continuous-time size-weighted occupied space-time
`continuousOccupiedSpaceTime b_n τ_n W T` at horizon `T : ℝ≥0`. -/
@[fun_prop]
theorem measurable_continuousOccupiedSpaceTime {Ω : Type*} [MeasurableSpace Ω] (b_n : ℝ)
    (τ_n : ℝ≥0) {W : ℕ → Ω → ℝ≥0} (hW : ∀ k, Measurable (W k)) (T : ℝ≥0) :
    Measurable (continuousOccupiedSpaceTime b_n τ_n W T) := by
  have hC := measurable_evictionCycleLength τ_n hW
  exact (measurable_completedRenewalReward hC (fun _ ↦ measurable_const) T).add
    (measurable_const.mul
      ((measurable_coe_nnreal_real.comp (measurable_elapsedInCurrentCycle hC T)).min
        measurable_const))

/-- Continuous-time cumulative fetching and holding-phase version-aging cost of an item up to
horizon `T : ℝ≥0`, summing `evictionCycleCost` over all completed renewal cycles plus the
in-progress holding-phase aging cost up to `min elapsed_cur τ_n` in the straddling cycle. -/
def continuousEvictionCost {Ω : Type*} (cf ca b_n lam_n : ℝ) (τ_n : ℝ≥0)
    (T_hold : ℕ → ℕ → Ω → ℝ≥0) (W : ℕ → Ω → ℝ≥0) (T : ℝ≥0) (ω : Ω) : ℝ :=
  completedRenewalReward (evictionCycleLength τ_n W)
    (evictionCycleCost cf ca b_n lam_n τ_n T_hold) T ω +
    ca * lam_n * holdingArrivalAgeSum
      (T_hold (renewalCountNat (evictionCycleLength τ_n W) T ω))
      (min (T - arrival (evictionCycleLength τ_n W)
        (renewalCountNat (evictionCycleLength τ_n W) T ω) ω) τ_n) ω

/-- Definitional equation for `continuousEvictionCost`. -/
theorem continuousEvictionCost_def {Ω : Type*} (cf ca b_n lam_n : ℝ) (τ_n : ℝ≥0)
    (T_hold : ℕ → ℕ → Ω → ℝ≥0) (W : ℕ → Ω → ℝ≥0) (T : ℝ≥0) (ω : Ω) :
    continuousEvictionCost cf ca b_n lam_n τ_n T_hold W T ω =
      completedRenewalReward (evictionCycleLength τ_n W)
        (evictionCycleCost cf ca b_n lam_n τ_n T_hold) T ω +
        ca * lam_n * holdingArrivalAgeSum
          (T_hold (renewalCountNat (evictionCycleLength τ_n W) T ω))
          (min (T - arrival (evictionCycleLength τ_n W)
            (renewalCountNat (evictionCycleLength τ_n W) T ω) ω) τ_n) ω := (rfl)

@[simp, grind =]
theorem continuousEvictionCost_zero_of_pos {Ω : Type*} (cf ca b_n lam_n : ℝ) (τ_n : ℝ≥0)
    (T_hold : ℕ → ℕ → Ω → ℝ≥0) {W : ℕ → Ω → ℝ≥0} {ω : Ω}
    (h0 : 0 < evictionCycleLength τ_n W 0 ω) :
    continuousEvictionCost cf ca b_n lam_n τ_n T_hold W 0 ω = 0 := by
  simp [continuousEvictionCost_def, completedRenewalReward_zero_of_pos h0]

/-- Pathwise lower renewal-reward bound for `continuousEvictionCost` when `0 ≤ ca` and
`0 ≤ lam_n`. -/
theorem completedRenewalReward_le_continuousEvictionCost {Ω : Type*} {ca lam_n : ℝ}
    (cf b_n : ℝ) (hca : 0 ≤ ca) (hlam : 0 ≤ lam_n) (τ_n : ℝ≥0)
    (T_hold : ℕ → ℕ → Ω → ℝ≥0) (W : ℕ → Ω → ℝ≥0) (T : ℝ≥0) (ω : Ω) :
    completedRenewalReward (evictionCycleLength τ_n W)
      (evictionCycleCost cf ca b_n lam_n τ_n T_hold) T ω ≤
      continuousEvictionCost cf ca b_n lam_n τ_n T_hold W T ω := by
  rw [continuousEvictionCost_def]
  linarith [mul_nonneg (mul_nonneg hca hlam) (holdingArrivalAgeSum_nonneg
    (T_hold (renewalCountNat (evictionCycleLength τ_n W) T ω))
    (min (T - arrival (evictionCycleLength τ_n W)
      (renewalCountNat (evictionCycleLength τ_n W) T ω) ω) τ_n) ω)]

/-- Pathwise upper renewal-reward bound for `continuousEvictionCost` for nonnegative parameters. -/
theorem continuousEvictionCost_le_inclusiveRenewalReward {Ω : Type*} {cf ca b_n lam_n : ℝ}
    (hcf : 0 ≤ cf) (hca : 0 ≤ ca) (hb : 0 ≤ b_n) (hlam : 0 ≤ lam_n) (τ_n : ℝ≥0)
    (T_hold : ℕ → ℕ → Ω → ℝ≥0) (W : ℕ → Ω → ℝ≥0) (T : ℝ≥0) (ω : Ω) :
    continuousEvictionCost cf ca b_n lam_n τ_n T_hold W T ω ≤
      inclusiveRenewalReward (evictionCycleLength τ_n W)
        (evictionCycleCost cf ca b_n lam_n τ_n T_hold) T ω := by
  rw [continuousEvictionCost_def, inclusiveRenewalReward_eq_add, evictionCycleCost_def]
  have hmono := monotone_holdingArrivalAgeSum
    (T_hold (renewalCountNat (evictionCycleLength τ_n W) T ω)) ω
    (min_le_right (T - arrival (evictionCycleLength τ_n W)
      (renewalCountNat (evictionCycleLength τ_n W) T ω) ω) τ_n)
  linarith [mul_le_mul_of_nonneg_left hmono (mul_nonneg hca hlam), mul_nonneg hb hcf]

/-- Measurability of the continuous-time cumulative eviction cost
`continuousEvictionCost cf ca b_n lam_n τ_n T_hold W T` at horizon `T : ℝ≥0`. -/
@[fun_prop]
theorem measurable_continuousEvictionCost {Ω : Type*} [MeasurableSpace Ω]
    (cf ca b_n lam_n : ℝ) (τ_n : ℝ≥0) {T_hold : ℕ → ℕ → Ω → ℝ≥0} {W : ℕ → Ω → ℝ≥0}
    (hT : ∀ k j, Measurable (T_hold k j)) (hW : ∀ k, Measurable (W k)) (T : ℝ≥0) :
    Measurable (continuousEvictionCost cf ca b_n lam_n τ_n T_hold W T) := by
  have hC := measurable_evictionCycleLength τ_n hW
  have hR := measurable_evictionCycleCost cf ca b_n lam_n τ_n hT
  let s : Ω → ℝ≥0 := fun ω ↦ min (T - arrival (evictionCycleLength τ_n W)
    (renewalCountNat (evictionCycleLength τ_n W) T ω) ω) τ_n
  have hs : Measurable s := (measurable_elapsedInCurrentCycle hC T).min measurable_const
  have hg (k : ℕ) : Measurable fun p : ℝ≥0 × Ω ↦ holdingArrivalAgeSum (T_hold k) p.1 p.2 := by
    have hsum : Measurable fun (p : ℝ≥0 × Ω) (n : ℕ) ↦
        ∑ j ∈ Finset.range n, (arrival (T_hold k) (j + 1) p.2 : ℝ) :=
      measurable_pi_iff.2 fun n ↦ Finset.measurable_sum _ fun j _ ↦
        measurable_coe_nnreal_real.comp ((measurable_arrival (hT k) (j + 1)).comp measurable_snd)
    exact hsum.eval_index (measurable_uncurry_renewalCountNat (hT k))
  have hfamily : Measurable fun ω (k : ℕ) ↦ holdingArrivalAgeSum (T_hold k) (s ω) ω :=
    measurable_pi_iff.2 fun k ↦ (hg k).comp (hs.prodMk measurable_id)
  exact (measurable_completedRenewalReward hC hR T).add
    (measurable_const.mul (hfamily.eval_index (measurable_renewalCountNat hC T)))

private lemma identDistrib_evictionCycleLength {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (τ_n : ℝ≥0) {W : ℕ → Ω → ℝ≥0} {r : ℝ}
    (hW_law : ∀ k, HasLaw (fun ω ↦ (W k ω : ℝ)) (expMeasure r) P) (k : ℕ) :
    IdentDistrib (evictionCycleLength τ_n W k) (evictionCycleLength τ_n W 0) P P :=
  ((hW_law k).identDistrib_nnreal (hW_law 0)).comp (measurable_const.add measurable_id)

private lemma measure_evictionCycleLength_eq_zero_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (τ_n : ℝ≥0) {W : ℕ → Ω → ℝ≥0} {r : ℝ}
    (hW_law0 : HasLaw (fun ω ↦ (W 0 ω : ℝ)) (expMeasure r) P) :
    P {ω | evictionCycleLength τ_n W 0 ω = 0} < 1 := by
  refine (measure_mono fun ω hω ↦ ?_).trans_lt (measure_eq_zero_lt_one_of_hasLaw_expMeasure hW_law0)
  simp only [mem_ofPred_eq, evictionCycleLength_def, add_eq_zero] at hω ⊢
  exact hω.2

private lemma integrable_evictionCycleLength {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (τ_n : ℝ≥0) {W : ℕ → Ω → ℝ≥0} {r : ℝ} (hr : 0 < r)
    (hW_law0 : HasLaw (fun ω ↦ (W 0 ω : ℝ)) (expMeasure r) P) :
    Integrable (fun ω ↦ (evictionCycleLength τ_n W 0 ω : ℝ)) P := by
  have := isProbabilityMeasure_expMeasure hr
  have := hW_law0.isProbabilityMeasure
  exact ((integrable_const (τ_n : ℝ)).add (integrable_of_hasLaw_expMeasure_real hr hW_law0)).congr
    (Eventually.of_forall fun ω ↦ by simp [evictionCycleLength_def])

private lemma identDistrib_evictionCycleCost {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (cf ca b_n lam_n : ℝ) (τ_n : ℝ≥0) {T_hold : ℕ → ℕ → Ω → ℝ≥0} {r : ℝ}
    (hT_meas : ∀ k j, Measurable (T_hold k j)) (hT_indep : ∀ k, iIndepFun (T_hold k) P)
    (hT_law : ∀ k j, HasLaw (fun ω ↦ (T_hold k j ω : ℝ)) (expMeasure r) P) (k : ℕ) :
    IdentDistrib (evictionCycleCost cf ca b_n lam_n τ_n T_hold k)
      (evictionCycleCost cf ca b_n lam_n τ_n T_hold 0) P P := by
  let U (m : ℕ) (ω : Ω) : ℕ → ℝ≥0 := fun j ↦ T_hold m j ω
  have hU_meas (m : ℕ) : Measurable (U m) := measurable_pi_iff.2 (hT_meas m)
  have hmap_eq (m : ℕ) : P.map (U m) = Measure.infinitePi fun _ : ℕ ↦ P.map (T_hold 0 0) := by
    rw [(hT_indep m).map_fun_eq_infinitePi_map (hT_meas m)]
    congr 1; funext j; exact ((hT_law m j).identDistrib_nnreal (hT_law 0 0)).map_eq
  have hidU : IdentDistrib (U k) (U 0) P P :=
    ⟨(hU_meas k).aemeasurable, (hU_meas 0).aemeasurable, (hmap_eq k).trans (hmap_eq 0).symm⟩
  let φ : (ℕ → ℝ≥0) → ℝ := fun u ↦
    ca * lam_n * holdingArrivalAgeSum (fun j (v : ℕ → ℝ≥0) ↦ v j) τ_n u + b_n * cf
  have hφ : Measurable φ :=
    (measurable_const.mul (measurable_holdingArrivalAgeSum measurable_pi_apply τ_n)).add
      measurable_const
  have hcomp (m : ℕ) : φ ∘ U m = evictionCycleCost cf ca b_n lam_n τ_n T_hold m := funext fun ω ↦ by
    dsimp only [Function.comp_apply, φ, U]
    rw [(holdingArrivalAgeSum_comp (fun j (v : ℕ → ℝ≥0) ↦ v j) (fun ω' j ↦ T_hold m j ω') τ_n
      ω).symm, evictionCycleCost_def]
  simpa only [hcomp] using hidU.comp hφ

private lemma iIndepFun_cycle_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (cf ca b_n lam_n : ℝ) (τ_n : ℝ≥0) {T_hold : ℕ → ℕ → Ω → ℝ≥0} {W : ℕ → Ω → ℝ≥0}
    (hcycle_indep : iIndepFun (fun k ω ↦ (fun j ↦ T_hold k j ω, W k ω)) P) :
    iIndepFun (fun k ω ↦ (evictionCycleLength τ_n W k ω,
      evictionCycleCost cf ca b_n lam_n τ_n T_hold k ω)) P := by
  let ψ : (ℕ → ℝ≥0) × ℝ≥0 → ℝ≥0 × ℝ := fun q ↦
    (τ_n + q.2, ca * lam_n * holdingArrivalAgeSum (fun j (v : ℕ → ℝ≥0) ↦ v j) τ_n q.1 + b_n * cf)
  have hψ : Measurable ψ := (measurable_const.add measurable_snd).prodMk
    ((measurable_const.mul
      ((measurable_holdingArrivalAgeSum measurable_pi_apply τ_n).comp measurable_fst)).add
      measurable_const)
  refine (hcycle_indep.comp (fun _ ↦ ψ) (fun _ ↦ hψ)).congr fun k ↦ Eventually.of_forall fun ω ↦ ?_
  dsimp only [Function.comp_apply, ψ]
  rw [(holdingArrivalAgeSum_comp (fun j (v : ℕ → ℝ≥0) ↦ v j) (fun ω' j ↦ T_hold k j ω') τ_n
    ω).symm, evictionCycleLength_def, evictionCycleCost_def]

private lemma integrable_continuousOccupiedSpaceTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {β b_n p_n : ℝ} (hb : 0 ≤ b_n) (τ_n : ℝ≥0) {W : ℕ → Ω → ℝ≥0}
    (hW_meas : ∀ k, Measurable (W k)) (hW_indep : iIndepFun W P)
    (hW_law : ∀ k, HasLaw (fun ω ↦ (W k ω : ℝ)) (expMeasure (β * p_n)) P) (T : ℝ≥0) :
    Integrable (continuousOccupiedSpaceTime b_n τ_n W T) P := by
  have := hW_indep.isProbabilityMeasure
  have hindep_occ : iIndepFun (fun k ω ↦
      (evictionCycleLength τ_n W k ω, evictionCycleOccupancy b_n τ_n)) P :=
    hW_indep.comp (fun _ w ↦ (τ_n + w, evictionCycleOccupancy b_n τ_n))
      fun _ ↦ (measurable_const.add measurable_id).prodMk measurable_const
  exact integrable_of_sandwiched_renewalReward
    (measurable_evictionCycleLength τ_n hW_meas) (fun _ ↦ measurable_const) hindep_occ
    (identDistrib_evictionCycleLength τ_n hW_law)
    (fun _ ↦ IdentDistrib.refl measurable_const.aemeasurable)
    (measure_evictionCycleLength_eq_zero_lt_one τ_n (hW_law 0))
    (integrable_const _) (fun _ _ ↦ evictionCycleOccupancy_nonneg hb τ_n) T
    (measurable_continuousOccupiedSpaceTime b_n τ_n hW_meas T).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦
      ⟨completedRenewalReward_le_continuousOccupiedSpaceTime hb τ_n W T ω,
        continuousOccupiedSpaceTime_le_inclusiveRenewalReward hb τ_n W T ω⟩)

/-- **Single-Item Almost-Sure Average Cache Occupancy Convergence.**
Under independent exponential post-eviction waiting times `W` of rate `β * p_n`,
`continuousOccupiedSpaceTime b_n τ_n W T ω / T` converges almost surely to
`evictionItemOccupancy β b_n p_n τ_n` as `T → ∞`. -/
theorem ae_tendsto_continuousOccupiedSpaceTime_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β b_n p_n : ℝ}
    (hβ : 0 < β) (hb : 0 ≤ b_n) (hp : 0 < p_n) (τ_n : ℝ≥0) {W : ℕ → Ω → ℝ≥0}
    (hW_indep : iIndepFun W P)
    (hW_law : ∀ k, HasLaw (fun ω ↦ (W k ω : ℝ)) (expMeasure (β * p_n)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun T : ℝ≥0 ↦ continuousOccupiedSpaceTime b_n τ_n W T ω / (T : ℝ))
      atTop (𝓝 (evictionItemOccupancy β b_n p_n (τ_n : ℝ))) := by
  have hr : 0 < β * p_n := mul_pos hβ hp
  have hiC : iIndepFun (evictionCycleLength τ_n W) P :=
    hW_indep.comp (fun _ w ↦ τ_n + w) fun _ ↦ measurable_const.add measurable_id
  let R_occ : ℕ → Ω → ℝ := fun _ _ ↦ evictionCycleOccupancy b_n τ_n
  have hiR : iIndepFun R_occ P :=
    hW_indep.comp (fun _ _ ↦ evictionCycleOccupancy b_n τ_n) fun _ ↦ measurable_const
  have hlim := ae_tendsto_sandwiched_renewalReward_div
    (fun _ _ hij ↦ hiC.indepFun hij) (identDistrib_evictionCycleLength τ_n hW_law)
    (measure_evictionCycleLength_eq_zero_lt_one τ_n (hW_law 0))
    (integrable_evictionCycleLength τ_n hr (hW_law 0))
    (fun _ _ hij ↦ hiR.indepFun hij) (fun _ ↦ IdentDistrib.refl measurable_const.aemeasurable)
    (integrable_const _) (Eventually.of_forall fun ω T ↦
      ⟨completedRenewalReward_le_continuousOccupiedSpaceTime hb τ_n W T ω,
        continuousOccupiedSpaceTime_le_inclusiveRenewalReward hb τ_n W T ω⟩)
  have hval : (∫ ω, R_occ 0 ω ∂P) / (∫ ω, (evictionCycleLength τ_n W 0 ω : ℝ) ∂P) =
      evictionItemOccupancy β b_n p_n (τ_n : ℝ) := by
    rw [integral_const, probReal_univ, one_smul, evictionCycleOccupancy_def,
      integral_evictionCycleLength_of_expMeasure τ_n hr (hW_law 0), evictionItemOccupancy_def]
    have hd₁ : 0 < 1 + β * p_n * (τ_n : ℝ) := by positivity
    have hd₂ : 0 < β * p_n * (τ_n : ℝ) + 1 := by linarith
    field_simp [hr.ne', hd₁.ne', hd₂.ne']; ring
  exact hval ▸ hlim

/-- **Single-Item Expected Average Cache Occupancy Convergence.**
Under independent exponential post-eviction waiting times `W` of rate `β * p_n`,
`(∫ ω, continuousOccupiedSpaceTime b_n τ_n W T ω ∂P) / T` converges to
`evictionItemOccupancy β b_n p_n τ_n` as `T → ∞`. -/
theorem tendsto_integral_continuousOccupiedSpaceTime_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {β b_n p_n : ℝ} (hβ : 0 < β) (hb : 0 ≤ b_n) (hp : 0 < p_n)
    (τ_n : ℝ≥0) {W : ℕ → Ω → ℝ≥0} (hW_meas : ∀ k, Measurable (W k)) (hW_indep : iIndepFun W P)
    (hW_law : ∀ k, HasLaw (fun ω ↦ (W k ω : ℝ)) (expMeasure (β * p_n)) P) :
    Tendsto (fun T : ℝ≥0 ↦ (∫ ω, continuousOccupiedSpaceTime b_n τ_n W T ω ∂P) / (T : ℝ))
      atTop (𝓝 (evictionItemOccupancy β b_n p_n (τ_n : ℝ))) := by
  have := hW_indep.isProbabilityMeasure
  have hr : 0 < β * p_n := mul_pos hβ hp
  have hindep_occ : iIndepFun (fun k ω ↦
      (evictionCycleLength τ_n W k ω, evictionCycleOccupancy b_n τ_n)) P :=
    hW_indep.comp (fun _ w ↦ (τ_n + w, evictionCycleOccupancy b_n τ_n))
      fun _ ↦ (measurable_const.add measurable_id).prodMk measurable_const
  have hlim := tendsto_integral_sandwiched_renewalReward_div
    (R := fun _ _ ↦ evictionCycleOccupancy b_n τ_n)
    (measurable_evictionCycleLength τ_n hW_meas) (fun _ ↦ measurable_const) hindep_occ
    (identDistrib_evictionCycleLength τ_n hW_law)
    (fun _ ↦ IdentDistrib.refl measurable_const.aemeasurable)
    (measure_evictionCycleLength_eq_zero_lt_one τ_n (hW_law 0))
    (integrable_evictionCycleLength τ_n hr (hW_law 0))
    (integrable_const _) (fun _ _ ↦ evictionCycleOccupancy_nonneg hb τ_n)
    (fun T ↦ (measurable_continuousOccupiedSpaceTime b_n τ_n hW_meas T).aestronglyMeasurable)
    (Eventually.of_forall fun ω T ↦
      ⟨completedRenewalReward_le_continuousOccupiedSpaceTime hb τ_n W T ω,
        continuousOccupiedSpaceTime_le_inclusiveRenewalReward hb τ_n W T ω⟩)
  convert hlim using 2
  rw [integral_const, probReal_univ, one_smul, evictionCycleOccupancy_def,
    integral_evictionCycleLength_of_expMeasure τ_n hr (hW_law 0), evictionItemOccupancy_def]
  have hd₁ : 0 < 1 + β * p_n * (τ_n : ℝ) := by positivity
  have hd₂ : 0 < β * p_n * (τ_n : ℝ) + 1 := by linarith
  field_simp [hr.ne', hd₁.ne', hd₂.ne']; ring

private lemma integrable_evictionCycleCost_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (cf ca b_n lam_n : ℝ) (τ_n : ℝ≥0) {T_hold : ℕ → ℕ → Ω → ℝ≥0} {r : ℝ} (hr : 0 < r)
    (hT0 : ∀ j, Measurable (T_hold 0 j)) (hindep0 : iIndepFun (T_hold 0) P)
    (hlaw0 : ∀ j, HasLaw (fun ω ↦ (T_hold 0 j ω : ℝ)) (expMeasure r) P) :
    Integrable (evictionCycleCost cf ca b_n lam_n τ_n T_hold 0) P := by
  have := hindep0.isProbabilityMeasure
  have hlaw0' (j : ℕ) :
      HasLaw (fun ω ↦ (T_hold 0 j ω : ℝ)) (expMeasure (Real.toNNReal r : ℝ)) P := by
    rw [Real.coe_toNNReal r hr.le]; exact hlaw0 j
  exact ((integrable_holdingArrivalAgeSum_of_expMeasure hT0 hindep0 hlaw0' τ_n).const_mul
    (ca * lam_n)).add (integrable_const (b_n * cf))

private lemma integrable_continuousEvictionCost {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β cf ca b_n p_n lam_n : ℝ} (hβ : 0 < β) (hcf : 0 ≤ cf) (hca : 0 ≤ ca) (hb : 0 ≤ b_n)
    (hp : 0 < p_n) (hlam : 0 ≤ lam_n) (τ_n : ℝ≥0)
    {T_hold : ℕ → ℕ → Ω → ℝ≥0} {W : ℕ → Ω → ℝ≥0}
    (hT_meas : ∀ k j, Measurable (T_hold k j)) (hW_meas : ∀ k, Measurable (W k))
    (hT_indep : ∀ k, iIndepFun (T_hold k) P)
    (hcycle_indep : iIndepFun (fun k ω ↦ (fun j ↦ T_hold k j ω, W k ω)) P)
    (hT_law : ∀ k j, HasLaw (fun ω ↦ (T_hold k j ω : ℝ)) (expMeasure (β * p_n)) P)
    (hW_law : ∀ k, HasLaw (fun ω ↦ (W k ω : ℝ)) (expMeasure (β * p_n)) P) (T : ℝ≥0) :
    Integrable (continuousEvictionCost cf ca b_n lam_n τ_n T_hold W T) P :=
  integrable_of_sandwiched_renewalReward
    (measurable_evictionCycleLength τ_n hW_meas)
    (measurable_evictionCycleCost cf ca b_n lam_n τ_n hT_meas)
    (iIndepFun_cycle_pair cf ca b_n lam_n τ_n hcycle_indep)
    (identDistrib_evictionCycleLength τ_n hW_law)
    (identDistrib_evictionCycleCost cf ca b_n lam_n τ_n hT_meas hT_indep hT_law)
    (measure_evictionCycleLength_eq_zero_lt_one τ_n (hW_law 0))
    (integrable_evictionCycleCost_zero cf ca b_n lam_n τ_n (mul_pos hβ hp)
      (hT_meas 0) (hT_indep 0) (hT_law 0))
    (fun k ω ↦ evictionCycleCost_nonneg hcf hca hb hlam τ_n T_hold k ω) T
    (measurable_continuousEvictionCost cf ca b_n lam_n τ_n hT_meas hW_meas T).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦
      ⟨completedRenewalReward_le_continuousEvictionCost cf b_n hca hlam τ_n T_hold W T ω,
        continuousEvictionCost_le_inclusiveRenewalReward hcf hca hb hlam τ_n T_hold W T ω⟩)

/-- **Single-Item Almost-Sure Average Eviction Cost Convergence.**
Under independent renewal cycles with rate-`β * p_n` exponential holding-phase request
interarrivals `T_hold` and post-eviction waiting times `W`,
`continuousEvictionCost cf ca b_n lam_n τ_n T_hold W T ω / T` converges almost surely to
`evictionItemCost β cf ca b_n p_n lam_n τ_n` as `T → ∞`. -/
theorem ae_tendsto_continuousEvictionCost_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β cf ca b_n p_n lam_n : ℝ}
    (hβ : 0 < β) (hcf : 0 ≤ cf) (hca : 0 ≤ ca) (hb : 0 ≤ b_n) (hp : 0 < p_n)
    (hlam : 0 ≤ lam_n) (τ_n : ℝ≥0) {T_hold : ℕ → ℕ → Ω → ℝ≥0} {W : ℕ → Ω → ℝ≥0}
    (hT_meas : ∀ k j, Measurable (T_hold k j)) (hT_indep : ∀ k, iIndepFun (T_hold k) P)
    (hcycle_indep : iIndepFun (fun k ω ↦ (fun j ↦ T_hold k j ω, W k ω)) P)
    (hT_law : ∀ k j, HasLaw (fun ω ↦ (T_hold k j ω : ℝ)) (expMeasure (β * p_n)) P)
    (hW_law : ∀ k, HasLaw (fun ω ↦ (W k ω : ℝ)) (expMeasure (β * p_n)) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun T : ℝ≥0 ↦ continuousEvictionCost cf ca b_n lam_n τ_n T_hold W T ω / (T : ℝ))
      atTop (𝓝 (evictionItemCost β cf ca b_n p_n lam_n (τ_n : ℝ))) := by
  have hr : 0 < β * p_n := mul_pos hβ hp
  have hindep_pair := iIndepFun_cycle_pair cf ca b_n lam_n τ_n hcycle_indep
  have hiC : iIndepFun (evictionCycleLength τ_n W) P :=
    hindep_pair.comp (fun _ ↦ Prod.fst) fun _ ↦ measurable_fst
  have hiR : iIndepFun (evictionCycleCost cf ca b_n lam_n τ_n T_hold) P :=
    hindep_pair.comp (fun _ ↦ Prod.snd) fun _ ↦ measurable_snd
  have hlim := ae_tendsto_sandwiched_renewalReward_div
    (fun _ _ hij ↦ hiC.indepFun hij) (identDistrib_evictionCycleLength τ_n hW_law)
    (measure_evictionCycleLength_eq_zero_lt_one τ_n (hW_law 0))
    (integrable_evictionCycleLength τ_n hr (hW_law 0))
    (fun _ _ hij ↦ hiR.indepFun hij)
    (identDistrib_evictionCycleCost cf ca b_n lam_n τ_n hT_meas hT_indep hT_law)
    (integrable_evictionCycleCost_zero cf ca b_n lam_n τ_n hr
      (hT_meas 0) (hT_indep 0) (hT_law 0))
    (Eventually.of_forall fun ω T ↦
      ⟨completedRenewalReward_le_continuousEvictionCost cf b_n hca hlam τ_n T_hold W T ω,
        continuousEvictionCost_le_inclusiveRenewalReward hcf hca hb hlam τ_n T_hold W T ω⟩)
  have hval : (∫ ω, evictionCycleCost cf ca b_n lam_n τ_n T_hold 0 ω ∂P) /
      (∫ ω, (evictionCycleLength τ_n W 0 ω : ℝ) ∂P) =
      evictionItemCost β cf ca b_n p_n lam_n (τ_n : ℝ) := by
    rw [integral_evictionCycleCost_of_expMeasure cf ca b_n lam_n τ_n hr
        (hT_meas 0) (hT_indep 0) (hT_law 0),
      integral_evictionCycleLength_of_expMeasure τ_n hr (hW_law 0), evictionItemCost_def]
    have hd : 0 < 1 + β * p_n * (τ_n : ℝ) := by positivity
    field_simp [hr.ne', hd.ne']
  rwa [hval] at hlim

/-- **Single-Item Expected Average Eviction Cost Convergence.**
Under independent renewal cycles with rate-`β * p_n` exponential holding-phase request
interarrivals `T_hold` and post-eviction waiting times `W`,
`(∫ ω, continuousEvictionCost cf ca b_n lam_n τ_n T_hold W T ω ∂P) / T` converges to
`evictionItemCost β cf ca b_n p_n lam_n τ_n` as `T → ∞`. -/
theorem tendsto_integral_continuousEvictionCost_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {β cf ca b_n p_n lam_n : ℝ}
    (hβ : 0 < β) (hcf : 0 ≤ cf) (hca : 0 ≤ ca) (hb : 0 ≤ b_n) (hp : 0 < p_n)
    (hlam : 0 ≤ lam_n) (τ_n : ℝ≥0) {T_hold : ℕ → ℕ → Ω → ℝ≥0} {W : ℕ → Ω → ℝ≥0}
    (hT_meas : ∀ k j, Measurable (T_hold k j)) (hW_meas : ∀ k, Measurable (W k))
    (hT_indep : ∀ k, iIndepFun (T_hold k) P)
    (hcycle_indep : iIndepFun (fun k ω ↦ (fun j ↦ T_hold k j ω, W k ω)) P)
    (hT_law : ∀ k j, HasLaw (fun ω ↦ (T_hold k j ω : ℝ)) (expMeasure (β * p_n)) P)
    (hW_law : ∀ k, HasLaw (fun ω ↦ (W k ω : ℝ)) (expMeasure (β * p_n)) P) :
    Tendsto (fun T : ℝ≥0 ↦
      (∫ ω, continuousEvictionCost cf ca b_n lam_n τ_n T_hold W T ω ∂P) / (T : ℝ))
      atTop (𝓝 (evictionItemCost β cf ca b_n p_n lam_n (τ_n : ℝ))) := by
  have hr : 0 < β * p_n := mul_pos hβ hp
  have hcm (T : ℝ≥0) : AEStronglyMeasurable
      (continuousEvictionCost cf ca b_n lam_n τ_n T_hold W T) P :=
    (measurable_continuousEvictionCost cf ca b_n lam_n τ_n hT_meas hW_meas T).aestronglyMeasurable
  have hlim := tendsto_integral_sandwiched_renewalReward_div
    (measurable_evictionCycleLength τ_n hW_meas)
    (measurable_evictionCycleCost cf ca b_n lam_n τ_n hT_meas)
    (iIndepFun_cycle_pair cf ca b_n lam_n τ_n hcycle_indep)
    (identDistrib_evictionCycleLength τ_n hW_law)
    (identDistrib_evictionCycleCost cf ca b_n lam_n τ_n hT_meas hT_indep hT_law)
    (measure_evictionCycleLength_eq_zero_lt_one τ_n (hW_law 0))
    (integrable_evictionCycleLength τ_n hr (hW_law 0))
    (integrable_evictionCycleCost_zero cf ca b_n lam_n τ_n hr
      (hT_meas 0) (hT_indep 0) (hT_law 0))
    (fun k ω ↦ evictionCycleCost_nonneg hcf hca hb hlam τ_n T_hold k ω) hcm
    (Eventually.of_forall fun ω T ↦
      ⟨completedRenewalReward_le_continuousEvictionCost cf b_n hca hlam τ_n T_hold W T ω,
        continuousEvictionCost_le_inclusiveRenewalReward hcf hca hb hlam τ_n T_hold W T ω⟩)
  have hval : (∫ ω, evictionCycleCost cf ca b_n lam_n τ_n T_hold 0 ω ∂P) /
      (∫ ω, (evictionCycleLength τ_n W 0 ω : ℝ) ∂P) =
      evictionItemCost β cf ca b_n p_n lam_n (τ_n : ℝ) := by
    rw [integral_evictionCycleCost_of_expMeasure cf ca b_n lam_n τ_n hr
        (hT_meas 0) (hT_indep 0) (hT_law 0),
      integral_evictionCycleLength_of_expMeasure τ_n hr (hW_law 0), evictionItemCost_def]
    have hd : 0 < 1 + β * p_n * (τ_n : ℝ) := by positivity
    field_simp [hr.ne', hd.ne']
  rwa [hval] at hlim

/-- **Multi-Item Almost-Sure Long-Run Average Cache Occupancy Convergence.**
Across a catalog of `N` dynamic items under eviction timers `τ : Fin N → ℝ≥0`, the sample-path
average size-weighted occupied space-time `(∑ n, continuousOccupiedSpaceTime (b n) (τ n) (W_miss n)
T ω) / T` converges almost surely to `evictionAvgOccupancy β b p (fun n ↦ (τ n : ℝ))`. -/
theorem ae_tendsto_multiItemEvictionOccupancy_div {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} {b p : Fin N → ℝ}
    (hβ : 0 < β) (hb : ∀ n, 0 ≤ b n) (hp : ∀ n, 0 < p n) (τ : Fin N → ℝ≥0)
    {W_miss : Fin N → ℕ → Ω → ℝ≥0} (hW_indep : ∀ n, iIndepFun (W_miss n) P)
    (hW_law : ∀ n k, HasLaw (fun ω ↦ (W_miss n k ω : ℝ)) (expMeasure (β * p n)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun T : ℝ≥0 ↦
      (∑ n : Fin N, continuousOccupiedSpaceTime (b n) (τ n) (W_miss n) T ω) / (T : ℝ))
      atTop (𝓝 (evictionAvgOccupancy β b p (fun n ↦ (τ n : ℝ)))) := by
  filter_upwards [ae_all_iff.2 fun n ↦ ae_tendsto_continuousOccupiedSpaceTime_div
    hβ (hb n) (hp n) (τ n) (hW_indep n) (hW_law n)] with ω hω
  rw [evictionAvgOccupancy_def]
  exact (tendsto_sum_fin hω).congr fun T ↦ (Finset.sum_div _ _ _).symm

/-- **Multi-Item Expected Long-Run Average Cache Occupancy Convergence.**
Across a catalog of `N` dynamic items under eviction timers `τ : Fin N → ℝ≥0`, the expected
average size-weighted occupied space-time `(∫ ω, ∑ n, continuousOccupiedSpaceTime (b n) (τ n)
(W_miss n) T ω ∂P) / T` converges to `evictionAvgOccupancy β b p (fun n ↦ (τ n : ℝ))`. -/
theorem tendsto_integral_multiItemEvictionOccupancy_div {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {β : ℝ} {b p : Fin N → ℝ}
    (hβ : 0 < β) (hb : ∀ n, 0 ≤ b n) (hp : ∀ n, 0 < p n) (τ : Fin N → ℝ≥0)
    {W_miss : Fin N → ℕ → Ω → ℝ≥0} (hW_meas : ∀ n k, Measurable (W_miss n k))
    (hW_indep : ∀ n, iIndepFun (W_miss n) P)
    (hW_law : ∀ n k, HasLaw (fun ω ↦ (W_miss n k ω : ℝ)) (expMeasure (β * p n)) P) :
    Tendsto (fun T : ℝ≥0 ↦
      (∫ ω, ∑ n : Fin N, continuousOccupiedSpaceTime (b n) (τ n) (W_miss n) T ω ∂P) / (T : ℝ))
      atTop (𝓝 (evictionAvgOccupancy β b p (fun n ↦ (τ n : ℝ)))) := by
  rw [evictionAvgOccupancy_def]
  refine (tendsto_sum_fin fun n ↦
    tendsto_integral_continuousOccupiedSpaceTime_div hβ (hb n) (hp n) (τ n)
      (hW_meas n) (hW_indep n) (hW_law n)).congr fun T ↦ ?_
  rw [← Finset.sum_div, integral_finsetSum Finset.univ fun n _ ↦
    integrable_continuousOccupiedSpaceTime (hb n) (τ n) (hW_meas n) (hW_indep n) (hW_law n) T]

/-- **Multi-Item Almost-Sure Long-Run Average Eviction Cost Convergence.**
Across a catalog of `N` dynamic items under eviction timers `τ : Fin N → ℝ≥0`, the sample-path
average cumulative cost `(∑ n, continuousEvictionCost cf ca (b n) (lam n) (τ n) (T_hold n)
(W_miss n) T ω) / T` converges almost surely to
`evictionAvgCost β cf ca b p lam (fun n ↦ (τ n : ℝ))`. -/
theorem ae_tendsto_multiItemEvictionCost_div {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β cf ca : ℝ} {b p lam : Fin N → ℝ}
    (hβ : 0 < β) (hcf : 0 ≤ cf) (hca : 0 ≤ ca) (hb : ∀ n, 0 ≤ b n) (hp : ∀ n, 0 < p n)
    (hlam : ∀ n, 0 ≤ lam n) (τ : Fin N → ℝ≥0)
    {T_hold : Fin N → ℕ → ℕ → Ω → ℝ≥0} {W_miss : Fin N → ℕ → Ω → ℝ≥0}
    (hT_meas : ∀ n k j, Measurable (T_hold n k j)) (hT_indep : ∀ n k, iIndepFun (T_hold n k) P)
    (hcycle_indep : ∀ n, iIndepFun (fun k ω ↦ (fun j ↦ T_hold n k j ω, W_miss n k ω)) P)
    (hT_law : ∀ n k j, HasLaw (fun ω ↦ (T_hold n k j ω : ℝ)) (expMeasure (β * p n)) P)
    (hW_law : ∀ n k, HasLaw (fun ω ↦ (W_miss n k ω : ℝ)) (expMeasure (β * p n)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun T : ℝ≥0 ↦
      (∑ n : Fin N,
        continuousEvictionCost cf ca (b n) (lam n) (τ n) (T_hold n) (W_miss n) T ω) / (T : ℝ))
      atTop (𝓝 (evictionAvgCost β cf ca b p lam (fun n ↦ (τ n : ℝ)))) := by
  filter_upwards [ae_all_iff.2 fun n ↦ ae_tendsto_continuousEvictionCost_div
    hβ hcf hca (hb n) (hp n) (hlam n) (τ n)
    (hT_meas n) (hT_indep n) (hcycle_indep n) (hT_law n) (hW_law n)] with ω hω
  rw [evictionAvgCost_def]
  exact (tendsto_sum_fin hω).congr fun T ↦ (Finset.sum_div _ _ _).symm

/-- **Multi-Item Expected Long-Run Average Eviction Cost Convergence.**
Across a catalog of `N` dynamic items under eviction timers `τ : Fin N → ℝ≥0`, the expected
average cumulative cost `(∫ ω, ∑ n, continuousEvictionCost cf ca (b n) (lam n) (τ n) (T_hold n)
(W_miss n) T ω ∂P) / T` converges to `evictionAvgCost β cf ca b p lam (fun n ↦ (τ n : ℝ))`. -/
theorem tendsto_integral_multiItemEvictionCost_div {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {β cf ca : ℝ} {b p lam : Fin N → ℝ}
    (hβ : 0 < β) (hcf : 0 ≤ cf) (hca : 0 ≤ ca) (hb : ∀ n, 0 ≤ b n) (hp : ∀ n, 0 < p n)
    (hlam : ∀ n, 0 ≤ lam n) (τ : Fin N → ℝ≥0)
    {T_hold : Fin N → ℕ → ℕ → Ω → ℝ≥0} {W_miss : Fin N → ℕ → Ω → ℝ≥0}
    (hT_meas : ∀ n k j, Measurable (T_hold n k j)) (hW_meas : ∀ n k, Measurable (W_miss n k))
    (hT_indep : ∀ n k, iIndepFun (T_hold n k) P)
    (hcycle_indep : ∀ n, iIndepFun (fun k ω ↦ (fun j ↦ T_hold n k j ω, W_miss n k ω)) P)
    (hT_law : ∀ n k j, HasLaw (fun ω ↦ (T_hold n k j ω : ℝ)) (expMeasure (β * p n)) P)
    (hW_law : ∀ n k, HasLaw (fun ω ↦ (W_miss n k ω : ℝ)) (expMeasure (β * p n)) P) :
    Tendsto (fun T : ℝ≥0 ↦
      (∫ ω, ∑ n : Fin N,
        continuousEvictionCost cf ca (b n) (lam n) (τ n) (T_hold n) (W_miss n) T ω ∂P) / (T : ℝ))
      atTop (𝓝 (evictionAvgCost β cf ca b p lam (fun n ↦ (τ n : ℝ)))) := by
  rw [evictionAvgCost_def]
  refine (tendsto_sum_fin fun n ↦
    tendsto_integral_continuousEvictionCost_div hβ hcf hca (hb n) (hp n) (hlam n) (τ n)
      (hT_meas n) (hW_meas n) (hT_indep n) (hcycle_indep n) (hT_law n) (hW_law n)).congr
    fun T ↦ ?_
  rw [← Finset.sum_div, integral_finsetSum Finset.univ fun n _ ↦
    integrable_continuousEvictionCost hβ hcf hca (hb n) (hp n) (hlam n) (τ n)
      (hT_meas n) (hW_meas n) (hT_indep n) (hcycle_indep n) (hT_law n) (hW_law n) T]

end EvictionRenewalCycles

/-! ### End-to-end stochastic optimal eviction theorems and canonical probability space -/

section StochasticOptimalityAndRealization

/-- **End-to-End Continuous-Time Stochastic Constrained Optimal Eviction Policy.**
For `α_star := optimalDualMultiplier β cf ca B_tilde b p lam` and induced nonnegative eviction
timers `τ_star n := Real.toNNReal (optimalEvictionTimer β cf ca α_star b p lam n)`:
1. `0 ≤ α_star`;
2. the continuous-time stochastic long-run expected cache occupancy of `τ_star` converges to
   `B_star := evictionAvgOccupancy β b p (optimalEvictionTimer β cf ca α_star b p lam) ≤ B_tilde`
   with complementary slackness `α_star * (B_star - B_tilde) = 0`;
3. the continuous-time stochastic long-run expected cost of `τ_star` converges to
   `C_star := evictionAvgCost β cf ca b p lam (optimalEvictionTimer β cf ca α_star b p lam)`; and
4. for every timer vector `τ : Fin N → ℝ≥0` whose continuous-time stochastic long-run expected
   cache occupancy limit `B_τ` satisfies `B_τ ≤ B_tilde`, its continuous-time stochastic long-run
   expected cost limit `C_τ` satisfies `C_star ≤ C_τ`, with `C_τ = C_star` if and only if
   `∀ n, (τ n : ℝ) = optimalEvictionTimer β cf ca α_star b p lam n`. -/
theorem stochastic_eviction_optimal_policy {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {β cf ca B_tilde : ℝ} {b p lam : Fin N → ℝ}
    (hβ : 0 < β) (hcf : 0 ≤ cf) (hca : 0 < ca) (hB : 0 ≤ B_tilde)
    (hb : ∀ n, 0 ≤ b n) (hp : ∀ n, 0 < p n) (hlam : ∀ n, 0 < lam n)
    {T_hold : Fin N → ℕ → ℕ → Ω → ℝ≥0} {W_miss : Fin N → ℕ → Ω → ℝ≥0}
    (hT_meas : ∀ n k j, Measurable (T_hold n k j)) (hW_meas : ∀ n k, Measurable (W_miss n k))
    (hT_indep : ∀ n k, iIndepFun (T_hold n k) P)
    (hcycle_indep : ∀ n, iIndepFun (fun k ω ↦ (fun j ↦ T_hold n k j ω, W_miss n k ω)) P)
    (hT_law : ∀ n k j, HasLaw (fun ω ↦ (T_hold n k j ω : ℝ)) (expMeasure (β * p n)) P)
    (hW_law : ∀ n k, HasLaw (fun ω ↦ (W_miss n k ω : ℝ)) (expMeasure (β * p n)) P) :
    let α_star := optimalDualMultiplier β cf ca B_tilde b p lam
    let τ_star : Fin N → ℝ≥0 :=
      fun n ↦ Real.toNNReal (optimalEvictionTimer β cf ca α_star b p lam n)
    let B_star := evictionAvgOccupancy β b p (optimalEvictionTimer β cf ca α_star b p lam)
    let C_star := evictionAvgCost β cf ca b p lam (optimalEvictionTimer β cf ca α_star b p lam)
    0 ≤ α_star ∧
      Tendsto (fun T : ℝ≥0 ↦
        (∫ ω, ∑ n : Fin N, continuousOccupiedSpaceTime (b n) (τ_star n) (W_miss n) T ω ∂P) /
          (T : ℝ)) atTop (𝓝 B_star) ∧
      B_star ≤ B_tilde ∧ α_star * (B_star - B_tilde) = 0 ∧
      Tendsto (fun T : ℝ≥0 ↦
        (∫ ω, ∑ n : Fin N, continuousEvictionCost cf ca (b n) (lam n) (τ_star n)
          (T_hold n) (W_miss n) T ω ∂P) / (T : ℝ)) atTop (𝓝 C_star) ∧
      (∀ (τ : Fin N → ℝ≥0) (B_τ C_τ : ℝ),
        Tendsto (fun T : ℝ≥0 ↦
          (∫ ω, ∑ n : Fin N, continuousOccupiedSpaceTime (b n) (τ n) (W_miss n) T ω ∂P) /
            (T : ℝ)) atTop (𝓝 B_τ) →
        B_τ ≤ B_tilde →
        Tendsto (fun T : ℝ≥0 ↦
          (∫ ω, ∑ n : Fin N, continuousEvictionCost cf ca (b n) (lam n) (τ n)
            (T_hold n) (W_miss n) T ω ∂P) / (T : ℝ)) atTop (𝓝 C_τ) →
        C_star ≤ C_τ ∧
          (C_τ = C_star ↔ ∀ n, (τ n : ℝ) = optimalEvictionTimer β cf ca α_star b p lam n)) := by
  intro α_star τ_star B_star C_star
  have hW_indep : ∀ n, iIndepFun (W_miss n) P := fun n ↦
    (hcycle_indep n).comp (fun _ ↦ Prod.snd) fun _ ↦ measurable_snd
  have hcoe_star : (fun n ↦ (τ_star n : ℝ)) = optimalEvictionTimer β cf ca α_star b p lam :=
    funext fun n ↦ Real.coe_toNNReal _ (optimalEvictionTimer_nonneg hβ hca hb hp hlam n)
  have hocc_star : Tendsto (fun T : ℝ≥0 ↦
      (∫ ω, ∑ n : Fin N, continuousOccupiedSpaceTime (b n) (τ_star n) (W_miss n) T ω ∂P) /
        (T : ℝ)) atTop (𝓝 B_star) := by
    simpa only [B_star, hcoe_star] using
      tendsto_integral_multiItemEvictionOccupancy_div hβ hb hp τ_star hW_meas hW_indep hW_law
  have hcost_star : Tendsto (fun T : ℝ≥0 ↦
      (∫ ω, ∑ n : Fin N, continuousEvictionCost cf ca (b n) (lam n) (τ_star n)
        (T_hold n) (W_miss n) T ω ∂P) / (T : ℝ)) atTop (𝓝 C_star) := by
    simpa only [C_star, hcoe_star] using
      tendsto_integral_multiItemEvictionCost_div hβ hcf hca.le hb hp (fun n ↦ (hlam n).le) τ_star
        hT_meas hW_meas hT_indep hcycle_indep hT_law hW_law
  refine ⟨optimalDualMultiplier_nonneg β cf ca B_tilde b p lam, hocc_star,
    evictionAvgOccupancy_optimal_le hβ hca hb hp hlam hB,
    optimalDualMultiplier_compl_slackness hβ hca hb hp hlam hB, hcost_star,
    fun τ B_τ C_τ hocc_τ hB_τ hcost_τ ↦ ?_⟩
  have hB_eq : B_τ = evictionAvgOccupancy β b p (fun n ↦ (τ n : ℝ)) :=
    tendsto_nhds_unique hocc_τ
      (tendsto_integral_multiItemEvictionOccupancy_div hβ hb hp τ hW_meas hW_indep hW_law)
  have hC_eq : C_τ = evictionAvgCost β cf ca b p lam (fun n ↦ (τ n : ℝ)) :=
    tendsto_nhds_unique hcost_τ
      (tendsto_integral_multiItemEvictionCost_div hβ hcf hca.le hb hp (fun n ↦ (hlam n).le) τ
        hT_meas hW_meas hT_indep hcycle_indep hT_law hW_law)
  have hfeas : evictionAvgOccupancy β b p (fun n ↦ (τ n : ℝ)) ≤ B_tilde := hB_eq ▸ hB_τ
  have hτ_nn : ∀ n, 0 ≤ ((τ n : ℝ)) := fun n ↦ (τ n).coe_nonneg
  rw [hC_eq]
  exact ⟨evictionAvgCost_optimal_le hβ hca hb hp hlam hB hτ_nn hfeas,
    (evictionAvgCost_eq_optimal_iff hβ hca hb hp hlam hB hτ_nn hfeas).trans funext_iff⟩

/-- **End-to-End Continuous-Time Stochastic Unlimited-Capacity Optimal Cost.**
Under unlimited cache capacity, the unconstrained eviction timers
`τ_0 n := Real.toNNReal (optimalEvictionTimer β cf ca 0 b p lam n)` achieve exact continuous-time
stochastic long-run expected cost `unlimitedOptimalCost β cf ca b p lam`, globally minimizing the
stochastic long-run expected cost over all timer vectors `τ : Fin N → ℝ≥0` with uniqueness. -/
theorem stochastic_unlimited_optimal_cost {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {β cf ca : ℝ} {b p lam : Fin N → ℝ}
    (hβ : 0 < β) (hcf : 0 ≤ cf) (hca : 0 < ca)
    (hb : ∀ n, 0 ≤ b n) (hp : ∀ n, 0 < p n) (hlam : ∀ n, 0 < lam n)
    {T_hold : Fin N → ℕ → ℕ → Ω → ℝ≥0} {W_miss : Fin N → ℕ → Ω → ℝ≥0}
    (hT_meas : ∀ n k j, Measurable (T_hold n k j)) (hW_meas : ∀ n k, Measurable (W_miss n k))
    (hT_indep : ∀ n k, iIndepFun (T_hold n k) P)
    (hcycle_indep : ∀ n, iIndepFun (fun k ω ↦ (fun j ↦ T_hold n k j ω, W_miss n k ω)) P)
    (hT_law : ∀ n k j, HasLaw (fun ω ↦ (T_hold n k j ω : ℝ)) (expMeasure (β * p n)) P)
    (hW_law : ∀ n k, HasLaw (fun ω ↦ (W_miss n k ω : ℝ)) (expMeasure (β * p n)) P) :
    let τ_0 : Fin N → ℝ≥0 := fun n ↦ Real.toNNReal (optimalEvictionTimer β cf ca 0 b p lam n)
    Tendsto (fun T : ℝ≥0 ↦
      (∫ ω, ∑ n : Fin N, continuousEvictionCost cf ca (b n) (lam n) (τ_0 n)
        (T_hold n) (W_miss n) T ω ∂P) / (T : ℝ))
      atTop (𝓝 (unlimitedOptimalCost β cf ca b p lam)) ∧
      (∀ (τ : Fin N → ℝ≥0) (C_τ : ℝ),
        Tendsto (fun T : ℝ≥0 ↦
          (∫ ω, ∑ n : Fin N, continuousEvictionCost cf ca (b n) (lam n) (τ n)
            (T_hold n) (W_miss n) T ω ∂P) / (T : ℝ)) atTop (𝓝 C_τ) →
        unlimitedOptimalCost β cf ca b p lam ≤ C_τ ∧
          (C_τ = unlimitedOptimalCost β cf ca b p lam ↔
            ∀ n, (τ n : ℝ) = optimalEvictionTimer β cf ca 0 b p lam n)) := by
  intro τ_0
  have hcoe_0 : (fun n ↦ (τ_0 n : ℝ)) = optimalEvictionTimer β cf ca 0 b p lam :=
    funext fun n ↦ Real.coe_toNNReal _ (optimalEvictionTimer_nonneg hβ hca hb hp hlam n)
  have hcost_0 : Tendsto (fun T : ℝ≥0 ↦
      (∫ ω, ∑ n : Fin N, continuousEvictionCost cf ca (b n) (lam n) (τ_0 n)
        (T_hold n) (W_miss n) T ω ∂P) / (T : ℝ))
      atTop (𝓝 (unlimitedOptimalCost β cf ca b p lam)) := by
    rw [← evictionAvgCost_optimal_zero_eq_unlimitedOptimalCost hβ hcf hca hb hp hlam, ← hcoe_0]
    exact tendsto_integral_multiItemEvictionCost_div hβ hcf hca.le hb hp (fun n ↦ (hlam n).le) τ_0
      hT_meas hW_meas hT_indep hcycle_indep hT_law hW_law
  refine ⟨hcost_0, fun τ C_τ hcost_τ ↦ ?_⟩
  have hC_eq : C_τ = evictionAvgCost β cf ca b p lam (fun n ↦ (τ n : ℝ)) :=
    tendsto_nhds_unique hcost_τ
      (tendsto_integral_multiItemEvictionCost_div hβ hcf hca.le hb hp (fun n ↦ (hlam n).le) τ
        hT_meas hW_meas hT_indep hcycle_indep hT_law hW_law)
  have hτ_nn : ∀ n, 0 ≤ (τ n : ℝ) := fun n ↦ (τ n).coe_nonneg
  rw [hC_eq]
  exact ⟨unlimitedOptimalCost_le_evictionAvgCost hβ hcf hca hb hp hlam hτ_nn,
    (evictionAvgCost_eq_unlimitedOptimalCost_iff hβ hcf hca hb hp hlam hτ_nn).trans funext_iff⟩

private lemma map_coe_nnrealExpMeasure_eq (r : ℝ) :
    (nnrealExpMeasure r).map ((↑) : ℝ≥0 → ℝ) = expMeasure r := by
  rw [nnrealExpMeasure_def, Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
  have hae : (((↑) : ℝ≥0 → ℝ) ∘ Real.toNNReal) =ᵐ[expMeasure r] id := by
    filter_upwards [ae_pos_expMeasure r] with x hx
    exact Real.coe_toNNReal x hx.le
  rw [Measure.map_congr hae, Measure.map_id]

/-- Canonical infinite-product probability measure on `Fin N × ℕ → (ℕ → ℝ≥0) × ℝ≥0` realizing
mutually independent Poisson holding-phase request interarrival sequences and post-eviction waiting
times of rate `β * p n` across all items `n : Fin N` and renewal cycles `k : ℕ`. -/
def poissonCachingMeasure {N : ℕ} (β : ℝ) (p : Fin N → ℝ) :
    Measure (Fin N × ℕ → (ℕ → ℝ≥0) × ℝ≥0) :=
  Measure.infinitePi fun q : Fin N × ℕ ↦
    (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (β * p q.1)).prod
      (nnrealExpMeasure (β * p q.1))

/-- Definitional equation for `poissonCachingMeasure`. -/
theorem poissonCachingMeasure_def {N : ℕ} (β : ℝ) (p : Fin N → ℝ) :
    poissonCachingMeasure β p =
      Measure.infinitePi fun q : Fin N × ℕ ↦
        (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (β * p q.1)).prod
          (nnrealExpMeasure (β * p q.1)) := (rfl)

/-- For `0 < β` and `∀ n, 0 < p n`, `poissonCachingMeasure β p` is a probability measure. -/
theorem isProbabilityMeasure_poissonCachingMeasure {N : ℕ} {β : ℝ} {p : Fin N → ℝ}
    (hβ : 0 < β) (hp : ∀ n, 0 < p n) : IsProbabilityMeasure (poissonCachingMeasure β p) := by
  have _ (q : Fin N × ℕ) : IsProbabilityMeasure (nnrealExpMeasure (β * p q.1)) :=
    isProbabilityMeasure_nnrealExpMeasure (mul_pos hβ (hp q.1))
  rw [poissonCachingMeasure_def]; infer_instance

private lemma poissonCachingMeasure_props {N : ℕ} {β : ℝ} {p : Fin N → ℝ}
    (hβ : 0 < β) (hp : ∀ n, 0 < p n) :
    let Ω := Fin N × ℕ → (ℕ → ℝ≥0) × ℝ≥0
    let P := poissonCachingMeasure β p
    let T_hold : Fin N → ℕ → ℕ → Ω → ℝ≥0 := fun n k j ω ↦ (ω (n, k)).1 j
    let W_miss : Fin N → ℕ → Ω → ℝ≥0 := fun n k ω ↦ (ω (n, k)).2
    IsProbabilityMeasure P ∧
      (∀ n k j, Measurable (T_hold n k j)) ∧ (∀ n k, Measurable (W_miss n k)) ∧
      (∀ n k, iIndepFun (T_hold n k) P) ∧
      (∀ n, iIndepFun (fun k ω ↦ (fun j ↦ T_hold n k j ω, W_miss n k ω)) P) ∧
      (∀ n k j, HasLaw (fun ω ↦ (T_hold n k j ω : ℝ)) (expMeasure (β * p n)) P) ∧
      (∀ n k, HasLaw (fun ω ↦ (W_miss n k ω : ℝ)) (expMeasure (β * p n)) P) := by
  dsimp only
  let Ω := Fin N × ℕ → (ℕ → ℝ≥0) × ℝ≥0
  have hexp (n : Fin N) : IsProbabilityMeasure (nnrealExpMeasure (β * p n)) :=
    isProbabilityMeasure_nnrealExpMeasure (mul_pos hβ (hp n))
  have hP := isProbabilityMeasure_poissonCachingMeasure hβ hp
  have hfst_meas (n : Fin N) (k : ℕ) : Measurable (fun ω : Ω ↦ (ω (n, k)).1) :=
    measurable_fst.comp (measurable_pi_apply (n, k))
  have hT_meas (n : Fin N) (k j : ℕ) : Measurable (fun ω : Ω ↦ (ω (n, k)).1 j) :=
    (measurable_pi_apply j).comp (hfst_meas n k)
  have hW_meas (n : Fin N) (k : ℕ) : Measurable (fun ω : Ω ↦ (ω (n, k)).2) :=
    measurable_snd.comp (measurable_pi_apply (n, k))
  have hmap_fst (n : Fin N) (k : ℕ) : (poissonCachingMeasure β p).map (fun ω : Ω ↦ (ω (n, k)).1) =
      Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (β * p n) := by
    have hcomp : (fun ω : Ω ↦ (ω (n, k)).1) = Prod.fst ∘ fun ω : Ω ↦ ω (n, k) := rfl
    rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply (n, k)),
      poissonCachingMeasure_def, Measure.infinitePi_map_eval, Measure.map_fst_prod,
      measure_univ, one_smul]
  have hmap_T (n : Fin N) (k j : ℕ) :
      (poissonCachingMeasure β p).map (fun ω : Ω ↦ (ω (n, k)).1 j) =
        nnrealExpMeasure (β * p n) := by
    have hcomp : (fun ω : Ω ↦ (ω (n, k)).1 j) =
        (fun u : ℕ → ℝ≥0 ↦ u j) ∘ fun ω : Ω ↦ (ω (n, k)).1 := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply j) (hfst_meas n k),
      hmap_fst, Measure.infinitePi_map_eval]
  have hT_indep (n : Fin N) (k : ℕ) :
      iIndepFun (fun j (ω : Ω) ↦ (ω (n, k)).1 j) (poissonCachingMeasure β p) := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (hT_meas n k)]
    have hfun : (fun (ω : Ω) (j : ℕ) ↦ (ω (n, k)).1 j) = fun ω ↦ (ω (n, k)).1 := rfl
    rw [hfun, hmap_fst]; simp_rw [hmap_T n k]
  have hcycle_indep (n : Fin N) : iIndepFun
      (fun k (ω : Ω) ↦ (fun j ↦ (ω (n, k)).1 j, (ω (n, k)).2)) (poissonCachingMeasure β p) := by
    have hall : iIndepFun (fun (q : Fin N × ℕ) (ω : Ω) ↦ ω q) (poissonCachingMeasure β p) := by
      rw [poissonCachingMeasure_def]; exact iIndepFun_eval_infinitePi _
    exact hall.precomp fun _ _ h ↦ (Prod.mk.inj h).2
  have hT_law (n : Fin N) (k j : ℕ) : HasLaw (fun ω : Ω ↦ ((ω (n, k)).1 j : ℝ))
      (expMeasure (β * p n)) (poissonCachingMeasure β p) := by
    refine ⟨(measurable_coe_nnreal_real.comp (hT_meas n k j)).aemeasurable, ?_⟩
    have hcomp : (fun ω : Ω ↦ ((ω (n, k)).1 j : ℝ)) =
        ((↑) : ℝ≥0 → ℝ) ∘ fun ω : Ω ↦ (ω (n, k)).1 j := rfl
    rw [hcomp, ← Measure.map_map measurable_coe_nnreal_real (hT_meas n k j), hmap_T,
      map_coe_nnrealExpMeasure_eq]
  have hW_law (n : Fin N) (k : ℕ) : HasLaw (fun ω : Ω ↦ ((ω (n, k)).2 : ℝ))
      (expMeasure (β * p n)) (poissonCachingMeasure β p) := by
    refine ⟨(measurable_coe_nnreal_real.comp (hW_meas n k)).aemeasurable, ?_⟩
    have hcomp : (fun ω : Ω ↦ ((ω (n, k)).2 : ℝ)) =
        (((↑) : ℝ≥0 → ℝ) ∘ Prod.snd) ∘ fun ω : Ω ↦ ω (n, k) := rfl
    rw [hcomp, ← Measure.map_map (measurable_coe_nnreal_real.comp measurable_snd)
        (measurable_pi_apply (n, k)), poissonCachingMeasure_def, Measure.infinitePi_map_eval,
      ← Measure.map_map measurable_coe_nnreal_real measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul, map_coe_nnrealExpMeasure_eq]
  exact ⟨hP, hT_meas, hW_meas, hT_indep, hcycle_indep, hT_law, hW_law⟩

/-- **Canonical Probability-Space Realization of Multi-Item Poisson Caching Renewal Cycles.**
For any catalog size `N : ℕ`, positive arrival rate `0 < β`, and positive popularity profile
`∀ n, 0 < p n`, there exists a probability space `(Ω, P)` carrying holding-phase request
interarrival processes `T_hold` and post-eviction waiting times `W_miss` satisfying all
measurability, mutual independence, and exponential law hypotheses simultaneously. -/
theorem exists_poisson_caching_realization {N : ℕ} {β : ℝ} {p : Fin N → ℝ}
    (hβ : 0 < β) (hp : ∀ n, 0 < p n) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (T_hold : Fin N → ℕ → ℕ → Ω → ℝ≥0) (W_miss : Fin N → ℕ → Ω → ℝ≥0),
      (∀ n k j, Measurable (T_hold n k j)) ∧ (∀ n k, Measurable (W_miss n k)) ∧
        (∀ n k, iIndepFun (T_hold n k) P) ∧
        (∀ n, iIndepFun (fun k ω ↦ (fun j ↦ T_hold n k j ω, W_miss n k ω)) P) ∧
        (∀ n k j, HasLaw (fun ω ↦ (T_hold n k j ω : ℝ)) (expMeasure (β * p n)) P) ∧
        (∀ n k, HasLaw (fun ω ↦ (W_miss n k ω : ℝ)) (expMeasure (β * p n)) P) := by
  obtain ⟨hP, hTm, hWm, hTi, hci, hTl, hWl⟩ := poissonCachingMeasure_props hβ hp
  exact ⟨Fin N × ℕ → (ℕ → ℝ≥0) × ℝ≥0, inferInstance, poissonCachingMeasure β p, hP,
    (fun n k j ω ↦ (ω (n, k)).1 j), (fun n k ω ↦ (ω (n, k)).2),
    hTm, hWm, hTi, hci, hTl, hWl⟩

private lemma vec3_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∀ n : Fin 3, 0 < (![a, b, c] : Fin 3 → ℝ) n := by
  intro n; fin_cases n <;> simp [ha, hb, hc]

/-- **Intended-Domain Three-Item Stochastic Witness (`N = 3`).**
On the heterogeneous three-item catalog `b = ![1, 2, 4]`, `p = ![1 / 2, 1 / 3, 1 / 6]`
(`∑ n, p n = 1`), `lam = ![1, 2, 5]`, `β = 6`, `cf = 2`, `ca = 1`, `B_tilde = 1 / 2` realized on
`P := poissonCachingMeasure 6 ![1 / 2, 1 / 3, 1 / 6]`:
1. All standing parameter positivity and probability-simplex assumptions hold, and `P` is a
   probability measure;
2. The canonical dual multiplier is strictly positive (`optimalDualMultiplier = 9 / 2 > 0`) with
   exact rational optimal timers `![1 / 3, 0, 0]`;
3. Both sample-path (`∀ᵐ ω ∂P`) and expected continuous-time average cache occupancy of `τ_star`
   converge to `1 / 2 = B_tilde` (binding the cache capacity constraint with equality); and
4. Both sample-path (`∀ᵐ ω ∂P`) and expected continuous-time average cost of `τ_star` converge to
   `77 / 4`, globally minimizing the stochastic long-run expected cost over every timer vector
   `τ : Fin 3 → ℝ≥0` whose stochastic long-run expected cache occupancy is at most `1 / 2`. -/
theorem intended_domain_stochastic_witness :
    let b : Fin 3 → ℝ := ![1, 2, 4]
    let p : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
    let lam : Fin 3 → ℝ := ![1, 2, 5]
    let β : ℝ := 6
    let cf : ℝ := 2
    let ca : ℝ := 1
    let B_tilde : ℝ := 1 / 2
    let P := poissonCachingMeasure β p
    let T_hold : Fin 3 → ℕ → ℕ → (Fin 3 × ℕ → (ℕ → ℝ≥0) × ℝ≥0) → ℝ≥0 :=
      fun n k j ω ↦ (ω (n, k)).1 j
    let W_miss : Fin 3 → ℕ → (Fin 3 × ℕ → (ℕ → ℝ≥0) × ℝ≥0) → ℝ≥0 :=
      fun n k ω ↦ (ω (n, k)).2
    let α_star := optimalDualMultiplier β cf ca B_tilde b p lam
    let τ_star : Fin 3 → ℝ≥0 :=
      fun n ↦ Real.toNNReal (optimalEvictionTimer β cf ca α_star b p lam n)
    (∀ n, 0 < b n) ∧ (∀ n, 0 < p n) ∧ (∑ n, p n = 1) ∧
      0 < β ∧ (∀ n, 0 < lam n) ∧ 0 < cf ∧ 0 < ca ∧ 0 < B_tilde ∧
      IsProbabilityMeasure P ∧ α_star = 9 / 2 ∧ 0 < α_star ∧
      (∀ᵐ ω ∂P, Tendsto (fun T : ℝ≥0 ↦
        (∑ n : Fin 3, continuousOccupiedSpaceTime (b n) (τ_star n) (W_miss n) T ω) / (T : ℝ))
        atTop (𝓝 B_tilde)) ∧
      Tendsto (fun T : ℝ≥0 ↦
        (∫ ω, ∑ n : Fin 3, continuousOccupiedSpaceTime (b n) (τ_star n) (W_miss n) T ω ∂P) /
          (T : ℝ)) atTop (𝓝 B_tilde) ∧
      (∀ᵐ ω ∂P, Tendsto (fun T : ℝ≥0 ↦
        (∑ n : Fin 3, continuousEvictionCost cf ca (b n) (lam n) (τ_star n)
          (T_hold n) (W_miss n) T ω) / (T : ℝ)) atTop (𝓝 (77 / 4 : ℝ))) ∧
      Tendsto (fun T : ℝ≥0 ↦
        (∫ ω, ∑ n : Fin 3, continuousEvictionCost cf ca (b n) (lam n) (τ_star n)
          (T_hold n) (W_miss n) T ω ∂P) / (T : ℝ)) atTop (𝓝 (77 / 4 : ℝ)) ∧
      (∀ (τ : Fin 3 → ℝ≥0) (B_τ C_τ : ℝ),
        Tendsto (fun T : ℝ≥0 ↦
          (∫ ω, ∑ n : Fin 3, continuousOccupiedSpaceTime (b n) (τ n) (W_miss n) T ω ∂P) /
            (T : ℝ)) atTop (𝓝 B_τ) →
        B_τ ≤ B_tilde →
        Tendsto (fun T : ℝ≥0 ↦
          (∫ ω, ∑ n : Fin 3, continuousEvictionCost cf ca (b n) (lam n) (τ n)
            (T_hold n) (W_miss n) T ω ∂P) / (T : ℝ)) atTop (𝓝 C_τ) →
        (77 / 4 : ℝ) ≤ C_τ) := by
  dsimp only
  have hb_pos := vec3_pos zero_lt_one zero_lt_two (by norm_num : (0 : ℝ) < 4)
  have hp_pos := vec3_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 3)
    (by norm_num : (0 : ℝ) < 1 / 6)
  have hlam_pos := vec3_pos zero_lt_one zero_lt_two (by norm_num : (0 : ℝ) < 5)
  have hβ_pos : (0 : ℝ) < 6 := by norm_num
  have hca_pos : (0 : ℝ) < 1 := zero_lt_one
  obtain ⟨hP, hTm, hWm, hTi, hci, hTl, hWl⟩ := poissonCachingMeasure_props hβ_pos hp_pos
  have hWi (n : Fin 3) : iIndepFun
      (fun k (ω : Fin 3 × ℕ → (ℕ → ℝ≥0) × ℝ≥0) ↦ (ω (n, k)).2)
      (poissonCachingMeasure 6 ![1 / 2, 1 / 3, 1 / 6]) :=
    (hci n).comp (fun _ ↦ Prod.snd) fun _ ↦ measurable_snd
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hτ_at_92 : optimalEvictionTimer 6 2 1 (9 / 2) ![1, 2, 4] ![1 / 2, 1 / 3, 1 / 6]
      ![1, 2, 5] = ![1 / 3, 0, 0] := by
    funext n
    fin_cases n
    · rw [optimalEvictionTimer_apply, optimalEvictionTimerItem_def]; norm_num [hsqrt4]
    · rw [optimalEvictionTimer_apply, optimalEvictionTimerItem_eq_zero_of_le (by norm_num)]; simp
    · rw [optimalEvictionTimer_apply, optimalEvictionTimerItem_eq_zero_of_le (by norm_num)]; simp
  have hocc_92 : evictionAvgOccupancy 6 ![1, 2, 4] ![1 / 2, 1 / 3, 1 / 6]
      (optimalEvictionTimer 6 2 1 (9 / 2) ![1, 2, 4] ![1 / 2, 1 / 3, 1 / 6] ![1, 2, 5]) =
      1 / 2 := by
    rw [hτ_at_92, evictionAvgOccupancy_def, Fin.sum_univ_three]
    norm_num [evictionItemOccupancy_def]
  set α_star := optimalDualMultiplier 6 2 1 (1 / 2) ![1, 2, 4] ![1 / 2, 1 / 3, 1 / 6] ![1, 2, 5]
  set τ_star : Fin 3 → ℝ≥0 := fun n ↦ Real.toNNReal
    (optimalEvictionTimer 6 2 1 α_star ![1, 2, 4] ![1 / 2, 1 / 3, 1 / 6] ![1, 2, 5] n)
  have hα_eq : α_star = 9 / 2 :=
    (optimalDualMultiplier_unique_of_pos hβ_pos hca_pos hb_pos hp_pos hlam_pos
      (by norm_num) (by norm_num) hocc_92.le (by rw [hocc_92, sub_self, mul_zero])).symm
  have hτ_star_coe : (fun n ↦ (τ_star n : ℝ)) = ![1 / 3, 0, 0] := by
    have h1 : (fun n ↦ (τ_star n : ℝ)) =
        optimalEvictionTimer 6 2 1 α_star ![1, 2, 4] ![1 / 2, 1 / 3, 1 / 6] ![1, 2, 5] :=
      funext fun n ↦ Real.coe_toNNReal _
        (optimalEvictionTimer_nonneg hβ_pos hca_pos (fun m ↦ (hb_pos m).le) hp_pos hlam_pos n)
    rw [h1, hα_eq, hτ_at_92]
  have hB_star : evictionAvgOccupancy 6 ![1, 2, 4] ![1 / 2, 1 / 3, 1 / 6]
      (fun n ↦ (τ_star n : ℝ)) = 1 / 2 := by rw [hτ_star_coe, ← hτ_at_92, hocc_92]
  have hC_star : evictionAvgCost 6 2 1 ![1, 2, 4] ![1 / 2, 1 / 3, 1 / 6] ![1, 2, 5]
      (fun n ↦ (τ_star n : ℝ)) = 77 / 4 := by
    rw [hτ_star_coe, evictionAvgCost_def, Fin.sum_univ_three]
    norm_num [evictionItemCost_def]
  have hopt := stochastic_eviction_optimal_policy (cf := 2) (B_tilde := 1 / 2)
    hβ_pos (by norm_num) hca_pos (by norm_num) (fun n ↦ (hb_pos n).le) hp_pos hlam_pos
    hTm hWm hTi hci hTl hWl
  have hC_star' : evictionAvgCost 6 2 1 ![1, 2, 4] ![1 / 2, 1 / 3, 1 / 6] ![1, 2, 5]
      (optimalEvictionTimer 6 2 1 α_star ![1, 2, 4] ![1 / 2, 1 / 3, 1 / 6] ![1, 2, 5]) =
      77 / 4 := by rw [hα_eq, hτ_at_92, ← hτ_star_coe, hC_star]
  refine ⟨hb_pos, hp_pos, by norm_num [Fin.sum_univ_three], hβ_pos, hlam_pos,
    by norm_num, hca_pos, by norm_num, hP, hα_eq, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hB_star] using ae_tendsto_multiItemEvictionOccupancy_div
      (P := poissonCachingMeasure 6 ![1 / 2, 1 / 3, 1 / 6])
      hβ_pos (fun n ↦ (hb_pos n).le) hp_pos τ_star hWi hWl
  · simpa only [hB_star] using tendsto_integral_multiItemEvictionOccupancy_div
      hβ_pos (fun n ↦ (hb_pos n).le) hp_pos τ_star hWm hWi hWl
  · simpa only [hC_star] using ae_tendsto_multiItemEvictionCost_div
      (P := poissonCachingMeasure 6 ![1 / 2, 1 / 3, 1 / 6]) (cf := 2)
      hβ_pos (by norm_num) hca_pos.le (fun n ↦ (hb_pos n).le) hp_pos
      (fun n ↦ (hlam_pos n).le) τ_star hTm hTi hci hTl hWl
  · simpa only [hC_star] using tendsto_integral_multiItemEvictionCost_div (cf := 2)
      hβ_pos (by norm_num) hca_pos.le (fun n ↦ (hb_pos n).le) hp_pos
      (fun n ↦ (hlam_pos n).le) τ_star hTm hWm hTi hci hTl hWl
  · intro τ B_τ C_τ hocc_τ hB_τ hcost_τ
    linarith [(hopt.2.2.2.2.2 τ B_τ C_τ hocc_τ hB_τ hcost_τ).1, hC_star']

end StochasticOptimalityAndRealization

end Papers.arxiv_2402_17111

end
