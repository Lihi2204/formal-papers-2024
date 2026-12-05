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

public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2402_17111.OptimalPolicy
public import TauCeti.Probability.Renewal.Count

import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.StrongLaw

/-!
# Model-Based SwiftCache Learning, Tabular Q-Learning, and Gamma Interarrival Processes

This module formalizes the model-based SwiftCache learning algorithm, the model-free tabular
Q-learning comparison framework, relative percentage cost increase metrics, and the Gamma
request-interarrival renewal family for `arXiv:2402.17111v1` under standard Lean axioms.

Without prior knowledge of aggregate arrival intensity `β`, popularity probabilities `p`, or
per-item refresh rates `lam`, SwiftCache maintains exponential moving average (EMA) estimates of
interarrival times, refresh rates, and average cache occupancy, updating item eviction timers on
cache fetches and adjusting an adaptive occupancy penalty `alpha`. We prove exact consistency of
the SwiftCache holding-time formula with the optimal eviction-timer policy of `OptimalPolicy` at
the true Poisson statistics, geometric convergence and perturbation stability of EMA estimators,
register nonnegativity and slack-capacity invariants along arbitrary chronological request traces,
characterizations of the model-based and model-free percentage cost increase metrics, and the
constant-mean, inverse-shape variance, exponential specialization, and almost-sure renewal arrival
rate invariance of the Gamma interarrival family across all positive shape parameters `ω > 0`.

## Main declarations

* `Papers.arxiv_2402_17111.SwiftCacheState`, `Papers.arxiv_2402_17111.SwiftCacheState.init`,
  `Papers.arxiv_2402_17111.SwiftCacheState.nonneg`: eight-register state of SwiftCache, all-zero
  initial configuration, and register nonnegativity invariant.
* `Papers.arxiv_2402_17111.swiftCacheTimer`, `Papers.arxiv_2402_17111.swiftCacheTimer_of_pos`,
  `Papers.arxiv_2402_17111.swiftCacheTimer_eq_max_sqrt_of_radicand_nonneg`,
  `Papers.arxiv_2402_17111.swiftCacheTimer_eq_optimalEvictionTimerItem`,
  `Papers.arxiv_2402_17111.swiftCacheTimer_vec_eq_optimalEvictionTimer`,
  `Papers.arxiv_2402_17111.evictionAvgCost_swiftCacheTimer_le`: guarded holding-time update,
  agreement with the outer positive-part display on nonnegative radicands, and exact consistency
  with the globally optimal KKT eviction policy when `eit_n = (β * p_n)⁻¹` and `lamHat_n = lam_n`.
* `Papers.arxiv_2402_17111.emaUpdate`, `Papers.arxiv_2402_17111.emaSeq`,
  `Papers.arxiv_2402_17111.iterate_emaUpdate_const`,
  `Papers.arxiv_2402_17111.tendsto_iterate_emaUpdate_const`,
  `Papers.arxiv_2402_17111.abs_emaUpdate_sub_le`,
  `Papers.arxiv_2402_17111.tendsto_emaSeq_of_tendsto`: exponential moving average
  convex-combination bounds, fixed points, closed-form `k`-step iteration, geometric convergence for
  `0 < theta < 2`, and asymptotic convergence under vanishing observation errors.
* `Papers.arxiv_2402_17111.maxEit`, `Papers.arxiv_2402_17111.swiftCacheStep`,
  `Papers.arxiv_2402_17111.swiftCacheRun`,
  `Papers.arxiv_2402_17111.swiftCacheState_nonneg_preserved`,
  `Papers.arxiv_2402_17111.swiftCacheRun_nonneg_of_isChain`,
  `Papers.arxiv_2402_17111.swiftCacheStep_alpha_eq_zero_of_bBar_le`: single-request and
  multi-request execution of SwiftCache, preservation of register nonnegativity along chronological
  traces, and vanishing occupancy penalty under slack smoothed occupancy.
* `Papers.arxiv_2402_17111.percentageCostIncreaseMB`,
  `Papers.arxiv_2402_17111.percentageCostIncreaseMB_bounds_of_evictionAvgCost`,
  `Papers.arxiv_2402_17111.percentageCostIncreaseMB_eq_zero_iff`: percentage cost increase relative
  to the unlimited-capacity benchmark cost, `[0, 100)` bounds, and zero-gap uniqueness.
* `Papers.arxiv_2402_17111.qLearningUpdate`, `Papers.arxiv_2402_17111.qGreedyAction`,
  `Papers.arxiv_2402_17111.percentageCostIncreaseMF`: binary-action tabular Q-learning update,
  greedy cost-minimizing action `argmin_{u ∈ {false, true}} Q(s, u)`, and relative cost increase
  metric comparing model-free reinforcement learning against SwiftCache.
* `Papers.arxiv_2402_17111.gammaInterarrivalLaw`,
  `Papers.arxiv_2402_17111.isProbabilityMeasure_gammaInterarrivalLaw`,
  `Papers.arxiv_2402_17111.integral_id_gammaInterarrivalLaw`,
  `Papers.arxiv_2402_17111.variance_id_gammaInterarrivalLaw`,
  `Papers.arxiv_2402_17111.strictAntiOn_variance_gammaInterarrivalLaw`,
  `Papers.arxiv_2402_17111.gammaInterarrivalLaw_one`,
  `Papers.arxiv_2402_17111.ae_tendsto_renewalCountNat_gammaInterarrivalLaw`,
  `Papers.arxiv_2402_17111.exists_gammaInterarrival_renewal_realization`: Gamma interarrival law of
  shape `ω` and scale `1 / (ω * β * p_n)`, constant mean `1 / (β * p_n)`, variance
  `1 / (ω * (β * p_n) ^ 2)`, coincidence with `expMeasure (β * p_n)` at `ω = 1`, almost-sure
  long-run arrival rate `β * p_n` for every `ω > 0`, and canonical product-space realization.

## Source correspondence

* Section IV, Algorithm 1 and holding-time display (`arXiv:2402.17111v1`): `SwiftCacheState`,
  `SwiftCacheState.init`, `swiftCacheTimer`, `swiftCacheTimer_eq_max_sqrt_of_radicand_nonneg`,
  `swiftCacheTimer_eq_optimalEvictionTimerItem`, `swiftCacheTimer_vec_eq_optimalEvictionTimer`,
  `evictionAvgCost_swiftCacheTimer_le`, `emaUpdate`, `emaSeq`, `iterate_emaUpdate_const`,
  `tendsto_iterate_emaUpdate_const`, `tendsto_emaSeq_of_tendsto`, `maxEit`, `swiftCacheStep`,
  `swiftCacheRun`, `swiftCacheState_nonneg_preserved`, `swiftCacheRun_nonneg_of_isChain`,
  `swiftCacheStep_alpha_eq_zero_of_bBar_le`.
* Section IV, Eq. (6) (`arXiv:2402.17111v1`): `percentageCostIncreaseMB`,
  `percentageCostIncreaseMB_bounds_of_evictionAvgCost`, `percentageCostIncreaseMB_eq_zero_iff`.
* Section V (`arXiv:2402.17111v1`): `qLearningUpdate`, `qGreedyAction`, `qGreedyAction_le`,
  `percentageCostIncreaseMF`, `percentageCostIncreaseMF_pos_iff`,
  `percentageCostIncreaseMF_neg_iff`, `percentageCostIncreaseMF_eq_zero_iff`,
  `gammaInterarrivalLaw`, `isProbabilityMeasure_gammaInterarrivalLaw`,
  `integral_id_gammaInterarrivalLaw`, `variance_id_gammaInterarrivalLaw`,
  `strictAntiOn_variance_gammaInterarrivalLaw`, `gammaInterarrivalLaw_one`,
  `ae_tendsto_renewalCountNat_gammaInterarrivalLaw`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2402_17111

/-! ### SwiftCache register state and initialization -/

/-- Register state of the model-based SwiftCache learning algorithm across `N` dynamic content
items: dual occupancy penalty `alpha`, estimated per-item interarrival times `eit`, estimated
per-item refresh rates `lamHat`, current per-item eviction timers `tau`, cached item ages at last
fetch `delta`, last fetch timestamps `tBar`, last request timestamps `sBar`, and exponentially
smoothed cache occupancy `bBar`. -/
@[ext]
structure SwiftCacheState (N : ℕ) where
  /-- Adaptive dual multiplier penalizing average cache occupancy above budget. -/
  alpha : ℝ
  /-- Exponential moving average estimate of per-item request interarrival time. -/
  eit : Fin N → ℝ
  /-- Exponential moving average estimate of per-item refresh rate. -/
  lamHat : Fin N → ℝ
  /-- Current eviction holding timer assigned to each item. -/
  tau : Fin N → ℝ
  /-- Observed version age of each item at its most recent fetch epoch. -/
  delta : Fin N → ℝ
  /-- Timestamp of the most recent cache fetch for each item. -/
  tBar : Fin N → ℝ
  /-- Timestamp of the most recent user request for each item. -/
  sBar : Fin N → ℝ
  /-- Exponential moving average estimate of total cache occupancy. -/
  bBar : ℝ

/-- Initial all-zero register configuration of `SwiftCacheState` for `N` items. -/
noncomputable def SwiftCacheState.init (N : ℕ) : SwiftCacheState N where
  alpha := 0
  eit := 0
  lamHat := 0
  tau := 0
  delta := 0
  tBar := 0
  sBar := 0
  bBar := 0

/-- Definitional expansion of `SwiftCacheState.init`. -/
theorem SwiftCacheState.init_def (N : ℕ) :
    SwiftCacheState.init N =
      { alpha := 0, eit := 0, lamHat := 0, tau := 0,
        delta := 0, tBar := 0, sBar := 0, bBar := 0 } :=
  rfl

/-- Canonical `Inhabited` instance on `SwiftCacheState N` given by `SwiftCacheState.init N`. -/
noncomputable instance instInhabitedSwiftCacheState (N : ℕ) : Inhabited (SwiftCacheState N) :=
  ⟨SwiftCacheState.init N⟩

@[simp, grind =]
theorem SwiftCacheState.init_alpha (N : ℕ) : (SwiftCacheState.init N).alpha = 0 := rfl

@[simp, grind =]
theorem SwiftCacheState.init_eit (N : ℕ) : (SwiftCacheState.init N).eit = 0 := rfl

@[simp, grind =]
theorem SwiftCacheState.init_lamHat (N : ℕ) : (SwiftCacheState.init N).lamHat = 0 := rfl

@[simp, grind =]
theorem SwiftCacheState.init_tau (N : ℕ) : (SwiftCacheState.init N).tau = 0 := rfl

@[simp, grind =]
theorem SwiftCacheState.init_delta (N : ℕ) : (SwiftCacheState.init N).delta = 0 := rfl

@[simp, grind =]
theorem SwiftCacheState.init_tBar (N : ℕ) : (SwiftCacheState.init N).tBar = 0 := rfl

@[simp, grind =]
theorem SwiftCacheState.init_sBar (N : ℕ) : (SwiftCacheState.init N).sBar = 0 := rfl

@[simp, grind =]
theorem SwiftCacheState.init_bBar (N : ℕ) : (SwiftCacheState.init N).bBar = 0 := rfl

/-- Nonnegativity invariant for the five learned and control registers (`alpha`, `eit`, `lamHat`,
`tau`, and `bBar`) of `SwiftCacheState`. -/
def SwiftCacheState.nonneg {N : ℕ} (st : SwiftCacheState N) : Prop :=
  0 ≤ st.alpha ∧ (∀ m, 0 ≤ st.eit m) ∧ (∀ m, 0 ≤ st.lamHat m) ∧
    (∀ m, 0 ≤ st.tau m) ∧ 0 ≤ st.bBar

/-- Definitional expansion of `SwiftCacheState.nonneg`. -/
theorem SwiftCacheState.nonneg_def {N : ℕ} (st : SwiftCacheState N) :
    st.nonneg ↔
      0 ≤ st.alpha ∧ (∀ m, 0 ≤ st.eit m) ∧ (∀ m, 0 ≤ st.lamHat m) ∧
        (∀ m, 0 ≤ st.tau m) ∧ 0 ≤ st.bBar :=
  Iff.rfl

@[simp]
theorem SwiftCacheState.nonneg_init (N : ℕ) : (SwiftCacheState.init N).nonneg := by
  simp [SwiftCacheState.nonneg_def]

/-! ### SwiftCache holding-time formula and consistency with the optimal policy -/

private lemma one_le_sqrt_of_one_le' {x : ℝ} (h : 1 ≤ x) : 1 ≤ Real.sqrt x := by
  have hsq := Real.sq_sqrt (by linarith : 0 ≤ x)
  nlinarith [Real.sqrt_nonneg x]

/-- Model-based holding timer assigned by SwiftCache to an item of size `b_n` given fetching cost
`cf`, aging cost `ca`, estimated interarrival time `eit_n`, estimated refresh rate `lamHat_n`, and
dual occupancy multiplier `alpha`, clamping the marginal net fetching gain
`max (cf - eit_n * alpha) 0` inside the square root on the positive-parameter domain and returning
`0` outside it. -/
noncomputable def swiftCacheTimer (cf ca b_n eit_n lamHat_n alpha : ℝ) : ℝ :=
  if 0 < eit_n ∧ 0 < lamHat_n ∧ 0 < ca ∧ 0 ≤ b_n then
    eit_n * (Real.sqrt (1 + 2 * b_n * max (cf - eit_n * alpha) 0 / (ca * lamHat_n * eit_n)) - 1)
  else 0

/-- Definitional expansion of `swiftCacheTimer`. -/
theorem swiftCacheTimer_def (cf ca b_n eit_n lamHat_n alpha : ℝ) :
    swiftCacheTimer cf ca b_n eit_n lamHat_n alpha =
      if 0 < eit_n ∧ 0 < lamHat_n ∧ 0 < ca ∧ 0 ≤ b_n then
        eit_n *
          (Real.sqrt (1 + 2 * b_n * max (cf - eit_n * alpha) 0 / (ca * lamHat_n * eit_n)) - 1)
      else 0 :=
  rfl

@[simp, grind =]
theorem swiftCacheTimer_of_pos {cf ca b_n eit_n lamHat_n alpha : ℝ}
    (heit : 0 < eit_n) (hlam : 0 < lamHat_n) (hca : 0 < ca) (hb : 0 ≤ b_n) :
    swiftCacheTimer cf ca b_n eit_n lamHat_n alpha =
      eit_n *
        (Real.sqrt (1 + 2 * b_n * max (cf - eit_n * alpha) 0 / (ca * lamHat_n * eit_n)) - 1) := by
  rw [swiftCacheTimer_def, ite_eq_left ⟨heit, hlam, hca, hb⟩]

/-- When the estimated interarrival time is nonpositive, `swiftCacheTimer` evaluates to `0`. -/
theorem swiftCacheTimer_eq_zero_of_eit_nonpos {cf ca b_n eit_n lamHat_n alpha : ℝ}
    (heit : eit_n ≤ 0) :
    swiftCacheTimer cf ca b_n eit_n lamHat_n alpha = 0 := by
  rw [swiftCacheTimer_def, ite_eq_right]
  intro h
  linarith [h.1]

/-- When the estimated refresh rate is nonpositive, `swiftCacheTimer` evaluates to `0`. -/
theorem swiftCacheTimer_eq_zero_of_lamHat_nonpos {cf ca b_n eit_n lamHat_n alpha : ℝ}
    (hlam : lamHat_n ≤ 0) :
    swiftCacheTimer cf ca b_n eit_n lamHat_n alpha = 0 := by
  rw [swiftCacheTimer_def, ite_eq_right]
  intro h
  linarith [h.2.1]

/-- When `cf ≤ eit_n * alpha`, the SwiftCache holding timer vanishes. -/
theorem swiftCacheTimer_eq_zero_of_le {cf ca b_n eit_n lamHat_n alpha : ℝ}
    (h : cf ≤ eit_n * alpha) :
    swiftCacheTimer cf ca b_n eit_n lamHat_n alpha = 0 := by
  rw [swiftCacheTimer_def]
  split_ifs
  · rw [max_eq_right (sub_nonpos.mpr h)]
    simp
  · rfl

/-- `swiftCacheTimer` is nonnegative for all real arguments. -/
theorem swiftCacheTimer_nonneg (cf ca b_n eit_n lamHat_n alpha : ℝ) :
    0 ≤ swiftCacheTimer cf ca b_n eit_n lamHat_n alpha := by
  rw [swiftCacheTimer_def]
  split_ifs with h
  · rcases h with ⟨heit, hlam, hca, hb⟩
    have hfrac : 0 ≤ 2 * b_n * max (cf - eit_n * alpha) 0 / (ca * lamHat_n * eit_n) := by
      positivity
    have hsqrt := one_le_sqrt_of_one_le' (by linarith :
      1 ≤ 1 + 2 * b_n * max (cf - eit_n * alpha) 0 / (ca * lamHat_n * eit_n))
    exact mul_nonneg heit.le (sub_nonneg.mpr hsqrt)
  · exact le_rfl

/-- Whenever the unclamped square-root radicand
`1 + 2 * b_n * (cf - eit_n * alpha) / (ca * lamHat_n * eit_n)` is nonnegative on the positive
parameter domain, `swiftCacheTimer` agrees identically with the outer positive-part formula
`eit_n * max (Real.sqrt (...) - 1) 0`. -/
theorem swiftCacheTimer_eq_max_sqrt_of_radicand_nonneg {cf ca b_n eit_n lamHat_n alpha : ℝ}
    (heit : 0 < eit_n) (hlam : 0 < lamHat_n) (hca : 0 < ca) (hb : 0 ≤ b_n)
    (hrad : 0 ≤ 1 + 2 * b_n * (cf - eit_n * alpha) / (ca * lamHat_n * eit_n)) :
    swiftCacheTimer cf ca b_n eit_n lamHat_n alpha =
      eit_n *
        max (Real.sqrt (1 + 2 * b_n * (cf - eit_n * alpha) / (ca * lamHat_n * eit_n)) - 1) 0 := by
  rw [swiftCacheTimer_of_pos heit hlam hca hb]
  congr 1
  by_cases hgain : 0 ≤ cf - eit_n * alpha
  · rw [max_eq_left hgain]
    have hfrac : 0 ≤ 2 * b_n * (cf - eit_n * alpha) / (ca * lamHat_n * eit_n) := by positivity
    have hsqrt := one_le_sqrt_of_one_le' (by linarith :
      1 ≤ 1 + 2 * b_n * (cf - eit_n * alpha) / (ca * lamHat_n * eit_n))
    rw [max_eq_left (sub_nonneg.mpr hsqrt)]
  · push Not at hgain
    rw [max_eq_right hgain.le]
    have hfrac_nonpos : 2 * b_n * (cf - eit_n * alpha) / (ca * lamHat_n * eit_n) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) hgain.le) (by positivity)
    have hsq := Real.sq_sqrt hrad
    have hsqrt_le :
        Real.sqrt (1 + 2 * b_n * (cf - eit_n * alpha) / (ca * lamHat_n * eit_n)) ≤ 1 := by
      nlinarith [Real.sqrt_nonneg (1 + 2 * b_n * (cf - eit_n * alpha) / (ca * lamHat_n * eit_n))]
    rw [max_eq_right (by linarith)]
    simp

/-- Exact single-item consistency between SwiftCache and the optimal eviction-timer policy: when
the estimated interarrival time equals the true Poisson mean `(β * p_n)⁻¹` and the estimated
refresh rate equals `lam_n`, `swiftCacheTimer` coincides with `optimalEvictionTimerItem`. -/
theorem swiftCacheTimer_eq_optimalEvictionTimerItem {β cf ca alpha b_n p_n lam_n : ℝ}
    (hβ : 0 < β) (hca : 0 < ca) (hb : 0 ≤ b_n) (hp : 0 < p_n) (hlam : 0 < lam_n) :
    swiftCacheTimer cf ca b_n (β * p_n)⁻¹ lam_n alpha =
      optimalEvictionTimerItem β cf ca alpha b_n p_n lam_n := by
  have hbp : 0 < β * p_n := mul_pos hβ hp
  have hinv_pos : 0 < (β * p_n)⁻¹ := inv_pos.mpr hbp
  rw [swiftCacheTimer_of_pos hinv_pos hlam hca hb, optimalEvictionTimerItem_def]
  have hgain_eq : cf - (β * p_n)⁻¹ * alpha = (β * p_n)⁻¹ * (β * p_n * cf - alpha) := by
    field_simp
  have hmax_eq :
      max (cf - (β * p_n)⁻¹ * alpha) 0 = (β * p_n)⁻¹ * max (β * p_n * cf - alpha) 0 := by
    rw [hgain_eq, mul_max_of_nonneg _ _ hinv_pos.le, mul_zero]
  have hrad_eq :
      1 + 2 * b_n * max (cf - (β * p_n)⁻¹ * alpha) 0 / (ca * lam_n * (β * p_n)⁻¹) =
        1 + 2 * b_n * max (β * p_n * cf - alpha) 0 / (ca * lam_n) := by
    rw [hmax_eq]
    have hca_ne : ca ≠ 0 := hca.ne'
    have hlam_ne : lam_n ≠ 0 := hlam.ne'
    have hinv_ne : (β * p_n)⁻¹ ≠ 0 := hinv_pos.ne'
    field_simp
  rw [hrad_eq, inv_mul_eq_div]

/-- Vector consistency between SwiftCache and `optimalEvictionTimer`: at exact per-item mean
interarrival times `fun n ↦ (β * p n)⁻¹` and refresh rates `lam`, the SwiftCache holding-time
vector equals `optimalEvictionTimer β cf ca alpha b p lam` for every multiplier `alpha`. -/
theorem swiftCacheTimer_vec_eq_optimalEvictionTimer {N : ℕ} {β cf ca : ℝ} (alpha : ℝ)
    {b p lam : Fin N → ℝ}
    (hβ : 0 < β) (hca : 0 < ca) (hb : ∀ n, 0 ≤ b n) (hp : ∀ n, 0 < p n)
    (hlam : ∀ n, 0 < lam n) :
    (fun n ↦ swiftCacheTimer cf ca (b n) (β * p n)⁻¹ (lam n) alpha) =
      optimalEvictionTimer β cf ca alpha b p lam := by
  funext n
  rw [optimalEvictionTimer_apply]
  exact swiftCacheTimer_eq_optimalEvictionTimerItem hβ hca (hb n) (hp n) (hlam n)

/-- At the exact Poisson statistics `eit n = (β * p n)⁻¹`, `lamHat n = lam n`, and canonical dual
multiplier `alpha = optimalDualMultiplier β cf ca B_tilde b p lam`, the SwiftCache timer vector is
occupancy-feasible and achieves the globally minimal constrained long-term average cost over all
nonnegative feasible timer vectors. -/
theorem evictionAvgCost_swiftCacheTimer_le {N : ℕ} {β cf ca B_tilde : ℝ}
    {b p lam τ : Fin N → ℝ}
    (hβ : 0 < β) (hca : 0 < ca) (hb : ∀ n, 0 ≤ b n) (hp : ∀ n, 0 < p n)
    (hlam : ∀ n, 0 < lam n) (hB : 0 ≤ B_tilde) (hτ : ∀ n, 0 ≤ τ n)
    (hfeas : evictionAvgOccupancy β b p τ ≤ B_tilde) :
    let α_star := optimalDualMultiplier β cf ca B_tilde b p lam
    let τ_sc : Fin N → ℝ := fun n ↦ swiftCacheTimer cf ca (b n) (β * p n)⁻¹ (lam n) α_star
    evictionAvgOccupancy β b p τ_sc ≤ B_tilde ∧
      evictionAvgCost β cf ca b p lam τ_sc ≤ evictionAvgCost β cf ca b p lam τ := by
  intro α_star τ_sc
  have hvec : τ_sc = optimalEvictionTimer β cf ca α_star b p lam :=
    swiftCacheTimer_vec_eq_optimalEvictionTimer α_star hβ hca hb hp hlam
  rw [hvec]
  exact ⟨evictionAvgOccupancy_optimal_le hβ hca hb hp hlam hB,
    evictionAvgCost_optimal_le hβ hca hb hp hlam hB hτ hfeas⟩

/-! ### Exponential moving average updates and asymptotic estimator convergence -/

/-- Exponential moving average update `(1 - theta) * old + theta * sample` with step-size weight
`theta`. -/
noncomputable def emaUpdate (theta old sample : ℝ) : ℝ :=
  (1 - theta) * old + theta * sample

/-- Definitional expansion of `emaUpdate`. -/
theorem emaUpdate_def (theta old sample : ℝ) :
    emaUpdate theta old sample = (1 - theta) * old + theta * sample :=
  rfl

@[simp, grind =]
theorem emaUpdate_zero_left (old sample : ℝ) : emaUpdate 0 old sample = old := by
  simp [emaUpdate]

@[simp, grind =]
theorem emaUpdate_one_left (old sample : ℝ) : emaUpdate 1 old sample = sample := by
  simp [emaUpdate]

/-- Fixed-point identity for `emaUpdate`: updating `mu` with sample `mu` returns `mu` for any
step-size `theta`. -/
@[simp, grind =]
theorem emaUpdate_self (theta mu : ℝ) : emaUpdate theta mu mu = mu := by
  rw [emaUpdate_def]
  ring

/-- Error-recursion identity decomposing `emaUpdate theta old sample - mu`. -/
theorem emaUpdate_sub_target (theta old sample mu : ℝ) :
    emaUpdate theta old sample - mu = (1 - theta) * (old - mu) + theta * (sample - mu) := by
  rw [emaUpdate_def]
  ring

/-- Nonnegativity preservation of `emaUpdate` for step-size `theta ∈ [0, 1]`. -/
theorem emaUpdate_nonneg {theta old sample : ℝ}
    (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) (hold : 0 ≤ old) (hsample : 0 ≤ sample) :
    0 ≤ emaUpdate theta old sample := by
  rw [emaUpdate_def]
  have h1 : 0 ≤ 1 - theta := sub_nonneg.mpr ht₁
  positivity

/-- Lower convex-combination bound for `emaUpdate` when `0 ≤ theta ≤ 1`. -/
theorem min_le_emaUpdate {theta old sample : ℝ} (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) :
    min old sample ≤ emaUpdate theta old sample := by
  rw [emaUpdate_def]
  have h1 : 0 ≤ 1 - theta := sub_nonneg.mpr ht₁
  have hmin1 : (1 - theta) * min old sample ≤ (1 - theta) * old :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) h1
  have hmin2 : theta * min old sample ≤ theta * sample :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) ht₀
  linarith

/-- Upper convex-combination bound for `emaUpdate` when `0 ≤ theta ≤ 1`. -/
theorem emaUpdate_le_max {theta old sample : ℝ} (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) :
    emaUpdate theta old sample ≤ max old sample := by
  rw [emaUpdate_def]
  have h1 : 0 ≤ 1 - theta := sub_nonneg.mpr ht₁
  have hmax1 : (1 - theta) * old ≤ (1 - theta) * max old sample :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) h1
  have hmax2 : theta * sample ≤ theta * max old sample :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) ht₀
  linarith

/-- Closed-form `k`-step iteration of `emaUpdate` toward a constant target `mu` from initial
estimate `x0`. -/
theorem iterate_emaUpdate_const (theta mu x0 : ℝ) (k : ℕ) :
    (fun x ↦ emaUpdate theta x mu)^[k] x0 =
      (1 - theta) ^ k * x0 + (1 - (1 - theta) ^ k) * mu := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, emaUpdate_def]
    ring

/-- Geometric convergence of iterated `emaUpdate` with constant sample `mu` to `mu` from any
initial value `x0` whenever `0 < theta < 2` (in particular for every `theta ∈ (0, 1)`). -/
theorem tendsto_iterate_emaUpdate_const {theta : ℝ} (ht₀ : 0 < theta) (ht₂ : theta < 2)
    (mu x0 : ℝ) :
    Tendsto (fun k : ℕ ↦ (fun x ↦ emaUpdate theta x mu)^[k] x0) atTop (𝓝 mu) := by
  have habs : |1 - theta| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hpow : Tendsto (fun k : ℕ ↦ (1 - theta) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
  have hlin :
      Tendsto (fun k : ℕ ↦ (1 - theta) ^ k * x0 + (1 - (1 - theta) ^ k) * mu) atTop
        (𝓝 (0 * x0 + (1 - 0) * mu)) :=
    (hpow.mul_const x0).add ((tendsto_const_nhds.sub hpow).mul_const mu)
  simpa [iterate_emaUpdate_const] using hlin

/-- Single-step perturbation contraction inequality for `emaUpdate` when `0 ≤ theta ≤ 1`. -/
theorem abs_emaUpdate_sub_le {theta x mu err : ℝ} (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) :
    |emaUpdate theta x (mu + err) - mu| ≤ (1 - theta) * |x - mu| + theta * |err| := by
  have h1 : 0 ≤ 1 - theta := sub_nonneg.mpr ht₁
  have hsub : emaUpdate theta x (mu + err) - mu = (1 - theta) * (x - mu) + theta * err := by
    rw [emaUpdate_def]
    ring
  rw [hsub]
  exact (abs_add_le _ _).trans (by
    rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg ht₀])

/-- Sequential exponential moving average trajectory driven by a time-indexed sample stream
`sample : ℕ → ℝ` starting from `x0` at index `0`. -/
noncomputable def emaSeq (theta x0 : ℝ) (sample : ℕ → ℝ) : ℕ → ℝ
  | 0 => x0
  | k + 1 => emaUpdate theta (emaSeq theta x0 sample k) (sample k)

/-- Definitional base and step equations for `emaSeq`. -/
theorem emaSeq_def (theta x0 : ℝ) (sample : ℕ → ℝ) :
    emaSeq theta x0 sample 0 = x0 ∧
      ∀ k, emaSeq theta x0 sample (k + 1) =
        emaUpdate theta (emaSeq theta x0 sample k) (sample k) :=
  ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem emaSeq_zero (theta x0 : ℝ) (sample : ℕ → ℝ) :
    emaSeq theta x0 sample 0 = x0 := rfl

@[simp, grind =]
theorem emaSeq_succ (theta x0 : ℝ) (sample : ℕ → ℝ) (k : ℕ) :
    emaSeq theta x0 sample (k + 1) = emaUpdate theta (emaSeq theta x0 sample k) (sample k) := rfl

/-- For a constant sample stream `fun _ ↦ mu`, `emaSeq` coincides with `k`-fold iteration of
`emaUpdate`. -/
theorem emaSeq_const (theta x0 mu : ℝ) (k : ℕ) :
    emaSeq theta x0 (fun _ ↦ mu) k = (fun x ↦ emaUpdate theta x mu)^[k] x0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [emaSeq_succ, Function.iterate_succ_apply', ih]

/-- Perturbation stability and asymptotic convergence of `emaSeq`: for any step-size
`theta ∈ (0, 1]` and any sample sequence converging to `mu` (equivalently `sample k = mu + err k`
with `err k → 0`), `emaSeq theta x0 sample` converges to `mu` from every initial state `x0`. -/
theorem tendsto_emaSeq_of_tendsto {theta x0 mu : ℝ} {sample : ℕ → ℝ}
    (ht₀ : 0 < theta) (ht₁ : theta ≤ 1) (hsample : Tendsto sample atTop (𝓝 mu)) :
    Tendsto (emaSeq theta x0 sample) atTop (𝓝 mu) := by
  rw [Metric.tendsto_atTop] at hsample ⊢
  intro ε hε
  rcases hsample (ε / 2) (half_pos hε) with ⟨K, hK⟩
  have hstep_bound : ∀ m : ℕ,
      |emaSeq theta x0 sample (K + m) - mu| ≤
        (1 - theta) ^ m * |emaSeq theta x0 sample K - mu| + ε / 2 := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.add_zero, pow_zero, one_mul]
      linarith
    | succ m ih =>
      have herr_le : |sample (K + m) - mu| ≤ ε / 2 := by
        simpa [Real.dist_eq] using (hK (K + m) (Nat.le_add_right K m)).le
      have hcontr :
          |emaSeq theta x0 sample (K + (m + 1)) - mu| ≤
            (1 - theta) * |emaSeq theta x0 sample (K + m) - mu| +
              theta * |sample (K + m) - mu| := by
        rw [← Nat.add_assoc, emaSeq_succ]
        have hsample_split : sample (K + m) = mu + (sample (K + m) - mu) := by ring
        nth_rw 1 [hsample_split]
        exact abs_emaUpdate_sub_le ht₀.le ht₁
      have h1 : 0 ≤ 1 - theta := sub_nonneg.mpr ht₁
      calc
        |emaSeq theta x0 sample (K + (m + 1)) - mu|
            ≤ (1 - theta) * ((1 - theta) ^ m * |emaSeq theta x0 sample K - mu| + ε / 2) +
                theta * (ε / 2) := by
          linarith [mul_le_mul_of_nonneg_left ih h1, mul_le_mul_of_nonneg_left herr_le ht₀.le]
        _ = (1 - theta) ^ (m + 1) * |emaSeq theta x0 sample K - mu| + ε / 2 := by ring
  have habs : |1 - theta| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hdecay :
      Tendsto (fun m : ℕ ↦ (1 - theta) ^ m * |emaSeq theta x0 sample K - mu|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).mul_const
      |emaSeq theta x0 sample K - mu|
  rw [Metric.tendsto_atTop] at hdecay
  rcases hdecay (ε / 2) (half_pos hε) with ⟨M, hM⟩
  refine ⟨K + M, fun n hn ↦ ?_⟩
  have hsplit : K + (n - K) = n := Nat.add_sub_of_le (le_trans (Nat.le_add_right K M) hn)
  have hm_ge : M ≤ n - K := Nat.le_sub_of_add_le' hn
  have hterm_lt : (1 - theta) ^ (n - K) * |emaSeq theta x0 sample K - mu| < ε / 2 := by
    have hdist := hM (n - K) hm_ge
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  have htot := hstep_bound (n - K)
  rw [hsplit] at htot
  rw [Real.dist_eq]
  linarith

/-- Error-form corollary of `tendsto_emaSeq_of_tendsto`: if observation noise `err : ℕ → ℝ`
tends to `0`, then `emaSeq theta x0 (fun k ↦ mu + err k)` tends to `mu`. -/
theorem tendsto_emaSeq_of_err_tendsto_zero {theta x0 mu : ℝ} {err : ℕ → ℝ}
    (ht₀ : 0 < theta) (ht₁ : theta ≤ 1) (herr : Tendsto err atTop (𝓝 0)) :
    Tendsto (emaSeq theta x0 (fun k ↦ mu + err k)) atTop (𝓝 mu) := by
  refine tendsto_emaSeq_of_tendsto ht₀ ht₁ ?_
  simpa using tendsto_const_nhds.add herr

/-! ### SwiftCache single-step transition, multi-request execution, and state invariants -/

/-- Maximum estimated interarrival time across `N` catalog items, equal to
`Finset.univ.sup' h eit` when `Fin N` is nonempty and `0` when `N = 0`. -/
noncomputable def maxEit {N : ℕ} (eit : Fin N → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin N)).Nonempty then Finset.univ.sup' h eit else 0

/-- Definitional expansion of `maxEit`. -/
theorem maxEit_def {N : ℕ} (eit : Fin N → ℝ) :
    maxEit eit =
      if h : (Finset.univ : Finset (Fin N)).Nonempty then Finset.univ.sup' h eit else 0 :=
  rfl

/-- For a nonempty catalog (`[NeZero N]`), `maxEit` equals
`Finset.univ.sup' Finset.univ_nonempty`. -/
theorem maxEit_eq_sup' {N : ℕ} [NeZero N] (eit : Fin N → ℝ) :
    maxEit eit = Finset.univ.sup' Finset.univ_nonempty eit := by
  rw [maxEit_def, dite_eq_left Finset.univ_nonempty]

@[simp, grind =]
theorem maxEit_zero_items (eit : Fin 0 → ℝ) : maxEit eit = 0 := by
  simp [maxEit]

@[simp, grind =]
theorem maxEit_zero (N : ℕ) : maxEit (0 : Fin N → ℝ) = 0 := by
  rw [maxEit_def]
  split_ifs with h
  · exact le_antisymm (Finset.sup'_le h _ fun _ _ ↦ le_rfl)
      (by rcases h with ⟨m, hm⟩; exact Finset.le_sup' (0 : Fin N → ℝ) hm)
  · rfl

/-- Every coordinate `eit m` is bounded above by `maxEit eit`. -/
theorem le_maxEit {N : ℕ} (eit : Fin N → ℝ) (m : Fin N) : eit m ≤ maxEit eit := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨m, Finset.mem_univ m⟩
  rw [maxEit_def, dite_eq_left hne]
  exact Finset.le_sup' eit (Finset.mem_univ m)

/-- Nonnegativity of `maxEit` when all coordinates of `eit` are nonnegative. -/
theorem maxEit_nonneg {N : ℕ} {eit : Fin N → ℝ} (heit : ∀ m, 0 ≤ eit m) :
    0 ≤ maxEit eit := by
  by_cases h : (Finset.univ : Finset (Fin N)).Nonempty
  · rcases h with ⟨m, _⟩
    exact (heit m).trans (le_maxEit eit m)
  · rw [maxEit_def, dite_eq_right h]

/-- `maxEit eit` is strictly positive if and only if at least one item has a strictly positive
interarrival estimate. -/
theorem maxEit_pos_iff {N : ℕ} (eit : Fin N → ℝ) :
    0 < maxEit eit ↔ ∃ m : Fin N, 0 < eit m := by
  constructor
  · intro hpos
    rw [maxEit_def] at hpos
    split_ifs at hpos with hne
    · rcases (Finset.lt_sup'_iff hne).mp hpos with ⟨m, _, hm⟩
      exact ⟨m, hm⟩
    · linarith
  · rintro ⟨m, hm⟩
    exact hm.trans_le (le_maxEit eit m)

/-- Single-request state transition of the model-based SwiftCache algorithm upon a request for
item `n` at timestamp `now`, with observed database version age `fetchedAge` (used if item `n` is
fetched when `st.tau n ≤ now - st.tBar n`) and current cache occupancy `currentOcc`, under
fetching cost `cf`, aging cost `ca`, cache occupancy budget `B`, EMA smoothing weight `theta`, and
item sizes `b`. -/
noncomputable def swiftCacheStep {N : ℕ} (cf ca B theta : ℝ) (b : Fin N → ℝ)
    (st : SwiftCacheState N) (n : Fin N) (now fetchedAge currentOcc : ℝ) : SwiftCacheState N :=
  let t := now - st.tBar n
  let s := now - st.sBar n
  let eit' := Function.update st.eit n (emaUpdate theta (st.eit n) s)
  let bBar' := emaUpdate theta st.bBar currentOcc
  let lamHat_n' :=
    if 0 < t then emaUpdate theta (st.lamHat n) ((fetchedAge - st.delta n) / t)
    else st.lamHat n
  { alpha := if 0 < maxEit eit' then max 0 ((bBar' - B) / maxEit eit') else 0
    eit := eit'
    lamHat := if st.tau n ≤ t then Function.update st.lamHat n lamHat_n' else st.lamHat
    tau := if st.tau n ≤ t then
        Function.update st.tau n (swiftCacheTimer cf ca (b n) (st.eit n) lamHat_n' st.alpha)
      else st.tau
    delta := if st.tau n ≤ t then Function.update st.delta n fetchedAge else st.delta
    tBar := if st.tau n ≤ t then Function.update st.tBar n now else st.tBar
    sBar := Function.update st.sBar n now
    bBar := bBar' }

/-- Definitional expansion of `swiftCacheStep`. -/
theorem swiftCacheStep_def {N : ℕ} (cf ca B theta : ℝ) (b : Fin N → ℝ)
    (st : SwiftCacheState N) (n : Fin N) (now fetchedAge currentOcc : ℝ) :
    swiftCacheStep cf ca B theta b st n now fetchedAge currentOcc =
      let t := now - st.tBar n
      let s := now - st.sBar n
      let eit' := Function.update st.eit n (emaUpdate theta (st.eit n) s)
      let bBar' := emaUpdate theta st.bBar currentOcc
      let lamHat_n' :=
        if 0 < t then emaUpdate theta (st.lamHat n) ((fetchedAge - st.delta n) / t)
        else st.lamHat n
      { alpha := if 0 < maxEit eit' then max 0 ((bBar' - B) / maxEit eit') else 0
        eit := eit'
        lamHat := if st.tau n ≤ t then Function.update st.lamHat n lamHat_n' else st.lamHat
        tau := if st.tau n ≤ t then
            Function.update st.tau n (swiftCacheTimer cf ca (b n) (st.eit n) lamHat_n' st.alpha)
          else st.tau
        delta := if st.tau n ≤ t then Function.update st.delta n fetchedAge else st.delta
        tBar := if st.tau n ≤ t then Function.update st.tBar n now else st.tBar
        sBar := Function.update st.sBar n now
        bBar := bBar' } :=
  rfl

@[simp, grind =]
theorem swiftCacheStep_eit {N : ℕ} (cf ca B theta : ℝ) (b : Fin N → ℝ)
    (st : SwiftCacheState N) (n : Fin N) (now fetchedAge currentOcc : ℝ) :
    (swiftCacheStep cf ca B theta b st n now fetchedAge currentOcc).eit =
      Function.update st.eit n (emaUpdate theta (st.eit n) (now - st.sBar n)) :=
  rfl

@[simp, grind =]
theorem swiftCacheStep_sBar {N : ℕ} (cf ca B theta : ℝ) (b : Fin N → ℝ)
    (st : SwiftCacheState N) (n : Fin N) (now fetchedAge currentOcc : ℝ) :
    (swiftCacheStep cf ca B theta b st n now fetchedAge currentOcc).sBar =
      Function.update st.sBar n now :=
  rfl

@[simp, grind =]
theorem swiftCacheStep_bBar {N : ℕ} (cf ca B theta : ℝ) (b : Fin N → ℝ)
    (st : SwiftCacheState N) (n : Fin N) (now fetchedAge currentOcc : ℝ) :
    (swiftCacheStep cf ca B theta b st n now fetchedAge currentOcc).bBar =
      emaUpdate theta st.bBar currentOcc :=
  rfl

@[simp, grind =]
theorem swiftCacheStep_tau_of_lt {N : ℕ} (cf ca B theta : ℝ) (b : Fin N → ℝ)
    (st : SwiftCacheState N) (n : Fin N) (now fetchedAge currentOcc : ℝ)
    (hhit : now - st.tBar n < st.tau n) :
    (swiftCacheStep cf ca B theta b st n now fetchedAge currentOcc).tau = st.tau := by
  rw [swiftCacheStep_def]
  dsimp only
  rw [ite_eq_right (not_le.mpr hhit)]

@[simp, grind =]
theorem swiftCacheStep_lamHat_of_lt {N : ℕ} (cf ca B theta : ℝ) (b : Fin N → ℝ)
    (st : SwiftCacheState N) (n : Fin N) (now fetchedAge currentOcc : ℝ)
    (hhit : now - st.tBar n < st.tau n) :
    (swiftCacheStep cf ca B theta b st n now fetchedAge currentOcc).lamHat = st.lamHat := by
  rw [swiftCacheStep_def]
  dsimp only
  rw [ite_eq_right (not_le.mpr hhit)]

/-- Slack-capacity property of `swiftCacheStep`: whenever the updated smoothed occupancy
`emaUpdate theta st.bBar currentOcc` does not exceed the cache budget `B`, the updated dual
occupancy multiplier `alpha` is `0`. -/
theorem swiftCacheStep_alpha_eq_zero_of_bBar_le {N : ℕ} {cf ca B theta : ℝ} {b : Fin N → ℝ}
    {st : SwiftCacheState N} {n : Fin N} {now fetchedAge currentOcc : ℝ}
    (hbBar : emaUpdate theta st.bBar currentOcc ≤ B) :
    (swiftCacheStep cf ca B theta b st n now fetchedAge currentOcc).alpha = 0 := by
  rw [swiftCacheStep_def]
  dsimp only
  split_ifs with hmax
  · exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbBar) hmax.le)
  · rfl

/-- Exact positivity criterion for the updated dual occupancy multiplier `alpha` after
`swiftCacheStep`. -/
theorem swiftCacheStep_alpha_pos_iff {N : ℕ} (cf ca B theta : ℝ) (b : Fin N → ℝ)
    (st : SwiftCacheState N) (n : Fin N) (now fetchedAge currentOcc : ℝ) :
    0 < (swiftCacheStep cf ca B theta b st n now fetchedAge currentOcc).alpha ↔
      0 < maxEit (swiftCacheStep cf ca B theta b st n now fetchedAge currentOcc).eit ∧
        B < (swiftCacheStep cf ca B theta b st n now fetchedAge currentOcc).bBar := by
  rw [swiftCacheStep_def]
  dsimp only
  split_ifs with hmax
  · constructor
    · intro hpos
      refine ⟨hmax, ?_⟩
      by_contra hle
      push Not at hle
      have hdiv : (emaUpdate theta st.bBar currentOcc - B) /
          maxEit (Function.update st.eit n (emaUpdate theta (st.eit n) (now - st.sBar n))) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hmax.le
      rw [max_eq_left hdiv] at hpos
      linarith
    · rintro ⟨_, hB⟩
      exact lt_max_of_lt_right (div_pos (sub_pos.mpr hB) hmax)
  · simp [hmax]

/-- Single-step register nonnegativity invariant: if `st` has nonnegative `alpha`, `eit`,
`lamHat`, `tau`, and `bBar`, and a request for item `n` arrives at timestamp `now ≥ st.sBar n`
with version age `fetchedAge ≥ st.delta n` and nonnegative cache occupancy `currentOcc ≥ 0` under
smoothing weight `theta ∈ [0, 1]`, then all five registers remain nonnegative after
`swiftCacheStep`. -/
theorem swiftCacheState_nonneg_preserved {N : ℕ} {cf ca B theta : ℝ} {b : Fin N → ℝ}
    {st : SwiftCacheState N} {n : Fin N} {now fetchedAge currentOcc : ℝ}
    (hst : st.nonneg) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (hs : st.sBar n ≤ now) (hdelta : st.delta n ≤ fetchedAge) (hocc : 0 ≤ currentOcc) :
    (swiftCacheStep cf ca B theta b st n now fetchedAge currentOcc).nonneg := by
  rcases hst with ⟨_, heit, hlam, htau, hbBar⟩
  rw [SwiftCacheState.nonneg_def, swiftCacheStep_def]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, emaUpdate_nonneg ht₀ ht₁ hbBar hocc⟩
  · split_ifs
    · exact le_max_left 0 _
    · exact le_rfl
  · intro m
    by_cases hm : m = n
    · subst hm
      rw [Function.update_self]
      exact emaUpdate_nonneg ht₀ ht₁ (heit m) (sub_nonneg.mpr hs)
    · rw [Function.update_of_ne hm]
      exact heit m
  · intro m
    by_cases hfetch : st.tau n ≤ now - st.tBar n
    · rw [ite_eq_left hfetch]
      by_cases hm : m = n
      · subst hm
        rw [Function.update_self]
        split_ifs with ht_pos
        · exact emaUpdate_nonneg ht₀ ht₁ (hlam m)
            (div_nonneg (sub_nonneg.mpr hdelta) ht_pos.le)
        · exact hlam m
      · rw [Function.update_of_ne hm]
        exact hlam m
    · rw [ite_eq_right hfetch]
      exact hlam m
  · intro m
    by_cases hfetch : st.tau n ≤ now - st.tBar n
    · rw [ite_eq_left hfetch]
      by_cases hm : m = n
      · subst hm
        rw [Function.update_self]
        exact swiftCacheTimer_nonneg _ _ _ _ _ _
      · rw [Function.update_of_ne hm]
        exact htau m
    · rw [ite_eq_right hfetch]
      exact htau m

/-- Multi-request execution of SwiftCache folding `swiftCacheStep` along a finite chronological
trace of `(itemIndex, now, fetchedAge, currentOcc)` request events. -/
noncomputable def swiftCacheRun {N : ℕ} (cf ca B theta : ℝ) (b : Fin N → ℝ)
    (st : SwiftCacheState N) (trace : List (Fin N × ℝ × ℝ × ℝ)) : SwiftCacheState N :=
  trace.foldl (fun acc ev ↦ swiftCacheStep cf ca B theta b acc ev.1 ev.2.1 ev.2.2.1 ev.2.2.2) st

/-- Definitional expansion of `swiftCacheRun`. -/
theorem swiftCacheRun_def {N : ℕ} (cf ca B theta : ℝ) (b : Fin N → ℝ)
    (st : SwiftCacheState N) (trace : List (Fin N × ℝ × ℝ × ℝ)) :
    swiftCacheRun cf ca B theta b st trace =
      trace.foldl
        (fun acc ev ↦ swiftCacheStep cf ca B theta b acc ev.1 ev.2.1 ev.2.2.1 ev.2.2.2) st :=
  rfl

@[simp, grind =]
theorem swiftCacheRun_nil {N : ℕ} (cf ca B theta : ℝ) (b : Fin N → ℝ) (st : SwiftCacheState N) :
    swiftCacheRun cf ca B theta b st [] = st :=
  rfl

@[simp, grind =]
theorem swiftCacheRun_cons {N : ℕ} (cf ca B theta : ℝ) (b : Fin N → ℝ) (st : SwiftCacheState N)
    (ev : Fin N × ℝ × ℝ × ℝ) (rest : List (Fin N × ℝ × ℝ × ℝ)) :
    swiftCacheRun cf ca B theta b st (ev :: rest) =
      swiftCacheRun cf ca B theta b
        (swiftCacheStep cf ca B theta b st ev.1 ev.2.1 ev.2.2.1 ev.2.2.2) rest :=
  rfl

@[simp, grind =]
theorem swiftCacheRun_append {N : ℕ} (cf ca B theta : ℝ) (b : Fin N → ℝ) (st : SwiftCacheState N)
    (trace₁ trace₂ : List (Fin N × ℝ × ℝ × ℝ)) :
    swiftCacheRun cf ca B theta b st (trace₁ ++ trace₂) =
      swiftCacheRun cf ca B theta b (swiftCacheRun cf ca B theta b st trace₁) trace₂ := by
  simp [swiftCacheRun]

private lemma isChain_le_cons_mono {x y : ℝ} {l : List ℝ} (hxy : x ≤ y)
    (hc : (y :: l).IsChain (· ≤ ·)) : (x :: l).IsChain (· ≤ ·) := by
  cases l with
  | nil => simp
  | cons z zs =>
    rw [List.isChain_cons_cons] at hc ⊢
    exact ⟨hxy.trans hc.1, hc.2⟩

/-- Multi-request register nonnegativity invariant along chronological traces: if request
timestamps form a nondecreasing chain starting at `t₀ ≥ st.sBar m`, per-item database version ages
form nondecreasing chains starting at `st.delta m`, and observed occupancies are nonnegative, then
`swiftCacheRun` preserves `SwiftCacheState.nonneg` for every `theta ∈ [0, 1]`. -/
theorem swiftCacheRun_nonneg_of_isChain {N : ℕ} {cf ca B theta t₀ : ℝ} {b : Fin N → ℝ}
    {st : SwiftCacheState N} {trace : List (Fin N × ℝ × ℝ × ℝ)}
    (hst : st.nonneg) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (hsBar : ∀ m, st.sBar m ≤ t₀)
    (htime : (t₀ :: trace.map (fun ev ↦ ev.2.1)).IsChain (· ≤ ·))
    (hage : ∀ m,
      (st.delta m :: (trace.filter (fun ev ↦ ev.1 == m)).map (fun ev ↦ ev.2.2.1)).IsChain (· ≤ ·))
    (hocc : ∀ ev ∈ trace, 0 ≤ ev.2.2.2) :
    (swiftCacheRun cf ca B theta b st trace).nonneg := by
  induction trace generalizing st t₀ with
  | nil => exact hst
  | cons ev rest ih =>
    rcases ev with ⟨n, now, fetchedAge, currentOcc⟩
    rw [List.map_cons, List.isChain_cons_cons] at htime
    have hnow_ge_sBar : st.sBar n ≤ now := (hsBar n).trans htime.1
    have hage_n := hage n
    simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons,
      List.isChain_cons_cons] at hage_n
    have hocc_head : 0 ≤ currentOcc := hocc _ List.mem_cons_self
    set st' := swiftCacheStep cf ca B theta b st n now fetchedAge currentOcc
    have hst' : st'.nonneg :=
      swiftCacheState_nonneg_preserved hst ht₀ ht₁ hnow_ge_sBar hage_n.1 hocc_head
    have hsBar' : ∀ m, st'.sBar m ≤ now := by
      intro m
      dsimp [st']
      by_cases hm : m = n
      · subst hm; rw [Function.update_self]
      · rw [Function.update_of_ne hm]; exact (hsBar m).trans htime.1
    have hage' : ∀ m,
        (st'.delta m ::
          (rest.filter (fun ev ↦ ev.1 == m)).map (fun ev ↦ ev.2.2.1)).IsChain (· ≤ ·) := by
      intro m
      by_cases hm : m = n
      · subst hm
        have hdelta'_le : st'.delta m ≤ fetchedAge := by
          dsimp [st']
          rw [swiftCacheStep_def]
          dsimp only
          split_ifs
          · rw [Function.update_self]
          · exact hage_n.1
        exact isChain_le_cons_mono hdelta'_le hage_n.2
      · have hbeq : (n == m) = false := beq_false_of_ne (Ne.symm hm)
        have hage_m := hage m
        simp only [List.filter_cons, hbeq, Bool.false_eq_true, ↓reduceIte] at hage_m
        have hdelta'_eq : st'.delta m = st.delta m := by
          dsimp [st']
          rw [swiftCacheStep_def]
          dsimp only
          split_ifs
          · exact Function.update_of_ne hm _ _
          · rfl
        rwa [hdelta'_eq]
    exact ih hst' hsBar' htime.2 hage' (fun e he ↦ hocc e (List.mem_cons_of_mem _ he))

/-- Specialization of `swiftCacheRun_nonneg_of_isChain` starting from `SwiftCacheState.init N` on
any chronological request trace with nonnegative timestamps, nondecreasing nonnegative per-item
version ages, and nonnegative occupancies. -/
theorem swiftCacheRun_init_nonneg {N : ℕ} {cf ca B theta : ℝ} {b : Fin N → ℝ}
    {trace : List (Fin N × ℝ × ℝ × ℝ)}
    (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (htime : ((0 : ℝ) :: trace.map (fun ev ↦ ev.2.1)).IsChain (· ≤ ·))
    (hage : ∀ m,
      ((0 : ℝ) :: (trace.filter (fun ev ↦ ev.1 == m)).map (fun ev ↦ ev.2.2.1)).IsChain (· ≤ ·))
    (hocc : ∀ ev ∈ trace, 0 ≤ ev.2.2.2) :
    (swiftCacheRun cf ca B theta b (SwiftCacheState.init N) trace).nonneg :=
  swiftCacheRun_nonneg_of_isChain (SwiftCacheState.nonneg_init N) ht₀ ht₁
    (fun _ ↦ le_rfl) htime hage hocc

/-- Concrete multi-request execution witness on `N = 2` starting from `SwiftCacheState.init 2`,
verifying that after two requests for item `0` followed by a cache-hit third request for item `0`
under tight budget `B = 1 / 4`, SwiftCache produces strictly positive interarrival estimates,
refresh-rate estimates, holding timers, and dual occupancy multiplier `alpha`, and leaves the timer
unchanged on the cache hit. -/
theorem swiftCacheRun_active_witness :
    let b : Fin 2 → ℝ := ![2, 1]
    let trace : List (Fin 2 × ℝ × ℝ × ℝ) :=
      [(0, 2, 4, 2), (0, 4, 10, 2), (0, 9 / 2, 11, 2)]
    let st₂ := swiftCacheRun 10 1 (1 / 4) (1 / 2) b (SwiftCacheState.init 2) (trace.take 2)
    let st₃ := swiftCacheRun 10 1 (1 / 4) (1 / 2) b (SwiftCacheState.init 2) trace
    st₃.nonneg ∧ 0 < st₂.eit 0 ∧ 0 < st₂.lamHat 0 ∧ 1 < st₂.tau 0 ∧
      0 < st₂.alpha ∧ st₃.tau = st₂.tau ∧ 0 < st₃.alpha := by
  dsimp only
  set b : Fin 2 → ℝ := ![2, 1]
  set st₁ := swiftCacheStep 10 1 (1 / 4) (1 / 2) b (SwiftCacheState.init 2) 0 2 4 2
  set st₂ := swiftCacheStep 10 1 (1 / 4) (1 / 2) b st₁ 0 4 10 2
  set st₃ := swiftCacheStep 10 1 (1 / 4) (1 / 2) b st₂ 0 (9 / 2) 11 2
  have hst₃_nn : st₃.nonneg := by
    refine swiftCacheRun_init_nonneg (N := 2) (cf := 10) (ca := 1) (B := 1 / 4) (theta := 1 / 2)
      (b := b) (trace := [(0, 2, 4, 2), (0, 4, 10, 2), (0, 9 / 2, 11, 2)])
      (by norm_num) (by norm_num) (by norm_num) ?_ (by simp)
    intro m
    fin_cases m <;> norm_num
  have hst₁_eit0 : st₁.eit 0 = 1 := by
    dsimp [st₁]; norm_num [emaUpdate]
  have hst₁_eit1 : st₁.eit 1 = 0 := by
    dsimp [st₁]; norm_num
  have hmax₁ : maxEit st₁.eit = 1 := by
    rw [maxEit_eq_sup']
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun m _ ↦ ?_
      fin_cases m <;> simp [hst₁_eit0, hst₁_eit1]
    · exact (hst₁_eit0.symm.le).trans (Finset.le_sup' st₁.eit (Finset.mem_univ 0))
  have hst₁_bBar : st₁.bBar = 1 := by
    dsimp [st₁]; norm_num [emaUpdate]
  have hst₁_alpha : st₁.alpha = 3 / 4 := by
    dsimp [st₁]
    rw [swiftCacheStep_def]
    dsimp only
    change (if 0 < maxEit st₁.eit then max 0 ((st₁.bBar - 1 / 4) / maxEit st₁.eit) else 0) = 3 / 4
    rw [hmax₁, hst₁_bBar]
    norm_num
  have hst₁_lam0 : st₁.lamHat 0 = 1 := by
    dsimp [st₁]
    rw [swiftCacheStep_def]
    norm_num [emaUpdate]
  have hst₁_tau0 : st₁.tau 0 = 0 := by
    dsimp [st₁]
    rw [swiftCacheStep_def]
    norm_num [swiftCacheTimer]
  have hst₁_tBar0 : st₁.tBar 0 = 2 := by
    dsimp [st₁]; rw [swiftCacheStep_def]; norm_num
  have hst₁_sBar0 : st₁.sBar 0 = 2 := by
    dsimp [st₁]; norm_num
  have hst₁_delta0 : st₁.delta 0 = 4 := by
    dsimp [st₁]; rw [swiftCacheStep_def]; norm_num
  have hst₂_eit0 : st₂.eit 0 = 3 / 2 := by
    dsimp [st₂]; norm_num [hst₁_eit0, hst₁_sBar0, emaUpdate]
  have hst₂_lam0 : st₂.lamHat 0 = 2 := by
    dsimp [st₂]
    rw [swiftCacheStep_def]
    dsimp only
    rw [hst₁_tBar0, hst₁_tau0, hst₁_lam0, hst₁_delta0]
    norm_num [emaUpdate]
  have hst₂_tau0 : st₂.tau 0 = Real.sqrt (39 / 2) - 1 := by
    dsimp [st₂]
    rw [swiftCacheStep_def]
    dsimp only
    rw [hst₁_tBar0, hst₁_tau0, hst₁_lam0, hst₁_delta0, hst₁_eit0, hst₁_alpha]
    norm_num [b, emaUpdate, swiftCacheTimer]
  have hsqrt_gt : 4 < Real.sqrt (39 / 2) := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 39 / 2)
    nlinarith [Real.sqrt_nonneg (39 / 2)]
  have hst₂_tau0_gt1 : 1 < st₂.tau 0 := by linarith
  have hst₂_tBar0 : st₂.tBar 0 = 4 := by
    dsimp [st₂]; rw [swiftCacheStep_def]; dsimp only
    rw [hst₁_tBar0, hst₁_tau0]; norm_num
  have hst₂_sBar0 : st₂.sBar 0 = 4 := by
    dsimp [st₂]; norm_num
  have hst₂_bBar : st₂.bBar = 3 / 2 := by
    dsimp [st₂]; norm_num [hst₁_bBar, emaUpdate]
  have hst₂_alpha_pos : 0 < st₂.alpha := by
    dsimp [st₂]
    rw [swiftCacheStep_alpha_pos_iff]
    refine ⟨(maxEit_pos_iff _).mpr ⟨0, ?_⟩, ?_⟩
    · change 0 < st₂.eit 0; linarith
    · change 1 / 4 < st₂.bBar; linarith
  have hhit₃ : 9 / 2 - st₂.tBar 0 < st₂.tau 0 := by
    rw [hst₂_tBar0]; linarith
  have hst₃_tau : st₃.tau = st₂.tau :=
    swiftCacheStep_tau_of_lt 10 1 (1 / 4) (1 / 2) b st₂ 0 (9 / 2) 11 2 hhit₃
  have hst₃_eit0 : st₃.eit 0 = 1 := by
    dsimp [st₃]; norm_num [hst₂_eit0, hst₂_sBar0, emaUpdate]
  have hst₃_bBar : st₃.bBar = 7 / 4 := by
    dsimp [st₃]; norm_num [hst₂_bBar, emaUpdate]
  have hst₃_alpha_pos : 0 < st₃.alpha := by
    dsimp [st₃]
    rw [swiftCacheStep_alpha_pos_iff]
    refine ⟨(maxEit_pos_iff _).mpr ⟨0, ?_⟩, ?_⟩
    · change 0 < st₃.eit 0; linarith
    · change 1 / 4 < st₃.bBar; linarith
  have hrun₂ :
      swiftCacheRun 10 1 (1 / 4) (1 / 2) b (SwiftCacheState.init 2)
        ([(0, 2, 4, 2), (0, 4, 10, 2), (0, 9 / 2, 11, 2)].take 2) = st₂ := rfl
  have hrun₃ :
      swiftCacheRun 10 1 (1 / 4) (1 / 2) b (SwiftCacheState.init 2)
        [(0, 2, 4, 2), (0, 4, 10, 2), (0, 9 / 2, 11, 2)] = st₃ := rfl
  rw [hrun₂, hrun₃]
  exact ⟨hst₃_nn, by linarith, by linarith, hst₂_tau0_gt1, hst₂_alpha_pos, hst₃_tau, hst₃_alpha_pos⟩

/-! ### Model-based percentage cost increase relative to unlimited optimal benchmark -/

/-- Percentage cost increase `100 * ((cMB - unlimitedOptimalCost β cf ca b p lam) / cMB)` of a
model-based caching policy with long-term average cost `cMB` relative to the unlimited-capacity
optimal benchmark cost. -/
noncomputable def percentageCostIncreaseMB {N : ℕ} (cMB β cf ca : ℝ) (b p lam : Fin N → ℝ) : ℝ :=
  100 * ((cMB - unlimitedOptimalCost β cf ca b p lam) / cMB)

/-- Definitional expansion of `percentageCostIncreaseMB`. -/
theorem percentageCostIncreaseMB_def {N : ℕ} (cMB β cf ca : ℝ) (b p lam : Fin N → ℝ) :
    percentageCostIncreaseMB cMB β cf ca b p lam =
      100 * ((cMB - unlimitedOptimalCost β cf ca b p lam) / cMB) :=
  rfl

/-- Strict positivity of `unlimitedOptimalCost` on any nonempty catalog with strictly positive
arrival, fetching, aging, size, popularity, and refresh parameters. -/
theorem unlimitedOptimalCost_pos {N : ℕ} [NeZero N] {β cf ca : ℝ} {b p lam : Fin N → ℝ}
    (hβ : 0 < β) (hcf : 0 < cf) (hca : 0 < ca) (hb : ∀ n, 0 < b n)
    (hp : ∀ n, 0 < p n) (hlam : ∀ n, 0 < lam n) :
    0 < unlimitedOptimalCost β cf ca b p lam := by
  rw [unlimitedOptimalCost_def]
  refine Finset.sum_pos (fun n _ ↦ ?_) Finset.univ_nonempty
  have hcalam : 0 < ca * lam n := mul_pos hca (hlam n)
  have hextra : 0 < 2 * b n * (β * p n / lam n) * (cf / ca) := by
    have hb_pos := hb n
    have hp_pos := hp n
    have hlam_pos := hlam n
    positivity
  have hsq := Real.sq_sqrt (by linarith : 0 ≤ 1 + 2 * b n * (β * p n / lam n) * (cf / ca))
  have hsqrt_gt1 : 1 < Real.sqrt (1 + 2 * b n * (β * p n / lam n) * (cf / ca)) := by
    nlinarith [Real.sqrt_nonneg (1 + 2 * b n * (β * p n / lam n) * (cf / ca))]
  exact mul_pos hcalam (sub_pos.mpr hsqrt_gt1)

/-- For any nonnegative timer vector `τ` with positive `evictionAvgCost`, the percentage cost
increase relative to `unlimitedOptimalCost` is nonnegative, and is strictly less than `100`
whenever `unlimitedOptimalCost` is strictly positive. -/
theorem percentageCostIncreaseMB_bounds_of_evictionAvgCost {N : ℕ} {β cf ca : ℝ}
    {b p lam τ : Fin N → ℝ}
    (hβ : 0 < β) (hcf : 0 ≤ cf) (hca : 0 < ca) (hb : ∀ n, 0 ≤ b n)
    (hp : ∀ n, 0 < p n) (hlam : ∀ n, 0 < lam n) (hτ : ∀ n, 0 ≤ τ n)
    (hc_star : 0 < unlimitedOptimalCost β cf ca b p lam) :
    let cMB := evictionAvgCost β cf ca b p lam τ
    0 ≤ percentageCostIncreaseMB cMB β cf ca b p lam ∧
      percentageCostIncreaseMB cMB β cf ca b p lam < 100 := by
  intro cMB
  have hle : unlimitedOptimalCost β cf ca b p lam ≤ cMB :=
    unlimitedOptimalCost_le_evictionAvgCost hβ hcf hca hb hp hlam hτ
  have hcMB_pos : 0 < cMB := hc_star.trans_le hle
  rw [percentageCostIncreaseMB_def]
  have hsub : 0 ≤ cMB - unlimitedOptimalCost β cf ca b p lam := sub_nonneg.mpr hle
  refine ⟨by positivity, ?_⟩
  have hlt1 : (cMB - unlimitedOptimalCost β cf ca b p lam) / cMB < 1 :=
    (div_lt_one hcMB_pos).mpr (by linarith)
  linarith

/-- Zero-gap characterization for `percentageCostIncreaseMB`: for any nonnegative timer vector `τ`
with strictly positive `evictionAvgCost`, the percentage cost increase vanishes if and only if `τ`
equals the unlimited-capacity optimal timer vector `optimalEvictionTimer β cf ca 0 b p lam`. -/
theorem percentageCostIncreaseMB_eq_zero_iff {N : ℕ} {β cf ca : ℝ}
    {b p lam τ : Fin N → ℝ}
    (hβ : 0 < β) (hcf : 0 ≤ cf) (hca : 0 < ca) (hb : ∀ n, 0 ≤ b n)
    (hp : ∀ n, 0 < p n) (hlam : ∀ n, 0 < lam n) (hτ : ∀ n, 0 ≤ τ n)
    (hcMB : 0 < evictionAvgCost β cf ca b p lam τ) :
    percentageCostIncreaseMB (evictionAvgCost β cf ca b p lam τ) β cf ca b p lam = 0 ↔
      τ = optimalEvictionTimer β cf ca 0 b p lam := by
  rw [percentageCostIncreaseMB_def, mul_eq_zero, div_eq_zero_iff]
  simp only [OfNat.ofNat_ne_zero, hcMB.ne', or_false, false_or, sub_eq_zero]
  exact evictionAvgCost_eq_unlimitedOptimalCost_iff hβ hcf hca hb hp hlam hτ

/-! ### Tabular Q-learning, greedy action selection, and RL comparison metric -/

/-- Single-step tabular Q-learning update on binary caching actions (`false` for serving from
cache without update, `true` for fetching a fresh copy), updating entry `(s, u)` toward
`reward + γ * max (Q sNext false) (Q sNext true)` with learning rate `α`. -/
noncomputable def qLearningUpdate {S : Type*} [DecidableEq S] (Q : S → Bool → ℝ)
    (s sNext : S) (u : Bool) (α γ reward : ℝ) : S → Bool → ℝ :=
  Function.update Q s
    (Function.update (Q s) u
      (Q s u + α * (reward + γ * max (Q sNext false) (Q sNext true) - Q s u)))

/-- Definitional expansion of `qLearningUpdate`. -/
theorem qLearningUpdate_def {S : Type*} [DecidableEq S] (Q : S → Bool → ℝ)
    (s sNext : S) (u : Bool) (α γ reward : ℝ) :
    qLearningUpdate Q s sNext u α γ reward =
      Function.update Q s
        (Function.update (Q s) u
          (Q s u + α * (reward + γ * max (Q sNext false) (Q sNext true) - Q s u))) :=
  rfl

@[simp, grind =]
theorem qLearningUpdate_same {S : Type*} [DecidableEq S] (Q : S → Bool → ℝ)
    (s sNext : S) (u : Bool) (α γ reward : ℝ) :
    qLearningUpdate Q s sNext u α γ reward s u =
      Q s u + α * (reward + γ * max (Q sNext false) (Q sNext true) - Q s u) := by
  simp [qLearningUpdate]

@[simp, grind =]
theorem qLearningUpdate_ne_state {S : Type*} [DecidableEq S] (Q : S → Bool → ℝ)
    (s sNext s' : S) (u u' : Bool) (α γ reward : ℝ) (hs : s' ≠ s) :
    qLearningUpdate Q s sNext u α γ reward s' u' = Q s' u' := by
  simp [qLearningUpdate, hs]

@[simp, grind =]
theorem qLearningUpdate_ne_action {S : Type*} [DecidableEq S] (Q : S → Bool → ℝ)
    (s sNext : S) (u u' : Bool) (α γ reward : ℝ) (hu : u' ≠ u) :
    qLearningUpdate Q s sNext u α γ reward s u' = Q s u' := by
  simp [qLearningUpdate, hu]

/-- At the updated state-action pair `(s, u)`, `qLearningUpdate` is an exponential moving average
between `Q s u` and the Bellman target `reward + γ * max (Q sNext false) (Q sNext true)`. -/
theorem qLearningUpdate_same_eq_emaUpdate {S : Type*} [DecidableEq S] (Q : S → Bool → ℝ)
    (s sNext : S) (u : Bool) (α γ reward : ℝ) :
    qLearningUpdate Q s sNext u α γ reward s u =
      emaUpdate α (Q s u) (reward + γ * max (Q sNext false) (Q sNext true)) := by
  rw [qLearningUpdate_same, emaUpdate_def]
  ring

/-- Cost-minimizing greedy binary caching action `argmin_{u ∈ {false, true}} Q(s, u)` at state
`s`, selecting `true` (cache fetch) when `Q s true ≤ Q s false` and `false` otherwise. -/
noncomputable def qGreedyAction {S : Type*} (Q : S → Bool → ℝ) (s : S) : Bool :=
  if Q s true ≤ Q s false then true else false

/-- Definitional expansion of `qGreedyAction`. -/
theorem qGreedyAction_def {S : Type*} (Q : S → Bool → ℝ) (s : S) :
    qGreedyAction Q s = if Q s true ≤ Q s false then true else false :=
  rfl

/-- `qGreedyAction Q s` minimizes `Q s u` over all binary actions `u : Bool`. -/
theorem qGreedyAction_le {S : Type*} (Q : S → Bool → ℝ) (s : S) (u : Bool) :
    Q s (qGreedyAction Q s) ≤ Q s u := by
  cases u <;> rw [qGreedyAction_def] <;> split_ifs <;> linarith

/-- At state `s`, evaluating `Q s` at `qGreedyAction Q s` yields `min (Q s false) (Q s true)`. -/
theorem apply_qGreedyAction {S : Type*} (Q : S → Bool → ℝ) (s : S) :
    Q s (qGreedyAction Q s) = min (Q s false) (Q s true) := by
  rw [qGreedyAction_def]
  split_ifs with h
  · exact (min_eq_right h).symm
  · push Not at h
    exact (min_eq_left h.le).symm

/-- Sign-duality between reward-maximization `qLearningUpdate` on `-C` with `reward = -cost` and
the cost-minimization Bellman target `cost + γ * C sNext (qGreedyAction C sNext)`. -/
theorem qLearningUpdate_neg_eq_min {S : Type*} [DecidableEq S] (C : S → Bool → ℝ)
    (s sNext : S) (u : Bool) (α γ cost : ℝ) :
    -qLearningUpdate (fun x a ↦ -C x a) s sNext u α γ (-cost) s u =
      C s u + α * (cost + γ * C sNext (qGreedyAction C sNext) - C s u) := by
  rw [qLearningUpdate_same, apply_qGreedyAction C sNext]
  have hmax_neg : max (-C sNext false) (-C sNext true) = -min (C sNext false) (C sNext true) := by
    rcases le_total (C sNext false) (C sNext true) with h | h
    · rw [min_eq_left h, max_eq_left (neg_le_neg h)]
    · rw [min_eq_right h, max_eq_right (neg_le_neg h)]
  rw [hmax_neg]
  ring

/-- Percentage cost increase `100 * ((cMF - cMB) / cMB)` of a model-free reinforcement learning
policy with long-term average cost `cMF` relative to the model-based SwiftCache policy cost
`cMB`. -/
noncomputable def percentageCostIncreaseMF (cMF cMB : ℝ) : ℝ :=
  100 * ((cMF - cMB) / cMB)

/-- Definitional expansion of `percentageCostIncreaseMF`. -/
theorem percentageCostIncreaseMF_def (cMF cMB : ℝ) :
    percentageCostIncreaseMF cMF cMB = 100 * ((cMF - cMB) / cMB) :=
  rfl

/-- For `0 < cMB`, `percentageCostIncreaseMF cMF cMB` is strictly positive (favoring SwiftCache)
if and only if `cMB < cMF`. -/
theorem percentageCostIncreaseMF_pos_iff {cMF cMB : ℝ} (hcMB : 0 < cMB) :
    0 < percentageCostIncreaseMF cMF cMB ↔ cMB < cMF := by
  rw [percentageCostIncreaseMF_def, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 100),
    div_pos_iff_of_pos_right hcMB, sub_pos]

/-- For `0 < cMB`, `percentageCostIncreaseMF cMF cMB` is strictly negative (favoring reinforcement
learning) if and only if `cMF < cMB`. -/
theorem percentageCostIncreaseMF_neg_iff {cMF cMB : ℝ} (hcMB : 0 < cMB) :
    percentageCostIncreaseMF cMF cMB < 0 ↔ cMF < cMB := by
  rw [percentageCostIncreaseMF_def]
  constructor
  · intro h
    have hdiv : (cMF - cMB) / cMB < 0 := by linarith
    rcases div_neg_iff.mp hdiv with ⟨_, hneg⟩ | ⟨hlt, _⟩
    · linarith
    · linarith
  · intro hlt
    have hdiv : (cMF - cMB) / cMB < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hlt) hcMB
    linarith

/-- For `0 < cMB`, `percentageCostIncreaseMF cMF cMB` vanishes if and only if `cMF = cMB`. -/
theorem percentageCostIncreaseMF_eq_zero_iff {cMF cMB : ℝ} (hcMB : 0 < cMB) :
    percentageCostIncreaseMF cMF cMB = 0 ↔ cMF = cMB := by
  rw [percentageCostIncreaseMF_def, mul_eq_zero, div_eq_zero_iff]
  simp [hcMB.ne', sub_eq_zero]

/-- Monotone equivalence between the two percentage cost increase metrics: when `0 < cMB`,
`0 < cMF`, and `0 < unlimitedOptimalCost β cf ca b p lam`, SwiftCache achieves strictly smaller
benchmark percentage cost increase than reinforcement learning if and only if
`0 < percentageCostIncreaseMF cMF cMB`. -/
theorem percentageCostIncreaseMB_lt_iff_percentageCostIncreaseMF_pos {N : ℕ}
    {cMF cMB β cf ca : ℝ} {b p lam : Fin N → ℝ}
    (hcMB : 0 < cMB) (hcMF : 0 < cMF) (hc_star : 0 < unlimitedOptimalCost β cf ca b p lam) :
    percentageCostIncreaseMB cMB β cf ca b p lam <
        percentageCostIncreaseMB cMF β cf ca b p lam ↔
      0 < percentageCostIncreaseMF cMF cMB := by
  rw [percentageCostIncreaseMF_pos_iff hcMB, percentageCostIncreaseMB_def,
    percentageCostIncreaseMB_def, mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 100),
    sub_div, sub_div, div_self hcMB.ne', div_self hcMF.ne', sub_lt_sub_iff_left,
    div_lt_div_iff₀ hcMF hcMB, mul_lt_mul_iff_right₀ hc_star]

/-! ### Gamma interarrival distribution family and renewal rate invariance -/

/-- Law of per-item request interarrival times modeled by a Gamma distribution with shape `ω` and
scale `1 / (ω * β * p_n)` (equivalently rate `ω * β * p_n` in Mathlib's shape-rate
parameterization of `ProbabilityTheory.gammaMeasure`). -/
noncomputable def gammaInterarrivalLaw (ω β p_n : ℝ) : Measure ℝ :=
  gammaMeasure ω (ω * β * p_n)

/-- Definitional expansion of `gammaInterarrivalLaw`. -/
theorem gammaInterarrivalLaw_def (ω β p_n : ℝ) :
    gammaInterarrivalLaw ω β p_n = gammaMeasure ω (ω * β * p_n) :=
  rfl

/-- `gammaInterarrivalLaw ω β p_n` is a probability measure whenever `0 < ω`, `0 < β`, and
`0 < p_n`. -/
theorem isProbabilityMeasure_gammaInterarrivalLaw {ω β p_n : ℝ}
    (hω : 0 < ω) (hβ : 0 < β) (hp : 0 < p_n) :
    IsProbabilityMeasure (gammaInterarrivalLaw ω β p_n) := by
  rw [gammaInterarrivalLaw_def]
  exact isProbabilityMeasure_gammaMeasure hω (by positivity)

/-- Almost every draw from `gammaInterarrivalLaw ω β p_n` is strictly positive. -/
theorem ae_pos_gammaInterarrivalLaw (ω β p_n : ℝ) :
    ∀ᵐ x ∂(gammaInterarrivalLaw ω β p_n), 0 < x :=
  TauCeti.Probability.ae_pos_gammaMeasure ω (ω * β * p_n)

/-- Integrability of the identity under `gammaInterarrivalLaw ω β p_n` for `0 < ω`, `0 < β`, and
`0 < p_n`. -/
theorem integrable_id_gammaInterarrivalLaw {ω β p_n : ℝ}
    (hω : 0 < ω) (hβ : 0 < β) (hp : 0 < p_n) :
    Integrable id (gammaInterarrivalLaw ω β p_n) := by
  rw [gammaInterarrivalLaw_def]
  change Integrable (fun x ↦ x) (gammaMeasure ω (ω * β * p_n))
  simpa only [pow_one] using
    TauCeti.Probability.integrable_pow_gammaMeasure hω (by positivity) 1

/-- Square-integrability (`MemLp id 2`) of the identity under `gammaInterarrivalLaw ω β p_n` for
`0 < ω`, `0 < β`, and `0 < p_n`. -/
theorem memLp_id_gammaInterarrivalLaw {ω β p_n : ℝ}
    (hω : 0 < ω) (hβ : 0 < β) (hp : 0 < p_n) :
    MemLp id 2 (gammaInterarrivalLaw ω β p_n) :=
  TauCeti.Probability.memLp_id_gammaMeasure hω (by positivity)

/-- Constant mean interarrival time across the Gamma family: for all `0 < ω`, `0 < β`, and
`0 < p_n`, the mean of `gammaInterarrivalLaw ω β p_n` is `1 / (β * p_n)`, independent of `ω`. -/
theorem integral_id_gammaInterarrivalLaw {ω β p_n : ℝ}
    (hω : 0 < ω) (hβ : 0 < β) (hp : 0 < p_n) :
    ∫ x, x ∂(gammaInterarrivalLaw ω β p_n) = 1 / (β * p_n) := by
  rw [gammaInterarrivalLaw_def, TauCeti.Probability.integral_id_gammaMeasure hω (by positivity)]
  have hω_ne : ω ≠ 0 := hω.ne'
  field_simp

/-- Variance formula across the Gamma interarrival family: for all `0 < ω`, `0 < β`, and
`0 < p_n`, the variance of `gammaInterarrivalLaw ω β p_n` equals `1 / (ω * (β * p_n) ^ 2)`. -/
theorem variance_id_gammaInterarrivalLaw {ω β p_n : ℝ}
    (hω : 0 < ω) (hβ : 0 < β) (hp : 0 < p_n) :
    variance id (gammaInterarrivalLaw ω β p_n) = 1 / (ω * (β * p_n) ^ 2) := by
  rw [gammaInterarrivalLaw_def, TauCeti.Probability.variance_id_gammaMeasure hω (by positivity)]
  have hω_ne : ω ≠ 0 := hω.ne'
  field_simp

/-- Strict inverse monotonicity of interarrival variance in the shape parameter `ω` on `(0, ∞)`. -/
theorem strictAntiOn_variance_gammaInterarrivalLaw {β p_n : ℝ} (hβ : 0 < β) (hp : 0 < p_n) :
    StrictAntiOn (fun ω ↦ variance id (gammaInterarrivalLaw ω β p_n)) (Ioi 0) := by
  intro ω₁ hω₁ ω₂ hω₂ hlt
  have hω₁' : 0 < ω₁ := hω₁
  have hω₂' : 0 < ω₂ := hω₂
  dsimp only
  rw [variance_id_gammaInterarrivalLaw hω₁' hβ hp, variance_id_gammaInterarrivalLaw hω₂' hβ hp]
  have hbp2 : 0 < (β * p_n) ^ 2 := sq_pos_of_pos (mul_pos hβ hp)
  exact one_div_lt_one_div_of_lt (mul_pos hω₁' hbp2) (mul_lt_mul_of_pos_right hlt hbp2)

/-- At `ω = 1`, `gammaInterarrivalLaw 1 β p_n` coincides identically with the exponential
distribution `expMeasure (β * p_n)` of rate `β * p_n`. -/
@[simp, grind =]
theorem gammaInterarrivalLaw_one (β p_n : ℝ) :
    gammaInterarrivalLaw 1 β p_n = expMeasure (β * p_n) := by
  rw [gammaInterarrivalLaw_def, one_mul]
  rfl

/-- Almost-sure renewal arrival rate invariance across the Gamma interarrival family: for any
`0 < ω`, `0 < β`, `0 < p_n` and any probability space `(Ω, P)` with pairwise independent
nonnegative increments `T : ℕ → Ω → ℝ≥0` whose real coercions have law
`gammaInterarrivalLaw ω β p_n`, the empirical arrival rate
`(renewalCountNat T t ω₀ : ℝ) / (t : ℝ)` converges almost surely to `β * p_n` as `t → ∞`. -/
theorem ae_tendsto_renewalCountNat_gammaInterarrivalLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ≥0} {ω β p_n : ℝ}
    (hω : 0 < ω) (hβ : 0 < β) (hp : 0 < p_n)
    (hindep : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hlaw : ∀ k, HasLaw (fun ω₀ ↦ (T k ω₀ : ℝ)) (gammaInterarrivalLaw ω β p_n) P) :
    ∀ᵐ ω₀ ∂P,
      Tendsto (fun t : ℝ≥0 ↦ (TauCeti.Probability.renewalCountNat T t ω₀ : ℝ) / (t : ℝ))
        atTop (𝓝 (β * p_n)) := by
  have hmean : (∫⁻ ω₀, (T 0 ω₀ : ℝ≥0∞) ∂P).toReal = (β * p_n)⁻¹ := by
    have h := integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω₀ ↦ (T 0 ω₀).coe_nonneg)
      (hlaw 0).aemeasurable.aestronglyMeasurable
    rw [(hlaw 0).integral_eq, integral_id_gammaInterarrivalLaw hω hβ hp, one_div] at h
    simpa only [ENNReal.ofReal_coe_nnreal] using h.symm
  have hid : ∀ k, IdentDistrib (T k) (T 0) P P :=
    fun k ↦ (hlaw k).identDistrib_nnreal (hlaw 0)
  simpa only [ENNReal.toReal_inv, hmean, inv_inv] using
    TauCeti.Probability.ae_tendsto_renewalCountNat_div hindep hid

/-- Canonical product-space realization of the Gamma interarrival renewal process: for every
`0 < ω`, `0 < β`, and `0 < p_n`, the countable product space `ℕ → ℝ` equipped with
`Measure.infinitePi (fun _ ↦ gammaInterarrivalLaw ω β p_n)` and nonnegative increments
`T k ω₀ = Real.toNNReal (ω₀ k)` is a probability space satisfying mutual (and pairwise)
independence, exact marginal law `gammaInterarrivalLaw ω β p_n`, and almost-sure long-run arrival
rate `β * p_n`. -/
theorem exists_gammaInterarrival_renewal_realization {ω β p_n : ℝ}
    (hω : 0 < ω) (hβ : 0 < β) (hp : 0 < p_n) :
    let μ := gammaInterarrivalLaw ω β p_n
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
    let T : ℕ → (ℕ → ℝ) → ℝ≥0 := fun k ω₀ ↦ Real.toNNReal (ω₀ k)
    IsProbabilityMeasure P ∧
      Pairwise (fun i j ↦ IndepFun (T i) (T j) P) ∧
      (∀ k, HasLaw (fun ω₀ ↦ (T k ω₀ : ℝ)) μ P) ∧
      (∀ᵐ ω₀ ∂P,
        Tendsto (fun t : ℝ≥0 ↦ (TauCeti.Probability.renewalCountNat T t ω₀ : ℝ) / (t : ℝ))
          atTop (𝓝 (β * p_n))) := by
  intro μ P T
  have hprob_μ : IsProbabilityMeasure μ := isProbabilityMeasure_gammaInterarrivalLaw hω hβ hp
  have hprob_P : IsProbabilityMeasure P := inferInstance
  have hiindep_coord : iIndepFun (fun k (ω₀ : ℕ → ℝ) ↦ ω₀ k) P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)
  have hpair_coord : Pairwise fun i j ↦ IndepFun (fun ω₀ : ℕ → ℝ ↦ ω₀ i) (fun ω₀ ↦ ω₀ j) P :=
    fun _ _ hij ↦ hiindep_coord.indepFun hij
  have hpair_T : Pairwise fun i j ↦ IndepFun (T i) (T j) P :=
    fun i j hij ↦ (hpair_coord hij).comp measurable_real_toNNReal measurable_real_toNNReal
  have hlaw_T : ∀ k, HasLaw (fun ω₀ : ℕ → ℝ ↦ (T k ω₀ : ℝ)) μ P := by
    intro k
    have hlaw_coord : HasLaw (fun ω₀ : ℕ → ℝ ↦ ω₀ k) μ P :=
      ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) k⟩
    have hae_pos_coord : ∀ᵐ ω₀ ∂P, 0 < ω₀ k :=
      (hlaw_coord.ae_iff measurableSet_Ioi.mem).mpr (ae_pos_gammaInterarrivalLaw ω β p_n)
    have hae_eq : (fun ω₀ : ℕ → ℝ ↦ (T k ω₀ : ℝ)) =ᵐ[P] fun ω₀ ↦ ω₀ k := by
      filter_upwards [hae_pos_coord] with ω₀ hω₀
      exact Real.coe_toNNReal (ω₀ k) hω₀.le
    exact hlaw_coord.congr hae_eq
  exact ⟨hprob_P, hpair_T, hlaw_T,
    ae_tendsto_renewalCountNat_gammaInterarrivalLaw hω hβ hp hpair_T hlaw_T⟩

end Papers.arxiv_2402_17111

end
