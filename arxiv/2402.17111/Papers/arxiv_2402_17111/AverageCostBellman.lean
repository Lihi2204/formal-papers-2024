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
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2402_17111.BellmanThreshold
public import Papers.arxiv_2402_17111.OptimalPolicy

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Average-Cost Bellman Optimality and Vanishing-Discount Limit for Poisson Caching

Closed-form average-cost Bellman optimality, vanishing-discount Tauberian convergence, and causal
arrival-policy optimality for pull caching under exponential interarrivals (`expMeasure β_n`),
bridging the discounted threshold analysis in `Papers.arxiv_2402_17111.BellmanThreshold` with
the multi-item optimal timers and unlimited-capacity benchmark cost in
`Papers.arxiv_2402_17111.OptimalPolicy` for `arXiv:2402.17111v1` under standard Lean axioms:

1. **Closed-form average-cost Bellman optimality equation (ACOE)**: Defines the optimal timer
   `singleItemOptimalTimer`, per-arrival optimal gain `singleItemOptimalGain`, and bounded
   quadratic-spline relative value function `cacheRelativeValue`, evaluating its shifted exponential
   expectation by the Fundamental Theorem of Calculus and establishing `cacheRelativeValue_acoe` and
   exact threshold attainment `cacheRelativeValue_acoe_attainment`.
2. **Vanishing-discount Tauberian limit**: Proves the uniform `b_n * cf` error bound between
   `infiniteDiscountedCacheValue` under `expMeasure β_n` and `singleItemOptimalGain / (1 - q)`
   (`abs_infiniteDiscountedCacheValue_sub_gain_div_le`), deducing `(1 - q) *
   infiniteDiscountedCacheValue q ... → singleItemOptimalGain` as `q → 1⁻`.
3. **Causal arrival-policy verification and multi-item benchmark bridge**: Defines causal
   arrival-time policies `CausalArrivalPolicy`, rollout cache ages `arrivalRolloutAge`, and the
   stationary threshold policy `thresholdArrivalPolicy`, proving the `m`-step expected-cost lower
   bound `causalArrivalPolicy_avgCost_ge`, exact Cesàro convergence
   `tendsto_thresholdArrivalPolicy_cesaro`, and the multi-item causal arrival-policy lower bound and
   attainment of `unlimitedOptimalCost` (`multiItem_causalArrivalPolicy_avgCost_ge`,
   `tendsto_multiItem_thresholdArrivalPolicy_unlimitedOptimalCost`).

## Main declarations

* `Papers.arxiv_2402_17111.singleItemOptimalTimer`, `Papers.arxiv_2402_17111.singleItemOptimalGain`,
  `mul_singleItemOptimalGain_eq`: optimal timer and per-arrival/continuous-time
  optimal gains.
* `Papers.arxiv_2402_17111.cacheRelativeValue`, `Papers.arxiv_2402_17111.cacheRelativeValue_bounds`,
  `Papers.arxiv_2402_17111.integral_cacheRelativeValue_expMeasure_of_ge`,
  `Papers.arxiv_2402_17111.integral_cacheRelativeValue_expMeasure_of_le`,
  `Papers.arxiv_2402_17111.cacheRelativeValue_acoe`,
  `cacheRelativeValue_acoe_attainment`: bounded quadratic-spline relative value
  function and exact average-cost Bellman equation.
* `Papers.arxiv_2402_17111.abs_infiniteDiscountedCacheValue_sub_gain_div_le`,
  `tendsto_one_sub_mul_infiniteDiscountedCacheValue`: uniform discounted value
  approximation and vanishing-discount limit.
* `Papers.arxiv_2402_17111.CausalArrivalPolicy`, `Papers.arxiv_2402_17111.arrivalRolloutAge`,
  `Papers.arxiv_2402_17111.thresholdPrefixAge`, `Papers.arxiv_2402_17111.thresholdArrivalPolicy`,
  `Papers.arxiv_2402_17111.measurable_thresholdArrivalPolicy`,
  `Papers.arxiv_2402_17111.causalArrivalPolicy_avgCost_ge`,
  `Papers.arxiv_2402_17111.tendsto_thresholdArrivalPolicy_cesaro`,
  `Papers.arxiv_2402_17111.singleItemOptimalTimer_eq_optimalEvictionTimerItem`,
  `Papers.arxiv_2402_17111.sum_mul_singleItemOptimalGain_eq_unlimitedOptimalCost`,
  `Papers.arxiv_2402_17111.multiItem_causalArrivalPolicy_avgCost_ge`,
  `Papers.arxiv_2402_17111.tendsto_multiItem_thresholdArrivalPolicy_unlimitedOptimalCost`: causal
  arrival-policy optimality, Cesàro attainment, and multi-item `OptimalPolicy` bridge.

## Source correspondence

* Appendix vanishing-discount and average-cost analysis (`arXiv:2402.17111v1`, Section III
  Proposition 1 and Appendix): `singleItemOptimalTimer`, `singleItemOptimalGain`,
  `cacheRelativeValue`, `integral_cacheRelativeValue_expMeasure_of_le`, `cacheRelativeValue_acoe`,
  `abs_infiniteDiscountedCacheValue_sub_gain_div_le`,
  `tendsto_one_sub_mul_infiniteDiscountedCacheValue`, `CausalArrivalPolicy`, `arrivalRolloutAge`,
  `thresholdArrivalPolicy`, `causalArrivalPolicy_avgCost_ge`,
  `tendsto_thresholdArrivalPolicy_cesaro`, `singleItemOptimalTimer_eq_optimalEvictionTimerItem`,
  `sum_mul_singleItemOptimalGain_eq_unlimitedOptimalCost`,
  `multiItem_causalArrivalPolicy_avgCost_ge`,
  `tendsto_multiItem_thresholdArrivalPolicy_unlimitedOptimalCost`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2402_17111

/-! ### Average-cost Bellman optimality and vanishing-discount limit for Poisson arrivals -/

/-- Closed-form optimal holding timer `(sqrt(1 + 2 * b_n * (β_n * cf) / (ca * lam_n)) - 1) / β_n`
for a single dynamic item under Poisson request arrival rate `β_n`. -/
noncomputable def singleItemOptimalTimer (β_n cf ca b_n lam_n : ℝ) : ℝ :=
  (Real.sqrt (1 + 2 * b_n * (β_n * cf) / (ca * lam_n)) - 1) / β_n

/-- Definitional expansion of `singleItemOptimalTimer`. -/
theorem singleItemOptimalTimer_def (β_n cf ca b_n lam_n : ℝ) :
    singleItemOptimalTimer β_n cf ca b_n lam_n =
      (Real.sqrt (1 + 2 * b_n * (β_n * cf) / (ca * lam_n)) - 1) / β_n := rfl

/-- `singleItemOptimalTimer` is nonnegative for positive arrival/aging rates and nonnegative
fetching/size parameters. -/
theorem singleItemOptimalTimer_nonneg {β_n cf ca b_n lam_n : ℝ}
    (hβ : 0 < β_n) (hcf : 0 ≤ cf) (hca : 0 < ca) (hb : 0 ≤ b_n) (hlam : 0 < lam_n) :
    0 ≤ singleItemOptimalTimer β_n cf ca b_n lam_n := by
  rw [singleItemOptimalTimer_def]
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ 1 + 2 * b_n * (β_n * cf) / (ca * lam_n))
  have h1 : 1 ≤ Real.sqrt (1 + 2 * b_n * (β_n * cf) / (ca * lam_n)) := by
    have hrad : 1 ≤ 1 + 2 * b_n * (β_n * cf) / (ca * lam_n) :=
      le_add_of_nonneg_right (by positivity)
    nlinarith [Real.sqrt_nonneg (1 + 2 * b_n * (β_n * cf) / (ca * lam_n))]
  exact div_nonneg (sub_nonneg.mpr h1) hβ.le

/-- Defining quadratic balance identity satisfied by `singleItemOptimalTimer`. -/
theorem singleItemOptimalTimer_quad_eq {β_n cf ca b_n lam_n : ℝ}
    (hβ : 0 < β_n) (hcf : 0 ≤ cf) (hca : 0 < ca) (hb : 0 ≤ b_n) (hlam : 0 < lam_n) :
    let τ := singleItemOptimalTimer β_n cf ca b_n lam_n
    ca * lam_n * τ + (1 / 2) * (ca * lam_n) * β_n * τ ^ 2 = b_n * cf := by
  intro τ
  have hrad : 0 ≤ 1 + 2 * b_n * (β_n * cf) / (ca * lam_n) := by positivity
  have h1β : 1 + β_n * τ = Real.sqrt (1 + 2 * b_n * (β_n * cf) / (ca * lam_n)) := by
    dsimp only [τ]; rw [singleItemOptimalTimer_def, mul_div_cancel₀ _ hβ.ne']; ring
  have hsq : (1 + β_n * τ) ^ 2 = 1 + 2 * b_n * (β_n * cf) / (ca * lam_n) := by
    rw [h1β, Real.sq_sqrt hrad]
  have hmul : ca * lam_n * (1 + β_n * τ) ^ 2 = ca * lam_n + 2 * b_n * (β_n * cf) := by
    rw [hsq, mul_add, mul_one, mul_div_cancel₀ _ (mul_pos hca hlam).ne']
  nlinarith

/-- Optimal average cost per Poisson arrival `ca * lam_n * singleItemOptimalTimer`. -/
noncomputable def singleItemOptimalGain (β_n cf ca b_n lam_n : ℝ) : ℝ :=
  ca * lam_n * singleItemOptimalTimer β_n cf ca b_n lam_n

/-- Definitional expansion of `singleItemOptimalGain`. -/
theorem singleItemOptimalGain_def (β_n cf ca b_n lam_n : ℝ) :
    singleItemOptimalGain β_n cf ca b_n lam_n =
      ca * lam_n * singleItemOptimalTimer β_n cf ca b_n lam_n := rfl

/-- Per-unit continuous-time optimal cost `β_n * singleItemOptimalGain`. -/
theorem mul_singleItemOptimalGain_eq {β_n : ℝ} (hβ : β_n ≠ 0) (cf ca b_n lam_n : ℝ) :
    β_n * singleItemOptimalGain β_n cf ca b_n lam_n =
      ca * lam_n * (Real.sqrt (1 + 2 * b_n * (β_n * cf) / (ca * lam_n)) - 1) := by
  rw [singleItemOptimalGain_def, singleItemOptimalTimer_def]; field_simp

/-- Bounded quadratic-spline relative value function solving the average-cost Bellman equation
under `expMeasure β_n`. -/
noncomputable def cacheRelativeValue (β_n cf ca b_n lam_n s : ℝ) : ℝ :=
  let τ := singleItemOptimalTimer β_n cf ca b_n lam_n
  if s ≤ τ then -(ca * lam_n) * (τ - s) - (1 / 2) * (ca * lam_n) * β_n * (τ - s) ^ 2 else 0

/-- Definitional expansion of `cacheRelativeValue`. -/
theorem cacheRelativeValue_def (β_n cf ca b_n lam_n s : ℝ) :
    cacheRelativeValue β_n cf ca b_n lam_n s =
      let τ := singleItemOptimalTimer β_n cf ca b_n lam_n
      if s ≤ τ then
        -(ca * lam_n) * (τ - s) - (1 / 2) * (ca * lam_n) * β_n * (τ - s) ^ 2
      else 0 := rfl

private lemma cacheRelativeValue_eq_max (β_n cf ca b_n lam_n s : ℝ) :
    cacheRelativeValue β_n cf ca b_n lam_n s =
      -(ca * lam_n) * max (singleItemOptimalTimer β_n cf ca b_n lam_n - s) 0 -
        (1 / 2) * (ca * lam_n) * β_n *
          (max (singleItemOptimalTimer β_n cf ca b_n lam_n - s) 0) ^ 2 := by
  rw [cacheRelativeValue_def]; dsimp only; split_ifs with h
  · rw [max_eq_left (sub_nonneg.mpr h)]
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]; ring

private lemma continuous_cacheRelativeValue (β_n cf ca b_n lam_n : ℝ) :
    Continuous (cacheRelativeValue β_n cf ca b_n lam_n) := by
  rw [funext (cacheRelativeValue_eq_max β_n cf ca b_n lam_n)]; fun_prop

/-- `cacheRelativeValue` is uniformly bounded in `[-(b_n * cf), 0]` for all `s ≥ 0`. -/
theorem cacheRelativeValue_bounds {β_n cf ca b_n lam_n s : ℝ}
    (hβ : 0 < β_n) (hcf : 0 ≤ cf) (hca : 0 < ca) (hb : 0 ≤ b_n) (hlam : 0 < lam_n)
    (hs : 0 ≤ s) :
    -(b_n * cf) ≤ cacheRelativeValue β_n cf ca b_n lam_n s ∧
      cacheRelativeValue β_n cf ca b_n lam_n s ≤ 0 := by
  rw [cacheRelativeValue_def]; dsimp only
  set τ := singleItemOptimalTimer β_n cf ca b_n lam_n
  have hquad : ca * lam_n * τ + (1 / 2) * (ca * lam_n) * β_n * τ ^ 2 = b_n * cf :=
    singleItemOptimalTimer_quad_eq hβ hcf hca hb hlam
  split_ifs with hsτ
  · have hd0 : 0 ≤ τ - s := sub_nonneg.mpr hsτ
    have hdτ : τ - s ≤ τ := sub_le_self τ hs
    have h1 : ca * lam_n * (τ - s) ≤ ca * lam_n * τ :=
      mul_le_mul_of_nonneg_left hdτ (mul_pos hca hlam).le
    have h2 : (1 / 2) * (ca * lam_n) * β_n * (τ - s) ^ 2 ≤
        (1 / 2) * (ca * lam_n) * β_n * τ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0 hdτ 2) (by positivity)
    have hn1 : 0 ≤ ca * lam_n * (τ - s) := by positivity
    have hn2 : 0 ≤ (1 / 2) * (ca * lam_n) * β_n * (τ - s) ^ 2 := by positivity
    exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith [mul_nonneg hb hcf], le_rfl⟩

private lemma expMeasure_Iio_zero (β_n : ℝ) : expMeasure β_n (Iio 0) = 0 :=
  measure_mono_null (fun _ hx ↦ not_lt.mpr (le_of_lt hx))
    (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure β_n))

/-- Shifted relative value functions are integrable against `expMeasure β_n` for `s ≥ 0`. -/
theorem integrable_cacheRelativeValue_shift_expMeasure {β_n cf ca b_n lam_n s : ℝ}
    (hβ : 0 < β_n) (hcf : 0 ≤ cf) (hca : 0 < ca) (hb : 0 ≤ b_n) (hlam : 0 < lam_n)
    (hs : 0 ≤ s) :
    Integrable (fun ξ ↦ cacheRelativeValue β_n cf ca b_n lam_n (s + ξ)) (expMeasure β_n) := by
  have := isProbabilityMeasure_expMeasure hβ
  refine (integrable_const (b_n * cf)).mono'
    ((continuous_cacheRelativeValue β_n cf ca b_n lam_n).comp
      (continuous_const.add continuous_id')).aestronglyMeasurable ?_
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure β_n] with ξ hξ
  have hbnd := cacheRelativeValue_bounds hβ hcf hca hb hlam (add_nonneg hs hξ.le)
  rw [Real.norm_eq_abs, abs_le]; exact ⟨hbnd.1, hbnd.2.trans (mul_nonneg hb hcf)⟩

/-- Above the optimal threshold (`τ ≤ s`), the expected future relative value under
`expMeasure β_n` vanishes identically. -/
theorem integral_cacheRelativeValue_expMeasure_of_ge {β_n cf ca b_n lam_n s : ℝ}
    (hsτ : singleItemOptimalTimer β_n cf ca b_n lam_n ≤ s) :
    ∫ ξ, cacheRelativeValue β_n cf ca b_n lam_n (s + ξ) ∂expMeasure β_n = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure β_n] with ξ hξ
  rw [cacheRelativeValue_def]; dsimp only; exact ite_eq_right (by linarith)

/-- Below the optimal threshold (`0 ≤ s ≤ τ`), the expected future relative value under
`expMeasure β_n` equals `-(1 / 2) * (ca * lam_n) * β_n * (τ - s) ^ 2`. -/
theorem integral_cacheRelativeValue_expMeasure_of_le {β_n cf ca b_n lam_n s : ℝ}
    (hβ : 0 < β_n) (hcf : 0 ≤ cf) (hca : 0 < ca) (hb : 0 ≤ b_n) (hlam : 0 < lam_n)
    (hs : 0 ≤ s) (hsτ : s ≤ singleItemOptimalTimer β_n cf ca b_n lam_n) :
    ∫ ξ, cacheRelativeValue β_n cf ca b_n lam_n (s + ξ) ∂expMeasure β_n =
      -(1 / 2) * (ca * lam_n) * β_n * (singleItemOptimalTimer β_n cf ca b_n lam_n - s) ^ 2 := by
  set τ := singleItemOptimalTimer β_n cf ca b_n lam_n
  set d := τ - s
  have hd : 0 ≤ d := sub_nonneg.mpr hsτ
  have hint_Ioi := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hβ
    (fun ξ ↦ cacheRelativeValue β_n cf ca b_n lam_n (s + ξ))).mp
    (integrable_cacheRelativeValue_shift_expMeasure hβ hcf hca hb hlam hs)
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hβ, ← Ioc_union_Ioi_eq_Ioi hd,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_Ioi.mono_set Ioc_subset_Ioi_self) (hint_Ioi.mono_set (Ioi_subset_Ioi hd))]
  have htail : ∫ ξ in Ioi d, (β_n * Real.exp (-(β_n * ξ))) •
      cacheRelativeValue β_n cf ca b_n lam_n (s + ξ) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun ξ hξ ↦ ?_
    rw [cacheRelativeValue_def]; dsimp only
    rw [ite_eq_right (not_le.mpr (by linarith [mem_Ioi.mp hξ])), smul_zero]
  rw [htail, add_zero]
  let f' (ξ : ℝ) : ℝ := (β_n * Real.exp (-(β_n * ξ))) *
    (-(ca * lam_n) * (d - ξ) - (1 / 2) * (ca * lam_n) * β_n * (d - ξ) ^ 2)
  have hcongr : ∫ ξ in Ioc 0 d, (β_n * Real.exp (-(β_n * ξ))) •
      cacheRelativeValue β_n cf ca b_n lam_n (s + ξ) = ∫ ξ in 0..d, f' ξ := by
    rw [intervalIntegral.integral_of_le hd]
    refine setIntegral_congr_fun measurableSet_Ioc fun ξ hξ ↦ ?_
    rw [smul_eq_mul, cacheRelativeValue_def]; dsimp only
    rw [ite_eq_left (by linarith [hξ.2]), show τ - (s + ξ) = d - ξ by dsimp [d]; ring]
  rw [hcongr]
  let F (ξ : ℝ) : ℝ := (1 / 2) * (ca * lam_n) * β_n * (d - ξ) ^ 2 * Real.exp (-(β_n * ξ))
  have hderiv : ∀ x ∈ uIcc 0 d, HasDerivAt F (f' x) x := fun x _ ↦ by
    have hd1 : HasDerivAt (fun ξ ↦ (d - ξ) ^ 2) (2 * (d - x) ^ (2 - 1) * (0 - 1)) x :=
      ((hasDerivAt_const x d).sub (hasDerivAt_id x)).pow 2
    have hd2 : HasDerivAt (fun ξ ↦ Real.exp (-(β_n * ξ))) (Real.exp (-(β_n * x)) * -(β_n * 1)) x :=
      (((hasDerivAt_id' x).const_mul β_n).neg).exp
    convert ((hd1.const_mul ((1 / 2) * (ca * lam_n) * β_n)).mul hd2) using 1; simp only [f']; ring
  have hf'_cont : Continuous f' := by unfold f'; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf'_cont.intervalIntegrable 0 d)]
  simp only [F, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_mul, sub_zero, neg_zero, Real.exp_zero, mul_one, zero_sub]; ring

/-- Closed-form average-cost Bellman optimality equation under `expMeasure β_n` for all `s ≥ 0`. -/
theorem cacheRelativeValue_acoe {β_n cf ca b_n lam_n s : ℝ}
    (hβ : 0 < β_n) (hcf : 0 ≤ cf) (hca : 0 < ca) (hb : 0 ≤ b_n) (hlam : 0 < lam_n)
    (hs : 0 ≤ s) :
    cacheRelativeValue β_n cf ca b_n lam_n s + singleItemOptimalGain β_n cf ca b_n lam_n =
      min (ca * lam_n * s +
          ∫ ξ, cacheRelativeValue β_n cf ca b_n lam_n (s + ξ) ∂expMeasure β_n)
        (b_n * cf + ∫ ξ, cacheRelativeValue β_n cf ca b_n lam_n ξ ∂expMeasure β_n) := by
  set τ := singleItemOptimalTimer β_n cf ca b_n lam_n
  have hquad : ca * lam_n * τ + (1 / 2) * (ca * lam_n) * β_n * τ ^ 2 = b_n * cf :=
    singleItemOptimalTimer_quad_eq hβ hcf hca hb hlam
  have hint0 : ∫ ξ, cacheRelativeValue β_n cf ca b_n lam_n ξ ∂expMeasure β_n =
      -(1 / 2) * (ca * lam_n) * β_n * τ ^ 2 := by
    simpa [τ] using integral_cacheRelativeValue_expMeasure_of_le hβ hcf hca hb hlam le_rfl
      (singleItemOptimalTimer_nonneg hβ hcf hca hb hlam)
  rw [show b_n * cf + ∫ ξ, cacheRelativeValue β_n cf ca b_n lam_n ξ ∂expMeasure β_n =
      singleItemOptimalGain β_n cf ca b_n lam_n by rw [hint0, singleItemOptimalGain_def]; linarith]
  rcases le_or_gt s τ with hsτ | hτs
  · have hserve : ca * lam_n * s +
        ∫ ξ, cacheRelativeValue β_n cf ca b_n lam_n (s + ξ) ∂expMeasure β_n =
          cacheRelativeValue β_n cf ca b_n lam_n s + singleItemOptimalGain β_n cf ca b_n lam_n := by
      rw [integral_cacheRelativeValue_expMeasure_of_le hβ hcf hca hb hlam hs hsτ,
        cacheRelativeValue_def]; dsimp only; rw [ite_eq_left hsτ, singleItemOptimalGain_def]; ring
    rw [hserve, eq_comm]
    exact min_eq_left (by linarith [(cacheRelativeValue_bounds hβ hcf hca hb hlam hs).2])
  · rw [integral_cacheRelativeValue_expMeasure_of_ge hτs.le, cacheRelativeValue_def]; dsimp only
    rw [ite_eq_right (not_le.mpr hτs), zero_add, add_zero, singleItemOptimalGain_def, eq_comm]
    exact min_eq_right (mul_le_mul_of_nonneg_left hτs.le (mul_pos hca hlam).le)

/-- Threshold attainment of the average-cost Bellman optimality equation: serving (`u = false`)
attains the Bellman minimum iff `s ≤ τ`, and fetching (`u = true`) attains it iff `τ ≤ s`. -/
theorem cacheRelativeValue_acoe_attainment {β_n cf ca b_n lam_n s : ℝ}
    (hβ : 0 < β_n) (hcf : 0 ≤ cf) (hca : 0 < ca) (hb : 0 ≤ b_n) (hlam : 0 < lam_n)
    (hs : 0 ≤ s) :
    let τ := singleItemOptimalTimer β_n cf ca b_n lam_n
    let lhs := cacheRelativeValue β_n cf ca b_n lam_n s + singleItemOptimalGain β_n cf ca b_n lam_n
    (ca * lam_n * s + ∫ ξ, cacheRelativeValue β_n cf ca b_n lam_n (s + ξ) ∂expMeasure β_n = lhs ↔
        s ≤ τ) ∧
      (b_n * cf + ∫ ξ, cacheRelativeValue β_n cf ca b_n lam_n ξ ∂expMeasure β_n = lhs ↔ τ ≤ s) := by
  intro τ lhs
  have hquad : ca * lam_n * τ + (1 / 2) * (ca * lam_n) * β_n * τ ^ 2 = b_n * cf :=
    singleItemOptimalTimer_quad_eq hβ hcf hca hb hlam
  have hint0 : ∫ ξ, cacheRelativeValue β_n cf ca b_n lam_n ξ ∂expMeasure β_n =
      -(1 / 2) * (ca * lam_n) * β_n * τ ^ 2 := by
    simpa [τ] using integral_cacheRelativeValue_expMeasure_of_le hβ hcf hca hb hlam le_rfl
      (singleItemOptimalTimer_nonneg hβ hcf hca hb hlam)
  have hfetch : b_n * cf + ∫ ξ, cacheRelativeValue β_n cf ca b_n lam_n ξ ∂expMeasure β_n =
      singleItemOptimalGain β_n cf ca b_n lam_n := by
    rw [hint0, singleItemOptimalGain_def]; linarith
  have hcl : 0 < ca * lam_n := mul_pos hca hlam
  refine ⟨?_, ?_⟩
  · rcases le_or_gt s τ with hsτ | hτs
    · refine iff_of_true ?_ hsτ
      rw [integral_cacheRelativeValue_expMeasure_of_le hβ hcf hca hb hlam hs hsτ]
      dsimp only [lhs]; rw [cacheRelativeValue_def]; dsimp only
      rw [ite_eq_left hsτ, singleItemOptimalGain_def]; ring
    · refine iff_of_false ?_ (not_le.mpr hτs)
      rw [integral_cacheRelativeValue_expMeasure_of_ge hτs.le, add_zero]
      dsimp only [lhs]; rw [cacheRelativeValue_def]; dsimp only
      rw [ite_eq_right (not_le.mpr hτs), zero_add, singleItemOptimalGain_def]
      exact (mul_lt_mul_of_pos_left hτs hcl).ne'
  · rw [hfetch]; dsimp only [lhs]
    rcases le_or_gt τ s with hτs | hsτ
    · refine iff_of_true ?_ hτs; rw [cacheRelativeValue_def]; dsimp only
      rcases eq_or_lt_of_le hτs with rfl | hlt
      · rw [ite_eq_left le_rfl]; ring
      · rw [ite_eq_right (not_le.mpr hlt), zero_add]
    · refine iff_of_false ?_ (not_le.mpr hsτ)
      rw [cacheRelativeValue_def]; dsimp only; rw [ite_eq_left hsτ.le]
      have hn1 : 0 < ca * lam_n * (τ - s) := mul_pos hcl (sub_pos.mpr hsτ)
      have hn2 : 0 ≤ (1 / 2) * (ca * lam_n) * β_n * (τ - s) ^ 2 := by positivity
      linarith

/-- Uniform `b_n * cf` error bound between `infiniteDiscountedCacheValue` under `expMeasure β_n`
and `singleItemOptimalGain / (1 - q)` for `0 ≤ q < 1` and `s ≥ 0`. -/
theorem abs_infiniteDiscountedCacheValue_sub_gain_div_le {q β_n cf ca b_n lam_n s : ℝ}
    (hq : 0 ≤ q) (hq1 : q < 1) (hβ : 0 < β_n) (hcf : 0 ≤ cf) (hca : 0 < ca)
    (hb : 0 ≤ b_n) (hlam : 0 < lam_n) (hs : 0 ≤ s) :
    |infiniteDiscountedCacheValue q cf ca b_n lam_n (expMeasure β_n) s true -
        singleItemOptimalGain β_n cf ca b_n lam_n / (1 - q)| ≤ b_n * cf := by
  have := isProbabilityMeasure_expMeasure hβ
  have hμ0 := expMeasure_Iio_zero β_n
  set γ := singleItemOptimalGain β_n cf ca b_n lam_n
  have hfin : ∀ m : ℕ, ∀ x ≥ 0,
      (∑ k ∈ Finset.range m, q ^ k) * γ + cacheRelativeValue β_n cf ca b_n lam_n x ≤
        discountedCacheValue m q cf ca b_n lam_n (expMeasure β_n) x true ∧
      discountedCacheValue m q cf ca b_n lam_n (expMeasure β_n) x true ≤
        (∑ k ∈ Finset.range m, q ^ k) * γ + cacheRelativeValue β_n cf ca b_n lam_n x +
          b_n * cf := by
    intro m; induction m with
    | zero =>
      intro x hx; have hbnd := cacheRelativeValue_bounds hβ hcf hca hb hlam hx
      simp only [Finset.range_zero, Finset.sum_empty, zero_mul, zero_add, discountedCacheValue_zero]
      exact ⟨hbnd.2, by linarith [hbnd.1]⟩
    | succ m ih =>
      intro x hx
      let Gm := (∑ k ∈ Finset.range m, q ^ k) * γ
      have hshift : ∀ y ≥ 0,
          let Iy := ∫ ξ, cacheRelativeValue β_n cf ca b_n lam_n (y + ξ) ∂expMeasure β_n
          let Vy := ∫ ξ, discountedCacheValue m q cf ca b_n lam_n (expMeasure β_n) (y + ξ) true
            ∂expMeasure β_n
          Iy ≤ 0 ∧ -(b_n * cf) ≤ Iy ∧ Gm + Iy ≤ Vy ∧ Vy ≤ Gm + Iy + b_n * cf := by
        intro y hy
        have hi_v := integrable_discountedCacheValue_shift m true hq hcf hca.le hb hlam.le hμ0 hy
        have hi_h := integrable_cacheRelativeValue_shift_expMeasure hβ hcf hca hb hlam hy
        have hpos := TauCeti.Probability.ae_pos_expMeasure β_n
        refine ⟨integral_nonpos_of_ae ?_, ?_, ?_, ?_⟩
        · filter_upwards [hpos] with ξ hξ
          exact (cacheRelativeValue_bounds hβ hcf hca hb hlam (add_nonneg hy hξ.le)).2
        · refine (by simp : -(b_n * cf) = ∫ _, -(b_n * cf) ∂expMeasure β_n).trans_le
            (integral_mono_ae (integrable_const _) hi_h ?_)
          filter_upwards [hpos] with ξ hξ
          exact (cacheRelativeValue_bounds hβ hcf hca hb hlam (add_nonneg hy hξ.le)).1
        · rw [show Gm + ∫ ξ, cacheRelativeValue β_n cf ca b_n lam_n (y + ξ) ∂expMeasure β_n =
            ∫ ξ, (Gm + cacheRelativeValue β_n cf ca b_n lam_n (y + ξ)) ∂expMeasure β_n by
            rw [integral_add (integrable_const Gm) hi_h]; simp]
          refine integral_mono_ae ((integrable_const Gm).add hi_h) hi_v ?_
          filter_upwards [hpos] with ξ hξ; exact (ih (y + ξ) (add_nonneg hy hξ.le)).1
        · refine (integral_mono_ae hi_v
            (((integrable_const Gm).add hi_h).add (integrable_const (b_n * cf))) ?_).trans_eq ?_
          · filter_upwards [hpos] with ξ hξ; exact (ih (y + ξ) (add_nonneg hy hξ.le)).2
          · rw [integral_add' ((integrable_const Gm).add hi_h) (integrable_const (b_n * cf)),
              integral_add' (integrable_const Gm) hi_h]
            simp only [integral_const, probReal_univ, one_smul]
      obtain ⟨_, _, hVx_lb, hVx_ub⟩ := hshift x hx
      obtain ⟨_, _, hV0_lb, hV0_ub⟩ := by simpa only [zero_add] using hshift 0 le_rfl
      have hacoe := cacheRelativeValue_acoe hβ hcf hca hb hlam hx
      have hG_succ : (∑ k ∈ Finset.range (m + 1), q ^ k) * γ = γ + q * Gm := by
        simp only [Gm, Finset.sum_range_succ', pow_zero, pow_succ', ← Finset.mul_sum]; ring
      rw [discountedCacheValue_succ, hG_succ]; simp only [↓reduceIte]
      rw [show lam_n * ca * x = ca * lam_n * x by ring]
      rcases min_cases
        (ca * lam_n * x + ∫ ξ, cacheRelativeValue β_n cf ca b_n lam_n (x + ξ) ∂expMeasure β_n)
        (b_n * cf + ∫ ξ, cacheRelativeValue β_n cf ca b_n lam_n ξ ∂expMeasure β_n) with
        ⟨_, _⟩ | ⟨_, _⟩
      · exact ⟨le_min (by nlinarith [mul_le_mul_of_nonneg_left hVx_lb hq])
          (by nlinarith [mul_le_mul_of_nonneg_left hV0_lb hq]),
          (min_le_left _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left hVx_ub hq])⟩
      · exact ⟨le_min (by nlinarith [mul_le_mul_of_nonneg_left hVx_lb hq])
          (by nlinarith [mul_le_mul_of_nonneg_left hV0_lb hq]),
          (min_le_right _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left hV0_ub hq])⟩
  have ht_v := tendsto_discountedCacheValue true hq hq1 hcf hca.le hb hlam.le hμ0 hs
  have ht_geom : Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range m, q ^ k) * γ)
      atTop (𝓝 (γ / (1 - q))) := by
    have hfun : (fun m : ℕ ↦ (∑ k ∈ Finset.range m, q ^ k) * γ) =
        fun m : ℕ ↦ (1 - q ^ m) * γ / (1 - q) := by
      ext m; rw [(eq_div_iff (sub_pos.mpr hq1).ne').mpr (geom_sum_mul_neg q m), div_mul_eq_mul_div]
    rw [hfun]
    simpa only [sub_zero, one_mul] using
      (((tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1)).mul_const
        γ).div_const (1 - q) : Tendsto (fun m : ℕ ↦ (1 - q ^ m) * γ / (1 - q)) atTop
          (𝓝 ((1 - 0) * γ / (1 - q))))
  have hlb := le_of_tendsto_of_tendsto (ht_geom.add tendsto_const_nhds) ht_v
    (Eventually.of_forall fun m ↦ (hfin m s hs).1)
  have hub := le_of_tendsto_of_tendsto ht_v
    ((ht_geom.add tendsto_const_nhds).add tendsto_const_nhds)
    (Eventually.of_forall fun m ↦ (hfin m s hs).2)
  have hbnd := cacheRelativeValue_bounds hβ hcf hca hb hlam hs
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-- Vanishing-discount Tauberian limit under `expMeasure β_n`: as `q → 1⁻`,
`(1 - q) * infiniteDiscountedCacheValue q ... s true` converges to `singleItemOptimalGain`. -/
theorem tendsto_one_sub_mul_infiniteDiscountedCacheValue {β_n cf ca b_n lam_n s : ℝ}
    (hβ : 0 < β_n) (hcf : 0 ≤ cf) (hca : 0 < ca) (hb : 0 ≤ b_n) (hlam : 0 < lam_n)
    (hs : 0 ≤ s) :
    Tendsto (fun q : ℝ ↦
        (1 - q) * infiniteDiscountedCacheValue q cf ca b_n lam_n (expMeasure β_n) s true)
      (𝓝[<] 1) (𝓝 (singleItemOptimalGain β_n cf ca b_n lam_n)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, zero_lt_one, fun _ hq ↦ ⟨hq.1, hq.2⟩⟩
  have hcont : Continuous (fun q : ℝ ↦ (1 - q) * (b_n * cf)) := by fun_prop
  have ht0 : Tendsto (fun q : ℝ ↦ (1 - q) * (b_n * cf)) (𝓝[<] 1) (𝓝 0) := by
    simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  filter_upwards [hmem, ht0.eventually (gt_mem_nhds hε)] with q hq hqε
  rw [Real.dist_eq]
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have habs := abs_infiniteDiscountedCacheValue_sub_gain_div_le hq.1.le hq.2 hβ hcf hca hb hlam hs
  rw [show (1 - q) * infiniteDiscountedCacheValue q cf ca b_n lam_n (expMeasure β_n) s true -
      singleItemOptimalGain β_n cf ca b_n lam_n =
      (1 - q) * (infiniteDiscountedCacheValue q cf ca b_n lam_n (expMeasure β_n) s true -
        singleItemOptimalGain β_n cf ca b_n lam_n / (1 - q)) by
      rw [mul_sub, mul_div_cancel₀ _ h1q.ne'], abs_mul, abs_of_pos h1q]
  exact (mul_le_mul_of_nonneg_left habs h1q.le).trans_lt hqε

/-! ### Causal arrival-policy verification and Cesàro threshold optimality -/

/-- Causal arrival-time caching policy mapping arrival index `k`, initial cache age `s_0`, and
observed interarrival prefix `(ξ_0, ..., ξ_{k-1})` to a binary fetch decision `Bool`. -/
abbrev CausalArrivalPolicy : Type := ∀ k : ℕ, ℝ → (Fin k → ℝ) → Bool

/-- Elapsed cache age prior to arrival `k` along interarrival sequence `ξ : ℕ → ℝ` starting from
initial cache age `s_0` under causal policy `π`. -/
def arrivalRolloutAge (π : CausalArrivalPolicy) (s_0 : ℝ) (ξ : ℕ → ℝ) : ℕ → ℝ
  | 0 => s_0
  | k + 1 => (if π k s_0 (fun j : Fin k ↦ ξ j) then 0 else arrivalRolloutAge π s_0 ξ k) + ξ k

@[simp, grind =]
theorem arrivalRolloutAge_zero (π : CausalArrivalPolicy) (s_0 : ℝ) (ξ : ℕ → ℝ) :
    arrivalRolloutAge π s_0 ξ 0 = s_0 := rfl

@[simp, grind =]
theorem arrivalRolloutAge_succ (π : CausalArrivalPolicy) (s_0 : ℝ) (ξ : ℕ → ℝ) (k : ℕ) :
    arrivalRolloutAge π s_0 ξ (k + 1) =
      (if π k s_0 (fun j : Fin k ↦ ξ j) then 0 else arrivalRolloutAge π s_0 ξ k) + ξ k := rfl

private def arrivalPrefixAge (π : CausalArrivalPolicy) (s_0 : ℝ) : ∀ k : ℕ, (Fin k → ℝ) → ℝ
  | 0, _ => s_0
  | k + 1, hist =>
      (if π k s_0 (fun j : Fin k ↦ hist j.castSucc) then 0
       else arrivalPrefixAge π s_0 k (fun j : Fin k ↦ hist j.castSucc)) + hist (Fin.last k)

private lemma arrivalRolloutAge_eq_prefix (π : CausalArrivalPolicy) (s_0 : ℝ) (ξ : ℕ → ℝ) (k : ℕ) :
    arrivalRolloutAge π s_0 ξ k = arrivalPrefixAge π s_0 k (fun j : Fin k ↦ ξ j) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [arrivalRolloutAge_succ, arrivalPrefixAge, Fin.val_castSucc, Fin.val_last, ih]

private lemma measurable_arrivalPrefixAge {π : CausalArrivalPolicy} {s_0 : ℝ}
    (hπ : ∀ k, Measurable (π k s_0)) (k : ℕ) : Measurable (arrivalPrefixAge π s_0 k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hproj : Measurable (fun (hist : Fin (k + 1) → ℝ) (j : Fin k) ↦ hist j.castSucc) :=
      Measurable.of_eval fun j : Fin k ↦ measurable_pi_apply j.castSucc
    exact (Measurable.ite ((hπ k).comp hproj (measurableSet_singleton true))
      measurable_const (ih.comp hproj)).add (measurable_pi_apply (Fin.last k))

private lemma arrivalPrefixAge_bounds (π : CausalArrivalPolicy) {s_0 : ℝ} (hs0 : 0 ≤ s_0) :
    ∀ k : ℕ, ∀ hist : Fin k → ℝ, (∀ j, 0 ≤ hist j) →
      0 ≤ arrivalPrefixAge π s_0 k hist ∧
        arrivalPrefixAge π s_0 k hist ≤ s_0 + ∑ j : Fin k, hist j := by
  intro k; induction k with
  | zero => intro _ _; simp [arrivalPrefixAge, hs0]
  | succ k ih =>
    intro hist hnn
    obtain ⟨h0, hle⟩ := ih (fun j ↦ hist j.castSucc) (fun j ↦ hnn j.castSucc)
    simp only [arrivalPrefixAge, Fin.sum_univ_castSucc]
    have hlast := hnn (Fin.last k); split_ifs <;> exact ⟨by linarith, by linarith⟩

/-- Prefix rollout cache age under constant threshold `τ` and initial cache age `s_0`. -/
noncomputable def thresholdPrefixAge (τ s_0 : ℝ) : ∀ k : ℕ, (Fin k → ℝ) → ℝ
  | 0, _ => s_0
  | k + 1, hist =>
      (if thresholdPrefixAge τ s_0 k (fun j : Fin k ↦ hist j.castSucc) > τ then 0
       else thresholdPrefixAge τ s_0 k (fun j : Fin k ↦ hist j.castSucc)) + hist (Fin.last k)

/-- Stationary arrival-time threshold policy fetching at arrival `k` iff the current rollout cache
age strictly exceeds `τ`. -/
noncomputable def thresholdArrivalPolicy (τ : ℝ) : CausalArrivalPolicy :=
  fun k s_0 hist ↦ decide (thresholdPrefixAge τ s_0 k hist > τ)

/-- Action evaluation of `thresholdArrivalPolicy` along an interarrival trajectory `ξ`. -/
theorem thresholdArrivalPolicy_apply (τ s_0 : ℝ) (ξ : ℕ → ℝ) (k : ℕ) :
    thresholdArrivalPolicy τ k s_0 (fun j : Fin k ↦ ξ j) =
      decide (arrivalRolloutAge (thresholdArrivalPolicy τ) s_0 ξ k > τ) := by
  suffices ∀ m (hist : Fin m → ℝ),
      arrivalPrefixAge (thresholdArrivalPolicy τ) s_0 m hist = thresholdPrefixAge τ s_0 m hist by
    rw [arrivalRolloutAge_eq_prefix, this, thresholdArrivalPolicy]
  intro m; induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hist
    simp only [arrivalPrefixAge, thresholdPrefixAge, thresholdArrivalPolicy, ih, decide_eq_true_eq]

/-- Every step rule of `thresholdArrivalPolicy τ` is Borel measurable. -/
theorem measurable_thresholdArrivalPolicy (τ s_0 : ℝ) (k : ℕ) :
    Measurable (thresholdArrivalPolicy τ k s_0) := by
  suffices ∀ m, Measurable (thresholdPrefixAge τ s_0 m) by
    refine measurable_to_countable' fun b ↦ ?_
    cases b
    · have hset : thresholdArrivalPolicy τ k s_0 ⁻¹' {false} =
          thresholdPrefixAge τ s_0 k ⁻¹' Iic τ := by ext x; simp [thresholdArrivalPolicy]
      exact hset ▸ measurableSet_Iic.preimage (this k)
    · have hset : thresholdArrivalPolicy τ k s_0 ⁻¹' {true} =
          thresholdPrefixAge τ s_0 k ⁻¹' Ioi τ := by ext x; simp [thresholdArrivalPolicy]
      exact hset ▸ measurableSet_Ioi.preimage (this k)
  intro m; induction m with
  | zero => exact measurable_const
  | succ m ih =>
    have hproj : Measurable (fun (hist : Fin (m + 1) → ℝ) (j : Fin m) ↦ hist j.castSucc) :=
      Measurable.of_eval fun j : Fin m ↦ measurable_pi_apply j.castSucc
    exact (Measurable.ite (measurableSet_Ioi.preimage (ih.comp hproj)) measurable_const
      (ih.comp hproj)).add (measurable_pi_apply (Fin.last m))

private lemma causalArrivalPolicy_step_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β_n cf ca b_n lam_n s_0 : ℝ} {ξ : ℕ → Ω → ℝ}
    (π : CausalArrivalPolicy) (hπ : ∀ k, Measurable (π k s_0))
    (hind : iIndepFun ξ P) (hξ : ∀ k, HasLaw (ξ k) (expMeasure β_n) P)
    (hβ : 0 < β_n) (hcf : 0 ≤ cf) (hca : 0 < ca) (hb : 0 ≤ b_n) (hlam : 0 < lam_n)
    (hs0 : 0 ≤ s_0) (k : ℕ) :
    let age_k := fun ω ↦ arrivalRolloutAge π s_0 (fun j ↦ ξ j ω) k
    let act_k := fun ω ↦ π k s_0 (fun j : Fin k ↦ ξ j ω)
    let cost_k := fun ω ↦ cacheOneStepCost cf ca b_n lam_n (age_k ω) true (act_k ω)
    let next_h := fun ω ↦ ∫ y, cacheRelativeValue β_n cf ca b_n lam_n
      ((if act_k ω then 0 else age_k ω) + y) ∂expMeasure β_n
    Integrable cost_k P ∧
      Integrable (fun ω ↦ cacheRelativeValue β_n cf ca b_n lam_n (age_k ω)) P ∧
      Integrable next_h P ∧ (∀ᵐ ω ∂P, 0 ≤ age_k ω) ∧
      ∫ ω, cacheRelativeValue β_n cf ca b_n lam_n
          (arrivalRolloutAge π s_0 (fun j ↦ ξ j ω) (k + 1)) ∂P = ∫ ω, next_h ω ∂P := by
  intro age_k act_k cost_k next_h
  have := isProbabilityMeasure_expMeasure hβ
  let ξ' : ℕ → Ω → ℝ := fun j ω ↦ max ((hξ j).aemeasurable.mk (ξ j) ω) 0
  have hξ'_meas : ∀ j, Measurable (ξ' j) :=
    fun j ↦ (hξ j).aemeasurable.measurable_mk.max measurable_const
  have hξ'_nn : ∀ j ω, 0 ≤ ξ' j ω := fun _ _ ↦ le_max_right _ _
  have hξ'_ae : ∀ j, ξ' j =ᵐ[P] ξ j := fun j ↦ by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hξ j),
      (hξ j).aemeasurable.ae_eq_mk] with ω hpos hmk
    exact (max_eq_left (hmk ▸ hpos.le)).trans hmk.symm
  have hind' : iIndepFun ξ' P := hind.congr fun j ↦ (hξ'_ae j).symm
  have hξ'_law : ∀ j, HasLaw (ξ' j) (expMeasure β_n) P := fun j ↦ (hξ j).congr (hξ'_ae j)
  have hall_ae : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range (k + 2), ξ' j ω = ξ j ω :=
    (eventually_all_finset (Finset.range (k + 2))).mpr fun j _ ↦ hξ'_ae j
  let H : Ω → (Fin k → ℝ) := fun ω j ↦ ξ' j ω
  let S : Ω → ℝ := fun ω ↦ arrivalPrefixAge π s_0 k (H ω)
  let U : Ω → Bool := fun ω ↦ π k s_0 (H ω)
  let A : Ω → ℝ := fun ω ↦ if U ω then 0 else S ω
  have hS_nn : ∀ ω, 0 ≤ S ω := fun ω ↦ (arrivalPrefixAge_bounds π hs0 k (H ω) fun j ↦ hξ'_nn j ω).1
  have hA_nn : ∀ ω, 0 ≤ A ω := fun ω ↦ by dsimp [A]; split_ifs <;> linarith [hS_nn ω]
  have hS_meas : Measurable S :=
    (measurable_arrivalPrefixAge hπ k).comp (Measurable.of_eval fun j : Fin k ↦ hξ'_meas j)
  have hU_meas : Measurable U :=
    (hπ k).comp (Measurable.of_eval fun j : Fin k ↦ hξ'_meas j)
  have hA_meas : Measurable A :=
    Measurable.ite (hU_meas (measurableSet_singleton true)) measurable_const hS_meas
  let hc : ℝ → ℝ := fun x ↦ cacheRelativeValue β_n cf ca b_n lam_n (max x 0)
  have hhc_cont : Continuous hc :=
    (continuous_cacheRelativeValue β_n cf ca b_n lam_n).comp (continuous_id.max continuous_const)
  have hhc_bnd : ∀ x, ‖hc x‖ ≤ b_n * cf := fun x ↦ by
    have hbnd := cacheRelativeValue_bounds hβ hcf hca hb hlam (le_max_right x 0)
    rw [Real.norm_eq_abs, abs_le]; exact ⟨hbnd.1, hbnd.2.trans (mul_nonneg hb hcf)⟩
  have hinner_cont : Continuous (fun a : ℝ ↦ ∫ y, hc (a + y) ∂expMeasure β_n) :=
    continuous_of_dominated
      (fun a ↦ (hhc_cont.comp (continuous_const.add continuous_id')).aestronglyMeasurable)
      (fun a ↦ ae_of_all _ fun y ↦ hhc_bnd (a + y)) (integrable_const _)
      (ae_of_all _ fun y ↦ hhc_cont.comp (continuous_id'.add continuous_const))
  have hfub : ∫ ω, hc (A ω + ξ' k ω) ∂P = ∫ ω, (∫ y, hc (A ω + y) ∂expMeasure β_n) ∂P := by
    have hind_A : IndepFun A (ξ' k) P := (hind'.indepFun_prefix hξ'_meas k).comp
      (Measurable.ite ((hπ k) (measurableSet_singleton true)) measurable_const
        (measurable_arrivalPrefixAge hπ k)) measurable_id
    have hpair : HasLaw (fun ω ↦ (A ω, ξ' k ω)) ((P.map A).prod (expMeasure β_n)) P :=
      (indepFun_iff_hasLaw_prodMk_prod (hasLaw_map hA_meas.aemeasurable) (hξ'_law k)).mp hind_A
    have : IsProbabilityMeasure (P.map A) :=
      (Measure.isProbabilityMeasure_map_iff hA_meas.aemeasurable).mpr inferInstance
    have hprod_int : Integrable (fun z : ℝ × ℝ ↦ hc (z.1 + z.2))
        ((P.map A).prod (expMeasure β_n)) :=
      (integrable_const (b_n * cf)).mono'
        (hhc_cont.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ hhc_bnd (z.1 + z.2))
    have hcomp := hpair.integral_comp (f := fun z : ℝ × ℝ ↦ hc (z.1 + z.2))
      hprod_int.aestronglyMeasurable
    simp only [Function.comp_def] at hcomp; rw [hcomp, integral_prod _ hprod_int]
    exact integral_map hA_meas.aemeasurable hinner_cont.aestronglyMeasurable
  let cost' : Ω → ℝ := fun ω ↦ cacheOneStepCost cf ca b_n lam_n (S ω) true (U ω)
  have hcost'_int : Integrable cost' P := by
    have hid : Integrable (fun x : ℝ ↦ x) (expMeasure β_n) := by
      simpa using TauCeti.Probability.integrable_pow_expMeasure hβ 1
    have hsum : Integrable (fun ω ↦ ∑ j : Fin k, ξ' j ω) P :=
      integrable_finsetSum Finset.univ fun j _ ↦ (hξ'_law j).integrable hid
    have hdom : Integrable (fun ω ↦ lam_n * ca * (s_0 + ∑ j : Fin k, ξ' j ω) + b_n * cf) P :=
      (((integrable_const s_0).fun_add hsum).const_mul (lam_n * ca)).fun_add (integrable_const _)
    refine hdom.mono' (Measurable.ite (hU_meas (measurableSet_singleton true)) measurable_const
      (measurable_const.mul hS_meas)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have hbnd := arrivalPrefixAge_bounds π hs0 k (H ω) fun j ↦ hξ'_nn j ω
    have hSle : S ω ≤ s_0 + ∑ j : Fin k, ξ' j ω := hbnd.2
    cases hU : U ω
    · simp only [cost', hU, cacheOneStepCost_false_true]
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hlam.le hca.le) hbnd.1)]
      linarith [mul_le_mul_of_nonneg_left hSle (mul_nonneg hlam.le hca.le), mul_nonneg hb hcf]
    · simp only [cost', hU, cacheOneStepCost_true, Real.norm_of_nonneg (mul_nonneg hb hcf)]
      have hnonneg : 0 ≤ lam_n * ca * (s_0 + ∑ j : Fin k, ξ' j ω) :=
        mul_nonneg (mul_nonneg hlam.le hca.le)
          (add_nonneg hs0 (Finset.sum_nonneg fun j _ ↦ hξ'_nn j ω))
      linarith
  have hS_ae : S =ᵐ[P] age_k := by
    filter_upwards [hall_ae] with ω hω
    have heq : H ω = fun j : Fin k ↦ ξ j ω := funext fun j ↦ hω j (Finset.mem_range.mpr (by omega))
    simp [S, age_k, arrivalRolloutAge_eq_prefix, heq]
  have hU_ae : U =ᵐ[P] act_k := by
    filter_upwards [hall_ae] with ω hω
    have heq : H ω = fun j : Fin k ↦ ξ j ω := funext fun j ↦ hω j (Finset.mem_range.mpr (by omega))
    simp [U, act_k, heq]
  have hcost_ae : cost' =ᵐ[P] cost_k := by
    filter_upwards [hS_ae, hU_ae] with ω h1 h2; simp [cost', cost_k, h1, h2]
  have hh0_ae : (fun ω ↦ hc (S ω)) =ᵐ[P]
      fun ω ↦ cacheRelativeValue β_n cf ca b_n lam_n (age_k ω) := by
    filter_upwards [hS_ae] with ω h1; dsimp [hc]; rw [max_eq_left (hS_nn _), h1]
  have hh1_ae : (fun ω ↦ hc (A ω + ξ' k ω)) =ᵐ[P]
      fun ω ↦ cacheRelativeValue β_n cf ca b_n lam_n
        (arrivalRolloutAge π s_0 (fun j ↦ ξ j ω) (k + 1)) := by
    filter_upwards [hall_ae, hS_ae, hU_ae] with ω hω h1 h2
    have hxk : ξ' k ω = ξ k ω := hω k (Finset.mem_range.mpr (by omega))
    dsimp [hc]; rw [max_eq_left (add_nonneg (hA_nn ω) (hξ'_nn k ω))]
    simp [A, h1, h2, hxk, age_k, act_k]
  have hnext_ae : (fun ω ↦ ∫ y, hc (A ω + y) ∂expMeasure β_n) =ᵐ[P] next_h := by
    filter_upwards [hS_ae, hU_ae] with ω h1 h2
    have hA_eq : A ω = if act_k ω then 0 else age_k ω := by simp [A, h1, h2]
    dsimp only [next_h]; rw [← hA_eq]; refine integral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure β_n] with y hy
    simp [hc, max_eq_left (add_nonneg (hA_nn ω) hy.le)]
  have hhcS_int : Integrable (fun ω ↦ hc (S ω)) P :=
    (integrable_const (b_n * cf)).mono' (hhc_cont.measurable.comp hS_meas).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ hhc_bnd (S ω))
  have hhc_next_int : Integrable (fun ω ↦ ∫ y, hc (A ω + y) ∂expMeasure β_n) P := by
    refine (integrable_const (b_n * cf)).mono'
      (hinner_cont.measurable.comp hA_meas).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    refine (norm_integral_le_integral_norm _).trans ((integral_mono
      ((integrable_const (b_n * cf)).mono'
        (hhc_cont.comp (continuous_const.add continuous_id')).aestronglyMeasurable
        (ae_of_all _ fun y ↦ hhc_bnd (A ω + y))).norm
      (integrable_const (b_n * cf)) fun y ↦ hhc_bnd (A ω + y)).trans_eq (by simp))
  exact ⟨hcost'_int.congr hcost_ae, hhcS_int.congr hh0_ae, hhc_next_int.congr hnext_ae,
    hS_ae.mp (ae_of_all _ fun ω h ↦ h ▸ hS_nn ω),
    by rw [← integral_congr_ae hh1_ae, hfub, integral_congr_ae hnext_ae]⟩

/-- Causal arrival-policy verification lower bound: for any measurable causal policy `π` and any
mutually independent `expMeasure β_n` interarrival sequence `ξ` on `(Ω, P)`, cumulative expected
cost over `m` arrivals is at least `m * singleItemOptimalGain - b_n * cf`. -/
theorem causalArrivalPolicy_avgCost_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β_n cf ca b_n lam_n s_0 : ℝ} {ξ : ℕ → Ω → ℝ}
    (π : CausalArrivalPolicy) (hπ : ∀ k, Measurable (π k s_0))
    (hind : iIndepFun ξ P) (hξ : ∀ k, HasLaw (ξ k) (expMeasure β_n) P)
    (hβ : 0 < β_n) (hcf : 0 ≤ cf) (hca : 0 < ca) (hb : 0 ≤ b_n) (hlam : 0 < lam_n)
    (hs0 : 0 ≤ s_0) (m : ℕ) :
    (m : ℝ) * singleItemOptimalGain β_n cf ca b_n lam_n - b_n * cf ≤
      ∑ k ∈ Finset.range m, ∫ ω, cacheOneStepCost cf ca b_n lam_n
        (arrivalRolloutAge π s_0 (fun j ↦ ξ j ω) k) true
        (π k s_0 (fun j : Fin k ↦ ξ j ω)) ∂P := by
  set γ := singleItemOptimalGain β_n cf ca b_n lam_n
  have htel : ∀ n : ℕ, (n : ℝ) * γ + cacheRelativeValue β_n cf ca b_n lam_n s_0 -
      ∫ ω, cacheRelativeValue β_n cf ca b_n lam_n (arrivalRolloutAge π s_0 (fun j ↦ ξ j ω) n) ∂P ≤
        ∑ k ∈ Finset.range n, ∫ ω, cacheOneStepCost cf ca b_n lam_n
          (arrivalRolloutAge π s_0 (fun j ↦ ξ j ω) k) true
          (π k s_0 (fun j : Fin k ↦ ξ j ω)) ∂P := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨hc_int, hh_int, hn_int, hage_nn, hnext_eq⟩ :=
        causalArrivalPolicy_step_expectation π hπ hind hξ hβ hcf hca hb hlam hs0 n
      have hpt : ∀ᵐ ω ∂P,
          cacheRelativeValue β_n cf ca b_n lam_n (arrivalRolloutAge π s_0 (fun j ↦ ξ j ω) n) + γ ≤
            cacheOneStepCost cf ca b_n lam_n (arrivalRolloutAge π s_0 (fun j ↦ ξ j ω) n) true
              (π n s_0 (fun j : Fin n ↦ ξ j ω)) + ∫ y, cacheRelativeValue β_n cf ca b_n lam_n
                ((if π n s_0 (fun j : Fin n ↦ ξ j ω) then 0
                  else arrivalRolloutAge π s_0 (fun j ↦ ξ j ω) n) + y) ∂expMeasure β_n := by
        filter_upwards [hage_nn] with ω hω
        have hacoe := cacheRelativeValue_acoe hβ hcf hca hb hlam hω
        cases hU : π n s_0 (fun j : Fin n ↦ ξ j ω)
        · simp only [Bool.false_eq_true, ↓reduceIte, cacheOneStepCost_false_true]
          have hcomm : lam_n * ca * arrivalRolloutAge π s_0 (fun j ↦ ξ j ω) n =
              ca * lam_n * arrivalRolloutAge π s_0 (fun j ↦ ξ j ω) n := by ring
          linarith [min_le_left (ca * lam_n * arrivalRolloutAge π s_0 (fun j ↦ ξ j ω) n +
            ∫ y, cacheRelativeValue β_n cf ca b_n lam_n
              (arrivalRolloutAge π s_0 (fun j ↦ ξ j ω) n + y) ∂expMeasure β_n)
            (b_n * cf + ∫ y, cacheRelativeValue β_n cf ca b_n lam_n y ∂expMeasure β_n)]
        · simp only [↓reduceIte, zero_add, cacheOneStepCost_true]
          linarith [min_le_right (ca * lam_n * arrivalRolloutAge π s_0 (fun j ↦ ξ j ω) n +
            ∫ y, cacheRelativeValue β_n cf ca b_n lam_n
              (arrivalRolloutAge π s_0 (fun j ↦ ξ j ω) n + y) ∂expMeasure β_n)
            (b_n * cf + ∫ y, cacheRelativeValue β_n cf ca b_n lam_n y ∂expMeasure β_n)]
      have hint := integral_mono_ae (hh_int.add (integrable_const γ)) (hc_int.add hn_int) hpt
      dsimp only [Pi.add_apply] at hint
      rw [integral_add hh_int (integrable_const γ), integral_const, probReal_univ, one_smul,
        integral_add hc_int hn_int, ← hnext_eq] at hint
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, add_one_mul]; linarith
  obtain ⟨_, _, _, hage_m, _⟩ :=
    causalArrivalPolicy_step_expectation π hπ hind hξ hβ hcf hca hb hlam hs0 m
  have hm_nonpos : ∫ ω, cacheRelativeValue β_n cf ca b_n lam_n
      (arrivalRolloutAge π s_0 (fun j ↦ ξ j ω) m) ∂P ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [hage_m] with ω hω; exact (cacheRelativeValue_bounds hβ hcf hca hb hlam hω).2
  linarith [htel m, (cacheRelativeValue_bounds hβ hcf hca hb hlam hs0).1]

/-- Cesàro optimality of the stationary threshold policy `thresholdArrivalPolicy τ^*` under
mutually independent `expMeasure β_n` interarrivals: the `m`-step average expected cost converges
to `singleItemOptimalGain` as `m → ∞`. -/
theorem tendsto_thresholdArrivalPolicy_cesaro {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β_n cf ca b_n lam_n s_0 : ℝ} {ξ : ℕ → Ω → ℝ}
    (hind : iIndepFun ξ P) (hξ : ∀ k, HasLaw (ξ k) (expMeasure β_n) P)
    (hβ : 0 < β_n) (hcf : 0 ≤ cf) (hca : 0 < ca) (hb : 0 ≤ b_n) (hlam : 0 < lam_n)
    (hs0 : 0 ≤ s_0) :
    let τ := singleItemOptimalTimer β_n cf ca b_n lam_n
    let π := thresholdArrivalPolicy τ
    Tendsto (fun m : ℕ ↦ (1 / (m : ℝ)) * ∑ k ∈ Finset.range m, ∫ ω,
        cacheOneStepCost cf ca b_n lam_n (arrivalRolloutAge π s_0 (fun j ↦ ξ j ω) k) true
          (π k s_0 (fun j : Fin k ↦ ξ j ω)) ∂P)
      atTop (𝓝 (singleItemOptimalGain β_n cf ca b_n lam_n)) := by
  intro τ π
  set γ := singleItemOptimalGain β_n cf ca b_n lam_n
  have hπ_meas := measurable_thresholdArrivalPolicy τ s_0
  have htel : ∀ m : ℕ, ∑ k ∈ Finset.range m, ∫ ω, cacheOneStepCost cf ca b_n lam_n
      (arrivalRolloutAge π s_0 (fun j ↦ ξ j ω) k) true (π k s_0 (fun j : Fin k ↦ ξ j ω)) ∂P =
        (m : ℝ) * γ + cacheRelativeValue β_n cf ca b_n lam_n s_0 -
          ∫ ω, cacheRelativeValue β_n cf ca b_n lam_n
            (arrivalRolloutAge π s_0 (fun j ↦ ξ j ω) m) ∂P := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨hc_int, hh_int, hn_int, hage_nn, hnext_eq⟩ :=
        causalArrivalPolicy_step_expectation π hπ_meas hind hξ hβ hcf hca hb hlam hs0 m
      have hpt : (fun ω ↦ cacheOneStepCost cf ca b_n lam_n
          (arrivalRolloutAge π s_0 (fun j ↦ ξ j ω) m) true (π m s_0 (fun j : Fin m ↦ ξ j ω)) +
            ∫ y, cacheRelativeValue β_n cf ca b_n lam_n
              ((if π m s_0 (fun j : Fin m ↦ ξ j ω) then 0
                else arrivalRolloutAge π s_0 (fun j ↦ ξ j ω) m) + y) ∂expMeasure β_n) =ᵐ[P]
          fun ω ↦ cacheRelativeValue β_n cf ca b_n lam_n
            (arrivalRolloutAge π s_0 (fun j ↦ ξ j ω) m) + γ := by
        filter_upwards [hage_nn] with ω hω
        dsimp only [π]; simp only [thresholdArrivalPolicy_apply τ s_0 (fun j ↦ ξ j ω) m]
        have hatt := cacheRelativeValue_acoe_attainment hβ hcf hca hb hlam hω
        rcases le_or_gt (arrivalRolloutAge (thresholdArrivalPolicy τ) s_0 (fun j ↦ ξ j ω) m) τ with
          hle | hgt
        · simp only [decide_eq_false (not_lt.mpr hle), Bool.false_eq_true, ↓reduceIte,
            cacheOneStepCost_false_true]
          rw [show lam_n * ca * arrivalRolloutAge (thresholdArrivalPolicy τ) s_0
              (fun j ↦ ξ j ω) m = ca * lam_n * arrivalRolloutAge (thresholdArrivalPolicy τ) s_0
              (fun j ↦ ξ j ω) m by ring]
          exact hatt.1.mpr hle
        · simp only [decide_eq_true hgt, ↓reduceIte, zero_add, cacheOneStepCost_true]
          exact hatt.2.mpr hgt.le
      have hint := integral_congr_ae hpt
      rw [integral_add hc_int hn_int, integral_add hh_int (integrable_const γ), integral_const,
        probReal_univ, one_smul, ← hnext_eq] at hint
      rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one, add_one_mul]; linarith
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM⟩ := ((tendsto_const_nhds (x := 2 * (b_n * cf))).div_atTop
    tendsto_natCast_atTop_atTop |>.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  refine ⟨max M 1, fun m hm ↦ ?_⟩
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right M 1) hm)
  obtain ⟨_, hh_m_int, _, hage_m, _⟩ :=
    causalArrivalPolicy_step_expectation π hπ_meas hind hξ hβ hcf hca hb hlam hs0 m
  have hm_bnd : |∫ ω, cacheRelativeValue β_n cf ca b_n lam_n
      (arrivalRolloutAge π s_0 (fun j ↦ ξ j ω) m) ∂P| ≤ b_n * cf := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hh_m_int.norm
      (integrable_const (b_n * cf)) ?_).trans_eq (by simp))
    filter_upwards [hage_m] with ω hω
    have hbnd := cacheRelativeValue_bounds hβ hcf hca hb hlam hω
    rw [Real.norm_eq_abs, abs_le]; exact ⟨hbnd.1, hbnd.2.trans (mul_nonneg hb hcf)⟩
  have hs0_bnd := cacheRelativeValue_bounds hβ hcf hca hb hlam hs0
  rw [Real.dist_eq, htel m, show 1 / (m : ℝ) * ((m : ℝ) * γ +
      cacheRelativeValue β_n cf ca b_n lam_n s_0 - ∫ ω, cacheRelativeValue β_n cf ca b_n lam_n
        (arrivalRolloutAge π s_0 (fun j ↦ ξ j ω) m) ∂P) - γ =
      (cacheRelativeValue β_n cf ca b_n lam_n s_0 - ∫ ω, cacheRelativeValue β_n cf ca b_n lam_n
        (arrivalRolloutAge π s_0 (fun j ↦ ξ j ω) m) ∂P) / (m : ℝ) by field_simp; ring,
    abs_div, abs_of_pos hm_pos]
  have hnum : |cacheRelativeValue β_n cf ca b_n lam_n s_0 -
      ∫ ω, cacheRelativeValue β_n cf ca b_n lam_n
        (arrivalRolloutAge π s_0 (fun j ↦ ξ j ω) m) ∂P| ≤ 2 * (b_n * cf) := by
    rw [abs_le] at hm_bnd ⊢
    exact ⟨by linarith [hs0_bnd.1], by linarith [hs0_bnd.2, mul_nonneg hb hcf]⟩
  exact (div_le_div_of_nonneg_right hnum hm_pos.le).trans_lt (hM m (le_trans (le_max_left M 1) hm))

/-! ### Multi-item bridge to unconstrained optimal eviction timers and benchmark cost -/

/-- Under zero dual occupancy shadow price (`α = 0`) and nonnegative arrival/fetching parameters,
`singleItemOptimalTimer (β * p_n)` coincides identically with `optimalEvictionTimerItem`. -/
theorem singleItemOptimalTimer_eq_optimalEvictionTimerItem {β cf ca b_n p_n lam_n : ℝ}
    (hβ : 0 ≤ β) (hcf : 0 ≤ cf) (hp : 0 ≤ p_n) :
    singleItemOptimalTimer (β * p_n) cf ca b_n lam_n =
      optimalEvictionTimerItem β cf ca 0 b_n p_n lam_n := by
  rw [singleItemOptimalTimer_def, optimalEvictionTimerItem_def, sub_zero,
    max_eq_left (by positivity)]

/-- Arrival-rate-weighted sum of `singleItemOptimalGain` across `N` dynamic items equals
`unlimitedOptimalCost`. -/
theorem sum_mul_singleItemOptimalGain_eq_unlimitedOptimalCost {N : ℕ} {β cf ca : ℝ}
    {b p lam : Fin N → ℝ}
    (hβ : 0 < β) (hca : 0 < ca) (hp : ∀ n, 0 < p n) (hlam : ∀ n, 0 < lam n) :
    ∑ n : Fin N, (β * p n) * singleItemOptimalGain (β * p n) cf ca (b n) (lam n) =
      unlimitedOptimalCost β cf ca b p lam := by
  rw [unlimitedOptimalCost_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hβp : β * p n ≠ 0 := (mul_pos hβ (hp n)).ne'
  have hca' : ca ≠ 0 := hca.ne'
  have hlam' : lam n ≠ 0 := (hlam n).ne'
  rw [mul_singleItemOptimalGain_eq hβp]
  congr 2
  have hrad : 2 * b n * (β * p n * cf) / (ca * lam n) =
      2 * b n * (β * p n / lam n) * (cf / ca) := by
    field_simp
  rw [hrad]

/-- Multi-item causal arrival-policy lower bound: for any family of measurable causal arrival
policies `π n` across `N` items under mutually independent `expMeasure (β * p n)` interarrivals,
the arrival-rate-weighted `m`-step average expected cost is bounded below by
`unlimitedOptimalCost - (∑ n, β * p n * (b n * cf)) / m`. -/
theorem multiItem_causalArrivalPolicy_avgCost_ge {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β cf ca : ℝ} {b p lam s_0 : Fin N → ℝ}
    {ξ : Fin N → ℕ → Ω → ℝ} (π : Fin N → CausalArrivalPolicy)
    (hπ : ∀ n k, Measurable (π n k (s_0 n))) (hind : ∀ n, iIndepFun (ξ n) P)
    (hξ : ∀ n k, HasLaw (ξ n k) (expMeasure (β * p n)) P)
    (hβ : 0 < β) (hcf : 0 ≤ cf) (hca : 0 < ca) (hb : ∀ n, 0 ≤ b n)
    (hp : ∀ n, 0 < p n) (hlam : ∀ n, 0 < lam n) (hs0 : ∀ n, 0 ≤ s_0 n)
    {m : ℕ} (hm : 0 < m) :
    unlimitedOptimalCost β cf ca b p lam -
        (∑ n : Fin N, β * p n * (b n * cf)) / (m : ℝ) ≤
      ∑ n : Fin N, (β * p n) * ((1 / (m : ℝ)) * ∑ k ∈ Finset.range m, ∫ ω,
        cacheOneStepCost cf ca (b n) (lam n)
          (arrivalRolloutAge (π n) (s_0 n) (fun j ↦ ξ n j ω) k) true
          (π n k (s_0 n) (fun j : Fin k ↦ ξ n j ω)) ∂P) := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [← sum_mul_singleItemOptimalGain_eq_unlimitedOptimalCost hβ hca hp hlam,
    Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hβp : 0 < β * p n := mul_pos hβ (hp n)
  have hitem := causalArrivalPolicy_avgCost_ge (π n) (hπ n) (hind n) (hξ n)
    hβp hcf hca (hb n) (hlam n) (hs0 n) m
  have hdiv := div_le_div_of_nonneg_right hitem hm_pos.le
  have hmul := mul_le_mul_of_nonneg_left hdiv hβp.le
  have hident : (β * p n) * (((m : ℝ) * singleItemOptimalGain (β * p n) cf ca (b n) (lam n) -
      b n * cf) / (m : ℝ)) =
        (β * p n) * singleItemOptimalGain (β * p n) cf ca (b n) (lam n) -
          β * p n * (b n * cf) / (m : ℝ) := by
    field_simp [hm_pos.ne']
  rw [hident] at hmul
  simpa only [one_div, inv_mul_eq_div] using hmul

/-- Multi-item Cesàro attainment of `unlimitedOptimalCost` by the stationary threshold policy
`fun n ↦ thresholdArrivalPolicy (optimalEvictionTimer β cf ca 0 b p lam n)`. -/
theorem tendsto_multiItem_thresholdArrivalPolicy_unlimitedOptimalCost {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {β cf ca : ℝ}
    {b p lam s_0 : Fin N → ℝ} {ξ : Fin N → ℕ → Ω → ℝ}
    (hind : ∀ n, iIndepFun (ξ n) P)
    (hξ : ∀ n k, HasLaw (ξ n k) (expMeasure (β * p n)) P)
    (hβ : 0 < β) (hcf : 0 ≤ cf) (hca : 0 < ca) (hb : ∀ n, 0 ≤ b n)
    (hp : ∀ n, 0 < p n) (hlam : ∀ n, 0 < lam n) (hs0 : ∀ n, 0 ≤ s_0 n) :
    Tendsto (fun m : ℕ ↦ ∑ n : Fin N, (β * p n) * ((1 / (m : ℝ)) * ∑ k ∈ Finset.range m, ∫ ω,
        cacheOneStepCost cf ca (b n) (lam n)
          (arrivalRolloutAge (thresholdArrivalPolicy (optimalEvictionTimer β cf ca 0 b p lam n))
            (s_0 n) (fun j ↦ ξ n j ω) k) true
          (thresholdArrivalPolicy (optimalEvictionTimer β cf ca 0 b p lam n)
            k (s_0 n) (fun j : Fin k ↦ ξ n j ω)) ∂P))
      atTop (𝓝 (unlimitedOptimalCost β cf ca b p lam)) := by
  rw [← sum_mul_singleItemOptimalGain_eq_unlimitedOptimalCost hβ hca hp hlam]
  refine Finset.induction_on Finset.univ (by simp) fun n s hn ih ↦ ?_
  simp only [Finset.sum_insert hn]
  refine Tendsto.add ?_ ih
  have hτ_eq : optimalEvictionTimer β cf ca 0 b p lam n =
      singleItemOptimalTimer (β * p n) cf ca (b n) (lam n) := by
    rw [optimalEvictionTimer_apply,
      singleItemOptimalTimer_eq_optimalEvictionTimerItem hβ.le hcf (hp n).le]
  rw [hτ_eq]
  exact (tendsto_thresholdArrivalPolicy_cesaro (hind n) (hξ n) (mul_pos hβ (hp n))
    hcf hca (hb n) (hlam n) (hs0 n)).const_mul (β * p n)

end Papers.arxiv_2402_17111
