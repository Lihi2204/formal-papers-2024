module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lourens Touwen, Doina Bucur, Remco van der
   Hofstad, Alessandro Garavaglia, Nelly Litvak, "Learning the mechanisms of network growth",
   arXiv:2404.00793 (v3), https://arxiv.org/abs/2404.00793, DOI:
   https://doi.org/10.1038/s41598-024-61940-4 10.1038/s41598-024-61940-4. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00793.MixedPoisson

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Degree Tail Asymptotics in Fitness-Only and Fitness–Aging CTBP Models

This module formalizes limiting degree/offspring tail asymptotics for continuous-time branching
processes (CTBPs) without preferential attachment from Touwen, Bucur, van der Hofstad, Garavaglia,
and Litvak, *Learning the mechanisms of network growth* (`arXiv:2404.00793v3`), proved under
standard Lean axioms.

General mixed-Poisson tail theorems are proved for arbitrary nonnegative mixing factors `W ~ ν`
paired with Pareto or exponential fitness, and specialized both to the inhomogeneous-Poisson CTBP
offspring law `ctbpFitnessAgingPMF` (`GrowthClass.Fpl`, `GrowthClass.FplA`, `GrowthClass.Fexp`,
`GrowthClass.FexpA` across `InSyntheticRange`) and to the literal product mixture `naiveProductPMF`.

## Main declarations

* `HasPowerLawPMF`, `HasPowerLawTail`, `HasRapidDecayPMF`, `HasRapidDecayTail`,
  `HasRapidDecayPMF.not_hasPowerLawPMF`, and `HasRapidDecayTail.not_hasPowerLawTail`.
* `breiman_pareto_product_tail`, `breiman_pareto_tail`, `mixedPoisson_pareto_pmf_asymptotic`,
  `mixedPoisson_pareto_tail_asymptotic`, `hasPowerLawPMF_mixedPoisson_pareto`, and
  `hasPowerLawTail_mixedPoisson_pareto`.
* `prop_fitness_only_power_law_pmf`, `prop_fitness_only_power_law_limit_pos`,
  `prop_fitness_only_power_law_tail`, `hasPowerLawPMF_growthClass_fpl`,
  `hasPowerLawTail_growthClass_fpl`, `hasPowerLawPMF_growthClass_fplA`,
  `hasPowerLawTail_growthClass_fplA`, `hasPowerLawPMF_naiveProductPMF_pareto`, and
  `hasPowerLawPMF_naiveProductPMF_logNormal`.
* `summable_pow_mul_mixedPoisson_exp`, `mixedPoisson_exp_rapid_decay_pmf`,
  `mixedPoisson_exp_rapid_decay_tail`, `prop_fitness_only_exponential_pmf`,
  `prop_fitness_only_exponential_pmf_rpow`, `prop_fitness_only_exponential_tail`,
  `hasRapidDecayPMF_growthClass_fexp`, `hasRapidDecayPMF_growthClass_fexpA`,
  `hasRapidDecayPMF_naiveProductPMF_exp`, and `hasRapidDecayPMF_naiveProductPMF_logNormal`.

## Source correspondence

From `supplementary.tex` (`arXiv:2404.00793v3`), Section A.5
(`\label{sup:power-law-proof}`, Proposition A.1 `\label{prop:fitness-only}` and Equation `(A.4)`
`\label{eq:fitness-only}`):

* Part (i) (power-law fitness): `breiman_pareto_product_tail`, `breiman_pareto_tail`,
  `mixedPoisson_pareto_pmf_asymptotic`, `mixedPoisson_pareto_tail_asymptotic`,
  `prop_fitness_only_power_law_pmf`, `prop_fitness_only_power_law_tail`,
  `hasPowerLawPMF_growthClass_fpl`, `hasPowerLawPMF_growthClass_fplA`,
  `naiveProductPMF_pareto_pmf_asymptotic`, `hasPowerLawPMF_naiveProductPMF_logNormal`.
* Part (ii) (exponential fitness): `mixedPoisson_exp_rapid_decay_pmf`,
  `mixedPoisson_exp_rapid_decay_tail`, `prop_fitness_only_exponential_pmf`,
  `prop_fitness_only_exponential_pmf_rpow`, `prop_fitness_only_exponential_tail`,
  `hasRapidDecayPMF_growthClass_fexp`, `hasRapidDecayPMF_growthClass_fexpA`,
  `hasRapidDecayPMF_naiveProductPMF_exp`, `hasRapidDecayPMF_naiveProductPMF_logNormal`.

## Formalization notes

* Equation `(A.4)` (`\label{eq:fitness-only}`) in `supplementary.tex` writes the mixing rate as
  `γ * η * X` (`naiveProductPMF`) rather than `η * cumAging h X` (`ctbpFitnessAgingPMF`, see
  `MixedPoisson.lean` for the mean counterexample); Proposition A.1(i)–(ii) holds for both mixtures
  whenever `γ` has finite moments.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Nat Topology

namespace Papers.arxiv_2404_00793

/-! ## Section 1: Asymptotic Tail Decay Predicates -/

/-- Exact power-law decay of `p : ℕ → ℝ` with exponent `τ`: `p k / k ^ (-τ) → c` for `c > 0`. -/
def HasPowerLawPMF (p : ℕ → ℝ) (τ : ℝ) : Prop :=
  ∃ c > 0, Filter.Tendsto (fun k : ℕ ↦ p k / (k : ℝ) ^ (-τ)) Filter.atTop (nhds c)

/-- Equivalence characterization of `HasPowerLawPMF`. -/
@[simp, grind =]
theorem hasPowerLawPMF_iff (p : ℕ → ℝ) (τ : ℝ) :
    HasPowerLawPMF p τ ↔
      ∃ c > 0, Filter.Tendsto (fun k : ℕ ↦ p k / (k : ℝ) ^ (-τ)) Filter.atTop (nhds c) := by rfl

/-- Multiplicative reformulation of `HasPowerLawPMF`: `k ^ τ * p k → c` for some `c > 0`. -/
theorem hasPowerLawPMF_iff_tendsto_rpow_mul (p : ℕ → ℝ) (τ : ℝ) :
    HasPowerLawPMF p τ ↔
      ∃ c > 0, Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) ^ τ * p k) Filter.atTop (nhds c) := by
  rw [hasPowerLawPMF_iff]
  have hfun : (fun k : ℕ ↦ p k / (k : ℝ) ^ (-τ)) = fun k : ℕ ↦ (k : ℝ) ^ τ * p k := by
    ext k; rw [Real.rpow_neg (Nat.cast_nonneg k), div_inv_eq_mul, mul_comm]
  rw [hfun]

/-- Exact power-law upper-tail decay of `p : ℕ → ℝ` with PMF exponent `τ` (tail `τ - 1`). -/
def HasPowerLawTail (p : ℕ → ℝ) (τ : ℝ) : Prop :=
  ∃ c > 0, Filter.Tendsto (fun k : ℕ ↦ (∑' s : ℕ, p (k + s)) / (k : ℝ) ^ (-(τ - 1)))
    Filter.atTop (nhds c)

/-- Equivalence characterization of `HasPowerLawTail`. -/
@[simp, grind =]
theorem hasPowerLawTail_iff (p : ℕ → ℝ) (τ : ℝ) :
    HasPowerLawTail p τ ↔ ∃ c > 0,
      Filter.Tendsto (fun k : ℕ ↦ (∑' s : ℕ, p (k + s)) / (k : ℝ) ^ (-(τ - 1)))
        Filter.atTop (nhds c) := by rfl

/-- Multiplicative reformulation of `HasPowerLawTail`: `k ^ (τ - 1) * ∑' s, p (k + s) → c > 0`. -/
theorem hasPowerLawTail_iff_tendsto_rpow_mul (p : ℕ → ℝ) (τ : ℝ) :
    HasPowerLawTail p τ ↔ ∃ c > 0,
      Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (τ - 1) * ∑' s : ℕ, p (k + s))
        Filter.atTop (nhds c) := by
  rw [hasPowerLawTail_iff]
  have hfun : (fun k : ℕ ↦ (∑' s : ℕ, p (k + s)) / (k : ℝ) ^ (-(τ - 1))) =
      fun k : ℕ ↦ (k : ℝ) ^ (τ - 1) * ∑' s : ℕ, p (k + s) := by
    ext k; rw [Real.rpow_neg (Nat.cast_nonneg k), div_inv_eq_mul, mul_comm]
  rw [hfun]

/-- Faster-than-any-power-law PMF decay: `k ^ β * p k → 0` for all `β : ℝ`. -/
def HasRapidDecayPMF (p : ℕ → ℝ) : Prop :=
  ∀ β : ℝ, Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) ^ β * p k) Filter.atTop (nhds 0)

/-- Equivalence characterization of `HasRapidDecayPMF`. -/
@[simp, grind =]
theorem hasRapidDecayPMF_iff (p : ℕ → ℝ) :
    HasRapidDecayPMF p ↔
      ∀ β : ℝ, Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) ^ β * p k) Filter.atTop (nhds 0) := by rfl

/-- Faster-than-any-power-law upper-tail decay: `k ^ β * ∑' s, p (k + s) → 0` for all `β : ℝ`. -/
def HasRapidDecayTail (p : ℕ → ℝ) : Prop :=
  ∀ β : ℝ, Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) ^ β * ∑' s : ℕ, p (k + s)) Filter.atTop (nhds 0)

/-- Equivalence characterization of `HasRapidDecayTail`. -/
@[simp, grind =]
theorem hasRapidDecayTail_iff (p : ℕ → ℝ) :
    HasRapidDecayTail p ↔
      ∀ β : ℝ, Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) ^ β * ∑' s : ℕ, p (k + s))
        Filter.atTop (nhds 0) := by rfl

/-- A rapidly decaying discrete mass function cannot have power-law decay for any exponent `τ`. -/
theorem HasRapidDecayPMF.not_hasPowerLawPMF {p : ℕ → ℝ} (h : HasRapidDecayPMF p) (τ : ℝ) :
    ¬ HasPowerLawPMF p τ := by
  rw [hasRapidDecayPMF_iff] at h; rw [hasPowerLawPMF_iff_tendsto_rpow_mul]
  rintro ⟨c, hc_pos, hc_lim⟩; exact hc_pos.ne' (tendsto_nhds_unique hc_lim (h τ))

/-- A rapidly decaying upper tail cannot have power-law upper-tail decay for any exponent `τ`. -/
theorem HasRapidDecayTail.not_hasPowerLawTail {p : ℕ → ℝ} (h : HasRapidDecayTail p) (τ : ℝ) :
    ¬ HasPowerLawTail p τ := by
  rw [hasRapidDecayTail_iff] at h; rw [hasPowerLawTail_iff_tendsto_rpow_mul]
  rintro ⟨c, hc_pos, hc_lim⟩; exact hc_pos.ne' (tendsto_nhds_unique hc_lim (h (τ - 1)))

/-! ## Section 2: Breiman's Theorem and General Pareto Mixed-Poisson Asymptotics -/

private lemma paretoMeasure_Ici_of_pos {xMin r z : ℝ} (hxMin : 0 < xMin) (hr : 0 < r)
    (hz : 0 < z) :
    paretoMeasure xMin r (Set.Ici z) = ENNReal.ofReal (min 1 ((xMin / z) ^ r)) := by
  have _ : IsProbabilityMeasure (paretoMeasure xMin r) :=
    isProbabilityMeasure_paretoMeasure hxMin hr
  have hsing : paretoMeasure xMin r {z} = 0 := by
    rw [paretoMeasure, withDensity_apply _ (measurableSet_singleton z),
      Measure.restrict_singleton, measure_singleton, zero_smul, lintegral_zero_measure]
  have hIci_eq : paretoMeasure xMin r (Set.Ici z) = paretoMeasure xMin r (Set.Ioi z) := by
    refine le_antisymm ?_ (measure_mono fun _ hx ↦ le_of_lt hx.out)
    calc paretoMeasure xMin r (Set.Ici z)
        ≤ paretoMeasure xMin r (Set.Ioi z ∪ {z}) := measure_mono fun x hx ↦
            (eq_or_lt_of_le hx).elim (fun h ↦ Or.inr h.symm) Or.inl
      _ ≤ paretoMeasure xMin r (Set.Ioi z) + paretoMeasure xMin r {z} := measure_union_le _ _
      _ = paretoMeasure xMin r (Set.Ioi z) := by rw [hsing, add_zero]
  rw [hIci_eq, ← ofReal_measureReal, Measure.measureReal_Ioi_eq_one_sub_cdf,
    TauCeti.Probability.cdf_paretoMeasure_eq hxMin hr z]; congr 1
  by_cases hzx : z < xMin
  · rw [ite_eq_left hzx, sub_zero]
    exact (min_eq_left (Real.one_le_rpow ((one_le_div hz).2 hzx.le) hr.le)).symm
  · rw [ite_eq_right hzx, sub_sub_cancel]
    exact (min_eq_right (Real.rpow_le_one (div_nonneg hxMin.le hz.le)
      ((div_le_one hz).2 (not_lt.mp hzx)) hr.le)).symm

/-- **Breiman's product-tail theorem (general factor law `ν`)**: for `η ~ paretoFitnessMeasure`
(`0 < xMin`, `1 < τ`) and independent `W ~ ν` (`W ≥ 0` a.e., `∫ w ^ (τ - 1) ∂ν < ∞`),
`x ^ (τ - 1) * P(η * W ≥ x) → xMin ^ (τ - 1) * E[W ^ (τ - 1)]`. -/
theorem breiman_pareto_product_tail {xMin τ : ℝ} (hxMin : 0 < xMin) (hτ : 1 < τ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν0 : ∀ᵐ w ∂ν, 0 ≤ w)
    (hνi : Integrable (fun w : ℝ ↦ w ^ (τ - 1)) ν) :
    Tendsto (fun x : ℝ ↦ x ^ (τ - 1) *
        ((paretoFitnessMeasure xMin τ).prod ν).real {q : ℝ × ℝ | x ≤ q.1 * q.2})
      atTop (nhds (xMin ^ (τ - 1) * ∫ w, w ^ (τ - 1) ∂ν)) := by
  rw [paretoFitnessMeasure_apply]
  let r := τ - 1; have hr : 0 < r := by linarith
  let μη := paretoMeasure xMin r
  have _ : IsProbabilityMeasure μη := isProbabilityMeasure_paretoMeasure hxMin hr
  have hrepr : ∀ x : ℝ, 0 < x → x ^ r * (μη.prod ν).real {q : ℝ × ℝ | x ≤ q.1 * q.2} =
      ∫ w, min (x ^ r) (xMin ^ r * w ^ r) ∂ν := fun x hx ↦ by
    have hS : MeasurableSet {q : ℝ × ℝ | x ≤ q.1 * q.2} :=
      measurableSet_le measurable_const (measurable_fst.mul measurable_snd)
    have hprod : (μη.prod ν) {q : ℝ × ℝ | x ≤ q.1 * q.2} =
        ∫⁻ w, ENNReal.ofReal (min 1 ((xMin * w / x) ^ r)) ∂ν := by
      rw [Measure.prod_apply_symm hS]
      refine lintegral_congr_ae (hν0.mono fun w hw ↦ ?_)
      change μη {η : ℝ | x ≤ η * w} = ENNReal.ofReal (min 1 ((xMin * w / x) ^ r))
      rcases eq_or_lt_of_le hw with rfl | hw_pos
      · have hempty : {η : ℝ | x ≤ η * 0} = ∅ := by ext η; simp [hx.not_ge]
        rw [hempty, measure_empty]; simp [hr.ne']
      · rw [show {η : ℝ | x ≤ η * w} = Set.Ici (x / w) from
          Set.ext fun η ↦ (div_le_iff₀ hw_pos).symm,
          paretoMeasure_Ici_of_pos hxMin hr (div_pos hx hw_pos)]; congr 2; field_simp
    have hmn0 : ∀ᵐ w ∂ν, 0 ≤ min 1 ((xMin * w / x) ^ r) :=
      hν0.mono fun w hw ↦ le_min zero_le_one (Real.rpow_nonneg (by positivity) r)
    have hint_min : Integrable (fun w ↦ min 1 ((xMin * w / x) ^ r)) ν :=
      Integrable.of_bound (by fun_prop) 1 (hmn0.mono fun w hw ↦ by
        rw [Real.norm_of_nonneg hw]; exact min_le_left 1 _)
    rw [measureReal_def, hprod, ← ofReal_integral_eq_lintegral_ofReal hint_min hmn0,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hmn0), ← integral_const_mul]
    refine integral_congr_ae (hν0.mono fun w hw ↦ ?_)
    dsimp only; rw [mul_min_of_nonneg _ _ (Real.rpow_nonneg hx.le r), mul_one]; congr 1
    rw [Real.div_rpow (mul_nonneg hxMin.le hw) hx.le, Real.mul_rpow hxMin.le hw]
    field_simp [(Real.rpow_pos_of_pos hx r).ne']
  have htend : Tendsto (fun x : ℝ ↦ ∫ w, min (x ^ r) (xMin ^ r * w ^ r) ∂ν) atTop
      (nhds (∫ w, xMin ^ r * w ^ r ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun w ↦ xMin ^ r * w ^ r)
      (Eventually.of_forall fun _ ↦ by fun_prop) ?_ (hνi.const_mul (xMin ^ r)) ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      filter_upwards [hν0] with w hw
      rw [Real.norm_of_nonneg (le_min (Real.rpow_nonneg hx.le r)
        (mul_nonneg (Real.rpow_nonneg hxMin.le r) (Real.rpow_nonneg hw r)))]
      exact min_le_right _ _
    · filter_upwards [hν0] with w _
      exact tendsto_const_nhds.congr'
        (((tendsto_rpow_atTop hr).eventually_ge_atTop (xMin ^ r * w ^ r)).mono
          fun x hx ↦ (min_eq_right hx).symm)
  rw [integral_const_mul] at htend
  exact htend.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ (hrepr x hx).symm)

/-- **Breiman's product-tail theorem for `expMeasure α` factors**: `x ^ (τ - 1) * P(η * Y(X) ≥ x)`
tends to `xMin ^ (τ - 1) * E[Y(X) ^ (τ - 1)]`. -/
theorem breiman_pareto_tail {xMin τ α : ℝ} (hxMin : 0 < xMin) (hτ : 2 < τ) (hα : 0 < α)
    {Y : ℝ → ℝ} (hYm : Measurable Y) (hY0 : ∀ x, 0 < x → 0 ≤ Y x)
    (hYi : Integrable (fun x ↦ (Y x) ^ (τ - 1)) (expMeasure α)) :
    Tendsto (fun x : ℝ ↦ x ^ (τ - 1) *
        ((paretoFitnessMeasure xMin τ).prod (expMeasure α)).real {p | x ≤ p.1 * Y p.2})
      atTop (nhds (xMin ^ (τ - 1) * ∫ x, (Y x) ^ (τ - 1) ∂(expMeasure α))) := by
  have _ : IsProbabilityMeasure (expMeasure α) := isProbabilityMeasure_expMeasure hα
  have _ : IsProbabilityMeasure ((expMeasure α).map Y) := isProbabilityMeasure_map_expMeasure hYm hα
  have _ : IsProbabilityMeasure (paretoFitnessMeasure xMin τ) :=
    isProbabilityMeasure_paretoFitnessMeasure hxMin (by linarith)
  have htend := breiman_pareto_product_tail hxMin (by linarith)
    (ae_nonneg_map_expMeasure hYm hY0 α) (integrable_rpow_map_expMeasure hYm hYi)
  rw [integral_rpow_map_expMeasure hYm α (τ - 1)] at htend
  refine htend.congr fun x ↦ ?_; congr 1
  have hS1 : MeasurableSet {q : ℝ × ℝ | x ≤ q.1 * q.2} :=
    measurableSet_le measurable_const (measurable_fst.mul measurable_snd)
  have hS2 : MeasurableSet {p : ℝ × ℝ | x ≤ p.1 * Y p.2} :=
    measurableSet_le measurable_const (measurable_fst.mul (hYm.comp measurable_snd))
  rw [measureReal_def, measureReal_def, Measure.prod_apply hS1, Measure.prod_apply hS2]; congr 1
  exact lintegral_congr fun η ↦
    Measure.map_apply hYm (measurableSet_le measurable_const (measurable_const.mul measurable_id))

private lemma setIntegral_Ioi_rpow_mul_exp_neg {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
    ∫ t in Set.Ioi a, t ^ (s - 1) * Real.exp (-t) =
      Real.Gamma s * (1 - TauCeti.regularizedGamma s a) := by
  have hint_G : IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) (Set.Ioi 0) :=
    (Real.GammaIntegral_convergent hs).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi
  have hsplit := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint_G.mono_set Set.Ioc_subset_Ioi_self) (hint_G.mono_set (Set.Ioi_subset_Ioi ha))
  rw [Set.Ioc_union_Ioi_eq_Ioi ha] at hsplit
  have hG_eq : ∫ t in Set.Ioi 0, t ^ (s - 1) * Real.exp (-t) = Real.Gamma s := by
    rw [Real.Gamma_eq_integral hs]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _
  have hinc_eq : ∫ t in Set.Ioc 0 a, t ^ (s - 1) * Real.exp (-t) =
      Real.Gamma s * TauCeti.regularizedGamma s a := by
    rw [← intervalIntegral.integral_of_le ha, ← TauCeti.lowerIncompleteGamma_eq_integral ha,
      TauCeti.regularizedGamma_eq_div s a, mul_div_cancel₀ _ (Real.Gamma_pos_of_pos hs).ne']
  linarith

private lemma lintegral_Ioi_paretoDensity {xMin r a : ℝ} (hxMin : 0 < xMin) (hr : 0 < r)
    (ha : xMin ≤ a) :
    ∫⁻ η in Set.Ioi a, ENNReal.ofReal (r * xMin ^ r * η ^ (-(r + 1))) =
      ENNReal.ofReal ((xMin / a) ^ r) := by
  have _ : IsProbabilityMeasure (paretoMeasure xMin r) :=
    isProbabilityMeasure_paretoMeasure hxMin hr
  have hp : paretoMeasure xMin r (Set.Ioi a) = ENNReal.ofReal ((xMin / a) ^ r) := by
    rw [← ofReal_measureReal, Measure.measureReal_Ioi_eq_one_sub_cdf,
      TauCeti.Probability.cdf_paretoMeasure_eq hxMin hr a,
      ite_eq_right (not_lt.2 ha), sub_sub_cancel]
  rw [← hp, TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal,
    withDensity_apply _ measurableSet_Ioi]
  exact setLIntegral_congr_fun measurableSet_Ioi fun η hη ↦ by
    rw [paretoPDFReal, ite_eq_left (ha.trans hη.out.le)]

private lemma ofReal_lowerIncompleteGamma_eq_lintegral {s z : ℝ} (hs : 0 < s) (hz : 0 ≤ z) :
    ENNReal.ofReal (TauCeti.lowerIncompleteGamma s z) =
      ∫⁻ t in Set.Ioc 0 z, ENNReal.ofReal (t ^ (s - 1) * Real.exp (-t)) := by
  rw [TauCeti.lowerIncompleteGamma_eq_integral hz, intervalIntegral.integral_of_le hz]
  exact ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hz).1
      (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) 0 z))
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht ↦
      mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_pos _).le))

private lemma tendsto_rpow_mul_Gamma_sub_div_factorial (τ : ℝ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ τ * Real.Gamma (k + 1 - τ) / (k ! : ℝ)) atTop (nhds 1) := by
  have heq := Real.isEquivalent_Gamma_natCast_add_one_add (-τ)
  rw [Asymptotics.isEquivalent_iff_tendsto_one
    (eventually_atTop.2 ⟨1, fun k hk ↦ by positivity⟩)] at heq
  refine heq.congr' ((eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩))
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  simp only [Pi.div_apply]
  rw [Real.rpow_neg hk_pos.le, show (k : ℝ) + 1 + -τ = k + 1 - τ by ring]; field_simp

private lemma tendsto_rpow_mul_pow_div_factorial {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ m * (a ^ k / (k ! : ℝ))) atTop (nhds 0) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · exact tendsto_const_nhds.congr' ((eventually_atTop.2 ⟨1, fun k hk ↦ by
      simp [Nat.ne_of_gt hk]⟩))
  · have hshift : Tendsto (fun k : ℕ ↦ (2 * a) ^ m * (a ^ (k - m) / ((k - m) ! : ℝ)))
        atTop (nhds 0) := by
      simpa using ((NormedSpace.expSeries_div_hasSum_exp a).summable.tendsto_atTop_zero.comp
        (tendsto_sub_atTop_nat m)).const_mul ((2 * a) ^ m)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hshift
      (Eventually.of_forall fun _ ↦ by positivity) ((eventually_atTop.2 ⟨2 * m, fun k hk ↦ ?_⟩))
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + m := ⟨k - m, (Nat.sub_add_cancel (by omega)).symm⟩
    have hle_prod : (∏ _i ∈ Finset.range m, (n + m)) ≤
        ∏ i ∈ Finset.range m, 2 * (n + m - i) :=
      Finset.prod_le_prod fun i hi ↦ by have _ : i < m := Finset.mem_range.1 hi; omega
    have hdesc : (n + m) ^ m ≤ 2 ^ m * (n + m).descFactorial m := by
      simpa [Nat.descFactorial_eq_prod_range, Finset.prod_mul_distrib] using hle_prod
    have hnat : n ! * (n + m).descFactorial m = (n + m) ! := by
      simpa only [Nat.add_sub_cancel] using Nat.factorial_mul_descFactorial (Nat.le_add_left m n)
    have hfac : ((n + m) ! : ℝ) = (n ! : ℝ) * ((n + m).descFactorial m : ℝ) := by
      exact_mod_cast hnat.symm
    have hle1 : ((n + m : ℕ) : ℝ) ^ m * (a ^ (n + m) / ((n + m) ! : ℝ)) ≤
        ((2 ^ m * (n + m).descFactorial m : ℕ) : ℝ) * (a ^ (n + m) / ((n + m) ! : ℝ)) := by
      gcongr; exact_mod_cast hdesc
    refine hle1.trans_eq ?_
    have hdesc_ne : ((n + m).descFactorial m : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_eq_zero_iff_lt.not.mpr (by omega))
    rw [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hfac, pow_add, mul_pow]
    field_simp

private lemma tendsto_regularizedGamma_shift_atTop (τ : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℕ ↦ TauCeti.regularizedGamma (k + 1 - τ) a) atTop (nhds 0) := by
  let N := Nat.ceil τ + 1
  have hnum : Tendsto (fun k : ℕ ↦ a ^ (1 - τ) * ((k : ℝ) ^ Nat.ceil τ * (a ^ k / (k ! : ℝ))))
      atTop (nhds 0) := by
    simpa using (tendsto_rpow_mul_pow_div_factorial ha.le (Nat.ceil τ)).const_mul (a ^ (1 - τ))
  have hquot : Tendsto (fun k : ℕ ↦
      (a ^ (1 - τ) * ((k : ℝ) ^ Nat.ceil τ * (a ^ k / (k ! : ℝ)))) /
        ((k : ℝ) ^ τ * Real.Gamma (k + 1 - τ) / (k ! : ℝ))) atTop (nhds 0) := by
    convert hnum.div (tendsto_rpow_mul_Gamma_sub_div_factorial τ) one_ne_zero; norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hquot
    (Eventually.of_forall fun _ ↦ TauCeti.regularizedGamma_nonneg _ _)
    ((eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩))
  have hk_tau : τ + 1 ≤ k := by
    have hceil : τ ≤ Nat.ceil τ := Nat.le_ceil τ
    have hkN : (N : ℝ) ≤ k := by exact_mod_cast hk
    have hN : (N : ℝ) = (Nat.ceil τ : ℝ) + 1 := by simp [N]
    linarith
  have hs_pos : 0 < (k : ℝ) + 1 - τ := by linarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hGamma_pos : 0 < Real.Gamma ((k : ℝ) + 1 - τ) := Real.Gamma_pos_of_pos hs_pos
  have hinc : TauCeti.lowerIncompleteGamma ((k : ℝ) + 1 - τ) a ≤ a ^ ((k : ℝ) + 1 - τ) := by
    rw [TauCeti.lowerIncompleteGamma_eq_integral ha.le]
    have hmono : ∫ t in (0 : ℝ)..a, t ^ ((k : ℝ) + 1 - τ - 1) * Real.exp (-t) ≤
        ∫ _ in (0 : ℝ)..a, a ^ ((k : ℝ) - τ) := by
      refine intervalIntegral.integral_mono_on ha.le
        (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) 0 a)
        intervalIntegrable_const fun t ht ↦ ?_
      rw [show (k : ℝ) + 1 - τ - 1 = (k : ℝ) - τ by ring]
      simpa only [mul_one] using mul_le_mul (Real.rpow_le_rpow ht.1 ht.2 (by linarith))
        (Real.exp_le_one_iff.2 (neg_nonpos.2 ht.1)) (Real.exp_pos _).le (Real.rpow_nonneg ha.le _)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    refine hmono.trans_eq ?_
    rw [← Real.rpow_one_add' ha.le (by linarith : (1 : ℝ) + ((k : ℝ) - τ) ≠ 0)]; congr 1; ring
  have hrpow_k : (k : ℝ) ^ τ ≤ (k : ℝ) ^ Nat.ceil τ := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hk1 (Nat.le_ceil τ)
  have heq : a ^ ((k : ℝ) + 1 - τ) / Real.Gamma ((k : ℝ) + 1 - τ) =
      (a ^ (1 - τ) * ((k : ℝ) ^ τ * (a ^ k / (k ! : ℝ)))) /
        ((k : ℝ) ^ τ * Real.Gamma (k + 1 - τ) / (k ! : ℝ)) := by
    rw [show a ^ ((k : ℝ) + 1 - τ) = a ^ (1 - τ) * a ^ k by
      rw [← Real.rpow_natCast a k, ← Real.rpow_add ha]; congr 1; ring]
    have hkt_ne : (k : ℝ) ^ τ ≠ 0 := (Real.rpow_pos_of_pos hk_pos τ).ne'
    have hfac_ne : (k ! : ℝ) ≠ 0 := by positivity
    have hG_ne : Real.Gamma ((k : ℝ) + 1 - τ) ≠ 0 := hGamma_pos.ne'
    field_simp
  rw [TauCeti.regularizedGamma_eq_div]
  refine (div_le_div_of_nonneg_right hinc hGamma_pos.le).trans ?_
  rw [heq]; exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrpow_k (by positivity))
      (Real.rpow_nonneg ha.le _)) (by positivity)

private lemma exists_abs_rpow_mul_Gamma_sub_div_factorial_le (τ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, |(k : ℝ) ^ τ * Real.Gamma (k + 1 - τ) / (k ! : ℝ)| ≤ M := by
  obtain ⟨N, hN⟩ :=
    Metric.tendsto_atTop.1 (tendsto_rpow_mul_Gamma_sub_div_factorial τ) 1 zero_lt_one
  let f : ℕ → ℝ := fun k ↦ |(k : ℝ) ^ τ * Real.Gamma (k + 1 - τ) / (k ! : ℝ)|
  let S := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩ f
  refine ⟨max 2 S, by norm_num, fun k ↦ ?_⟩
  by_cases hk : N ≤ k
  · have hdist := hN k hk; rw [Real.dist_eq, abs_sub_lt_iff] at hdist
    exact (abs_le.2 ⟨by linarith, by linarith⟩).trans (le_max_left 2 S)
  · exact (Finset.le_sup' f (Finset.mem_range.2 (by omega : k < N + 1))).trans (le_max_right 2 S)

private lemma integral_poissonMass_paretoMeasure {xMin τ y : ℝ} (hxMin : 0 < xMin) (hτ : 1 < τ)
    (hy : 0 ≤ y) {k : ℕ} (hk : τ < (k : ℝ)) :
    ∫ η, Real.exp (-(η * y)) * (η * y) ^ k / (k ! : ℝ) ∂paretoMeasure xMin (τ - 1) =
      (τ - 1) * xMin ^ (τ - 1) * y ^ (τ - 1) / (k ! : ℝ) * Real.Gamma (k + 1 - τ) *
        (1 - TauCeti.regularizedGamma (k + 1 - τ) (xMin * y)) := by
  have hr : 0 < τ - 1 := by linarith
  have hk1 : k ≠ 0 := fun h0 ↦ by rw [h0, Nat.cast_zero] at hk; linarith
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp [hk1, Real.zero_rpow hr.ne']
  · let pmfTerm (z : ℝ) : ℝ := Real.exp (-z) * z ^ k / (k ! : ℝ)
    let c := (τ - 1) * xMin ^ (τ - 1)
    rw [TauCeti.Probability.integral_paretoMeasure_eq hxMin.le hr.le]; simp only [smul_eq_mul]
    have hcompl : ∀ η ∉ Set.Ici xMin, paretoPDFReal xMin (τ - 1) η * pmfTerm (η * y) = 0 :=
      fun η hη ↦ by rw [paretoPDFReal, ite_eq_right (by simpa using hη), zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, integral_Ici_eq_integral_Ioi]
    have hcongr1 : ∫ η in Set.Ioi xMin, paretoPDFReal xMin (τ - 1) η * pmfTerm (η * y) =
        ∫ η in Set.Ioi xMin, (c * η ^ (-((τ - 1) + 1))) * pmfTerm (η * y) :=
      setIntegral_congr_fun measurableSet_Ioi fun η hη ↦ by
        rw [paretoPDFReal, ite_eq_left hη.out.le]
    have hsubst := MeasureTheory.integral_comp_mul_right_Ioi
      (fun t : ℝ ↦ (c * (t / y) ^ (-((τ - 1) + 1))) * pmfTerm t) xMin hy_pos
    have hsubst_eq : ∫ η in Set.Ioi xMin, (c * η ^ (-((τ - 1) + 1))) * pmfTerm (η * y) =
        y⁻¹ * ∫ t in Set.Ioi (xMin * y), (c * (t / y) ^ (-((τ - 1) + 1))) * pmfTerm t := by
      convert hsubst using 2; ext η; rw [mul_div_cancel_right₀ η hy_pos.ne']
    change ∫ η in Set.Ioi xMin, paretoPDFReal xMin (τ - 1) η * pmfTerm (η * y) = _
    rw [hcongr1, hsubst_eq]
    have hcongr2 : ∫ t in Set.Ioi (xMin * y), (c * (t / y) ^ (-((τ - 1) + 1))) * pmfTerm t =
        (c * y ^ τ / (k ! : ℝ)) *
          ∫ t in Set.Ioi (xMin * y), t ^ ((k : ℝ) + 1 - τ - 1) * Real.exp (-t) := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_trans (mul_pos hxMin hy_pos) ht.out
      have hrpow_div : (t / y) ^ (-((τ - 1) + 1)) = y ^ τ * t ^ (-τ) := by
        rw [show -((τ - 1) + 1) = -τ by ring, Real.div_rpow ht_pos.le hy_pos.le,
          Real.rpow_neg ht_pos.le, Real.rpow_neg hy_pos.le, div_eq_mul_inv, inv_inv, mul_comm]
      have hpow1 : t ^ (-τ) * t ^ (k : ℝ) = t ^ ((k : ℝ) + 1 - τ - 1) := by
        rw [← Real.rpow_add ht_pos]; congr 1; ring
      dsimp only [pmfTerm]
      calc (c * (t / y) ^ (-((τ - 1) + 1))) * (Real.exp (-t) * t ^ k / (k ! : ℝ))
          = (c * y ^ τ / (k ! : ℝ)) * ((t ^ (-τ) * t ^ (k : ℝ)) * Real.exp (-t)) := by
              rw [hrpow_div, Real.rpow_natCast]; ring
        _ = (c * y ^ τ / (k ! : ℝ)) *
              (t ^ ((k : ℝ) + 1 - τ - 1) * Real.exp (-t)) := by rw [hpow1]
    rw [hcongr2, setIntegral_Ioi_rpow_mul_exp_neg (by linarith) (mul_pos hxMin hy_pos).le]
    have hy_pow : y⁻¹ * y ^ τ = y ^ (τ - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hy_pos]; congr 1; ring
    calc y⁻¹ * ((c * y ^ τ / (k ! : ℝ)) * (Real.Gamma ((k : ℝ) + 1 - τ) *
          (1 - TauCeti.regularizedGamma ((k : ℝ) + 1 - τ) (xMin * y))))
        = c * (y⁻¹ * y ^ τ) / (k ! : ℝ) * Real.Gamma ((k : ℝ) + 1 - τ) *
            (1 - TauCeti.regularizedGamma ((k : ℝ) + 1 - τ) (xMin * y)) := by ring
      _ = _ := by rw [hy_pow]

private lemma tendsto_integral_dominated_rpow {ν : Measure ℝ} {F : ℕ → ℝ → ℝ}
    {Y : ℝ → ℝ} {C L : ℝ} {N : ℕ}
    (hFm : ∀ k, AEStronglyMeasurable (F k) ν) (hYi : Integrable Y ν)
    (hbd : ∀ k, N < k → ∀ᵐ y ∂ν, ‖F k y‖ ≤ C * Y y)
    (hpt : ∀ᵐ y ∂ν, Tendsto (fun k ↦ F k y) atTop (nhds (L * Y y))) :
    Tendsto (fun k ↦ ∫ y, F k y ∂ν) atTop (nhds (L * ∫ y, Y y ∂ν)) := by
  have htend := tendsto_integral_filter_of_dominated_convergence (fun y ↦ C * Y y)
    (Eventually.of_forall hFm) ((eventually_gt_atTop N).mono hbd) (hYi.const_mul C) hpt
  rwa [integral_const_mul] at htend

/-- **General Pareto mixed-Poisson PMF asymptotic**: for `η ~ paretoFitnessMeasure xMin τ`
(`0 < xMin`, `1 < τ`) and independent `W ~ ν` (`W ≥ 0` a.e., `∫ w ^ (τ - 1) ∂ν < ∞`),
`k ^ τ * p_k → (τ - 1) * xMin ^ (τ - 1) * ∫ w ^ (τ - 1) ∂ν`. -/
theorem mixedPoisson_pareto_pmf_asymptotic {xMin τ : ℝ} (hxMin : 0 < xMin) (hτ : 1 < τ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν0 : ∀ᵐ w ∂ν, 0 ≤ w)
    (hνi : Integrable (fun w : ℝ ↦ w ^ (τ - 1)) ν) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ τ *
        mixedPoissonPMF ((paretoFitnessMeasure xMin τ).prod ν) (fun q : ℝ × ℝ ↦ q.1 * q.2) k)
      atTop (nhds ((τ - 1) * xMin ^ (τ - 1) * ∫ w, w ^ (τ - 1) ∂ν)) := by
  rw [paretoFitnessMeasure_apply]
  have hr : 0 < τ - 1 := by linarith
  let μη := paretoMeasure xMin (τ - 1)
  have _ : IsProbabilityMeasure μη := isProbabilityMeasure_paretoMeasure hxMin hr
  have hηae : ∀ᵐ η ∂μη, xMin ≤ η := TauCeti.Probability.ae_paretoMeasure_mem_Ici xMin (τ - 1)
  have hprod_nonneg : ∀ᵐ q : ℝ × ℝ ∂(μη.prod ν), 0 ≤ q.1 * q.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (hηae.mono fun _ h ↦ hxMin.le.trans h)).mp
      ((Measure.quasiMeasurePreserving_snd.ae hν0).mono fun _ hw hη ↦ mul_nonneg hη hw)
  have hint_prod : ∀ k : ℕ, Integrable (fun q : ℝ × ℝ ↦
      Real.exp (-(q.1 * q.2)) * (q.1 * q.2) ^ k / (k ! : ℝ)) (μη.prod ν) :=
    fun k ↦ integrable_exp_neg_mul_pow_div_factorial (measurable_fst.mul measurable_snd)
      hprod_nonneg k
  obtain ⟨M, _, hM⟩ := exists_abs_rpow_mul_Gamma_sub_div_factorial_le τ
  let c := (τ - 1) * xMin ^ (τ - 1)
  let F : ℕ → ℝ → ℝ := fun k w ↦
    (k : ℝ) ^ τ * ∫ η, Real.exp (-(η * w)) * (η * w) ^ k / (k ! : ℝ) ∂μη
  have hdom : ∀ k : ℕ, Nat.floor τ < k → ∀ᵐ w ∂ν, ‖F k w‖ ≤ (c * M) * w ^ (τ - 1) := fun k hk ↦ by
    filter_upwards [hν0] with w hw
    have hF0 : 0 ≤ F k w := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) τ)
      (integral_nonneg_of_ae (hηae.mono fun _ hη ↦ div_nonneg (mul_nonneg (Real.exp_pos _).le
        (pow_nonneg (mul_nonneg (hxMin.le.trans hη) hw) k)) (Nat.cast_nonneg _)))
    rw [Real.norm_of_nonneg hF0]; dsimp only [F]
    rw [integral_poissonMass_paretoMeasure hxMin hτ hw (Nat.lt_of_floor_lt hk)]
    have hpre : 0 ≤ c * w ^ (τ - 1) :=
      mul_nonneg (mul_nonneg hr.le (Real.rpow_nonneg hxMin.le _)) (Real.rpow_nonneg hw _)
    have hreg0 : 0 ≤ 1 - TauCeti.regularizedGamma (k + 1 - τ) (xMin * w) :=
      sub_nonneg.2 (TauCeti.regularizedGamma_le_one _ _)
    have hreg1 : 1 - TauCeti.regularizedGamma (k + 1 - τ) (xMin * w) ≤ 1 :=
      sub_le_self 1 (TauCeti.regularizedGamma_nonneg _ _)
    have hle_M : (k : ℝ) ^ τ * Real.Gamma (k + 1 - τ) / (k ! : ℝ) ≤ M :=
      (le_abs_self _).trans (hM k)
    calc (k : ℝ) ^ τ * (c * w ^ (τ - 1) / (k ! : ℝ) * Real.Gamma (k + 1 - τ) *
          (1 - TauCeti.regularizedGamma (k + 1 - τ) (xMin * w)))
        = (c * w ^ (τ - 1)) * ((k : ℝ) ^ τ * Real.Gamma (k + 1 - τ) / (k ! : ℝ)) *
            (1 - TauCeti.regularizedGamma (k + 1 - τ) (xMin * w)) := by ring
      _ ≤ (c * w ^ (τ - 1)) * M * 1 := by gcongr
      _ = (c * M) * w ^ (τ - 1) := by ring
  have hpt : ∀ᵐ w ∂ν, Tendsto (fun k : ℕ ↦ F k w) atTop (nhds (c * w ^ (τ - 1))) := by
    filter_upwards [hν0] with w hw
    rcases eq_or_lt_of_le hw with rfl | hw_pos
    · rw [Real.zero_rpow hr.ne', mul_zero]
      exact tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun k hk ↦ by
        simp [F, Nat.ne_of_gt hk])
    · have hlim : Tendsto (fun k : ℕ ↦ (c * w ^ (τ - 1)) *
          ((k : ℝ) ^ τ * Real.Gamma (k + 1 - τ) / (k ! : ℝ)) *
          (1 - TauCeti.regularizedGamma (k + 1 - τ) (xMin * w))) atTop
          (nhds ((c * w ^ (τ - 1)) * 1 * (1 - 0))) :=
        ((tendsto_rpow_mul_Gamma_sub_div_factorial τ).const_mul _).mul
          (tendsto_const_nhds.sub (tendsto_regularizedGamma_shift_atTop τ (mul_pos hxMin hw_pos)))
      rw [mul_one, sub_zero, mul_one] at hlim
      refine hlim.congr' ((eventually_gt_atTop (Nat.floor τ)).mono fun k hk ↦ ?_)
      dsimp only [F]; rw [integral_poissonMass_paretoMeasure hxMin hτ hw (Nat.lt_of_floor_lt hk)]
      ring
  have htend := tendsto_integral_dominated_rpow
    (fun k ↦ ((hint_prod k).integral_prod_right.aestronglyMeasurable).const_mul _) hνi hdom hpt
  exact htend.congr fun k ↦ by
    dsimp only [F]
    rw [mixedPoissonPMF_apply, integral_prod_symm _ (hint_prod k), integral_const_mul]

private lemma rpow_mul_regularizedGamma_le {r z : ℝ} (hr : 0 < r) (hz : 0 ≤ z)
    {k : ℕ} (hk : r < (k : ℝ)) :
    (k : ℝ) ^ r * TauCeti.regularizedGamma k z ≤
      z ^ r * ((k : ℝ) ^ r * Real.Gamma (k - r) / Real.Gamma k) := by
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · simp [Real.zero_rpow hr.ne']
  · have hkr_pos : 0 < (k : ℝ) - r := by linarith
    have hGamma_k : 0 < Real.Gamma k := Real.Gamma_pos_of_pos (by linarith)
    have hinc : TauCeti.lowerIncompleteGamma k z ≤ z ^ r * Real.Gamma (k - r) := by
      rw [TauCeti.lowerIncompleteGamma_eq_integral hz, intervalIntegral.integral_of_le hz]
      have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ ((k : ℝ) - 1) * Real.exp (-t)) (Set.Ioc 0 z) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hz).1
          (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) 0 z)
      have hint2 : IntegrableOn (fun t : ℝ ↦ z ^ r * (t ^ ((k : ℝ) - r - 1) * Real.exp (-t)))
          (Set.Ioc 0 z) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hz).1
          (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) 0 z)).const_mul _
      have hmono : ∫ t in Set.Ioc 0 z, t ^ ((k : ℝ) - 1) * Real.exp (-t) ≤
          ∫ t in Set.Ioc 0 z, z ^ r * (t ^ ((k : ℝ) - r - 1) * Real.exp (-t)) := by
        refine setIntegral_mono_on hint1 hint2 measurableSet_Ioc fun t ht ↦ ?_
        have hpow : t ^ ((k : ℝ) - 1) = t ^ ((k : ℝ) - r - 1) * t ^ r := by
          rw [← Real.rpow_add ht.1]; congr 1; ring
        have htr : t ^ r ≤ z ^ r := Real.rpow_le_rpow ht.1.le ht.2 hr.le
        have hpos_fac : 0 ≤ t ^ ((k : ℝ) - r - 1) * Real.exp (-t) :=
          mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_pos _).le
        calc t ^ ((k : ℝ) - 1) * Real.exp (-t)
            = (t ^ ((k : ℝ) - r - 1) * Real.exp (-t)) * t ^ r := by rw [hpow]; ring
          _ ≤ (t ^ ((k : ℝ) - r - 1) * Real.exp (-t)) * z ^ r := by gcongr
          _ = z ^ r * (t ^ ((k : ℝ) - r - 1) * Real.exp (-t)) := by ring
      have hintG : IntegrableOn (fun t : ℝ ↦ t ^ ((k : ℝ) - r - 1) * Real.exp (-t))
          (Set.Ioi 0) :=
        (Real.GammaIntegral_convergent hkr_pos).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi
      have hset : ∫ t in Set.Ioc 0 z, t ^ ((k : ℝ) - r - 1) * Real.exp (-t) ≤
          Real.Gamma (k - r) := by
        have hG : ∫ t in Set.Ioi 0, t ^ ((k : ℝ) - r - 1) * Real.exp (-t) = Real.Gamma (k - r) := by
          rw [Real.Gamma_eq_integral hkr_pos]
          exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _
        rw [← hG]; exact setIntegral_mono_set hintG ((ae_restrict_iff' measurableSet_Ioi).2
          (ae_of_all _ fun t ht ↦ mul_nonneg (Real.rpow_nonneg ht.out.le _) (Real.exp_pos _).le))
          Set.Ioc_subset_Ioi_self.eventuallySubset
      rw [integral_const_mul] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left hset (Real.rpow_nonneg hz r))
    rw [TauCeti.regularizedGamma_eq_div]
    calc (k : ℝ) ^ r * (TauCeti.lowerIncompleteGamma k z / Real.Gamma k)
        ≤ (k : ℝ) ^ r * ((z ^ r * Real.Gamma (k - r)) / Real.Gamma k) := by gcongr
      _ = z ^ r * ((k : ℝ) ^ r * Real.Gamma (k - r) / Real.Gamma k) := by ring

private lemma rpow_sub_one_mul_Gamma_div_Gamma_eq {k : ℕ} (hk : k ≠ 0) (τ : ℝ) :
    (k : ℝ) ^ (τ - 1) * Real.Gamma (k + 1 - τ) / Real.Gamma k =
      (k : ℝ) ^ τ * Real.Gamma (k + 1 - τ) / (k ! : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [Nat.cast_succ, Real.Gamma_nat_eq_factorial, Nat.factorial_succ, Nat.cast_mul]
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [Real.rpow_sub_one hm_pos.ne']
  have hfac_ne : (m ! : ℝ) ≠ 0 := by positivity
  push_cast; field_simp

private lemma tendsto_rpow_mul_regularizedGamma_atTop (τ : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (τ - 1) * TauCeti.regularizedGamma k a) atTop (nhds 0) := by
  let m := Nat.ceil τ + 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_rpow_mul_pow_div_factorial ha.le m)
    (Eventually.of_forall fun k ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)
      (TauCeti.regularizedGamma_nonneg _ _)) ((eventually_atTop.2 ⟨m, fun k hk ↦ ?_⟩))
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hinc : TauCeti.lowerIncompleteGamma ((n + 1 : ℕ) : ℝ) a ≤ a ^ (n + 1) := by
    rw [TauCeti.lowerIncompleteGamma_eq_integral ha.le]
    have hn_pos : (-1 : ℝ) < (((n + 1 : ℕ) : ℝ) - 1) := by
      rw [Nat.cast_succ, add_sub_cancel_right]; exact_mod_cast (by omega : (-1 : ℤ) < n)
    have hmono : ∫ t in (0 : ℝ)..a, t ^ (((n + 1 : ℕ) : ℝ) - 1) * Real.exp (-t) ≤
        ∫ _ in (0 : ℝ)..a, a ^ n := by
      refine intervalIntegral.integral_mono_on ha.le
        (TauCeti.intervalIntegrable_rpow_mul_exp_neg hn_pos 0 a) intervalIntegrable_const
        fun t ht ↦ ?_
      rw [Nat.cast_succ, add_sub_cancel_right, Real.rpow_natCast]
      simpa only [mul_one] using mul_le_mul (pow_le_pow_left₀ ht.1 ht.2 n)
        (Real.exp_le_one_iff.2 (neg_nonpos.2 ht.1)) (Real.exp_pos _).le (pow_nonneg ha.le n)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    exact hmono.trans_eq (by rw [pow_succ'])
  have hreg : TauCeti.regularizedGamma ((n + 1 : ℕ) : ℝ) a ≤
      ((n + 1 : ℕ) : ℝ) * (a ^ (n + 1) / ((n + 1) ! : ℝ)) := by
    rw [TauCeti.regularizedGamma_eq_div, show Real.Gamma ((n + 1 : ℕ) : ℝ) = (n ! : ℝ) by
      rw [Nat.cast_succ, Real.Gamma_nat_eq_factorial], Nat.factorial_succ, Nat.cast_mul]
    have hfac_ne : (n ! : ℝ) ≠ 0 := by positivity
    calc TauCeti.lowerIncompleteGamma ((n + 1 : ℕ) : ℝ) a / (n ! : ℝ)
        ≤ a ^ (n + 1) / (n ! : ℝ) := div_le_div_of_nonneg_right hinc (by positivity)
      _ = ((n + 1 : ℕ) : ℝ) * (a ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * (n ! : ℝ))) := by field_simp
  have hpow_le : ((n + 1 : ℕ) : ℝ) ^ τ ≤ ((n + 1 : ℕ) : ℝ) ^ m := by
    have hm_le : (τ : ℝ) ≤ (m : ℝ) :=
      (Nat.le_ceil τ).trans (by exact_mod_cast Nat.le_succ (Nat.ceil τ))
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hk1 hm_le
  calc ((n + 1 : ℕ) : ℝ) ^ (τ - 1) * TauCeti.regularizedGamma ((n + 1 : ℕ) : ℝ) a
      ≤ ((n + 1 : ℕ) : ℝ) ^ (τ - 1) * (((n + 1 : ℕ) : ℝ) * (a ^ (n + 1) / ((n + 1) ! : ℝ))) := by
          gcongr
    _ = ((n + 1 : ℕ) : ℝ) ^ τ * (a ^ (n + 1) / ((n + 1) ! : ℝ)) := by
          rw [← mul_assoc, ← Real.rpow_add_one hk_pos.ne', sub_add_cancel]
    _ ≤ ((n + 1 : ℕ) : ℝ) ^ m * (a ^ (n + 1) / ((n + 1) ! : ℝ)) := by gcongr

private lemma paretoMeasure_eq_withDensity_Ioi {xMin r : ℝ} :
    paretoMeasure xMin r = (volume.restrict (Set.Ioi xMin)).withDensity
      (fun η ↦ ENNReal.ofReal (r * xMin ^ r * η ^ (-(r + 1)))) := by
  rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal,
    ← withDensity_indicator measurableSet_Ioi]
  refine withDensity_congr_ae ?_
  change ∀ᵐ η ∂volume, _; rw [ae_iff]
  have hsub : {η : ℝ | ¬ ENNReal.ofReal (paretoPDFReal xMin r η) =
      Set.indicator (Set.Ioi xMin)
        (fun η ↦ ENNReal.ofReal (r * xMin ^ r * η ^ (-(r + 1)))) η} ⊆ {xMin} := by
    intro η hη; rw [Set.mem_singleton_iff]; by_contra hne; apply hη
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [paretoPDFReal, ite_eq_right (not_le.2 hlt), ENNReal.ofReal_zero,
        Set.indicator_of_notMem (not_lt.2 hlt.le)]
    · rw [paretoPDFReal, ite_eq_left hgt.le, Set.indicator_of_mem hgt]
  exact measure_mono_null hsub (measure_singleton xMin)

private lemma integral_regularizedGamma_paretoMeasure {xMin τ y : ℝ} (hxMin : 0 < xMin)
    (hτ : 1 < τ) (hy : 0 ≤ y) {k : ℕ} (hk : τ < (k : ℝ)) :
    ∫ η, TauCeti.regularizedGamma k (η * y) ∂paretoMeasure xMin (τ - 1) =
      TauCeti.regularizedGamma k (xMin * y) +
        xMin ^ (τ - 1) * y ^ (τ - 1) * (Real.Gamma (k + 1 - τ) / Real.Gamma k) *
          (1 - TauCeti.regularizedGamma (k + 1 - τ) (xMin * y)) := by
  have hr : 0 < τ - 1 := by linarith
  have hk_pos : (0 : ℝ) < k := by linarith
  have hs_pos : 0 < (k : ℝ) + 1 - τ := by linarith
  have hkG_pos : 0 < Real.Gamma k := Real.Gamma_pos_of_pos hk_pos
  have hsG_pos : 0 < Real.Gamma ((k : ℝ) + 1 - τ) := Real.Gamma_pos_of_pos hs_pos
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp [Real.zero_rpow hr.ne']
  · let μη := paretoMeasure xMin (τ - 1)
    let c := (τ - 1) * xMin ^ (τ - 1); let w := xMin ^ (τ - 1) * y ^ (τ - 1)
    let gKer (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (t ^ ((k : ℝ) - 1) * Real.exp (-t))
    let pKer (η : ℝ) : ℝ≥0∞ := ENNReal.ofReal (c * η ^ (-((τ - 1) + 1)))
    let mKer (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (min 1 ((xMin * y / t) ^ (τ - 1)))
    have _ : IsProbabilityMeasure μη := isProbabilityMeasure_paretoMeasure hxMin hr
    have hint : Integrable (fun η ↦ TauCeti.regularizedGamma k (η * y)) μη :=
      Integrable.of_bound (TauCeti.measurable_regularizedGamma.comp
        (measurable_const.prodMk (measurable_id.mul_const y))).aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ by
          rw [Real.norm_of_nonneg (TauCeti.regularizedGamma_nonneg _ _)]
          exact TauCeti.regularizedGamma_le_one _ _)
    let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ if p.2 ≤ p.1 * y then pKer p.1 * gKer p.2 else 0
    have hF_meas : Measurable F :=
      Measurable.ite (measurableSet_le measurable_snd (measurable_fst.mul_const y))
        (by fun_prop) measurable_const
    have hL : ∫⁻ η in Set.Ioi xMin, pKer η * ENNReal.ofReal (TauCeti.regularizedGamma k (η * y)) =
        ENNReal.ofReal (Real.Gamma k)⁻¹ * ∫⁻ η in Set.Ioi xMin, ∫⁻ t in Set.Ioi 0, F (η, t) := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun η hη ↦ ?_
      have hηy0 : 0 ≤ η * y := (mul_pos (lt_trans hxMin hη.out) hy_pos).le
      have hreg_eq : ENNReal.ofReal (TauCeti.regularizedGamma k (η * y)) =
          ENNReal.ofReal (Real.Gamma k)⁻¹ * ∫⁻ t in Set.Ioi 0, Set.indicator (Set.Iic (η * y))
            gKer t := by
        rw [TauCeti.regularizedGamma_eq_div, div_eq_inv_mul,
          ENNReal.ofReal_mul (inv_nonneg.2 hkG_pos.le),
          ofReal_lowerIncompleteGamma_eq_lintegral hk_pos hηy0,
          lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
          Set.Iic_inter_Ioi]
      rw [hreg_eq, ← mul_assoc, mul_comm (pKer η), mul_assoc,
        ← lintegral_const_mul _ ((by fun_prop : Measurable gKer).indicator measurableSet_Iic)]
      congr 1; exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        by_cases ht : t ≤ η * y <;> simp [F, ht]
    have hinner : ∀ t : ℝ, 0 < t → ∫⁻ η in Set.Ioi xMin, F (η, t) = mKer t * gKer t :=
      fun t ht ↦ by
        have hcongr : ∫⁻ η in Set.Ioi xMin, F (η, t) =
            (∫⁻ η in Set.Ioi xMin, Set.indicator (Set.Ici (t / y)) pKer η) * gKer t := by
          rw [← lintegral_mul_const _ ((by fun_prop : Measurable pKer).indicator measurableSet_Ici)]
          refine setLIntegral_congr_fun measurableSet_Ioi fun η _ ↦ ?_
          have hiff : t ≤ η * y ↔ t / y ≤ η := (div_le_iff₀ hy_pos).symm
          by_cases hle : t ≤ η * y
          · simp [F, hle, hiff.1 hle]
          · have hnot : ¬ t / y ≤ η := fun h ↦ hle (hiff.2 h)
            rw [Set.indicator_of_notMem hnot, zero_mul]; simp [F, hle]
        rw [hcongr, lintegral_indicator measurableSet_Ici,
          Measure.restrict_restrict measurableSet_Ici]
        congr 1
        by_cases htx : t / y ≤ xMin
        · have hinter : Set.Ici (t / y) ∩ Set.Ioi xMin = Set.Ioi xMin :=
            Set.inter_eq_right.2 fun _ hη ↦ htx.trans hη.out.le
          dsimp only [pKer, mKer]
          rw [hinter, lintegral_Ioi_paretoDensity hxMin hr le_rfl, div_self hxMin.ne',
            Real.one_rpow,
            min_eq_left (Real.one_le_rpow ((one_le_div ht).2 ((div_le_iff₀ hy_pos).1 htx)) hr.le)]
        · have hxlt : xMin < t / y := lt_of_not_ge htx
          have hinter : Set.Ici (t / y) ∩ Set.Ioi xMin = Set.Ici (t / y) :=
            Set.inter_eq_left.2 fun _ hη ↦ hxlt.trans_le hη.out
          dsimp only [pKer, mKer]
          rw [hinter, ← restrict_Ioi_eq_restrict_Ici, lintegral_Ioi_paretoDensity hxMin hr hxlt.le,
            min_eq_right (Real.rpow_le_one (by positivity)
              ((div_le_one ht).2 ((le_div_iff₀ hy_pos).1 hxlt.le)) hr.le)]
          congr 2; field_simp
    have hpart1 : ∫⁻ t in Set.Ioc 0 (xMin * y), mKer t * gKer t =
        ENNReal.ofReal (Real.Gamma k) * ENNReal.ofReal (TauCeti.regularizedGamma k (xMin * y)) := by
      have hc1 : ∫⁻ t in Set.Ioc 0 (xMin * y), mKer t * gKer t =
          ∫⁻ t in Set.Ioc 0 (xMin * y), gKer t :=
        setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
          dsimp only [mKer]; rw [min_eq_left (Real.one_le_rpow ((one_le_div ht.1).2 ht.2) hr.le),
            ENNReal.ofReal_one, one_mul]
      rw [hc1, ← ENNReal.ofReal_mul hkG_pos.le, TauCeti.regularizedGamma_eq_div (k : ℝ) (xMin * y),
        mul_div_cancel₀ _ hkG_pos.ne',
        ofReal_lowerIncompleteGamma_eq_lintegral hk_pos (mul_pos hxMin hy_pos).le]
    have hpart2 : ∫⁻ t in Set.Ioi (xMin * y), mKer t * gKer t =
        ENNReal.ofReal (Real.Gamma k) *
          ENNReal.ofReal (w * (Real.Gamma (k + 1 - τ) / Real.Gamma k) *
            (1 - TauCeti.regularizedGamma (k + 1 - τ) (xMin * y))) := by
      have hc2 : ∫⁻ t in Set.Ioi (xMin * y), mKer t * gKer t = ENNReal.ofReal w *
          ∫⁻ t in Set.Ioi (xMin * y),
            ENNReal.ofReal (t ^ ((k : ℝ) + 1 - τ - 1) * Real.exp (-t)) := by
        rw [← lintegral_const_mul _ (by fun_prop)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        have ht_pos : 0 < t := lt_trans (mul_pos hxMin hy_pos) ht.out
        dsimp only [mKer, gKer]
        rw [min_eq_right (Real.rpow_le_one (by positivity) ((div_le_one ht_pos).2 ht.out.le) hr.le),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [Real.div_rpow (by positivity) ht_pos.le, Real.mul_rpow hxMin.le hy_pos.le]
        have hpow : t ^ ((k : ℝ) - 1) / t ^ (τ - 1) = t ^ ((k : ℝ) + 1 - τ - 1) := by
          rw [← Real.rpow_sub ht_pos]; congr 1; ring
        calc w / t ^ (τ - 1) * (t ^ ((k : ℝ) - 1) * Real.exp (-t))
            = w * ((t ^ ((k : ℝ) - 1) / t ^ (τ - 1)) * Real.exp (-t)) := by ring
          _ = w * (t ^ ((k : ℝ) + 1 - τ - 1) * Real.exp (-t)) := by rw [hpow]
      have hint_G : IntegrableOn (fun t : ℝ ↦ t ^ ((k : ℝ) + 1 - τ - 1) * Real.exp (-t))
          (Set.Ioi 0) :=
        (Real.GammaIntegral_convergent hs_pos).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi
      have hIoi_lint : ∫⁻ t in Set.Ioi (xMin * y),
          ENNReal.ofReal (t ^ ((k : ℝ) + 1 - τ - 1) * Real.exp (-t)) =
          ENNReal.ofReal (Real.Gamma ((k : ℝ) + 1 - τ) *
            (1 - TauCeti.regularizedGamma ((k : ℝ) + 1 - τ) (xMin * y))) := by
        rw [← setIntegral_Ioi_rpow_mul_exp_neg hs_pos (mul_pos hxMin hy_pos).le]
        exact (ofReal_integral_eq_lintegral_ofReal
          (hint_G.mono_set (Set.Ioi_subset_Ioi (mul_pos hxMin hy_pos).le))
          ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht ↦
            mul_nonneg (Real.rpow_nonneg ((mul_pos hxMin hy_pos).trans ht).le _)
              (Real.exp_pos _).le))).symm
      have hw0 : 0 ≤ w := mul_nonneg (Real.rpow_nonneg hxMin.le _) (Real.rpow_nonneg hy_pos.le _)
      rw [hc2, hIoi_lint, ← ENNReal.ofReal_mul hw0, ← ENNReal.ofReal_mul hkG_pos.le]
      congr 1; have hkG_ne : Real.Gamma k ≠ 0 := hkG_pos.ne'; field_simp
    have hw_term0 : 0 ≤ w * (Real.Gamma (k + 1 - τ) / Real.Gamma k) *
        (1 - TauCeti.regularizedGamma (k + 1 - τ) (xMin * y)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hxMin.le _)
        (Real.rpow_nonneg hy_pos.le _)) (div_nonneg hsG_pos.le hkG_pos.le))
        (sub_nonneg.2 (TauCeti.regularizedGamma_le_one _ _))
    have hR : ∫⁻ t in Set.Ioi 0, ∫⁻ η in Set.Ioi xMin, F (η, t) =
        ENNReal.ofReal (Real.Gamma k) * ENNReal.ofReal (TauCeti.regularizedGamma k (xMin * y) +
          w * (Real.Gamma (k + 1 - τ) / Real.Gamma k) *
            (1 - TauCeti.regularizedGamma (k + 1 - τ) (xMin * y))) := by
      rw [setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hinner t ht.out,
        ← Set.Ioc_union_Ioi_eq_Ioi (mul_pos hxMin hy_pos).le,
        lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same, hpart1, hpart2, ← mul_add,
        ← ENNReal.ofReal_add (TauCeti.regularizedGamma_nonneg _ _) hw_term0]
    have hlint_eq : ∫⁻ η, ENNReal.ofReal (TauCeti.regularizedGamma k (η * y)) ∂μη =
        ENNReal.ofReal (TauCeti.regularizedGamma k (xMin * y) +
          w * (Real.Gamma (k + 1 - τ) / Real.Gamma k) *
            (1 - TauCeti.regularizedGamma (k + 1 - τ) (xMin * y))) := by
      dsimp only [μη]
      rw [paretoMeasure_eq_withDensity_Ioi,
        lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
      change ∫⁻ η in Set.Ioi xMin, pKer η * ENNReal.ofReal (TauCeti.regularizedGamma k (η * y)) = _
      rw [hL, ← lintegral_prod _ hF_meas.aemeasurable, lintegral_prod_symm _ hF_meas.aemeasurable,
        hR, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hkG_pos.le),
        inv_mul_cancel₀ hkG_pos.ne', ENNReal.ofReal_one, one_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ TauCeti.regularizedGamma_nonneg _ _)] at hlint_eq
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg_of_ae (ae_of_all _ fun _ ↦ TauCeti.regularizedGamma_nonneg _ _))
      (add_nonneg (TauCeti.regularizedGamma_nonneg _ _) hw_term0)).1 hlint_eq

/-- **General Pareto mixed-Poisson upper-tail asymptotic**: for `η ~ paretoFitnessMeasure xMin τ`
(`0 < xMin`, `1 < τ`) and independent `W ~ ν` (`W ≥ 0` a.e., `∫ w ^ (τ - 1) ∂ν < ∞`),
`k ^ (τ - 1) * ∑' s, p (k + s) → xMin ^ (τ - 1) * ∫ w ^ (τ - 1) ∂ν`. -/
theorem mixedPoisson_pareto_tail_asymptotic {xMin τ : ℝ} (hxMin : 0 < xMin) (hτ : 1 < τ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν0 : ∀ᵐ w ∂ν, 0 ≤ w)
    (hνi : Integrable (fun w : ℝ ↦ w ^ (τ - 1)) ν) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (τ - 1) * ∑' s : ℕ,
        mixedPoissonPMF ((paretoFitnessMeasure xMin τ).prod ν) (fun q : ℝ × ℝ ↦ q.1 * q.2) (k + s))
      atTop (nhds (xMin ^ (τ - 1) * ∫ w, w ^ (τ - 1) ∂ν)) := by
  rw [paretoFitnessMeasure_apply]
  have hr : 0 < τ - 1 := by linarith
  let μη := paretoMeasure xMin (τ - 1)
  have _ : IsProbabilityMeasure μη := isProbabilityMeasure_paretoMeasure hxMin hr
  obtain ⟨M, _, hM⟩ := exists_abs_rpow_mul_Gamma_sub_div_factorial_le τ
  let G₁ : ℕ → ℝ → ℝ := fun k w ↦ (k : ℝ) ^ (τ - 1) * TauCeti.regularizedGamma k (xMin * w)
  let G₂ : ℕ → ℝ → ℝ := fun k w ↦ xMin ^ (τ - 1) * w ^ (τ - 1) *
    ((k : ℝ) ^ (τ - 1) * Real.Gamma (k + 1 - τ) / Real.Gamma k) *
    (1 - TauCeti.regularizedGamma (k + 1 - τ) (xMin * w))
  have hG₁_meas : ∀ k : ℕ, AEStronglyMeasurable (G₁ k) ν := fun k ↦
    ((TauCeti.measurable_regularizedGamma.comp
      (measurable_const.prodMk (measurable_const.mul measurable_id))).aestronglyMeasurable
      ).const_mul _
  have hG₂_meas : ∀ k : ℕ, AEStronglyMeasurable (G₂ k) ν := fun k ↦
    (by fun_prop : Measurable (G₂ k)).aestronglyMeasurable
  have hG₁_bd : ∀ k : ℕ, Nat.floor τ < k → ∀ᵐ w ∂ν,
      ‖G₁ k w‖ ≤ (xMin ^ (τ - 1) * M) * w ^ (τ - 1) := fun k hk ↦ by
    filter_upwards [hν0] with w hw
    have hkτ : τ < (k : ℝ) := Nat.lt_of_floor_lt hk
    have hk_ne : k ≠ 0 := fun h0 ↦ by rw [h0, Nat.cast_zero] at hkτ; linarith
    have hle := rpow_mul_regularizedGamma_le hr (mul_nonneg hxMin.le hw) (by linarith : τ - 1 < k)
    rw [show (k : ℝ) - (τ - 1) = k + 1 - τ by ring,
      rpow_sub_one_mul_Gamma_div_Gamma_eq hk_ne τ, Real.mul_rpow hxMin.le hw] at hle
    have hM_le : (k : ℝ) ^ τ * Real.Gamma (k + 1 - τ) / (k ! : ℝ) ≤ M :=
      (le_abs_self _).trans (hM k)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)
      (TauCeti.regularizedGamma_nonneg _ _))]
    calc (k : ℝ) ^ (τ - 1) * TauCeti.regularizedGamma k (xMin * w)
        ≤ (xMin ^ (τ - 1) * w ^ (τ - 1)) *
          ((k : ℝ) ^ τ * Real.Gamma (k + 1 - τ) / (k ! : ℝ)) := hle
      _ ≤ (xMin ^ (τ - 1) * w ^ (τ - 1)) * M := by gcongr
      _ = (xMin ^ (τ - 1) * M) * w ^ (τ - 1) := by ring
  have hG₂_bd : ∀ k : ℕ, Nat.floor τ < k → ∀ᵐ w ∂ν,
      ‖G₂ k w‖ ≤ (xMin ^ (τ - 1) * M) * w ^ (τ - 1) := fun k hk ↦ by
    filter_upwards [hν0] with w hw
    have hkτ : τ < (k : ℝ) := Nat.lt_of_floor_lt hk
    have hk_ne : k ≠ 0 := fun h0 ↦ by rw [h0, Nat.cast_zero] at hkτ; linarith
    have hk_pos : (0 : ℝ) < k := by linarith
    have hs_pos : 0 < (k : ℝ) + 1 - τ := by linarith
    have hnonneg : 0 ≤ G₂ k w :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hxMin.le _) (Real.rpow_nonneg hw _))
        (div_nonneg (mul_nonneg (Real.rpow_nonneg hk_pos.le _) (Real.Gamma_pos_of_pos hs_pos).le)
          (Real.Gamma_pos_of_pos hk_pos).le)) (sub_nonneg.2 (TauCeti.regularizedGamma_le_one _ _))
    have hM_le : (k : ℝ) ^ τ * Real.Gamma (k + 1 - τ) / (k ! : ℝ) ≤ M :=
      (le_abs_self _).trans (hM k)
    have hreg0 : 0 ≤ 1 - TauCeti.regularizedGamma (k + 1 - τ) (xMin * w) :=
      sub_nonneg.2 (TauCeti.regularizedGamma_le_one _ _)
    have hreg1 : 1 - TauCeti.regularizedGamma (k + 1 - τ) (xMin * w) ≤ 1 :=
      sub_le_self 1 (TauCeti.regularizedGamma_nonneg _ _)
    calc ‖G₂ k w‖ = xMin ^ (τ - 1) * w ^ (τ - 1) *
          ((k : ℝ) ^ τ * Real.Gamma (k + 1 - τ) / (k ! : ℝ)) *
          (1 - TauCeti.regularizedGamma (k + 1 - τ) (xMin * w)) := by
            rw [Real.norm_of_nonneg hnonneg]; dsimp only [G₂]
            rw [rpow_sub_one_mul_Gamma_div_Gamma_eq hk_ne τ]
      _ ≤ xMin ^ (τ - 1) * w ^ (τ - 1) * M * 1 := by gcongr
      _ = (xMin ^ (τ - 1) * M) * w ^ (τ - 1) := by ring
  have hG₁_pt : ∀ᵐ w ∂ν, Tendsto (fun k : ℕ ↦ G₁ k w) atTop (nhds (0 * w ^ (τ - 1))) := by
    filter_upwards [hν0] with w hw; rw [zero_mul]
    rcases eq_or_lt_of_le hw with rfl | hw_pos
    · simp [G₁]
    · exact tendsto_rpow_mul_regularizedGamma_atTop τ (mul_pos hxMin hw_pos)
  have hG₂_pt : ∀ᵐ w ∂ν, Tendsto (fun k : ℕ ↦ G₂ k w) atTop
      (nhds (xMin ^ (τ - 1) * w ^ (τ - 1))) := by
    filter_upwards [hν0] with w hw
    rcases eq_or_lt_of_le hw with rfl | hw_pos
    · simp [G₂, Real.zero_rpow hr.ne']
    · have hlim : Tendsto (fun k : ℕ ↦ xMin ^ (τ - 1) * w ^ (τ - 1) *
          ((k : ℝ) ^ τ * Real.Gamma (k + 1 - τ) / (k ! : ℝ)) *
          (1 - TauCeti.regularizedGamma (k + 1 - τ) (xMin * w))) atTop
          (nhds (xMin ^ (τ - 1) * w ^ (τ - 1) * 1 * (1 - 0))) :=
        ((tendsto_rpow_mul_Gamma_sub_div_factorial τ).const_mul _).mul
          (tendsto_const_nhds.sub (tendsto_regularizedGamma_shift_atTop τ (mul_pos hxMin hw_pos)))
      rw [mul_one, sub_zero, mul_one] at hlim
      exact hlim.congr' ((eventually_gt_atTop 0).mono fun k hk ↦ by
        dsimp only [G₂]; rw [rpow_sub_one_mul_Gamma_div_Gamma_eq (Nat.ne_of_gt hk) τ])
  have htend₁ := tendsto_integral_dominated_rpow hG₁_meas hνi hG₁_bd hG₁_pt; rw [zero_mul] at htend₁
  have hsum_lim := htend₁.add (tendsto_integral_dominated_rpow hG₂_meas hνi hG₂_bd hG₂_pt)
  rw [zero_add] at hsum_lim
  refine hsum_lim.congr' ((eventually_gt_atTop (Nat.floor τ)).mono fun k hk ↦ ?_)
  have hkτ : τ < (k : ℝ) := Nat.lt_of_floor_lt hk
  have hk_ne : k ≠ 0 := fun h0 ↦ by rw [h0, Nat.cast_zero] at hkτ; linarith
  have hprod_meas : Measurable (fun q : ℝ × ℝ ↦ q.1 * q.2) := measurable_fst.mul measurable_snd
  have hprod_nonneg : ∀ᵐ q : ℝ × ℝ ∂(μη.prod ν), 0 ≤ q.1 * q.2 :=
    (Measure.quasiMeasurePreserving_fst.ae
      ((TauCeti.Probability.ae_paretoMeasure_mem_Ici xMin (τ - 1)).mono
        fun _ h ↦ hxMin.le.trans h)).mp
      ((Measure.quasiMeasurePreserving_snd.ae hν0).mono fun _ hw hη ↦ mul_nonneg hη hw)
  have hreg_prod_int : Integrable (fun q : ℝ × ℝ ↦ TauCeti.regularizedGamma k (q.1 * q.2))
      (μη.prod ν) :=
    Integrable.of_bound ((TauCeti.measurable_regularizedGamma.comp
      (measurable_const.prodMk hprod_meas)).aestronglyMeasurable) 1 (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg (TauCeti.regularizedGamma_nonneg _ _)]
        exact TauCeti.regularizedGamma_le_one _ _)
  have htail_eq : (k : ℝ) ^ (τ - 1) *
      ∑' s : ℕ, mixedPoissonPMF (μη.prod ν) (fun q : ℝ × ℝ ↦ q.1 * q.2) (k + s) =
      ∫ w, G₁ k w + G₂ k w ∂ν := by
    rw [tsum_nat_add_mixedPoissonPMF_eq_integral_regularizedGamma hprod_meas hprod_nonneg hk_ne,
      integral_prod_symm _ hreg_prod_int, ← integral_const_mul]
    refine integral_congr_ae (hν0.mono fun w hw ↦ ?_)
    dsimp only [G₁, G₂]; rw [integral_regularizedGamma_paretoMeasure hxMin hτ hw hkτ]; ring
  exact (htail_eq.trans (integral_add
    (Integrable.mono' (hνi.const_mul (xMin ^ (τ - 1) * M)) (hG₁_meas k) (hG₁_bd k hk))
    (Integrable.mono' (hνi.const_mul (xMin ^ (τ - 1) * M)) (hG₂_meas k) (hG₂_bd k hk)))).symm

/-- Non-vacuous `HasPowerLawPMF` for `mixedPoissonPMF` with `paretoFitnessMeasure`. -/
theorem hasPowerLawPMF_mixedPoisson_pareto {xMin τ : ℝ} (hxMin : 0 < xMin) (hτ : 1 < τ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν0 : ∀ᵐ w ∂ν, 0 ≤ w)
    (hνi : Integrable (fun w : ℝ ↦ w ^ (τ - 1)) ν) (hν_pos : 0 < ∫ w, w ^ (τ - 1) ∂ν) :
    HasPowerLawPMF
      (mixedPoissonPMF ((paretoFitnessMeasure xMin τ).prod ν) (fun q : ℝ × ℝ ↦ q.1 * q.2)) τ := by
  rw [hasPowerLawPMF_iff_tendsto_rpow_mul]; have hr : 0 < τ - 1 := by linarith
  exact ⟨_, by positivity, mixedPoisson_pareto_pmf_asymptotic hxMin hτ hν0 hνi⟩

/-- Non-vacuous `HasPowerLawTail` for `mixedPoissonPMF` with `paretoFitnessMeasure`. -/
theorem hasPowerLawTail_mixedPoisson_pareto {xMin τ : ℝ} (hxMin : 0 < xMin) (hτ : 1 < τ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν0 : ∀ᵐ w ∂ν, 0 ≤ w)
    (hνi : Integrable (fun w : ℝ ↦ w ^ (τ - 1)) ν) (hν_pos : 0 < ∫ w, w ^ (τ - 1) ∂ν) :
    HasPowerLawTail
      (mixedPoissonPMF ((paretoFitnessMeasure xMin τ).prod ν) (fun q : ℝ × ℝ ↦ q.1 * q.2)) τ := by
  rw [hasPowerLawTail_iff_tendsto_rpow_mul]
  exact ⟨_, by positivity, mixedPoisson_pareto_tail_asymptotic hxMin hτ hν0 hνi⟩

/-! ## Section 3: Power-Law Specializations (`ctbpFitnessAgingPMF`, `GrowthClass`, and
`naiveProductPMF`) -/

private lemma ae_paretoFitnessMeasure_nonneg {xMin τ : ℝ} (hxMin : 0 < xMin) :
    ∀ᵐ η ∂paretoFitnessMeasure xMin τ, 0 ≤ η := by
  rw [paretoFitnessMeasure_apply]
  exact (TauCeti.Probability.ae_paretoMeasure_mem_Ici xMin (τ - 1)).mono fun _ h ↦ hxMin.le.trans h

private lemma ctbp_pareto_pmf_and_tail {xMin τ α : ℝ} (hxMin : 0 < xMin) (hτ : 2 < τ)
    (hα : 0 < α) {Y : ℝ → ℝ} (hYm : Measurable Y) (hY0 : ∀ x, 0 < x → 0 ≤ Y x)
    (hYi : Integrable (fun x ↦ (Y x) ^ (τ - 1)) (expMeasure α)) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ τ * ctbpFitnessAgingPMF (paretoFitnessMeasure xMin τ) Y α k)
        atTop (nhds ((τ - 1) * xMin ^ (τ - 1) * ∫ x, (Y x) ^ (τ - 1) ∂(expMeasure α))) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (τ - 1) *
          ∑' s : ℕ, ctbpFitnessAgingPMF (paretoFitnessMeasure xMin τ) Y α (k + s))
        atTop (nhds (xMin ^ (τ - 1) * ∫ x, (Y x) ^ (τ - 1) ∂(expMeasure α))) := by
  have _ : IsProbabilityMeasure ((expMeasure α).map Y) := isProbabilityMeasure_map_expMeasure hYm hα
  have _ : IsProbabilityMeasure (paretoFitnessMeasure xMin τ) :=
    isProbabilityMeasure_paretoFitnessMeasure hxMin (by linarith)
  have h1 := mixedPoisson_pareto_pmf_asymptotic hxMin (by linarith)
    (ae_nonneg_map_expMeasure hYm hY0 α) (integrable_rpow_map_expMeasure hYm hYi)
  have h2 := mixedPoisson_pareto_tail_asymptotic hxMin (by linarith)
    (ae_nonneg_map_expMeasure hYm hY0 α) (integrable_rpow_map_expMeasure hYm hYi)
  rw [integral_rpow_map_expMeasure hYm α (τ - 1)] at h1 h2
  have heq := ctbpFitnessAgingPMF_eq_mixedPoissonPMF_map
    (ae_paretoFitnessMeasure_nonneg (τ := τ) hxMin) hYm hY0 hα
  exact ⟨h1.congr fun k ↦ by rw [heq k], h2.congr fun k ↦ by simp_rw [heq]⟩

/-- **Power-law PMF asymptotic for `ctbpFitnessAgingPMF`** with `paretoFitnessMeasure xMin τ`. -/
theorem prop_fitness_only_power_law_pmf {xMin τ α : ℝ} (hxMin : 0 < xMin) (hτ : 2 < τ)
    (hα : 0 < α) {Y : ℝ → ℝ} (hYm : Measurable Y) (hY0 : ∀ x, 0 < x → 0 ≤ Y x)
    (hYi : Integrable (fun x ↦ (Y x) ^ (τ - 1)) (expMeasure α)) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ τ * ctbpFitnessAgingPMF (paretoFitnessMeasure xMin τ) Y α k)
      atTop (nhds ((τ - 1) * xMin ^ (τ - 1) * ∫ x, (Y x) ^ (τ - 1) ∂(expMeasure α))) :=
  (ctbp_pareto_pmf_and_tail hxMin hτ hα hYm hY0 hYi).1

/-- Strict positivity of `(τ - 1) * xMin ^ (τ - 1) * E[Y ^ (τ - 1)]`. -/
theorem prop_fitness_only_power_law_limit_pos {xMin τ α : ℝ} (hxMin : 0 < xMin) (hτ : 2 < τ)
    {Y : ℝ → ℝ} (hYpos : 0 < ∫ x, (Y x) ^ (τ - 1) ∂(expMeasure α)) :
    0 < (τ - 1) * xMin ^ (τ - 1) * ∫ x, (Y x) ^ (τ - 1) ∂(expMeasure α) := by
  have hr : 0 < τ - 1 := by linarith
  positivity

/-- **Power-law upper-tail asymptotic for `ctbpFitnessAgingPMF`** with `paretoFitnessMeasure`. -/
theorem prop_fitness_only_power_law_tail {xMin τ α : ℝ} (hxMin : 0 < xMin) (hτ : 2 < τ)
    (hα : 0 < α) {Y : ℝ → ℝ} (hYm : Measurable Y) (hY0 : ∀ x, 0 < x → 0 ≤ Y x)
    (hYi : Integrable (fun x ↦ (Y x) ^ (τ - 1)) (expMeasure α)) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (τ - 1) *
        ∑' s : ℕ, ctbpFitnessAgingPMF (paretoFitnessMeasure xMin τ) Y α (k + s))
      atTop (nhds (xMin ^ (τ - 1) * ∫ x, (Y x) ^ (τ - 1) ∂(expMeasure α))) :=
  (ctbp_pareto_pmf_and_tail hxMin hτ hα hYm hY0 hYi).2

/-- Power-law PMF asymptotic specialized to Pareto fitness without aging. -/
theorem prop_fitness_only_power_law_fpl {xMin τ α : ℝ} (hxMin : 0 < xMin) (hτ : 2 < τ)
    (hα : 0 < α) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ τ * ctbpFitnessAgingPMF (paretoFitnessMeasure xMin τ)
        (cumAging (Set.indicator (Set.Ici 0) (fun _ ↦ (1 : ℝ)))) α k)
      atTop (nhds ((τ - 1) * xMin ^ (τ - 1) * ∫ x, (max x 0) ^ (τ - 1) ∂(expMeasure α))) := by
  rw [funext cumAging_noAging]
  exact prop_fitness_only_power_law_pmf hxMin hτ hα (by fun_prop) (fun x _ ↦ le_max_right x 0)
    (integrable_max_zero_rpow_expMeasure hα (by linarith))

/-- Power-law PMF asymptotic specialized to Pareto fitness with cumulative aging `cumAging h`. -/
theorem prop_fitness_only_power_law_fplA {xMin τ α : ℝ} (hxMin : 0 < xMin) (hτ : 2 < τ)
    (hα : 0 < α) {h : ℝ → ℝ} (hh : ∀ s, 0 ≤ h s) (hh_int : IntegrableOn h (Set.Ioi 0))
    (hh_one : ∫ s in Set.Ioi 0, h s = 1) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ τ *
        ctbpFitnessAgingPMF (paretoFitnessMeasure xMin τ) (cumAging h) α k)
      atTop (nhds ((τ - 1) * xMin ^ (τ - 1) * ∫ x, (cumAging h x) ^ (τ - 1) ∂(expMeasure α))) :=
  prop_fitness_only_power_law_pmf hxMin hτ hα (measurable_cumAging hh hh_int)
    (fun x _ ↦ cumAging_nonneg hh x)
    (integrable_cumAging_rpow_expMeasure hα (by linarith) hh hh_int hh_one)

/-- Power-law upper-tail asymptotic specialized to Pareto fitness without aging. -/
theorem prop_fitness_only_power_law_tail_fpl {xMin τ α : ℝ} (hxMin : 0 < xMin) (hτ : 2 < τ)
    (hα : 0 < α) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (τ - 1) * ∑' s : ℕ, ctbpFitnessAgingPMF
        (paretoFitnessMeasure xMin τ) (cumAging (Set.indicator (Set.Ici 0) (fun _ ↦ (1 : ℝ))))
        α (k + s))
      atTop (nhds (xMin ^ (τ - 1) * ∫ x, (max x 0) ^ (τ - 1) ∂(expMeasure α))) := by
  rw [funext cumAging_noAging]
  exact prop_fitness_only_power_law_tail hxMin hτ hα (by fun_prop) (fun x _ ↦ le_max_right x 0)
    (integrable_max_zero_rpow_expMeasure hα (by linarith))

/-- Power-law upper-tail asymptotic specialized to Pareto fitness with `cumAging h`. -/
theorem prop_fitness_only_power_law_tail_fplA {xMin τ α : ℝ} (hxMin : 0 < xMin) (hτ : 2 < τ)
    (hα : 0 < α) {h : ℝ → ℝ} (hh : ∀ s, 0 ≤ h s) (hh_int : IntegrableOn h (Set.Ioi 0))
    (hh_one : ∫ s in Set.Ioi 0, h s = 1) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (τ - 1) *
        ∑' s : ℕ, ctbpFitnessAgingPMF (paretoFitnessMeasure xMin τ) (cumAging h) α (k + s))
      atTop (nhds (xMin ^ (τ - 1) * ∫ x, (cumAging h x) ^ (τ - 1) ∂(expMeasure α))) :=
  prop_fitness_only_power_law_tail hxMin hτ hα (measurable_cumAging hh hh_int)
    (fun x _ ↦ cumAging_nonneg hh x)
    (integrable_cumAging_rpow_expMeasure hα (by linarith) hh hh_int hh_one)

private lemma growthClass_fpl_power_law {meanM α : ℝ} {p : ClassLaw .Fpl}
    (hp : InSyntheticRange meanM p) (hα : 0 < α) :
    HasPowerLawPMF (ctbpFitnessAgingPMF (GrowthClass.fitnessMeasure (m := .Fpl) p)
        (cumAging (GrowthClass.agingFn (m := .Fpl) p)) α) p.τ ∧
      HasPowerLawTail (ctbpFitnessAgingPMF (GrowthClass.fitnessMeasure (m := .Fpl) p)
        (cumAging (GrowthClass.agingFn (m := .Fpl) p)) α) p.τ := by
  rw [inSyntheticRange_Fpl] at hp; rcases hp with ⟨hxMin, _, hτ, _⟩
  have hx0 : 0 < p.xMin := by linarith
  have hfit : GrowthClass.fitnessMeasure (m := .Fpl) p = paretoFitnessMeasure p.xMin p.τ := rfl
  have hage : GrowthClass.agingFn (m := .Fpl) p = Set.indicator (Set.Ici 0) (fun _ ↦ (1 : ℝ)) := rfl
  have hm_pos := integral_max_zero_rpow_expMeasure_pos hα (by linarith : -1 < p.τ - 1)
  rw [hfit, hage, hasPowerLawPMF_iff_tendsto_rpow_mul, hasPowerLawTail_iff_tendsto_rpow_mul]
  exact ⟨⟨_, prop_fitness_only_power_law_limit_pos hx0 hτ hm_pos,
      prop_fitness_only_power_law_fpl hx0 hτ hα⟩,
    ⟨_, mul_pos (Real.rpow_pos_of_pos hx0 _) hm_pos,
      prop_fitness_only_power_law_tail_fpl hx0 hτ hα⟩⟩

/-- Every `GrowthClass.Fpl` law `p` in `InSyntheticRange` has power-law PMF exponent `p.τ`. -/
theorem hasPowerLawPMF_growthClass_fpl {meanM α : ℝ} {p : ClassLaw .Fpl}
    (hp : InSyntheticRange meanM p) (hα : 0 < α) :
    HasPowerLawPMF (ctbpFitnessAgingPMF (GrowthClass.fitnessMeasure (m := .Fpl) p)
      (cumAging (GrowthClass.agingFn (m := .Fpl) p)) α) p.τ :=
  (growthClass_fpl_power_law hp hα).1

/-- Every `GrowthClass.Fpl` law `p` in `InSyntheticRange` has power-law tail exponent `p.τ - 1`. -/
theorem hasPowerLawTail_growthClass_fpl {meanM α : ℝ} {p : ClassLaw .Fpl}
    (hp : InSyntheticRange meanM p) (hα : 0 < α) :
    HasPowerLawTail (ctbpFitnessAgingPMF (GrowthClass.fitnessMeasure (m := .Fpl) p)
      (cumAging (GrowthClass.agingFn (m := .Fpl) p)) α) p.τ :=
  (growthClass_fpl_power_law hp hα).2

private lemma growthClass_fplA_power_law {meanM α : ℝ} {p : ClassLaw .FplA}
    (hp : InSyntheticRange meanM p) (hα : 0 < α) :
    HasPowerLawPMF (ctbpFitnessAgingPMF (GrowthClass.fitnessMeasure (m := .FplA) p)
        (cumAging (GrowthClass.agingFn (m := .FplA) p)) α) p.1.τ ∧
      HasPowerLawTail (ctbpFitnessAgingPMF (GrowthClass.fitnessMeasure (m := .FplA) p)
        (cumAging (GrowthClass.agingFn (m := .FplA) p)) α) p.1.τ := by
  rw [inSyntheticRange_FplA] at hp; rcases hp with ⟨hxMin, _, hτ, _, _, _, hσ⟩
  have hx0 : 0 < p.1.xMin := by linarith
  have hσ_pos : 0 < p.2.σ := by linarith
  have hfit : GrowthClass.fitnessMeasure (m := .FplA) p =
      paretoFitnessMeasure p.1.xMin p.1.τ := rfl
  have hage : GrowthClass.agingFn (m := .FplA) p = logNormalAgingDensity p.2.μ p.2.σ := rfl
  have hnn := logNormalAgingDensity_nonneg p.2.μ p.2.σ
  have hint := integrableOn_logNormalAgingDensity_Ioi p.2.μ hσ_pos
  have hone := integral_logNormalAgingDensity_Ioi_eq_one p.2.μ hσ_pos
  have hm_pos := integral_cumAging_rpow_expMeasure_pos hα (by linarith : 0 ≤ p.1.τ - 1)
    hnn hint hone (exists_pos_cumAging_logNormalAgingDensity p.2.μ hσ_pos)
  rw [hfit, hage, hasPowerLawPMF_iff_tendsto_rpow_mul, hasPowerLawTail_iff_tendsto_rpow_mul]
  exact ⟨⟨_, prop_fitness_only_power_law_limit_pos hx0 hτ hm_pos,
      prop_fitness_only_power_law_fplA hx0 hτ hα hnn hint hone⟩,
    ⟨_, mul_pos (Real.rpow_pos_of_pos hx0 _) hm_pos,
      prop_fitness_only_power_law_tail_fplA hx0 hτ hα hnn hint hone⟩⟩

/-- Every `GrowthClass.FplA` law `p` in `InSyntheticRange` has power-law PMF exponent `p.1.τ`. -/
theorem hasPowerLawPMF_growthClass_fplA {meanM α : ℝ} {p : ClassLaw .FplA}
    (hp : InSyntheticRange meanM p) (hα : 0 < α) :
    HasPowerLawPMF (ctbpFitnessAgingPMF (GrowthClass.fitnessMeasure (m := .FplA) p)
      (cumAging (GrowthClass.agingFn (m := .FplA) p)) α) p.1.τ :=
  (growthClass_fplA_power_law hp hα).1

/-- Every `GrowthClass.FplA` law `p` in `InSyntheticRange` has power-law tail exponent `p.1.τ - 1`.
-/
theorem hasPowerLawTail_growthClass_fplA {meanM α : ℝ} {p : ClassLaw .FplA}
    (hp : InSyntheticRange meanM p) (hα : 0 < α) :
    HasPowerLawTail (ctbpFitnessAgingPMF (GrowthClass.fitnessMeasure (m := .FplA) p)
      (cumAging (GrowthClass.agingFn (m := .FplA) p)) α) p.1.τ :=
  (growthClass_fplA_power_law hp hα).2

private lemma naive_pareto_pmf_and_tail {xMin τ α : ℝ} (hxMin : 0 < xMin) (hτ : 2 < τ)
    (hα : 0 < α) {μγ : Measure ℝ} [IsProbabilityMeasure μγ] (hγ0 : ∀ᵐ y ∂μγ, 0 ≤ y)
    (hγi : Integrable (fun y : ℝ ↦ y ^ (τ - 1)) μγ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ τ * naiveProductPMF μγ (paretoFitnessMeasure xMin τ) α k)
        atTop (nhds ((τ - 1) * xMin ^ (τ - 1) *
          ((∫ y, y ^ (τ - 1) ∂μγ) * ∫ x, x ^ (τ - 1) ∂(expMeasure α)))) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (τ - 1) *
          ∑' s : ℕ, naiveProductPMF μγ (paretoFitnessMeasure xMin τ) α (k + s))
        atTop (nhds (xMin ^ (τ - 1) *
          ((∫ y, y ^ (τ - 1) ∂μγ) * ∫ x, x ^ (τ - 1) ∂(expMeasure α)))) := by
  have _ : IsProbabilityMeasure (paretoFitnessMeasure xMin τ) :=
    isProbabilityMeasure_paretoFitnessMeasure hxMin (by linarith)
  have _ : IsProbabilityMeasure ((μγ.prod (expMeasure α)).map (fun p : ℝ × ℝ ↦ p.1 * p.2)) :=
    isProbabilityMeasure_map_prod_expMeasure hα
  have h1 := mixedPoisson_pareto_pmf_asymptotic hxMin (by linarith)
    (ae_nonneg_map_prod_expMeasure hγ0 α)
    (integrable_rpow_map_prod_expMeasure hγ0 hα (by linarith) hγi)
  have h2 := mixedPoisson_pareto_tail_asymptotic hxMin (by linarith)
    (ae_nonneg_map_prod_expMeasure hγ0 α)
    (integrable_rpow_map_prod_expMeasure hγ0 hα (by linarith) hγi)
  rw [integral_rpow_map_prod_expMeasure hγ0 hα (τ - 1)] at h1 h2
  have heq := naiveProductPMF_eq_mixedPoissonPMF_map hγ0
    (ae_paretoFitnessMeasure_nonneg (τ := τ) hxMin) hα
  exact ⟨h1.congr fun k ↦ by rw [heq k], h2.congr fun k ↦ by simp_rw [heq]⟩

/-- **Power-law PMF asymptotic for `naiveProductPMF`** with `paretoFitnessMeasure xMin τ`. -/
theorem naiveProductPMF_pareto_pmf_asymptotic {xMin τ α : ℝ} (hxMin : 0 < xMin) (hτ : 2 < τ)
    (hα : 0 < α) {μγ : Measure ℝ} [IsProbabilityMeasure μγ] (hγ0 : ∀ᵐ y ∂μγ, 0 ≤ y)
    (hγi : Integrable (fun y : ℝ ↦ y ^ (τ - 1)) μγ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ τ * naiveProductPMF μγ (paretoFitnessMeasure xMin τ) α k)
      atTop (nhds ((τ - 1) * xMin ^ (τ - 1) *
        ((∫ y, y ^ (τ - 1) ∂μγ) * ∫ x, x ^ (τ - 1) ∂(expMeasure α)))) :=
  (naive_pareto_pmf_and_tail hxMin hτ hα hγ0 hγi).1

/-- **Power-law upper-tail asymptotic for `naiveProductPMF`** with `paretoFitnessMeasure xMin τ`. -/
theorem naiveProductPMF_pareto_tail_asymptotic {xMin τ α : ℝ} (hxMin : 0 < xMin) (hτ : 2 < τ)
    (hα : 0 < α) {μγ : Measure ℝ} [IsProbabilityMeasure μγ] (hγ0 : ∀ᵐ y ∂μγ, 0 ≤ y)
    (hγi : Integrable (fun y : ℝ ↦ y ^ (τ - 1)) μγ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (τ - 1) *
        ∑' s : ℕ, naiveProductPMF μγ (paretoFitnessMeasure xMin τ) α (k + s))
      atTop (nhds (xMin ^ (τ - 1) *
        ((∫ y, y ^ (τ - 1) ∂μγ) * ∫ x, x ^ (τ - 1) ∂(expMeasure α)))) :=
  (naive_pareto_pmf_and_tail hxMin hτ hα hγ0 hγi).2

/-- `HasPowerLawPMF` for `naiveProductPMF` whenever `0 < ∫ y ^ (τ - 1) ∂μγ < ∞`. -/
theorem hasPowerLawPMF_naiveProductPMF_pareto {xMin τ α : ℝ} (hxMin : 0 < xMin) (hτ : 2 < τ)
    (hα : 0 < α) {μγ : Measure ℝ} [IsProbabilityMeasure μγ] (hγ0 : ∀ᵐ y ∂μγ, 0 ≤ y)
    (hγi : Integrable (fun y : ℝ ↦ y ^ (τ - 1)) μγ) (hγ_pos : 0 < ∫ y, y ^ (τ - 1) ∂μγ) :
    HasPowerLawPMF (naiveProductPMF μγ (paretoFitnessMeasure xMin τ) α) τ := by
  rw [hasPowerLawPMF_iff_tendsto_rpow_mul]; have hr : 0 < τ - 1 := by linarith
  have hexp_pos : 0 < ∫ x, x ^ (τ - 1) ∂(expMeasure α) := by
    rw [TauCeti.Probability.integral_rpow_expMeasure hα (by linarith)]
    exact div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.rpow_pos_of_pos hα _)
  exact ⟨_, by positivity, naiveProductPMF_pareto_pmf_asymptotic hxMin hτ hα hγ0 hγi⟩

/-- `HasPowerLawTail` for `naiveProductPMF` whenever `0 < ∫ y ^ (τ - 1) ∂μγ < ∞`. -/
theorem hasPowerLawTail_naiveProductPMF_pareto {xMin τ α : ℝ} (hxMin : 0 < xMin) (hτ : 2 < τ)
    (hα : 0 < α) {μγ : Measure ℝ} [IsProbabilityMeasure μγ] (hγ0 : ∀ᵐ y ∂μγ, 0 ≤ y)
    (hγi : Integrable (fun y : ℝ ↦ y ^ (τ - 1)) μγ) (hγ_pos : 0 < ∫ y, y ^ (τ - 1) ∂μγ) :
    HasPowerLawTail (naiveProductPMF μγ (paretoFitnessMeasure xMin τ) α) τ := by
  rw [hasPowerLawTail_iff_tendsto_rpow_mul]
  have hexp_pos : 0 < ∫ x, x ^ (τ - 1) ∂(expMeasure α) := by
    rw [TauCeti.Probability.integral_rpow_expMeasure hα (by linarith)]
    exact div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.rpow_pos_of_pos hα _)
  exact ⟨_, by positivity, naiveProductPMF_pareto_tail_asymptotic hxMin hτ hα hγ0 hγi⟩

/-- Log-normal aging specialization of `hasPowerLawPMF_naiveProductPMF_pareto`. -/
theorem hasPowerLawPMF_naiveProductPMF_logNormal {xMin τ α : ℝ} (hxMin : 0 < xMin) (hτ : 2 < τ)
    (hα : 0 < α) (μ : ℝ) (v : ℝ≥0) :
    HasPowerLawPMF (naiveProductPMF (TauCeti.Probability.logNormalMeasure μ v)
      (paretoFitnessMeasure xMin τ) α) τ := by
  refine hasPowerLawPMF_naiveProductPMF_pareto hxMin hτ hα
    ((TauCeti.Probability.ae_pos_logNormalMeasure μ v).mono fun _ h ↦ h.le)
    (TauCeti.Probability.integrable_rpow_logNormalMeasure μ v (τ - 1)) ?_
  rw [TauCeti.Probability.integral_rpow_logNormalMeasure μ v (τ - 1)]; exact Real.exp_pos _

/-- Log-normal aging specialization of `hasPowerLawTail_naiveProductPMF_pareto`. -/
theorem hasPowerLawTail_naiveProductPMF_logNormal {xMin τ α : ℝ} (hxMin : 0 < xMin) (hτ : 2 < τ)
    (hα : 0 < α) (μ : ℝ) (v : ℝ≥0) :
    HasPowerLawTail (naiveProductPMF (TauCeti.Probability.logNormalMeasure μ v)
      (paretoFitnessMeasure xMin τ) α) τ := by
  refine hasPowerLawTail_naiveProductPMF_pareto hxMin hτ hα
    ((TauCeti.Probability.ae_pos_logNormalMeasure μ v).mono fun _ h ↦ h.le)
    (TauCeti.Probability.integrable_rpow_logNormalMeasure μ v (τ - 1)) ?_
  rw [TauCeti.Probability.integral_rpow_logNormalMeasure μ v (τ - 1)]; exact Real.exp_pos _

/-! ## Section 4: Exponential Fitness Rapid-Decay Theorems and Specializations -/

/-- Polynomial moment summability `∑' k, k ^ m * p_k < ∞` for `expMeasure lam` mixed with `ν`. -/
theorem summable_pow_mul_mixedPoisson_exp {lam : ℝ} (hlam : 0 < lam)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν0 : ∀ᵐ w ∂ν, 0 ≤ w)
    (hνi : ∀ n : ℕ, Integrable (fun w : ℝ ↦ w ^ n) ν) (m : ℕ) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ m *
      mixedPoissonPMF ((expMeasure lam).prod ν) (fun q : ℝ × ℝ ↦ q.1 * q.2) k) := by
  have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hprod0 : ∀ᵐ q : ℝ × ℝ ∂((expMeasure lam).prod ν), 0 ≤ q.1 * q.2 :=
    (Measure.quasiMeasurePreserving_fst.ae
      ((TauCeti.Probability.ae_pos_expMeasure lam).mono fun _ h ↦ h.le)).mp
      ((Measure.quasiMeasurePreserving_snd.ae hν0).mono fun _ hw hη ↦ mul_nonneg hη hw)
  refine summable_pow_mul_mixedPoissonPMF (measurable_fst.mul measurable_snd) hprod0 m fun j _ ↦ ?_
  exact ((TauCeti.Probability.integrable_pow_expMeasure hlam j).mul_prod (hνi j)).congr
    (ae_of_all _ fun q ↦ (mul_pow q.1 q.2 j).symm)

private lemma hasRapidDecay_of_summable_pow {p : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hs : ∀ m : ℕ, Summable fun k : ℕ ↦ (k : ℝ) ^ m * p k) :
    HasRapidDecayPMF p ∧ HasRapidDecayTail p := by
  refine ⟨(hasRapidDecayPMF_iff p).2 fun β ↦ ?_, (hasRapidDecayTail_iff p).2 fun β ↦ ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hs (Nat.ceil β)).tendsto_atTop_zero
      (Eventually.of_forall fun k ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) β) (hp0 k))
      ((eventually_atTop.2 ⟨1, fun k hk ↦ mul_le_mul_of_nonneg_right ?_ (hp0 k)⟩))
    simpa only [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk : (1 : ℝ) ≤ k) (Nat.le_ceil β)
  · let m := Nat.ceil β
    have hs0 : Summable p := by simpa only [pow_zero, one_mul] using hs 0
    have htail_nat : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ m * ∑' s : ℕ, p (k + s)) atTop (nhds 0) := by
      have hlim : Tendsto (fun k : ℕ ↦ ∑' s : ℕ, ((k + s : ℕ) : ℝ) ^ m * p (k + s))
          atTop (nhds 0) :=
        (tendsto_sum_nat_add fun n : ℕ ↦ (n : ℝ) ^ m * p n).congr fun k ↦
          tsum_congr fun s ↦ by rw [add_comm]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun k ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg k) m)
          (tsum_nonneg fun s ↦ hp0 (k + s))) (Eventually.of_forall fun k ↦ ?_)
      rw [← tsum_mul_left]
      exact Summable.tsum_le_tsum (fun s ↦ mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast Nat.le_add_right k s) m)
        (hp0 (k + s)))
        ((((summable_nat_add_iff k).2 hs0).congr (fun s ↦ by rw [add_comm])).mul_left _)
        (((summable_nat_add_iff k).2 (hs m)).congr fun s ↦ by rw [add_comm])
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail_nat
      (Eventually.of_forall fun k ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) β)
        (tsum_nonneg fun s ↦ hp0 (k + s)))
      ((eventually_atTop.2 ⟨1, fun k hk ↦ mul_le_mul_of_nonneg_right ?_
        (tsum_nonneg fun s ↦ hp0 (k + s))⟩))
    simpa only [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk : (1 : ℝ) ≤ k) (Nat.le_ceil β)

private lemma mixedPoisson_exp_rapid_decay_both {lam : ℝ} (hlam : 0 < lam)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν0 : ∀ᵐ w ∂ν, 0 ≤ w)
    (hνi : ∀ n : ℕ, Integrable (fun w : ℝ ↦ w ^ n) ν) :
    HasRapidDecayPMF (mixedPoissonPMF ((expMeasure lam).prod ν) (fun q : ℝ × ℝ ↦ q.1 * q.2)) ∧
      HasRapidDecayTail (mixedPoissonPMF ((expMeasure lam).prod ν) (fun q : ℝ × ℝ ↦ q.1 * q.2)) :=
  hasRapidDecay_of_summable_pow
    (mixedPoissonPMF_nonneg ((Measure.quasiMeasurePreserving_fst.ae
      ((TauCeti.Probability.ae_pos_expMeasure lam).mono fun _ h ↦ h.le)).mp
      ((Measure.quasiMeasurePreserving_snd.ae hν0).mono fun _ hw hη ↦ mul_nonneg hη hw)))
    (summable_pow_mul_mixedPoisson_exp hlam hν0 hνi)

/-- **General exponential mixed-Poisson rapid PMF decay** (`HasRapidDecayPMF`). -/
theorem mixedPoisson_exp_rapid_decay_pmf {lam : ℝ} (hlam : 0 < lam)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν0 : ∀ᵐ w ∂ν, 0 ≤ w)
    (hνi : ∀ n : ℕ, Integrable (fun w : ℝ ↦ w ^ n) ν) :
    HasRapidDecayPMF (mixedPoissonPMF ((expMeasure lam).prod ν) (fun q : ℝ × ℝ ↦ q.1 * q.2)) :=
  (mixedPoisson_exp_rapid_decay_both hlam hν0 hνi).1

/-- **General exponential mixed-Poisson rapid upper-tail decay** (`HasRapidDecayTail`). -/
theorem mixedPoisson_exp_rapid_decay_tail {lam : ℝ} (hlam : 0 < lam)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν0 : ∀ᵐ w ∂ν, 0 ≤ w)
    (hνi : ∀ n : ℕ, Integrable (fun w : ℝ ↦ w ^ n) ν) :
    HasRapidDecayTail (mixedPoissonPMF ((expMeasure lam).prod ν) (fun q : ℝ × ℝ ↦ q.1 * q.2)) :=
  (mixedPoisson_exp_rapid_decay_both hlam hν0 hνi).2

/-- Summability of `k ^ m * ctbpFitnessAgingPMF (expMeasure lam) Y α k` for every `m : ℕ`. -/
theorem summable_pow_mul_ctbpFitnessAgingPMF_exp {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    {Y : ℝ → ℝ} (hYm : Measurable Y) (hY0 : ∀ x, 0 < x → 0 ≤ Y x)
    (hYi : ∀ j : ℕ, Integrable (fun x ↦ (Y x) ^ j) (expMeasure α)) (m : ℕ) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ m * ctbpFitnessAgingPMF (expMeasure lam) Y α k) := by
  have _ : IsProbabilityMeasure ((expMeasure α).map Y) := isProbabilityMeasure_map_expMeasure hYm hα
  have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  exact (summable_pow_mul_mixedPoisson_exp hlam (ae_nonneg_map_expMeasure hYm hY0 α)
    (fun n ↦ integrable_pow_map_expMeasure hYm n (hYi n)) m).congr fun k ↦ by
      rw [ctbpFitnessAgingPMF_eq_mixedPoissonPMF_map
        ((TauCeti.Probability.ae_pos_expMeasure lam).mono fun _ h ↦ h.le) hYm hY0 hα k]

private lemma hasRapidDecay_ctbpFitnessAgingPMF_exp_both {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    {Y : ℝ → ℝ} (hYm : Measurable Y) (hY0 : ∀ x, 0 < x → 0 ≤ Y x)
    (hYi : ∀ j : ℕ, Integrable (fun x ↦ (Y x) ^ j) (expMeasure α)) :
    HasRapidDecayPMF (ctbpFitnessAgingPMF (expMeasure lam) Y α) ∧
      HasRapidDecayTail (ctbpFitnessAgingPMF (expMeasure lam) Y α) := by
  refine hasRapidDecay_of_summable_pow (fun k ↦ ?_)
    (summable_pow_mul_ctbpFitnessAgingPMF_exp hlam hα hYm hY0 hYi)
  rw [ctbpFitnessAgingPMF_def]
  exact mixedPoissonPMF_nonneg ((Measure.quasiMeasurePreserving_fst.ae
    ((TauCeti.Probability.ae_pos_expMeasure lam).mono fun _ h ↦ h.le)).mp
    ((Measure.quasiMeasurePreserving_snd.ae
      ((TauCeti.Probability.ae_pos_expMeasure α).mono fun y hy ↦ hY0 y hy)).mono
      fun _ hy hη ↦ mul_nonneg hη hy)) k

/-- Natural-exponent faster-than-power-law PMF decay `k ^ m * p_k → 0` for exponential fitness. -/
theorem prop_fitness_only_exponential_pmf {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    {Y : ℝ → ℝ} (hYm : Measurable Y) (hY0 : ∀ x, 0 < x → 0 ≤ Y x)
    (hYi : ∀ j : ℕ, Integrable (fun x ↦ (Y x) ^ j) (expMeasure α)) (m : ℕ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ m * ctbpFitnessAgingPMF (expMeasure lam) Y α k)
      atTop (nhds 0) :=
  (summable_pow_mul_ctbpFitnessAgingPMF_exp hlam hα hYm hY0 hYi m).tendsto_atTop_zero

/-- Real-exponent faster-than-power-law PMF decay `k ^ q * p_k → 0` for exponential fitness. -/
theorem prop_fitness_only_exponential_pmf_rpow {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    {Y : ℝ → ℝ} (hYm : Measurable Y) (hY0 : ∀ x, 0 < x → 0 ≤ Y x)
    (hYi : ∀ j : ℕ, Integrable (fun x ↦ (Y x) ^ j) (expMeasure α)) (q : ℝ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ q * ctbpFitnessAgingPMF (expMeasure lam) Y α k)
      atTop (nhds 0) :=
  (hasRapidDecayPMF_iff _).1 (hasRapidDecay_ctbpFitnessAgingPMF_exp_both hlam hα hYm hY0 hYi).1 q

/-- Natural-exponent faster-than-power-law upper-tail decay `k ^ m * ∑' s, p (k + s) → 0`. -/
theorem prop_fitness_only_exponential_tail {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    {Y : ℝ → ℝ} (hYm : Measurable Y) (hY0 : ∀ x, 0 < x → 0 ≤ Y x)
    (hYi : ∀ j : ℕ, Integrable (fun x ↦ (Y x) ^ j) (expMeasure α)) (m : ℕ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ m * ∑' s : ℕ, ctbpFitnessAgingPMF (expMeasure lam) Y α (k + s))
      atTop (nhds 0) := by
  simpa only [Real.rpow_natCast] using
    (hasRapidDecayTail_iff _).1 (hasRapidDecay_ctbpFitnessAgingPMF_exp_both hlam hα hYm hY0 hYi).2 m

/-- Rapid PMF decay specialized to exponential fitness without aging. -/
theorem prop_fitness_only_exponential_fexp {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) (m : ℕ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ m * ctbpFitnessAgingPMF (expMeasure lam)
        (cumAging (Set.indicator (Set.Ici 0) (fun _ ↦ (1 : ℝ)))) α k) atTop (nhds 0) := by
  rw [funext cumAging_noAging]
  exact prop_fitness_only_exponential_pmf hlam hα (by fun_prop) (fun x _ ↦ le_max_right x 0)
    (integrable_max_zero_pow_expMeasure hα) m

/-- Rapid PMF decay specialized to exponential fitness with cumulative aging `cumAging h`. -/
theorem prop_fitness_only_exponential_fexpA {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    {h : ℝ → ℝ} (hh : ∀ s, 0 ≤ h s) (hh_int : IntegrableOn h (Set.Ioi 0))
    (hh_one : ∫ s in Set.Ioi 0, h s = 1) (m : ℕ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ m * ctbpFitnessAgingPMF (expMeasure lam) (cumAging h) α k)
      atTop (nhds 0) :=
  prop_fitness_only_exponential_pmf hlam hα (measurable_cumAging hh hh_int)
    (fun x _ ↦ cumAging_nonneg hh x)
    (fun j ↦ integrable_cumAging_pow_expMeasure hα j hh hh_int hh_one) m

/-- Rapid upper-tail decay specialized to exponential fitness without aging. -/
theorem prop_fitness_only_exponential_tail_fexp {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    (m : ℕ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ m * ∑' s : ℕ, ctbpFitnessAgingPMF (expMeasure lam)
        (cumAging (Set.indicator (Set.Ici 0) (fun _ ↦ (1 : ℝ)))) α (k + s)) atTop (nhds 0) := by
  rw [funext cumAging_noAging]
  exact prop_fitness_only_exponential_tail hlam hα (by fun_prop) (fun x _ ↦ le_max_right x 0)
    (integrable_max_zero_pow_expMeasure hα) m

/-- Rapid upper-tail decay specialized to exponential fitness with cumulative aging `cumAging h`.
-/
theorem prop_fitness_only_exponential_tail_fexpA {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    {h : ℝ → ℝ} (hh : ∀ s, 0 ≤ h s) (hh_int : IntegrableOn h (Set.Ioi 0))
    (hh_one : ∫ s in Set.Ioi 0, h s = 1) (m : ℕ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ m *
        ∑' s : ℕ, ctbpFitnessAgingPMF (expMeasure lam) (cumAging h) α (k + s)) atTop (nhds 0) :=
  prop_fitness_only_exponential_tail hlam hα (measurable_cumAging hh hh_int)
    (fun x _ ↦ cumAging_nonneg hh x)
    (fun j ↦ integrable_cumAging_pow_expMeasure hα j hh hh_int hh_one) m

private lemma growthClass_fexp_rapid_decay {meanM α : ℝ} {p : ClassLaw .Fexp}
    (hp : InSyntheticRange meanM p) (hα : 0 < α) :
    HasRapidDecayPMF (ctbpFitnessAgingPMF (GrowthClass.fitnessMeasure (m := .Fexp) p)
        (cumAging (GrowthClass.agingFn (m := .Fexp) p)) α) ∧
      HasRapidDecayTail (ctbpFitnessAgingPMF (GrowthClass.fitnessMeasure (m := .Fexp) p)
        (cumAging (GrowthClass.agingFn (m := .Fexp) p)) α) := by
  rw [inSyntheticRange_Fexp] at hp; have hlam : 0 < p.lam := by linarith
  have hfit : GrowthClass.fitnessMeasure (m := .Fexp) p = expMeasure p.lam := rfl
  have hage : GrowthClass.agingFn (m := .Fexp) p =
      Set.indicator (Set.Ici 0) (fun _ ↦ (1 : ℝ)) := rfl
  rw [hfit, hage, funext cumAging_noAging]
  exact hasRapidDecay_ctbpFitnessAgingPMF_exp_both hlam hα (by fun_prop)
    (fun x _ ↦ le_max_right x 0) (integrable_max_zero_pow_expMeasure hα)

/-- Every `GrowthClass.Fexp` law in `InSyntheticRange` satisfies `HasRapidDecayPMF`. -/
theorem hasRapidDecayPMF_growthClass_fexp {meanM α : ℝ} {p : ClassLaw .Fexp}
    (hp : InSyntheticRange meanM p) (hα : 0 < α) :
    HasRapidDecayPMF (ctbpFitnessAgingPMF (GrowthClass.fitnessMeasure (m := .Fexp) p)
      (cumAging (GrowthClass.agingFn (m := .Fexp) p)) α) :=
  (growthClass_fexp_rapid_decay hp hα).1

/-- Every `GrowthClass.Fexp` law in `InSyntheticRange` satisfies `HasRapidDecayTail`. -/
theorem hasRapidDecayTail_growthClass_fexp {meanM α : ℝ} {p : ClassLaw .Fexp}
    (hp : InSyntheticRange meanM p) (hα : 0 < α) :
    HasRapidDecayTail (ctbpFitnessAgingPMF (GrowthClass.fitnessMeasure (m := .Fexp) p)
      (cumAging (GrowthClass.agingFn (m := .Fexp) p)) α) :=
  (growthClass_fexp_rapid_decay hp hα).2

private lemma growthClass_fexpA_rapid_decay {meanM α : ℝ} {p : ClassLaw .FexpA}
    (hp : InSyntheticRange meanM p) (hα : 0 < α) :
    HasRapidDecayPMF (ctbpFitnessAgingPMF (GrowthClass.fitnessMeasure (m := .FexpA) p)
        (cumAging (GrowthClass.agingFn (m := .FexpA) p)) α) ∧
      HasRapidDecayTail (ctbpFitnessAgingPMF (GrowthClass.fitnessMeasure (m := .FexpA) p)
        (cumAging (GrowthClass.agingFn (m := .FexpA) p)) α) := by
  rw [inSyntheticRange_FexpA] at hp; rcases hp with ⟨hlam_lo, _, _, _, hσ⟩
  have hlam : 0 < p.1.lam := by linarith
  have hσ_pos : 0 < p.2.σ := by linarith
  have hfit : GrowthClass.fitnessMeasure (m := .FexpA) p = expMeasure p.1.lam := rfl
  have hage : GrowthClass.agingFn (m := .FexpA) p = logNormalAgingDensity p.2.μ p.2.σ := rfl
  rw [hfit, hage]
  exact hasRapidDecay_ctbpFitnessAgingPMF_exp_both hlam hα
    (measurable_cumAging (logNormalAgingDensity_nonneg p.2.μ p.2.σ)
      (integrableOn_logNormalAgingDensity_Ioi p.2.μ hσ_pos))
    (fun x _ ↦ cumAging_nonneg (logNormalAgingDensity_nonneg p.2.μ p.2.σ) x)
    (fun j ↦ integrable_cumAging_pow_expMeasure hα j (logNormalAgingDensity_nonneg p.2.μ p.2.σ)
      (integrableOn_logNormalAgingDensity_Ioi p.2.μ hσ_pos)
      (integral_logNormalAgingDensity_Ioi_eq_one p.2.μ hσ_pos))

/-- Every `GrowthClass.FexpA` law in `InSyntheticRange` satisfies `HasRapidDecayPMF`. -/
theorem hasRapidDecayPMF_growthClass_fexpA {meanM α : ℝ} {p : ClassLaw .FexpA}
    (hp : InSyntheticRange meanM p) (hα : 0 < α) :
    HasRapidDecayPMF (ctbpFitnessAgingPMF (GrowthClass.fitnessMeasure (m := .FexpA) p)
      (cumAging (GrowthClass.agingFn (m := .FexpA) p)) α) :=
  (growthClass_fexpA_rapid_decay hp hα).1

/-- Every `GrowthClass.FexpA` law in `InSyntheticRange` satisfies `HasRapidDecayTail`. -/
theorem hasRapidDecayTail_growthClass_fexpA {meanM α : ℝ} {p : ClassLaw .FexpA}
    (hp : InSyntheticRange meanM p) (hα : 0 < α) :
    HasRapidDecayTail (ctbpFitnessAgingPMF (GrowthClass.fitnessMeasure (m := .FexpA) p)
      (cumAging (GrowthClass.agingFn (m := .FexpA) p)) α) :=
  (growthClass_fexpA_rapid_decay hp hα).2

private lemma naive_exp_rapid_decay_both {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    {μγ : Measure ℝ} [IsProbabilityMeasure μγ] (hγ0 : ∀ᵐ y ∂μγ, 0 ≤ y)
    (hγi : ∀ n : ℕ, Integrable (fun y : ℝ ↦ y ^ n) μγ) :
    HasRapidDecayPMF (naiveProductPMF μγ (expMeasure lam) α) ∧
      HasRapidDecayTail (naiveProductPMF μγ (expMeasure lam) α) := by
  have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have _ : IsProbabilityMeasure ((μγ.prod (expMeasure α)).map (fun p : ℝ × ℝ ↦ p.1 * p.2)) :=
    isProbabilityMeasure_map_prod_expMeasure hα
  have hfun : naiveProductPMF μγ (expMeasure lam) α = mixedPoissonPMF
      ((expMeasure lam).prod ((μγ.prod (expMeasure α)).map (fun p : ℝ × ℝ ↦ p.1 * p.2)))
      (fun q : ℝ × ℝ ↦ q.1 * q.2) :=
    funext fun k ↦ naiveProductPMF_eq_mixedPoissonPMF_map hγ0
      ((TauCeti.Probability.ae_pos_expMeasure lam).mono fun _ h ↦ h.le) hα k
  rw [hfun]
  exact mixedPoisson_exp_rapid_decay_both hlam (ae_nonneg_map_prod_expMeasure hγ0 α)
    (fun n ↦ integrable_pow_map_prod_expMeasure hα n (hγi n))

/-- **Rapid PMF decay for `naiveProductPMF`** with `expMeasure lam` and finite moments of `μγ`. -/
theorem hasRapidDecayPMF_naiveProductPMF_exp {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    {μγ : Measure ℝ} [IsProbabilityMeasure μγ] (hγ0 : ∀ᵐ y ∂μγ, 0 ≤ y)
    (hγi : ∀ n : ℕ, Integrable (fun y : ℝ ↦ y ^ n) μγ) :
    HasRapidDecayPMF (naiveProductPMF μγ (expMeasure lam) α) :=
  (naive_exp_rapid_decay_both hlam hα hγ0 hγi).1

/-- **Rapid upper-tail decay for `naiveProductPMF`** with `expMeasure lam`. -/
theorem hasRapidDecayTail_naiveProductPMF_exp {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    {μγ : Measure ℝ} [IsProbabilityMeasure μγ] (hγ0 : ∀ᵐ y ∂μγ, 0 ≤ y)
    (hγi : ∀ n : ℕ, Integrable (fun y : ℝ ↦ y ^ n) μγ) :
    HasRapidDecayTail (naiveProductPMF μγ (expMeasure lam) α) :=
  (naive_exp_rapid_decay_both hlam hα hγ0 hγi).2

/-- Log-normal aging specialization of `hasRapidDecayPMF_naiveProductPMF_exp`. -/
theorem hasRapidDecayPMF_naiveProductPMF_logNormal {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    (μ : ℝ) (v : ℝ≥0) :
    HasRapidDecayPMF
      (naiveProductPMF (TauCeti.Probability.logNormalMeasure μ v) (expMeasure lam) α) :=
  hasRapidDecayPMF_naiveProductPMF_exp hlam hα
    ((TauCeti.Probability.ae_pos_logNormalMeasure μ v).mono fun _ h ↦ h.le)
    (TauCeti.Probability.integrable_pow_logNormalMeasure μ v)

/-- Log-normal aging specialization of `hasRapidDecayTail_naiveProductPMF_exp`. -/
theorem hasRapidDecayTail_naiveProductPMF_logNormal {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    (μ : ℝ) (v : ℝ≥0) :
    HasRapidDecayTail
      (naiveProductPMF (TauCeti.Probability.logNormalMeasure μ v) (expMeasure lam) α) :=
  hasRapidDecayTail_naiveProductPMF_exp hlam hα
    ((TauCeti.Probability.ae_pos_logNormalMeasure μ v).mono fun _ h ↦ h.le)
    (TauCeti.Probability.integrable_pow_logNormalMeasure μ v)

end Papers.arxiv_2404_00793
