module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Verleijsdonk, Collin Drent, Stella
   Kapodistria, Willem van Jaarsveld, "Maintenance Optimization for Asset Networks with Unknown
   Degradation Parameters", arXiv:2410.18246, https://arxiv.org/abs/2410.18246. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.NaturalExpFamily
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Poisson.Basic

import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Poisson
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Measurability

/-!
# Conjugate Bayesian Updating for Compound Poisson Degradation Processes

This module formalizes the exponential-family shock representation, elapsed-time Gamma–Poisson
arrival likelihood updating, factorized joint Bayesian posterior updating, sequential multi-epoch
additivity, sufficient-statistic state collapse, and open-loop posterior point estimation for
compound Poisson asset degradation processes in `arXiv:2410.18246` (2026-04-20 revision).

## Main declarations

* `Papers.arxiv_2410_18246.geomLogPartition_geomNatParam_eq_log_one_div`,
  `Papers.arxiv_2410_18246.geometric_pmf_eq_exp_log_sub_log_one_div`,
  `Papers.arxiv_2410_18246.geometricMeasure_real_singleton_eq_exp_log`,
  `Papers.arxiv_2410_18246.natExpFamilyMeasure_map_natCast_eq_map_geometricMeasure`:
  representation of the geometric shock distribution on `ℕ` and its `Nat.cast` pushforward on `ℝ`
  as a linear natural exponential family with natural parameter `Real.log (1 - p)` and
  log-partition `Real.log (1 / p)`.
* `Papers.arxiv_2410_18246.poissonArrivalLikelihood`,
  `Papers.arxiv_2410_18246.alphaUpdate`, `Papers.arxiv_2410_18246.betaUpdate`,
  `Papers.arxiv_2410_18246.expFamilyAUpdate`, `Papers.arxiv_2410_18246.expFamilyBUpdate`,
  `Papers.arxiv_2410_18246.weighted_gammaMeasure_poissonArrivalLikelihood`,
  `Papers.arxiv_2410_18246.integral_id_weighted_gammaMeasure_poissonArrivalLikelihood`:
  elapsed-time Poisson arrival likelihood, hyperparameter update maps, and Gamma–Poisson conjugate
  posterior law and posterior mean.
* `Papers.arxiv_2410_18246.expFamilyPriorMeasure`,
  `Papers.arxiv_2410_18246.compoundPoissonObsLikelihood`,
  `Papers.arxiv_2410_18246.weighted_prod`,
  `Papers.arxiv_2410_18246.jointPosterior_compoundPoissonObsLikelihood`,
  `Papers.arxiv_2410_18246.jointPosterior_compoundPoissonObsLikelihood_id`,
  `Papers.arxiv_2410_18246.jointPosterior_compoundPoissonObsLikelihood_twoEpochs`,
  `Papers.arxiv_2410_18246.jointPosterior_compoundPoissonObsLikelihood_append`,
  `Papers.arxiv_2410_18246.jointPosterior_compoundPoissonObsLikelihood_eq_of_sum_eq`: general
  product-measure likelihood factorization, factorized joint Gamma–exponential-family posterior
  updating, multi-epoch sequential updating, and sufficient-statistic collapse.
* `Papers.arxiv_2410_18246.weighted_prod_gammaMeasure_betaMeasure_geometric`,
  `Papers.arxiv_2410_18246.integral_weighted_prod_gammaMeasure_betaMeasure_geometric`,
  `Papers.arxiv_2410_18246.paperBayesPointEstimate`,
  `Papers.arxiv_2410_18246.geomBayesPosteriorMean`,
  `Papers.arxiv_2410_18246.paperBayesPointEstimate_eq_geomBayesPosteriorMean_iff`,
  `Papers.arxiv_2410_18246.betaGeometric_posterior_swap_counterexample`: exact joint Gamma–Beta
  posterior for geometric shocks, open-loop point estimates, coincidence criterion, and
  standing-assumption counterexample to the swapped Beta hyperparameter update.

## Source correspondence

* Section 3.1, Example 1 (`3_model_formulation.tex`, lines 13–19):
  `geomLogPartition_geomNatParam_eq_log_one_div`, `geometric_pmf_eq_exp_log_sub_log_one_div`,
  `natExpFamilyDensity_geomNatParam_eq_exp_log`, `geometricMeasure_real_singleton_eq_exp_log`,
  `natExpFamilyMeasure_map_natCast_eq_map_geometricMeasure`.
* Section 3.1, state-space collapse via linear sufficient statistics
  (`3_model_formulation.tex`, lines 27–28 and 116):
  `compoundPoissonObsLikelihood_eq_prod_mul_exp`,
  `weighted_compoundPoissonObsLikelihood_eq_of_sum_eq`,
  `jointPosterior_compoundPoissonObsLikelihood_eq_of_sum_eq`.
* Section 3.4, Proposition 1 and sequential
  hyperparameter updates (`\label{eq:alpha_update}`, `\label{eq:b_update}` in
  `3_model_formulation.tex`, lines 78–115):
  `poissonArrivalLikelihood`, `alphaUpdate`, `betaUpdate`, `expFamilyAUpdate`, `expFamilyBUpdate`,
  `weighted_gammaMeasure_poissonArrivalLikelihood`,
  `weighted_gammaMeasure_poissonArrivalLikelihood_eq_update`,
  `weighted_gammaMeasure_poissonArrivalLikelihood_zero`,
  `integral_id_weighted_gammaMeasure_poissonArrivalLikelihood`, `expFamilyPriorMeasure`,
  `weighted_expFamilyPriorMeasure`, `compoundPoissonObsLikelihood`, `weighted_prod`,
  `jointPosterior_compoundPoissonObsLikelihood`, `jointPosterior_compoundPoissonObsLikelihood_id`,
  `jointPosterior_compoundPoissonObsLikelihood_twoEpochs`,
  `jointPosterior_compoundPoissonObsLikelihood_append`.
* Section 4.3.2, open-loop Bayes point estimates (`\label{eq:bayes_estimates}` in
  `4_heuristics.tex`, lines 64–69):
  `weighted_prod_gammaMeasure_betaMeasure_geometric`,
  `integral_weighted_prod_gammaMeasure_betaMeasure_geometric`, `paperBayesPointEstimate`,
  `paperBayesPointEstimate_eq_updates`, `geomBayesPosteriorMean`,
  `integral_weighted_prod_eq_geomBayesPosteriorMean`,
  `paperBayesPointEstimate_eq_geomBayesPosteriorMean_iff`.

## Formalization Notes

* Statement discrepancy in Eqs. `\ref{eq:a_update}`–`\ref{eq:b_update}`
  (`3_model_formulation.tex`, lines 108–115) combined with Eq. `\ref{eq:bayes_estimates}`
  (`4_heuristics.tex`, line 66): for the Diaconis–Ylvisaker conjugate prior
  `H(a, b) exp(a ϕ - b A(ϕ))` on the natural parameter `ϕ`, observing `k` shocks with total damage
  `z = ∑ i, y_i` updates `(a, b)` to `(a + z, b + k)`
  (`jointPosterior_compoundPoissonObsLikelihood_id`).
  However, for Example 1's geometric shock distribution `(1 - p) ^ y * p` on `ℕ`, a `Beta(a, b)`
  prior directly on the success probability `p ∈ (0, 1)` updates to `Beta(a + k, b + z)` with
  posterior mean `(a + k) / (a + k + b + z)` (`geomBayesPosteriorMean`), whereas pushing forward the
  natural-parameter prior on `ϕ = ln(1 - p) ∈ (-∞, 0)` along `p = 1 - exp ϕ` introduces the Jacobian
  factor `exp ϕ = 1 - p` and yields `Beta(b + k + 1, a + z)` with mean
  `(b + k + 1) / (a + z + b + k + 1)`. Writing `Beta(a + z, b + k)` with mean
  `(a + z) / (a + z + b + k)` (`paperBayesPointEstimate`) swaps the roles of the shock count `k` and
  accumulated damage `z`, coinciding with the Beta–geometric posterior mean if and only if `z = k`
  (`paperBayesPointEstimate_eq_geomBayesPosteriorMean_iff`). This is witnessed under all standing
  positivity assumptions (`a = 1 > 0`, `b = 1 > 0`, `k = 1`, `z = 2`) by
  `betaGeometric_posterior_swap_counterexample`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2410_18246

/-! ### Geometric Shock Distribution as a Linear Natural Exponential Family -/

section GeometricNaturalExpFamily

/-- For `p ∈ (0, 1)`, the geometric log-partition function at `geomNatParam p = Real.log (1 - p)`
equals `Real.log (1 / p)`. -/
theorem geomLogPartition_geomNatParam_eq_log_one_div {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    geomLogPartition (geomNatParam p) = Real.log (1 / p) := by
  apply Real.exp_injective
  rw [geomLogPartition_geomNatParam hp1, Real.exp_neg, Real.exp_log hp0,
    Real.exp_log (one_div_pos.2 hp0), one_div]

/-- Exponential-family algebraic form of the geometric probability mass `(1 - p) ^ x * p` for
`0 < p < 1` and `x : ℕ`. -/
theorem geometric_pmf_eq_exp_log_sub_log_one_div {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : ℕ) :
    (1 - p) ^ x * p = Real.exp (Real.log (1 - p) * (x : ℝ) - Real.log (1 / p)) := by
  have h1mp : 0 < 1 - p := sub_pos.2 hp1
  rw [one_div, Real.log_inv, sub_neg_eq_add, Real.exp_add, Real.exp_log hp0,
    ← Real.rpow_def_of_pos h1mp x, Real.rpow_natCast]

/-- Evaluation of `natExpFamilyDensity` for the geometric parameterization (`h ≡ 1`,
`T = Nat.cast`, `A = geomLogPartition`, `ϕ = geomNatParam p`) in explicit `Real.log (1 / p)` form
for `0 < p < 1`. -/
theorem natExpFamilyDensity_geomNatParam_eq_exp_log {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : ℕ) :
    natExpFamilyDensity (fun _ : ℕ ↦ 1) Nat.cast geomLogPartition (geomNatParam p) x =
      Real.exp (Real.log (1 - p) * (x : ℝ) - Real.log (1 / p)) := by
  rw [natExpFamilyDensity_apply, one_mul, geomLogPartition_geomNatParam_eq_log_one_div hp0 hp1,
    geomNatParam_apply]

/-- For `p : unitInterval` with `0 < (p : ℝ) < 1`, the singleton probability mass of
`geometricMeasure p` at `x : ℕ` equals `Real.exp (Real.log (1 - p) * x - Real.log (1 / p))` and
coincides with `natExpFamilyDensity`. -/
theorem geometricMeasure_real_singleton_eq_exp_log (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (x : ℕ) :
    (geometricMeasure p).real {x} =
      Real.exp (Real.log (1 - (p : ℝ)) * (x : ℝ) - Real.log (1 / (p : ℝ))) := by
  rw [geometricMeasure_real_singleton_eq_natExpFamily p hp0 hp1 x,
    natExpFamilyDensity_geomNatParam_eq_exp_log hp0 hp1 x]

/-- Real-line pushforward bridge for the geometric shock distribution: for `p : unitInterval` with
`0 < (p : ℝ) < 1`, the linear natural exponential family measure (`h ≡ 1`, `T = id`) with respect to
`Measure.count.map Nat.cast` on `ℝ` equals `(geometricMeasure p).map Nat.cast`. -/
theorem natExpFamilyMeasure_map_natCast_eq_map_geometricMeasure (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    natExpFamilyMeasure (Measure.count.map (Nat.cast : ℕ → ℝ)) (fun _ : ℝ ↦ 1) id geomLogPartition
        (geomNatParam p) =
      (geometricMeasure p).map (Nat.cast : ℕ → ℝ) := by
  have hf : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  have hg : Measurable (fun x : ℝ ↦ ENNReal.ofReal
      (natExpFamilyDensity (fun _ : ℝ ↦ 1) id geomLogPartition (geomNatParam p) x)) :=
    (measurable_natExpFamilyDensity measurable_const measurable_id geomLogPartition
      (geomNatParam p)).ennreal_ofReal
  rw [natExpFamilyMeasure_def, ← Measure.map_withDensity_comp hf hg,
    ← natExpFamilyMeasure_geomNatParam_eq_geometricMeasure p hp0 hp1, natExpFamilyMeasure_def]
  congr 1
  congr 1
  ext k
  simp

end GeometricNaturalExpFamily

/-! ### Elapsed-Time Gamma–Poisson Arrival Likelihood and Hyperparameter Updates -/

section ElapsedTimeGammaPoisson

/-- Likelihood of observing `k` Poisson shock arrivals over elapsed operational time `t` at arrival
intensity `lam`, given by `(poissonMeasure (lam * t).toNNReal).real {k}`. -/
noncomputable def poissonArrivalLikelihood (t : ℝ) (k : ℕ) (lam : ℝ) : ℝ :=
  (poissonMeasure (lam * t).toNNReal).real {k}

/-- Definitional function equality for `poissonArrivalLikelihood`. -/
theorem poissonArrivalLikelihood_def (t : ℝ) (k : ℕ) :
    poissonArrivalLikelihood t k = fun lam ↦ (poissonMeasure (lam * t).toNNReal).real {k} := by rfl

/-- Pointwise evaluation of `poissonArrivalLikelihood`. -/
@[simp, grind =]
theorem poissonArrivalLikelihood_apply (t : ℝ) (k : ℕ) (lam : ℝ) :
    poissonArrivalLikelihood t k lam = (poissonMeasure (lam * t).toNNReal).real {k} := by rfl

/-- Nonnegativity of `poissonArrivalLikelihood`. -/
theorem poissonArrivalLikelihood_nonneg (t : ℝ) (k : ℕ) (lam : ℝ) :
    0 ≤ poissonArrivalLikelihood t k lam :=
  measureReal_nonneg

/-- Borel measurability of `poissonArrivalLikelihood t k` in the arrival rate `lam`. -/
@[fun_prop]
theorem measurable_poissonArrivalLikelihood (t : ℝ) (k : ℕ) :
    Measurable (poissonArrivalLikelihood t k) := by
  have hm : Measurable (fun lam : ℝ ↦ poissonMeasure (lam * t).toNNReal) :=
    TauCeti.Probability.measurable_poissonMeasure.comp
      ((measurable_id.mul measurable_const).real_toNNReal)
  change Measurable (fun lam : ℝ ↦ (poissonMeasure (lam * t).toNNReal {k}).toReal)
  exact ENNReal.measurable_toReal.comp
    ((Measure.measurable_coe (measurableSet_singleton k)).comp hm)

/-- Closed-form Poisson mass formula for `poissonArrivalLikelihood` when `0 ≤ t` and `0 ≤ lam`. -/
theorem poissonArrivalLikelihood_eq_exp_mul_pow_div_factorial {t lam : ℝ} (ht : 0 ≤ t)
    (hlam : 0 ≤ lam) (k : ℕ) :
    poissonArrivalLikelihood t k lam =
      Real.exp (-(lam * t)) * (lam * t) ^ k / k.factorial := by
  rw [poissonArrivalLikelihood_apply, poissonMeasure_real_singleton,
    Real.coe_toNNReal (lam * t) (mul_nonneg hlam ht)]

/-- Strict positivity of `poissonArrivalLikelihood` for `0 < t` and `0 < lam`. -/
theorem poissonArrivalLikelihood_pos {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam) (k : ℕ) :
    0 < poissonArrivalLikelihood t k lam := by
  rw [poissonArrivalLikelihood_eq_exp_mul_pow_div_factorial ht.le hlam.le]
  positivity

/-- At elapsed time `t = 0`, observing `k = 0` arrivals has likelihood `1` for every `lam`. -/
theorem poissonArrivalLikelihood_zero_zero (lam : ℝ) :
    poissonArrivalLikelihood 0 0 lam = 1 := by
  simp [poissonArrivalLikelihood_apply]

/-- At elapsed time `t = 0`, observing `k + 1` arrivals has likelihood `0` for every `lam`. -/
theorem poissonArrivalLikelihood_zero_succ (k : ℕ) (lam : ℝ) :
    poissonArrivalLikelihood 0 (k + 1) lam = 0 := by
  simp [poissonArrivalLikelihood_apply]

/-- Posterior Gamma shape hyperparameter update `α + k` after observing `k` shock arrivals. -/
def alphaUpdate (α : ℝ) (k : ℕ) : ℝ := α + k

/-- Definitional function equality for `alphaUpdate`. -/
theorem alphaUpdate_def (α : ℝ) : alphaUpdate α = fun k : ℕ ↦ α + k := by rfl

/-- Pointwise evaluation of `alphaUpdate`. -/
@[simp, grind =]
theorem alphaUpdate_apply (α : ℝ) (k : ℕ) : alphaUpdate α k = α + k := by rfl

/-- `alphaUpdate` preserves strict positivity of `α > 0`. -/
theorem alphaUpdate_pos {α : ℝ} (hα : 0 < α) (k : ℕ) : 0 < alphaUpdate α k :=
  add_pos_of_pos_of_nonneg hα (Nat.cast_nonneg k)

/-- Zero-arrival identity for `alphaUpdate`. -/
theorem alphaUpdate_zero (α : ℝ) : alphaUpdate α 0 = α := by simp

/-- Sequential additivity of `alphaUpdate` across two observation epochs. -/
theorem alphaUpdate_alphaUpdate (α : ℝ) (k₁ k₂ : ℕ) :
    alphaUpdate (alphaUpdate α k₁) k₂ = alphaUpdate α (k₁ + k₂) := by simp [add_assoc]

/-- Posterior Gamma rate hyperparameter update `β + t` after elapsed operational time `t`. -/
def betaUpdate (β t : ℝ) : ℝ := β + t

/-- Definitional function equality for `betaUpdate`. -/
theorem betaUpdate_def (β : ℝ) : betaUpdate β = fun t : ℝ ↦ β + t := by rfl

/-- Pointwise evaluation of `betaUpdate`. -/
@[simp, grind =]
theorem betaUpdate_apply (β t : ℝ) : betaUpdate β t = β + t := by rfl

/-- `betaUpdate` preserves strict positivity when `0 < β` and `0 ≤ t`. -/
theorem betaUpdate_pos {β t : ℝ} (hβ : 0 < β) (ht : 0 ≤ t) : 0 < betaUpdate β t :=
  add_pos_of_pos_of_nonneg hβ ht

/-- Zero-elapsed-time identity for `betaUpdate`. -/
theorem betaUpdate_zero (β : ℝ) : betaUpdate β 0 = β := by simp

/-- Sequential additivity of `betaUpdate` across two observation epochs. -/
theorem betaUpdate_betaUpdate (β t₁ t₂ : ℝ) :
    betaUpdate (betaUpdate β t₁) t₂ = betaUpdate β (t₁ + t₂) := by simp [add_assoc]

/-- Exponential-family first hyperparameter update `a + z` after observing accumulated sufficient
statistic `z`. -/
def expFamilyAUpdate (a z : ℝ) : ℝ := a + z

/-- Definitional function equality for `expFamilyAUpdate`. -/
theorem expFamilyAUpdate_def (a : ℝ) : expFamilyAUpdate a = fun z : ℝ ↦ a + z := by rfl

/-- Pointwise evaluation of `expFamilyAUpdate`. -/
@[simp, grind =]
theorem expFamilyAUpdate_apply (a z : ℝ) : expFamilyAUpdate a z = a + z := by rfl

/-- `expFamilyAUpdate` preserves strict positivity when `0 < a` and `0 ≤ z`. -/
theorem expFamilyAUpdate_pos {a z : ℝ} (ha : 0 < a) (hz : 0 ≤ z) : 0 < expFamilyAUpdate a z :=
  add_pos_of_pos_of_nonneg ha hz

/-- Zero-damage identity for `expFamilyAUpdate`. -/
theorem expFamilyAUpdate_zero (a : ℝ) : expFamilyAUpdate a 0 = a := by simp

/-- Sequential additivity of `expFamilyAUpdate` across two observation epochs. -/
theorem expFamilyAUpdate_expFamilyAUpdate (a z₁ z₂ : ℝ) :
    expFamilyAUpdate (expFamilyAUpdate a z₁) z₂ = expFamilyAUpdate a (z₁ + z₂) := by
  simp [add_assoc]

/-- Exponential-family sample-count hyperparameter update `b + k` after observing `k` shocks. -/
def expFamilyBUpdate (b : ℝ) (k : ℕ) : ℝ := b + k

/-- Definitional function equality for `expFamilyBUpdate`. -/
theorem expFamilyBUpdate_def (b : ℝ) : expFamilyBUpdate b = fun k : ℕ ↦ b + k := by rfl

/-- Pointwise evaluation of `expFamilyBUpdate`. -/
@[simp, grind =]
theorem expFamilyBUpdate_apply (b : ℝ) (k : ℕ) : expFamilyBUpdate b k = b + k := by rfl

/-- `expFamilyBUpdate` preserves strict positivity of `b > 0`. -/
theorem expFamilyBUpdate_pos {b : ℝ} (hb : 0 < b) (k : ℕ) : 0 < expFamilyBUpdate b k :=
  add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg k)

/-- Zero-shock identity for `expFamilyBUpdate`. -/
theorem expFamilyBUpdate_zero (b : ℝ) : expFamilyBUpdate b 0 = b := by simp

/-- Sequential additivity of `expFamilyBUpdate` across two observation epochs. -/
theorem expFamilyBUpdate_expFamilyBUpdate (b : ℝ) (k₁ k₂ : ℕ) :
    expFamilyBUpdate (expFamilyBUpdate b k₁) k₂ = expFamilyBUpdate b (k₁ + k₂) := by
  simp [add_assoc]

/-- Elapsed-time Gamma–Poisson conjugate posterior theorem: weighting `gammaMeasure α β`
(`α > 0`, `β > 0`) by the Poisson arrival likelihood of `k` shocks over elapsed time `t > 0` yields
`gammaMeasure (α + k) (β + t)`. -/
theorem weighted_gammaMeasure_poissonArrivalLikelihood {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ht : 0 < t) (k : ℕ) :
    (gammaMeasure α β).weighted (fun lam ↦ (poissonArrivalLikelihood t k lam).toNNReal) =
      gammaMeasure (α + k) (β + t) := by
  have hαk : 0 < α + (k : ℝ) := add_pos_of_pos_of_nonneg hα (Nat.cast_nonneg k)
  have hβt : 0 < β + t := add_pos hβ ht
  let _ := isProbabilityMeasure_gammaMeasure hαk hβt
  let c_real : ℝ :=
    (β ^ α / Real.Gamma α * t ^ k / (k.factorial : ℝ)) *
      (Real.Gamma (α + (k : ℝ)) / (β + t) ^ (α + (k : ℝ)))
  have hc_pos : 0 < c_real := by
    dsimp [c_real]
    have h1 : 0 < β ^ α := Real.rpow_pos_of_pos hβ α
    have h2 : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    have h3 : 0 < t ^ k := pow_pos ht k
    have h4 : 0 < (k.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos k)
    have h5 : 0 < Real.Gamma (α + (k : ℝ)) := Real.Gamma_pos_of_pos hαk
    have h6 : 0 < (β + t) ^ (α + (k : ℝ)) := Real.rpow_pos_of_pos hβt (α + k)
    positivity
  refine Measure.weighted_eq_of_withDensity_eq_smul
    (ENNReal.ofReal_pos.2 hc_pos).ne' ENNReal.ofReal_ne_top ?_
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi α β,
    TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi (α + k) (β + t)]
  have hw_meas : Measurable fun lam : ℝ ↦ ((poissonArrivalLikelihood t k lam).toNNReal : ℝ≥0∞) :=
    (measurable_poissonArrivalLikelihood t k).real_toNNReal.coe_nnreal_ennreal
  have hpdf_meas : Measurable (gammaPDF α β) := (measurable_gammaPDFReal α β).ennreal_ofReal
  have hpdf'_meas : Measurable (gammaPDF (α + k) (β + t)) :=
    (measurable_gammaPDFReal (α + k) (β + t)).ennreal_ofReal
  rw [← withDensity_mul (volume.restrict (Ioi (0 : ℝ))) hpdf_meas hw_meas,
    ← withDensity_smul (ENNReal.ofReal c_real) hpdf'_meas]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
  have hlam0 : 0 < lam := mem_Ioi.1 hlam
  have hpdf_nn : 0 ≤ gammaPDFReal α β lam := gammaPDFReal_nonneg hα hβ lam
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  change ENNReal.ofReal (gammaPDFReal α β lam) *
      ENNReal.ofReal (poissonArrivalLikelihood t k lam) =
    ENNReal.ofReal c_real * ENNReal.ofReal (gammaPDFReal (α + k) (β + t) lam)
  rw [← ENNReal.ofReal_mul hpdf_nn, ← ENNReal.ofReal_mul hc_pos.le]
  congr 1
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hlam0.le,
    TauCeti.Probability.gammaPDFReal_of_nonneg hlam0.le,
    poissonArrivalLikelihood_eq_exp_mul_pow_div_factorial ht.le hlam0.le k]
  have hker := Real.gammaKernel_mul_prod_exp_mul_pow_div_factorial β α (fun _ : Unit ↦ t)
    (fun _ : Unit ↦ k) lam
  simp only [Fintype.univ_punit, Finset.prod_singleton, Finset.sum_singleton] at hker
  have hcomm : lam * t = t * lam := mul_comm lam t
  rw [hcomm, hker]
  have hGa' : Real.Gamma (α + (k : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hαk).ne'
  have hbt' : (β + t) ^ (α + (k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hβt (α + k)).ne'
  dsimp [c_real]
  field_simp [hGa', hbt']

/-- Hyperparameter-map form of `weighted_gammaMeasure_poissonArrivalLikelihood` in terms of
`alphaUpdate` and `betaUpdate`. -/
theorem weighted_gammaMeasure_poissonArrivalLikelihood_eq_update {α β t : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (ht : 0 < t) (k : ℕ) :
    (gammaMeasure α β).weighted (fun lam ↦ (poissonArrivalLikelihood t k lam).toNNReal) =
      gammaMeasure (alphaUpdate α k) (betaUpdate β t) :=
  weighted_gammaMeasure_poissonArrivalLikelihood hα hβ ht k

/-- Initial-belief identity at `t = 0` and `k = 0`: weighting `gammaMeasure α β` (`α > 0`, `β > 0`)
by `poissonArrivalLikelihood 0 0` recovers `gammaMeasure α β`. -/
theorem weighted_gammaMeasure_poissonArrivalLikelihood_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (gammaMeasure α β).weighted (fun lam ↦ (poissonArrivalLikelihood 0 0 lam).toNNReal) =
      gammaMeasure α β := by
  let _ := isProbabilityMeasure_gammaMeasure hα hβ
  have h1 : (fun lam : ℝ ↦ (poissonArrivalLikelihood 0 0 lam).toNNReal) = 1 := by
    ext lam
    simp
  rw [h1, Measure.weighted_one]

/-- Posterior expectation of the arrival intensity under the elapsed-time Gamma–Poisson conjugate
update: for `0 < α`, `0 < β`, `0 < t`, and `k : ℕ`, the posterior mean is `(α + k) / (β + t)`. -/
theorem integral_id_weighted_gammaMeasure_poissonArrivalLikelihood {α β t : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (ht : 0 < t) (k : ℕ) :
    ∫ lam, lam ∂(gammaMeasure α β).weighted
        (fun lam ↦ (poissonArrivalLikelihood t k lam).toNNReal) =
      (α + k) / (β + t) := by
  rw [weighted_gammaMeasure_poissonArrivalLikelihood hα hβ ht k]
  exact TauCeti.Probability.integral_id_gammaMeasure
    (add_pos_of_pos_of_nonneg hα (Nat.cast_nonneg k)) (add_pos hβ ht)

end ElapsedTimeGammaPoisson

/-! ### Factorized Joint Compound-Poisson Posterior and Sufficient-Statistic Collapse -/

section JointCompoundPoissonPosterior

private lemma lintegral_pos_and_ne_top_of_weighted_eq_prob {E : Type*} [MeasurableSpace E]
    {μ ν : Measure E} [IsProbabilityMeasure ν] {w : E → ℝ≥0} (hw : μ.weighted w = ν) :
    (0 < ∫⁻ x, (w x : ℝ≥0∞) ∂μ) ∧ (∫⁻ x, (w x : ℝ≥0∞) ∂μ ≠ ∞) := by
  have hν_ne : ν ≠ 0 := by
    intro h0
    have h1 : (1 : ℝ≥0∞) = 0 := by
      rw [← measure_univ (μ := ν), h0, FunLike.coe_zero, Pi.zero_apply]
    exact one_ne_zero h1
  refine ⟨pos_iff_ne_zero.2 fun hz ↦ hν_ne ?_, fun htop ↦ hν_ne ?_⟩
  · rw [← hw, Measure.weighted_eq_zero_of_lintegral_eq_zero hz]
  · rw [← hw, Measure.weighted_eq_zero_of_lintegral_eq_top htop]

/-- Product-measure likelihood weighting factorization: for σ-finite measures `μ₁` and `μ₂` and
measurable weights `w₁` and `w₂` with positive finite normalizing integrals, weighting `μ₁.prod μ₂`
by `p ↦ w₁ p.1 * w₂ p.2` equals `(μ₁.weighted w₁).prod (μ₂.weighted w₂)`. -/
theorem weighted_prod {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    (μ₁ : Measure E₁) [SigmaFinite μ₁] (μ₂ : Measure E₂) [SigmaFinite μ₂]
    {w₁ : E₁ → ℝ≥0} {w₂ : E₂ → ℝ≥0} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    (hpos₁ : 0 < ∫⁻ x, (w₁ x : ℝ≥0∞) ∂μ₁) (hfin₁ : ∫⁻ x, (w₁ x : ℝ≥0∞) ∂μ₁ ≠ ∞)
    (hpos₂ : 0 < ∫⁻ y, (w₂ y : ℝ≥0∞) ∂μ₂) (hfin₂ : ∫⁻ y, (w₂ y : ℝ≥0∞) ∂μ₂ ≠ ∞) :
    (μ₁.prod μ₂).weighted (fun p ↦ w₁ p.1 * w₂ p.2) =
      (μ₁.weighted w₁).prod (μ₂.weighted w₂) := by
  let _ : IsProbabilityMeasure (μ₁.weighted w₁) := Measure.isProbabilityMeasure_weighted hpos₁ hfin₁
  let _ : IsProbabilityMeasure (μ₂.weighted w₂) := Measure.isProbabilityMeasure_weighted hpos₂ hfin₂
  have hcoe :
      ∀ p : E₁ × E₂, ((w₁ p.1 * w₂ p.2 : ℝ≥0) : ℝ≥0∞) = (w₁ p.1 : ℝ≥0∞) * (w₂ p.2 : ℝ≥0∞) :=
    fun p ↦ ENNReal.coe_mul (w₁ p.1) (w₂ p.2)
  have hZ : ∫⁻ p, ((w₁ p.1 * w₂ p.2 : ℝ≥0) : ℝ≥0∞) ∂(μ₁.prod μ₂) =
      (∫⁻ x, (w₁ x : ℝ≥0∞) ∂μ₁) * ∫⁻ y, (w₂ y : ℝ≥0∞) ∂μ₂ := by
    simp_rw [hcoe]
    exact lintegral_prod_mul hw₁.coe_nnreal_ennreal.aemeasurable hw₂.coe_nnreal_ennreal.aemeasurable
  have hZ_pos : 0 < ∫⁻ p, ((w₁ p.1 * w₂ p.2 : ℝ≥0) : ℝ≥0∞) ∂(μ₁.prod μ₂) := by
    rw [hZ]
    exact ENNReal.mul_pos hpos₁.ne' hpos₂.ne'
  have hZ_fin : ∫⁻ p, ((w₁ p.1 * w₂ p.2 : ℝ≥0) : ℝ≥0∞) ∂(μ₁.prod μ₂) ≠ ∞ := by
    rw [hZ]
    exact ENNReal.mul_ne_top hfin₁ hfin₂
  let _ : IsProbabilityMeasure ((μ₁.prod μ₂).weighted (fun p ↦ w₁ p.1 * w₂ p.2)) :=
    Measure.isProbabilityMeasure_weighted hZ_pos hZ_fin
  refine Measure.ext_prod fun {s} {t} hs ht ↦ ?_
  rw [Measure.weighted_apply _ _ (hs.prod ht), hZ, Measure.prod_prod,
    Measure.weighted_apply _ _ hs, Measure.weighted_apply _ _ ht]
  have hset : ∫⁻ p in s ×ˢ t, ((w₁ p.1 * w₂ p.2 : ℝ≥0) : ℝ≥0∞) ∂(μ₁.prod μ₂) =
      (∫⁻ x in s, (w₁ x : ℝ≥0∞) ∂μ₁) * ∫⁻ y in t, (w₂ y : ℝ≥0∞) ∂μ₂ := by
    rw [← Measure.prod_restrict s t]
    simp_rw [hcoe]
    exact lintegral_prod_mul hw₁.coe_nnreal_ennreal.aemeasurable hw₂.coe_nnreal_ennreal.aemeasurable
  rw [hset, ENNReal.mul_inv (Or.inl hpos₁.ne') (Or.inl hfin₁)]
  ac_rfl

/-- Normalized Diaconis–Ylvisaker conjugate prior measure on `ℝ` with reference measure `ν`,
carrier factor `g₀`, log-partition function `A`, normalizing constant `H`, and hyperparameters
`a` and `b`. -/
noncomputable def expFamilyPriorMeasure (ν : Measure ℝ) (g₀ A : ℝ → ℝ) (H a b : ℝ) : Measure ℝ :=
  ν.withDensity (fun ϕ ↦ ENNReal.ofReal (H * (g₀ ϕ * natExpFamilyConjugateFactor A a b ϕ)))

/-- Definitional equality for `expFamilyPriorMeasure`. -/
theorem expFamilyPriorMeasure_def (ν : Measure ℝ) (g₀ A : ℝ → ℝ) (H a b : ℝ) :
    expFamilyPriorMeasure ν g₀ A H a b =
      ν.withDensity (fun ϕ ↦
        ENNReal.ofReal (H * (g₀ ϕ * natExpFamilyConjugateFactor A a b ϕ))) := by
  rfl

/-- Set-measure evaluation of `expFamilyPriorMeasure` on measurable sets. -/
@[simp, grind =]
theorem expFamilyPriorMeasure_apply (ν : Measure ℝ) (g₀ A : ℝ → ℝ) (H a b : ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    expFamilyPriorMeasure ν g₀ A H a b s =
      ∫⁻ ϕ in s, ENNReal.ofReal (H * (g₀ ϕ * natExpFamilyConjugateFactor A a b ϕ)) ∂ν :=
  withDensity_apply _ hs

private lemma sigmaFinite_expFamilyPriorMeasure_of_sigmaFinite_other (ν : Measure ℝ)
    {g₀ A : ℝ → ℝ} (H₀ : ℝ) {H₁ : ℝ} (a b a' b' : ℝ) (hH₁ : 0 < H₁)
    (hg₀_nonneg : ∀ ϕ, 0 ≤ g₀ ϕ) (hg₀_meas : Measurable g₀) (hA_meas : Measurable A)
    [SigmaFinite (expFamilyPriorMeasure ν g₀ A H₁ a' b')] :
    SigmaFinite (expFamilyPriorMeasure ν g₀ A H₀ a b) := by
  let r : ℝ → ℝ≥0∞ := fun ϕ ↦
    ENNReal.ofReal ((H₀ / H₁) * Real.exp ((a - a') * ϕ - (b - b') * A ϕ))
  have hf₁ : Measurable fun ϕ ↦
      ENNReal.ofReal (H₁ * (g₀ ϕ * natExpFamilyConjugateFactor A a' b' ϕ)) :=
    (measurable_const.mul
      (hg₀_meas.mul (measurable_natExpFamilyConjugateFactor hA_meas a' b'))).ennreal_ofReal
  have hr : Measurable r :=
    (measurable_const.mul (Real.measurable_exp.comp
      ((measurable_const.mul measurable_id).sub (measurable_const.mul hA_meas)))).ennreal_ofReal
  have hEq : expFamilyPriorMeasure ν g₀ A H₀ a b =
      (expFamilyPriorMeasure ν g₀ A H₁ a' b').withDensity r := by
    rw [expFamilyPriorMeasure_def, expFamilyPriorMeasure_def, ← withDensity_mul ν hf₁ hr]
    congr 1
    ext ϕ
    simp only [Pi.mul_apply, r, natExpFamilyConjugateFactor_apply]
    have h1_nn : 0 ≤ H₁ * (g₀ ϕ * Real.exp (a' * ϕ - b' * A ϕ)) :=
      mul_nonneg hH₁.le (mul_nonneg (hg₀_nonneg ϕ) (Real.exp_pos _).le)
    rw [← ENNReal.ofReal_mul h1_nn]
    congr 1
    symm
    calc
      H₁ * (g₀ ϕ * Real.exp (a' * ϕ - b' * A ϕ)) *
          (H₀ / H₁ * Real.exp ((a - a') * ϕ - (b - b') * A ϕ)) =
          (H₁ * (H₀ / H₁)) * (g₀ ϕ * (Real.exp (a' * ϕ - b' * A ϕ) *
            Real.exp ((a - a') * ϕ - (b - b') * A ϕ))) := by
        ring
      _ = H₀ * (g₀ ϕ * Real.exp (a * ϕ - b * A ϕ)) := by
        rw [mul_div_cancel₀ _ hH₁.ne', ← Real.exp_add]
        congr 3
        ring
  rw [hEq]
  exact SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top

/-- Conjugate Bayesian update for `expFamilyPriorMeasure`: weighting the `(a, b)` prior by `k`
exponential-family observations `y : Fin k → α` yields the normalized
`(a + ∑ i, T (y i), b + k)` posterior measure. -/
theorem weighted_expFamilyPriorMeasure {α : Type*} (ν : Measure ℝ) {g₀ : ℝ → ℝ} (h T : α → ℝ)
    {A : ℝ → ℝ} (a b : ℝ) {k : ℕ} (y : Fin k → α) {H₀ H₁ : ℝ} (hH₀ : 0 < H₀) (hH₁ : 0 < H₁)
    (hg₀_nonneg : ∀ ϕ, 0 ≤ g₀ ϕ) (hg₀_meas : Measurable g₀) (hA_meas : Measurable A)
    (hh_pos : ∀ i, 0 < h (y i))
    [IsProbabilityMeasure (expFamilyPriorMeasure ν g₀ A H₁ (a + ∑ i, T (y i)) (b + k))] :
    (expFamilyPriorMeasure ν g₀ A H₀ a b).weighted
        (fun ϕ ↦ (∏ i : Fin k, natExpFamilyDensity h T A ϕ (y i)).toNNReal) =
      expFamilyPriorMeasure ν g₀ A H₁ (a + ∑ i, T (y i)) (b + k) := by
  let _ : IsProbabilityMeasure (ν.withDensity (fun ϕ ↦ ENNReal.ofReal
      (H₁ * (g₀ ϕ * natExpFamilyConjugateFactor A (a + ∑ i, T (y i)) (b + k) ϕ)))) := by
    rwa [← expFamilyPriorMeasure_def]
  rw [expFamilyPriorMeasure_def, expFamilyPriorMeasure_def]
  exact natExpFamilyPosterior_weighted_eq_withDensity ν h T a b y hH₀ hH₁ hg₀_nonneg hg₀_meas
    hA_meas hh_pos

/-- Joint likelihood of observing `k` compound-Poisson shock arrivals `y : Fin k → α` over elapsed
operational time `t` at parameter pair `p = (lam, ϕ) : ℝ × ℝ`. -/
noncomputable def compoundPoissonObsLikelihood {α : Type*} (h T : α → ℝ) (A : ℝ → ℝ) (t : ℝ)
    {k : ℕ} (y : Fin k → α) (p : ℝ × ℝ) : ℝ :=
  poissonArrivalLikelihood t k p.1 * ∏ i : Fin k, natExpFamilyDensity h T A p.2 (y i)

/-- Definitional function equality for `compoundPoissonObsLikelihood`. -/
theorem compoundPoissonObsLikelihood_def {α : Type*} (h T : α → ℝ) (A : ℝ → ℝ) (t : ℝ) {k : ℕ}
    (y : Fin k → α) :
    compoundPoissonObsLikelihood h T A t y =
      fun p : ℝ × ℝ ↦
        poissonArrivalLikelihood t k p.1 * ∏ i : Fin k, natExpFamilyDensity h T A p.2 (y i) := by
  rfl

/-- Pointwise evaluation of `compoundPoissonObsLikelihood`. -/
@[simp, grind =]
theorem compoundPoissonObsLikelihood_apply {α : Type*} (h T : α → ℝ) (A : ℝ → ℝ) (t : ℝ) {k : ℕ}
    (y : Fin k → α) (p : ℝ × ℝ) :
    compoundPoissonObsLikelihood h T A t y p =
      poissonArrivalLikelihood t k p.1 * ∏ i : Fin k, natExpFamilyDensity h T A p.2 (y i) := by rfl

/-- Nonnegativity of `compoundPoissonObsLikelihood` when `0 ≤ h (y i)` for all `i`. -/
theorem compoundPoissonObsLikelihood_nonneg {α : Type*} {h : α → ℝ} (T : α → ℝ) (A : ℝ → ℝ)
    (t : ℝ) {k : ℕ} {y : Fin k → α} (hh : ∀ i, 0 ≤ h (y i)) (p : ℝ × ℝ) :
    0 ≤ compoundPoissonObsLikelihood h T A t y p :=
  mul_nonneg (poissonArrivalLikelihood_nonneg t k p.1)
    (Finset.prod_nonneg fun i _ ↦ natExpFamilyDensity_nonneg T A p.2 (hh i))

/-- Joint measurability of `compoundPoissonObsLikelihood` in `(lam, ϕ) : ℝ × ℝ` when `A` is
measurable. -/
@[fun_prop]
theorem measurable_compoundPoissonObsLikelihood {α : Type*} (h T : α → ℝ) {A : ℝ → ℝ}
    (hA : Measurable A) (t : ℝ) {k : ℕ} (y : Fin k → α) :
    Measurable (compoundPoissonObsLikelihood h T A t y) := by
  refine ((measurable_poissonArrivalLikelihood t k).comp measurable_fst).mul ?_
  exact Finset.measurable_prod _ fun i _ ↦
    (measurable_natExpFamilyDensity_param h T hA (y i)).comp measurable_snd

/-- Neyman–Fisher sufficient-statistic factorization of `compoundPoissonObsLikelihood`: the
parameter-dependent factor depends on the shock vector `y` solely through `k` and `∑ i, T (y i)`. -/
theorem compoundPoissonObsLikelihood_eq_prod_mul_exp {α : Type*} (h T : α → ℝ) (A : ℝ → ℝ)
    (t : ℝ) {k : ℕ} (y : Fin k → α) (p : ℝ × ℝ) :
    compoundPoissonObsLikelihood h T A t y p =
      (∏ i : Fin k, h (y i)) *
        (poissonArrivalLikelihood t k p.1 *
          Real.exp (p.2 * (∑ i : Fin k, T (y i)) - (k : ℝ) * A p.2)) := by
  simp only [compoundPoissonObsLikelihood_apply, natExpFamilyDensity_apply,
    Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- Factorized joint compound-Poisson posterior update: weighting the independent joint prior
`(gammaMeasure α β).prod (expFamilyPriorMeasure ν g₀ A H₀ a b)` (`α, β, t, H₀, H₁ > 0`) by the
compound-Poisson observation likelihood of `y : Fin k → α` yields the independent product of
`gammaMeasure (α + k) (β + t)` and `expFamilyPriorMeasure ν g₀ A H₁ (a + ∑ i, T (y i)) (b + k)`. -/
theorem jointPosterior_compoundPoissonObsLikelihood {α₀ : Type*} (ν : Measure ℝ) {g₀ : ℝ → ℝ}
    (h T : α₀ → ℝ) {A : ℝ → ℝ} {α β t : ℝ} (a b : ℝ) {k : ℕ} (y : Fin k → α₀) {H₀ H₁ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) (hH₀ : 0 < H₀) (hH₁ : 0 < H₁)
    (hg₀_nonneg : ∀ ϕ, 0 ≤ g₀ ϕ) (hg₀_meas : Measurable g₀) (hA_meas : Measurable A)
    (hh_pos : ∀ i, 0 < h (y i))
    [IsProbabilityMeasure (expFamilyPriorMeasure ν g₀ A H₁ (a + ∑ i, T (y i)) (b + k))] :
    ((gammaMeasure α β).prod (expFamilyPriorMeasure ν g₀ A H₀ a b)).weighted
        (fun p ↦ (compoundPoissonObsLikelihood h T A t y p).toNNReal) =
      (gammaMeasure (α + k) (β + t)).prod
        (expFamilyPriorMeasure ν g₀ A H₁ (a + ∑ i, T (y i)) (b + k)) := by
  let _ : IsProbabilityMeasure (gammaMeasure (α + k) (β + t)) :=
    isProbabilityMeasure_gammaMeasure
      (add_pos_of_pos_of_nonneg hα (Nat.cast_nonneg k)) (add_pos hβ ht)
  let _ : SigmaFinite (expFamilyPriorMeasure ν g₀ A H₀ a b) :=
    sigmaFinite_expFamilyPriorMeasure_of_sigmaFinite_other ν H₀ a b (a + ∑ i, T (y i)) (b + k)
      hH₁ hg₀_nonneg hg₀_meas hA_meas
  have hw₁_eq := weighted_gammaMeasure_poissonArrivalLikelihood hα hβ ht k
  have hw₂_eq := weighted_expFamilyPriorMeasure ν h T a b y hH₀ hH₁ hg₀_nonneg hg₀_meas hA_meas
    hh_pos
  obtain ⟨hpos₁, hfin₁⟩ := lintegral_pos_and_ne_top_of_weighted_eq_prob hw₁_eq
  obtain ⟨hpos₂, hfin₂⟩ := lintegral_pos_and_ne_top_of_weighted_eq_prob hw₂_eq
  have hw_split : (fun p : ℝ × ℝ ↦ (compoundPoissonObsLikelihood h T A t y p).toNNReal) =
      fun p : ℝ × ℝ ↦
        (poissonArrivalLikelihood t k p.1).toNNReal *
          (∏ i : Fin k, natExpFamilyDensity h T A p.2 (y i)).toNNReal := by
    ext p
    rw [compoundPoissonObsLikelihood_apply,
      Real.toNNReal_mul (poissonArrivalLikelihood_nonneg t k p.1)]
  have hw₁_meas : Measurable (fun lam : ℝ ↦ (poissonArrivalLikelihood t k lam).toNNReal) :=
    (measurable_poissonArrivalLikelihood t k).real_toNNReal
  have hw₂_meas :
      Measurable (fun ϕ : ℝ ↦ (∏ i : Fin k, natExpFamilyDensity h T A ϕ (y i)).toNNReal) :=
    (Finset.measurable_prod _ fun i _ ↦
      measurable_natExpFamilyDensity_param h T hA_meas (y i)).real_toNNReal
  rw [hw_split,
    weighted_prod (gammaMeasure α β) (expFamilyPriorMeasure ν g₀ A H₀ a b) hw₁_meas hw₂_meas
      hpos₁ hfin₁ hpos₂ hfin₂,
    hw₁_eq, hw₂_eq]

/-- Linear natural exponential family specialization (`T = id` on `ℝ`) of
`jointPosterior_compoundPoissonObsLikelihood`, written in terms of `alphaUpdate`, `betaUpdate`,
`expFamilyAUpdate`, and `expFamilyBUpdate` with accumulated damage `∑ i, y i`. -/
theorem jointPosterior_compoundPoissonObsLikelihood_id (ν : Measure ℝ) {g₀ h A : ℝ → ℝ}
    {α β t : ℝ} (a b : ℝ) {k : ℕ} (y : Fin k → ℝ) {H₀ H₁ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ht : 0 < t) (hH₀ : 0 < H₀) (hH₁ : 0 < H₁) (hg₀_nonneg : ∀ ϕ, 0 ≤ g₀ ϕ)
    (hg₀_meas : Measurable g₀) (hA_meas : Measurable A) (hh_pos : ∀ i, 0 < h (y i))
    [IsProbabilityMeasure
      (expFamilyPriorMeasure ν g₀ A H₁ (expFamilyAUpdate a (∑ i, y i)) (expFamilyBUpdate b k))] :
    ((gammaMeasure α β).prod (expFamilyPriorMeasure ν g₀ A H₀ a b)).weighted
        (fun p ↦ (compoundPoissonObsLikelihood h id A t y p).toNNReal) =
      (gammaMeasure (alphaUpdate α k) (betaUpdate β t)).prod
        (expFamilyPriorMeasure ν g₀ A H₁ (expFamilyAUpdate a (∑ i, y i))
          (expFamilyBUpdate b k)) := by
  let _ : IsProbabilityMeasure (expFamilyPriorMeasure ν g₀ A H₁ (a + ∑ i, id (y i)) (b + k)) :=
    inferInstanceAs (IsProbabilityMeasure
      (expFamilyPriorMeasure ν g₀ A H₁ (expFamilyAUpdate a (∑ i, y i)) (expFamilyBUpdate b k)))
  exact jointPosterior_compoundPoissonObsLikelihood ν h id a b y hα hβ ht hH₀ hH₁ hg₀_nonneg
    hg₀_meas hA_meas hh_pos

/-- Multi-epoch sequential iterative Bayesian updating: updating over an epoch of duration
`t₁ > 0` with shocks `y₁ : Fin k₁ → α₀` and then updating the resulting posterior over a second
epoch of duration `t₂ > 0` with shocks `y₂ : Fin k₂ → α₀` yields the joint posterior with
additively accumulated hyperparameters `(α + (k₁ + k₂), β + (t₁ + t₂))` and
`(a + (∑ i, T (y₁ i) + ∑ j, T (y₂ j)), b + (k₁ + k₂))`. -/
theorem jointPosterior_compoundPoissonObsLikelihood_twoEpochs {α₀ : Type*} (ν : Measure ℝ)
    {g₀ : ℝ → ℝ} (h T : α₀ → ℝ) {A : ℝ → ℝ} {α β t₁ t₂ : ℝ} (a b : ℝ) {k₁ k₂ : ℕ}
    (y₁ : Fin k₁ → α₀) (y₂ : Fin k₂ → α₀) {H₀ H₁ H₂ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hH₀ : 0 < H₀) (hH₁ : 0 < H₁) (hH₂ : 0 < H₂)
    (hg₀_nonneg : ∀ ϕ, 0 ≤ g₀ ϕ) (hg₀_meas : Measurable g₀) (hA_meas : Measurable A)
    (hh₁ : ∀ i, 0 < h (y₁ i)) (hh₂ : ∀ j, 0 < h (y₂ j))
    [IsProbabilityMeasure (expFamilyPriorMeasure ν g₀ A H₁ (a + ∑ i, T (y₁ i)) (b + k₁))]
    [IsProbabilityMeasure (expFamilyPriorMeasure ν g₀ A H₂
      (a + (∑ i, T (y₁ i) + ∑ j, T (y₂ j))) (b + ↑(k₁ + k₂)))] :
    ((((gammaMeasure α β).prod (expFamilyPriorMeasure ν g₀ A H₀ a b)).weighted
        (fun p ↦ (compoundPoissonObsLikelihood h T A t₁ y₁ p).toNNReal)).weighted
        (fun p ↦ (compoundPoissonObsLikelihood h T A t₂ y₂ p).toNNReal)) =
      (gammaMeasure (α + ↑(k₁ + k₂)) (β + (t₁ + t₂))).prod
        (expFamilyPriorMeasure ν g₀ A H₂ (a + (∑ i, T (y₁ i) + ∑ j, T (y₂ j)))
          (b + ↑(k₁ + k₂))) := by
  rw [jointPosterior_compoundPoissonObsLikelihood ν h T a b y₁ hα hβ ht₁ hH₀ hH₁ hg₀_nonneg
    hg₀_meas hA_meas hh₁]
  have ha_assoc : (a + ∑ i, T (y₁ i)) + ∑ j, T (y₂ j) = a + (∑ i, T (y₁ i) + ∑ j, T (y₂ j)) :=
    add_assoc _ _ _
  have hb_assoc : (b + (k₁ : ℝ)) + (k₂ : ℝ) = b + ↑(k₁ + k₂) := by push_cast; ring
  have hα_assoc : (α + (k₁ : ℝ)) + (k₂ : ℝ) = α + ↑(k₁ + k₂) := by push_cast; ring
  have hβ_assoc : (β + t₁) + t₂ = β + (t₁ + t₂) := add_assoc _ _ _
  let _ : IsProbabilityMeasure (expFamilyPriorMeasure ν g₀ A H₂
      ((a + ∑ i, T (y₁ i)) + ∑ j, T (y₂ j)) ((b + k₁) + k₂)) := by
    rwa [ha_assoc, hb_assoc]
  rw [jointPosterior_compoundPoissonObsLikelihood ν h T (a + ∑ i, T (y₁ i)) (b + k₁) y₂
      (add_pos_of_pos_of_nonneg hα (Nat.cast_nonneg k₁)) (add_pos hβ ht₁) ht₂ hH₁ hH₂
      hg₀_nonneg hg₀_meas hA_meas hh₂,
    ha_assoc, hb_assoc, hα_assoc, hβ_assoc]

/-- Consistency between sequential two-epoch updating and single-epoch batch updating over
combined duration `t₁ + t₂` with concatenated shock vector `Fin.append y₁ y₂`. -/
theorem jointPosterior_compoundPoissonObsLikelihood_append {α₀ : Type*} (ν : Measure ℝ)
    {g₀ : ℝ → ℝ} (h T : α₀ → ℝ) {A : ℝ → ℝ} {α β t₁ t₂ : ℝ} (a b : ℝ) {k₁ k₂ : ℕ}
    (y₁ : Fin k₁ → α₀) (y₂ : Fin k₂ → α₀) {H₀ H₁ H₂ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hH₀ : 0 < H₀) (hH₁ : 0 < H₁) (hH₂ : 0 < H₂)
    (hg₀_nonneg : ∀ ϕ, 0 ≤ g₀ ϕ) (hg₀_meas : Measurable g₀) (hA_meas : Measurable A)
    (hh₁ : ∀ i, 0 < h (y₁ i)) (hh₂ : ∀ j, 0 < h (y₂ j))
    [IsProbabilityMeasure (expFamilyPriorMeasure ν g₀ A H₁ (a + ∑ i, T (y₁ i)) (b + k₁))]
    [IsProbabilityMeasure (expFamilyPriorMeasure ν g₀ A H₂
      (a + (∑ i, T (y₁ i) + ∑ j, T (y₂ j))) (b + ↑(k₁ + k₂)))] :
    ((((gammaMeasure α β).prod (expFamilyPriorMeasure ν g₀ A H₀ a b)).weighted
        (fun p ↦ (compoundPoissonObsLikelihood h T A t₁ y₁ p).toNNReal)).weighted
        (fun p ↦ (compoundPoissonObsLikelihood h T A t₂ y₂ p).toNNReal)) =
      ((gammaMeasure α β).prod (expFamilyPriorMeasure ν g₀ A H₀ a b)).weighted
        (fun p ↦ (compoundPoissonObsLikelihood h T A (t₁ + t₂) (Fin.append y₁ y₂) p).toNNReal) := by
  rw [jointPosterior_compoundPoissonObsLikelihood_twoEpochs ν h T a b y₁ y₂ hα hβ ht₁ ht₂ hH₀ hH₁
    hH₂ hg₀_nonneg hg₀_meas hA_meas hh₁ hh₂]
  have hsum : ∑ i : Fin (k₁ + k₂), T (Fin.append y₁ y₂ i) =
      ∑ i : Fin k₁, T (y₁ i) + ∑ j : Fin k₂, T (y₂ j) := by
    rw [Fin.sum_univ_add]
    simp
  have hh_app : ∀ i : Fin (k₁ + k₂), 0 < h (Fin.append y₁ y₂ i) := by
    intro i
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · simpa using hh₁ i₁
    · simpa using hh₂ i₂
  let _ : IsProbabilityMeasure (expFamilyPriorMeasure ν g₀ A H₂
      (a + ∑ i, T (Fin.append y₁ y₂ i)) (b + ↑(k₁ + k₂))) := by
    rwa [hsum]
  rw [jointPosterior_compoundPoissonObsLikelihood ν h T a b (Fin.append y₁ y₂) hα hβ
      (add_pos ht₁ ht₂) hH₀ hH₂ hg₀_nonneg hg₀_meas hA_meas hh_app,
    hsum]

/-- General sufficient-statistic collapse for any joint prior measure `π` on `ℝ × ℝ`: any two
shock vectors `y₁, y₂ : Fin k → α₀` with positive carrier factors `0 < h (y₁ i)` and
`0 < h (y₂ i)` having the same sufficient statistic sum `∑ i, T (y₁ i) = ∑ i, T (y₂ i)` induce
the exact same likelihood-weighted posterior measure. -/
theorem weighted_compoundPoissonObsLikelihood_eq_of_sum_eq {α₀ : Type*} (π : Measure (ℝ × ℝ))
    {h T : α₀ → ℝ} (A : ℝ → ℝ) (t : ℝ) {k : ℕ} {y₁ y₂ : Fin k → α₀}
    (hh₁ : ∀ i, 0 < h (y₁ i)) (hh₂ : ∀ i, 0 < h (y₂ i))
    (hsum : ∑ i : Fin k, T (y₁ i) = ∑ i : Fin k, T (y₂ i)) :
    π.weighted (fun p ↦ (compoundPoissonObsLikelihood h T A t y₁ p).toNNReal) =
      π.weighted (fun p ↦ (compoundPoissonObsLikelihood h T A t y₂ p).toNNReal) := by
  let w : ℝ × ℝ → ℝ≥0 := fun p ↦
    (poissonArrivalLikelihood t k p.1 *
      Real.exp (p.2 * (∑ i : Fin k, T (y₁ i)) - (k : ℝ) * A p.2)).toNNReal
  have hc₁_pos : 0 < ∏ i : Fin k, h (y₁ i) := Finset.prod_pos fun i _ ↦ hh₁ i
  have hc₂_pos : 0 < ∏ i : Fin k, h (y₂ i) := Finset.prod_pos fun i _ ↦ hh₂ i
  have hc₁_ne : (∏ i : Fin k, h (y₁ i)).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.2 hc₁_pos).ne'
  have hc₂_ne : (∏ i : Fin k, h (y₂ i)).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.2 hc₂_pos).ne'
  have hw₁ : (fun p : ℝ × ℝ ↦ (compoundPoissonObsLikelihood h T A t y₁ p).toNNReal) =
      (∏ i : Fin k, h (y₁ i)).toNNReal • w := by
    ext p
    rw [compoundPoissonObsLikelihood_eq_prod_mul_exp, Real.toNNReal_mul hc₁_pos.le, Pi.smul_apply,
      smul_eq_mul]
  have hw₂ : (fun p : ℝ × ℝ ↦ (compoundPoissonObsLikelihood h T A t y₂ p).toNNReal) =
      (∏ i : Fin k, h (y₂ i)).toNNReal • w := by
    ext p
    rw [compoundPoissonObsLikelihood_eq_prod_mul_exp, ← hsum, Real.toNNReal_mul hc₂_pos.le,
      Pi.smul_apply, smul_eq_mul]
  rw [hw₁, hw₂, Measure.weighted_const_smul hc₁_ne, Measure.weighted_const_smul hc₂_ne]

/-- Sufficient-statistic state collapse for linear natural exponential family shocks (`T = id` on
`ℝ`): any two shock vectors `y₁, y₂ : Fin k → ℝ` with `∀ i, 0 < h (y₁ i)` and `∀ i, 0 < h (y₂ i)`
that accumulate the same total damage `∑ i, y₁ i = ∑ i, y₂ i` induce the exact same joint posterior
measure on `(lam, ϕ)`. -/
theorem jointPosterior_compoundPoissonObsLikelihood_eq_of_sum_eq (ν : Measure ℝ) (g₀ A : ℝ → ℝ)
    {h : ℝ → ℝ} (α β t H₀ a b : ℝ) {k : ℕ} {y₁ y₂ : Fin k → ℝ} (hh₁ : ∀ i, 0 < h (y₁ i))
    (hh₂ : ∀ i, 0 < h (y₂ i)) (hsum : ∑ i : Fin k, y₁ i = ∑ i : Fin k, y₂ i) :
    ((gammaMeasure α β).prod (expFamilyPriorMeasure ν g₀ A H₀ a b)).weighted
        (fun p ↦ (compoundPoissonObsLikelihood h id A t y₁ p).toNNReal) =
      ((gammaMeasure α β).prod (expFamilyPriorMeasure ν g₀ A H₀ a b)).weighted
        (fun p ↦ (compoundPoissonObsLikelihood h id A t y₂ p).toNNReal) :=
  weighted_compoundPoissonObsLikelihood_eq_of_sum_eq _ A t hh₁ hh₂ hsum

end JointCompoundPoissonPosterior

/-! ### Beta–Geometric Joint Posterior, Open-Loop Point Estimates, and Swap Counterexample -/

section BetaGeometricAndPointEstimates

/-- Exact joint Gamma–Beta posterior for geometric shocks: for `0 < α`, `0 < β`, `0 < a`,
`0 < b`, `0 < t`, and `y : Fin k → ℕ`, weighting `(gammaMeasure α β).prod (betaMeasure a b)` by the
elapsed-time Poisson arrival likelihood times the geometric shock PMF product yields
`(gammaMeasure (α + k) (β + t)).prod (betaMeasure (a + k) (b + ∑ i, y i))`. -/
theorem weighted_prod_gammaMeasure_betaMeasure_geometric {α β a b t : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) {k : ℕ} (y : Fin k → ℕ) :
    ((gammaMeasure α β).prod (betaMeasure a b)).weighted
        (fun q : ℝ × ℝ ↦
          (poissonArrivalLikelihood t k q.1 * ∏ i : Fin k, (1 - q.2) ^ y i * q.2).toNNReal) =
      (gammaMeasure (α + k) (β + t)).prod (betaMeasure (a + k) (b + ∑ i : Fin k, (y i : ℝ))) := by
  let _ : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  let _ : IsProbabilityMeasure (gammaMeasure (α + k) (β + t)) :=
    isProbabilityMeasure_gammaMeasure
      (add_pos_of_pos_of_nonneg hα (Nat.cast_nonneg k)) (add_pos hβ ht)
  let _ : IsProbabilityMeasure (betaMeasure (a + k) (b + ∑ i : Fin k, (y i : ℝ))) :=
    isProbabilityMeasureBeta (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg k))
      (add_pos_of_pos_of_nonneg hb (Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg (y i)))
  have hw₁_eq := weighted_gammaMeasure_poissonArrivalLikelihood hα hβ ht k
  have hw₂_eq :
      (betaMeasure a b).weighted (fun p ↦ (∏ i : Fin k, (1 - p) ^ y i * p).toNNReal) =
        betaMeasure (a + k) (b + ∑ i : Fin k, (y i : ℝ)) := by
    rw [weighted_betaMeasure_geometric ha hb y, Nat.cast_sum]
  obtain ⟨hpos₁, hfin₁⟩ := lintegral_pos_and_ne_top_of_weighted_eq_prob hw₁_eq
  obtain ⟨hpos₂, hfin₂⟩ := lintegral_pos_and_ne_top_of_weighted_eq_prob hw₂_eq
  have hw_split :
      (fun q : ℝ × ℝ ↦
          (poissonArrivalLikelihood t k q.1 * ∏ i : Fin k, (1 - q.2) ^ y i * q.2).toNNReal) =
        fun q : ℝ × ℝ ↦
          (poissonArrivalLikelihood t k q.1).toNNReal *
            (∏ i : Fin k, (1 - q.2) ^ y i * q.2).toNNReal :=
    funext fun q ↦ Real.toNNReal_mul (poissonArrivalLikelihood_nonneg t k q.1)
  have hw₁_meas : Measurable (fun lam : ℝ ↦ (poissonArrivalLikelihood t k lam).toNNReal) :=
    (measurable_poissonArrivalLikelihood t k).real_toNNReal
  have hw₂_meas : Measurable (fun p : ℝ ↦ (∏ i : Fin k, (1 - p) ^ y i * p).toNNReal) :=
    (Finset.measurable_prod _ fun i _ ↦
      ((measurable_const.sub measurable_id).pow_const (y i)).mul measurable_id).real_toNNReal
  rw [hw_split, weighted_prod (gammaMeasure α β) (betaMeasure a b) hw₁_meas hw₂_meas
    hpos₁ hfin₁ hpos₂ hfin₂, hw₁_eq, hw₂_eq]

/-- Posterior expectation pair `(∫ q, q.1 ∂post, ∫ q, q.2 ∂post)` under the joint Gamma–Beta
posterior for `k` geometric shocks `y : Fin k → ℕ` over elapsed time `t > 0`. -/
theorem integral_weighted_prod_gammaMeasure_betaMeasure_geometric {α β a b t : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) {k : ℕ} (y : Fin k → ℕ) :
    (∫ q, q.1 ∂((gammaMeasure α β).prod (betaMeasure a b)).weighted
        (fun q : ℝ × ℝ ↦
          (poissonArrivalLikelihood t k q.1 * ∏ i : Fin k, (1 - q.2) ^ y i * q.2).toNNReal),
      ∫ q, q.2 ∂((gammaMeasure α β).prod (betaMeasure a b)).weighted
        (fun q : ℝ × ℝ ↦
          (poissonArrivalLikelihood t k q.1 * ∏ i : Fin k, (1 - q.2) ^ y i * q.2).toNNReal)) =
      ((α + k) / (β + t), (a + k) / (a + b + k + ∑ i : Fin k, (y i : ℝ))) := by
  have hαk : 0 < α + (k : ℝ) := add_pos_of_pos_of_nonneg hα (Nat.cast_nonneg k)
  have hβt : 0 < β + t := add_pos hβ ht
  have hak : 0 < a + (k : ℝ) := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg k)
  have hbz : 0 < b + ∑ i : Fin k, (y i : ℝ) :=
    add_pos_of_pos_of_nonneg hb (Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg (y i))
  let μ₁ := gammaMeasure (α + k) (β + t)
  let μ₂ := betaMeasure (a + k) (b + ∑ i : Fin k, (y i : ℝ))
  let _ : IsProbabilityMeasure μ₁ := isProbabilityMeasure_gammaMeasure hαk hβt
  let _ : IsProbabilityMeasure μ₂ := isProbabilityMeasureBeta hak hbz
  rw [weighted_prod_gammaMeasure_betaMeasure_geometric hα hβ ha hb ht y]
  change (∫ q, q.1 ∂(μ₁.prod μ₂), ∫ q, q.2 ∂(μ₁.prod μ₂)) = _
  have hfst : ∫ q, q.1 ∂(μ₁.prod μ₂) = (α + k) / (β + t) := by
    have hmap : (μ₁.prod μ₂).map Prod.fst = μ₁ := Measure.fst_prod
    have hid := integral_map (μ := μ₁.prod μ₂) (f := fun x : ℝ ↦ x) measurable_fst.aemeasurable
      aestronglyMeasurable_id
    rw [hmap, TauCeti.Probability.integral_id_gammaMeasure hαk hβt] at hid
    exact hid.symm
  have hsnd : ∫ q, q.2 ∂(μ₁.prod μ₂) = (a + k) / (a + b + k + ∑ i : Fin k, (y i : ℝ)) := by
    have hmap : (μ₁.prod μ₂).map Prod.snd = μ₂ := Measure.snd_prod
    have hid := integral_map (μ := μ₁.prod μ₂) (f := fun x : ℝ ↦ x) measurable_snd.aemeasurable
      aestronglyMeasurable_id
    rw [hmap, TauCeti.Probability.integral_id_betaMeasure hak hbz] at hid
    rw [← hid]
    congr 1
    ring
  rw [hfst, hsnd]

/-- Open-loop Bayes point estimate pair `((α + k) / (β + t), (a + z) / (a + z + (b + k)))` formed
directly from `alphaUpdate`, `betaUpdate`, `expFamilyAUpdate`, and `expFamilyBUpdate`. -/
noncomputable def paperBayesPointEstimate (α β a b z : ℝ) (k : ℕ) (t : ℝ) : ℝ × ℝ :=
  ((α + k) / (β + t), (a + z) / (a + z + (b + k)))

/-- Definitional function equality for `paperBayesPointEstimate`. -/
theorem paperBayesPointEstimate_def (α β a b z : ℝ) (k : ℕ) :
    paperBayesPointEstimate α β a b z k =
      fun t : ℝ ↦ ((α + k) / (β + t), (a + z) / (a + z + (b + k))) := by rfl

/-- Pointwise evaluation of `paperBayesPointEstimate`. -/
@[simp, grind =]
theorem paperBayesPointEstimate_apply (α β a b z : ℝ) (k : ℕ) (t : ℝ) :
    paperBayesPointEstimate α β a b z k t =
      ((α + k) / (β + t), (a + z) / (a + z + (b + k))) := by rfl

/-- Representation of `paperBayesPointEstimate` via `alphaUpdate`, `betaUpdate`,
`expFamilyAUpdate`, and `expFamilyBUpdate`. -/
theorem paperBayesPointEstimate_eq_updates (α β a b z : ℝ) (k : ℕ) (t : ℝ) :
    paperBayesPointEstimate α β a b z k t =
      (alphaUpdate α k / betaUpdate β t,
        expFamilyAUpdate a z / (expFamilyAUpdate a z + expFamilyBUpdate b k)) := by rfl

/-- Exact Beta–geometric posterior mean pair
`((α + k) / (β + t), (a + k) / (a + k + (b + z)))` after `k` shocks of total integer size `z` over
elapsed time `t`. -/
noncomputable def geomBayesPosteriorMean (α β a b : ℝ) (k z : ℕ) (t : ℝ) : ℝ × ℝ :=
  ((α + k) / (β + t), (a + k) / (a + k + (b + z)))

/-- Definitional function equality for `geomBayesPosteriorMean`. -/
theorem geomBayesPosteriorMean_def (α β a b : ℝ) (k z : ℕ) :
    geomBayesPosteriorMean α β a b k z =
      fun t : ℝ ↦ ((α + k) / (β + t), (a + k) / (a + k + (b + z))) := by rfl

/-- Pointwise evaluation of `geomBayesPosteriorMean`. -/
@[simp, grind =]
theorem geomBayesPosteriorMean_apply (α β a b : ℝ) (k z : ℕ) (t : ℝ) :
    geomBayesPosteriorMean α β a b k z t =
      ((α + k) / (β + t), (a + k) / (a + k + (b + z))) := by rfl

/-- The posterior mean pair of the joint Gamma–Beta posterior for `y : Fin k → ℕ` equals
`geomBayesPosteriorMean α β a b k (∑ i, y i) t`. -/
theorem integral_weighted_prod_eq_geomBayesPosteriorMean {α β a b t : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) {k : ℕ} (y : Fin k → ℕ) :
    (∫ q, q.1 ∂((gammaMeasure α β).prod (betaMeasure a b)).weighted
        (fun q : ℝ × ℝ ↦
          (poissonArrivalLikelihood t k q.1 * ∏ i : Fin k, (1 - q.2) ^ y i * q.2).toNNReal),
      ∫ q, q.2 ∂((gammaMeasure α β).prod (betaMeasure a b)).weighted
        (fun q : ℝ × ℝ ↦
          (poissonArrivalLikelihood t k q.1 * ∏ i : Fin k, (1 - q.2) ^ y i * q.2).toNNReal)) =
      geomBayesPosteriorMean α β a b k (∑ i : Fin k, y i) t := by
  rw [integral_weighted_prod_gammaMeasure_betaMeasure_geometric hα hβ ha hb ht y,
    geomBayesPosteriorMean_apply, Nat.cast_sum]
  ext <;> simp only
  congr 1
  ring

/-- For `0 < a` and `0 < b`, `paperBayesPointEstimate α β a b z k t` coincides with the exact
Beta–geometric posterior mean `geomBayesPosteriorMean α β a b k z t` if and only if the total
shock damage `z` equals the shock count `k`. -/
theorem paperBayesPointEstimate_eq_geomBayesPosteriorMean_iff {α β a b t : ℝ} (ha : 0 < a)
    (hb : 0 < b) (k z : ℕ) :
    paperBayesPointEstimate α β a b (z : ℝ) k t = geomBayesPosteriorMean α β a b k z t ↔
      z = k := by
  have hden_pos : 0 < a + (z : ℝ) + (b + (k : ℝ)) := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hz : (0 : ℝ) ≤ z := Nat.cast_nonneg z
    linarith
  have hden_eq : a + (k : ℝ) + (b + (z : ℝ)) = a + (z : ℝ) + (b + (k : ℝ)) := by ring
  simp only [paperBayesPointEstimate_apply, geomBayesPosteriorMean_apply, Prod.mk.injEq, true_and]
  rw [hden_eq, div_eq_div_iff hden_pos.ne' hden_pos.ne']
  constructor
  · intro h
    have hz_eq : (z : ℝ) = (k : ℝ) := by
      have h' := mul_right_cancel₀ hden_pos.ne' h
      linarith
    exact_mod_cast hz_eq
  · rintro rfl
    rfl

/-- Standing-assumption counterexample (`a = 1 > 0`, `b = 1 > 0`, `k = 1` shock of size `z = 2`)
demonstrating the Beta hyperparameter swap:
1. Weighting `betaMeasure 1 1` by the geometric PMF `(1 - p) ^ 2 * p` yields `betaMeasure 2 3`.
2. `betaMeasure 2 3 ≠ betaMeasure 3 2` (where `3 = a + z` and `2 = b + k`).
3. The exact posterior mean of `p` is `2 / 5`, whereas `(paperBayesPointEstimate 1 1 1 1 2 1 1).2`
   equals `3 / 5 ≠ 2 / 5`.
4. Under the natural-parameter conjugate prior on `ϕ ∈ (-∞, 0)` with `a₀ = 1 > 0`, `b₀ = 1 > 0`,
   pushing the updated `(1 + 2, 1 + 1)` posterior forward along `ϕ ↦ 1 - Real.exp ϕ` yields
   `betaMeasure 3 3` with mean `1 / 2 ≠ 3 / 5`. -/
theorem betaGeometric_posterior_swap_counterexample :
    (betaMeasure 1 1).weighted
        (fun p ↦ (∏ i : Fin 1, (1 - p) ^ (fun _ : Fin 1 ↦ 2) i * p).toNNReal) =
      betaMeasure 2 3 ∧
    betaMeasure 2 3 ≠ betaMeasure 3 2 ∧
    (∫ p, p ∂(betaMeasure 1 1).weighted
        (fun p ↦ (∏ i : Fin 1, (1 - p) ^ (fun _ : Fin 1 ↦ 2) i * p).toNNReal) = 2 / 5 ∧
      (paperBayesPointEstimate 1 1 1 1 2 1 1).2 = 3 / 5 ∧
      (2 / 5 : ℝ) ≠ 3 / 5) ∧
    ((((volume.restrict (Iio (0 : ℝ))).withDensity
        (fun ϕ ↦ ENNReal.ofReal (geomExpFamilyPriorDensity 1 1 ϕ / beta (1 + 1) 1))).weighted
        (fun ϕ ↦ (∏ i : Fin 1, natExpFamilyDensity (fun _ : ℕ ↦ 1) Nat.cast geomLogPartition ϕ
          ((fun _ : Fin 1 ↦ 2) i)).toNNReal)).map (fun ϕ ↦ 1 - Real.exp ϕ) =
      betaMeasure 3 3 ∧
      ∫ p, p ∂betaMeasure 3 3 = 1 / 2 ∧
      (1 / 2 : ℝ) ≠ 3 / 5) := by
  have hpost :
      (betaMeasure 1 1).weighted
          (fun p ↦ (∏ i : Fin 1, (1 - p) ^ (fun _ : Fin 1 ↦ 2) i * p).toNNReal) =
        betaMeasure 2 3 := by
    rw [weighted_betaMeasure_geometric one_pos one_pos (fun _ : Fin 1 ↦ 2)]
    congr 1 <;> norm_num
  have hmean23 : ∫ p, p ∂betaMeasure 2 3 = 2 / 5 := by
    rw [TauCeti.Probability.integral_id_betaMeasure (by norm_num) (by norm_num)]
    norm_num
  have hmean32 : ∫ p, p ∂betaMeasure 3 2 = 3 / 5 := by
    rw [TauCeti.Probability.integral_id_betaMeasure (by norm_num) (by norm_num)]
    norm_num
  have hne_meas : betaMeasure 2 3 ≠ betaMeasure 3 2 := by
    intro hEq
    have hc := congrArg (fun μ : Measure ℝ ↦ ∫ p, p ∂μ) hEq
    rw [hmean23, hmean32] at hc
    norm_num at hc
  have hmap33 :
      (((volume.restrict (Iio (0 : ℝ))).withDensity
          (fun ϕ ↦ ENNReal.ofReal (geomExpFamilyPriorDensity 1 1 ϕ / beta (1 + 1) 1))).weighted
          (fun ϕ ↦ (∏ i : Fin 1, natExpFamilyDensity (fun _ : ℕ ↦ 1) Nat.cast geomLogPartition ϕ
            ((fun _ : Fin 1 ↦ 2) i)).toNNReal)).map (fun ϕ ↦ 1 - Real.exp ϕ) =
        betaMeasure 3 3 := by
    rw [map_weighted_geomExpFamilyPriorDensity_eq_betaMeasure (a := 1) (b := 1) one_pos
      (by norm_num) (fun _ : Fin 1 ↦ 2)]
    congr 1 <;> norm_num
  have hmean33 : ∫ p, p ∂betaMeasure 3 3 = 1 / 2 := by
    rw [TauCeti.Probability.integral_id_betaMeasure (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hpost, hne_meas, ⟨?_, ?_, by norm_num⟩, ⟨hmap33, hmean33, by norm_num⟩⟩
  · rw [hpost, hmean23]
  · simp only [paperBayesPointEstimate_apply]
    norm_num

end BetaGeometricAndPointEstimates

end Papers.arxiv_2410_18246
