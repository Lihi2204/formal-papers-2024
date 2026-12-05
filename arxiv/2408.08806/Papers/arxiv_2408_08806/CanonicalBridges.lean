module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann McLatchie, Edwin Fong, David T.
   Frazier, Jeremias Knoblauch, "Predictive performance of power posteriors", arXiv:2408.08806,
   https://arxiv.org/abs/2408.08806. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2408_08806.NormalLocation
public import Papers.arxiv_2408_08806.RegressionAndBetaBinomial
public import TauCeti.Probability.Distributions.BetaBinomial.Basic
public import TauCeti.Probability.Distributions.StudentT.Basic

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.StudentT.Moments

/-!
# Canonical TauCeti and Mathlib Bridges for Concrete Paper Models

Self-contained bridge theorems under standard Lean axioms connecting the concrete statistical
models of McLatchie, Fong, Frazier, and Knoblauch (`arXiv:2408.08806`) to canonical `TauCeti`
and `Mathlib` probability distributions.

## Main declarations

* `Papers.arxiv_2408_08806.normalLocationLikelihood_le_sampleMean`: unique maximization of both
  the Gaussian location likelihood and log-likelihood at `sampleMean y`.
* `Papers.arxiv_2408_08806.predictiveDensity_gaussianReal_normalLocation`,
  `Papers.arxiv_2408_08806.normalLocationLooElpd_apply`: pointwise `predictiveDensity` identity
  for conjugate Gaussian updates and evaluation of `normalLocationLooElpd` via leave-one-out
  `powerPosterior` predictives.
* `Papers.arxiv_2408_08806.studentTMeasure_ne_gaussianReal`,
  `Papers.arxiv_2408_08806.normalLocation_studentT10_misspecified_floor`: non-Gaussianity of
  `TauCeti.Probability.studentTMeasure ν` for all `0 < ν` and uniform-over-`τ` total-variation
  separation floor under i.i.d. `Student-t(10)` data.
* `Papers.arxiv_2408_08806.linRegOutlierTarget_concrete_misspecified`: non-Gaussianity and
  strictly positive total-variation distance from every `gaussianReal μ v` for the concrete
  5-dimensional outlier-contaminated linear-regression target.
* `Papers.arxiv_2408_08806.predictiveMeasure_betaMeasure_map_toNat_eq_betaBinomialMeasure`,
  `Papers.arxiv_2408_08806.predictiveMeasure_temperedBeta_map_toNat_eq_betaBinomialMeasure`,
  `Papers.arxiv_2408_08806.betaBinomialLooElpd_eq_betaBinomialMeasure`: `Bool.toNat`
  pushforward and leave-one-out ELPD bridges identifying the Beta-Bernoulli posterior predictive
  with `TauCeti.Probability.betaBinomialMeasure 1`.

## Source correspondence

* `tex/body.tex` (`arXiv:2408.08806`):
  Section 2.1 (`\hat{\theta}_n = \arg\max_\theta \log f_\theta(y)`, line 28) and Section 2.2
  (normal location example).
* `tex/supp.tex` (`arXiv:2408.08806`):
  Appendix B.1 (`eq:normal-elpd`, lines 397–407), Appendix B.2
  (`sec:misspecified-normal-location-supp`, lines 429–443), Appendix B.4 (outlier linear regression
  target, lines 456–464), and Appendix B.5 (Beta-Binomial(1) posterior predictive and LOO ELPD,
  lines 527–550).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_08806

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### 1. Normal Location MLE Optimality -/

section NormalLocationMLE

private lemma sum_sq_sub_eq_bridge {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ) (θ : ℝ) :
    ∑ i : Fin n, (y i - θ) ^ 2 =
      (n : ℝ) * (θ - sampleMean y) ^ 2 + ∑ i : Fin n, (y i - sampleMean y) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn).ne'
  have hsum_y : ∑ i : Fin n, y i = (n : ℝ) * sampleMean y := by
    rw [sampleMean_def, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
  have hdev : ∑ i : Fin n, (y i - sampleMean y) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsum_y, sub_self]
  have hexp : ∑ i : Fin n, (y i - θ) ^ 2 =
      ∑ i : Fin n, ((y i - sampleMean y) ^ 2 + 2 * (y i - sampleMean y) * (sampleMean y - θ) +
        (sampleMean y - θ) ^ 2) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hcross : ∑ i : Fin n, 2 * (y i - sampleMean y) * (sampleMean y - θ) = 0 := by
    rw [show (fun i : Fin n ↦ 2 * (y i - sampleMean y) * (sampleMean y - θ)) =
      fun i ↦ (2 * (sampleMean y - θ)) * (y i - sampleMean y) from funext fun _ ↦ by ring,
      ← Finset.mul_sum, hdev, mul_zero]
  rw [hcross, add_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

private lemma sum_log_gaussianPDFReal_eq {n : ℕ} (y : Fin n → ℝ) {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    ∑ i : Fin n, Real.log (gaussianPDFReal θ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (y i)) =
      (n : ℝ) * Real.log ((√(2 * Real.pi * σ ^ 2))⁻¹) -
        (2 * σ ^ 2)⁻¹ * ∑ i : Fin n, (y i - θ) ^ 2 := by
  have hterm : ∀ i : Fin n,
      Real.log (gaussianPDFReal θ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (y i)) =
        Real.log ((√(2 * Real.pi * σ ^ 2))⁻¹) - (2 * σ ^ 2)⁻¹ * (y i - θ) ^ 2 := fun i ↦ by
    rw [gaussianPDFReal_def]; dsimp only [NNReal.coe_mk]
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]

/-- For `1 ≤ n` and `0 < σ`, `sampleMean y` uniquely maximizes both the Gaussian location
likelihood and log-likelihood. -/
theorem normalLocationLikelihood_le_sampleMean {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ)
    {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    normalLocationLikelihood y σ θ ≤ normalLocationLikelihood y σ (sampleMean y) ∧
      (θ ≠ sampleMean y →
        normalLocationLikelihood y σ θ < normalLocationLikelihood y σ (sampleMean y)) ∧
      ∑ i : Fin n, Real.log (gaussianPDFReal θ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (y i)) ≤
        ∑ i : Fin n,
          Real.log (gaussianPDFReal (sampleMean y) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (y i)) ∧
      (θ ≠ sampleMean y →
        ∑ i : Fin n, Real.log (gaussianPDFReal θ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (y i)) <
          ∑ i : Fin n,
            Real.log
              (gaussianPDFReal (sampleMean y) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (y i))) := by
  set v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hv : v ≠ 0 := fun h ↦ hσ.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_le : ∑ i : Fin n, Real.log (gaussianPDFReal θ v (y i)) ≤
      ∑ i : Fin n, Real.log (gaussianPDFReal (sampleMean y) v (y i)) := by
    rw [sum_log_gaussianPDFReal_eq y hσ θ, sum_log_gaussianPDFReal_eq y hσ (sampleMean y),
      sum_sq_sub_eq_bridge hn y θ]
    have hnn : 0 ≤ (2 * σ ^ 2)⁻¹ * ((n : ℝ) * (θ - sampleMean y) ^ 2) := by positivity
    linarith
  have hlog_lt : θ ≠ sampleMean y →
      ∑ i : Fin n, Real.log (gaussianPDFReal θ v (y i)) <
        ∑ i : Fin n, Real.log (gaussianPDFReal (sampleMean y) v (y i)) := fun hne ↦ by
    rw [sum_log_gaussianPDFReal_eq y hσ θ, sum_log_gaussianPDFReal_eq y hσ (sampleMean y),
      sum_sq_sub_eq_bridge hn y θ]
    have hne0 : θ - sampleMean y ≠ 0 := sub_ne_zero.mpr hne
    have hpos : 0 < (2 * σ ^ 2)⁻¹ * ((n : ℝ) * (θ - sampleMean y) ^ 2) := by positivity
    linarith
  have hL_pos : ∀ θ' : ℝ, 0 < normalLocationLikelihood y σ θ' := fun θ' ↦ by
    rw [normalLocationLikelihood_apply]
    exact Finset.prod_pos fun i _ ↦ gaussianPDFReal_pos θ' v (y i) hv
  have hL_log : ∀ θ' : ℝ, Real.log (normalLocationLikelihood y σ θ') =
      ∑ i : Fin n, Real.log (gaussianPDFReal θ' v (y i)) := fun θ' ↦ by
    rw [normalLocationLikelihood_apply]
    exact Real.log_prod fun i _ ↦ (gaussianPDFReal_pos θ' v (y i) hv).ne'
  refine ⟨?_, ?_, hlog_le, hlog_lt⟩
  · rw [← Real.log_le_log_iff (hL_pos θ) (hL_pos (sampleMean y)), hL_log θ,
      hL_log (sampleMean y)]
    exact hlog_le
  · intro hne
    rw [← Real.log_lt_log_iff (hL_pos θ) (hL_pos (sampleMean y)), hL_log θ,
      hL_log (sampleMean y)]
    exact hlog_lt hne

end NormalLocationMLE

/-! ### 2. Normal Location Pointwise Predictive Density and LOO ELPD -/

section NormalLocationPointwiseAndLOO

/-- Pointwise companion to `predictiveMeasure_gaussianReal_normalLocation`. -/
theorem predictiveDensity_gaussianReal_normalLocation (μ_n : ℝ) (v_n : ℝ≥0) {σ : ℝ}
    (hσ : 0 < σ) (y : ℝ) :
    predictiveDensity
        (fun θ ↦ gaussianPDFReal θ (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
        (gaussianReal μ_n v_n) y =
      gaussianPDFReal μ_n (NNReal.mk (σ ^ 2) (sq_nonneg σ) + v_n) y := by
  set v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  set vPred : ℝ≥0 := v + v_n
  have hvPred : vPred ≠ 0 := fun h ↦ by
    have h0 : σ ^ 2 + (v_n : ℝ) = 0 := congrArg NNReal.toReal h
    linarith [sq_pos_of_pos hσ, v_n.coe_nonneg]
  have hmeas_eq := predictiveMeasure_gaussianReal_normalLocation μ_n v_n hσ
  rw [predictiveMeasure_def, gaussianReal_of_var_ne_zero _ hvPred] at hmeas_eq
  have hcont_lhs : Continuous (predictiveDensity (fun θ ↦ gaussianPDFReal θ v)
      (gaussianReal μ_n v_n)) := by
    rw [predictiveDensity_def]
    refine continuous_of_dominated
      (bound := fun _ ↦ (√(2 * Real.pi * (v : ℝ)))⁻¹) ?_ ?_ (integrable_const _) ?_
    · intro _
      exact (by simp only [gaussianPDFReal_def]; fun_prop : Measurable _).aestronglyMeasurable
    · intro _; refine ae_of_all _ fun _ ↦ ?_
      rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal_def]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    · refine ae_of_all _ fun _ ↦ by simp only [gaussianPDFReal_def]; fun_prop
  have hcont_rhs : Continuous (gaussianPDFReal μ_n vPred) := by
    simp only [gaussianPDFReal_def]; fun_prop
  exact congrFun (MeasureTheory.continuous_eq_of_withDensity_ofReal_eq hcont_lhs hcont_rhs
    (fun _ ↦ predictiveDensity_nonneg _ fun _ ↦ gaussianPDFReal_nonneg _ _ _)
    (gaussianPDFReal_nonneg _ _) hmeas_eq) y

private lemma normalLocationLooVar_eq_posteriorVar (n : ℕ) (τ σ : ℝ) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) :
    normalLocationLooVar (n + 2) τ σ σ₀ = normalLocationPosteriorVar (n + 1) τ σ σ₀ := by
  let y0 : Fin (n + 2) → ℝ := fun _ ↦ 0
  have hdiff := congrArg₂ (· - ·)
    (normalLocationLooMean_eq_succAbove y0 (σ₀ ^ 2) σ₀ σ τ 0)
    (normalLocationLooMean_eq_succAbove y0 0 σ₀ σ τ 0)
  rw [normalLocationLooMean_def, normalLocationLooMean_def,
    normalLocationPosteriorMean_def, normalLocationPosteriorMean_def] at hdiff
  have hσ₀2 : σ₀ ^ 2 ≠ 0 := pow_ne_zero 2 hσ₀.ne'
  have hlhs :
      normalLocationLooVar (n + 2) τ σ σ₀ *
          (σ₀ ^ 2 / σ₀ ^ 2 +
            ((n + 2 - 1 : ℕ) : ℝ) * τ * normalLocationLooSampleMean y0 0 / σ ^ 2) -
        normalLocationLooVar (n + 2) τ σ σ₀ *
          (0 / σ₀ ^ 2 +
            ((n + 2 - 1 : ℕ) : ℝ) * τ * normalLocationLooSampleMean y0 0 / σ ^ 2) =
      normalLocationLooVar (n + 2) τ σ σ₀ := by
    rw [div_self hσ₀2, zero_div, zero_add]; ring
  let ySub : Fin (n + 1) → ℝ := fun j ↦ y0 ((0 : Fin (n + 2)).succAbove j)
  have hrhs :
      normalLocationPosteriorVar (n + 1) τ σ σ₀ *
          (σ₀ ^ 2 / σ₀ ^ 2 + ((n + 1 : ℕ) : ℝ) * τ * sampleMean ySub / σ ^ 2) -
        normalLocationPosteriorVar (n + 1) τ σ σ₀ *
          (0 / σ₀ ^ 2 + ((n + 1 : ℕ) : ℝ) * τ * sampleMean ySub / σ ^ 2) =
      normalLocationPosteriorVar (n + 1) τ σ σ₀ := by
    rw [div_self hσ₀2, zero_div, zero_add]; ring
  change normalLocationLooVar (n + 2) τ σ σ₀ * _ -
      normalLocationLooVar (n + 2) τ σ σ₀ * _ =
    normalLocationPosteriorVar (n + 1) τ σ σ₀ *
        (σ₀ ^ 2 / σ₀ ^ 2 + ((n + 1 : ℕ) : ℝ) * τ * sampleMean ySub / σ ^ 2) -
      normalLocationPosteriorVar (n + 1) τ σ σ₀ *
        (0 / σ₀ ^ 2 + ((n + 1 : ℕ) : ℝ) * τ * sampleMean ySub / σ ^ 2) at hdiff
  rwa [hlhs, hrhs] at hdiff

/-- Evaluation of `normalLocationLooElpd` via the leave-one-out `powerPosterior` and
`predictiveDensity`. -/
theorem normalLocationLooElpd_apply {n : ℕ} (y : Fin (n + 2) → ℝ) (μ₀ : ℝ)
    {σ₀ σ τ : ℝ} (hσ₀ : 0 < σ₀) (hσ : 0 < σ) (hτ : 0 ≤ τ) :
    normalLocationLooElpd y μ₀ σ₀ σ τ =
      ((n + 2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 2),
        Real.log (predictiveDensity
          (fun θ ↦ gaussianPDFReal θ (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
          (powerPosterior (gaussianReal μ₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))) τ
            (normalLocationLikelihood (fun j : Fin (n + 1) ↦ y (i.succAbove j)) σ))
          (y i)) := by
  rw [normalLocationLooElpd_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
  rw [powerPosterior_normalLocation_eq_gaussianReal hn1 (fun j ↦ y (i.succAbove j)) μ₀ hσ₀ hσ hτ,
    predictiveDensity_gaussianReal_normalLocation _ _ hσ (y i),
    normalLocationLooMean_eq_succAbove y μ₀ σ₀ σ τ i]
  congr 2
  ext
  have hvar := normalLocationLooVar_eq_posteriorVar n τ σ hσ₀
  have hv_nn : 0 ≤ σ ^ 2 + normalLocationLooVar (n + 2) τ σ σ₀ := by
    rw [hvar]
    exact add_nonneg (sq_nonneg σ) (normalLocationPosteriorVar_pos (n + 1) hτ σ hσ₀.ne').le
  rw [Real.coe_toNNReal _ hv_nn, hvar, NNReal.coe_add]
  rfl

end NormalLocationPointwiseAndLOO

/-! ### 3. Student-t Non-Gaussianity and Misspecified Normal Location Floor -/

section StudentTMisspecification

/-- Every nondegenerate Student-t distribution differs from every real Gaussian measure. -/
theorem studentTMeasure_ne_gaussianReal {ν : ℝ} (hν : 0 < ν) (θ : ℝ) (v : ℝ≥0) :
    TauCeti.Probability.studentTMeasure ν ≠ gaussianReal θ v := by
  intro heq
  have hint : Integrable (fun x : ℝ ↦ Real.exp (1 * x)) (gaussianReal θ v) :=
    integrable_exp_mul_gaussianReal 1
  rw [← heq] at hint
  exact TauCeti.Probability.not_integrable_exp_mul_id_studentTMeasure hν one_ne_zero hint

private lemma sampleMean_sq_moments_pi_studentT10 (n : ℕ) :
    Integrable (fun y : Fin n → ℝ ↦ sampleMean y ^ 2)
        (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.studentTMeasure 10) ∧
      (1 ≤ n →
        ∫ y : Fin n → ℝ, sampleMean y ^ 2 ∂(Measure.pi fun _ : Fin n ↦
          TauCeti.Probability.studentTMeasure 10) = (5 / 4 : ℝ) * (n : ℝ)⁻¹) := by
  let qStar : Measure ℝ := TauCeti.Probability.studentTMeasure 10
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ qStar
  have : IsProbabilityMeasure qStar :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure (by norm_num)
  have hmem_q : MemLp id 2 qStar := by
    simpa using (TauCeti.Probability.memLp_id_natCast_studentTMeasure_iff (by norm_num) 2).mpr
      (by norm_num)
  have hsum_mem : MemLp (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i) 2 P :=
    memLp_finsetSum Finset.univ (p := (2 : ℝ≥0∞)) fun i _ ↦
      hmem_q.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ qStar) i)
  have hsm_int : Integrable (fun y : Fin n → ℝ ↦ sampleMean y ^ 2) P := by
    have hsm : MemLp (fun y : Fin n → ℝ ↦ sampleMean y) 2 P := by
      rw [show (fun y : Fin n → ℝ ↦ sampleMean y) = (n : ℝ)⁻¹ • fun y ↦ ∑ i : Fin n, y i from
        funext fun y ↦ by rw [sampleMean_def, Pi.smul_apply, smul_eq_mul]]
      exact hsum_mem.const_smul _
    exact hsm.integrable_sq
  refine ⟨hsm_int, fun hn ↦ ?_⟩
  have hmean_q : ∫ x, x ∂qStar = 0 := TauCeti.Probability.integral_id_studentTMeasure 10
  have hvar_q : Var[id; qStar] = 5 / 4 := by
    simpa [show (10 : ℝ) / (10 - 2) = 5 / 4 by norm_num] using
      TauCeti.Probability.variance_id_studentTMeasure (by norm_num : (2 : ℝ) < 10)
  have hsq_q : ∫ x, x ^ 2 ∂qStar = 5 / 4 := by
    have hve := variance_eq_sub hmem_q
    simp only [id_eq, Pi.pow_apply, hmean_q, hvar_q, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero] at hve
    exact hve.symm
  have hind : iIndepFun (fun (i : Fin n) (y : Fin n → ℝ) ↦ y i) P :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hmem : ∀ i : Fin n, MemLp (fun y : Fin n → ℝ ↦ y i) 2 P := fun i ↦
    hmem_q.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ qStar) i)
  have hint_sq : ∀ i : Fin n, Integrable (fun y : Fin n → ℝ ↦ y i ^ 2) P :=
    fun i ↦ (hmem i).integrable_sq
  have hmean0 : ∀ i : Fin n, ∫ y : Fin n → ℝ, y i ∂P = 0 := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ qStar) i
    have hcomp : ∫ y : Fin n → ℝ, y i ∂P = ∫ x : ℝ, x ∂(Measure.map (Function.eval i) P) :=
      (integral_map (measurable_pi_apply i).aemeasurable
        measurable_id.aestronglyMeasurable (μ := P)).symm
    rw [hcomp, hmp.map_eq, hmean_q]
  have hdiag : ∀ i : Fin n, ∫ y : Fin n → ℝ, y i ^ 2 ∂P = 5 / 4 := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ qStar) i
    have hcomp : ∫ y : Fin n → ℝ, y i ^ 2 ∂P =
        ∫ x : ℝ, x ^ 2 ∂(Measure.map (Function.eval i) P) :=
      (integral_map (measurable_pi_apply i).aemeasurable
        ((continuous_pow 2).measurable.aestronglyMeasurable) (μ := P)).symm
    rw [hcomp, hmp.map_eq, hsq_q]
  have hcross : ∀ i j : Fin n, i ≠ j → Integrable (fun y : Fin n → ℝ ↦ y i * y j) P ∧
      ∫ y : Fin n → ℝ, y i * y j ∂P = 0 := fun i j hij ↦ by
    have hmul := ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral
      (μ := P) (X := fun y : Fin n → ℝ ↦ y i) (Y := fun y : Fin n → ℝ ↦ y j)
      (hind.indepFun hij) ((hmem i).integrable one_le_two).aestronglyMeasurable
      ((hmem j).integrable one_le_two).aestronglyMeasurable
    rw [hmean0 i, hmean0 j, mul_zero] at hmul
    exact ⟨(hmem i).integrable_mul (hmem j), hmul⟩
  have hint_double : ∫ y : Fin n → ℝ, (∑ i : Fin n, ∑ j : Fin n, y i * y j) ∂P =
      (5 / 4 : ℝ) * (n : ℝ) := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ by
      by_cases hij : i = j
      · subst hij; simpa only [sq] using hint_sq i
      · exact (hcross i j hij).1]
    have hinner : ∀ i : Fin n, (∫ y : Fin n → ℝ, ∑ j : Fin n, y i * y j ∂P) = 5 / 4 := fun i ↦ by
      rw [integral_finsetSum _ fun j _ ↦ by
        by_cases hij : i = j
        · subst hij; simpa only [sq] using hint_sq i
        · exact (hcross i j hij).1]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hother : ∑ j ∈ Finset.univ.erase i, ∫ y : Fin n → ℝ, y i * y j ∂P = 0 :=
        Finset.sum_eq_zero fun j hj ↦ (hcross i j (Finset.ne_of_mem_erase hj).symm).2
      rw [hother, add_zero]; simpa only [sq] using hdiag i
    simp [hinner, mul_comm]
  have hsm_sq : (fun y : Fin n → ℝ ↦ sampleMean y ^ 2) =
      fun y ↦ ((n : ℝ)⁻¹) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, y i * y j := by
    ext y; rw [sampleMean_def, mul_pow, sq (∑ i : Fin n, y i), Finset.sum_mul_sum]
  rw [hsm_sq, integral_const_mul, hint_double]
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn).ne'
  field_simp [hn_ne]

/-- Under i.i.d. `Student-t(10)` observations, the tempered normal-location predictive stays
uniformly separated from `qStar` in TV over every compact positive temperature interval
`[τMin, τMax]` with probability tending to `1`. -/
theorem normalLocation_studentT10_misspecified_floor {μ₀ σ₀ τMin τMax : ℝ}
    (hσ₀ : 0 < σ₀) (hτMin : 0 < τMin) (hτ_le : τMin ≤ τMax) :
    let qStar := TauCeti.Probability.studentTMeasure 10
    let P := fun n : ℕ ↦ Measure.pi fun _ : Fin n ↦ qStar
    let pPost := fun n τ (y : Fin n → ℝ) ↦ predictiveMeasure (volume : Measure ℝ)
      (fun θ ↦ gaussianPDFReal θ (NNReal.mk (1 ^ 2) (sq_nonneg 1)))
      (powerPosterior (gaussianReal μ₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))) τ
        (normalLocationLikelihood y 1))
    0 < predictiveTvDist qStar (gaussianReal 0 1) ∧
      Tendsto (fun n : ℕ ↦ (P n).real {y : Fin n → ℝ |
        ∀ τ ∈ Icc τMin τMax,
          (1 / 2 : ℝ) * predictiveTvDist qStar (gaussianReal 0 1) ≤
            predictiveTvDist qStar (pPost n τ y)}) atTop (nhds 1) := by
  intro qStar P pPost
  have : (Icc τMin τMax).Nonempty := ⟨τMin, le_rfl, hτ_le⟩
  have : IsProbabilityMeasure qStar :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure (by norm_num)
  have hne : qStar ≠ gaussianReal 0 1 := studentTMeasure_ne_gaussianReal (by norm_num) 0 1
  set δ₀ : ℝ := predictiveTvDist qStar (gaussianReal 0 1)
  have hδ₀ : 0 < δ₀ := lt_of_le_of_ne (predictiveTvDist_nonneg _ _) fun h0 ↦
    hne ((predictiveTvDist_eq_zero_iff).mp h0.symm)
  refine ⟨hδ₀, ?_⟩
  let r : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(1 / 4 : ℝ))
  let E : ∀ n : ℕ, Set (Fin n → ℝ) := fun n ↦ {y | |sampleMean y| ≤ r n}
  let V : ℕ → ℝ := fun n ↦ ((n : ℝ) * τMin)⁻¹
  let M : ℕ → ℝ := fun n ↦ ((n : ℝ) * τMin)⁻¹ * (|μ₀| / σ₀ ^ 2) + r n
  let B : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) * Real.log (1 + V n) + (1 + (M n) ^ 2) / 2 - (1 / 2 : ℝ)
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr_lim : Tendsto r atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hnat
  have hV_lim : Tendsto V atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (hnat.atTop_mul_const hτMin)
  have hM_lim : Tendsto M atTop (nhds 0) := by
    simpa using (hV_lim.mul_const (|μ₀| / σ₀ ^ 2)).add hr_lim
  have hB_lim : Tendsto B atTop (nhds 0) := by
    have hlog : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * Real.log (1 + V n)) atTop (nhds 0) := by
      have h1 := ((Real.continuousAt_log one_ne_zero).tendsto.comp
        (by simpa using tendsto_const_nhds.add hV_lim)).const_mul (1 / 2 : ℝ)
      simpa using h1
    have hsq : Tendsto (fun n : ℕ ↦ (1 + (M n) ^ 2) / 2) atTop (nhds (1 / 2 : ℝ)) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add
        (by simpa using hM_lim.pow 2)).div_const (2 : ℝ)
      simpa using h1
    simpa [B] using (hlog.add hsq).sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))
  have hPE_lim : Tendsto (fun n : ℕ ↦ (P n).real (E n)) atTop (nhds 1) := by
    have hE_meas : ∀ n : ℕ, MeasurableSet (E n) := fun n ↦ by
      have hsm_meas : Measurable (fun y : Fin n → ℝ ↦ sampleMean y) := by
        rw [show (fun y : Fin n → ℝ ↦ sampleMean y) = fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, y i
          from funext sampleMean_def]
        fun_prop
      exact measurableSet_le (continuous_abs.measurable.comp hsm_meas) measurable_const
    have hcompl : ∀ n : ℕ, 1 ≤ n → (P n).real (E n)ᶜ ≤ (5 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
      fun n hn ↦ by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hr_pos : 0 < r n := Real.rpow_pos_of_pos hn_pos _
        have hpt : ∀ᵐ y ∂(P n).restrict (E n)ᶜ, (r n) ^ 2 ≤ sampleMean y ^ 2 := by
          filter_upwards [ae_restrict_mem (hE_meas n).compl] with y hy
          have hlt : r n < |sampleMean y| := lt_of_not_ge hy
          simpa [sq_abs] using pow_le_pow_left₀ hr_pos.le hlt.le 2
        have ⟨hint, hmoment⟩ := sampleMean_sq_moments_pi_studentT10 n
        have hset : (P n).real (E n)ᶜ * (r n) ^ 2 ≤ ∫ y, sampleMean y ^ 2 ∂(P n) :=
          calc (P n).real (E n)ᶜ * (r n) ^ 2
              = ∫ _ in (E n)ᶜ, (r n) ^ 2 ∂(P n) := by rw [setIntegral_const, smul_eq_mul]
            _ ≤ ∫ y in (E n)ᶜ, sampleMean y ^ 2 ∂(P n) :=
                integral_mono_ae (integrable_const _) hint.integrableOn hpt
            _ ≤ ∫ y, sampleMean y ^ 2 ∂(P n) :=
                setIntegral_le_integral hint (ae_of_all _ fun _ ↦ sq_nonneg _)
        rw [hmoment hn] at hset
        have hr_sq : r n ^ 2 = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
        rw [hr_sq] at hset
        have hdiv := (le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mpr hset
        have hpow_eq : (5 / 4 : ℝ) * (n : ℝ)⁻¹ / (n : ℝ) ^ (-(1 / 2 : ℝ)) =
            (5 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [mul_div_assoc, ← Real.rpow_neg_one, ← Real.rpow_sub hn_pos]; congr 2; norm_num
        rwa [hpow_eq] at hdiv
    have hupper : Tendsto (fun n : ℕ ↦ 1 - (5 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop
        (nhds 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ (5 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (nhds 0) := by
        simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hnat).const_mul
          (5 / 4 : ℝ)
      simpa using tendsto_const_nhds.sub h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hupper tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hc := hcompl n hn
      rw [measureReal_compl (hE_meas n), probReal_univ] at hc
      linarith
    · exact Eventually.of_forall fun n ↦ by simp
  have hev_sub : ∀ᶠ n : ℕ in atTop,
      E n ⊆ {y : Fin n → ℝ | ∀ τ ∈ Icc τMin τMax,
        (1 / 2 : ℝ) * δ₀ ≤ predictiveTvDist qStar (pPost n τ y)} := by
    have hB_ev : ∀ᶠ n : ℕ in atTop, B n ≤ (1 / 2 : ℝ) * δ₀ ^ 2 :=
      hB_lim.eventually (ge_mem_nhds (by positivity : 0 < (1 / 2 : ℝ) * δ₀ ^ 2))
    filter_upwards [eventually_ge_atTop 1, hB_ev] with n hn hBn y hy τ hτ
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hτ_pos : 0 < τ := lt_of_lt_of_le hτMin hτ.1
    set σn2 : ℝ := normalLocationPosteriorVar n τ 1 σ₀
    set μ_n : ℝ := normalLocationPosteriorMean y μ₀ σ₀ 1 τ
    have hv_pos : 0 < σn2 := normalLocationPosteriorVar_pos n hτ_pos.le 1 hσ₀.ne'
    set vPred : ℝ≥0 := NNReal.mk (1 ^ 2 + σn2) (add_nonneg (sq_nonneg 1) hv_pos.le)
    have hvPred : vPred ≠ 0 := fun h ↦ by
      have h0 : 1 ^ 2 + σn2 = 0 := congrArg NNReal.toReal h
      linarith
    have hp_eq : pPost n τ y = gaussianReal μ_n vPred :=
      predictiveMeasure_powerPosterior_normalLocation hn y μ₀ hσ₀ zero_lt_one hτ_pos.le
    have hσn2_le : σn2 ≤ V n := by
      dsimp [σn2]; rw [normalLocationPosteriorVar_def]
      refine inv_anti₀ (mul_pos hn_pos hτMin) ?_
      have h1 : (n : ℝ) * τMin ≤ (n : ℝ) * τ / 1 ^ 2 := by
        rw [one_pow, div_one]; exact mul_le_mul_of_nonneg_left hτ.1 hn_pos.le
      linarith [show (0 : ℝ) < 1 / σ₀ ^ 2 by positivity]
    have hμn_le : |μ_n| ≤ M n := by
      have hμ_decomp : μ_n = σn2 * (μ₀ / σ₀ ^ 2) + (σn2 * ((n : ℝ) * τ)) * sampleMean y := by
        dsimp [μ_n]; rw [normalLocationPosteriorMean_def, one_pow, div_one]; ring
      have hterm1 : |σn2 * (μ₀ / σ₀ ^ 2)| ≤ V n * (|μ₀| / σ₀ ^ 2) := by
        rw [abs_mul, abs_of_pos hv_pos, abs_div, abs_of_pos (sq_pos_of_pos hσ₀)]
        exact mul_le_mul_of_nonneg_right hσn2_le (div_nonneg (abs_nonneg _) (sq_nonneg _))
      have hw_nn : 0 ≤ σn2 * ((n : ℝ) * τ) := mul_nonneg hv_pos.le (mul_nonneg hn_pos.le hτ_pos.le)
      have hw_le1 : σn2 * ((n : ℝ) * τ) ≤ 1 := by
        have hden : 0 < (n : ℝ) * τ + 1 / σ₀ ^ 2 := by positivity
        have hσ_eq : σn2 = ((n : ℝ) * τ + 1 / σ₀ ^ 2)⁻¹ := by
          dsimp [σn2]; rw [normalLocationPosteriorVar_def, one_pow, div_one]
        rw [hσ_eq, inv_mul_eq_div]
        exact div_le_one_of_le₀ (by linarith [show (0 : ℝ) < 1 / σ₀ ^ 2 by positivity]) hden.le
      have hterm2 : |(σn2 * ((n : ℝ) * τ)) * sampleMean y| ≤ r n := by
        rw [abs_mul, abs_of_nonneg hw_nn]
        exact (mul_le_mul hw_le1 hy (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      rw [hμ_decomp]
      exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    have hkl_le : (InformationTheory.klDiv (gaussianReal 0 1) (gaussianReal μ_n vPred)).toReal ≤
        B n := by
      rw [InformationTheory.toReal_klDiv_gaussianReal 0 μ_n one_ne_zero hvPred]
      simp only [vPred, NNReal.coe_mk, NNReal.coe_one, one_pow, div_one, zero_sub, neg_sq]
      have hlog_le : Real.log (1 + σn2) ≤ Real.log (1 + V n) :=
        Real.log_le_log (by linarith) (by linarith)
      have hμ_sq : μ_n ^ 2 ≤ M n ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg μ_n) hμn_le 2
      have hfrac : (1 + μ_n ^ 2) / (1 + σn2) ≤ 1 + M n ^ 2 :=
        (div_le_self (by positivity) (by linarith)).trans (by linarith)
      dsimp [B]; linarith
    have hpinsker := TauCeti.etvDist_sq_le_two_mul_klDiv
      (μ := gaussianReal 0 1) (ν := gaussianReal μ_n vPred)
    rw [← ofReal_tvDist] at hpinsker
    have hne_top :
        (2 : ℝ≥0∞) * InformationTheory.klDiv (gaussianReal 0 1) (gaussianReal μ_n vPred) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top
        (InformationTheory.klDiv_gaussianReal_ne_top one_ne_zero hvPred)
    have hto := ENNReal.toReal_mono hne_top hpinsker
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal tvDist_nonneg,
      ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hto
    have htv_sq : predictiveTvDist (gaussianReal 0 1) (gaussianReal μ_n vPred) ^ 2 ≤
        ((1 / 2 : ℝ) * δ₀) ^ 2 := by
      rw [predictiveTvDist_def, mul_pow]
      have h1 : (1 / 2 : ℝ) *
            (InformationTheory.klDiv (gaussianReal 0 1) (gaussianReal μ_n vPred)).toReal ≤
          ((1 / 2 : ℝ) * δ₀) ^ 2 := by linarith
      linarith
    have htv_le : predictiveTvDist (gaussianReal 0 1) (gaussianReal μ_n vPred) ≤
        (1 / 2 : ℝ) * δ₀ := by
      have hpt := Real.sqrt_le_sqrt htv_sq
      rwa [Real.sqrt_sq (predictiveTvDist_nonneg _ _), Real.sqrt_sq (by positivity)] at hpt
    have htri := predictiveTvDist_triangle qStar (gaussianReal μ_n vPred) (gaussianReal 0 1)
    rw [predictiveTvDist_comm (gaussianReal μ_n vPred) (gaussianReal 0 1)] at htri
    rw [hp_eq]
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hPE_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [hev_sub] with n hn_sub; exact measureReal_mono hn_sub
  · exact Eventually.of_forall fun _ ↦ by simp

end StudentTMisspecification

/-! ### 4. Concrete Misspecified Outlier Linear Regression Target -/

section ConcreteOutlierTarget

/-- The 5-dimensional outlier-contaminated linear-regression mixture target with parameters
$\beta^\star = (0.1, 0.1, 0.1, 0.1, 0)$, $\epsilon = 1/2$, $\delta = \sqrt{0.01}$, and $\sigma^\star
= 1$ at $x = (0, 0, 0, 0, 1)$ is non-Gaussian and strictly separated in total variation from every
`gaussianReal μ v`. -/
theorem linRegOutlierTarget_concrete_misspecified :
    let βStar : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![1 / 10, 1 / 10, 1 / 10, 1 / 10, 0]
    let ε : unitInterval := ⟨1 / 2, by norm_num⟩
    let δ : ℝ := √(1 / 100 : ℝ)
    let x : Fin 5 → ℝ := ![0, 0, 0, 0, 1]
    x ≠ 0 ∧
      δ = (1 / 10 : ℝ) ∧
      linRegOutlierTargetDensity ε x βStar 1 δ 0 = (11 / 2 : ℝ) * (√(2 * Real.pi))⁻¹ ∧
      (∀ (μ : ℝ) (v : ℝ≥0), linRegOutlierTarget ε x βStar 1 δ ≠ gaussianReal μ v) ∧
      (∀ (μ : ℝ) (v : ℝ≥0),
        0 < predictiveTvDist (linRegOutlierTarget ε x βStar 1 δ) (gaussianReal μ v)) := by
  intro βStar ε δ x
  have hx : x ≠ 0 := by
    intro h; have h4 : x 4 = 0 := by rw [h]; rfl
    norm_num [x] at h4
  have hδ : δ = (1 / 10 : ℝ) := by
    dsimp [δ]; rw [show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdot : dotProduct x βStar.ofLp = 0 := by
    simp [x, βStar, dotProduct, Fin.sum_univ_five]
  have hdens : ∀ y : ℝ, linRegOutlierTargetDensity ε x βStar 1 δ y =
      (√(2 * Real.pi))⁻¹ *
        ((1 / 2 : ℝ) * Real.exp (-y ^ 2 / 2) + 5 * Real.exp (-50 * y ^ 2)) := fun y ↦ by
    rw [linRegOutlierTargetDensity_apply, hdot, hδ]
    simp only [ε, gaussianPDFReal_def, NNReal.coe_mk, sub_zero, one_pow, mul_one]
    have hsqrt : √(2 * Real.pi * (1 / 10 : ℝ) ^ 2) = √(2 * Real.pi) * (1 / 10 : ℝ) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hexp2 : -y ^ 2 / (2 * (1 / 10 : ℝ) ^ 2) = -50 * y ^ 2 := by ring
    rw [hsqrt, hexp2]
    have hpi : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hpi]; ring
  have hdens0 : linRegOutlierTargetDensity ε x βStar 1 δ 0 =
      (11 / 2 : ℝ) * (√(2 * Real.pi))⁻¹ := by
    rw [hdens 0]; norm_num; ring
  have hne : ∀ (μ : ℝ) (v : ℝ≥0), linRegOutlierTarget ε x βStar 1 δ ≠ gaussianReal μ v := by
    intro μ v heq
    have hv : v ≠ 0 := by
      intro hv0
      have hwd : linRegOutlierTarget ε x βStar 1 δ {μ} = 0 := by
        rw [linRegOutlierTarget_eq_withDensity ε x βStar one_ne_zero (by rw [hδ]; norm_num)]
        exact withDensity_absolutelyContinuous _ _ (measure_singleton μ)
      have hdirac : gaussianReal μ v {μ} = 1 := by
        rw [hv0, gaussianReal_zero_var, Measure.dirac_apply' _ (measurableSet_singleton μ)]; simp
      rw [heq, hdirac] at hwd
      exact one_ne_zero hwd
    have hwd_eq : volume.withDensity
          (fun y ↦ ENNReal.ofReal (linRegOutlierTargetDensity ε x βStar 1 δ y)) =
        volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianPDFReal μ v y)) := by
      rw [← linRegOutlierTarget_eq_withDensity ε x βStar one_ne_zero (by rw [hδ]; norm_num),
        heq, gaussianReal_of_var_ne_zero μ hv]
      rfl
    have hcont_lhs : Continuous (linRegOutlierTargetDensity ε x βStar 1 δ) := by
      rw [funext hdens]; fun_prop
    have hcont_rhs : Continuous (gaussianPDFReal μ v) := by
      simp only [gaussianPDFReal_def]; fun_prop
    have hnn_lhs : 0 ≤ linRegOutlierTargetDensity ε x βStar 1 δ := fun y ↦ by
      rw [hdens y]; positivity
    have hdens_eq : ∀ y : ℝ, linRegOutlierTargetDensity ε x βStar 1 δ y =
        gaussianPDFReal μ v y :=
      congrFun (MeasureTheory.continuous_eq_of_withDensity_ofReal_eq hcont_lhs hcont_rhs
        hnn_lhs (gaussianPDFReal_nonneg μ v) hwd_eq)
    have hsymm : gaussianPDFReal μ v 1 = gaussianPDFReal μ v (-1) := by
      rw [← hdens_eq 1, ← hdens_eq (-1), hdens 1, hdens (-1)]; norm_num
    have hμ : μ = 0 := by
      simp only [gaussianPDFReal_def] at hsymm
      have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
      have hc_ne : (√(2 * Real.pi * (v : ℝ)))⁻¹ ≠ 0 := by positivity
      have harg := Real.exp_injective (mul_left_cancel₀ hc_ne hsymm)
      have hv2_ne : 2 * (v : ℝ) ≠ 0 := by positivity
      have hsq : -((1 - μ) ^ 2) = -((-1 - μ) ^ 2) := by
        calc -((1 - μ) ^ 2) = (-(1 - μ) ^ 2 / (2 * (v : ℝ))) * (2 * (v : ℝ)) := by
              field_simp [hv2_ne]
          _ = (-(-1 - μ) ^ 2 / (2 * (v : ℝ))) * (2 * (v : ℝ)) := by rw [harg]
          _ = -((-1 - μ) ^ 2) := by field_simp [hv2_ne]
      linarith
    have hv_val : (v : ℝ) = 4 / 121 := by
      have h0 := hdens_eq 0
      rw [hdens0, hμ, gaussianPDFReal_def] at h0
      simp only [zero_sub, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
        zero_div, Real.exp_zero, mul_one] at h0
      have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
      have hpi : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      rw [Real.sqrt_mul (by positivity) (v : ℝ), mul_inv] at h0
      have hcancel : (11 / 2 : ℝ) = (√(v : ℝ))⁻¹ := by
        refine mul_right_cancel₀ (inv_ne_zero hpi.ne') ?_
        calc (11 / 2 : ℝ) * (√(2 * Real.pi))⁻¹ = (√(2 * Real.pi))⁻¹ * (√(v : ℝ))⁻¹ := h0
          _ = (√(v : ℝ))⁻¹ * (√(2 * Real.pi))⁻¹ := mul_comm _ _
      have hinv : √(v : ℝ) = 2 / 11 := by
        have hsqrt_pos : 0 < √(v : ℝ) := Real.sqrt_pos.mpr hv_pos
        exact (eq_div_iff (by norm_num : (11 : ℝ) ≠ 0)).mpr (by
          calc √(v : ℝ) * 11 = 2 * (√(v : ℝ) * (√(v : ℝ))⁻¹) := by
                rw [← hcancel]; ring
            _ = 2 := by rw [mul_inv_cancel₀ hsqrt_pos.ne', mul_one])
      calc (v : ℝ) = (√(v : ℝ)) ^ 2 := (Real.sq_sqrt hv_pos.le).symm
        _ = (2 / 11 : ℝ) ^ 2 := by rw [hinv]
        _ = 4 / 121 := by norm_num
    have h1 := hdens_eq 1
    rw [hdens 1, hμ, gaussianPDFReal_def, hv_val] at h1
    have hsqrt_v : √(2 * Real.pi * (4 / 121 : ℝ)) = √(2 * Real.pi) * (2 / 11 : ℝ) := by
      rw [Real.sqrt_mul (by positivity), show (4 / 121 : ℝ) = (2 / 11 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt_v] at h1
    have hpi_ne : (√(2 * Real.pi))⁻¹ ≠ 0 := by positivity
    have h1' : (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) + 5 * Real.exp (-50) =
        (11 / 2 : ℝ) * Real.exp (-(121 / 8 : ℝ)) := by
      have h1'' : (1 / 2 : ℝ) * Real.exp (-1 ^ 2 / 2) + 5 * Real.exp (-50 * 1 ^ 2) =
          (11 / 2 : ℝ) * Real.exp (-(1 - 0) ^ 2 / (2 * (4 / 121))) := by
        refine mul_left_cancel₀ hpi_ne ?_
        rw [h1]
        field_simp [(by norm_num : (2 : ℝ) ≠ 0),
          (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
      norm_num at h1''
      exact h1''
    have hpos_term : 0 < 5 * Real.exp (-50) := by positivity
    have hlt_exp : Real.exp (117 / 8 : ℝ) < 11 := by
      have hlt_lhs : (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) <
          (11 / 2 : ℝ) * Real.exp (-(121 / 8 : ℝ)) := by linarith
      have hmul := mul_lt_mul_of_pos_right hlt_lhs (Real.exp_pos (121 / 8 : ℝ))
      rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add] at hmul
      norm_num at hmul
      linarith
    have hexp3 : (11 : ℝ) < Real.exp (117 / 8 : ℝ) := by
      have h3_le : Real.exp (3 : ℝ) ≤ Real.exp (117 / 8 : ℝ) :=
        Real.exp_le_exp.mpr (by norm_num)
      have hpow : (2.7 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
        pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow
      linarith
    linarith
  refine ⟨hx, hδ, hdens0, hne, fun μ v ↦ ?_⟩
  refine lt_of_le_of_ne (predictiveTvDist_nonneg _ _) fun h0 ↦ hne μ v ?_
  exact (predictiveTvDist_eq_zero_iff).mp h0.symm

end ConcreteOutlierTarget

/-! ### 5. Beta-Binomial Canonical Pushforward Bridge -/

section BetaBinomialCanonicalBridge

private lemma betaBinomialMeasure_one_real_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (TauCeti.Probability.betaBinomialMeasure 1 a b).real {0} = b / (a + b) := by
  rw [TauCeti.Probability.betaBinomialMeasure_real_singleton ha hb 1 0]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, add_zero, tsub_zero]
  have hb_ne : b ≠ 0 := hb.ne'
  have hab_ne : b + a ≠ 0 := (add_pos hb ha).ne'
  have hbeta_ne : ProbabilityTheory.beta a b ≠ 0 := (ProbabilityTheory.beta_pos ha hb).ne'
  rw [ProbabilityTheory.beta_comm a (b + 1), ProbabilityTheory.beta_add_one_left hb_ne hab_ne,
    ProbabilityTheory.beta_comm b a]
  field_simp [hbeta_ne, hab_ne]
  ring

private lemma betaBinomialMeasure_one_real_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (TauCeti.Probability.betaBinomialMeasure 1 a b).real {1} = a / (a + b) := by
  rw [TauCeti.Probability.betaBinomialMeasure_real_singleton ha hb 1 1]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, sub_self, add_zero]
  have hbeta_ne : ProbabilityTheory.beta a b ≠ 0 := (ProbabilityTheory.beta_pos ha hb).ne'
  rw [ProbabilityTheory.beta_add_one_left ha.ne' (add_pos ha hb).ne']
  field_simp [hbeta_ne]

/-- Pushing forward the `Bool` Beta-Bernoulli posterior predictive along `Bool.toNat` recovers
`TauCeti.Probability.betaBinomialMeasure 1 a b`. -/
theorem predictiveMeasure_betaMeasure_map_toNat_eq_betaBinomialMeasure {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    (predictiveMeasure (Measure.count : Measure Bool) bernoulliKernelDensity
        (betaMeasure a b)).map Bool.toNat =
      TauCeti.Probability.betaBinomialMeasure 1 a b := by
  have : IsProbabilityMeasure (TauCeti.Probability.betaBinomialMeasure 1 a b) :=
    TauCeti.Probability.isProbabilityMeasure_betaBinomialMeasure ha hb 1
  rw [predictiveMeasure_betaMeasure_eq_bernoulliMeasure ha hb]
  set p : unitInterval := ⟨a / (a + b),
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩⟩
  have : IsProbabilityMeasure ((bernoulliMeasure true false p).map Bool.toNat) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
      inferInstance
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [← ofReal_measureReal (measure_ne_top _ {k}), ← ofReal_measureReal (measure_ne_top _ {k})]
  congr 1
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  rcases k with _ | _ | k
  · have hpre : Bool.toNat ⁻¹' {(0 : ℕ)} = {false} := by ext b; cases b <;> simp
    rw [measureReal_def, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton 0),
      hpre, ← measureReal_def,
      bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl,
      betaBinomialMeasure_one_real_zero ha hb]
    change 1 - a / (a + b) = b / (a + b)
    field_simp [hab]; ring
  · have hpre : Bool.toNat ⁻¹' {(1 : ℕ)} = {true} := by ext b; cases b <;> simp
    rw [measureReal_def, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton 1),
      hpre, ← measureReal_def,
      bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp),
      betaBinomialMeasure_one_real_one ha hb]
  · have hpre : Bool.toNat ⁻¹' {k + 2} = ∅ := by ext b; cases b <;> simp
    rw [measureReal_def,
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton (k + 2)),
      hpre, measure_empty, ENNReal.toReal_zero,
      TauCeti.Probability.betaBinomialMeasure_real_singleton ha hb 1 (k + 2),
      Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
    simp

/-- Pushing forward the tempered Beta-Bernoulli posterior predictive along `Bool.toNat` recovers
`TauCeti.Probability.betaBinomialMeasure 1 (τ * x + α) (τ * z + β)`. -/
theorem predictiveMeasure_temperedBeta_map_toNat_eq_betaBinomialMeasure {α β τ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ) {n : ℕ} (y : Fin n → Bool) :
    (predictiveMeasure (Measure.count : Measure Bool) bernoulliKernelDensity
        (powerPosterior (betaMeasure α β) τ
          (fun θ ↦ ∏ i : Fin n, bernoulliKernelDensity θ (y i)))).map Bool.toNat =
      TauCeti.Probability.betaBinomialMeasure 1
        (τ * (successCount y : ℝ) + α) (τ * (failureCount y : ℝ) + β) := by
  rw [powerPosterior_betaMeasure_sample_eq hα hβ hτ y]
  exact predictiveMeasure_betaMeasure_map_toNat_eq_betaBinomialMeasure
    (by positivity) (by positivity)

/-- Evaluation of `betaBinomialLooElpd` directly in terms of
`TauCeti.Probability.betaBinomialMeasure`. -/
theorem betaBinomialLooElpd_eq_betaBinomialMeasure {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 ≤ τ) {n : ℕ} (y : Fin n → Bool) :
    betaBinomialLooElpd α β τ y =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        Real.log ((TauCeti.Probability.betaBinomialMeasure 1
          (τ * (looSuccessCount y i : ℝ) + α)
          (τ * (looFailureCount y i : ℝ) + β)).real {(y i).toNat}) := by
  rw [betaBinomialLooElpd_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hα' : 0 < τ * (looSuccessCount y i : ℝ) + α := by positivity
  have hβ' : 0 < τ * (looFailureCount y i : ℝ) + β := by positivity
  have hsum : (looSuccessCount y i : ℝ) + (looFailureCount y i : ℝ) = ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast looSuccessCount_add_looFailureCount y i
  have hden : (τ * (looSuccessCount y i : ℝ) + α) + (τ * (looFailureCount y i : ℝ) + β) =
      τ * ((n - 1 : ℕ) : ℝ) + α + β := by rw [← hsum]; ring
  cases hy : y i
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false]
    rw [betaBinomialMeasure_one_real_zero hα' hβ', hden]
  · simp only [↓reduceIte, Bool.toNat_true]
    rw [betaBinomialMeasure_one_real_one hα' hβ', hden]

end BetaBinomialCanonicalBridge

end Papers.arxiv_2408_08806
