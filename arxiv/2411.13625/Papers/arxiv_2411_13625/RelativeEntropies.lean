module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca Maria Kuntz, Heinrich von Campe,
   Tobias Röspel, Maximilian Philipp Herzog, Björn Malte Schäfer, "Partition function approach
   to non-Gaussian likelihoods: information theory and state variables for Bayesian inference",
   arXiv:2411.13625 (v1), https://arxiv.org/abs/2411.13625, DOI:
   https://doi.org/10.33232/001c.131858. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13625.Defs
public import PaperLib.Analysis.QCalculus.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Relative Entropies and Rényi $q$-Derivatives from Bayes Partitions

Formalizes Section 6 (`sect_rel_entropies_from_bayes_partitions`, `partition_info_new.tex`,
lines 588–642, Eqs. (80)–(94)) of `arXiv:2411.13625v1` under standard Lean axioms.

## Main declarations

* `relEntropyPartition`, `relEntropyPartition_one`: temperature-dependent relative-entropy Bayes
  partition function `Z[T] = ∫ L(θ)^(1/T) π(θ)^((T + 1/T)/2) dμ(θ)` and recovery of the Bayesian
  evidence `p(y)` at `T = 1`.
* `relEntropyThermoEntropy`, `hasDerivAt_relEntropyPartition`, `relEntropyThermoEntropy_eq`:
  differentiation under the integral sign and the entropy formula `S(T) = ∂_T (T ln Z[T])`.
* `relEntropyThermoEntropy_one_eq_sub_integral_log`,
  `log_likelihood_eq_log_evidence_add_log_ratio`, `relEntropyThermoEntropy_one_eq_neg_kl`,
  `relEntropyThermoEntropy_one_eq_neg_toReal_klDiv`: specialization to `T = 1` identifying `S(1)`
  with the negative Kullback--Leibler divergence `-D_KL[p(θ | y), π(θ)]` and bridging to
  `InformationTheory.klDiv`.
* `renyiEntropyDensity`, `temperedPotentialPosterior`, `temperedPotentialPosterior_one_zero`,
  `renyiEntropyDensity_temperedPosterior_eq`,
  `renyiEntropyDensity_temperedPosterior_eq_neg_gibbs_slope`,
  `renyiEntropyDensity_temperedPosterior_one_eq_neg_qDeriv`: Rényi entropy `S_α(T_0)` of the
  tempered Boltzmann posterior `p(θ | y)_{T_0}`, its difference-quotient expression in terms of
  the Gibbs free energy `G(T) = -T ln Z[T]`, and its Jackson `q`-derivative identity at `T_0 = 1`
  via `QCalculus.qDeriv`.
* `tendsto_qDeriv_at_one`, `tendsto_neg_qDeriv_gibbsFreeEnergy_one`,
  `tendsto_renyiEntropyDensity_temperedPosterior_one`: convergence of the `q`-derivative at
  `q = 1 / α` to the classical derivative as `α → 1`, recovering Shannon's entropy `S(1)`.

## Source correspondence

* Section 6 (`partition_info_new.tex`, lines 588–642, Eqs. (80)–(94)):
  - Eq. (80): `relEntropyPartition`, `relEntropyPartition_one`.
  - Eq. (81): `relEntropyThermoEntropy`, `hasDerivAt_relEntropyPartition`,
    `relEntropyThermoEntropy_eq`.
  - Eqs. (82)–(85): `relEntropyThermoEntropy_one_eq_sub_integral_log`,
    `log_likelihood_eq_log_evidence_add_log_ratio`, `relEntropyThermoEntropy_one_eq_neg_kl`,
    `relEntropyThermoEntropy_one_eq_neg_toReal_klDiv`.
  - Eqs. (86)–(94): `renyiEntropyDensity`, `temperedPotentialPosterior`,
    `temperedPotentialPosterior_one_zero`, `renyiEntropyDensity_temperedPosterior_eq`,
    `renyiEntropyDensity_temperedPosterior_eq_neg_gibbs_slope`,
    `renyiEntropyDensity_temperedPosterior_one_eq_neg_qDeriv`, `tendsto_qDeriv_at_one`,
    `tendsto_neg_qDeriv_gibbsFreeEnergy_one`, `tendsto_renyiEntropyDensity_temperedPosterior_one`
    (see `README.md ## Formalization Notes` for Eqs. (92) and (94)).
-/

namespace Papers.arxiv_2411_13625

open MeasureTheory InformationTheory Set Filter
open scoped Topology ENNReal

public section

/-! ### 1. Temperature-Dependent Relative-Entropy Partition Function (Eq. (66)) -/

/-- Temperature-dependent relative-entropy Bayes partition function
`Z[T] = ∫ L(θ)^(1 / T) π(θ)^((T + 1 / T) / 2) dμ(θ)` (Eq. (66)). -/
noncomputable def relEntropyPartition {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (T : ℝ) : ℝ :=
  ∫ θ, L θ ^ (1 / T) * π θ ^ ((T + 1 / T) / 2) ∂μ

theorem relEntropyPartition_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (T : ℝ) :
    relEntropyPartition μ L π T = ∫ θ, L θ ^ (1 / T) * π θ ^ ((T + 1 / T) / 2) ∂μ := by rfl

/-- At `T = 1`, the relative-entropy partition function recovers the Bayesian evidence `p(y)`
(Eq. (66)). -/
theorem relEntropyPartition_one {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) :
    relEntropyPartition μ L π 1 = bayesEvidence μ L π := by
  rw [relEntropyPartition_def, bayesEvidence_def]
  congr 1 with θ
  norm_num

/-! ### 2. Information Entropy Derivative Formula `S(T) = ∂_T (T ln Z[T])` (Eq. (67)) -/

/-- Thermodynamic information entropy `S(T) = ∂_T (T ln Z[T])` associated with the
relative-entropy partition function (Eq. (67)). -/
noncomputable def relEntropyThermoEntropy {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (T : ℝ) : ℝ :=
  thermoEntropy (fun t ↦ relEntropyPartition μ L π t) T

theorem relEntropyThermoEntropy_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (T : ℝ) :
    relEntropyThermoEntropy μ L π T = thermoEntropy (fun t ↦ relEntropyPartition μ L π t) T := by
  rfl

private theorem hasDerivAt_relEntropyIntegrand {l p t : ℝ} (hl : 0 < l) (hp : 0 < p)
    (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ l ^ (1 / s) * p ^ ((s + 1 / s) / 2))
      (l ^ (1 / t) * p ^ ((t + 1 / t) / 2) *
        ((1 - t⁻¹ ^ 2) * (Real.log p / 2) - Real.log l * t⁻¹ ^ 2)) t := by
  have hinv : HasDerivAt (fun s : ℝ ↦ 1 / s) (-(t ^ 2)⁻¹) t := by
    simpa only [one_div] using hasDerivAt_inv ht
  have hexpL := (hasDerivAt_const t l).rpow hinv hl
  have hexp_arg : HasDerivAt (fun s : ℝ ↦ (s + 1 / s) / 2) ((1 + -(t ^ 2)⁻¹) / 2) t :=
    ((hasDerivAt_id t).add hinv).div_const 2
  have hexpP := (hasDerivAt_const t p).rpow hexp_arg hp
  convert hexpL.mul hexpP using 1
  rw [inv_pow]
  ring

/-- Differentiation under the integral sign with respect to temperature `T ≠ 0` for
`relEntropyPartition μ L π T` (Eq. (67)). -/
theorem hasDerivAt_relEntropyPartition {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    {L π : Θ → ℝ} (hL : ∀ᵐ θ ∂μ, 0 < L θ) (hπ : ∀ᵐ θ ∂μ, 0 < π θ)
    {T : ℝ} (hT : T ≠ 0) {r : ℝ} (hr : 0 < r)
    (hmeas : ∀ᶠ t in 𝓝 T,
      AEStronglyMeasurable (fun θ ↦ L θ ^ (1 / t) * π θ ^ ((t + 1 / t) / 2)) μ)
    (hint : Integrable (fun θ ↦ L θ ^ (1 / T) * π θ ^ ((T + 1 / T) / 2)) μ)
    (hmeas' : AEStronglyMeasurable
      (fun θ ↦ L θ ^ (1 / T) * π θ ^ ((T + 1 / T) / 2) *
        ((1 - T⁻¹ ^ 2) * (Real.log (π θ) / 2) - Real.log (L θ) * T⁻¹ ^ 2)) μ)
    {bound : Θ → ℝ} (hbound_int : Integrable bound μ)
    (hbound : ∀ᵐ θ ∂μ, ∀ t ∈ Metric.ball T r,
      ‖L θ ^ (1 / t) * π θ ^ ((t + 1 / t) / 2) *
        ((1 - t⁻¹ ^ 2) * (Real.log (π θ) / 2) - Real.log (L θ) * t⁻¹ ^ 2)‖ ≤ bound θ) :
    HasDerivAt (fun t ↦ relEntropyPartition μ L π t)
      (∫ θ, L θ ^ (1 / T) * π θ ^ ((T + 1 / T) / 2) *
        ((1 - T⁻¹ ^ 2) * (Real.log (π θ) / 2) - Real.log (L θ) * T⁻¹ ^ 2) ∂μ) T := by
  have hsub : Metric.ball T r ∩ {0}ᶜ ∈ 𝓝 T :=
    Filter.inter_mem (Metric.ball_mem_nhds T hr) (isOpen_ne.mem_nhds hT)
  have hdiff : ∀ᵐ θ ∂μ, ∀ t ∈ Metric.ball T r ∩ {0}ᶜ,
      HasDerivAt (fun s : ℝ ↦ L θ ^ (1 / s) * π θ ^ ((s + 1 / s) / 2))
        (L θ ^ (1 / t) * π θ ^ ((t + 1 / t) / 2) *
          ((1 - t⁻¹ ^ 2) * (Real.log (π θ) / 2) - Real.log (L θ) * t⁻¹ ^ 2)) t := by
    filter_upwards [hL, hπ] with θ hLθ hπθ t ht
    exact hasDerivAt_relEntropyIntegrand hLθ hπθ ht.2
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hsub hmeas hint hmeas'
    (hbound.mono fun θ hθ t ht ↦ hθ t ht.1) hbound_int hdiff).2
  simpa only [relEntropyPartition_def] using hres

/-- Explicit entropy formula
`S(T) = ln Z[T] + Z[T]⁻¹ ∫ L^(1/T) π^((T + 1/T)/2) ((T - 1/T) ln π / 2 - ln L / T) dμ`
(Eq. (67)). -/
theorem relEntropyThermoEntropy_eq {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    {L π : Θ → ℝ} (hL : ∀ᵐ θ ∂μ, 0 < L θ) (hπ : ∀ᵐ θ ∂μ, 0 < π θ)
    {T : ℝ} (hT : T ≠ 0) {r : ℝ} (hr : 0 < r)
    (hZpos : relEntropyPartition μ L π T ≠ 0)
    (hmeas : ∀ᶠ t in 𝓝 T,
      AEStronglyMeasurable (fun θ ↦ L θ ^ (1 / t) * π θ ^ ((t + 1 / t) / 2)) μ)
    (hint : Integrable (fun θ ↦ L θ ^ (1 / T) * π θ ^ ((T + 1 / T) / 2)) μ)
    (hmeas' : AEStronglyMeasurable
      (fun θ ↦ L θ ^ (1 / T) * π θ ^ ((T + 1 / T) / 2) *
        ((1 - T⁻¹ ^ 2) * (Real.log (π θ) / 2) - Real.log (L θ) * T⁻¹ ^ 2)) μ)
    {bound : Θ → ℝ} (hbound_int : Integrable bound μ)
    (hbound : ∀ᵐ θ ∂μ, ∀ t ∈ Metric.ball T r,
      ‖L θ ^ (1 / t) * π θ ^ ((t + 1 / t) / 2) *
        ((1 - t⁻¹ ^ 2) * (Real.log (π θ) / 2) - Real.log (L θ) * t⁻¹ ^ 2)‖ ≤ bound θ) :
    relEntropyThermoEntropy μ L π T =
      Real.log (relEntropyPartition μ L π T) +
        (relEntropyPartition μ L π T)⁻¹ *
          ∫ θ, L θ ^ (1 / T) * π θ ^ ((T + 1 / T) / 2) *
            ((T - 1 / T) * (Real.log (π θ) / 2) - Real.log (L θ) / T) ∂μ := by
  have hd := hasDerivAt_relEntropyPartition μ hL hπ hT hr hmeas hint hmeas' hbound_int hbound
  rw [relEntropyThermoEntropy_def, thermoEntropy_eq_log_add_mul_deriv hd.differentiableAt hZpos,
    hd.deriv]
  have hmul : T * ((∫ θ, L θ ^ (1 / T) * π θ ^ ((T + 1 / T) / 2) *
      ((1 - T⁻¹ ^ 2) * (Real.log (π θ) / 2) - Real.log (L θ) * T⁻¹ ^ 2) ∂μ) /
      relEntropyPartition μ L π T) =
      (relEntropyPartition μ L π T)⁻¹ * (T * ∫ θ, L θ ^ (1 / T) * π θ ^ ((T + 1 / T) / 2) *
        ((1 - T⁻¹ ^ 2) * (Real.log (π θ) / 2) - Real.log (L θ) * T⁻¹ ^ 2) ∂μ) := by ring
  rw [hmul, ← integral_const_mul]
  congr 2
  congr 1 with θ
  have hT1 : T * (1 - T⁻¹ ^ 2) = T - 1 / T := by field_simp
  have hT2 : T * T⁻¹ ^ 2 = 1 / T := by field_simp
  calc
    T * (L θ ^ (1 / T) * π θ ^ ((T + 1 / T) / 2) *
        ((1 - T⁻¹ ^ 2) * (Real.log (π θ) / 2) - Real.log (L θ) * T⁻¹ ^ 2))
      = L θ ^ (1 / T) * π θ ^ ((T + 1 / T) / 2) *
          (T * (1 - T⁻¹ ^ 2) * (Real.log (π θ) / 2) - Real.log (L θ) * (T * T⁻¹ ^ 2)) := by
        ring
    _ = L θ ^ (1 / T) * π θ ^ ((T + 1 / T) / 2) *
          ((T - 1 / T) * (Real.log (π θ) / 2) - Real.log (L θ) / T) := by
        rw [hT1, hT2, div_eq_mul_inv]; ring

/-! ### 3. Surprise Statistic and Negative KL Divergence at `T = 1` (Eqs. (68)–(70)) -/

/-- At `T = 1`, the thermodynamic entropy reduces to
`S(1) = ln p(y) - ∫ p(θ | y) ln L(θ) dμ(θ)` (Eq. (68)). -/
theorem relEntropyThermoEntropy_one_eq_sub_integral_log {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) {L π : Θ → ℝ} (hL : ∀ᵐ θ ∂μ, 0 < L θ) (hπ : ∀ᵐ θ ∂μ, 0 < π θ)
    {r : ℝ} (hr : 0 < r) (hev : bayesEvidence μ L π ≠ 0)
    (hmeas : ∀ᶠ t in 𝓝 (1 : ℝ),
      AEStronglyMeasurable (fun θ ↦ L θ ^ (1 / t) * π θ ^ ((t + 1 / t) / 2)) μ)
    (hint : Integrable (fun θ ↦ L θ * π θ) μ)
    (hmeas' : AEStronglyMeasurable
      (fun θ ↦ L θ * π θ * (-Real.log (L θ))) μ)
    {bound : Θ → ℝ} (hbound_int : Integrable bound μ)
    (hbound : ∀ᵐ θ ∂μ, ∀ t ∈ Metric.ball (1 : ℝ) r,
      ‖L θ ^ (1 / t) * π θ ^ ((t + 1 / t) / 2) *
        ((1 - t⁻¹ ^ 2) * (Real.log (π θ) / 2) - Real.log (L θ) * t⁻¹ ^ 2)‖ ≤ bound θ) :
    relEntropyThermoEntropy μ L π 1 =
      Real.log (bayesEvidence μ L π) - ∫ θ, bayesPosterior μ L π θ * Real.log (L θ) ∂μ := by
  have hZ1 : relEntropyPartition μ L π 1 ≠ 0 := by
    rwa [relEntropyPartition_one]
  have hint1 : Integrable (fun θ ↦ L θ ^ (1 / (1 : ℝ)) * π θ ^ ((1 + 1 / (1 : ℝ)) / 2)) μ := by
    simpa [one_div] using hint
  have hmeas'1 : AEStronglyMeasurable
      (fun θ ↦ L θ ^ (1 / (1 : ℝ)) * π θ ^ ((1 + 1 / (1 : ℝ)) / 2) *
        ((1 - (1 : ℝ)⁻¹ ^ 2) * (Real.log (π θ) / 2) - Real.log (L θ) * (1 : ℝ)⁻¹ ^ 2)) μ := by
    simpa [one_div] using hmeas'
  rw [relEntropyThermoEntropy_eq μ hL hπ one_ne_zero hr hZ1 hmeas hint1 hmeas'1 hbound_int hbound,
    relEntropyPartition_one, sub_eq_add_neg]
  congr 1
  rw [← integral_neg, ← integral_const_mul]
  congr 1 with θ
  rw [bayesPosterior_apply, div_eq_inv_mul]
  norm_num
  ring

/-- Log-likelihood decomposition `ln L(θ) = ln p(y) + ln (p(θ | y) / π(θ))` from Bayes' theorem
(Eq. (69)). -/
theorem log_likelihood_eq_log_evidence_add_log_ratio {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) {L π : Θ → ℝ} (hev : bayesEvidence μ L π ≠ 0) {θ : Θ}
    (hLθ : 0 < L θ) (hπθ : 0 < π θ) :
    Real.log (L θ) =
      Real.log (bayesEvidence μ L π) + Real.log (bayesPosterior μ L π θ / π θ) := by
  have hratio : bayesPosterior μ L π θ / π θ = L θ / bayesEvidence μ L π := by
    rw [bayesPosterior_apply]
    field_simp [hπθ.ne', hev]
  rw [hratio, Real.log_div hLθ.ne' hev]
  ring

/-- At `T = 1`, `S(1)` equals the negative Kullback--Leibler divergence
`-∫ p(θ | y) ln (p(θ | y) / π(θ)) dμ(θ)` between posterior and prior (Eq. (70)). -/
theorem relEntropyThermoEntropy_one_eq_neg_kl {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) {L π : Θ → ℝ} (hL : ∀ᵐ θ ∂μ, 0 < L θ) (hπ : ∀ᵐ θ ∂μ, 0 < π θ)
    {r : ℝ} (hr : 0 < r) (hev : bayesEvidence μ L π ≠ 0)
    (hmeas : ∀ᶠ t in 𝓝 (1 : ℝ),
      AEStronglyMeasurable (fun θ ↦ L θ ^ (1 / t) * π θ ^ ((t + 1 / t) / 2)) μ)
    (hint : Integrable (fun θ ↦ L θ * π θ) μ)
    (hmeas' : AEStronglyMeasurable (fun θ ↦ L θ * π θ * (-Real.log (L θ))) μ)
    (hint_kl : Integrable
      (fun θ ↦ bayesPosterior μ L π θ * Real.log (bayesPosterior μ L π θ / π θ)) μ)
    {bound : Θ → ℝ} (hbound_int : Integrable bound μ)
    (hbound : ∀ᵐ θ ∂μ, ∀ t ∈ Metric.ball (1 : ℝ) r,
      ‖L θ ^ (1 / t) * π θ ^ ((t + 1 / t) / 2) *
        ((1 - t⁻¹ ^ 2) * (Real.log (π θ) / 2) - Real.log (L θ) * t⁻¹ ^ 2)‖ ≤ bound θ) :
    relEntropyThermoEntropy μ L π 1 =
      -∫ θ, bayesPosterior μ L π θ * Real.log (bayesPosterior μ L π θ / π θ) ∂μ := by
  rw [relEntropyThermoEntropy_one_eq_sub_integral_log μ hL hπ hr hev hmeas hint hmeas'
    hbound_int hbound]
  have hint_post : Integrable (bayesPosterior μ L π) μ := by
    have hfun : bayesPosterior μ L π = fun θ ↦ L θ * π θ / bayesEvidence μ L π :=
      funext (bayesPosterior_def μ L π)
    rw [hfun]
    exact hint.div_const (bayesEvidence μ L π)
  have hae : (fun θ ↦ bayesPosterior μ L π θ * Real.log (L θ)) =ᵐ[μ]
      fun θ ↦ bayesPosterior μ L π θ * Real.log (bayesEvidence μ L π) +
        bayesPosterior μ L π θ * Real.log (bayesPosterior μ L π θ / π θ) := by
    filter_upwards [hL, hπ] with θ hLθ hπθ
    rw [log_likelihood_eq_log_evidence_add_log_ratio μ hev hLθ hπθ, mul_add]
  rw [integral_congr_ae hae, integral_add (hint_post.mul_const _) hint_kl,
    integral_mul_const, integral_bayesPosterior_eq_one μ L π hev, one_mul]
  ring

/-- Bridge to Mathlib's measure-theoretic Kullback--Leibler divergence `InformationTheory.klDiv`:
for positive normalized prior `π` and posterior `p(θ | y)`,
`S(1) = -(klDiv (μ.withDensity p(· | y)) (μ.withDensity π)).toReal` (Eq. (70)). -/
theorem relEntropyThermoEntropy_one_eq_neg_toReal_klDiv {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [SigmaFinite μ] {L π : Θ → ℝ}
    (hL : ∀ᵐ θ ∂μ, 0 < L θ) (hπ : ∀ᵐ θ ∂μ, 0 < π θ)
    {r : ℝ} (hr : 0 < r) (hev : 0 < bayesEvidence μ L π)
    (hmeas : ∀ᶠ t in 𝓝 (1 : ℝ),
      AEStronglyMeasurable (fun θ ↦ L θ ^ (1 / t) * π θ ^ ((t + 1 / t) / 2)) μ)
    (hint : Integrable (fun θ ↦ L θ * π θ) μ)
    (hint_π : Integrable π μ) (hπ_norm : ∫ θ, π θ ∂μ = 1)
    (hmeas' : AEStronglyMeasurable (fun θ ↦ L θ * π θ * (-Real.log (L θ))) μ)
    (hint_kl : Integrable
      (fun θ ↦ bayesPosterior μ L π θ * Real.log (bayesPosterior μ L π θ / π θ)) μ)
    {bound : Θ → ℝ} (hbound_int : Integrable bound μ)
    (hbound : ∀ᵐ θ ∂μ, ∀ t ∈ Metric.ball (1 : ℝ) r,
      ‖L θ ^ (1 / t) * π θ ^ ((t + 1 / t) / 2) *
        ((1 - t⁻¹ ^ 2) * (Real.log (π θ) / 2) - Real.log (L θ) * t⁻¹ ^ 2)‖ ≤ bound θ) :
    relEntropyThermoEntropy μ L π 1 =
      -(InformationTheory.klDiv
        (μ.withDensity (fun θ ↦ ENNReal.ofReal (bayesPosterior μ L π θ)))
        (μ.withDensity (fun θ ↦ ENNReal.ofReal (π θ)))).toReal := by
  rw [relEntropyThermoEntropy_one_eq_neg_kl μ hL hπ hr hev.ne' hmeas hint hmeas' hint_kl
    hbound_int hbound]
  congr 1
  let p : Θ → ℝ := bayesPosterior μ L π
  let P : Measure Θ := μ.withDensity (fun θ ↦ ENNReal.ofReal (p θ))
  let Q : Measure Θ := μ.withDensity (fun θ ↦ ENNReal.ofReal (π θ))
  have hp_int : Integrable p μ := by
    have hfun : p = fun θ ↦ L θ * π θ / bayesEvidence μ L π :=
      funext (bayesPosterior_def μ L π)
    rw [hfun]
    exact hint.div_const (bayesEvidence μ L π)
  have hp_nonneg : ∀ᵐ θ ∂μ, 0 ≤ p θ := by
    filter_upwards [hL, hπ] with θ hLθ hπθ
    change 0 ≤ bayesPosterior μ L π θ
    rw [bayesPosterior_apply]
    exact div_nonneg (mul_nonneg hLθ.le hπθ.le) hev.le
  have hπ_nonneg : ∀ᵐ θ ∂μ, 0 ≤ π θ := hπ.mono fun _ h ↦ h.le
  have hP_univ : P univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hp_int hp_nonneg,
      integral_bayesPosterior_eq_one μ L π hev.ne', ENNReal.ofReal_one]
  have hQ_univ : Q univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint_π hπ_nonneg, hπ_norm, ENNReal.ofReal_one]
  have hP_prob : IsProbabilityMeasure P := ⟨hP_univ⟩
  have hQ_prob : IsProbabilityMeasure Q := ⟨hQ_univ⟩
  have hπ_ne_zero : ∀ᵐ θ ∂μ, ENNReal.ofReal (π θ) ≠ 0 :=
    hπ.mono fun θ hπθ ↦ (ENNReal.ofReal_pos.mpr hπθ).ne'
  have hQμ : Q ≪ μ := withDensity_absolutelyContinuous μ _
  have hμQ : μ ≪ Q :=
    withDensity_absolutelyContinuous' hint_π.aemeasurable.ennreal_ofReal hπ_ne_zero
  have hPQ : P ≪ Q := (withDensity_absolutelyContinuous μ _).trans hμQ
  have hrn : P.rnDeriv Q =ᵐ[μ] fun θ ↦ ENNReal.ofReal (p θ / π θ) := by
    have h1 := Measure.rnDeriv_withDensity_left (μ := μ) (ν := Q)
      (f := fun θ ↦ ENNReal.ofReal (p θ))
      (hp_int.aemeasurable.ennreal_ofReal.mono_ac hQμ)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
    have h2 := Measure.rnDeriv_withDensity_right μ μ hint_π.aemeasurable.ennreal_ofReal
      hπ_ne_zero (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
    have h3 : μ.rnDeriv μ =ᵐ[μ] 1 := μ.rnDeriv_self
    filter_upwards [hμQ.ae_le h1, h2, h3, hL, hπ] with θ h1θ h2θ h3θ hLθ hπθ
    have hpθ : 0 ≤ p θ := by
      change 0 ≤ bayesPosterior μ L π θ
      rw [bayesPosterior_apply]
      exact div_nonneg (mul_nonneg hLθ.le hπθ.le) hev.le
    rw [h1θ, h2θ, h3θ, Pi.one_apply, mul_one, ← ENNReal.ofReal_inv_of_pos hπθ,
      ← ENNReal.ofReal_mul hpθ, div_eq_mul_inv]
  have hllr_ae : llr P Q =ᵐ[μ] fun θ ↦ Real.log (p θ / π θ) := by
    filter_upwards [hrn, hL, hπ] with θ hrnθ hLθ hπθ
    have hpθ : 0 < p θ := by
      change 0 < bayesPosterior μ L π θ
      rw [bayesPosterior_apply]
      exact div_pos (mul_pos hLθ hπθ) hev
    rw [llr_def]
    dsimp only
    rw [hrnθ, ENNReal.toReal_ofReal (div_nonneg hpθ.le hπθ.le)]
  have hllr_int : Integrable (llr P Q) P := by
    rw [integrable_congr (hPQ.ae_eq (hQμ.ae_eq hllr_ae)),
      integrable_withDensity_iff_integrable_smul₀' hp_int.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hint_kl.congr ?_
    filter_upwards [hL, hπ] with θ hLθ hπθ
    have hpθ : 0 ≤ p θ := by
      change 0 ≤ bayesPosterior μ L π θ
      rw [bayesPosterior_apply]
      exact div_nonneg (mul_nonneg hLθ.le hπθ.le) hev.le
    rw [ENNReal.toReal_ofReal hpθ, smul_eq_mul]
  rw [toReal_klDiv_of_measure_eq hPQ (hP_univ.trans hQ_univ.symm),
    integral_withDensity_eq_integral_toReal_smul₀ hp_int.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hllr_ae, hL, hπ] with θ hllrθ hLθ hπθ
  have hpθ : 0 ≤ p θ := by
    change 0 ≤ bayesPosterior μ L π θ
    rw [bayesPosterior_apply]
    exact div_nonneg (mul_nonneg hLθ.le hπθ.le) hev.le
  rw [ENNReal.toReal_ofReal hpθ, smul_eq_mul, hllrθ]

/-! ### 4. Rényi Entropy and Jackson `q`-Derivative Identity (Eqs. (71)–(75)) -/

/-- Rényi entropy of order `α` of a probability density `p` with respect to `μ`:
`S_α(p) = -(1 / (α - 1)) ln ∫ p(θ)^α dμ(θ)` (Eq. (71)). -/
noncomputable def renyiEntropyDensity {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (p : Θ → ℝ) (α : ℝ) : ℝ :=
  -(1 / (α - 1)) * Real.log (∫ θ, p θ ^ α ∂μ)

theorem renyiEntropyDensity_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (p : Θ → ℝ) (α : ℝ) :
    renyiEntropyDensity μ p α = -(1 / (α - 1)) * Real.log (∫ θ, p θ ^ α ∂μ) := by rfl

/-- Tempered Boltzmann/Gibbs posterior density
`p(θ | y)_{T_0} = Z_Φ[T_0, J]⁻¹ exp(-Φ_J(θ) / T_0)` at reference temperature `T_0` (Eq. (72)). -/
noncomputable def temperedPotentialPosterior {n : ℕ} (μ : Measure (Fin n → ℝ))
    (Φ : (Fin n → ℝ) → ℝ) (T₀ : ℝ) (J : Fin n → ℝ) (θ : Fin n → ℝ) : ℝ :=
  (potentialPartition μ Φ T₀ J)⁻¹ * Real.exp (-(shiftedPotential Φ J θ) / T₀)

theorem temperedPotentialPosterior_def {n : ℕ} (μ : Measure (Fin n → ℝ))
    (Φ : (Fin n → ℝ) → ℝ) (T₀ : ℝ) (J : Fin n → ℝ) (θ : Fin n → ℝ) :
    temperedPotentialPosterior μ Φ T₀ J θ =
      (potentialPartition μ Φ T₀ J)⁻¹ * Real.exp (-(shiftedPotential Φ J θ) / T₀) := by rfl

@[simp]
theorem temperedPotentialPosterior_apply {n : ℕ} (μ : Measure (Fin n → ℝ))
    (Φ : (Fin n → ℝ) → ℝ) (T₀ : ℝ) (J : Fin n → ℝ) (θ : Fin n → ℝ) :
    temperedPotentialPosterior μ Φ T₀ J θ =
      (potentialPartition μ Φ T₀ J)⁻¹ * Real.exp (-(shiftedPotential Φ J θ) / T₀) := by rfl

/-- At `T_0 = 1` and `J = 0`, when `L(θ) π(θ) = exp(-Φ(θ))`, the tempered posterior density
recovers the Bayesian posterior `p(θ | y)` (Eq. (72)). -/
theorem temperedPotentialPosterior_one_zero {n : ℕ} (μ : Measure (Fin n → ℝ))
    (L π Φ : (Fin n → ℝ) → ℝ) (hLπ : ∀ θ, L θ * π θ = Real.exp (-Φ θ)) (θ : Fin n → ℝ) :
    temperedPotentialPosterior μ Φ 1 0 θ = bayesPosterior μ L π θ := by
  have hZ : potentialPartition μ Φ 1 0 = bayesEvidence μ L π := by
    rw [← bayesPartition_eq_potentialPartition μ L π Φ hLπ 1 0, bayesPartition_one_zero]
  rw [temperedPotentialPosterior_apply, hZ, bayesPosterior_apply, shiftedPotential_apply, hLπ θ]
  simp [div_eq_inv_mul]

/-- Rényi entropy of the tempered Boltzmann posterior at temperature `T_0`:
`S_α(p_{T_0}) = (1 / (1 - α)) (ln Z_Φ[T_0 / α, J] - α ln Z_Φ[T_0, J])` (Eq. (92)). -/
theorem renyiEntropyDensity_temperedPosterior_eq {n : ℕ} (μ : Measure (Fin n → ℝ))
    (Φ : (Fin n → ℝ) → ℝ) {T₀ α : ℝ} (hT₀ : 0 < T₀) (hα : 0 < α) (hα1 : α ≠ 1)
    (J : Fin n → ℝ) (hZ₀ : 0 < potentialPartition μ Φ T₀ J)
    (hZα : 0 < potentialPartition μ Φ (T₀ / α) J) :
    renyiEntropyDensity μ (temperedPotentialPosterior μ Φ T₀ J) α =
      (1 / (1 - α)) *
        (Real.log (potentialPartition μ Φ (T₀ / α) J) -
          α * Real.log (potentialPartition μ Φ T₀ J)) := by
  rw [renyiEntropyDensity_def]
  have hint_eq : ∫ θ, (temperedPotentialPosterior μ Φ T₀ J θ) ^ α ∂μ =
      ((potentialPartition μ Φ T₀ J)⁻¹) ^ α * potentialPartition μ Φ (T₀ / α) J := by
    have hfun : (fun θ ↦ (temperedPotentialPosterior μ Φ T₀ J θ) ^ α) =
        fun θ ↦ ((potentialPartition μ Φ T₀ J)⁻¹) ^ α *
          Real.exp (-(shiftedPotential Φ J θ) / (T₀ / α)) := by
      ext θ
      rw [temperedPotentialPosterior_apply,
        Real.mul_rpow (inv_nonneg.mpr hZ₀.le) (Real.exp_nonneg _), ← Real.exp_mul]
      congr 2
      field_simp [hT₀.ne', hα.ne']
    rw [hfun, integral_const_mul, ← potentialPartition_def]
  have hpow_pos : 0 < ((potentialPartition μ Φ T₀ J)⁻¹) ^ α :=
    Real.rpow_pos_of_pos (inv_pos.mpr hZ₀) α
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  have hα1' : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  rw [hint_eq, Real.log_mul hpow_pos.ne' hZα.ne',
    Real.log_rpow (inv_pos.mpr hZ₀) α, Real.log_inv]
  field_simp [h1α, hα1']
  ring

/-- Difference-quotient representation of the Rényi entropy in terms of the Gibbs free energy
`G(T) = -T ln Z_Φ[T, J]` at `T = T_0 / α`:
`S_α(p_{T_0}) = -(G(T_0 / α) - G(T_0)) / (T_0 / α - T_0)` (Eq. (92)). -/
theorem renyiEntropyDensity_temperedPosterior_eq_neg_gibbs_slope {n : ℕ}
    (μ : Measure (Fin n → ℝ)) (Φ : (Fin n → ℝ) → ℝ) {T₀ α : ℝ} (hT₀ : 0 < T₀)
    (hα : 0 < α) (hα1 : α ≠ 1) (J : Fin n → ℝ)
    (hZ₀ : 0 < potentialPartition μ Φ T₀ J)
    (hZα : 0 < potentialPartition μ Φ (T₀ / α) J) :
    renyiEntropyDensity μ (temperedPotentialPosterior μ Φ T₀ J) α =
      -(gibbsFreeEnergy (fun t ↦ potentialPartition μ Φ t J) (T₀ / α) -
        gibbsFreeEnergy (fun t ↦ potentialPartition μ Φ t J) T₀) / (T₀ / α - T₀) := by
  rw [renyiEntropyDensity_temperedPosterior_eq μ Φ hT₀ hα hα1 J hZ₀ hZα,
    gibbsFreeEnergy_apply, gibbsFreeEnergy_apply]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  field_simp [hT₀.ne', hα.ne', h1α]
  ring

/-- Jackson `q`-derivative identity at `T_0 = 1` with `q = 1 / α`:
`S_α(p_1) = -QCalculus.qDeriv (1 / α) (t ↦ G(t)) 1` (Eq. (94)). -/
theorem renyiEntropyDensity_temperedPosterior_one_eq_neg_qDeriv {n : ℕ}
    (μ : Measure (Fin n → ℝ)) (Φ : (Fin n → ℝ) → ℝ) {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (J : Fin n → ℝ) (hZ₁ : 0 < potentialPartition μ Φ 1 J)
    (hZα : 0 < potentialPartition μ Φ (1 / α) J) :
    renyiEntropyDensity μ (temperedPotentialPosterior μ Φ 1 J) α =
      -QCalculus.qDeriv (1 / α)
        (fun t ↦ gibbsFreeEnergy (fun s ↦ potentialPartition μ Φ s J) t) 1 := by
  rw [renyiEntropyDensity_temperedPosterior_eq_neg_gibbs_slope μ Φ zero_lt_one hα hα1 J hZ₁ hZα,
    QCalculus.qDeriv_of_ne_zero (one_ne_zero)]
  have h1α : 1 - 1 / α ≠ 0 := by
    rw [ne_eq, sub_eq_zero, eq_comm, div_eq_one_iff_eq hα.ne']
    exact Ne.symm hα1
  field_simp [hα.ne', h1α]
  ring

/-- As `q → 1` along `q ≠ 1`, Jackson's `q`-derivative `(D_q g)(1)` converges to the ordinary
derivative `g'(1)` for any function `g : ℝ → ℝ` differentiable at `1` (line 636). -/
theorem tendsto_qDeriv_at_one {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g 1) :
    Filter.Tendsto (fun q : ℝ ↦ QCalculus.qDeriv q g 1) (𝓝[≠] 1) (nhds (deriv g 1)) := by
  have hsl : Filter.Tendsto (slope g 1) (𝓝[≠] 1) (nhds (deriv g 1)) :=
    hg.hasDerivAt.tendsto_slope
  refine hsl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [QCalculus.qDeriv_of_ne_zero one_ne_zero, slope_def_field, mul_one, mul_one]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (ne_of_mem_of_not_mem (mem_singleton 1) hq)
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_mem_of_not_mem (mem_singleton 1) hq).symm
  field_simp [hq1, h1q]
  ring

/-- As `α → 1` along `α ≠ 1`, `-QCalculus.qDeriv (1 / α) (gibbsFreeEnergy Z) 1` converges to
Shannon's thermodynamic information entropy `thermoEntropy Z 1` (Eq. (94), line 636). -/
theorem tendsto_neg_qDeriv_gibbsFreeEnergy_one {Z : ℝ → ℝ}
    (hZ : DifferentiableAt ℝ Z 1) (hZ1 : Z 1 ≠ 0) :
    Filter.Tendsto (fun α : ℝ ↦ -QCalculus.qDeriv (1 / α) (gibbsFreeEnergy Z) 1)
      (𝓝[≠] 1) (nhds (thermoEntropy Z 1)) := by
  have hlog : HasDerivAt (fun t ↦ Real.log (Z t)) (deriv Z 1 / Z 1) 1 :=
    hZ.hasDerivAt.log hZ1
  have hG : HasDerivAt (gibbsFreeEnergy Z) (-thermoEntropy Z 1) 1 := by
    have hmul : HasDerivAt (fun t ↦ -t * Real.log (Z t))
        (-1 * Real.log (Z 1) + -1 * (deriv Z 1 / Z 1)) 1 :=
      (hasDerivAt_id (1 : ℝ)).neg.mul hlog
    have hfun : gibbsFreeEnergy Z = fun t ↦ -t * Real.log (Z t) :=
      funext (gibbsFreeEnergy_def Z)
    rw [hfun]
    convert hmul using 1
    rw [thermoEntropy_eq_log_add_mul_deriv hZ hZ1]
    ring
  have hq_lim : Filter.Tendsto (fun q : ℝ ↦ QCalculus.qDeriv q (gibbsFreeEnergy Z) 1)
      (𝓝[≠] 1) (nhds (-thermoEntropy Z 1)) := by
    simpa only [hG.deriv] using tendsto_qDeriv_at_one hG.differentiableAt
  have hinv_tendsto : Filter.Tendsto (fun α : ℝ ↦ (1 : ℝ) / α) (𝓝[≠] 1) (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hdiv : Filter.Tendsto (fun α : ℝ ↦ (1 : ℝ) / α) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) / 1)) :=
        tendsto_const_nhds.div tendsto_id one_ne_zero
      rw [div_one] at hdiv
      exact hdiv.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_ne.mem_nhds (one_ne_zero : (1 : ℝ) ≠ 0))] with α hα1 hα0
      rw [mem_compl_iff, mem_singleton_iff, div_eq_one_iff_eq hα0]
      exact Ne.symm hα1
  simpa using (hq_lim.comp hinv_tendsto).neg

/-- Recovery of Shannon's thermodynamic entropy `S(1)` as the `α → 1` limit of the Rényi entropy
`S_α(p_1)` of the Boltzmann posterior (Eq. (94), lines 636–641). -/
theorem tendsto_renyiEntropyDensity_temperedPosterior_one {n : ℕ}
    (μ : Measure (Fin n → ℝ)) (Φ : (Fin n → ℝ) → ℝ) (J : Fin n → ℝ)
    (hZ : DifferentiableAt ℝ (fun t ↦ potentialPartition μ Φ t J) 1)
    (hZ1 : 0 < potentialPartition μ Φ 1 J) :
    Filter.Tendsto (fun α : ℝ ↦ renyiEntropyDensity μ (temperedPotentialPosterior μ Φ 1 J) α)
      (𝓝[≠] 1) (nhds (thermoEntropy (fun t ↦ potentialPartition μ Φ t J) 1)) := by
  have hlim := tendsto_neg_qDeriv_gibbsFreeEnergy_one hZ hZ1.ne'
  refine hlim.congr' ?_
  have hcont_inv : ContinuousAt (fun α : ℝ ↦ (1 : ℝ) / α) 1 :=
    continuousAt_const.div continuousAt_id one_ne_zero
  have hZ_cont_div : ContinuousAt (fun t ↦ potentialPartition μ Φ t J) ((1 : ℝ) / 1) := by
    simpa only [div_one] using hZ.continuousAt
  have hcont_Z : ContinuousAt (fun α : ℝ ↦ potentialPartition μ Φ ((1 : ℝ) / α) J) 1 :=
    hZ_cont_div.comp hcont_inv
  have hev_pos : ∀ᶠ α in 𝓝[≠] (1 : ℝ), 0 < potentialPartition μ Φ (1 / α) J :=
    nhdsWithin_le_nhds (hcont_Z.eventually (lt_mem_nhds (by simpa only [div_one] using hZ1)))
  have hev_α_pos : ∀ᶠ α in 𝓝[≠] (1 : ℝ), 0 < α :=
    nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, hev_α_pos, hev_pos] with α hα1 hα0 hZα
  exact (renyiEntropyDensity_temperedPosterior_one_eq_neg_qDeriv μ Φ hα0 hα1 J hZ1 hZα).symm

end

end Papers.arxiv_2411_13625
