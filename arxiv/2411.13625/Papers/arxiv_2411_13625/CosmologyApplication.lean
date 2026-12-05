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
public import Papers.arxiv_2411_13625.ParametricTransition
public import Papers.arxiv_2411_13625.GaussianThermodynamics
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Cosmology Application, Maximum-Entropy Bound, and Source Discrepancy Disproofs

Formalization of Section 8 (`sect_cosmology_application`, `partition_info_new.tex`, lines 717–791,
Eqs. (108)–(113)) of `arXiv:2411.13625v1` under standard Lean axioms, together with compiling
counterexamples for all four verified source discrepancies across the paper.

## Main declarations

* `flatWCDMHubble`, `supernovaHubble70`, `luminosityDistance`, `distanceModulus`,
  `snIaLogLikelihood`, `snIaLikelihood`: flat `wCDM` Hubble function `H(a)`, luminosity distance
  `d_L(a)`, distance modulus `μ(a)`, and SNIa Gaussian chi-squared likelihood `L(y | Ω_m, w_0)`
  (Eqs. (108)–(111)).
* `posteriorPartition`, `bayesPartition_zero_eq_posteriorPartition`, `posteriorPartition_one`,
  `tendsto_posteriorPartition_atTop`, `tendsto_evidence_rpow_nhdsGT_zero_of_gt_one`,
  `tendsto_evidence_rpow_nhdsGT_zero_of_lt_one`: posterior-factorized Bayes partition function
  `Z[T] = p(y)^{1/T} ∫ dμ(θ) p(θ | y)^{1/T}` (Eq. (112)), `T = 1` evidence recovery, high-`T`
  convergence to parameter-space volume, and low-`T` evidence scaling.
* `posteriorGibbsFreeEnergy_eq`: sharp Gibbs free energy
  `G[T] = -ln p(y) - T ln ∫ dμ(θ) p(θ | y)^{1/T}` (sharp Eq. (113)).
* `shannonEntropy`, `shannonEntropy_le_of_kl_nonneg`, `shannonEntropy_le_gaussianEntropy`:
  Shannon entropy bound via Gibbs' inequality `D_KL[p, g] ≥ 0` and specialization to a
  multivariate Gaussian density matching the second-moment matrix `S`.
* `renyiEntropy`, `erratum_eq14_counterexample`, `erratum_eq30_counterexample`,
  `erratum_eq73_eq75_counterexample`, `erratum_eq93_counterexample`: concrete 1D Gaussian
  disproofs of the four verified source discrepancies in compiled Eqs. (15), (34), (92)/(94),
  and (113).

## Source correspondence

* Section 8 (`partition_info_new.tex`, lines 717–791, Eqs. (108)–(113)): SNIa cosmological model,
  posterior-factorized partition function `Z[T]`, high/low temperature asymptotics, sharp Gibbs
  free energy `G[T]`, and Gaussian entropy maximization bound (see `README.md ## Formalization
  Notes`
  for Eq. (113)).
-/

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability

open scoped BigOperators Topology RealInnerProductSpace

namespace Papers.arxiv_2411_13625

public section

/-! ### 1. SNIa Cosmological Distance-Redshift Model and Gaussian Likelihood (Eqs. (108)–(111)) -/

/-- Flat `wCDM` Hubble function `H(a) = H₀⁻² (Ω_m a⁻³ + (1 - Ω_m) a⁻³⁽¹⁺ʷ⁰⁾)` (Eq. (110)). -/
noncomputable def flatWCDMHubble (H₀ Om w₀ a : ℝ) : ℝ :=
  H₀ ^ (-2 : ℝ) * (Om * a ^ (-3 : ℝ) + (1 - Om) * a ^ (-3 * (1 + w₀)))

theorem flatWCDMHubble_def (H₀ Om w₀ a : ℝ) :
    flatWCDMHubble H₀ Om w₀ a =
      H₀ ^ (-2 : ℝ) * (Om * a ^ (-3 : ℝ) + (1 - Om) * a ^ (-3 * (1 + w₀))) := by rfl

@[simp]
theorem flatWCDMHubble_apply (H₀ Om w₀ a : ℝ) :
    flatWCDMHubble H₀ Om w₀ a =
      H₀ ^ (-2 : ℝ) * (Om * a ^ (-3 : ℝ) + (1 - Om) * a ^ (-3 * (1 + w₀))) := by rfl

/-- Hubble function specialized to the SNIa reference value `H₀ = 70 km/s/Mpc` (line 734). -/
noncomputable def supernovaHubble70 (Om w₀ a : ℝ) : ℝ :=
  flatWCDMHubble 70 Om w₀ a

theorem supernovaHubble70_def (Om w₀ a : ℝ) :
    supernovaHubble70 Om w₀ a = flatWCDMHubble 70 Om w₀ a := by rfl

@[simp]
theorem supernovaHubble70_apply (Om w₀ a : ℝ) :
    supernovaHubble70 Om w₀ a = flatWCDMHubble 70 Om w₀ a := by rfl

/-- At the present epoch `a = 1`, `H(1) = H₀⁻²` independently of `(Ω_m, w_0)`. -/
theorem flatWCDMHubble_one (H₀ Om w₀ : ℝ) :
    flatWCDMHubble H₀ Om w₀ 1 = H₀ ^ (-2 : ℝ) := by
  simp [flatWCDMHubble_apply]

/-- For `0 < H₀`, `0 < Ω_m < 1`, and `0 < a`, the flat `wCDM` Hubble function is positive. -/
theorem flatWCDMHubble_pos {H₀ Om a : ℝ} (w₀ : ℝ) (hH₀ : 0 < H₀) (hOm0 : 0 < Om) (hOm1 : Om < 1)
    (ha : 0 < a) :
    0 < flatWCDMHubble H₀ Om w₀ a := by
  rw [flatWCDMHubble_apply]
  have h1 : 0 < H₀ ^ (-2 : ℝ) := Real.rpow_pos_of_pos hH₀ _
  have h2 : 0 < a ^ (-3 : ℝ) := Real.rpow_pos_of_pos ha _
  have h3 : 0 < a ^ (-3 * (1 + w₀)) := Real.rpow_pos_of_pos ha _
  have hOm' : 0 < 1 - Om := sub_pos.mpr hOm1
  exact mul_pos h1 (add_pos (mul_pos hOm0 h2) (mul_pos hOm' h3))

/-- Luminosity distance `d_L(a) = (c / a) ∫_{a}^{1} (a'² H(a'))⁻¹ da'` in a spatially flat
`wCDM` universe (Eq. (109)). -/
noncomputable def luminosityDistance (c H₀ Om w₀ a : ℝ) : ℝ :=
  (c / a) * ∫ a' in a..1, (a' ^ 2 * flatWCDMHubble H₀ Om w₀ a')⁻¹

theorem luminosityDistance_def (c H₀ Om w₀ a : ℝ) :
    luminosityDistance c H₀ Om w₀ a =
      (c / a) * ∫ a' in a..1, (a' ^ 2 * flatWCDMHubble H₀ Om w₀ a')⁻¹ := by rfl

@[simp]
theorem luminosityDistance_apply (c H₀ Om w₀ a : ℝ) :
    luminosityDistance c H₀ Om w₀ a =
      (c / a) * ∫ a' in a..1, (a' ^ 2 * flatWCDMHubble H₀ Om w₀ a')⁻¹ := by rfl

/-- At `a = 1` (`z = 0`), the luminosity distance vanishes. -/
theorem luminosityDistance_one (c H₀ Om w₀ : ℝ) :
    luminosityDistance c H₀ Om w₀ 1 = 0 := by
  rw [luminosityDistance_apply, intervalIntegral.integral_same, mul_zero]

/-- For `0 < c`, `0 < H₀`, `0 < Ω_m < 1`, and `0 < a < 1`, the luminosity distance `d_L(a)` is
strictly positive. -/
theorem luminosityDistance_pos {c H₀ Om a : ℝ} (w₀ : ℝ) (hc : 0 < c) (hH₀ : 0 < H₀)
    (hOm0 : 0 < Om) (hOm1 : Om < 1) (ha0 : 0 < a) (ha1 : a < 1) :
    0 < luminosityDistance c H₀ Om w₀ a := by
  rw [luminosityDistance_apply]
  have hden_pos : ∀ x ∈ Icc a 1, 0 < x ^ 2 * flatWCDMHubble H₀ Om w₀ x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le ha0 hx.1
    exact mul_pos (sq_pos_of_pos hxpos) (flatWCDMHubble_pos w₀ hH₀ hOm0 hOm1 hxpos)
  have hcont : ContinuousOn (fun x ↦ (x ^ 2 * flatWCDMHubble H₀ Om w₀ x)⁻¹) (Icc a 1) := by
    refine ContinuousOn.inv₀ ?_ (fun x hx ↦ (hden_pos x hx).ne')
    refine (continuousOn_pow 2).mul ?_
    have hfun : flatWCDMHubble H₀ Om w₀ =
        fun x ↦ H₀ ^ (-2 : ℝ) * (Om * x ^ (-3 : ℝ) + (1 - Om) * x ^ (-3 * (1 + w₀))) :=
      funext fun x ↦ flatWCDMHubble_apply H₀ Om w₀ x
    rw [hfun]
    refine continuousOn_const.mul (ContinuousOn.add ?_ ?_)
    · exact continuousOn_const.mul
        (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (lt_of_lt_of_le ha0 hx.1).ne')
    · exact continuousOn_const.mul
        (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (lt_of_lt_of_le ha0 hx.1).ne')
  have hint : 0 < ∫ x in a..1, (x ^ 2 * flatWCDMHubble H₀ Om w₀ x)⁻¹ :=
    intervalIntegral.integral_pos ha1 hcont
      (fun x hx ↦ inv_nonneg.mpr (hden_pos x ⟨hx.1.le, hx.2⟩).le)
      ⟨1, right_mem_Icc.mpr ha1.le, inv_pos.mpr (hden_pos 1 (right_mem_Icc.mpr ha1.le))⟩
  exact mul_pos (div_pos hc ha0) hint

/-- Cosmological distance modulus `μ(d_L) = 5 log₁₀(d_L) + 10` (Eq. (108)). -/
noncomputable def distanceModulus (dL : ℝ) : ℝ :=
  5 * Real.logb 10 dL + 10

theorem distanceModulus_def (dL : ℝ) :
    distanceModulus dL = 5 * Real.logb 10 dL + 10 := by rfl

@[simp]
theorem distanceModulus_apply (dL : ℝ) :
    distanceModulus dL = 5 * Real.logb 10 dL + 10 := by rfl

/-- SNIa Gaussian chi-squared log-likelihood
`ln L(y | Ω_m, w_0) = -(1 / 2) ∑_i ((μ_i - μ(a_i | Ω_m, w_0)) / σ_i)²` (Eq. (111)). -/
noncomputable def snIaLogLikelihood {N : ℕ} (c H₀ : ℝ) (aObs muObs sigma : Fin N → ℝ)
    (Om w₀ : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∑ i : Fin N,
    ((muObs i - distanceModulus (luminosityDistance c H₀ Om w₀ (aObs i))) / sigma i) ^ 2

theorem snIaLogLikelihood_def {N : ℕ} (c H₀ : ℝ) (aObs muObs sigma : Fin N → ℝ) (Om w₀ : ℝ) :
    snIaLogLikelihood c H₀ aObs muObs sigma Om w₀ =
      -(1 / 2 : ℝ) * ∑ i : Fin N,
        ((muObs i - distanceModulus (luminosityDistance c H₀ Om w₀ (aObs i))) / sigma i) ^ 2 := by
  rfl

@[simp]
theorem snIaLogLikelihood_apply {N : ℕ} (c H₀ : ℝ) (aObs muObs sigma : Fin N → ℝ) (Om w₀ : ℝ) :
    snIaLogLikelihood c H₀ aObs muObs sigma Om w₀ =
      -(1 / 2 : ℝ) * ∑ i : Fin N,
        ((muObs i - distanceModulus (luminosityDistance c H₀ Om w₀ (aObs i))) / sigma i) ^ 2 := by
  rfl

/-- SNIa Gaussian likelihood `L(y | Ω_m, w_0) = exp(ln L(y | Ω_m, w_0))` (Eq. (111)). -/
noncomputable def snIaLikelihood {N : ℕ} (c H₀ : ℝ) (aObs muObs sigma : Fin N → ℝ)
    (Om w₀ : ℝ) : ℝ :=
  Real.exp (snIaLogLikelihood c H₀ aObs muObs sigma Om w₀)

theorem snIaLikelihood_def {N : ℕ} (c H₀ : ℝ) (aObs muObs sigma : Fin N → ℝ) (Om w₀ : ℝ) :
    snIaLikelihood c H₀ aObs muObs sigma Om w₀ =
      Real.exp (snIaLogLikelihood c H₀ aObs muObs sigma Om w₀) := by rfl

@[simp]
theorem snIaLikelihood_apply {N : ℕ} (c H₀ : ℝ) (aObs muObs sigma : Fin N → ℝ) (Om w₀ : ℝ) :
    snIaLikelihood c H₀ aObs muObs sigma Om w₀ =
      Real.exp (snIaLogLikelihood c H₀ aObs muObs sigma Om w₀) := by rfl

/-- The SNIa Gaussian likelihood is strictly positive. -/
theorem snIaLikelihood_pos {N : ℕ} (c H₀ : ℝ) (aObs muObs sigma : Fin N → ℝ) (Om w₀ : ℝ) :
    0 < snIaLikelihood c H₀ aObs muObs sigma Om w₀ :=
  Real.exp_pos _

/-- The unnormalized SNIa Gaussian likelihood is bounded above by `1`. -/
theorem snIaLikelihood_le_one {N : ℕ} (c H₀ : ℝ) (aObs muObs sigma : Fin N → ℝ) (Om w₀ : ℝ) :
    snIaLikelihood c H₀ aObs muObs sigma Om w₀ ≤ 1 := by
  rw [snIaLikelihood_apply, Real.exp_le_one_iff, snIaLogLikelihood_apply]
  have hsum : 0 ≤ ∑ i : Fin N,
      ((muObs i - distanceModulus (luminosityDistance c H₀ Om w₀ (aObs i))) / sigma i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-! ### 2. Posterior-Factorized Partition Function and Temperature Asymptotics (Eq. (112)) -/

/-- Posterior-factorized Bayes partition function
`Z[T] = p(y)^{1 / T} ∫ dμ(θ) p(θ | y)^{1 / T}` (Eq. (112)). -/
noncomputable def posteriorPartition {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (T : ℝ) : ℝ :=
  bayesEvidence μ L π ^ (1 / T) * ∫ θ, bayesPosterior μ L π θ ^ (1 / T) ∂μ

theorem posteriorPartition_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (T : ℝ) :
    posteriorPartition μ L π T =
      bayesEvidence μ L π ^ (1 / T) * ∫ θ, bayesPosterior μ L π θ ^ (1 / T) ∂μ := by rfl

/-- Equivalence `Z[T, 0] = p(y)^{1 / T} ∫ dμ(θ) p(θ | y)^{1 / T}` of the likelihood-prior and
posterior-factorized Bayes partition functions when `0 < p(y)` and `0 ≤ L(θ) π(θ)` (Eq. (112)). -/
theorem bayesPartition_zero_eq_posteriorPartition {n : ℕ} (μ : Measure (Fin n → ℝ))
    (L π : (Fin n → ℝ) → ℝ) (T : ℝ) (hev : 0 < bayesEvidence μ L π)
    (hLπ : ∀ θ, 0 ≤ L θ * π θ) :
    bayesPartition μ L π T 0 = posteriorPartition μ L π T := by
  rw [bayesPartition_def, posteriorPartition_def]
  have hpow_ne : bayesEvidence μ L π ^ (1 / T) ≠ 0 := (Real.rpow_pos_of_pos hev _).ne'
  have hcongr : (fun θ : Fin n → ℝ ↦ bayesPosterior μ L π θ ^ (1 / T)) =
      fun θ ↦ (bayesEvidence μ L π ^ (1 / T))⁻¹ * (L θ * π θ) ^ (1 / T) := by
    ext θ
    rw [bayesPosterior_apply, Real.div_rpow (hLπ θ) hev.le, div_eq_inv_mul]
  rw [hcongr, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hpow_ne, one_mul]
  congr 1 with θ
  simp

/-- At `T = 1`, `posteriorPartition μ L π 1` recovers the Bayesian evidence `p(y)` whenever
`p(y) ≠ 0` (line 748). -/
theorem posteriorPartition_one {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (hev : bayesEvidence μ L π ≠ 0) :
    posteriorPartition μ L π 1 = bayesEvidence μ L π := by
  rw [posteriorPartition_def, div_one, Real.rpow_one]
  have hint : (∫ θ, bayesPosterior μ L π θ ^ (1 : ℝ) ∂μ) = 1 := by
    simpa only [Real.rpow_one] using integral_bayesPosterior_eq_one μ L π hev
  rw [hint, mul_one]

private lemma tendsto_const_rpow_one_div_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ ↦ c ^ (1 / T)) atTop (𝓝 1) := by
  have hcomp : Tendsto (fun T : ℝ ↦ c ^ T⁻¹) atTop (𝓝 (c ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow hc.ne').tendsto.comp tendsto_inv_atTop_zero
  simpa only [one_div, Real.rpow_zero] using hcomp

/-- High-temperature limit `T → +∞`: `p(y)^{1 / T} → 1` and `p(θ | y)^{1 / T} → 1`, so `Z[T]`
converges to the invariant parameter-space volume `μ.real Set.univ` under dominated convergence
(line 755). -/
theorem tendsto_posteriorPartition_atTop {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (hev : 0 < bayesEvidence μ L π)
    (hpost_pos : ∀ᵐ θ ∂μ, 0 < bayesPosterior μ L π θ)
    (hmeas : ∀ᶠ T : ℝ in atTop,
      AEStronglyMeasurable (fun θ ↦ bayesPosterior μ L π θ ^ (1 / T)) μ)
    {bound : Θ → ℝ} (hbound_int : Integrable bound μ)
    (hbound : ∀ᶠ T : ℝ in atTop, ∀ᵐ θ ∂μ, ‖bayesPosterior μ L π θ ^ (1 / T)‖ ≤ bound θ) :
    Tendsto (posteriorPartition μ L π) atTop (𝓝 (μ.real Set.univ)) := by
  have hev_lim : Tendsto (fun T : ℝ ↦ bayesEvidence μ L π ^ (1 / T)) atTop (𝓝 1) :=
    tendsto_const_rpow_one_div_atTop hev
  have hint_lim : Tendsto (fun T : ℝ ↦ ∫ θ, bayesPosterior μ L π θ ^ (1 / T) ∂μ) atTop
      (𝓝 (∫ _ : Θ, (1 : ℝ) ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence bound hmeas hbound hbound_int
      (hpost_pos.mono fun θ hθ ↦ tendsto_const_rpow_one_div_atTop hθ)
  have hvol : (∫ _ : Θ, (1 : ℝ) ∂μ) = μ.real Set.univ := by
    simp [integral_const, smul_eq_mul]
  rw [hvol] at hint_lim
  have hmul := hev_lim.mul hint_lim
  rw [one_mul] at hmul
  have heq : posteriorPartition μ L π =
      fun T ↦ bayesEvidence μ L π ^ (1 / T) * ∫ θ, bayesPosterior μ L π θ ^ (1 / T) ∂μ :=
    funext fun T ↦ posteriorPartition_def μ L π T
  rw [heq]
  exact hmul

/-- Low-temperature evidence divergence `p(y)^{1 / T} → +∞` as `T → 0⁺` when `1 < p(y)`
(line 755). -/
theorem tendsto_evidence_rpow_nhdsGT_zero_of_gt_one {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) (L π : Θ → ℝ) (hev : 1 < bayesEvidence μ L π) :
    Tendsto (fun T : ℝ ↦ bayesEvidence μ L π ^ (1 / T)) (𝓝[>] 0) atTop := by
  have hcomp := (tendsto_rpow_atTop_of_base_gt_one _ hev).comp tendsto_inv_nhdsGT_zero
  simpa only [Function.comp_def, one_div] using hcomp

/-- Low-temperature evidence decay `p(y)^{1 / T} → 0` as `T → 0⁺` when `0 < p(y) < 1`
(line 755). -/
theorem tendsto_evidence_rpow_nhdsGT_zero_of_lt_one {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) (L π : Θ → ℝ) (hev0 : 0 < bayesEvidence μ L π)
    (hev1 : bayesEvidence μ L π < 1) :
    Tendsto (fun T : ℝ ↦ bayesEvidence μ L π ^ (1 / T)) (𝓝[>] 0) (𝓝 0) := by
  have hcomp :=
    (tendsto_rpow_atTop_of_base_lt_one _ (by linarith) hev1).comp tendsto_inv_nhdsGT_zero
  simpa only [Function.comp_def, one_div] using hcomp

/-! ### 3. Gibbs Free Energy of Posterior-Factorized Partition Function (Sharp Eq. (113)) -/

/-- Sharp Gibbs free energy `G[T] = -T ln Z[T] = -ln p(y) - T ln ∫ dμ(θ) p(θ | y)^{1 / T}` for
`T ≠ 0` when `0 < p(y)` and `0 < ∫ dμ(θ) p(θ | y)^{1 / T}` (sharp Eq. (113)). -/
theorem posteriorGibbsFreeEnergy_eq {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) {T : ℝ} (hT : T ≠ 0) (hev : 0 < bayesEvidence μ L π)
    (hint : 0 < ∫ θ, bayesPosterior μ L π θ ^ (1 / T) ∂μ) :
    gibbsFreeEnergy (posteriorPartition μ L π) T =
      -Real.log (bayesEvidence μ L π) -
        T * Real.log (∫ θ, bayesPosterior μ L π θ ^ (1 / T) ∂μ) := by
  rw [gibbsFreeEnergy_apply, posteriorPartition_def,
    Real.log_mul (Real.rpow_pos_of_pos hev _).ne' hint.ne', Real.log_rpow hev (1 / T)]
  field_simp [hT]
  ring

/-! ### 4. Shannon Entropy Maximization Bound via Gibbs' Inequality (lines 771–778) -/

/-- Differential Shannon information entropy `S(p) = -∫ p(θ) ln p(θ) dμ(θ)`. -/
noncomputable def shannonEntropy {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (p : Θ → ℝ) : ℝ :=
  -∫ θ, p θ * Real.log (p θ) ∂μ

theorem shannonEntropy_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) (p : Θ → ℝ) :
    shannonEntropy μ p = -∫ θ, p θ * Real.log (p θ) ∂μ := by rfl

/-- Gibbs' inequality `D_KL[p, g] ≥ 0`: for normalized positive densities `p` and `g`,
`S(p) = -∫ p ln p dμ ≤ -∫ p ln g dμ`. -/
theorem shannonEntropy_le_of_kl_nonneg {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (p g : Θ → ℝ) (hp_pos : ∀ᵐ θ ∂μ, 0 < p θ) (hg_pos : ∀ᵐ θ ∂μ, 0 < g θ)
    (hp_int : Integrable p μ) (hg_int : Integrable g μ)
    (hp_norm : ∫ θ, p θ ∂μ = 1) (hg_norm : ∫ θ, g θ ∂μ = 1)
    (hplogp : Integrable (fun θ ↦ p θ * Real.log (p θ)) μ)
    (hplogg : Integrable (fun θ ↦ p θ * Real.log (g θ)) μ) :
    shannonEntropy μ p ≤ -∫ θ, p θ * Real.log (g θ) ∂μ := by
  have hae : ∀ᵐ θ ∂μ, p θ * Real.log (g θ) - p θ * Real.log (p θ) ≤ g θ - p θ := by
    refine (hp_pos.and hg_pos).mono fun θ ⟨hpθ, hgθ⟩ ↦ ?_
    have hlog : Real.log (g θ / p θ) ≤ g θ / p θ - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hgθ hpθ)
    have hmul := mul_le_mul_of_nonneg_left hlog hpθ.le
    rw [Real.log_div hgθ.ne' hpθ.ne', mul_sub, mul_sub, mul_div_cancel₀ _ hpθ.ne', mul_one] at hmul
    exact hmul
  have hint_le : (∫ θ, p θ * Real.log (g θ) - p θ * Real.log (p θ) ∂μ) ≤ ∫ θ, g θ - p θ ∂μ :=
    integral_mono_ae (hplogg.sub hplogp) (hg_int.sub hp_int) hae
  have hsub_l : (∫ θ, p θ * Real.log (g θ) - p θ * Real.log (p θ) ∂μ) =
      (∫ θ, p θ * Real.log (g θ) ∂μ) - ∫ θ, p θ * Real.log (p θ) ∂μ :=
    integral_sub hplogg hplogp
  have hsub_r : (∫ θ, g θ - p θ ∂μ) = (∫ θ, g θ ∂μ) - ∫ θ, p θ ∂μ :=
    integral_sub hg_int hp_int
  rw [hsub_l, hsub_r, hg_norm, hp_norm, sub_self] at hint_le
  rw [shannonEntropy_def]
  linarith

private lemma integral_multivariateGaussianPDFReal_fin_eq_one {n : ℕ}
    (m : Fin n → ℝ) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ∫ θ : Fin n → ℝ,
      multivariateGaussianPDFReal (WithLp.toLp 2 m) S (WithLp.toLp 2 θ) = 1 := by
  let mE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 m
  have hprob : (multivariateGaussian mE S) Set.univ = 1 := measure_univ
  rw [multivariateGaussian_eq_withDensity hS mE, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ] at hprob
  have hdens_int : ∫ x : EuclideanSpace ℝ (Fin n), multivariateGaussianPDFReal mE S x = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x ↦ (multivariateGaussianPDFReal_pos hS.det_pos mE x).le)
      (measurable_multivariateGaussianPDFReal mE S).aestronglyMeasurable]
    have hpdf : (∫⁻ a : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (multivariateGaussianPDFReal mE S a)) =
        ∫⁻ x : EuclideanSpace ℝ (Fin n), multivariateGaussianPDF mE S x := by
      simp [multivariateGaussianPDF_def]
    rw [hpdf, hprob, ENNReal.toReal_one]
  let e : EuclideanSpace ℝ (Fin n) ≃ᵐ (Fin n → ℝ) :=
    { toEquiv := WithLp.equiv 2 (Fin n → ℝ)
      measurable_toFun := (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable
      measurable_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable }
  have hmp : MeasurePreserving e := PiLp.volume_preserving_ofLp (Fin n)
  have hcomp := (hmp.integral_comp'
    (fun θ : Fin n → ℝ ↦ multivariateGaussianPDFReal mE S (WithLp.toLp 2 θ))).symm
  simpa only [mE, e, MeasurableEquiv.coe_mk, WithLp.equiv_apply, WithLp.toLp_ofLp] using
    hcomp.trans hdens_int

private lemma log_multivariateGaussianPDFReal_fin {n : ℕ} (m : Fin n → ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (θ : Fin n → ℝ) :
    Real.log (multivariateGaussianPDFReal (WithLp.toLp 2 m) S (WithLp.toLp 2 θ)) =
      -((n : ℝ) / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log S.det -
        (1 / 2) * ((θ - m) ⬝ᵥ S⁻¹.mulVec (θ - m)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hdet_pos : 0 < S.det := hS.det_pos
  have hinner :
      ⟪WithLp.toLp 2 θ - WithLp.toLp 2 m,
        S⁻¹.toEuclideanLin (WithLp.toLp 2 θ - WithLp.toLp 2 m)⟫ =
      (θ - m) ⬝ᵥ S⁻¹.mulVec (θ - m) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : (WithLp.toLp 2 θ - WithLp.toLp 2 m).ofLp = θ - m := rfl
    rw [hsub]
    ring
  rw [multivariateGaussianPDFReal_def, Fintype.card_fin,
    Real.log_mul (mul_ne_zero (Real.rpow_pos_of_pos h2pi_pos _).ne'
      (Real.rpow_pos_of_pos hdet_pos _).ne') (Real.exp_ne_zero _),
    Real.log_mul (Real.rpow_pos_of_pos h2pi_pos _).ne' (Real.rpow_pos_of_pos hdet_pos _).ne',
    Real.log_rpow h2pi_pos, Real.log_rpow hdet_pos, Real.log_exp, hinner]
  ring

/-- Maximum-entropy property of the multivariate Gaussian distribution (lines 771–778 & Fig. 6):
any normalized positive probability density `p` on `ℝⁿ` with covariance matrix `S` satisfies
`S(p) ≤ (n / 2) (ln(2 π) + 1) + (1 / 2) ln det S`. -/
theorem shannonEntropy_le_gaussianEntropy {n : ℕ} (p : (Fin n → ℝ) → ℝ)
    (m : Fin n → ℝ) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (hp_pos : ∀ᵐ θ ∂volume, 0 < p θ)
    (hp_int : Integrable p volume)
    (hp_norm : ∫ θ, p θ ∂volume = 1)
    (hplogp : Integrable (fun θ ↦ p θ * Real.log (p θ)) volume)
    (hcov_int : ∀ i j : Fin n, Integrable (fun θ ↦ p θ * ((θ i - m i) * (θ j - m j))) volume)
    (hcov : ∀ i j : Fin n, ∫ θ, p θ * ((θ i - m i) * (θ j - m j)) ∂volume = S i j) :
    shannonEntropy volume p ≤
      gaussianEntropy n 1 + (1 / 2 : ℝ) * Real.log S.det := by
  let g : (Fin n → ℝ) → ℝ :=
    fun θ ↦ multivariateGaussianPDFReal (WithLp.toLp 2 m) S (WithLp.toLp 2 θ)
  have hg_pos : ∀ᵐ θ ∂volume, 0 < g θ :=
    ae_of_all _ fun _ ↦ multivariateGaussianPDFReal_pos hS.det_pos _ _
  have hg_norm : ∫ θ, g θ ∂volume = 1 := integral_multivariateGaussianPDFReal_fin_eq_one m hS
  have hg_int : Integrable g volume := integrable_of_integral_eq_one hg_norm
  have hquad_expand : ∀ θ : Fin n → ℝ,
      p θ * ((θ - m) ⬝ᵥ S⁻¹.mulVec (θ - m)) =
        ∑ i : Fin n, ∑ j : Fin n, S⁻¹ i j * (p θ * ((θ i - m i) * (θ j - m j))) := by
    intro θ
    simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hquad_int : Integrable (fun θ ↦ p θ * ((θ - m) ⬝ᵥ S⁻¹.mulVec (θ - m))) volume := by
    simp_rw [hquad_expand]
    exact integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hcov_int i j).const_mul (S⁻¹ i j)
  set c0 : ℝ := -((n : ℝ) / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log S.det
  have hplogg_eq : (fun θ ↦ p θ * Real.log (g θ)) =
      fun θ ↦ c0 * p θ - (1 / 2) * (p θ * ((θ - m) ⬝ᵥ S⁻¹.mulVec (θ - m))) := by
    ext θ
    dsimp only [g, c0]
    rw [log_multivariateGaussianPDFReal_fin m hS θ]
    ring
  have hplogg : Integrable (fun θ ↦ p θ * Real.log (g θ)) volume := by
    rw [hplogg_eq]
    exact (hp_int.const_mul c0).sub (hquad_int.const_mul (1 / 2))
  have hgibbs := shannonEntropy_le_of_kl_nonneg volume p g hp_pos hg_pos hp_int hg_int
    hp_norm hg_norm hplogp hplogg
  have hquad_val : (∫ θ, p θ * ((θ - m) ⬝ᵥ S⁻¹.mulVec (θ - m)) ∂volume) = (n : ℝ) := by
    simp_rw [hquad_expand]
    rw [integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hcov_int i j).const_mul (S⁻¹ i j)]
    have hterm : ∀ i : Fin n,
        (∫ θ, ∑ j : Fin n, S⁻¹ i j * (p θ * ((θ i - m i) * (θ j - m j))) ∂volume) = 1 := by
      intro i
      rw [integral_finsetSum _ fun j _ ↦ (hcov_int i j).const_mul (S⁻¹ i j)]
      simp_rw [integral_const_mul, hcov]
      have hsymm : ∀ j : Fin n, S i j = S j i := fun j ↦ by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hS.isHermitian j) i
      simp_rw [hsymm]
      have hinv : (S⁻¹ * S) i i = 1 := by
        rw [Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)]
        simp
      simpa only [Matrix.mul_apply] using hinv
    simp [hterm]
  have heval : (-∫ θ, p θ * Real.log (g θ) ∂volume) =
      gaussianEntropy n 1 + (1 / 2 : ℝ) * Real.log S.det := by
    rw [hplogg_eq, integral_sub (hp_int.const_mul c0) (hquad_int.const_mul (1 / 2)),
      integral_const_mul, integral_const_mul, hp_norm, hquad_val, gaussianEntropy_apply]
    simp only [c0, mul_one]
    ring
  exact hgibbs.trans_eq heval

/-! ### 5. Compiling Counterexamples for the Four Verified Source Discrepancies -/

/-- Rényi entropy `S_α(p) = -(1 / (α - 1)) ln ∫ dμ(θ) p(θ)^α` of order `α ≠ 1` (Eq. (86)). -/
noncomputable def renyiEntropy {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (p : Θ → ℝ) (alpha : ℝ) : ℝ :=
  -(1 / (alpha - 1)) * Real.log (∫ θ, p θ ^ alpha ∂μ)

theorem renyiEntropy_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (p : Θ → ℝ) (alpha : ℝ) :
    renyiEntropy μ p alpha = -(1 / (alpha - 1)) * Real.log (∫ θ, p θ ^ alpha ∂μ) := by rfl

@[simp]
theorem renyiEntropy_apply {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (p : Θ → ℝ) (alpha : ℝ) :
    renyiEntropy μ p alpha = -(1 / (alpha - 1)) * Real.log (∫ θ, p θ ^ alpha ∂μ) := by rfl

private lemma gaussian_sq_moment_half :
    ∫ x : ℝ, x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2) = Real.sqrt (2 * Real.pi) := by
  let f : ℝ → ℝ := fun x ↦ x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)
  have hderiv : ∀ x : ℝ, HasDerivAt f
      (Real.exp (-(1 / 2 : ℝ) * x ^ 2) - x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * t ^ 2) (-x) x := by
      convert ((hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ))) using 1
      ring
    have h2 := (hasDerivAt_id x).mul h1.exp
    exact h2.congr_deriv (by simp [id]; ring)
  have hint1 : Integrable (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume := by
    simpa [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq (by norm_num)
      (by norm_num : (-1 : ℝ) < 2)
  have hlim0 : Tendsto (fun x : ℝ ↦ |x| ^ (1 : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ 2))
      (cocompact ℝ) (𝓝 0) :=
    tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (by norm_num) 1
  have hlim_abs : Tendsto (fun x : ℝ ↦ ‖f x‖) (cocompact ℝ) (𝓝 0) := by
    refine hlim0.congr fun x ↦ ?_
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.rpow_one]
  have hlim : Tendsto f (cocompact ℝ) (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hlim_abs
  have hftc := integral_of_hasDerivAt_of_tendsto hderiv (hint1.sub hint2)
    (hlim.mono_left atBot_le_cocompact) (hlim.mono_left atTop_le_cocompact)
  rw [sub_self, integral_sub hint1 hint2, integral_gaussian (1 / 2 : ℝ)] at hftc
  have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hpi] at hftc
  linarith

private lemma gaussian_fourth_moment_half :
    ∫ x : ℝ, x ^ 4 * Real.exp (-(1 / 2 : ℝ) * x ^ 2) = 3 * Real.sqrt (2 * Real.pi) := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)
  have hderiv : ∀ x : ℝ, HasDerivAt f
      (3 * x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2) -
        x ^ 4 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * t ^ 2) (-x) x := by
      convert ((hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ))) using 1
      ring
    have h2 := (hasDerivAt_pow 3 x).mul h1.exp
    exact h2.congr_deriv (by ring)
  have hint2 : Integrable (fun x : ℝ ↦ 3 * x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (-1 : ℝ) < 2)
    simpa [Real.rpow_natCast, mul_assoc] using h.const_mul 3
  have hint4 : Integrable (fun x : ℝ ↦ x ^ 4 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume := by
    simpa [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq (by norm_num)
      (by norm_num : (-1 : ℝ) < 4)
  have hlim0 : Tendsto (fun x : ℝ ↦ |x| ^ (3 : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ 2))
      (cocompact ℝ) (𝓝 0) :=
    tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (by norm_num) 3
  have hlim_abs : Tendsto (fun x : ℝ ↦ ‖f x‖) (cocompact ℝ) (𝓝 0) := by
    refine hlim0.congr fun x ↦ ?_
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    norm_cast
  have hlim : Tendsto f (cocompact ℝ) (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hlim_abs
  have hftc := integral_of_hasDerivAt_of_tendsto hderiv (hint2.sub hint4)
    (hlim.mono_left atBot_le_cocompact) (hlim.mono_left atTop_le_cocompact)
  have h3 : (∫ x : ℝ, 3 * x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) =
      3 * ∫ x : ℝ, x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    rw [← integral_const_mul]
    congr 1 with x
    ring
  rw [sub_self, integral_sub hint2 hint4, h3, gaussian_sq_moment_half] at hftc
  linarith

/-- Erratum counterexample for compiled Eq. (15) (`partition_info_new.tex`, line 232): for the
1D Gaussian
model `χ²(θ) = θ²`, `φ(θ) = 0` at `λ = 1, T = 1`, `∂_λ S_λ(1) = -1 / 2` whereas the source's
formula `-λ Var_λ(χ²) - Cov_λ(χ², φ)` without the `1 / 2` factors evaluates to `-2`. -/
theorem erratum_eq14_counterexample :
    let chiSq : ℝ → ℝ := fun θ ↦ θ ^ 2
    let phi : ℝ → ℝ := fun _ ↦ 0
    deriv (fun l ↦ lambdaPotentialEntropy volume chiSq phi l) 1 = -(1 / 2 : ℝ) ∧
      -1 * lambdaVariance volume chiSq phi 1 chiSq -
        lambdaCovariance volume chiSq phi 1 chiSq phi = -2 ∧
      deriv (fun l ↦ lambdaPotentialEntropy volume chiSq phi l) 1 ≠
        -1 * lambdaVariance volume chiSq phi 1 chiSq -
          lambdaCovariance volume chiSq phi 1 chiSq phi := by
  intro chiSq phi
  have hpi : 0 < Real.pi := Real.pi_pos
  have hZ_lt : ∀ {l t : ℝ}, 0 < l → 0 < t →
      lambdaPotentialPartition volume chiSq phi l t = Real.sqrt (2 * Real.pi * t / l) := by
    intro l t hl ht
    rw [lambdaPotentialPartition_def]
    have harg : (fun θ : ℝ ↦ Real.exp (-(l * (chiSq θ / 2) + phi θ) / t)) =
        fun θ : ℝ ↦ Real.exp (-(l / (2 * t)) * θ ^ 2) := by
      ext θ
      dsimp only [chiSq, phi]
      congr 1
      field_simp [ht.ne']
      ring
    rw [harg, integral_gaussian (l / (2 * t))]
    congr 1
    field_simp [hl.ne', ht.ne']
  have hZ1 : lambdaPotentialPartition volume chiSq phi 1 1 = Real.sqrt (2 * Real.pi) := by
    rw [hZ_lt zero_lt_one zero_lt_one]
    ring_nf
  have hS_l : ∀ {l : ℝ}, 0 < l →
      lambdaPotentialEntropy volume chiSq phi l =
        (1 / 2 : ℝ) * (Real.log (2 * Real.pi) + 1 - Real.log l) := by
    intro l hl
    rw [lambdaPotentialEntropy_def, thermoEntropy_apply]
    have hev : (fun t ↦ t * Real.log (lambdaPotentialPartition volume chiSq phi l t)) =ᶠ[𝓝 (1 : ℝ)]
        fun t ↦ (1 / 2 : ℝ) * (t * Real.log (2 * Real.pi * t) - t * Real.log l) := by
      refine eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun t ht ↦ ?_
      dsimp only
      have h2pit : 0 < 2 * Real.pi * t := mul_pos (mul_pos two_pos Real.pi_pos) ht
      rw [hZ_lt hl ht, Real.log_sqrt (div_nonneg h2pit.le hl.le),
        Real.log_div h2pit.ne' hl.ne']
      ring
    rw [hev.deriv_eq]
    have h2pi : (2 * Real.pi) * (1 : ℝ) ≠ 0 := by positivity
    have hlog : HasDerivAt (fun t ↦ Real.log (2 * Real.pi * t))
        ((2 * Real.pi) / (2 * Real.pi * 1)) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).const_mul (2 * Real.pi)).log h2pi
    have hprod : HasDerivAt (fun t ↦ t * Real.log (2 * Real.pi * t))
        (1 * Real.log (2 * Real.pi * 1) + 1 * ((2 * Real.pi) / (2 * Real.pi * 1))) 1 :=
      (hasDerivAt_id (1 : ℝ)).mul hlog
    have htot := (hprod.sub ((hasDerivAt_id (1 : ℝ)).mul_const (Real.log l))).const_mul (1 / 2 : ℝ)
    refine htot.deriv.trans ?_
    have hpine : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpine]
  have hderiv_S : deriv (fun l ↦ lambdaPotentialEntropy volume chiSq phi l) 1 = -(1 / 2 : ℝ) := by
    have hev : (fun l ↦ lambdaPotentialEntropy volume chiSq phi l) =ᶠ[𝓝 (1 : ℝ)]
        fun l ↦ (1 / 2 : ℝ) * (Real.log (2 * Real.pi) + 1 - Real.log l) := by
      refine eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun l hl ↦ hS_l hl
    rw [hev.deriv_eq]
    have htot :=
      ((Real.hasDerivAt_log one_ne_zero).const_sub (Real.log (2 * Real.pi) + 1)).const_mul
        (1 / 2 : ℝ)
    exact htot.deriv.trans (by norm_num)
  have hsq_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hexp1 : lambdaExpectation volume chiSq phi 1 chiSq = 1 := by
    rw [lambdaExpectation_def, hZ1]
    have harg : (∫ θ : ℝ, chiSq θ * Real.exp (-(1 * (chiSq θ / 2) + phi θ))) =
        ∫ θ : ℝ, θ ^ 2 * Real.exp (-(1 / 2 : ℝ) * θ ^ 2) := by
      congr 1 with θ
      dsimp only [chiSq, phi]
      ring_nf
    rw [harg, gaussian_sq_moment_half, inv_mul_cancel₀ hsq_ne]
  have hvar : lambdaVariance volume chiSq phi 1 chiSq = 2 := by
    rw [lambdaVariance_def, lambdaExpectation_def, hexp1, hZ1]
    let g1 : ℝ → ℝ := fun θ ↦ θ ^ 4 * Real.exp (-(1 / 2 : ℝ) * θ ^ 2)
    let g2 : ℝ → ℝ := fun θ ↦ 2 * (θ ^ 2 * Real.exp (-(1 / 2 : ℝ) * θ ^ 2))
    let g3 : ℝ → ℝ := fun θ ↦ Real.exp (-(1 / 2 : ℝ) * θ ^ 2)
    have hi1 : Integrable g1 volume := by
      simpa [g1, Real.rpow_natCast] using
        integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (-1 : ℝ) < 4)
    have hi2 : Integrable g2 volume := by
      have h := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (-1 : ℝ) < 2)
      simpa [g2, Real.rpow_natCast] using h.const_mul 2
    have hi3 : Integrable g3 volume := integrable_exp_neg_mul_sq (by norm_num)
    have hsplit : (fun θ : ℝ ↦ (chiSq θ - 1) ^ 2 * Real.exp (-(1 * (chiSq θ / 2) + phi θ))) =
        fun θ ↦ g1 θ - g2 θ + g3 θ := by
      ext θ
      dsimp only [chiSq, phi, g1, g2, g3]
      ring_nf
    have h123 : (∫ θ, g1 θ - g2 θ + g3 θ) = (∫ θ, g1 θ - g2 θ) + ∫ θ, g3 θ :=
      integral_add (hi1.sub hi2) hi3
    have h12 : (∫ θ, g1 θ - g2 θ) = (∫ θ, g1 θ) - ∫ θ, g2 θ := integral_sub hi1 hi2
    have hg1 : ∫ θ, g1 θ = 3 * Real.sqrt (2 * Real.pi) := gaussian_fourth_moment_half
    have hg2 : ∫ θ, g2 θ = 2 * Real.sqrt (2 * Real.pi) := by
      dsimp only [g2]
      rw [integral_const_mul, gaussian_sq_moment_half]
    have hg3 : ∫ θ, g3 θ = Real.sqrt (2 * Real.pi) := by
      dsimp only [g3]
      rw [integral_gaussian (1 / 2 : ℝ)]
      congr 1
      ring
    rw [hsplit, h123, h12, hg1, hg2, hg3]
    field_simp [hsq_ne]
    ring
  have hcov : lambdaCovariance volume chiSq phi 1 chiSq phi = 0 := by
    refine lambdaCovariance_const_right volume chiSq phi 1 chiSq 0 ?_
    rw [hZ1]
    exact hsq_ne
  refine ⟨hderiv_S, ?_, ?_⟩
  · rw [hvar, hcov]
    ring
  · rw [hderiv_S, hvar, hcov]
    norm_num

/-- Erratum counterexample for compiled Eq. (34) (`partition_info_new.tex`, line 364): for a 1D
Gaussian
at `n = 1, T = 1, J = 0, F = I₁`, `G = -(1 / 2) ln(2 π) = U - T S`, whereas subtracting an
additional `- n η` term gives `-ln(2 π) ≠ G`. -/
theorem erratum_eq30_counterexample :
    gaussianGibbsFreeEnergy 1 1 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi) ∧
    gaussianGibbsFreeEnergy 1 1 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠
      gaussianInternalEnergy 1 1 - 1 * gaussianEntropy 1 1 -
        (1 / 2 : ℝ) * ((0 : Fin 1 → ℝ) ⬝ᵥ (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.mulVec 0) -
        1 * dofConjugatePotential 1 := by
  have hG : gaussianGibbsFreeEnergy 1 1 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi) := by
    rw [gaussianGibbsFreeEnergy_eq 1 zero_lt_one]
    simp
  have hlog_pos : 0 < Real.log (2 * Real.pi) := by
    refine Real.log_pos ?_
    have h2pi := Real.two_le_pi
    linarith
  refine ⟨hG, ?_⟩
  rw [hG, gaussianInternalEnergy_apply, gaussianEntropy_apply, dofConjugatePotential_apply]
  simp only [Nat.cast_one, mul_one, zero_dotProduct, mul_zero, sub_zero, one_mul]
  linarith

/-- Erratum counterexample for compiled Eqs. (92) and (94) (`partition_info_new.tex`, lines 626,
634):
for the 1D standard Gaussian at `T₀ = 1, α = 2`, the Rényi entropy is
`S₂(1) = (1 / 2) ln(4 π) > 0`, whereas the unsigned `q`-derivative
`(G(1 / 2) - G(1)) / (1 / 2 - 1)` equals `-(1 / 2) ln(4 π) < 0`. -/
theorem erratum_eq73_eq75_counterexample :
    let p : ℝ → ℝ := fun θ ↦ (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * θ ^ 2)
    renyiEntropy volume p 2 = (1 / 2 : ℝ) * Real.log (4 * Real.pi) ∧
      (gaussianGibbsFreeEnergy 1 (1 / 2) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        gaussianGibbsFreeEnergy 1 1 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) / (1 / 2 - 1) =
        -(1 / 2 : ℝ) * Real.log (4 * Real.pi) ∧
      renyiEntropy volume p 2 ≠
        (gaussianGibbsFreeEnergy 1 (1 / 2) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) -
          gaussianGibbsFreeEnergy 1 1 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) / (1 / 2 - 1) := by
  intro p
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hp_sq : (fun θ : ℝ ↦ p θ ^ (2 : ℝ)) = fun θ : ℝ ↦ (2 * Real.pi)⁻¹ * Real.exp (-θ ^ 2) := by
    ext θ
    dsimp only [p]
    rw [Real.rpow_two, mul_pow, ← Real.rpow_natCast ((2 * Real.pi) ^ (-(1 / 2 : ℝ))) 2,
      ← Real.rpow_mul h2pi_pos.le, ← Real.exp_nat_mul]
    have he1 : -(1 / 2 : ℝ) * (2 : ℕ) = -1 := by norm_num
    rw [he1, Real.rpow_neg_one]
    congr 2
    ring
  have hint : (∫ θ : ℝ, p θ ^ (2 : ℝ)) = (2 * Real.sqrt Real.pi)⁻¹ := by
    rw [hp_sq, integral_const_mul]
    have hg : (∫ θ : ℝ, Real.exp (-θ ^ 2)) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    rw [hg]
    calc (2 * Real.pi)⁻¹ * Real.sqrt Real.pi
        = (2 * Real.sqrt Real.pi ^ 2)⁻¹ * Real.sqrt Real.pi := by
            refine congrArg (· * Real.sqrt Real.pi) (congrArg Inv.inv ?_)
            rw [Real.sq_sqrt hpi.le]
      _ = (2 * Real.sqrt Real.pi)⁻¹ := by field_simp [(Real.sqrt_pos.mpr hpi).ne']
  have hS2 : renyiEntropy volume p 2 = (1 / 2 : ℝ) * Real.log (4 * Real.pi) := by
    rw [renyiEntropy_apply, hint, Real.log_inv, Real.log_mul (by norm_num)
      (Real.sqrt_pos.mpr hpi).ne', Real.log_sqrt hpi.le]
    have h4pi : 4 * Real.pi = 2 ^ 2 * Real.pi := by ring
    rw [h4pi, Real.log_mul (by norm_num) hpi.ne', Real.log_pow]
    norm_num
    ring
  have hG_half : gaussianGibbsFreeEnergy 1 (1 / 2) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      -(1 / 4 : ℝ) * Real.log Real.pi := by
    rw [gaussianGibbsFreeEnergy_eq 1 (by norm_num : (0 : ℝ) < 1 / 2)]
    simp only [Nat.cast_one, one_mul, zero_dotProduct, mul_zero, sub_zero]
    have hpi2 : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    rw [hpi2]
    ring
  have hG_one : gaussianGibbsFreeEnergy 1 1 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi) := by
    rw [gaussianGibbsFreeEnergy_eq 1 zero_lt_one]
    simp
  have hq : (gaussianGibbsFreeEnergy 1 (1 / 2) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) -
      gaussianGibbsFreeEnergy 1 1 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) / (1 / 2 - 1) =
      -(1 / 2 : ℝ) * Real.log (4 * Real.pi) := by
    rw [hG_half, hG_one]
    have h4pi : 4 * Real.pi = 2 * (2 * Real.pi) := by ring
    rw [h4pi, Real.log_mul (by norm_num) h2pi_pos.ne', Real.log_mul (by norm_num) hpi.ne']
    norm_num
    ring
  have hlog4pi : 0 < Real.log (4 * Real.pi) := by
    refine Real.log_pos ?_
    have h2pi := Real.two_le_pi
    linarith
  refine ⟨hS2, hq, ?_⟩
  rw [hS2, hq]
  linarith

/-- Erratum counterexample for compiled Eq. (113) (`partition_info_new.tex`, line 765): for a 1D
normalized
Gaussian likelihood scaled by `2` and flat prior `π(θ) = 1` at `T = 1`, `p(y) = 2` and
`G[1] = -ln 2`, whereas the source's `-p(y) - T ln ∫ dμ(θ) p(θ | y)^{1 / T}` gives `-2 ≠ -ln 2`.
-/
theorem erratum_eq93_counterexample :
    let L : ℝ → ℝ := fun θ ↦ 2 * ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * θ ^ 2))
    let π : ℝ → ℝ := fun _ ↦ 1
    gibbsFreeEnergy (posteriorPartition volume L π) 1 = -Real.log 2 ∧
      -bayesEvidence volume L π -
        1 * Real.log (∫ θ, bayesPosterior volume L π θ ^ (1 / (1 : ℝ)) ∂volume) = -2 ∧
      gibbsFreeEnergy (posteriorPartition volume L π) 1 ≠
        -bayesEvidence volume L π -
          1 * Real.log (∫ θ, bayesPosterior volume L π θ ^ (1 / (1 : ℝ)) ∂volume) := by
  intro L π
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hev : bayesEvidence volume L π = 2 := by
    rw [bayesEvidence_def]
    have harg : (fun θ : ℝ ↦ L θ * π θ) =
        fun θ : ℝ ↦ (2 * (2 * Real.pi) ^ (-(1 / 2 : ℝ))) * Real.exp (-(1 / 2 : ℝ) * θ ^ 2) := by
      ext θ
      dsimp only [L, π]
      ring
    rw [harg, integral_const_mul, integral_gaussian (1 / 2 : ℝ)]
    have hpi2 : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
    rw [hpi2, Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add h2pi_pos]
    norm_num
  have hG : gibbsFreeEnergy (posteriorPartition volume L π) 1 = -Real.log 2 := by
    rw [gibbsFreeEnergy_apply, posteriorPartition_one volume L π (by norm_num [hev]), hev]
    ring
  have hrhs : -bayesEvidence volume L π -
      1 * Real.log (∫ θ, bayesPosterior volume L π θ ^ (1 / (1 : ℝ)) ∂volume) = -2 := by
    have hint : (∫ θ, bayesPosterior volume L π θ ^ (1 / (1 : ℝ)) ∂volume) = 1 := by
      simpa only [div_one, Real.rpow_one] using
        integral_bayesPosterior_eq_one volume L π (by norm_num [hev])
    rw [hev, hint, Real.log_one]
    ring
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact Real.exp_one_gt_two
  refine ⟨hG, hrhs, ?_⟩
  rw [hG, hrhs]
  linarith

end

end Papers.arxiv_2411_13625
