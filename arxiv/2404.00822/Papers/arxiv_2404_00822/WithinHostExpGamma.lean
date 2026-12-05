module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco J. Perez-Reche, "Impact of
   heterogeneity on infection probability: Insights from single-hit dose-response models",
   arXiv:2404.00822 (v1), https://arxiv.org/abs/2404.00822. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.ExpGamma
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2404_00822.WithinHostGrowthModel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Exponential-Gamma Within-Host Infectivity Law and Shape Regimes

This module formalizes Sections 5.1–5.4 (`sec:Birth-Death_Particular` and moment/regime/Beta
analyses) of Francisco J. Perez-Reche, *Impact of heterogeneity on infection probability:
Insights from single-hit dose-response models* (`arXiv:2404.00822v1`), proved entirely under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2404.00822».growthInfectivityOfMeasure_expMeasure`,
  `Papers.«arxiv-2404.00822».printedMortalityGammaPDF`,
  `Papers.«arxiv-2404.00822».printedMortalityGammaPDF_integral_ne_one`,
  `Papers.«arxiv-2404.00822».integral_gammaPDFReal_Ioi`,
  `Papers.«arxiv-2404.00822».betweenHostInfectivityMeasure_gamma_exp`,
  `Papers.«arxiv-2404.00822».hasPDF_withinHostGrowth_gamma_exp`: specialization to exponential
  within-host reproductive ratio `R ~ Exp(λ)` (`x = exp (-λ)`), counterexample to the printed
  mortality Gamma density exponent `-betaHat * λ`, and pushforward of `Gamma(betaHat, alphaHat)`
  to `ProbabilityTheory.expGammaMeasure alphaHat betaHat`.
* `Papers.«arxiv-2404.00822».mortalityRateOfMoments`,
  `Papers.«arxiv-2404.00822».mortalityShapeOfMoments`,
  `Papers.«arxiv-2404.00822».integral_id_gammaMeasure_of_moments`,
  `Papers.«arxiv-2404.00822».variance_id_gammaMeasure_of_moments`,
  `Papers.«arxiv-2404.00822».expGammaMeanOfMortality`,
  `Papers.«arxiv-2404.00822».expGammaVarOfMortality`,
  `Papers.«arxiv-2404.00822».integral_id_expGammaMeasure_of_mortality`,
  `Papers.«arxiv-2404.00822».variance_id_expGammaMeasure_of_mortality`,
  `Papers.«arxiv-2404.00822».strictAntiOn_expGammaMeanOfMortality_mean`,
  `Papers.«arxiv-2404.00822».strictMonoOn_expGammaMeanOfMortality_var`,
  `Papers.«arxiv-2404.00822».tendsto_expGammaMeanOfMortality_var_zero`,
  `Papers.«arxiv-2404.00822».tendsto_expGammaVarOfMortality_var_zero`,
  `Papers.«arxiv-2404.00822».tendsto_expGammaMeanOfMortality_mean_zero`,
  `Papers.«arxiv-2404.00822».tendsto_expGammaVarOfMortality_mean_zero`: moment parameterization
  `(alphaHat, betaHat) = (μLambda / vLambda, μLambda ^ 2 / vLambda)`, round-trip moment
  consistency, closed-form infectivity mean and variance, strict monotonicity predictions, and
  vanishing-variance asymptotic limits as `vLambda → 0⁺` or `μLambda → 0⁺`.
* `Papers.«arxiv-2404.00822».isRegimeI`, `Papers.«arxiv-2404.00822».isRegimeII`,
  `Papers.«arxiv-2404.00822».isRegimeIII`, `Papers.«arxiv-2404.00822».isRegimeIV`,
  `Papers.«arxiv-2404.00822».regime_partition_of_ne`,
  `Papers.«arxiv-2404.00822».regime_disjoint`,
  `Papers.«arxiv-2404.00822».fig3_witness_regimeI`,
  `Papers.«arxiv-2404.00822».fig3_witness_regimeII`,
  `Papers.«arxiv-2404.00822».fig3_witness_regimeIII`,
  `Papers.«arxiv-2404.00822».fig3_witness_regimeIV`: complete classification and partition of the
  four infectivity density shape regimes in `(μLambda, vLambda)` space and exact numerical
  witnesses.
* `Papers.«arxiv-2404.00822».tendsto_neg_log_div_one_sub_nhdsLT_one`,
  `Papers.«arxiv-2404.00822».tendsto_expGammaPDFReal_div_betaPDFReal_one_of_moments`,
  `Papers.«arxiv-2404.00822».expGammaPDFReal_eq_betaPDFReal_of_sq_eq_var`,
  `Papers.«arxiv-2404.00822».tendsto_expGammaPDFReal_div_betaPDFReal_one_of_sq_eq_var`: boundary
  comparison between the Exponential-Gamma and Beta infectivity densities as `x → 1⁻`.

## Source correspondence

* Section 5 (`\label{sec:Birth-Death_Particular}`), Eqs. `eq:xh_f_particular`,
  `eq:rho_xi_particular`, `eq:rhox_ExpGamma`, `eq:s_vs_statskappa`, `eq:theta_vs_statskappa`,
  `eq:Ex_LogPower`, and `eq:Varx_LogPower`, Regimes (i)–(iv), Figure 3
  (`\label{fig_rhox_4regimes}`), and Figure 7 (`\label{fig_mux_vx_vs_mulambda_vlambda}`) of
  `arXiv:2404.00822v1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_00822

open Filter MeasureTheory ProbabilityTheory Real Set

open scoped ENNReal NNReal Topology

/-! ### 3. Exponential reproductive ratio and Gamma mortality -> ExpGamma infectivity -/

/-- For an exponentially distributed within-host reproductive ratio `R ~ Exp(λ)` (`λ > 0`),
the host-level infectivity `P(R > 1)` equals `Real.exp (-λ)`. -/
@[simp]
theorem growthInfectivityOfMeasure_expMeasure {lam : ℝ} (hlam : 0 < lam) :
    growthInfectivityOfMeasure (ProbabilityTheory.expMeasure lam) = Real.exp (-lam) := by
  rw [growthInfectivityOfMeasure_def, TauCeti.Probability.measureReal_Ioi_expMeasure hlam 1,
    ite_eq_left zero_le_one, mul_one]

/-- Integral form of exponential within-host infectivity: for `λ > 0`,
`∫ R in Set.Ioi 1, λ * Real.exp (-λ * R) = Real.exp (-λ)`. -/
theorem growthInfectivityOfDensity_exp {lam : ℝ} (hlam : 0 < lam) :
    growthInfectivityOfDensity (fun R ↦ lam * Real.exp (-lam * R)) = Real.exp (-lam) := by
  have hint : IntegrableOn (fun R : ℝ ↦ lam * Real.exp (-lam * R)) (Set.Ioi 1) := by
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (ProbabilityTheory.expMeasure lam) := by
      have hprob : IsProbabilityMeasure (ProbabilityTheory.expMeasure lam) :=
        isProbabilityMeasure_expMeasure hlam
      exact integrable_const 1
    rw [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hlam] at h1
    simp only [smul_eq_mul, mul_one, ← neg_mul] at h1
    exact h1.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hwd : (volume.withDensity fun R ↦ ENNReal.ofReal (lam * Real.exp (-lam * R))).real
      (Set.Ioi 1) = (ProbabilityTheory.expMeasure lam).real (Set.Ioi 1) := by
    rw [TauCeti.Probability.expMeasure_eq_withDensity, measureReal_def, measureReal_def,
      withDensity_apply _ measurableSet_Ioi, withDensity_apply _ measurableSet_Ioi]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun R hR ↦ ?_
    have hR0 : 0 ≤ R := (zero_lt_one.trans hR).le
    rw [exponentialPDF_eq, ite_eq_left hR0]
    ring_nf
  rw [← growthInfectivityOfMeasure_withDensity_ofReal
      (fun R _ ↦ mul_nonneg hlam.le (Real.exp_nonneg _)) hint,
    growthInfectivityOfMeasure_def, hwd, ← growthInfectivityOfMeasure_def,
    growthInfectivityOfMeasure_expMeasure hlam]

/-- Candidate unnormalized Gamma-like mortality density
`(alphaHat ^ betaHat / Γ(betaHat)) * λ ^ (betaHat - 1) * exp (-betaHat * λ)` placing `-betaHat * λ`
in the exponential factor rather than `-alphaHat * λ`. -/
@[expose] def printedMortalityGammaPDF (alphaHat betaHat lam : ℝ) : ℝ :=
  (alphaHat ^ betaHat / Real.Gamma betaHat) * lam ^ (betaHat - 1) * Real.exp (-betaHat * lam)

/-- Unfolding lemma for `printedMortalityGammaPDF`. -/
theorem printedMortalityGammaPDF_def (alphaHat betaHat lam : ℝ) :
    printedMortalityGammaPDF alphaHat betaHat lam =
      (alphaHat ^ betaHat / Real.Gamma betaHat) * lam ^ (betaHat - 1) *
        Real.exp (-betaHat * lam) :=
  rfl

/-- Exact integral of `printedMortalityGammaPDF alphaHat betaHat` over `(0, ∞)` for
`alphaHat > 0, betaHat > 0`: it evaluates to `(alphaHat / betaHat) ^ betaHat`, which equals `1`
if and only if `alphaHat = betaHat`. -/
theorem integral_printedMortalityGammaPDF_Ioi {alphaHat betaHat : ℝ} (hα : 0 < alphaHat)
    (hβ : 0 < betaHat) :
    ∫ lam in Set.Ioi (0 : ℝ), printedMortalityGammaPDF alphaHat betaHat lam =
      (alphaHat / betaHat) ^ betaHat := by
  have hfun : (fun lam : ℝ ↦ printedMortalityGammaPDF alphaHat betaHat lam) =
      fun lam : ℝ ↦ (alphaHat ^ betaHat / Real.Gamma betaHat) *
        (lam ^ (betaHat - 1) * Real.exp (-(betaHat * lam))) := by
    funext lam
    rw [printedMortalityGammaPDF_def]
    ring_nf
  rw [hfun, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hβ hβ,
    Real.div_rpow hα.le hβ.le, one_div, Real.inv_rpow hβ.le]
  have hG : Real.Gamma betaHat ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  field_simp

/-- Compiling counterexample showing that `printedMortalityGammaPDF` is not a normalized
probability density on `(0, ∞)` when `alphaHat ≠ betaHat`: at `(alphaHat, betaHat) = (1, 2)`, its
integral over `(0, ∞)` equals `1 / 4 ≠ 1`. -/
theorem printedMortalityGammaPDF_integral_ne_one :
    ∫ lam in Set.Ioi (0 : ℝ), printedMortalityGammaPDF 1 2 lam = 1 / 4 ∧
      ∫ lam in Set.Ioi (0 : ℝ), printedMortalityGammaPDF 1 2 lam ≠ 1 := by
  have hval : ∫ lam in Set.Ioi (0 : ℝ), printedMortalityGammaPDF 1 2 lam = 1 / 4 := by
    rw [integral_printedMortalityGammaPDF_Ioi one_pos zero_lt_two]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- For any positive rate `alphaHat > 0` and shape `betaHat > 0` with `alphaHat ≠ betaHat`, the
printed mortality PDF `printedMortalityGammaPDF alphaHat betaHat` fails to integrate to `1` on
`(0, ∞)`. -/
theorem integral_printedMortalityGammaPDF_Ioi_ne_one_of_ne {alphaHat betaHat : ℝ}
    (hα : 0 < alphaHat) (hβ : 0 < betaHat) (hne : alphaHat ≠ betaHat) :
    ∫ lam in Set.Ioi (0 : ℝ), printedMortalityGammaPDF alphaHat betaHat lam ≠ 1 := by
  rw [integral_printedMortalityGammaPDF_Ioi hα hβ]
  intro h1
  have hbase : alphaHat / betaHat = 1 := by
    have hlog := congrArg Real.log h1
    rw [Real.log_rpow (div_pos hα hβ), Real.log_one, mul_eq_zero,
      Real.log_eq_zero] at hlog
    rcases hlog with hβ0 | hdiv | hdiv | hdiv
    · exact absurd hβ0 hβ.ne'
    · exact absurd hdiv (div_pos hα hβ).ne'
    · exact hdiv
    · exact absurd hdiv (by linarith [div_pos hα hβ])
  exact hne ((div_eq_one_iff_eq hβ.ne').mp hbase)

/-- Normalization of the true Gamma PDF `ProbabilityTheory.gammaPDFReal a r` on `(0, ∞)` for
shape `a > 0` and rate `r > 0`: its integral over `Set.Ioi 0` equals `1`. -/
theorem integral_gammaPDFReal_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ lam in Set.Ioi (0 : ℝ), ProbabilityTheory.gammaPDFReal a r lam = 1 := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure a r) :=
    isProbabilityMeasure_gammaMeasure ha hr
  have h := TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha hr (fun _ ↦ (1 : ℝ))
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hlam.le]

/-- Exponential-Gamma infectivity law: pushing the Gamma mortality law
`ProbabilityTheory.gammaMeasure betaHat alphaHat` (shape `betaHat > 0`, rate `alphaHat > 0`)
forward via the exponential reproductive-ratio infectivity map
`λ ↦ growthInfectivityOfMeasure (expMeasure λ)` produces
`ProbabilityTheory.expGammaMeasure alphaHat betaHat`. -/
theorem betweenHostInfectivityMeasure_gamma_exp {alphaHat betaHat : ℝ} (hα : 0 < alphaHat)
    (hβ : 0 < betaHat) :
    betweenHostInfectivityMeasure (ProbabilityTheory.gammaMeasure betaHat alphaHat)
        (fun lam ↦ growthInfectivityOfMeasure (ProbabilityTheory.expMeasure lam)) =
      ProbabilityTheory.expGammaMeasure alphaHat betaHat := by
  rw [betweenHostInfectivityMeasure_def]
  have hae : (fun lam ↦ growthInfectivityOfMeasure (ProbabilityTheory.expMeasure lam)) =ᵐ[
      ProbabilityTheory.gammaMeasure betaHat alphaHat] fun lam : ℝ ↦ Real.exp (-lam) := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure betaHat alphaHat] with lam hlam
    exact growthInfectivityOfMeasure_expMeasure hlam
  rw [Measure.map_congr hae, ← ProbabilityTheory.expGammaMeasure_eq_map_exp_neg hα hβ]

/-- Direct pushforward-density proof of the Exponential-Gamma infectivity law via the general 1D
monotone change-of-variables theorem `map_gammaMeasure_Ioo_eq_withDensity_of_hasDerivAt_neg_Ioi`. -/
theorem betweenHostInfectivityMeasure_gamma_exp_via_pushforward {alphaHat betaHat : ℝ}
    (hα : 0 < alphaHat) (hβ : 0 < betaHat) :
    betweenHostInfectivityMeasure (ProbabilityTheory.gammaMeasure betaHat alphaHat)
        (fun lam : ℝ ↦ Real.exp (-lam)) =
      ProbabilityTheory.expGammaMeasure alphaHat betaHat := by
  let f : ℝ → ℝ := fun lam ↦ Real.exp (-lam)
  let f' : ℝ → ℝ := fun lam ↦ -Real.exp (-lam)
  have hf_meas : Measurable f := by fun_prop
  have hf_anti : StrictAntiOn f (Set.Ioi 0) :=
    fun _ _ _ _ hab ↦ Real.exp_lt_exp.mpr (neg_lt_neg hab)
  have hf_zero : Tendsto f (𝓝[>] 0) (𝓝 1) := by
    have hcont : ContinuousAt f 0 := Real.continuous_exp.continuousAt.comp continuousAt_neg
    simpa [f] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hf_top : Tendsto f atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hf_deriv : ∀ lam > (0 : ℝ), HasDerivAt f (f' lam) lam := fun lam _ ↦
    ((Real.hasDerivAt_exp (-lam)).comp lam (hasDerivAt_neg lam)).congr_deriv (by ring)
  have hf'_neg : ∀ lam > (0 : ℝ), f' lam < 0 := fun lam _ ↦ neg_neg_of_pos (Real.exp_pos _)
  rw [betweenHostInfectivityMeasure_def,
    map_gammaMeasure_Ioo_eq_withDensity_of_hasDerivAt_neg_Ioi hβ hα hf_meas hf_anti hf_zero
      hf_top hf_deriv hf'_neg,
    ProbabilityTheory.expGammaMeasure_eq_withDensity_ofReal]
  congr 1
  funext x
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
  · rw [ite_eq_left hx, ProbabilityTheory.expGammaPDFReal_of_mem_Ioo hα hβ hx]
    have hinv_eq : Function.invFunOn f (Set.Ioi 0) x = -Real.log x := by
      have hpos : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx.1 hx.2)
      have hfx : f (-Real.log x) = x := by simp [f, Real.exp_log hx.1]
      nth_rw 1 [← hfx]
      exact (invFunOn_Ioo_left hf_anti hf_zero hf_top hpos).2
    have hderiv_eq : deriv (Function.invFunOn f (Set.Ioi 0)) x = -x⁻¹ := by
      rw [(hasDerivAt_invFunOn_Ioo hf_anti hf_zero hf_top hf_deriv hf'_neg hx).deriv,
        hinv_eq]
      simp [f', Real.exp_log hx.1]
    rw [hinv_eq, hderiv_eq]
    have hlog_nn : 0 ≤ -Real.log x := (neg_pos.mpr (Real.log_neg hx.1 hx.2)).le
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hlog_nn, abs_neg,
      abs_of_pos (inv_pos.mpr hx.1)]
    have hxpow : Real.exp (-(alphaHat * -Real.log x)) * x⁻¹ = x ^ (alphaHat - 1) := by
      have hmul : -(alphaHat * -Real.log x) = Real.log x * alphaHat := by ring
      rw [hmul, ← Real.rpow_def_of_pos hx.1, Real.rpow_sub hx.1 alphaHat 1, Real.rpow_one,
        div_eq_mul_inv]
    congr 1
    calc
      alphaHat ^ betaHat / Real.Gamma betaHat * (-Real.log x) ^ (betaHat - 1) *
          Real.exp (-(alphaHat * -Real.log x)) * x⁻¹
          = alphaHat ^ betaHat / Real.Gamma betaHat * (-Real.log x) ^ (betaHat - 1) *
              (Real.exp (-(alphaHat * -Real.log x)) * x⁻¹) := by ring
      _ = alphaHat ^ betaHat / Real.Gamma betaHat * (-Real.log x) ^ (betaHat - 1) *
            x ^ (alphaHat - 1) := by
            rw [hxpow]
  · rw [ite_eq_right hx, ProbabilityTheory.expGammaPDFReal_of_notMem_Ioo hx]

/-- Random-variable bridge for Exponential-Gamma infectivity: if a host's effective microbial death
rate `Λ` has law `gammaMeasure betaHat alphaHat` (`alphaHat > 0, betaHat > 0`), then the induced
infectivity `X(ω) = growthInfectivityOfMeasure (expMeasure (Λ ω))` has law
`expGammaMeasure alphaHat betaHat`, admits a Lebesgue PDF, and has
`pdf X P volume =ᵐ[volume] expGammaPDF alphaHat betaHat`. -/
theorem hasPDF_withinHostGrowth_gamma_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Λ : Ω → ℝ} {alphaHat betaHat : ℝ} (hα : 0 < alphaHat) (hβ : 0 < betaHat)
    (hΛ : HasLaw Λ (ProbabilityTheory.gammaMeasure betaHat alphaHat) P) :
    HasLaw (fun ω ↦ growthInfectivityOfMeasure (ProbabilityTheory.expMeasure (Λ ω)))
        (ProbabilityTheory.expGammaMeasure alphaHat betaHat) P ∧
      HasPDF (fun ω ↦ growthInfectivityOfMeasure (ProbabilityTheory.expMeasure (Λ ω))) P
        volume ∧
      pdf (fun ω ↦ growthInfectivityOfMeasure (ProbabilityTheory.expMeasure (Λ ω))) P volume
        =ᵐ[volume] ProbabilityTheory.expGammaPDF alphaHat betaHat := by
  have hmeas_g : Measurable (fun lam : ℝ ↦
      growthInfectivityOfMeasure (ProbabilityTheory.expMeasure lam)) := by
    rw [show (fun lam : ℝ ↦ growthInfectivityOfMeasure (ProbabilityTheory.expMeasure lam)) =
        fun lam : ℝ ↦ if 0 < lam then Real.exp (-lam) else 0 by
      funext lam
      by_cases hlam : 0 < lam
      · rw [ite_eq_left hlam, growthInfectivityOfMeasure_expMeasure hlam]
      · rw [ite_eq_right hlam, growthInfectivityOfMeasure_def,
          ProbabilityTheory.expMeasure_of_nonpos (not_lt.mp hlam)]
        simp]
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  have hlaw : HasLaw (fun ω ↦ growthInfectivityOfMeasure (ProbabilityTheory.expMeasure (Λ ω)))
      (ProbabilityTheory.expGammaMeasure alphaHat betaHat) P := by
    refine ⟨hmeas_g.comp_aemeasurable hΛ.aemeasurable, ?_⟩
    change Measure.map ((fun lam ↦ growthInfectivityOfMeasure
      (ProbabilityTheory.expMeasure lam)) ∘ Λ) P = _
    rw [← AEMeasurable.map_map_of_aemeasurable hmeas_g.aemeasurable hΛ.aemeasurable, hΛ.map_eq]
    exact betweenHostInfectivityMeasure_gamma_exp hα hβ
  exact ⟨hlaw, ProbabilityTheory.hasPDF_of_hasLaw_expGammaMeasure hlaw,
    ProbabilityTheory.pdf_eq_expGammaPDF_of_hasLaw_expGammaMeasure hlaw⟩

/-! ### 4. Moment parameterization of mortality and mean/variance of infectivity -/

/-- Effective microbial mortality rate parameter `alphaHat = μLambda / vLambda` expressed in terms
of the mean `μLambda` and variance `vLambda` of `λ`. -/
@[expose] def mortalityRateOfMoments (μLambda vLambda : ℝ) : ℝ :=
  μLambda / vLambda

/-- Unfolding lemma for `mortalityRateOfMoments`. -/
theorem mortalityRateOfMoments_def (μLambda vLambda : ℝ) :
    mortalityRateOfMoments μLambda vLambda = μLambda / vLambda :=
  rfl

/-- When `μLambda > 0` and `vLambda > 0`, `mortalityRateOfMoments μLambda vLambda > 0`. -/
theorem mortalityRateOfMoments_pos {μLambda vLambda : ℝ} (hμ : 0 < μLambda) (hv : 0 < vLambda) :
    0 < mortalityRateOfMoments μLambda vLambda :=
  div_pos hμ hv

/-- Effective microbial mortality shape parameter `betaHat = μLambda ^ 2 / vLambda` expressed in
terms of the mean `μLambda` and variance `vLambda` of `λ`. -/
@[expose] def mortalityShapeOfMoments (μLambda vLambda : ℝ) : ℝ :=
  μLambda ^ 2 / vLambda

/-- Unfolding lemma for `mortalityShapeOfMoments`. -/
theorem mortalityShapeOfMoments_def (μLambda vLambda : ℝ) :
    mortalityShapeOfMoments μLambda vLambda = μLambda ^ 2 / vLambda :=
  rfl

/-- When `μLambda > 0` and `vLambda > 0`, `mortalityShapeOfMoments μLambda vLambda > 0`. -/
theorem mortalityShapeOfMoments_pos {μLambda vLambda : ℝ} (hμ : 0 < μLambda) (hv : 0 < vLambda) :
    0 < mortalityShapeOfMoments μLambda vLambda :=
  div_pos (sq_pos_of_pos hμ) hv

/-- Round-trip mean consistency: for `μLambda > 0` and `vLambda > 0`, the Gamma distribution
`gammaMeasure (mortalityShapeOfMoments μLambda vLambda) (mortalityRateOfMoments μLambda vLambda)`
has mean equal to `μLambda`. -/
theorem integral_id_gammaMeasure_of_moments {μLambda vLambda : ℝ} (hμ : 0 < μLambda)
    (hv : 0 < vLambda) :
    ∫ lam : ℝ, lam ∂ProbabilityTheory.gammaMeasure (mortalityShapeOfMoments μLambda vLambda)
      (mortalityRateOfMoments μLambda vLambda) = μLambda := by
  rw [TauCeti.Probability.integral_id_gammaMeasure
    (mortalityShapeOfMoments_pos hμ hv) (mortalityRateOfMoments_pos hμ hv),
    mortalityShapeOfMoments_def, mortalityRateOfMoments_def]
  field_simp

/-- Round-trip variance consistency: for `μLambda > 0` and `vLambda > 0`, the Gamma distribution
`gammaMeasure (mortalityShapeOfMoments μLambda vLambda) (mortalityRateOfMoments μLambda vLambda)`
has variance equal to `vLambda`. -/
theorem variance_id_gammaMeasure_of_moments {μLambda vLambda : ℝ} (hμ : 0 < μLambda)
    (hv : 0 < vLambda) :
    variance id (ProbabilityTheory.gammaMeasure (mortalityShapeOfMoments μLambda vLambda)
      (mortalityRateOfMoments μLambda vLambda)) = vLambda := by
  rw [TauCeti.Probability.variance_id_gammaMeasure
    (mortalityShapeOfMoments_pos hμ hv) (mortalityRateOfMoments_pos hμ hv),
    mortalityShapeOfMoments_def, mortalityRateOfMoments_def]
  field_simp

/-- Inverse round-trip consistency: recovering `(alphaHat, betaHat)` from the mean
`betaHat / alphaHat` and variance `betaHat / alphaHat ^ 2` of `gammaMeasure betaHat alphaHat` for
`alphaHat > 0, betaHat > 0`. -/
theorem moments_of_mortalityParams {alphaHat betaHat : ℝ} (hα : 0 < alphaHat)
    (hβ : 0 < betaHat) :
    mortalityRateOfMoments (betaHat / alphaHat) (betaHat / alphaHat ^ 2) = alphaHat ∧
      mortalityShapeOfMoments (betaHat / alphaHat) (betaHat / alphaHat ^ 2) = betaHat := by
  rw [mortalityRateOfMoments_def, mortalityShapeOfMoments_def]
  have hα0 : alphaHat ≠ 0 := hα.ne'
  have hβ0 : betaHat ≠ 0 := hβ.ne'
  constructor <;> field_simp

/-- Mean infectivity `μ_x = (μLambda / (μLambda + vLambda)) ^ (μLambda ^ 2 / vLambda)` expressed
in terms of the mean `μLambda` and variance `vLambda` of the effective microbial mortality rate. -/
@[expose] def expGammaMeanOfMortality (μLambda vLambda : ℝ) : ℝ :=
  (μLambda / (μLambda + vLambda)) ^ (μLambda ^ 2 / vLambda)

/-- Unfolding lemma for `expGammaMeanOfMortality`. -/
theorem expGammaMeanOfMortality_def (μLambda vLambda : ℝ) :
    expGammaMeanOfMortality μLambda vLambda =
      (μLambda / (μLambda + vLambda)) ^ (μLambda ^ 2 / vLambda) :=
  rfl

/-- Variance of infectivity `v_x` expressed in terms of the mean `μLambda` and variance
`vLambda` of the effective microbial mortality rate. -/
@[expose] def expGammaVarOfMortality (μLambda vLambda : ℝ) : ℝ :=
  (μLambda / (μLambda + 2 * vLambda)) ^ (μLambda ^ 2 / vLambda) -
    (μLambda / (μLambda + vLambda)) ^ (2 * μLambda ^ 2 / vLambda)

/-- Unfolding lemma for `expGammaVarOfMortality`. -/
theorem expGammaVarOfMortality_def (μLambda vLambda : ℝ) :
    expGammaVarOfMortality μLambda vLambda =
      (μLambda / (μLambda + 2 * vLambda)) ^ (μLambda ^ 2 / vLambda) -
        (μLambda / (μLambda + vLambda)) ^ (2 * μLambda ^ 2 / vLambda) :=
  rfl

/-- Closed-form mean bridge: for `μLambda > 0` and `vLambda > 0`, the mean of
`expGammaMeasure (mortalityRateOfMoments μLambda vLambda) (mortalityShapeOfMoments μLambda vLambda)`
equals `expGammaMeanOfMortality μLambda vLambda`. -/
theorem integral_id_expGammaMeasure_of_mortality {μLambda vLambda : ℝ} (hμ : 0 < μLambda)
    (hv : 0 < vLambda) :
    ∫ x : ℝ, x ∂ProbabilityTheory.expGammaMeasure (mortalityRateOfMoments μLambda vLambda)
      (mortalityShapeOfMoments μLambda vLambda) = expGammaMeanOfMortality μLambda vLambda := by
  rw [ProbabilityTheory.integral_id_expGammaMeasure
    (mortalityRateOfMoments_pos hμ hv) (mortalityShapeOfMoments_pos hμ hv),
    mortalityRateOfMoments_def, mortalityShapeOfMoments_def, expGammaMeanOfMortality_def]
  congr 1
  field_simp

/-- Closed-form variance bridge: for `μLambda > 0` and `vLambda > 0`, the variance of
`expGammaMeasure (mortalityRateOfMoments μLambda vLambda) (mortalityShapeOfMoments μLambda vLambda)`
equals `expGammaVarOfMortality μLambda vLambda`. -/
theorem variance_id_expGammaMeasure_of_mortality {μLambda vLambda : ℝ} (hμ : 0 < μLambda)
    (hv : 0 < vLambda) :
    variance id (ProbabilityTheory.expGammaMeasure (mortalityRateOfMoments μLambda vLambda)
      (mortalityShapeOfMoments μLambda vLambda)) = expGammaVarOfMortality μLambda vLambda := by
  rw [ProbabilityTheory.variance_id_expGammaMeasure
    (mortalityRateOfMoments_pos hμ hv) (mortalityShapeOfMoments_pos hμ hv),
    mortalityRateOfMoments_def, mortalityShapeOfMoments_def, expGammaVarOfMortality_def]
  congr 1
  · congr 1
    field_simp
  · congr 1
    · field_simp
    · ring

/-- For `μLambda > 0` and `vLambda > 0`, the mean infectivity
`expGammaMeanOfMortality μLambda vLambda` is strictly positive. -/
theorem expGammaMeanOfMortality_pos {μLambda vLambda : ℝ} (hμ : 0 < μLambda) (hv : 0 < vLambda) :
    0 < expGammaMeanOfMortality μLambda vLambda := by
  rw [expGammaMeanOfMortality_def]
  exact Real.rpow_pos_of_pos (div_pos hμ (add_pos hμ hv)) _

/-- For `μLambda > 0` and `vLambda > 0`, the mean infectivity
`expGammaMeanOfMortality μLambda vLambda` is strictly less than `1`. -/
theorem expGammaMeanOfMortality_lt_one {μLambda vLambda : ℝ} (hμ : 0 < μLambda)
    (hv : 0 < vLambda) :
    expGammaMeanOfMortality μLambda vLambda < 1 := by
  rw [expGammaMeanOfMortality_def]
  exact Real.rpow_lt_one (div_pos hμ (add_pos hμ hv)).le
    ((div_lt_one (add_pos hμ hv)).mpr (lt_add_of_pos_right μLambda hv))
    (div_pos (sq_pos_of_pos hμ) hv)

/-- For `μLambda > 0` and `vLambda > 0`, the mean infectivity
`expGammaMeanOfMortality μLambda vLambda` lies in `(0, 1)`. -/
theorem expGammaMeanOfMortality_mem_Ioo {μLambda vLambda : ℝ} (hμ : 0 < μLambda)
    (hv : 0 < vLambda) :
    expGammaMeanOfMortality μLambda vLambda ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨expGammaMeanOfMortality_pos hμ hv, expGammaMeanOfMortality_lt_one hμ hv⟩

/-- For `μLambda > 0` and `vLambda > 0`, the variance of infectivity
`expGammaVarOfMortality μLambda vLambda` is strictly positive. -/
theorem expGammaVarOfMortality_pos {μLambda vLambda : ℝ} (hμ : 0 < μLambda) (hv : 0 < vLambda) :
    0 < expGammaVarOfMortality μLambda vLambda := by
  rw [← variance_id_expGammaMeasure_of_mortality hμ hv]
  exact ProbabilityTheory.variance_id_expGammaMeasure_pos
    (mortalityRateOfMoments_pos hμ hv) (mortalityShapeOfMoments_pos hμ hv)

/-- For fixed `vLambda > 0`, `μLambda ↦ mortalityRateOfMoments μLambda vLambda` is strictly
increasing on `(0, ∞)`. -/
theorem strictMonoOn_mortalityRateOfMoments_mean {vLambda : ℝ} (hv : 0 < vLambda) :
    StrictMonoOn (fun μLambda ↦ mortalityRateOfMoments μLambda vLambda) (Set.Ioi 0) :=
  fun _ _ _ _ hlt ↦ div_lt_div_of_pos_right hlt hv

/-- For fixed `μLambda > 0`, `vLambda ↦ mortalityRateOfMoments μLambda vLambda` is strictly
decreasing on `(0, ∞)`. -/
theorem strictAntiOn_mortalityRateOfMoments_var {μLambda : ℝ} (hμ : 0 < μLambda) :
    StrictAntiOn (fun vLambda ↦ mortalityRateOfMoments μLambda vLambda) (Set.Ioi 0) :=
  fun _ hv₁ _ _ hlt ↦ div_lt_div_of_pos_left hμ hv₁ hlt

/-- For fixed `vLambda > 0`, `μLambda ↦ mortalityShapeOfMoments μLambda vLambda` is strictly
increasing on `(0, ∞)`. -/
theorem strictMonoOn_mortalityShapeOfMoments_mean {vLambda : ℝ} (hv : 0 < vLambda) :
    StrictMonoOn (fun μLambda ↦ mortalityShapeOfMoments μLambda vLambda) (Set.Ioi 0) := by
  intro μ₁ hμ₁ μ₂ _ hlt
  dsimp only
  rw [mortalityShapeOfMoments_def, mortalityShapeOfMoments_def]
  exact div_lt_div_of_pos_right (sq_lt_sq' (by linarith [mem_Ioi.mp hμ₁]) hlt) hv

/-- For fixed `μLambda > 0`, `vLambda ↦ mortalityShapeOfMoments μLambda vLambda` is strictly
decreasing on `(0, ∞)`. -/
theorem strictAntiOn_mortalityShapeOfMoments_var {μLambda : ℝ} (hμ : 0 < μLambda) :
    StrictAntiOn (fun vLambda ↦ mortalityShapeOfMoments μLambda vLambda) (Set.Ioi 0) :=
  fun _ hv₁ _ _ hlt ↦ div_lt_div_of_pos_left (sq_pos_of_pos hμ) hv₁ hlt

private lemma expGammaMeanOfMortality_eq_exp {μLambda vLambda : ℝ} (hμ : 0 < μLambda)
    (hv : 0 < vLambda) :
    expGammaMeanOfMortality μLambda vLambda =
      Real.exp ((μLambda ^ 2 / vLambda) * Real.log (μLambda / (μLambda + vLambda))) := by
  rw [expGammaMeanOfMortality_def, Real.rpow_def_of_pos (div_pos hμ (add_pos hμ hv)), mul_comm]

/-- Higher mean microbial mortality lowers mean infectivity: for fixed mortality variance
`vLambda > 0`, `μLambda ↦ expGammaMeanOfMortality μLambda vLambda` is strictly antitone on
`(0, ∞)`. -/
theorem strictAntiOn_expGammaMeanOfMortality_mean {vLambda : ℝ} (hv : 0 < vLambda) :
    StrictAntiOn (fun μLambda ↦ expGammaMeanOfMortality μLambda vLambda) (Set.Ioi 0) := by
  let φ : ℝ → ℝ := fun μ ↦ (μ ^ 2 / vLambda) * Real.log (μ / (μ + vLambda))
  have hφ_cont : ContinuousOn φ (Set.Ioi 0) := by
    refine ContinuousOn.mul ((continuousOn_pow 2).div_const vLambda) ?_
    refine ContinuousOn.comp continuousOn_log
      (continuousOn_id.div (continuousOn_id.add continuousOn_const)
        fun μ (hμ : 0 < μ) ↦ (add_pos hμ hv).ne')
      fun μ (hμ : 0 < μ) ↦ (div_pos hμ (add_pos hμ hv)).ne'
  have hφ_neg : ∀ μ ∈ interior (Set.Ioi (0 : ℝ)), deriv φ μ < 0 := by
    intro μ hμ
    rw [interior_Ioi] at hμ
    have hμv : 0 < μ + vLambda := add_pos hμ hv
    have hrat_deriv : HasDerivAt (fun x : ℝ ↦ x / (x + vLambda))
        ((1 * (μ + vLambda) - μ * 1) / (μ + vLambda) ^ 2) μ :=
      (hasDerivAt_id μ).div ((hasDerivAt_id μ).add_const vLambda) hμv.ne'
    have hlog_deriv : HasDerivAt (fun x : ℝ ↦ Real.log (x / (x + vLambda)))
        (vLambda / (μ * (μ + vLambda))) μ := by
      have hd := hrat_deriv.log (div_pos hμ hμv).ne'
      refine hd.congr_deriv ?_
      field_simp
      ring
    have hpow_deriv : HasDerivAt (fun x : ℝ ↦ x ^ 2 / vLambda) (2 * μ / vLambda) μ := by
      simpa using (hasDerivAt_pow 2 μ).div_const vLambda
    have hφ_deriv : HasDerivAt φ
        ((μ / vLambda) * (2 * Real.log (μ / (μ + vLambda)) + vLambda / (μ + vLambda))) μ := by
      refine (hpow_deriv.mul hlog_deriv).congr_deriv ?_
      field_simp
    rw [hφ_deriv.deriv]
    let u : ℝ := μ / (μ + vLambda)
    have hu_pos : 0 < u := div_pos hμ hμv
    have hu_lt : u < 1 := (div_lt_one hμv).mpr (lt_add_of_pos_right μ hv)
    have h1 : Real.log u < u - 1 := Real.log_lt_sub_one_of_pos hu_pos hu_lt.ne
    have h2 : Real.log u < 0 := Real.log_neg hu_pos hu_lt
    have hsub : 1 - u = vLambda / (μ + vLambda) := by
      dsimp [u]
      field_simp
      ring
    have hbracket : 2 * Real.log u + vLambda / (μ + vLambda) < 0 := by
      rw [← hsub]
      linarith
    exact mul_neg_of_pos_of_neg (div_pos hμ hv) hbracket
  have hφ_anti : StrictAntiOn φ (Set.Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0) hφ_cont hφ_neg
  intro μ₁ hμ₁ μ₂ hμ₂ hlt
  dsimp only
  rw [expGammaMeanOfMortality_eq_exp hμ₁ hv, expGammaMeanOfMortality_eq_exp hμ₂ hv]
  exact Real.exp_lt_exp.mpr (hφ_anti hμ₁ hμ₂ hlt)

/-- Higher mortality variance enhances mean infectivity: for fixed mean microbial mortality
`μLambda > 0`, `vLambda ↦ expGammaMeanOfMortality μLambda vLambda` is strictly monotone on
`(0, ∞)`. -/
theorem strictMonoOn_expGammaMeanOfMortality_var {μLambda : ℝ} (hμ : 0 < μLambda) :
    StrictMonoOn (fun vLambda ↦ expGammaMeanOfMortality μLambda vLambda) (Set.Ioi 0) := by
  let ψ : ℝ → ℝ := fun v ↦ (μLambda ^ 2 / v) * Real.log (μLambda / (μLambda + v))
  have hψ_cont : ContinuousOn ψ (Set.Ioi 0) := by
    refine ContinuousOn.mul (continuousOn_const.div continuousOn_id
      fun v (hv : 0 < v) ↦ hv.ne') ?_
    refine ContinuousOn.comp continuousOn_log
      (continuousOn_const.div (continuousOn_const.add continuousOn_id)
        fun v (hv : 0 < v) ↦ (add_pos hμ hv).ne')
      fun v (hv : 0 < v) ↦ (div_pos hμ (add_pos hμ hv)).ne'
  have hψ_pos : ∀ v ∈ interior (Set.Ioi (0 : ℝ)), 0 < deriv ψ v := by
    intro v hv
    rw [interior_Ioi] at hv
    have hμv : 0 < μLambda + v := add_pos hμ hv
    have hrat_deriv : HasDerivAt (fun y : ℝ ↦ μLambda / (μLambda + y))
        ((0 * (μLambda + v) - μLambda * 1) / (μLambda + v) ^ 2) v :=
      (hasDerivAt_const v μLambda).div ((hasDerivAt_id v).const_add μLambda) hμv.ne'
    have hlog_deriv : HasDerivAt (fun y : ℝ ↦ Real.log (μLambda / (μLambda + y)))
        (-(μLambda + v)⁻¹) v := by
      have hd := hrat_deriv.log (div_pos hμ hμv).ne'
      refine hd.congr_deriv ?_
      field_simp
      ring
    have hpow_deriv : HasDerivAt (fun y : ℝ ↦ μLambda ^ 2 / y) (-(μLambda ^ 2 / v ^ 2)) v := by
      have hd := (hasDerivAt_inv hv.ne').const_mul (μLambda ^ 2)
      refine hd.congr_deriv ?_
      ring
    have hψ_deriv : HasDerivAt ψ
        ((μLambda ^ 2 / v ^ 2) * (-Real.log (μLambda / (μLambda + v)) - v / (μLambda + v))) v :=
      by
        refine (hpow_deriv.mul hlog_deriv).congr_deriv ?_
        field_simp
        ring
    rw [hψ_deriv.deriv]
    let u : ℝ := μLambda / (μLambda + v)
    have hu_pos : 0 < u := div_pos hμ hμv
    have hu_lt : u < 1 := (div_lt_one hμv).mpr (lt_add_of_pos_right μLambda hv)
    have h1 : Real.log u < u - 1 := Real.log_lt_sub_one_of_pos hu_pos hu_lt.ne
    have hsub : 1 - u = v / (μLambda + v) := by
      dsimp [u]
      field_simp
      ring
    have hbracket : 0 < -Real.log u - v / (μLambda + v) := by
      rw [← hsub]
      linarith
    exact mul_pos (div_pos (sq_pos_of_pos hμ) (sq_pos_of_pos hv)) hbracket
  have hψ_mono : StrictMonoOn ψ (Set.Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0) hψ_cont hψ_pos
  intro v₁ hv₁ v₂ hv₂ hlt
  dsimp only
  rw [expGammaMeanOfMortality_eq_exp hμ hv₁, expGammaMeanOfMortality_eq_exp hμ hv₂]
  exact Real.exp_lt_exp.mpr (hψ_mono hv₁ hv₂ hlt)

private lemma tendsto_rpow_mortality_var_zero {μLambda c : ℝ} (hμ : 0 < μLambda) (hc : 0 < c)
    (q : ℝ) :
    Tendsto (fun v : ℝ ↦ (μLambda / (μLambda + c * v)) ^ (q * μLambda ^ 2 / v))
      (𝓝[>] 0) (𝓝 (Real.exp (-c * q * μLambda))) := by
  have hd : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
  have hs : Tendsto (fun u : ℝ ↦ u⁻¹ * Real.log (1 + u)) (𝓝[≠] 0) (𝓝 1) := by
    simpa [slope_def_field, div_eq_inv_mul] using hd.tendsto_slope_zero
  have hu : Tendsto (fun v : ℝ ↦ c * v / μLambda) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : ContinuousAt (fun v : ℝ ↦ c * v / μLambda) 0 := by fun_prop
      simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v)
      exact div_ne_zero (mul_pos hc hv).ne' hμ.ne'
  have harg : Tendsto (fun v : ℝ ↦ -(c * q * μLambda) *
      ((c * v / μLambda)⁻¹ * Real.log (1 + c * v / μLambda)))
      (𝓝[>] 0) (𝓝 (-c * q * μLambda)) := by
    simpa using (hs.comp hu).const_mul (-(c * q * μLambda))
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp harg
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v)
  dsimp only [Function.comp_def]
  have hden : 0 < μLambda + c * v := by positivity
  have hquot : 0 < μLambda / (μLambda + c * v) := div_pos hμ hden
  rw [Real.rpow_def_of_pos hquot]
  congr 1
  have h1 : μLambda / (μLambda + c * v) = (1 + c * v / μLambda)⁻¹ := by
    field_simp [hμ.ne', hden.ne']
  rw [h1, Real.log_inv]
  field_simp [hμ.ne', hv.ne', hc.ne']

/-- Vanishing mortality-variance limit for mean infectivity: for fixed `μLambda > 0`, as
`vLambda → 0⁺`, `expGammaMeanOfMortality μLambda vLambda → Real.exp (-μLambda)`. -/
theorem tendsto_expGammaMeanOfMortality_var_zero {μLambda : ℝ} (hμ : 0 < μLambda) :
    Tendsto (fun vLambda ↦ expGammaMeanOfMortality μLambda vLambda)
      (𝓝[>] 0) (𝓝 (Real.exp (-μLambda))) := by
  have h := tendsto_rpow_mortality_var_zero hμ one_pos 1
  simpa [expGammaMeanOfMortality_def] using h

/-- Vanishing mortality-variance limit for infectivity variance: for fixed `μLambda > 0`, as
`vLambda → 0⁺`, `expGammaVarOfMortality μLambda vLambda → 0`. -/
theorem tendsto_expGammaVarOfMortality_var_zero {μLambda : ℝ} (hμ : 0 < μLambda) :
    Tendsto (fun vLambda ↦ expGammaVarOfMortality μLambda vLambda)
      (𝓝[>] 0) (𝓝 0) := by
  have h1 := tendsto_rpow_mortality_var_zero hμ two_pos 1
  have h2 := tendsto_rpow_mortality_var_zero hμ one_pos 2
  have hsub := h1.sub h2
  have h0 : Real.exp (-2 * 1 * μLambda) - Real.exp (-1 * 2 * μLambda) = 0 := by ring_nf
  rw [h0] at hsub
  refine hsub.congr fun v ↦ ?_
  rw [expGammaVarOfMortality_def]
  simp only [one_mul]

private lemma tendsto_rpow_mortality_mean_zero {w : ℝ} (hw : 0 < w) (q : ℝ) :
    Tendsto (fun μ : ℝ ↦ (μ / (μ + w)) ^ (q * μ ^ 2 / w)) (𝓝[>] 0) (𝓝 1) := by
  have hlog1 : Tendsto (fun μ : ℝ ↦ Real.log μ * μ ^ (2 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    _root_.tendsto_log_mul_rpow_nhdsGT_zero two_pos
  have hlog1' : Tendsto (fun μ : ℝ ↦ (q / w) * (Real.log μ * μ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have hm := hlog1.const_mul (q / w)
    rw [mul_zero] at hm
    refine hm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
    rw [Real.rpow_two]
  have hlog2 : Tendsto (fun μ : ℝ ↦ (q * μ ^ 2 / w) * Real.log (μ + w)) (𝓝[>] 0) (𝓝 0) := by
    have hc1 : ContinuousAt (fun μ : ℝ ↦ q * μ ^ 2 / w) 0 := by fun_prop
    have hc2 : ContinuousAt (fun μ : ℝ ↦ Real.log (μ + w)) 0 :=
      (Real.continuousAt_log (by simpa using hw.ne')).comp
        (continuousAt_id.add continuousAt_const)
    have hmul : ContinuousAt (fun μ : ℝ ↦ (q * μ ^ 2 / w) * Real.log (μ + w)) 0 := hc1.mul hc2
    simpa using hmul.tendsto.mono_left nhdsWithin_le_nhds
  have harg := hlog1'.sub hlog2
  rw [sub_zero] at harg
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp harg
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
  dsimp only [Function.comp_def]
  have hden : 0 < μ + w := add_pos hμ hw
  rw [Real.rpow_def_of_pos (div_pos hμ hden), Real.log_div hμ.ne' hden.ne']
  congr 1
  ring

/-- Small mean-mortality limit for mean infectivity: for fixed `vLambda > 0`, as `μLambda → 0⁺`,
`expGammaMeanOfMortality μLambda vLambda → 1`. -/
theorem tendsto_expGammaMeanOfMortality_mean_zero {vLambda : ℝ} (hv : 0 < vLambda) :
    Tendsto (fun μLambda ↦ expGammaMeanOfMortality μLambda vLambda)
      (𝓝[>] 0) (𝓝 1) := by
  simpa [expGammaMeanOfMortality_def] using tendsto_rpow_mortality_mean_zero hv 1

/-- Small mean-mortality limit for infectivity variance: for fixed `vLambda > 0`, as
`μLambda → 0⁺`, `expGammaVarOfMortality μLambda vLambda → 0`. -/
theorem tendsto_expGammaVarOfMortality_mean_zero {vLambda : ℝ} (hv : 0 < vLambda) :
    Tendsto (fun μLambda ↦ expGammaVarOfMortality μLambda vLambda)
      (𝓝[>] 0) (𝓝 0) := by
  have h1 := tendsto_rpow_mortality_mean_zero (mul_pos two_pos hv) 2
  have h2 := tendsto_rpow_mortality_mean_zero hv 2
  have hsub := h1.sub h2
  rw [sub_self] at hsub
  refine hsub.congr fun μ ↦ ?_
  rw [expGammaVarOfMortality_def]
  have hexp : 2 * μ ^ 2 / (2 * vLambda) = μ ^ 2 / vLambda := by
    field_simp [hv.ne']
  rw [hexp]

/-! ### 5. Four shape regimes in `(μLambda, vLambda)` space and Fig. 3/7 witnesses -/

/-- Regime (i) — Highly heterogeneous infectivity (`vLambda > max μLambda (μLambda ^ 2)` for
`μLambda > 0`): corresponds to `alphaHat < 1` and `betaHat < 1` (U-shaped density diverging at
`0⁺` and `1⁻`). -/
@[expose] def isRegimeI (μLambda vLambda : ℝ) : Prop :=
  0 < μLambda ∧ max μLambda (μLambda ^ 2) < vLambda

/-- Unfolding lemma for `isRegimeI`. -/
theorem isRegimeI_def (μLambda vLambda : ℝ) :
    isRegimeI μLambda vLambda ↔ 0 < μLambda ∧ max μLambda (μLambda ^ 2) < vLambda :=
  Iff.rfl

/-- Regime (ii) — High infectivity with intermediate heterogeneity
(`μLambda < 1` and `μLambda ^ 2 < vLambda < μLambda` for `μLambda > 0`): corresponds to
`1 < alphaHat` and `betaHat < 1` (strictly increasing J-shaped density vanishing at `0⁺` and
diverging at `1⁻`). -/
@[expose] def isRegimeII (μLambda vLambda : ℝ) : Prop :=
  0 < μLambda ∧ μLambda < 1 ∧ μLambda ^ 2 < vLambda ∧ vLambda < μLambda

/-- Unfolding lemma for `isRegimeII`. -/
theorem isRegimeII_def (μLambda vLambda : ℝ) :
    isRegimeII μLambda vLambda ↔
      0 < μLambda ∧ μLambda < 1 ∧ μLambda ^ 2 < vLambda ∧ vLambda < μLambda :=
  Iff.rfl

/-- Regime (iii) — Low infectivity with intermediate heterogeneity
(`1 < μLambda` and `μLambda < vLambda < μLambda ^ 2`): corresponds to `alphaHat < 1` and
`1 < betaHat` (strictly decreasing reverse-J density diverging at `0⁺` and vanishing at `1⁻`). -/
@[expose] def isRegimeIII (μLambda vLambda : ℝ) : Prop :=
  1 < μLambda ∧ μLambda < vLambda ∧ vLambda < μLambda ^ 2

/-- Unfolding lemma for `isRegimeIII`. -/
theorem isRegimeIII_def (μLambda vLambda : ℝ) :
    isRegimeIII μLambda vLambda ↔ 1 < μLambda ∧ μLambda < vLambda ∧ vLambda < μLambda ^ 2 :=
  Iff.rfl

/-- Regime (iv) — Low heterogeneity (`vLambda < min μLambda (μLambda ^ 2)` for
`μLambda > 0, vLambda > 0`): corresponds to `1 < alphaHat` and `1 < betaHat` (unimodal density
vanishing at `0⁺` and `1⁻`). -/
@[expose] def isRegimeIV (μLambda vLambda : ℝ) : Prop :=
  0 < μLambda ∧ 0 < vLambda ∧ vLambda < min μLambda (μLambda ^ 2)

/-- Unfolding lemma for `isRegimeIV`. -/
theorem isRegimeIV_def (μLambda vLambda : ℝ) :
    isRegimeIV μLambda vLambda ↔
      0 < μLambda ∧ 0 < vLambda ∧ vLambda < min μLambda (μLambda ^ 2) :=
  Iff.rfl

/-- Equivalence between Regime (i) in `(μLambda, vLambda)` space and
`alphaHat < 1 ∧ betaHat < 1`. -/
theorem isRegimeI_iff {μLambda vLambda : ℝ} (hμ : 0 < μLambda) (hv : 0 < vLambda) :
    isRegimeI μLambda vLambda ↔
      mortalityRateOfMoments μLambda vLambda < 1 ∧
        mortalityShapeOfMoments μLambda vLambda < 1 := by
  rw [isRegimeI_def, mortalityRateOfMoments_def, mortalityShapeOfMoments_def, max_lt_iff,
    div_lt_one hv, div_lt_one hv]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hμ, h⟩⟩

/-- Equivalence between Regime (ii) in `(μLambda, vLambda)` space and
`1 < alphaHat ∧ betaHat < 1`. -/
theorem isRegimeII_iff {μLambda vLambda : ℝ} (hμ : 0 < μLambda) (hv : 0 < vLambda) :
    isRegimeII μLambda vLambda ↔
      1 < mortalityRateOfMoments μLambda vLambda ∧
        mortalityShapeOfMoments μLambda vLambda < 1 := by
  rw [isRegimeII_def, mortalityRateOfMoments_def, mortalityShapeOfMoments_def,
    one_lt_div hv, div_lt_one hv]
  refine ⟨fun ⟨_, _, h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ?_⟩
  have hsq : μLambda ^ 2 < μLambda := h1.trans h2
  have hμ1 : μLambda < 1 := by nlinarith
  exact ⟨hμ, hμ1, h1, h2⟩

/-- Equivalence between Regime (iii) in `(μLambda, vLambda)` space and
`alphaHat < 1 ∧ 1 < betaHat`. -/
theorem isRegimeIII_iff {μLambda vLambda : ℝ} (hμ : 0 < μLambda) (hv : 0 < vLambda) :
    isRegimeIII μLambda vLambda ↔
      mortalityRateOfMoments μLambda vLambda < 1 ∧
        1 < mortalityShapeOfMoments μLambda vLambda := by
  rw [isRegimeIII_def, mortalityRateOfMoments_def, mortalityShapeOfMoments_def,
    div_lt_one hv, one_lt_div hv]
  refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  have hsq : μLambda < μLambda ^ 2 := h1.trans h2
  have h1μ : 1 < μLambda := by nlinarith
  exact ⟨h1μ, h1, h2⟩

/-- Equivalence between Regime (iv) in `(μLambda, vLambda)` space and
`1 < alphaHat ∧ 1 < betaHat`. -/
theorem isRegimeIV_iff {μLambda vLambda : ℝ} (hμ : 0 < μLambda) (hv : 0 < vLambda) :
    isRegimeIV μLambda vLambda ↔
      1 < mortalityRateOfMoments μLambda vLambda ∧
        1 < mortalityShapeOfMoments μLambda vLambda := by
  rw [isRegimeIV_def, mortalityRateOfMoments_def, mortalityShapeOfMoments_def, lt_min_iff,
    one_lt_div hv, one_lt_div hv]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hμ, hv, h⟩⟩

/-- Density shape properties in Regime (i): `expGammaPDFReal alphaHat betaHat` diverges to `+∞`
at both `0⁺` and `1⁻` and attains a unique strict global minimum on `(0, 1)` at
`expGammaMode alphaHat betaHat`. -/
theorem regimeI_density_shape {μLambda vLambda : ℝ} (hreg : isRegimeI μLambda vLambda) :
    let alphaHat := mortalityRateOfMoments μLambda vLambda
    let betaHat := mortalityShapeOfMoments μLambda vLambda
    Tendsto (ProbabilityTheory.expGammaPDFReal alphaHat betaHat) (𝓝[>] 0) atTop ∧
      Tendsto (ProbabilityTheory.expGammaPDFReal alphaHat betaHat) (𝓝[<] 1) atTop ∧
      ProbabilityTheory.expGammaMode alphaHat betaHat ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, x ≠ ProbabilityTheory.expGammaMode alphaHat betaHat →
        ProbabilityTheory.expGammaPDFReal alphaHat betaHat
            (ProbabilityTheory.expGammaMode alphaHat betaHat) <
          ProbabilityTheory.expGammaPDFReal alphaHat betaHat x := by
  have hμ : 0 < μLambda := hreg.1
  have hv : 0 < vLambda := (lt_max_iff.mpr (Or.inl hμ)).trans hreg.2
  have hα0 : 0 < mortalityRateOfMoments μLambda vLambda := mortalityRateOfMoments_pos hμ hv
  have hβ0 : 0 < mortalityShapeOfMoments μLambda vLambda := mortalityShapeOfMoments_pos hμ hv
  obtain ⟨hα1, hβ1⟩ := (isRegimeI_iff hμ hv).mp hreg
  refine ⟨ProbabilityTheory.tendsto_expGammaPDFReal_zero_of_lt_one hα0 hα1 hβ0,
    ProbabilityTheory.tendsto_expGammaPDFReal_one_of_lt_one hα0 hβ0 hβ1,
    ProbabilityTheory.expGammaMode_mem_Ioo
      (div_pos_of_neg_of_neg (sub_neg.mpr hβ1) (sub_neg.mpr hα1)),
    fun x hx hne ↦ ProbabilityTheory.mode_lt_expGammaPDFReal hα0 hα1 hβ0 hβ1 hx hne⟩

/-- Density shape properties in Regime (ii): `expGammaPDFReal alphaHat betaHat` is strictly
increasing on `(0, 1)`, vanishes at `0⁺`, and diverges to `+∞` at `1⁻`. -/
theorem regimeII_density_shape {μLambda vLambda : ℝ} (hreg : isRegimeII μLambda vLambda) :
    let alphaHat := mortalityRateOfMoments μLambda vLambda
    let betaHat := mortalityShapeOfMoments μLambda vLambda
    StrictMonoOn (ProbabilityTheory.expGammaPDFReal alphaHat betaHat) (Set.Ioo 0 1) ∧
      Tendsto (ProbabilityTheory.expGammaPDFReal alphaHat betaHat) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (ProbabilityTheory.expGammaPDFReal alphaHat betaHat) (𝓝[<] 1) atTop := by
  have hμ : 0 < μLambda := hreg.1
  have hv : 0 < vLambda := (sq_pos_of_pos hμ).trans hreg.2.2.1
  have hβ0 : 0 < mortalityShapeOfMoments μLambda vLambda := mortalityShapeOfMoments_pos hμ hv
  obtain ⟨hα1, hβ1⟩ := (isRegimeII_iff hμ hv).mp hreg
  exact ⟨ProbabilityTheory.strictMonoOn_expGammaPDFReal_of_one_lt_of_lt_one hα1 hβ0 hβ1,
    ProbabilityTheory.tendsto_expGammaPDFReal_zero_of_one_lt hα1 hβ0,
    ProbabilityTheory.tendsto_expGammaPDFReal_one_of_lt_one (zero_lt_one.trans hα1) hβ0 hβ1⟩

/-- Density shape properties in Regime (iii): `expGammaPDFReal alphaHat betaHat` is strictly
decreasing on `(0, 1)`, diverges to `+∞` at `0⁺`, and vanishes at `1⁻`. -/
theorem regimeIII_density_shape {μLambda vLambda : ℝ} (hreg : isRegimeIII μLambda vLambda) :
    let alphaHat := mortalityRateOfMoments μLambda vLambda
    let betaHat := mortalityShapeOfMoments μLambda vLambda
    StrictAntiOn (ProbabilityTheory.expGammaPDFReal alphaHat betaHat) (Set.Ioo 0 1) ∧
      Tendsto (ProbabilityTheory.expGammaPDFReal alphaHat betaHat) (𝓝[>] 0) atTop ∧
      Tendsto (ProbabilityTheory.expGammaPDFReal alphaHat betaHat) (𝓝[<] 1) (𝓝 0) := by
  have hμ : 0 < μLambda := zero_lt_one.trans hreg.1
  have hv : 0 < vLambda := hμ.trans hreg.2.1
  have hα0 : 0 < mortalityRateOfMoments μLambda vLambda := mortalityRateOfMoments_pos hμ hv
  obtain ⟨hα1, hβ1⟩ := (isRegimeIII_iff hμ hv).mp hreg
  exact ⟨ProbabilityTheory.strictAntiOn_expGammaPDFReal_of_lt_one_of_one_lt hα0 hα1 hβ1,
    ProbabilityTheory.tendsto_expGammaPDFReal_zero_of_lt_one hα0 hα1 (zero_lt_one.trans hβ1),
    ProbabilityTheory.tendsto_expGammaPDFReal_one_of_one_lt hα0 hβ1⟩

/-- Density shape properties in Regime (iv): `expGammaPDFReal alphaHat betaHat` vanishes at both
`0⁺` and `1⁻` and attains a unique strict global maximum on `(0, 1)` at
`expGammaMode alphaHat betaHat`. -/
theorem regimeIV_density_shape {μLambda vLambda : ℝ} (hreg : isRegimeIV μLambda vLambda) :
    let alphaHat := mortalityRateOfMoments μLambda vLambda
    let betaHat := mortalityShapeOfMoments μLambda vLambda
    Tendsto (ProbabilityTheory.expGammaPDFReal alphaHat betaHat) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (ProbabilityTheory.expGammaPDFReal alphaHat betaHat) (𝓝[<] 1) (𝓝 0) ∧
      ProbabilityTheory.expGammaMode alphaHat betaHat ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, x ≠ ProbabilityTheory.expGammaMode alphaHat betaHat →
        ProbabilityTheory.expGammaPDFReal alphaHat betaHat x <
          ProbabilityTheory.expGammaPDFReal alphaHat betaHat
            (ProbabilityTheory.expGammaMode alphaHat betaHat) := by
  have hμ : 0 < μLambda := hreg.1
  have hv : 0 < vLambda := hreg.2.1
  obtain ⟨hα1, hβ1⟩ := (isRegimeIV_iff hμ hv).mp hreg
  refine ⟨ProbabilityTheory.tendsto_expGammaPDFReal_zero_of_one_lt hα1 (zero_lt_one.trans hβ1),
    ProbabilityTheory.tendsto_expGammaPDFReal_one_of_one_lt (zero_lt_one.trans hα1) hβ1,
    ProbabilityTheory.expGammaMode_mem_Ioo
      (div_pos (sub_pos.mpr hβ1) (sub_pos.mpr hα1)),
    fun x hx hne ↦ ProbabilityTheory.expGammaPDFReal_lt_mode hα1 hβ1 hx hne⟩

/-- Exhaustive partition of `(0, ∞)² \ ({vLambda = μLambda} ∪ {vLambda = μLambda ^ 2})` into the
four shape regimes. -/
theorem regime_partition_of_ne {μLambda vLambda : ℝ} (hμ : 0 < μLambda) (hv : 0 < vLambda)
    (hne_mean : vLambda ≠ μLambda) (hne_sq : vLambda ≠ μLambda ^ 2) :
    isRegimeI μLambda vLambda ∨ isRegimeII μLambda vLambda ∨
      isRegimeIII μLambda vLambda ∨ isRegimeIV μLambda vLambda := by
  rcases lt_or_gt_of_ne hne_mean with hv_lt_μ | hμ_lt_v <;>
    rcases lt_or_gt_of_ne hne_sq with hv_lt_sq | hsq_lt_v
  · exact Or.inr (Or.inr (Or.inr ⟨hμ, hv, lt_min hv_lt_μ hv_lt_sq⟩))
  · have hμ1 : μLambda < 1 := by nlinarith
    exact Or.inr (Or.inl ⟨hμ, hμ1, hsq_lt_v, hv_lt_μ⟩)
  · have h1μ : 1 < μLambda := by nlinarith
    exact Or.inr (Or.inr (Or.inl ⟨h1μ, hμ_lt_v, hv_lt_sq⟩))
  · exact Or.inl ⟨hμ, max_lt hμ_lt_v hsq_lt_v⟩

/-- Pairwise mutual exclusivity of the four shape regimes across all `(μLambda, vLambda) ∈ ℝ²`.
-/
theorem regime_disjoint (μLambda vLambda : ℝ) :
    ¬ (isRegimeI μLambda vLambda ∧ isRegimeII μLambda vLambda) ∧
      ¬ (isRegimeI μLambda vLambda ∧ isRegimeIII μLambda vLambda) ∧
      ¬ (isRegimeI μLambda vLambda ∧ isRegimeIV μLambda vLambda) ∧
      ¬ (isRegimeII μLambda vLambda ∧ isRegimeIII μLambda vLambda) ∧
      ¬ (isRegimeII μLambda vLambda ∧ isRegimeIV μLambda vLambda) ∧
      ¬ (isRegimeIII μLambda vLambda ∧ isRegimeIV μLambda vLambda) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨_, h1⟩, ⟨_, _, _, h2⟩⟩
    linarith [le_max_left μLambda (μLambda ^ 2)]
  · rintro ⟨⟨_, h1⟩, ⟨_, _, h2⟩⟩
    linarith [le_max_right μLambda (μLambda ^ 2)]
  · rintro ⟨⟨_, h1⟩, ⟨_, _, h2⟩⟩
    linarith [le_max_left μLambda (μLambda ^ 2), min_le_left μLambda (μLambda ^ 2)]
  · rintro ⟨⟨_, h1, _, _⟩, ⟨h2, _, _⟩⟩
    linarith
  · rintro ⟨⟨_, _, h1, _⟩, ⟨_, _, h2⟩⟩
    linarith [min_le_right μLambda (μLambda ^ 2)]
  · rintro ⟨⟨_, h1, _⟩, ⟨_, _, h2⟩⟩
    linarith [min_le_left μLambda (μLambda ^ 2)]

/-- Concrete numerical witness in Regime (i) (`(μLambda, vLambda) = (1/2, 1)`): gives
`(alphaHat, betaHat) = (1/2, 1/4)`, U-shaped density diverging at `0⁺` and `1⁻`, unique global
minimum at `Real.exp (-3 / 2)`, mean `(1/3) ^ (1/4)`, and variance
`(1/5) ^ (1/4) - (1/3) ^ (1/2)`. -/
theorem fig3_witness_regimeI :
    let μLambda : ℝ := 1 / 2
    let vLambda : ℝ := 1
    let alphaHat := mortalityRateOfMoments μLambda vLambda
    let betaHat := mortalityShapeOfMoments μLambda vLambda
    alphaHat = 1 / 2 ∧ betaHat = 1 / 4 ∧ isRegimeI μLambda vLambda ∧
      Tendsto (ProbabilityTheory.expGammaPDFReal alphaHat betaHat) (𝓝[>] 0) atTop ∧
      Tendsto (ProbabilityTheory.expGammaPDFReal alphaHat betaHat) (𝓝[<] 1) atTop ∧
      ProbabilityTheory.expGammaMode alphaHat betaHat = Real.exp (-3 / 2) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, x ≠ Real.exp (-3 / 2) →
        ProbabilityTheory.expGammaPDFReal alphaHat betaHat (Real.exp (-3 / 2)) <
          ProbabilityTheory.expGammaPDFReal alphaHat betaHat x) ∧
      expGammaMeanOfMortality μLambda vLambda = (1 / 3 : ℝ) ^ (1 / 4 : ℝ) ∧
      expGammaVarOfMortality μLambda vLambda =
        (1 / 5 : ℝ) ^ (1 / 4 : ℝ) - (1 / 3 : ℝ) ^ (1 / 2 : ℝ) := by
  intro μLambda vLambda alphaHat betaHat
  have hα : alphaHat = 1 / 2 := by norm_num [alphaHat, μLambda, vLambda, mortalityRateOfMoments]
  have hβ : betaHat = 1 / 4 := by norm_num [betaHat, μLambda, vLambda, mortalityShapeOfMoments]
  have hreg : isRegimeI μLambda vLambda := by norm_num [isRegimeI, μLambda, vLambda]
  obtain ⟨h0, h1, _, hmin⟩ := regimeI_density_shape hreg
  have hmode : ProbabilityTheory.expGammaMode alphaHat betaHat = Real.exp (-3 / 2) := by
    rw [ProbabilityTheory.expGammaMode_def, hα, hβ]
    norm_num
  have hmean : expGammaMeanOfMortality μLambda vLambda = (1 / 3 : ℝ) ^ (1 / 4 : ℝ) := by
    norm_num [expGammaMeanOfMortality, μLambda, vLambda]
  have hvar : expGammaVarOfMortality μLambda vLambda =
      (1 / 5 : ℝ) ^ (1 / 4 : ℝ) - (1 / 3 : ℝ) ^ (1 / 2 : ℝ) := by
    norm_num [expGammaVarOfMortality, μLambda, vLambda]
  refine ⟨hα, hβ, hreg, h0, h1, hmode, fun x hx hne ↦ ?_, hmean, hvar⟩
  rw [← hmode] at hne ⊢
  exact hmin x hx hne

/-- Concrete numerical witness in Regime (ii) (`(μLambda, vLambda) = (3/10, 1/4)`): gives
`(alphaHat, betaHat) = (6/5, 9/25)`, strictly increasing J-shaped density on `(0, 1)`, vanishing
at `0⁺`, and diverging at `1⁻`. -/
theorem fig3_witness_regimeII :
    let μLambda : ℝ := 3 / 10
    let vLambda : ℝ := 1 / 4
    let alphaHat := mortalityRateOfMoments μLambda vLambda
    let betaHat := mortalityShapeOfMoments μLambda vLambda
    alphaHat = 6 / 5 ∧ betaHat = 9 / 25 ∧ isRegimeII μLambda vLambda ∧
      StrictMonoOn (ProbabilityTheory.expGammaPDFReal alphaHat betaHat) (Set.Ioo 0 1) ∧
      Tendsto (ProbabilityTheory.expGammaPDFReal alphaHat betaHat) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (ProbabilityTheory.expGammaPDFReal alphaHat betaHat) (𝓝[<] 1) atTop := by
  intro μLambda vLambda alphaHat betaHat
  have hα : alphaHat = 6 / 5 := by norm_num [alphaHat, μLambda, vLambda, mortalityRateOfMoments]
  have hβ : betaHat = 9 / 25 := by norm_num [betaHat, μLambda, vLambda, mortalityShapeOfMoments]
  have hreg : isRegimeII μLambda vLambda := by norm_num [isRegimeII, μLambda, vLambda]
  obtain ⟨hmono, h0, h1⟩ := regimeII_density_shape hreg
  exact ⟨hα, hβ, hreg, hmono, h0, h1⟩

/-- Concrete numerical witness in Regime (iii) (`(μLambda, vLambda) = (3/2, 17/10)`): gives
`(alphaHat, betaHat) = (15/17, 45/34)`, strictly decreasing reverse-J density on `(0, 1)`,
diverging at `0⁺`, and vanishing at `1⁻`. -/
theorem fig3_witness_regimeIII :
    let μLambda : ℝ := 3 / 2
    let vLambda : ℝ := 17 / 10
    let alphaHat := mortalityRateOfMoments μLambda vLambda
    let betaHat := mortalityShapeOfMoments μLambda vLambda
    alphaHat = 15 / 17 ∧ betaHat = 45 / 34 ∧ isRegimeIII μLambda vLambda ∧
      StrictAntiOn (ProbabilityTheory.expGammaPDFReal alphaHat betaHat) (Set.Ioo 0 1) ∧
      Tendsto (ProbabilityTheory.expGammaPDFReal alphaHat betaHat) (𝓝[>] 0) atTop ∧
      Tendsto (ProbabilityTheory.expGammaPDFReal alphaHat betaHat) (𝓝[<] 1) (𝓝 0) := by
  intro μLambda vLambda alphaHat betaHat
  have hα : alphaHat = 15 / 17 := by norm_num [alphaHat, μLambda, vLambda, mortalityRateOfMoments]
  have hβ : betaHat = 45 / 34 := by norm_num [betaHat, μLambda, vLambda, mortalityShapeOfMoments]
  have hreg : isRegimeIII μLambda vLambda := by norm_num [isRegimeIII, μLambda, vLambda]
  obtain ⟨hanti, h0, h1⟩ := regimeIII_density_shape hreg
  exact ⟨hα, hβ, hreg, hanti, h0, h1⟩

/-- Concrete numerical witness in Regime (iv) (`(μLambda, vLambda) = (6/5, 4/5)`): gives
`(alphaHat, betaHat) = (3/2, 9/5)`, unimodal density vanishing at `0⁺` and `1⁻`, and unique strict
global maximum on `(0, 1)` at `Real.exp (-8 / 5)`. -/
theorem fig3_witness_regimeIV :
    let μLambda : ℝ := 6 / 5
    let vLambda : ℝ := 4 / 5
    let alphaHat := mortalityRateOfMoments μLambda vLambda
    let betaHat := mortalityShapeOfMoments μLambda vLambda
    alphaHat = 3 / 2 ∧ betaHat = 9 / 5 ∧ isRegimeIV μLambda vLambda ∧
      Tendsto (ProbabilityTheory.expGammaPDFReal alphaHat betaHat) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (ProbabilityTheory.expGammaPDFReal alphaHat betaHat) (𝓝[<] 1) (𝓝 0) ∧
      ProbabilityTheory.expGammaMode alphaHat betaHat = Real.exp (-8 / 5) ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, x ≠ Real.exp (-8 / 5) →
        ProbabilityTheory.expGammaPDFReal alphaHat betaHat x <
          ProbabilityTheory.expGammaPDFReal alphaHat betaHat (Real.exp (-8 / 5)) := by
  intro μLambda vLambda alphaHat betaHat
  have hα : alphaHat = 3 / 2 := by norm_num [alphaHat, μLambda, vLambda, mortalityRateOfMoments]
  have hβ : betaHat = 9 / 5 := by norm_num [betaHat, μLambda, vLambda, mortalityShapeOfMoments]
  have hreg : isRegimeIV μLambda vLambda := by norm_num [isRegimeIV, μLambda, vLambda]
  obtain ⟨h0, h1, _, hmax⟩ := regimeIV_density_shape hreg
  have hmode : ProbabilityTheory.expGammaMode alphaHat betaHat = Real.exp (-8 / 5) := by
    rw [ProbabilityTheory.expGammaMode_def, hα, hβ]
    norm_num
  refine ⟨hα, hβ, hreg, h0, h1, hmode, fun x hx hne ↦ ?_⟩
  rw [← hmode] at hne ⊢
  exact hmax x hx hne

/-! ### 6. Beta approximation as `x → 1⁻` -/

/-- Logarithmic asymptotic `-Real.log x / (1 - x) → 1` on the punctured neighborhood `𝓝[≠] 1`. -/
theorem tendsto_neg_log_div_one_sub_nhdsNE_one :
    Tendsto (fun x : ℝ ↦ -Real.log x / (1 - x)) (𝓝[≠] 1) (𝓝 1) := by
  have hderiv : Tendsto (slope Real.log 1) (𝓝[≠] 1) (𝓝 (1 : ℝ)⁻¹) :=
    hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_log one_ne_zero)
  rw [inv_one] at hderiv
  refine hderiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 1)
  have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have hne1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  rw [slope_def_field, Real.log_one, sub_zero]
  field_simp
  ring

/-- Left-hand logarithmic asymptotic `-Real.log x / (1 - x) → 1` as `x → 1⁻`. -/
theorem tendsto_neg_log_div_one_sub_nhdsLT_one :
    Tendsto (fun x : ℝ ↦ -Real.log x / (1 - x)) (𝓝[<] 1) (𝓝 1) :=
  tendsto_neg_log_div_one_sub_nhdsNE_one.mono_left (nhdsLT_le_nhdsNE 1)

/-- Boundary ratio limit comparing `expGammaPDFReal alphaHat betaHat` and
`ProbabilityTheory.betaPDFReal alphaHat betaHat` as `x → 1⁻` in the mortality moment
parameterization `(μLambda, vLambda)`. -/
theorem tendsto_expGammaPDFReal_div_betaPDFReal_one_of_moments {μLambda vLambda : ℝ}
    (hμ : 0 < μLambda) (hv : 0 < vLambda) :
    let alphaHat := mortalityRateOfMoments μLambda vLambda
    let betaHat := mortalityShapeOfMoments μLambda vLambda
    Tendsto (fun x ↦ ProbabilityTheory.expGammaPDFReal alphaHat betaHat x /
        ProbabilityTheory.betaPDFReal alphaHat betaHat x)
      (𝓝[<] 1)
      (𝓝 (alphaHat ^ betaHat * Real.Gamma alphaHat / Real.Gamma (alphaHat + betaHat))) :=
  ProbabilityTheory.tendsto_expGammaPDFReal_div_betaPDFReal_one
    (mortalityRateOfMoments_pos hμ hv) (mortalityShapeOfMoments_pos hμ hv)

/-- Exact identity between `expGammaPDFReal` and `betaPDFReal` when `μLambda ^ 2 = vLambda`
(so `betaHat = 1`). -/
theorem expGammaPDFReal_eq_betaPDFReal_of_sq_eq_var {μLambda vLambda : ℝ} (hμ : 0 < μLambda)
    (hv : 0 < vLambda) (hsq : μLambda ^ 2 = vLambda) (x : ℝ) :
    ProbabilityTheory.expGammaPDFReal (mortalityRateOfMoments μLambda vLambda)
        (mortalityShapeOfMoments μLambda vLambda) x =
      ProbabilityTheory.betaPDFReal (mortalityRateOfMoments μLambda vLambda)
        (mortalityShapeOfMoments μLambda vLambda) x := by
  have hβ : mortalityShapeOfMoments μLambda vLambda = 1 := by
    rw [mortalityShapeOfMoments_def, hsq, div_self hv.ne']
  rw [hβ]
  exact ProbabilityTheory.expGammaPDFReal_one_right (mortalityRateOfMoments_pos hμ hv) x

/-- Exact unit ratio limit `1` as `x → 1⁻` when `μLambda ^ 2 = vLambda` (`betaHat = 1`). -/
theorem tendsto_expGammaPDFReal_div_betaPDFReal_one_of_sq_eq_var {μLambda vLambda : ℝ}
    (hμ : 0 < μLambda) (hv : 0 < vLambda) (hsq : μLambda ^ 2 = vLambda) :
    Tendsto (fun x ↦ ProbabilityTheory.expGammaPDFReal (mortalityRateOfMoments μLambda vLambda)
        (mortalityShapeOfMoments μLambda vLambda) x /
      ProbabilityTheory.betaPDFReal (mortalityRateOfMoments μLambda vLambda)
        (mortalityShapeOfMoments μLambda vLambda) x)
      (𝓝[<] 1) (𝓝 1) := by
  have hβ : mortalityShapeOfMoments μLambda vLambda = 1 := by
    rw [mortalityShapeOfMoments_def, hsq, div_self hv.ne']
  rw [hβ]
  exact ProbabilityTheory.tendsto_expGammaPDFReal_div_betaPDFReal_one_of_beta_eq_one
    (mortalityRateOfMoments_pos hμ hv)

end Papers.arxiv_2404_00822
