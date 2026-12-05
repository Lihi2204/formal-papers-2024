module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Adibi, Sanjeev Kulkarni, H. Vincent
   Poor, Taposh Banerjee, Vahid Tarokh, "Asymptotically Optimal Change Detection for
   Unnormalized Pre- and Post-Change Distributions", arXiv:2410.14615 (v1),
   https://arxiv.org/abs/2410.14615. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14615.Defs
public import Mathlib.Probability.Moments.Tilted
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Tilted
import PaperLib.Probability.Moments.Cumulant

/-!
# Thermodynamic Integration Identities and Estimator Variance Bounds

This module formalizes the thermodynamic integration (TI) identities, importance-sampling
representations, estimator variance analysis, and errata counterexamples from Section 5.4 and
Appendices F–I of Adibi et al., *Asymptotically Optimal Change Detection for Unnormalized Pre- and
Post-Change Distributions* (`arXiv:2410.14615v1`).

## Main results

- Exponential-tilting bridge relating `tiPartitionFn`, `tiMeasure`, and `log ∘ tiPartitionFn` to
  Mathlib's `ProbabilityTheory.mgf`, `ProbabilityTheory.cgf`, and `Measure.tilted`.
- First-derivative identity (`deriv_log_tiPartitionFn_eq_expectation`), fundamental-theorem log
  partition ratio integral (`log_partition_ratio_eq_intervalIntegral`), Fubini integration for the
  joint sampling law `tiJointMeasure`, and unbiasedness (`tiJointMeasure_expectation_eq_log_ratio`).
- Importance-sampling identities (`integral_weight_rpow_eq_ratio`,
  `integral_weight_rpow_mul_potentialDeriv`, `tiExpectation_eq_importanceSampling_ratio`).
- Second-derivative variance identity and monotonicity
  (`iteratedDeriv_two_log_tiPartitionFn_eq_variance`, `monotoneOn_deriv_log_tiPartitionFn`).
- Endpoint derivatives in terms of KL divergences (`deriv_log_tiPartitionFn_one`,
  `deriv_log_tiPartitionFn_zero`) together with a concrete counterexample
  (`lemma5_literal_counterexample`) to the sign error in the paper's `β = 0` endpoint formula.
- Exact total-variance identity (`variance_tiPotentialDeriv_eq`) together with a concrete
  counterexample (`lemma6_literal_counterexample`) showing that the spurious `+ 2 log (Z₁ / Z₀)`
  term in the paper's variance lemma fails whenever `Z₁ < Z₀`.
- Uniform bound on the squared derivative expectation (`integral_sq_deriv_log_tiPartitionFn_le`),
  the main variance upper bound (`variance_tiPotentialDeriv_le`), and a non-degenerate witness
  (`exists_nontrivial_ti_model`).

All results are proved under standard Lean axioms.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory InformationTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory ContDiff

namespace Papers.arxiv_2410_14615

section ThermodynamicIntegration

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} {p₀Tilde p₁Tilde : 𝒳 → ℝ}

/-! ### Private auxiliary helpers -/

private lemma aemeasurable_tiPotentialDeriv
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ) :
    AEMeasurable (tiPotentialDeriv p₀Tilde p₁Tilde) μ := by
  have hfun : tiPotentialDeriv p₀Tilde p₁Tilde = fun x ↦ Real.log (p₁Tilde x / p₀Tilde x) := by
    ext x; exact tiPotentialDeriv_apply p₀Tilde p₁Tilde x
  rw [hfun]
  exact (hp₁_int.aemeasurable.div hp₀_int.aemeasurable).log

private lemma aemeasurable_normalizedDensity_ofReal
    (hp₀_int : Integrable p₀Tilde μ) :
    AEMeasurable (fun x ↦ ENNReal.ofReal (normalizedDensity μ p₀Tilde x)) μ := by
  simp_rw [normalizedDensity_apply]
  exact (hp₀_int.aemeasurable.div_const _).ennreal_ofReal

private lemma ae_nonneg_normalizedDensity
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hZ₀ : 0 < partitionFn μ p₀Tilde) :
    ∀ᵐ x ∂μ, 0 ≤ normalizedDensity μ p₀Tilde x :=
  hp₀_pos.mono fun x hx ↦ by
    rw [normalizedDensity_apply]
    exact (div_pos hx hZ₀).le

private lemma integral_unitIntervalUniform_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ β, f β ∂unitIntervalUniform = ∫ β in (0 : ℝ)..1, f β := by
  rw [unitIntervalUniform_def, MeasureTheory.integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]

private lemma ae_mem_Icc_unitIntervalUniform :
    ∀ᵐ β ∂unitIntervalUniform, β ∈ Set.Icc (0 : ℝ) 1 := by
  rw [unitIntervalUniform_def]
  exact ae_restrict_mem measurableSet_Icc

private lemma ae_fst_mem_Icc_prod {ν : Measure 𝒳} :
    ∀ᵐ p : ℝ × 𝒳 ∂(unitIntervalUniform.prod ν), p.1 ∈ Set.Icc (0 : ℝ) 1 := by
  have : IsProbabilityMeasure unitIntervalUniform := isProbabilityMeasure_unitIntervalUniform
  exact (Measure.quasiMeasurePreserving_fst (μ := unitIntervalUniform) (ν := ν)).ae
    ae_mem_Icc_unitIntervalUniform

private lemma abs_mul_exp_le {ε β u : ℝ} (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    |u| * Real.exp (β * u) ≤ (1 / ε) * (Real.exp ((1 + ε) * u) + Real.exp (-ε * u)) := by
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu]
    have hlin : ε * u ≤ Real.exp (ε * u) := by linarith [Real.add_one_le_exp (ε * u)]
    have hmul : u * Real.exp (β * u) ≤ (1 / ε) * Real.exp ((1 + ε) * u) := by
      have h1 : Real.exp (β * u) ≤ Real.exp u := Real.exp_le_exp.mpr (by nlinarith)
      have h2 : u * Real.exp (β * u) ≤ u * Real.exp u := mul_le_mul_of_nonneg_left h1 hu
      have h3 : u * Real.exp u = (1 / ε) * ((ε * u) * Real.exp u) := by field_simp [hε.ne']
      have h4 : (ε * u) * Real.exp u ≤ Real.exp (ε * u) * Real.exp u :=
        mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
      have h5 : Real.exp (ε * u) * Real.exp u = Real.exp ((1 + ε) * u) := by
        rw [← Real.exp_add]; congr 1; ring
      calc u * Real.exp (β * u) ≤ u * Real.exp u := h2
        _ = (1 / ε) * ((ε * u) * Real.exp u) := h3
        _ ≤ (1 / ε) * (Real.exp (ε * u) * Real.exp u) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = (1 / ε) * Real.exp ((1 + ε) * u) := by rw [h5]
    exact hmul.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.exp_pos _).le) (by positivity))
  · push Not at hu
    rw [abs_of_neg hu]
    have hlin : ε * (-u) ≤ Real.exp (-ε * u) := by
      have := Real.add_one_le_exp (-ε * u)
      linarith
    have hexp : Real.exp (β * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hmul : -u * Real.exp (β * u) ≤ (1 / ε) * Real.exp (-ε * u) := by
      have h1 : -u * Real.exp (β * u) ≤ -u * 1 :=
        mul_le_mul_of_nonneg_left hexp (by linarith)
      have h2 : -u * 1 = (1 / ε) * (ε * (-u)) := by field_simp [hε.ne']
      calc -u * Real.exp (β * u) ≤ -u * 1 := h1
        _ = (1 / ε) * (ε * (-u)) := h2
        _ ≤ (1 / ε) * Real.exp (-ε * u) := mul_le_mul_of_nonneg_left hlin (by positivity)
    exact hmul.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Real.exp_pos _).le) (by positivity))

private lemma sq_mul_exp_le {ε β u : ℝ} (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    u ^ 2 * Real.exp (β * u) ≤ (4 / ε ^ 2) * (Real.exp ((1 + ε) * u) + Real.exp (-ε * u)) := by
  have hsq : u ^ 2 ≤ (4 / ε ^ 2) * Real.exp (ε * |u|) := by
    have ht0 : 0 ≤ (ε / 2) * |u| := by positivity
    have hlin : (ε / 2) * |u| ≤ Real.exp ((ε / 2) * |u|) := by
      linarith [Real.add_one_le_exp ((ε / 2) * |u|)]
    have hsq1 : ((ε / 2) * |u|) ^ 2 ≤ (Real.exp ((ε / 2) * |u|)) ^ 2 := by nlinarith
    have hexp2 : (Real.exp ((ε / 2) * |u|)) ^ 2 = Real.exp (ε * |u|) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hkey : (ε ^ 2 / 4) * u ^ 2 ≤ Real.exp (ε * |u|) := by
      calc (ε ^ 2 / 4) * u ^ 2 = ((ε / 2) * |u|) ^ 2 := by
            rw [mul_pow, sq_abs]; ring
        _ ≤ (Real.exp ((ε / 2) * |u|)) ^ 2 := hsq1
        _ = Real.exp (ε * |u|) := hexp2
    calc u ^ 2 = (4 / ε ^ 2) * ((ε ^ 2 / 4) * u ^ 2) := by field_simp [hε.ne']
      _ ≤ (4 / ε ^ 2) * Real.exp (ε * |u|) := mul_le_mul_of_nonneg_left hkey (by positivity)
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu] at hsq
    have hexp : Real.exp (β * u) ≤ Real.exp u := Real.exp_le_exp.mpr (by nlinarith)
    have h1 : u ^ 2 * Real.exp (β * u) ≤ (4 / ε ^ 2) * Real.exp ((1 + ε) * u) := by
      calc u ^ 2 * Real.exp (β * u) ≤ ((4 / ε ^ 2) * Real.exp (ε * u)) * Real.exp u :=
            mul_le_mul hsq hexp (Real.exp_pos _).le (by positivity)
        _ = (4 / ε ^ 2) * (Real.exp (ε * u) * Real.exp u) := by ring
        _ = (4 / ε ^ 2) * Real.exp ((1 + ε) * u) := by
            rw [← Real.exp_add]; congr 2; ring
    exact h1.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.exp_pos _).le) (by positivity))
  · push Not at hu
    rw [abs_of_neg hu] at hsq
    have hexp : Real.exp (β * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h1 : u ^ 2 * Real.exp (β * u) ≤ (4 / ε ^ 2) * Real.exp (-ε * u) := by
      calc u ^ 2 * Real.exp (β * u) ≤ ((4 / ε ^ 2) * Real.exp (ε * -u)) * 1 :=
            mul_le_mul hsq hexp (Real.exp_pos _).le (by positivity)
        _ = (4 / ε ^ 2) * Real.exp (-ε * u) := by ring_nf
    exact h1.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Real.exp_pos _).le) (by positivity))

/-! ### Exponential-tilting bridge and Section 5.4.2 identities -/

/-- The geometric-path partition function factors as `Z_β = Z₀ * MGF_{P₀}(U'; β)`. -/
theorem tiPartitionFn_eq_mul_mgf
    (hp₀_int : Integrable p₀Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (β : ℝ) :
    tiPartitionFn μ p₀Tilde p₁Tilde β =
      partitionFn μ p₀Tilde *
        mgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) β := by
  rw [tiPartitionFn_def, mgf,
    integral_normalizedMeasure (aemeasurable_normalizedDensity_ofReal hp₀_int)
      (ae_nonneg_normalizedDensity hp₀_pos hZ₀)]
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hp₀_pos, hp₁_pos] with x h0 h1
  rw [← tiUnnormalizedDensity_apply, tiUnnormalizedDensity_eq_mul_exp h0 h1 β,
    normalizedDensity_apply]
  field_simp [hZ₀.ne']

/-- For `β ∈ integrableExpSet U' P₀`, `log Z_β = log Z₀ + cgf_{P₀}(U'; β)`. -/
theorem log_tiPartitionFn_eq_add_cgf
    (hp₀_int : Integrable p₀Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) {β : ℝ}
    (hβ : β ∈ integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde)) :
    Real.log (tiPartitionFn μ p₀Tilde p₁Tilde β) =
      Real.log (partitionFn μ p₀Tilde) +
        cgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) β := by
  have : IsProbabilityMeasure (normalizedMeasure μ p₀Tilde) :=
    isProbabilityMeasure_normalizedMeasure hp₀_int (hp₀_pos.mono fun _ h ↦ h.le) hZ₀
  have hmgf_pos :
      0 < mgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) β :=
    mgf_pos hβ
  rw [tiPartitionFn_eq_mul_mgf hp₀_int hp₀_pos hp₁_pos hZ₀ β,
    Real.log_mul hZ₀.ne' hmgf_pos.ne', cgf]

/-- For `β ∈ integrableExpSet U' P₀`, the geometric-path distribution `P_β` coincides with the
exponentially tilted measure `(normalizedMeasure μ p₀Tilde).tilted (β * U' ·)`. -/
theorem tiMeasure_eq_tilted
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) {β : ℝ}
    (hβ : β ∈ integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde)) :
    tiMeasure μ p₀Tilde p₁Tilde β =
      (normalizedMeasure μ p₀Tilde).tilted
        (fun x ↦ β * tiPotentialDeriv p₀Tilde p₁Tilde x) := by
  have : IsProbabilityMeasure (normalizedMeasure μ p₀Tilde) :=
    isProbabilityMeasure_normalizedMeasure hp₀_int (hp₀_pos.mono fun _ h ↦ h.le) hZ₀
  have hmgf_pos :
      0 < mgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) β :=
    mgf_pos hβ
  have hZβ : tiPartitionFn μ p₀Tilde p₁Tilde β =
      partitionFn μ p₀Tilde *
        mgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) β :=
    tiPartitionFn_eq_mul_mgf hp₀_int hp₀_pos hp₁_pos hZ₀ β
  have hU'_aem : AEMeasurable (tiPotentialDeriv p₀Tilde p₁Tilde) μ :=
    aemeasurable_tiPotentialDeriv hp₀_int hp₁_int
  have hg_aem : AEMeasurable
      (fun x ↦ ENNReal.ofReal
        (Real.exp (β * tiPotentialDeriv p₀Tilde p₁Tilde x) /
          mgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) β)) μ :=
    (((hU'_aem.const_mul β).exp).div_const _).ennreal_ofReal
  ext s hs
  set M := mgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) β
  rw [tiMeasure_def, normalizedMeasure_def, withDensity_apply _ hs, tilted_mul_apply_mgf' hs]
  change ∫⁻ x in s, ENNReal.ofReal (normalizedDensity μ (tiUnnormalizedDensity p₀Tilde p₁Tilde β) x)
      ∂μ =
    ∫⁻ x in s, ENNReal.ofReal (Real.exp (β * tiPotentialDeriv p₀Tilde p₁Tilde x) / M)
      ∂(normalizedMeasure μ p₀Tilde)
  rw [normalizedMeasure_def,
    setLIntegral_withDensity_eq_lintegral_mul₀
      (aemeasurable_normalizedDensity_ofReal hp₀_int) hg_aem hs]
  refine setLIntegral_congr_fun_ae hs ?_
  filter_upwards [hp₀_pos, hp₁_pos] with x h0 h1 _
  simp only [Pi.mul_apply]
  have hpos1 : 0 ≤ normalizedDensity μ p₀Tilde x := by
    rw [normalizedDensity_apply]; exact (div_pos h0 hZ₀).le
  rw [← ENNReal.ofReal_mul hpos1]
  congr 1
  simp only [normalizedDensity_apply]
  have hZβ_part : partitionFn μ (tiUnnormalizedDensity p₀Tilde p₁Tilde β) =
      partitionFn μ p₀Tilde * M := by
    rw [partitionFn_def]
    simp_rw [tiUnnormalizedDensity_apply]
    rw [← tiPartitionFn_def, hZβ]
  rw [tiUnnormalizedDensity_eq_mul_exp h0 h1 β, hZβ_part]
  ring

/-- Endpoint identity `tiPartitionFn ... 0 = partitionFn μ p₀Tilde`. -/
theorem tiPartitionFn_zero
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x) :
    tiPartitionFn μ p₀Tilde p₁Tilde 0 = partitionFn μ p₀Tilde := by
  rw [tiPartitionFn_def, partitionFn_def]
  refine integral_congr_ae ?_
  filter_upwards [hp₀_pos, hp₁_pos] with x h0 h1
  simpa only [tiUnnormalizedDensity_apply] using tiUnnormalizedDensity_zero h0 h1

/-- Endpoint identity `tiPartitionFn ... 1 = partitionFn μ p₁Tilde`. -/
theorem tiPartitionFn_one
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x) :
    tiPartitionFn μ p₀Tilde p₁Tilde 1 = partitionFn μ p₁Tilde := by
  rw [tiPartitionFn_def, partitionFn_def]
  refine integral_congr_ae ?_
  filter_upwards [hp₀_pos, hp₁_pos] with x h0 h1
  simpa only [tiUnnormalizedDensity_apply] using tiUnnormalizedDensity_one h0 h1

/-- Endpoint measure identity `tiMeasure ... 0 = normalizedMeasure μ p₀Tilde`. -/
theorem tiMeasure_zero
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x) :
    tiMeasure μ p₀Tilde p₁Tilde 0 = normalizedMeasure μ p₀Tilde := by
  have hZ : partitionFn μ (tiUnnormalizedDensity p₀Tilde p₁Tilde 0) = partitionFn μ p₀Tilde := by
    rw [partitionFn_def, partitionFn_def]
    refine integral_congr_ae ?_
    filter_upwards [hp₀_pos, hp₁_pos] with x h0 h1
    exact tiUnnormalizedDensity_zero h0 h1
  ext s hs
  rw [tiMeasure_def, normalizedMeasure_def, normalizedMeasure_def,
    withDensity_apply _ hs, withDensity_apply _ hs]
  refine setLIntegral_congr_fun_ae hs ?_
  filter_upwards [hp₀_pos, hp₁_pos] with x h0 h1 _
  simp only [normalizedDensity_apply, tiUnnormalizedDensity_zero h0 h1, hZ]

/-- Endpoint measure identity `tiMeasure ... 1 = normalizedMeasure μ p₁Tilde`. -/
theorem tiMeasure_one
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x) :
    tiMeasure μ p₀Tilde p₁Tilde 1 = normalizedMeasure μ p₁Tilde := by
  have hZ : partitionFn μ (tiUnnormalizedDensity p₀Tilde p₁Tilde 1) = partitionFn μ p₁Tilde := by
    rw [partitionFn_def, partitionFn_def]
    refine integral_congr_ae ?_
    filter_upwards [hp₀_pos, hp₁_pos] with x h0 h1
    exact tiUnnormalizedDensity_one h0 h1
  ext s hs
  rw [tiMeasure_def, normalizedMeasure_def, normalizedMeasure_def,
    withDensity_apply _ hs, withDensity_apply _ hs]
  refine setLIntegral_congr_fun_ae hs ?_
  filter_upwards [hp₀_pos, hp₁_pos] with x h0 h1 _
  simp only [normalizedDensity_apply, tiUnnormalizedDensity_one h0 h1, hZ]

private lemma eventuallyEq_log_tiPartitionFn
    (hp₀_int : Integrable p₀Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) {β : ℝ}
    (hβ : β ∈ interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
      (normalizedMeasure μ p₀Tilde))) :
    (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b)) =ᶠ[𝓝 β]
      fun b ↦ Real.log (partitionFn μ p₀Tilde) +
        cgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) b := by
  filter_upwards [isOpen_interior.mem_nhds hβ] with b hb
  exact log_tiPartitionFn_eq_add_cgf hp₀_int hp₀_pos hp₁_pos hZ₀ (interior_subset hb)

/-- Fundamental thermodynamic integration first-derivative identity:
`∂ (log Z_β) / ∂β = E_{X ~ P_β}[U'(X)]`. -/
theorem deriv_log_tiPartitionFn_eq_expectation
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) {β : ℝ}
    (hβ : β ∈ interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
      (normalizedMeasure μ p₀Tilde))) :
    deriv (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b)) β =
      ∫ x, tiPotentialDeriv p₀Tilde p₁Tilde x ∂(tiMeasure μ p₀Tilde p₁Tilde β) := by
  have heq := eventuallyEq_log_tiPartitionFn hp₀_int hp₀_pos hp₁_pos hZ₀ hβ
  rw [heq.deriv_eq, deriv_const_add',
    tiMeasure_eq_tilted hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ (interior_subset hβ),
    integral_tilted_mul_self hβ]

private lemma contDiffOn_deriv_cgf_interior
    (hp₀_int : Integrable p₀Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hZ₀ : 0 < partitionFn μ p₀Tilde) :
    ContDiffOn ℝ 1
      (deriv (cgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde)))
      (interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
        (normalizedMeasure μ p₀Tilde))) := by
  have : IsProbabilityMeasure (normalizedMeasure μ p₀Tilde) :=
    isProbabilityMeasure_normalizedMeasure hp₀_int (hp₀_pos.mono fun _ h ↦ h.le) hZ₀
  have hcd : ContDiffOn ℝ 2
      (cgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde))
      (interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
        (normalizedMeasure μ p₀Tilde))) :=
    contDiffOn_cgf_interior
  exact hcd.deriv_of_isOpen isOpen_interior (by norm_num)

/-- Integral representation of the log partition-function ratio along `[0, 1]`:
`log Z₁ - log Z₀ = ∫_0^1 E_{X ~ P_β}[U'(X)] dβ`. -/
theorem log_partition_ratio_eq_intervalIntegral
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde)
    (hreg : Set.Icc (0 : ℝ) 1 ⊆
      interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
        (normalizedMeasure μ p₀Tilde))) :
    Real.log (partitionFn μ p₁Tilde) - Real.log (partitionFn μ p₀Tilde) =
      ∫ β in (0 : ℝ)..1,
        ∫ x, tiPotentialDeriv p₀Tilde p₁Tilde x ∂(tiMeasure μ p₀Tilde p₁Tilde β) := by
  have : IsProbabilityMeasure (normalizedMeasure μ p₀Tilde) :=
    isProbabilityMeasure_normalizedMeasure hp₀_int (hp₀_pos.mono fun _ h ↦ h.le) hZ₀
  have hderiv : ∀ β ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b))
        (∫ x, tiPotentialDeriv p₀Tilde p₁Tilde x ∂(tiMeasure μ p₀Tilde p₁Tilde β)) β := by
    intro β hβ
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hβ
    have hβ' := hreg hβ
    have hcd1 : ContDiffAt ℝ 1
        (cgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde)) β :=
      contDiffAt_cgf_of_mem_interior hβ'
    have hdiff : DifferentiableAt ℝ
        (cgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde)) β :=
      hcd1.differentiableAt (by simp)
    have h1 : HasDerivAt
        (fun b ↦ Real.log (partitionFn μ p₀Tilde) +
          cgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) b)
        (deriv (cgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde)) β) β :=
      hdiff.hasDerivAt.const_add _
    have h2 : HasDerivAt (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b))
        (deriv (cgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde)) β) β :=
      h1.congr_of_eventuallyEq (eventuallyEq_log_tiPartitionFn hp₀_int hp₀_pos hp₁_pos hZ₀ hβ')
    rw [← integral_tilted_mul_self hβ',
      ← tiMeasure_eq_tilted hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ (interior_subset hβ')] at h2
    exact h2
  have hcont : ContinuousOn
      (fun β ↦ ∫ x, tiPotentialDeriv p₀Tilde p₁Tilde x ∂(tiMeasure μ p₀Tilde p₁Tilde β))
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hcd_deriv := contDiffOn_deriv_cgf_interior (p₁Tilde := p₁Tilde) hp₀_int hp₀_pos hZ₀
    refine (hcd_deriv.continuousOn.mono hreg).congr fun β hβ ↦ ?_
    have hβ' := hreg hβ
    rw [tiMeasure_eq_tilted hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ (interior_subset hβ'),
      integral_tilted_mul_self hβ']
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [tiPartitionFn_one hp₀_pos hp₁_pos, tiPartitionFn_zero hp₀_pos hp₁_pos] at hftc
  exact hftc.symm

/-! ### Joint sampling measure `tiJointMeasure` and unbiasedness -/

private lemma continuousOn_mgf_Icc
    (hp₀_int : Integrable p₀Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hZ₀ : 0 < partitionFn μ p₀Tilde)
    (hreg : Set.Icc (0 : ℝ) 1 ⊆
      interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
        (normalizedMeasure μ p₀Tilde))) :
    ContinuousOn
      (mgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde))
      (Set.Icc (0 : ℝ) 1) := by
  have : IsProbabilityMeasure (normalizedMeasure μ p₀Tilde) :=
    isProbabilityMeasure_normalizedMeasure hp₀_int (hp₀_pos.mono fun _ h ↦ h.le) hZ₀
  have hmgf_cd : ContDiffOn ℝ 1
      (mgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde))
      (interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
        (normalizedMeasure μ p₀Tilde))) :=
    contDiffOn_mgf_interior
  exact hmgf_cd.continuousOn.mono hreg

private lemma aemeasurable_mgf_unitIntervalUniform
    (hp₀_int : Integrable p₀Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hZ₀ : 0 < partitionFn μ p₀Tilde)
    (hreg : Set.Icc (0 : ℝ) 1 ⊆
      interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
        (normalizedMeasure μ p₀Tilde))) :
    AEMeasurable
      (mgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde))
      unitIntervalUniform := by
  rw [unitIntervalUniform_def]
  exact (continuousOn_mgf_Icc hp₀_int hp₀_pos hZ₀ hreg).aemeasurable measurableSet_Icc

private lemma aemeasurable_tiJointDensity
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hZ₀ : 0 < partitionFn μ p₀Tilde)
    (hreg : Set.Icc (0 : ℝ) 1 ⊆
      interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
        (normalizedMeasure μ p₀Tilde))) :
    AEMeasurable
      (fun p : ℝ × 𝒳 ↦ ENNReal.ofReal
        (Real.exp (p.1 * tiPotentialDeriv p₀Tilde p₁Tilde p.2) /
          mgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) p.1))
      (unitIntervalUniform.prod (normalizedMeasure μ p₀Tilde)) := by
  have hU'_aem : AEMeasurable (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) :=
    (aemeasurable_tiPotentialDeriv hp₀_int hp₁_int).mono_ac
      (normalizedMeasure_absolutelyContinuous μ p₀Tilde)
  have hmgf_aem := aemeasurable_mgf_unitIntervalUniform hp₀_int hp₀_pos hZ₀ hreg
  have hnum : AEMeasurable
      (fun p : ℝ × 𝒳 ↦ Real.exp (p.1 * tiPotentialDeriv p₀Tilde p₁Tilde p.2))
      (unitIntervalUniform.prod (normalizedMeasure μ p₀Tilde)) :=
    ((measurable_fst.aemeasurable).mul hU'_aem.comp_snd).exp
  exact (hnum.div hmgf_aem.comp_fst).ennreal_ofReal

/-- The joint sampling measure `tiJointMeasure` (with `β ~ U([0, 1])` and `X | β ~ P_β`) is a
probability measure on `ℝ × 𝒳`. -/
theorem isProbabilityMeasure_tiJointMeasure
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hZ₀ : 0 < partitionFn μ p₀Tilde)
    (hreg : Set.Icc (0 : ℝ) 1 ⊆
      interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
        (normalizedMeasure μ p₀Tilde))) :
    IsProbabilityMeasure (tiJointMeasure μ p₀Tilde p₁Tilde) := by
  have : IsProbabilityMeasure (normalizedMeasure μ p₀Tilde) :=
    isProbabilityMeasure_normalizedMeasure hp₀_int (hp₀_pos.mono fun _ h ↦ h.le) hZ₀
  have : IsProbabilityMeasure unitIntervalUniform := isProbabilityMeasure_unitIntervalUniform
  refine ⟨?_⟩
  rw [tiJointMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_prod _ (aemeasurable_tiJointDensity hp₀_int hp₁_int hp₀_pos hZ₀ hreg)]
  have hslice : ∀ᵐ β ∂unitIntervalUniform,
      ∫⁻ x, ENNReal.ofReal
        (Real.exp (β * tiPotentialDeriv p₀Tilde p₁Tilde x) /
          mgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) β)
        ∂(normalizedMeasure μ p₀Tilde) = 1 := by
    filter_upwards [ae_mem_Icc_unitIntervalUniform] with β hβ
    have hmem : β ∈ integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
        (normalizedMeasure μ p₀Tilde) := interior_subset (hreg hβ)
    have hmgf_pos : 0 < mgf (tiPotentialDeriv p₀Tilde p₁Tilde)
        (normalizedMeasure μ p₀Tilde) β := mgf_pos hmem
    have hint : Integrable
        (fun x ↦ Real.exp (β * tiPotentialDeriv p₀Tilde p₁Tilde x) /
          mgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) β)
        (normalizedMeasure μ p₀Tilde) := hmem.div_const _
    have hnn : ∀ᵐ x ∂(normalizedMeasure μ p₀Tilde),
        0 ≤ Real.exp (β * tiPotentialDeriv p₀Tilde p₁Tilde x) /
          mgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) β :=
      Eventually.of_forall fun _ ↦ div_nonneg (Real.exp_pos _).le hmgf_pos.le
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_div]
    change ENNReal.ofReal (mgf (tiPotentialDeriv p₀Tilde p₁Tilde)
      (normalizedMeasure μ p₀Tilde) β /
      mgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) β) = 1
    rw [div_self hmgf_pos.ne', ENNReal.ofReal_one]
  rw [lintegral_congr_ae hslice, lintegral_const, one_mul, measure_univ]

/-- Fubini disintegration of integrals against `tiJointMeasure` into an outer `Uniform([0, 1])`
expectation and an inner expectation under `tiMeasure μ p₀Tilde p₁Tilde β`. -/
theorem integral_tiJointMeasure
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde)
    (hreg : Set.Icc (0 : ℝ) 1 ⊆
      interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
        (normalizedMeasure μ p₀Tilde)))
    {f : 𝒳 → ℝ}
    (hf : Integrable
      (fun p : ℝ × 𝒳 ↦
        (Real.exp (p.1 * tiPotentialDeriv p₀Tilde p₁Tilde p.2) /
          mgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) p.1) * f p.2)
      (unitIntervalUniform.prod (normalizedMeasure μ p₀Tilde))) :
    ∫ p, f p.2 ∂(tiJointMeasure μ p₀Tilde p₁Tilde) =
      ∫ β, ∫ x, f x ∂(tiMeasure μ p₀Tilde p₁Tilde β) ∂unitIntervalUniform := by
  have : IsProbabilityMeasure (normalizedMeasure μ p₀Tilde) :=
    isProbabilityMeasure_normalizedMeasure hp₀_int (hp₀_pos.mono fun _ h ↦ h.le) hZ₀
  have : IsProbabilityMeasure unitIntervalUniform := isProbabilityMeasure_unitIntervalUniform
  have hdens := aemeasurable_tiJointDensity hp₀_int hp₁_int hp₀_pos hZ₀ hreg
  rw [tiJointMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀ hdens
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun p : ℝ × 𝒳 ↦
      (ENNReal.ofReal
        (Real.exp (p.1 * tiPotentialDeriv p₀Tilde p₁Tilde p.2) /
          mgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) p.1)).toReal •
        f p.2) =ᵐ[unitIntervalUniform.prod (normalizedMeasure μ p₀Tilde)]
      fun p : ℝ × 𝒳 ↦
        (Real.exp (p.1 * tiPotentialDeriv p₀Tilde p₁Tilde p.2) /
          mgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) p.1) * f p.2 := by
    filter_upwards [ae_fst_mem_Icc_prod] with p hp
    have hmgf_pos : 0 < mgf (tiPotentialDeriv p₀Tilde p₁Tilde)
        (normalizedMeasure μ p₀Tilde) p.1 := mgf_pos (interior_subset (hreg hp))
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hmgf_pos.le), smul_eq_mul]
  rw [integral_congr_ae hcongr, integral_prod _ hf]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_Icc_unitIntervalUniform] with β hβ
  have hmem := interior_subset (hreg hβ)
  rw [tiMeasure_eq_tilted hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hmem, integral_tilted_mul_eq_mgf]
  rfl

private lemma exists_mgf_lower_bound_and_margin
    (hp₀_int : Integrable p₀Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hZ₀ : 0 < partitionFn μ p₀Tilde)
    (hreg : Set.Icc (0 : ℝ) 1 ⊆
      interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
        (normalizedMeasure μ p₀Tilde))) :
    ∃ (c ε : ℝ), 0 < c ∧ 0 < ε ∧
      (∀ β ∈ Set.Icc (0 : ℝ) 1,
        c ≤ mgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) β) ∧
      Integrable (fun x ↦ Real.exp ((1 + ε) * tiPotentialDeriv p₀Tilde p₁Tilde x))
        (normalizedMeasure μ p₀Tilde) ∧
      Integrable (fun x ↦ Real.exp (-ε * tiPotentialDeriv p₀Tilde p₁Tilde x))
        (normalizedMeasure μ p₀Tilde) := by
  have : IsProbabilityMeasure (normalizedMeasure μ p₀Tilde) :=
    isProbabilityMeasure_normalizedMeasure hp₀_int (hp₀_pos.mono fun _ h ↦ h.le) hZ₀
  have hcont := continuousOn_mgf_Icc hp₀_int hp₀_pos hZ₀ hreg
  obtain ⟨β₀, hβ₀_mem, hβ₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hcont
  have hc_pos : 0 < mgf (tiPotentialDeriv p₀Tilde p₁Tilde)
      (normalizedMeasure μ p₀Tilde) β₀ := mgf_pos (interior_subset (hreg hβ₀_mem))
  have h0_nhds : integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
      (normalizedMeasure μ p₀Tilde) ∈ 𝓝 (0 : ℝ) :=
    mem_interior_iff_mem_nhds.mp (hreg ⟨le_rfl, by norm_num⟩)
  have h1_nhds : integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
      (normalizedMeasure μ p₀Tilde) ∈ 𝓝 (1 : ℝ) :=
    mem_interior_iff_mem_nhds.mp (hreg ⟨by norm_num, le_rfl⟩)
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := Metric.mem_nhds_iff.mp h0_nhds
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.mem_nhds_iff.mp h1_nhds
  set ε := min (ε₀ / 2) (ε₁ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hε₀_pos) (half_pos hε₁_pos)
  have h_neg : -ε ∈ integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
      (normalizedMeasure μ p₀Tilde) := by
    refine hε₀ ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hε_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀_pos)
  have h_pos : 1 + ε ∈ integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
      (normalizedMeasure μ p₀Tilde) := by
    refine hε₁ ?_
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₁_pos)
  exact ⟨mgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) β₀, ε,
    hc_pos, hε_pos, fun β hβ ↦ hβ₀_min hβ, h_pos, h_neg⟩

private lemma integrable_joint_weighted_of_bound
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hZ₀ : 0 < partitionFn μ p₀Tilde)
    (hreg : Set.Icc (0 : ℝ) 1 ⊆
      interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
        (normalizedMeasure μ p₀Tilde)))
    {g : 𝒳 → ℝ} (hg_aem : AEMeasurable g (normalizedMeasure μ p₀Tilde))
    {K : ℝ → ℝ} (hK : ∀ ε > 0, 0 ≤ K ε)
    (hbound : ∀ ε > 0, ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ x : 𝒳,
      |g x| * Real.exp (β * tiPotentialDeriv p₀Tilde p₁Tilde x) ≤
        K ε * (Real.exp ((1 + ε) * tiPotentialDeriv p₀Tilde p₁Tilde x) +
          Real.exp (-ε * tiPotentialDeriv p₀Tilde p₁Tilde x))) :
    Integrable
      (fun p : ℝ × 𝒳 ↦
        (Real.exp (p.1 * tiPotentialDeriv p₀Tilde p₁Tilde p.2) /
          mgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) p.1) * g p.2)
      (unitIntervalUniform.prod (normalizedMeasure μ p₀Tilde)) := by
  have : IsProbabilityMeasure (normalizedMeasure μ p₀Tilde) :=
    isProbabilityMeasure_normalizedMeasure hp₀_int (hp₀_pos.mono fun _ h ↦ h.le) hZ₀
  have : IsProbabilityMeasure unitIntervalUniform := isProbabilityMeasure_unitIntervalUniform
  obtain ⟨c, ε, hc_pos, hε_pos, hmgf_ge, hint_pos, hint_neg⟩ :=
    exists_mgf_lower_bound_and_margin hp₀_int hp₀_pos hZ₀ hreg
  have hU'_aem : AEMeasurable (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) :=
    (aemeasurable_tiPotentialDeriv hp₀_int hp₁_int).mono_ac
      (normalizedMeasure_absolutelyContinuous μ p₀Tilde)
  have hmgf_aem := aemeasurable_mgf_unitIntervalUniform hp₀_int hp₀_pos hZ₀ hreg
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × 𝒳 ↦
        (Real.exp (p.1 * tiPotentialDeriv p₀Tilde p₁Tilde p.2) /
          mgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) p.1) * g p.2)
      (unitIntervalUniform.prod (normalizedMeasure μ p₀Tilde)) :=
    ((((measurable_fst.aemeasurable.mul hU'_aem.comp_snd).exp).div hmgf_aem.comp_fst).mul
      hg_aem.comp_snd).aestronglyMeasurable
  have hdom : Integrable
      (fun p : ℝ × 𝒳 ↦
        (c⁻¹ * K ε) *
          (Real.exp ((1 + ε) * tiPotentialDeriv p₀Tilde p₁Tilde p.2) +
            Real.exp (-ε * tiPotentialDeriv p₀Tilde p₁Tilde p.2)))
      (unitIntervalUniform.prod (normalizedMeasure μ p₀Tilde)) := by
    have hmul := (integrable_const (1 : ℝ) (μ := unitIntervalUniform)).mul_prod
      ((hint_pos.add hint_neg).const_mul (c⁻¹ * K ε))
    simpa only [one_mul, Pi.add_apply] using hmul
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_fst_mem_Icc_prod] with p hp
  have hmgf_p : c ≤ mgf (tiPotentialDeriv p₀Tilde p₁Tilde)
      (normalizedMeasure μ p₀Tilde) p.1 := hmgf_ge p.1 hp
  have hmgf_pos : 0 < mgf (tiPotentialDeriv p₀Tilde p₁Tilde)
      (normalizedMeasure μ p₀Tilde) p.1 := lt_of_lt_of_le hc_pos hmgf_p
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hmgf_pos]
  have hinv : (mgf (tiPotentialDeriv p₀Tilde p₁Tilde)
      (normalizedMeasure μ p₀Tilde) p.1)⁻¹ ≤ c⁻¹ := inv_anti₀ hc_pos hmgf_p
  have hstep := hbound ε hε_pos p.1 hp p.2
  have hKnn : 0 ≤ K ε := hK ε hε_pos
  calc Real.exp (p.1 * tiPotentialDeriv p₀Tilde p₁Tilde p.2) /
        mgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) p.1 * |g p.2|
      = (mgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) p.1)⁻¹ *
          (|g p.2| * Real.exp (p.1 * tiPotentialDeriv p₀Tilde p₁Tilde p.2)) := by ring
    _ ≤ c⁻¹ * (K ε *
          (Real.exp ((1 + ε) * tiPotentialDeriv p₀Tilde p₁Tilde p.2) +
            Real.exp (-ε * tiPotentialDeriv p₀Tilde p₁Tilde p.2))) :=
        mul_le_mul hinv hstep (by positivity) (by positivity)
    _ = c⁻¹ * K ε *
          (Real.exp ((1 + ε) * tiPotentialDeriv p₀Tilde p₁Tilde p.2) +
            Real.exp (-ε * tiPotentialDeriv p₀Tilde p₁Tilde p.2)) := by ring

private lemma integrable_joint_weighted_potentialDeriv
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hZ₀ : 0 < partitionFn μ p₀Tilde)
    (hreg : Set.Icc (0 : ℝ) 1 ⊆
      interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
        (normalizedMeasure μ p₀Tilde))) :
    Integrable
      (fun p : ℝ × 𝒳 ↦
        (Real.exp (p.1 * tiPotentialDeriv p₀Tilde p₁Tilde p.2) /
          mgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) p.1) *
          tiPotentialDeriv p₀Tilde p₁Tilde p.2)
      (unitIntervalUniform.prod (normalizedMeasure μ p₀Tilde)) :=
  integrable_joint_weighted_of_bound hp₀_int hp₁_int hp₀_pos hZ₀ hreg
    ((aemeasurable_tiPotentialDeriv hp₀_int hp₁_int).mono_ac
      (normalizedMeasure_absolutelyContinuous μ p₀Tilde))
    (K := fun ε ↦ 1 / ε) (fun _ hε ↦ by positivity)
    fun _ hε _ hβ _ ↦ abs_mul_exp_le hε hβ.1 hβ.2

private lemma integrable_joint_weighted_potentialDeriv_sq
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hZ₀ : 0 < partitionFn μ p₀Tilde)
    (hreg : Set.Icc (0 : ℝ) 1 ⊆
      interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
        (normalizedMeasure μ p₀Tilde))) :
    Integrable
      (fun p : ℝ × 𝒳 ↦
        (Real.exp (p.1 * tiPotentialDeriv p₀Tilde p₁Tilde p.2) /
          mgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) p.1) *
          (tiPotentialDeriv p₀Tilde p₁Tilde p.2) ^ 2)
      (unitIntervalUniform.prod (normalizedMeasure μ p₀Tilde)) :=
  integrable_joint_weighted_of_bound hp₀_int hp₁_int hp₀_pos hZ₀ hreg
    (((aemeasurable_tiPotentialDeriv hp₀_int hp₁_int).mono_ac
      (normalizedMeasure_absolutelyContinuous μ p₀Tilde)).pow_const 2)
    (K := fun ε ↦ 4 / ε ^ 2) (fun _ hε ↦ by positivity)
    fun _ hε _ hβ x ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact sq_mul_exp_le hε hβ.1 hβ.2

/-- Unbiasedness of the thermodynamic integration estimator: under `(β, X) ~ tiJointMeasure`,
`E[U'(X)] = log (Z₁ / Z₀)`. -/
theorem tiJointMeasure_expectation_eq_log_ratio
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde)
    (hreg : Set.Icc (0 : ℝ) 1 ⊆
      interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
        (normalizedMeasure μ p₀Tilde))) :
    ∫ p, tiPotentialDeriv p₀Tilde p₁Tilde p.2 ∂(tiJointMeasure μ p₀Tilde p₁Tilde) =
      Real.log (partitionFn μ p₁Tilde / partitionFn μ p₀Tilde) := by
  rw [integral_tiJointMeasure hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hreg
      (integrable_joint_weighted_potentialDeriv hp₀_int hp₁_int hp₀_pos hZ₀ hreg),
    integral_unitIntervalUniform_eq_intervalIntegral,
    ← log_partition_ratio_eq_intervalIntegral hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hreg,
    Real.log_div hZ₁.ne' hZ₀.ne']

/-! ### Importance-sampling identities (Section 5.4.3) -/

/-- Importance-sampling normalizing identity: `E_{X ~ P₀}[w(X)^β] = Z_β / Z₀`. -/
theorem integral_weight_rpow_eq_ratio
    (hp₀_int : Integrable p₀Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (β : ℝ) :
    ∫ x, tiImportanceWeight p₀Tilde p₁Tilde x ^ β ∂(normalizedMeasure μ p₀Tilde) =
      tiPartitionFn μ p₀Tilde p₁Tilde β / partitionFn μ p₀Tilde := by
  rw [integral_normalizedMeasure (aemeasurable_normalizedDensity_ofReal hp₀_int)
      (ae_nonneg_normalizedDensity hp₀_pos hZ₀),
    tiPartitionFn_def, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [hp₀_pos, hp₁_pos] with x h0 h1
  rw [normalizedDensity_apply, ← tiUnnormalizedDensity_apply,
    tiUnnormalizedDensity_eq_mul_weight_rpow h0 h1 β]
  ring

/-- Importance-sampling numerator identity:
`E_{X ~ P₀}[w(X)^β * U'(X)] = (Z_β / Z₀) * E_{X ~ P_β}[U'(X)]`. -/
theorem integral_weight_rpow_mul_potentialDeriv
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) {β : ℝ}
    (hβ : β ∈ integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde)) :
    ∫ x, tiImportanceWeight p₀Tilde p₁Tilde x ^ β * tiPotentialDeriv p₀Tilde p₁Tilde x
        ∂(normalizedMeasure μ p₀Tilde) =
      (tiPartitionFn μ p₀Tilde p₁Tilde β / partitionFn μ p₀Tilde) *
        ∫ x, tiPotentialDeriv p₀Tilde p₁Tilde x ∂(tiMeasure μ p₀Tilde p₁Tilde β) := by
  have : IsProbabilityMeasure (normalizedMeasure μ p₀Tilde) :=
    isProbabilityMeasure_normalizedMeasure hp₀_int (hp₀_pos.mono fun _ h ↦ h.le) hZ₀
  have hmgf_pos : 0 < mgf (tiPotentialDeriv p₀Tilde p₁Tilde)
      (normalizedMeasure μ p₀Tilde) β := mgf_pos hβ
  have hratio : tiPartitionFn μ p₀Tilde p₁Tilde β / partitionFn μ p₀Tilde =
      mgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) β := by
    rw [tiPartitionFn_eq_mul_mgf hp₀_int hp₀_pos hp₁_pos hZ₀ β, mul_div_cancel_left₀ _ hZ₀.ne']
  rw [hratio, tiMeasure_eq_tilted hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hβ,
    integral_tilted_mul_eq_mgf, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [normalizedMeasure_absolutelyContinuous μ p₀Tilde hp₀_pos,
    normalizedMeasure_absolutelyContinuous μ p₀Tilde hp₁_pos] with x h0 h1
  rw [smul_eq_mul, tiImportanceWeight_apply, Real.rpow_def_of_pos (div_pos h1 h0),
    tiPotentialDeriv_apply, mul_comm β]
  field_simp [hmgf_pos.ne']

/-- Self-normalized importance-sampling identity for the TI integrand:
`E_{X ~ P_β}[U'(X)] = E_{X ~ P₀}[w(X)^β * U'(X) / E_{X ~ P₀}[w(X)^β]]`. -/
theorem tiExpectation_eq_importanceSampling_ratio
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) {β : ℝ}
    (hβ : β ∈ integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde)) :
    ∫ x, tiPotentialDeriv p₀Tilde p₁Tilde x ∂(tiMeasure μ p₀Tilde p₁Tilde β) =
      ∫ x, (tiImportanceWeight p₀Tilde p₁Tilde x ^ β * tiPotentialDeriv p₀Tilde p₁Tilde x) /
        (∫ y, tiImportanceWeight p₀Tilde p₁Tilde y ^ β ∂(normalizedMeasure μ p₀Tilde))
        ∂(normalizedMeasure μ p₀Tilde) := by
  have : IsProbabilityMeasure (normalizedMeasure μ p₀Tilde) :=
    isProbabilityMeasure_normalizedMeasure hp₀_int (hp₀_pos.mono fun _ h ↦ h.le) hZ₀
  have hmgf_pos : 0 < mgf (tiPotentialDeriv p₀Tilde p₁Tilde)
      (normalizedMeasure μ p₀Tilde) β := mgf_pos hβ
  have hZβ_pos : 0 < tiPartitionFn μ p₀Tilde p₁Tilde β := by
    rw [tiPartitionFn_eq_mul_mgf hp₀_int hp₀_pos hp₁_pos hZ₀ β]
    exact mul_pos hZ₀ hmgf_pos
  have hdenom_pos : 0 < tiPartitionFn μ p₀Tilde p₁Tilde β / partitionFn μ p₀Tilde :=
    div_pos hZβ_pos hZ₀
  rw [integral_div, integral_weight_rpow_eq_ratio hp₀_int hp₀_pos hp₁_pos hZ₀ β,
    integral_weight_rpow_mul_potentialDeriv hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hβ,
    mul_div_cancel_left₀ _ hdenom_pos.ne']

/-! ### Second derivative as variance and monotonicity (Lemma 4) -/

/-- The second derivative of `log Z_β` equals the variance of `U'(X)` under `P_β`. -/
theorem iteratedDeriv_two_log_tiPartitionFn_eq_variance
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) {β : ℝ}
    (hβ : β ∈ interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
      (normalizedMeasure μ p₀Tilde))) :
    iteratedDeriv 2 (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b)) β =
      variance (tiPotentialDeriv p₀Tilde p₁Tilde) (tiMeasure μ p₀Tilde p₁Tilde β) := by
  have heq := eventuallyEq_log_tiPartitionFn hp₀_int hp₀_pos hp₁_pos hZ₀ hβ
  have hiter : iteratedDeriv 2 (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b)) β =
      iteratedDeriv 2
        (fun b ↦ Real.log (partitionFn μ p₀Tilde) +
          cgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) b) β :=
    Filter.EventuallyEq.iteratedDeriv_eq 2 heq
  have hderiv_eq : deriv
      (fun b ↦ Real.log (partitionFn μ p₀Tilde) +
        cgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) b) =
      deriv (cgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde)) := by
    ext b; simp [deriv_const_add']
  have hcgf2 : iteratedDeriv 2
      (cgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde)) β =
      deriv (deriv (cgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde))) β := by
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  rw [hiter, iteratedDeriv_succ (n := 1), iteratedDeriv_one, hderiv_eq, ← hcgf2,
    tiMeasure_eq_tilted hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ (interior_subset hβ),
    variance_tilted_mul hβ]

/-- Nonnegativity of the second derivative of `log Z_β`. -/
theorem iteratedDeriv_two_log_tiPartitionFn_nonneg
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) {β : ℝ}
    (hβ : β ∈ interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
      (normalizedMeasure μ p₀Tilde))) :
    0 ≤ iteratedDeriv 2 (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b)) β := by
  rw [iteratedDeriv_two_log_tiPartitionFn_eq_variance hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hβ]
  exact variance_nonneg _ _

/-- The derivative `β ↦ ∂(log Z_β)/∂β` is monotone increasing on `[0, 1]`. -/
theorem monotoneOn_deriv_log_tiPartitionFn
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde)
    (hreg : Set.Icc (0 : ℝ) 1 ⊆
      interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
        (normalizedMeasure μ p₀Tilde))) :
    MonotoneOn (deriv (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b)))
      (Set.Icc (0 : ℝ) 1) := by
  have hcd_deriv := contDiffOn_deriv_cgf_interior (p₁Tilde := p₁Tilde) hp₀_int hp₀_pos hZ₀
  have hderiv_eq : ∀ β ∈ interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
      (normalizedMeasure μ p₀Tilde)),
      deriv (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b)) β =
        deriv (cgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde)) β := by
    intro β hβ
    rw [(eventuallyEq_log_tiPartitionFn hp₀_int hp₀_pos hp₁_pos hZ₀ hβ).deriv_eq,
      deriv_const_add']
  have hcont : ContinuousOn (deriv (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b)))
      (Set.Icc (0 : ℝ) 1) :=
    (hcd_deriv.continuousOn.mono hreg).congr fun β hβ ↦ hderiv_eq β (hreg hβ)
  have hdiff : DifferentiableOn ℝ (deriv (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b)))
      (interior (Set.Icc (0 : ℝ) 1)) := by
    intro β hβ
    have hβ' : β ∈ interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
        (normalizedMeasure μ p₀Tilde)) := hreg (interior_subset hβ)
    have hcgf_diff : DifferentiableAt ℝ
        (deriv (cgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde))) β :=
      (hcd_deriv.differentiableOn (by simp) β hβ').differentiableAt
        (isOpen_interior.mem_nhds hβ')
    have hev : deriv (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b)) =ᶠ[𝓝 β]
        deriv (cgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde)) := by
      filter_upwards [isOpen_interior.mem_nhds hβ'] with b hb
      exact hderiv_eq b hb
    exact (hcgf_diff.congr_of_eventuallyEq hev).differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont hdiff fun β hβ ↦ ?_
  have hβ' := hreg (interior_subset hβ)
  have h2 := iteratedDeriv_two_log_tiPartitionFn_nonneg hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hβ'
  rwa [iteratedDeriv_succ, iteratedDeriv_one] at h2

/-! ### Endpoint derivatives and repaired Lemma 5 -/

/-- Endpoint derivative at `β = 1`:
`∂(log Z_β)/∂β|_{β = 1} = D_KL(P₁ ‖ P₀) + log (Z₁ / Z₀)`. -/
theorem deriv_log_tiPartitionFn_one [SigmaFinite μ]
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde)
    (h1 : (1 : ℝ) ∈ interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
      (normalizedMeasure μ p₀Tilde))) :
    deriv (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b)) 1 =
      (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal +
        Real.log (partitionFn μ p₁Tilde / partitionFn μ p₀Tilde) := by
  have : IsProbabilityMeasure (normalizedMeasure μ p₀Tilde) :=
    isProbabilityMeasure_normalizedMeasure hp₀_int (hp₀_pos.mono fun _ h ↦ h.le) hZ₀
  have : IsProbabilityMeasure (normalizedMeasure μ p₁Tilde) :=
    isProbabilityMeasure_normalizedMeasure hp₁_int (hp₁_pos.mono fun _ h ↦ h.le) hZ₁
  rw [deriv_log_tiPartitionFn_eq_expectation hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ h1,
    tiMeasure_one hp₀_pos hp₁_pos,
    toReal_klDiv_normalizedMeasure hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁]
  have hint_U' : Integrable (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₁Tilde) := by
    have hmem : MemLp (tiPotentialDeriv p₀Tilde p₁Tilde) 1
        ((normalizedMeasure μ p₀Tilde).tilted
          (fun x ↦ (1 : ℝ) * tiPotentialDeriv p₀Tilde p₁Tilde x)) :=
      memLp_tilted_mul h1 1
    rw [← tiMeasure_eq_tilted hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ (interior_subset h1),
      tiMeasure_one hp₀_pos hp₁_pos] at hmem
    exact memLp_one_iff_integrable.mp hmem
  have hae : tiPotentialDeriv p₀Tilde p₁Tilde =ᵐ[normalizedMeasure μ p₁Tilde]
      fun x ↦ Real.log (normalizedDensity μ p₁Tilde x / normalizedDensity μ p₀Tilde x) +
        Real.log (partitionFn μ p₁Tilde / partitionFn μ p₀Tilde) := by
    filter_upwards [normalizedMeasure_absolutelyContinuous μ p₁Tilde hp₀_pos,
      normalizedMeasure_absolutelyContinuous μ p₁Tilde hp₁_pos] with x h0 h1x
    rw [tiPotentialDeriv_apply, ← unnormalizedLogRatio_apply]
    exact unnormalizedLogRatio_eq_normalized_add h0 h1x hZ₀ hZ₁
  have hint_llr : Integrable
      (fun x ↦ Real.log (normalizedDensity μ p₁Tilde x / normalizedDensity μ p₀Tilde x))
      (normalizedMeasure μ p₁Tilde) := by
    have hsub := (hint_U'.congr hae).sub (integrable_const
      (Real.log (partitionFn μ p₁Tilde / partitionFn μ p₀Tilde)))
    exact hsub.congr (Eventually.of_forall fun _ ↦ by simp [Pi.sub_apply])
  rw [integral_congr_ae hae, integral_add hint_llr (integrable_const _), integral_const,
    probReal_univ, one_smul]

/-- Repaired endpoint derivative at `β = 0` (correcting the missing minus sign on `D_KL(P₀ ‖ P₁)`):
`∂(log Z_β)/∂β|_{β = 0} = -D_KL(P₀ ‖ P₁) + log (Z₁ / Z₀)`. -/
theorem deriv_log_tiPartitionFn_zero [SigmaFinite μ]
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde)
    (h0 : (0 : ℝ) ∈ interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
      (normalizedMeasure μ p₀Tilde))) :
    deriv (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b)) 0 =
      -(klDiv (normalizedMeasure μ p₀Tilde) (normalizedMeasure μ p₁Tilde)).toReal +
        Real.log (partitionFn μ p₁Tilde / partitionFn μ p₀Tilde) := by
  have : IsProbabilityMeasure (normalizedMeasure μ p₀Tilde) :=
    isProbabilityMeasure_normalizedMeasure hp₀_int (hp₀_pos.mono fun _ h ↦ h.le) hZ₀
  rw [deriv_log_tiPartitionFn_eq_expectation hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ h0,
    tiMeasure_zero hp₀_pos hp₁_pos,
    toReal_klDiv_normalizedMeasure hp₁_int hp₀_int hp₁_pos hp₀_pos hZ₁ hZ₀]
  have hint_U' : Integrable (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) := by
    have hmem : MemLp (tiPotentialDeriv p₀Tilde p₁Tilde) 1
        ((normalizedMeasure μ p₀Tilde).tilted
          (fun x ↦ (0 : ℝ) * tiPotentialDeriv p₀Tilde p₁Tilde x)) :=
      memLp_tilted_mul h0 1
    rw [← tiMeasure_eq_tilted hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ (interior_subset h0),
      tiMeasure_zero hp₀_pos hp₁_pos] at hmem
    exact memLp_one_iff_integrable.mp hmem
  have hae : tiPotentialDeriv p₀Tilde p₁Tilde =ᵐ[normalizedMeasure μ p₀Tilde]
      fun x ↦ -Real.log (normalizedDensity μ p₀Tilde x / normalizedDensity μ p₁Tilde x) +
        Real.log (partitionFn μ p₁Tilde / partitionFn μ p₀Tilde) := by
    filter_upwards [normalizedMeasure_absolutelyContinuous μ p₀Tilde hp₀_pos,
      normalizedMeasure_absolutelyContinuous μ p₀Tilde hp₁_pos] with x h0x h1x
    rw [tiPotentialDeriv_apply, ← unnormalizedLogRatio_apply,
      unnormalizedLogRatio_eq_normalized_add h0x h1x hZ₀ hZ₁]
    have hinv : normalizedDensity μ p₁Tilde x / normalizedDensity μ p₀Tilde x =
        (normalizedDensity μ p₀Tilde x / normalizedDensity μ p₁Tilde x)⁻¹ :=
      (inv_div _ _).symm
    rw [hinv, Real.log_inv]
  have hint_neg_llr : Integrable
      (fun x ↦ -Real.log (normalizedDensity μ p₀Tilde x / normalizedDensity μ p₁Tilde x))
      (normalizedMeasure μ p₀Tilde) := by
    have hsub := (hint_U'.congr hae).sub (integrable_const
      (Real.log (partitionFn μ p₁Tilde / partitionFn μ p₀Tilde)))
    exact hsub.congr (Eventually.of_forall fun _ ↦ by simp [Pi.sub_apply])
  rw [integral_congr_ae hae, integral_add hint_neg_llr (integrable_const _), integral_neg,
    integral_const, probReal_univ, one_smul]

/-! ### Exact total variance identity (repaired Lemma 6) -/

/-- Exact law-of-total-variance decomposition for the TI estimator `U'(X)` under `tiJointMeasure`
(repaired Lemma 6 without the spurious `+ 2 * log (Z₁ / Z₀)` term):
`Var[U'(X)] = D_KL(P₁ ‖ P₀) + D_KL(P₀ ‖ P₁) + E_{β ~ U([0, 1])}[(∂ log Z_β / ∂β)²]`
`- log²(Z₁ / Z₀)`. -/
theorem variance_tiPotentialDeriv_eq [SigmaFinite μ]
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde)
    (hreg : Set.Icc (0 : ℝ) 1 ⊆
      interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
        (normalizedMeasure μ p₀Tilde))) :
    variance (fun p : ℝ × 𝒳 ↦ tiPotentialDeriv p₀Tilde p₁Tilde p.2)
        (tiJointMeasure μ p₀Tilde p₁Tilde) =
      (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal +
        (klDiv (normalizedMeasure μ p₀Tilde) (normalizedMeasure μ p₁Tilde)).toReal +
        (∫ β, (deriv (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b)) β) ^ 2
          ∂unitIntervalUniform) -
        (Real.log (partitionFn μ p₁Tilde / partitionFn μ p₀Tilde)) ^ 2 := by
  have : IsProbabilityMeasure (normalizedMeasure μ p₀Tilde) :=
    isProbabilityMeasure_normalizedMeasure hp₀_int (hp₀_pos.mono fun _ h ↦ h.le) hZ₀
  have : IsProbabilityMeasure unitIntervalUniform := isProbabilityMeasure_unitIntervalUniform
  have : IsProbabilityMeasure (tiJointMeasure μ p₀Tilde p₁Tilde) :=
    isProbabilityMeasure_tiJointMeasure hp₀_int hp₁_int hp₀_pos hZ₀ hreg
  have hsq_int_prod :=
    integrable_joint_weighted_potentialDeriv_sq hp₀_int hp₁_int hp₀_pos hZ₀ hreg
  have hU'_aem : AEMeasurable (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) :=
    (aemeasurable_tiPotentialDeriv hp₀_int hp₁_int).mono_ac
      (normalizedMeasure_absolutelyContinuous μ p₀Tilde)
  have hU'_joint_aesm : AEStronglyMeasurable
      (fun p : ℝ × 𝒳 ↦ tiPotentialDeriv p₀Tilde p₁Tilde p.2)
      (tiJointMeasure μ p₀Tilde p₁Tilde) := by
    have hprod_ac : tiJointMeasure μ p₀Tilde p₁Tilde ≪
        unitIntervalUniform.prod (normalizedMeasure μ p₀Tilde) := by
      rw [tiJointMeasure_def]; exact withDensity_absolutelyContinuous _ _
    exact (hU'_aem.comp_snd.mono_ac hprod_ac).aestronglyMeasurable
  have hmemLp : MemLp (fun p : ℝ × 𝒳 ↦ tiPotentialDeriv p₀Tilde p₁Tilde p.2) 2
      (tiJointMeasure μ p₀Tilde p₁Tilde) := by
    rw [memLp_two_iff_integrable_sq hU'_joint_aesm, tiJointMeasure_def,
      integrable_withDensity_iff_integrable_smul₀'
        (aemeasurable_tiJointDensity hp₀_int hp₁_int hp₀_pos hZ₀ hreg)
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hsq_int_prod.congr ?_
    filter_upwards [ae_fst_mem_Icc_prod] with p hp
    have hmgf_pos : 0 < mgf (tiPotentialDeriv p₀Tilde p₁Tilde)
        (normalizedMeasure μ p₀Tilde) p.1 := mgf_pos (interior_subset (hreg hp))
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hmgf_pos.le), smul_eq_mul]
  rw [variance_eq_sub hmemLp,
    tiJointMeasure_expectation_eq_log_ratio hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁ hreg]
  have hsecond : ∫ p, (tiPotentialDeriv p₀Tilde p₁Tilde p.2) ^ 2
      ∂(tiJointMeasure μ p₀Tilde p₁Tilde) =
      ∫ β, (iteratedDeriv 2 (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b)) β +
        (deriv (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b)) β) ^ 2)
        ∂unitIntervalUniform := by
    rw [integral_tiJointMeasure (f := fun x ↦ (tiPotentialDeriv p₀Tilde p₁Tilde x) ^ 2)
      hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hreg hsq_int_prod]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Icc_unitIntervalUniform] with β hβ
    have hβ' := hreg hβ
    have htilted := tiMeasure_eq_tilted hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ (interior_subset hβ')
    have : IsProbabilityMeasure (tiMeasure μ p₀Tilde p₁Tilde β) := by
      rw [htilted]
      exact MeasureTheory.isProbabilityMeasure_tilted (interior_subset hβ')
    have hmem2 : MemLp (tiPotentialDeriv p₀Tilde p₁Tilde) 2 (tiMeasure μ p₀Tilde p₁Tilde β) := by
      rw [htilted]; exact memLp_tilted_mul hβ' 2
    have hvar := variance_eq_sub hmem2
    rw [← iteratedDeriv_two_log_tiPartitionFn_eq_variance hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hβ',
      ← deriv_log_tiPartitionFn_eq_expectation hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hβ'] at hvar
    simp only [Pi.pow_apply] at hvar
    linarith
  have hcd3 : ContDiffOn ℝ 3
      (cgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde))
      (interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
        (normalizedMeasure μ p₀Tilde))) :=
    contDiffOn_cgf_interior
  have hcd_d1 : ContDiffOn ℝ 2
      (deriv (cgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde)))
      (interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
        (normalizedMeasure μ p₀Tilde))) :=
    hcd3.deriv_of_isOpen isOpen_interior (by norm_num)
  have hcd_d2 : ContDiffOn ℝ 1
      (deriv (deriv (cgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde))))
      (interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
        (normalizedMeasure μ p₀Tilde))) :=
    hcd_d1.deriv_of_isOpen isOpen_interior (by norm_num)
  have hderiv_eq : ∀ β ∈ interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
      (normalizedMeasure μ p₀Tilde)),
      deriv (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b)) β =
        deriv (cgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde)) β := by
    intro β hβ
    rw [(eventuallyEq_log_tiPartitionFn hp₀_int hp₀_pos hp₁_pos hZ₀ hβ).deriv_eq,
      deriv_const_add']
  have hiter2_eq : ∀ β ∈ interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
      (normalizedMeasure μ p₀Tilde)),
      iteratedDeriv 2 (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b)) β =
        deriv (deriv (cgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde))) β := by
    intro β hβ
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b)) =ᶠ[𝓝 β]
        deriv (cgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde)) := by
      filter_upwards [isOpen_interior.mem_nhds hβ] with b hb
      exact hderiv_eq b hb
    exact hev.deriv_eq
  have hcont_d1 : ContinuousOn
      (deriv (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b))) (Set.Icc (0 : ℝ) 1) :=
    (hcd_d1.continuousOn.mono hreg).congr fun β hβ ↦ hderiv_eq β (hreg hβ)
  have hcont_d2 : ContinuousOn
      (iteratedDeriv 2 (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b)))
      (Set.Icc (0 : ℝ) 1) :=
    (hcd_d2.continuousOn.mono hreg).congr fun β hβ ↦ hiter2_eq β (hreg hβ)
  have hint_d2 : Integrable
      (iteratedDeriv 2 (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b)))
      unitIntervalUniform := by
    rw [unitIntervalUniform_def]
    exact hcont_d2.integrableOn_Icc
  have hint_d1sq : Integrable
      (fun β ↦ (deriv (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b)) β) ^ 2)
      unitIntervalUniform := by
    rw [unitIntervalUniform_def]
    exact (hcont_d1.pow 2).integrableOn_Icc
  have hftc_d2 : ∫ β, iteratedDeriv 2 (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b)) β
        ∂unitIntervalUniform =
      deriv (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b)) 1 -
        deriv (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b)) 0 := by
    rw [integral_unitIntervalUniform_eq_intervalIntegral]
    have hhas : ∀ β ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (deriv (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b)))
          (iteratedDeriv 2 (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b)) β) β := by
      intro β hβ
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hβ
      have hβ' := hreg hβ
      have hdiff_cgf : DifferentiableAt ℝ
          (deriv (cgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde))) β :=
        (hcd_d1.differentiableOn (by norm_num) β hβ').differentiableAt
          (isOpen_interior.mem_nhds hβ')
      have hev : deriv (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b)) =ᶠ[𝓝 β]
          deriv (cgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde)) := by
        filter_upwards [isOpen_interior.mem_nhds hβ'] with b hb
        exact hderiv_eq b hb
      rw [hiter2_eq β hβ']
      exact hdiff_cgf.hasDerivAt.congr_of_eventuallyEq hev
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hhas
      ((Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ hcont_d2).intervalIntegrable)
  have hd1 := deriv_log_tiPartitionFn_one hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁
    (hreg ⟨by norm_num, le_rfl⟩)
  have hd0 := deriv_log_tiPartitionFn_zero hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁
    (hreg ⟨le_rfl, by norm_num⟩)
  have hpi : ∫ p, (tiPotentialDeriv p₀Tilde p₁Tilde p.2) ^ 2 ∂(tiJointMeasure μ p₀Tilde p₁Tilde) =
      (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal +
        (klDiv (normalizedMeasure μ p₀Tilde) (normalizedMeasure μ p₁Tilde)).toReal +
        ∫ β, (deriv (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b)) β) ^ 2
          ∂unitIntervalUniform := by
    rw [hsecond, integral_add hint_d2 hint_d1sq, hftc_d2, hd1, hd0]
    ring
  change ∫ p, (tiPotentialDeriv p₀Tilde p₁Tilde p.2) ^ 2 ∂(tiJointMeasure μ p₀Tilde p₁Tilde) -
      (Real.log (partitionFn μ p₁Tilde / partitionFn μ p₀Tilde)) ^ 2 = _
  rw [hpi]

/-! ### Upper bound on the squared derivative expectation (Lemma 7) and Theorem 4 -/

/-- Upper bound on the expected squared derivative `E_{β ~ U([0, 1])}[(∂ log Z_β / ∂β)²]`
(Lemma 7). -/
theorem integral_sq_deriv_log_tiPartitionFn_le [SigmaFinite μ]
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde)
    (hreg : Set.Icc (0 : ℝ) 1 ⊆
      interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
        (normalizedMeasure μ p₀Tilde))) :
    ∫ β, (deriv (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b)) β) ^ 2
        ∂unitIntervalUniform ≤
      3 * ((klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal +
        (klDiv (normalizedMeasure μ p₀Tilde) (normalizedMeasure μ p₁Tilde)).toReal +
        2 * |Real.log (partitionFn μ p₁Tilde / partitionFn μ p₀Tilde)|) ^ 2 := by
  have : IsProbabilityMeasure (normalizedMeasure μ p₀Tilde) :=
    isProbabilityMeasure_normalizedMeasure hp₀_int (hp₀_pos.mono fun _ h ↦ h.le) hZ₀
  have : IsProbabilityMeasure unitIntervalUniform := isProbabilityMeasure_unitIntervalUniform
  set f := deriv (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b))
  set D₁ := (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal
  set D₀ := (klDiv (normalizedMeasure μ p₀Tilde) (normalizedMeasure μ p₁Tilde)).toReal
  set L := Real.log (partitionFn μ p₁Tilde / partitionFn μ p₀Tilde)
  set B := D₁ + D₀ + 2 * |L|
  have hD₁_nn : 0 ≤ D₁ := ENNReal.toReal_nonneg
  have hD₀_nn : 0 ≤ D₀ := ENNReal.toReal_nonneg
  have hB_nn : 0 ≤ B := by positivity
  have hmono := monotoneOn_deriv_log_tiPartitionFn hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hreg
  have hf1 : f 1 = D₁ + L := deriv_log_tiPartitionFn_one hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁
    (hreg ⟨by norm_num, le_rfl⟩)
  have hf0 : f 0 = -D₀ + L := deriv_log_tiPartitionFn_zero hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁
    (hreg ⟨le_rfl, by norm_num⟩)
  have hcd_deriv := contDiffOn_deriv_cgf_interior (p₁Tilde := p₁Tilde) hp₀_int hp₀_pos hZ₀
  have hcont_f : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    refine (hcd_deriv.continuousOn.mono hreg).congr fun β hβ ↦ ?_
    rw [show f β = deriv (fun b ↦ Real.log (tiPartitionFn μ p₀Tilde p₁Tilde b)) β from rfl,
      (eventuallyEq_log_tiPartitionFn hp₀_int hp₀_pos hp₁_pos hZ₀ (hreg hβ)).deriv_eq,
      deriv_const_add']
  have hint_sq : Integrable (fun β ↦ (f β) ^ 2) unitIntervalUniform := by
    rw [unitIntervalUniform_def]
    exact (hcont_f.pow 2).integrableOn_Icc
  have hpt : ∀ᵐ β ∂unitIntervalUniform, (f β) ^ 2 ≤ 3 * B ^ 2 := by
    filter_upwards [ae_mem_Icc_unitIntervalUniform] with β hβ
    have hlow : f 0 ≤ f β := hmono ⟨le_rfl, by norm_num⟩ hβ hβ.1
    have hhigh : f β ≤ f 1 := hmono hβ ⟨by norm_num, le_rfl⟩ hβ.2
    have habs : |f β| ≤ B := by
      rw [abs_le]
      have hL1 : -|L| ≤ L := neg_abs_le L
      have hL2 : L ≤ |L| := le_abs_self L
      constructor <;> linarith
    have hsq_le : (f β) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (f β)]
      nlinarith [abs_nonneg (f β)]
    nlinarith [sq_nonneg B]
  calc ∫ β, (f β) ^ 2 ∂unitIntervalUniform
      ≤ ∫ _ : ℝ, (3 * B ^ 2) ∂unitIntervalUniform :=
        integral_mono_ae hint_sq (integrable_const _) hpt
    _ = 3 * B ^ 2 := by rw [integral_const, probReal_univ, one_smul]

/-- Main variance upper bound for the thermodynamic integration estimator (Theorem 4):
`Var[U'(X)] ≤ 3 (D_KL(P₁ ‖ P₀) + D_KL(P₀ ‖ P₁) + 2 |log(Z₁/Z₀)|)²
              + (D_KL(P₁ ‖ P₀) + D_KL(P₀ ‖ P₁) + 2 |log(Z₁/Z₀)|)`. -/
theorem variance_tiPotentialDeriv_le [SigmaFinite μ]
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde)
    (hreg : Set.Icc (0 : ℝ) 1 ⊆
      interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
        (normalizedMeasure μ p₀Tilde))) :
    variance (fun p : ℝ × 𝒳 ↦ tiPotentialDeriv p₀Tilde p₁Tilde p.2)
        (tiJointMeasure μ p₀Tilde p₁Tilde) ≤
      3 * ((klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal +
          (klDiv (normalizedMeasure μ p₀Tilde) (normalizedMeasure μ p₁Tilde)).toReal +
          2 * |Real.log (partitionFn μ p₁Tilde / partitionFn μ p₀Tilde)|) ^ 2 +
        ((klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal +
          (klDiv (normalizedMeasure μ p₀Tilde) (normalizedMeasure μ p₁Tilde)).toReal +
          2 * |Real.log (partitionFn μ p₁Tilde / partitionFn μ p₀Tilde)|) := by
  have heq := variance_tiPotentialDeriv_eq hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁ hreg
  have hlem7 := integral_sq_deriv_log_tiPartitionFn_le hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁ hreg
  have hsq : 0 ≤ (Real.log (partitionFn μ p₁Tilde / partitionFn μ p₀Tilde)) ^ 2 := sq_nonneg _
  have habs : 0 ≤ 2 * |Real.log (partitionFn μ p₁Tilde / partitionFn μ p₀Tilde)| := by positivity
  linarith

end ThermodynamicIntegration

/-! ### Concrete Bernoulli models: errata counterexamples and non-vacuity witness -/

section ConcreteModels

private lemma isFiniteMeasure_count_bool : IsFiniteMeasure (Measure.count : Measure Bool) :=
  ⟨by simp⟩

private lemma bool_partitionFn_eq (p : Bool → ℝ) :
    partitionFn (Measure.count : Measure Bool) p = p true + p false := by
  have : IsFiniteMeasure (Measure.count : Measure Bool) := isFiniteMeasure_count_bool
  rw [partitionFn_def, integral_fintype Integrable.of_finite]
  simp [Measure.real]

private lemma bool_Icc_subset_interior_integrableExpSet {p₀ p₁ : Bool → ℝ}
    (hp₀_pos : ∀ x, 0 < p₀ x) (hZ₀ : 0 < partitionFn (Measure.count : Measure Bool) p₀) :
    Set.Icc (0 : ℝ) 1 ⊆
      interior (integrableExpSet (tiPotentialDeriv p₀ p₁)
        (normalizedMeasure (Measure.count : Measure Bool) p₀)) := by
  have : IsFiniteMeasure (Measure.count : Measure Bool) := isFiniteMeasure_count_bool
  have : IsProbabilityMeasure (normalizedMeasure (Measure.count : Measure Bool) p₀) :=
    isProbabilityMeasure_normalizedMeasure Integrable.of_finite
      (Eventually.of_forall fun x ↦ (hp₀_pos x).le) hZ₀
  have huniv : integrableExpSet (tiPotentialDeriv p₀ p₁)
      (normalizedMeasure (Measure.count : Measure Bool) p₀) = Set.univ := by
    ext t; simp [integrableExpSet, Integrable.of_finite]
  rw [huniv, interior_univ]
  exact subset_univ _

private lemma bool_normalizedMeasure_singleton_true (p : Bool → ℝ) :
    normalizedMeasure (Measure.count : Measure Bool) p {true} =
      ENNReal.ofReal (p true / (p true + p false)) := by
  rw [normalizedMeasure_def, withDensity_apply _ (measurableSet_singleton true),
    Measure.restrict_singleton, Measure.count_singleton, one_smul, lintegral_dirac,
    normalizedDensity_apply, bool_partitionFn_eq]

private lemma bool_normalizedMeasure_ne {p₀ p₁ : Bool → ℝ}
    (hp₀_nn : 0 ≤ p₀ true / (p₀ true + p₀ false))
    (hp₁_nn : 0 ≤ p₁ true / (p₁ true + p₁ false))
    (hne : p₀ true / (p₀ true + p₀ false) ≠ p₁ true / (p₁ true + p₁ false)) :
    normalizedMeasure (Measure.count : Measure Bool) p₀ ≠
      normalizedMeasure (Measure.count : Measure Bool) p₁ := by
  intro h
  have htrue := congrArg (fun m : Measure Bool ↦ (m {true}).toReal) h
  rw [bool_normalizedMeasure_singleton_true p₀, bool_normalizedMeasure_singleton_true p₁,
    ENNReal.toReal_ofReal hp₀_nn, ENNReal.toReal_ofReal hp₁_nn] at htrue
  exact hne htrue

/-- Counterexample to the literal `β = 0` endpoint identity in Lemma 5 (which omits the minus sign
on `D_KL(P₀ ‖ P₁)`): on `𝒳 = Bool` with `μ = Measure.count`, `p̃₀ = (1/4, 3/4)` and
`p̃₁ = (3/4, 1/4)`, all standing assumptions hold with `P₀ ≠ P₁`, yet
`∂(log Z_β)/∂β|_{β = 0} ≠ D_KL(P₀ ‖ P₁) + log (Z₁ / Z₀)`. -/
theorem lemma5_literal_counterexample :
    ∃ (p₀Tilde p₁Tilde : Bool → ℝ),
      Integrable p₀Tilde Measure.count ∧
      Integrable p₁Tilde Measure.count ∧
      (∀ᵐ x ∂(Measure.count : Measure Bool), 0 < p₀Tilde x) ∧
      (∀ᵐ x ∂(Measure.count : Measure Bool), 0 < p₁Tilde x) ∧
      0 < partitionFn Measure.count p₀Tilde ∧
      0 < partitionFn Measure.count p₁Tilde ∧
      (Set.Icc (0 : ℝ) 1 ⊆
        interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
          (normalizedMeasure Measure.count p₀Tilde))) ∧
      normalizedMeasure Measure.count p₀Tilde ≠ normalizedMeasure Measure.count p₁Tilde ∧
      deriv (fun b ↦ Real.log (tiPartitionFn Measure.count p₀Tilde p₁Tilde b)) 0 ≠
        (klDiv (normalizedMeasure Measure.count p₀Tilde)
          (normalizedMeasure Measure.count p₁Tilde)).toReal +
          Real.log (partitionFn Measure.count p₁Tilde / partitionFn Measure.count p₀Tilde) := by
  have : IsFiniteMeasure (Measure.count : Measure Bool) := isFiniteMeasure_count_bool
  let p₀ : Bool → ℝ := fun b ↦ if b then 1 / 4 else 3 / 4
  let p₁ : Bool → ℝ := fun b ↦ if b then 3 / 4 else 1 / 4
  have hp₀_pos : ∀ x, 0 < p₀ x := fun b ↦ by cases b <;> norm_num [p₀]
  have hp₁_pos : ∀ x, 0 < p₁ x := fun b ↦ by cases b <;> norm_num [p₁]
  have hZ₀_eq : partitionFn (Measure.count : Measure Bool) p₀ = 1 := by
    rw [bool_partitionFn_eq]; norm_num [p₀]
  have hZ₁_eq : partitionFn (Measure.count : Measure Bool) p₁ = 1 := by
    rw [bool_partitionFn_eq]; norm_num [p₁]
  have hZ₀ : 0 < partitionFn (Measure.count : Measure Bool) p₀ := by linarith
  have hZ₁ : 0 < partitionFn (Measure.count : Measure Bool) p₁ := by linarith
  have hreg := bool_Icc_subset_interior_integrableExpSet (p₁ := p₁) hp₀_pos hZ₀
  have hne_meas : normalizedMeasure Measure.count p₀ ≠ normalizedMeasure Measure.count p₁ :=
    bool_normalizedMeasure_ne (by norm_num [p₀]) (by norm_num [p₁]) (by norm_num [p₀, p₁])
  have hkl_pos :
      0 < (klDiv (normalizedMeasure (Measure.count : Measure Bool) p₀)
        (normalizedMeasure (Measure.count : Measure Bool) p₁)).toReal := by
    rw [toReal_klDiv_normalizedMeasure Integrable.of_finite Integrable.of_finite
      (Eventually.of_forall hp₁_pos) (Eventually.of_forall hp₀_pos) hZ₁ hZ₀,
      integral_normalizedMeasure (aemeasurable_normalizedDensity_ofReal Integrable.of_finite)
        (ae_nonneg_normalizedDensity (Eventually.of_forall hp₀_pos) hZ₀),
      integral_fintype Integrable.of_finite]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul,
      Fintype.sum_bool, normalizedDensity_apply, hZ₀_eq, hZ₁_eq, div_one, p₀, p₁, ↓reduceIte,
      Bool.false_eq_true]
    have hlog1 : Real.log ((1 / 4 : ℝ) / (3 / 4)) = -Real.log 3 := by
      have : (1 / 4 : ℝ) / (3 / 4) = (3 : ℝ)⁻¹ := by norm_num
      rw [this, Real.log_inv]
    have hlog2 : Real.log ((3 / 4 : ℝ) / (1 / 4)) = Real.log 3 := by
      have : (3 / 4 : ℝ) / (1 / 4) = 3 := by norm_num
      rw [this]
    rw [hlog1, hlog2]
    have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    linarith
  have hd0 := deriv_log_tiPartitionFn_zero (μ := (Measure.count : Measure Bool))
    Integrable.of_finite Integrable.of_finite
    (Eventually.of_forall hp₀_pos) (Eventually.of_forall hp₁_pos) hZ₀ hZ₁
    (hreg ⟨le_rfl, by norm_num⟩)
  refine ⟨p₀, p₁, Integrable.of_finite, Integrable.of_finite,
    Eventually.of_forall hp₀_pos, Eventually.of_forall hp₁_pos,
    hZ₀, hZ₁, hreg, hne_meas, ?_⟩
  rw [hd0]
  linarith

/-- Counterexample to the literal inequality of Lemma 6 (which includes a spurious
`+ 2 * log (Z₁ / Z₀)` term): on `𝒳 = Bool` with `μ = Measure.count`, `p̃₀ = (1/4, 3/4)` (`Z₀ = 1`)
and `p̃₁ = (3/8, 1/8)` (`Z₁ = 1/2`), all standing assumptions hold with `P₀ ≠ P₁`, yet the literal
bound fails strictly because `2 * log (Z₁ / Z₀) = 2 * log (1/2) < 0`. -/
theorem lemma6_literal_counterexample :
    ∃ (p₀Tilde p₁Tilde : Bool → ℝ),
      Integrable p₀Tilde Measure.count ∧
      Integrable p₁Tilde Measure.count ∧
      (∀ᵐ x ∂(Measure.count : Measure Bool), 0 < p₀Tilde x) ∧
      (∀ᵐ x ∂(Measure.count : Measure Bool), 0 < p₁Tilde x) ∧
      0 < partitionFn Measure.count p₀Tilde ∧
      0 < partitionFn Measure.count p₁Tilde ∧
      (Set.Icc (0 : ℝ) 1 ⊆
        interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
          (normalizedMeasure Measure.count p₀Tilde))) ∧
      normalizedMeasure Measure.count p₀Tilde ≠ normalizedMeasure Measure.count p₁Tilde ∧
      ¬ (variance (fun p : ℝ × Bool ↦ tiPotentialDeriv p₀Tilde p₁Tilde p.2)
          (tiJointMeasure Measure.count p₀Tilde p₁Tilde) ≤
        (klDiv (normalizedMeasure Measure.count p₁Tilde)
          (normalizedMeasure Measure.count p₀Tilde)).toReal +
        (klDiv (normalizedMeasure Measure.count p₀Tilde)
          (normalizedMeasure Measure.count p₁Tilde)).toReal +
        2 * Real.log (partitionFn Measure.count p₁Tilde / partitionFn Measure.count p₀Tilde) +
        (∫ β, (deriv (fun b ↦ Real.log (tiPartitionFn Measure.count p₀Tilde p₁Tilde b)) β) ^ 2
          ∂unitIntervalUniform) -
        (Real.log (partitionFn Measure.count p₁Tilde /
          partitionFn Measure.count p₀Tilde)) ^ 2) := by
  have : IsFiniteMeasure (Measure.count : Measure Bool) := isFiniteMeasure_count_bool
  let p₀ : Bool → ℝ := fun b ↦ if b then 1 / 4 else 3 / 4
  let p₁ : Bool → ℝ := fun b ↦ if b then 3 / 8 else 1 / 8
  have hp₀_pos : ∀ x, 0 < p₀ x := fun b ↦ by cases b <;> norm_num [p₀]
  have hp₁_pos : ∀ x, 0 < p₁ x := fun b ↦ by cases b <;> norm_num [p₁]
  have hZ₀_eq : partitionFn (Measure.count : Measure Bool) p₀ = 1 := by
    rw [bool_partitionFn_eq]; norm_num [p₀]
  have hZ₁_eq : partitionFn (Measure.count : Measure Bool) p₁ = 1 / 2 := by
    rw [bool_partitionFn_eq]; norm_num [p₁]
  have hZ₀ : 0 < partitionFn (Measure.count : Measure Bool) p₀ := by linarith
  have hZ₁ : 0 < partitionFn (Measure.count : Measure Bool) p₁ := by linarith
  have hreg := bool_Icc_subset_interior_integrableExpSet (p₁ := p₁) hp₀_pos hZ₀
  have hne_meas : normalizedMeasure Measure.count p₀ ≠ normalizedMeasure Measure.count p₁ :=
    bool_normalizedMeasure_ne (by norm_num [p₀]) (by norm_num [p₁]) (by norm_num [p₀, p₁])
  have hvar := variance_tiPotentialDeriv_eq (μ := (Measure.count : Measure Bool))
    Integrable.of_finite Integrable.of_finite
    (Eventually.of_forall hp₀_pos) (Eventually.of_forall hp₁_pos) hZ₀ hZ₁ hreg
  have hlog_neg :
      Real.log (partitionFn (Measure.count : Measure Bool) p₁ /
        partitionFn (Measure.count : Measure Bool) p₀) < 0 := by
    rw [hZ₁_eq, hZ₀_eq, div_one]
    exact Real.log_neg (by norm_num) (by norm_num)
  refine ⟨p₀, p₁, Integrable.of_finite, Integrable.of_finite,
    Eventually.of_forall hp₀_pos, Eventually.of_forall hp₁_pos,
    hZ₀, hZ₁, hreg, hne_meas, ?_⟩
  rw [hvar]
  linarith

/-- Non-vacuity witness showing that all standing hypotheses of Lemmas 4–7 and Theorem 4 hold
jointly on a non-degenerate model with distinct normalized distributions `P₀ ≠ P₁` and distinct
partition functions `Z₀ ≠ Z₁`. -/
theorem exists_nontrivial_ti_model :
    ∃ (p₀Tilde p₁Tilde : Bool → ℝ),
      Integrable p₀Tilde Measure.count ∧
      Integrable p₁Tilde Measure.count ∧
      (∀ᵐ x ∂(Measure.count : Measure Bool), 0 < p₀Tilde x) ∧
      (∀ᵐ x ∂(Measure.count : Measure Bool), 0 < p₁Tilde x) ∧
      0 < partitionFn Measure.count p₀Tilde ∧
      0 < partitionFn Measure.count p₁Tilde ∧
      partitionFn Measure.count p₀Tilde ≠ partitionFn Measure.count p₁Tilde ∧
      normalizedMeasure Measure.count p₀Tilde ≠ normalizedMeasure Measure.count p₁Tilde ∧
      (Set.Icc (0 : ℝ) 1 ⊆
        interior (integrableExpSet (tiPotentialDeriv p₀Tilde p₁Tilde)
          (normalizedMeasure Measure.count p₀Tilde))) := by
  have : IsFiniteMeasure (Measure.count : Measure Bool) := isFiniteMeasure_count_bool
  let p₀ : Bool → ℝ := fun b ↦ if b then 1 / 4 else 3 / 4
  let p₁ : Bool → ℝ := fun b ↦ if b then 3 / 8 else 1 / 8
  have hp₀_pos : ∀ x, 0 < p₀ x := fun b ↦ by cases b <;> norm_num [p₀]
  have hp₁_pos : ∀ x, 0 < p₁ x := fun b ↦ by cases b <;> norm_num [p₁]
  have hZ₀_eq : partitionFn (Measure.count : Measure Bool) p₀ = 1 := by
    rw [bool_partitionFn_eq]; norm_num [p₀]
  have hZ₁_eq : partitionFn (Measure.count : Measure Bool) p₁ = 1 / 2 := by
    rw [bool_partitionFn_eq]; norm_num [p₁]
  have hZ₀ : 0 < partitionFn (Measure.count : Measure Bool) p₀ := by linarith
  have hZ₁ : 0 < partitionFn (Measure.count : Measure Bool) p₁ := by linarith
  have hZ_ne : partitionFn (Measure.count : Measure Bool) p₀ ≠
      partitionFn (Measure.count : Measure Bool) p₁ := by linarith
  have hne_meas : normalizedMeasure Measure.count p₀ ≠ normalizedMeasure Measure.count p₁ :=
    bool_normalizedMeasure_ne (by norm_num [p₀]) (by norm_num [p₁]) (by norm_num [p₀, p₁])
  have hreg := bool_Icc_subset_interior_integrableExpSet (p₁ := p₁) hp₀_pos hZ₀
  exact ⟨p₀, p₁, Integrable.of_finite, Integrable.of_finite,
    Eventually.of_forall hp₀_pos, Eventually.of_forall hp₁_pos,
    hZ₀, hZ₁, hZ_ne, hne_meas, hreg⟩

end ConcreteModels

end Papers.arxiv_2410_14615
