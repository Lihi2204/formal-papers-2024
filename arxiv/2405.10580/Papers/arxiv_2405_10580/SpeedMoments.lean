module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenia Franco, Juan J. L. Velázquez, "A
   stochastic version of the Hopfield-Ninio kinetic proofreading model", arXiv:2405.10580,
   https://arxiv.org/abs/2405.10580v1, DOI: https://doi.org/10.1137/24m1664861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2405_10580.Speed

import PaperLib.Analysis.Convolution.Titchmarsh.InitialZero
import Mathlib.Analysis.Complex.Exponential
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Rescaled Densities, Tail Bounds, and Detachment-Sum Concentration

This module defines the rescaled response-time densities and establishes the exponential tail
bounds and Chebyshev concentration estimates needed for the pointwise a.e. density limits in
Theorem `\label{thm:time}` (`main.tex`, Section 7.2 and Appendix
B) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. Rescaled multi-trial response-time densities `speedScaledDensity` (`F_N(t) = τ M Ψ_M(τ M t)`)
   and `speedExpScaledDensity` (`G_N(t) = (τ M / e^ξ) Ψ_M(τ M t / e^ξ)`).
2. Pointwise exponential upper bounds for `detachmentDensity` (`s(t) ≤ τ⁻¹ exp (-t / τ)`) and
   `responseRateDensity` (`r(t) ≤ exp (-t / τ)`), plus integrability of polynomial moments.
3. Exact first moment and second-moment bound for `detachmentMeasure τ N`, `M`-fold convolution
   moment formulas, and Chebyshev concentration for the scaled detachment-sum measure
   `detachmentScaledSumMeasure τ N M := ((detachmentMeasure τ N).convolutionPower M).map (·/(τM))`.
-/

@[expose] public section

namespace Papers.arxiv_2405_10580

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology ENNReal Convolution

/-! ### Section 1: Rescaled densities `F_N` and `G_N` -/

/-- Critical rescaled response-time density `F(t) = τ * M * Ψ_M(τ * M * t)`
(`\label{thm:time}`, `main.tex` line 1323). -/
noncomputable def speedScaledDensity (τ : ℝ) (N M : ℕ) (t : ℝ) : ℝ :=
  (τ * (M : ℝ)) * multiTrialResponseDensity τ N M (τ * (M : ℝ) * t)

/-- Definitional unfolding of `speedScaledDensity`. -/
theorem speedScaledDensity_def (τ : ℝ) (N M : ℕ) (t : ℝ) :
    speedScaledDensity τ N M t =
      (τ * (M : ℝ)) * multiTrialResponseDensity τ N M (τ * (M : ℝ) * t) := rfl

/-- Nonnegativity of `speedScaledDensity` for `0 ≤ τ`. -/
theorem speedScaledDensity_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (N M : ℕ) (t : ℝ) :
    0 ≤ speedScaledDensity τ N M t :=
  mul_nonneg (mul_nonneg hτ (Nat.cast_nonneg M))
    (multiTrialResponseDensity_nonneg hτ N M _)

/-- Vanishing of `speedScaledDensity` on `(-∞, 0]` for `0 ≤ τ`. -/
@[simp]
theorem speedScaledDensity_of_nonpos {τ : ℝ} (hτ : 0 ≤ τ) (N M : ℕ) {t : ℝ} (ht : t ≤ 0) :
    speedScaledDensity τ N M t = 0 := by
  rw [speedScaledDensity_def, multiTrialResponseDensity_def]
  have harg : τ * (M : ℝ) * t ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hτ (Nat.cast_nonneg M)) ht
  have hsum0 : ∑ j ∈ Finset.range M,
      iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j (τ * (M : ℝ) * t) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    cases j with
    | zero => exact responseRateDensity_of_nonpos harg
    | succ j => rw [iterPosConv_succ, posConvolution_apply_of_nonpos _ _ _ _ harg]
  rw [hsum0, mul_zero, mul_zero]

/-- Exponentially rescaled response-time density
`G(t) = (τ * M / exp ξ) * Ψ_M(τ * M * t / exp ξ)` (`\label{thm:time}`, `main.tex` line 1328). -/
noncomputable def speedExpScaledDensity (τ : ℝ) (N M : ℕ) (ξ t : ℝ) : ℝ :=
  (τ * (M : ℝ) / Real.exp ξ) *
    multiTrialResponseDensity τ N M (τ * (M : ℝ) * t / Real.exp ξ)

/-- Definitional unfolding of `speedExpScaledDensity`. -/
theorem speedExpScaledDensity_def (τ : ℝ) (N M : ℕ) (ξ t : ℝ) :
    speedExpScaledDensity τ N M ξ t =
      (τ * (M : ℝ) / Real.exp ξ) *
        multiTrialResponseDensity τ N M (τ * (M : ℝ) * t / Real.exp ξ) := rfl

/-- Nonnegativity of `speedExpScaledDensity` for `0 ≤ τ`. -/
theorem speedExpScaledDensity_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (N M : ℕ) (ξ t : ℝ) :
    0 ≤ speedExpScaledDensity τ N M ξ t :=
  mul_nonneg (div_nonneg (mul_nonneg hτ (Nat.cast_nonneg M)) (Real.exp_pos ξ).le)
    (multiTrialResponseDensity_nonneg hτ N M _)

/-- Relation between the two rescaled densities: `G_N(t) = exp (-ξ) * F_N(t / exp ξ)`. -/
theorem speedExpScaledDensity_eq_inv_exp_mul_speedScaledDensity (τ : ℝ) (N M : ℕ) (ξ t : ℝ) :
    speedExpScaledDensity τ N M ξ t =
      (Real.exp ξ)⁻¹ * speedScaledDensity τ N M (t / Real.exp ξ) := by
  rw [speedExpScaledDensity_def, speedScaledDensity_def]
  have harg : τ * (M : ℝ) * (t / Real.exp ξ) = τ * (M : ℝ) * t / Real.exp ξ := by ring
  rw [harg]
  ring

/-! ### Section 2: Exponential tail bounds and polynomial moment integrability -/

/-- Upper bound `s(t) ≤ τ⁻¹ * exp (-t / τ)` on `(0, ∞)` for `τ > 0`. -/
theorem detachmentDensity_le_inv_mul_exp {τ : ℝ} (hτ : 0 < τ) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    detachmentDensity τ N t ≤ τ⁻¹ * Real.exp (-(t / τ)) := by
  rw [detachmentDensity_of_pos ht]
  have hsum : ∑ k ∈ Finset.range N, constantRateKprState τ k t ≤ Real.exp (-(t / τ)) := by
    have hpull : ∑ k ∈ Finset.range N, constantRateKprState τ k t =
        (∑ k ∈ Finset.range N, t ^ k / (k.factorial : ℝ)) *
          Real.exp (-(t * ((1 + τ) / τ))) := by
      simp_rw [constantRateKprState_def]
      rw [← Finset.sum_mul]
    rw [hpull]
    calc (∑ k ∈ Finset.range N, t ^ k / (k.factorial : ℝ)) * Real.exp (-(t * ((1 + τ) / τ)))
        ≤ Real.exp t * Real.exp (-(t * ((1 + τ) / τ))) := by
          gcongr; exact Real.sum_le_exp_of_nonneg ht.le N
      _ = Real.exp (-(t / τ)) := by
          rw [← Real.exp_add]; congr 1; field_simp [hτ.ne']; ring
  exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hτ.le)

/-- Uniform upper bound `s(t) ≤ τ⁻¹` on all of `ℝ` for `τ > 0`. -/
theorem detachmentDensity_le_inv {τ : ℝ} (hτ : 0 < τ) (N : ℕ) (t : ℝ) :
    detachmentDensity τ N t ≤ τ⁻¹ := by
  by_cases ht : 0 < t
  · have hexp : Real.exp (-(t / τ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg ht.le hτ.le))
    calc detachmentDensity τ N t ≤ τ⁻¹ * Real.exp (-(t / τ)) :=
          detachmentDensity_le_inv_mul_exp hτ N ht
      _ ≤ τ⁻¹ * 1 := by gcongr
      _ = τ⁻¹ := mul_one _
  · rw [detachmentDensity_of_nonpos (not_lt.mp ht)]
    exact inv_nonneg.mpr hτ.le

/-- Upper bound `r(t) ≤ exp (-t / τ)` on `(0, ∞)` for `τ > 0` and `N ≥ 1`. -/
theorem responseRateDensity_le_exp {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : 0 < t) : responseRateDensity τ N t ≤ Real.exp (-(t / τ)) := by
  rw [responseRateDensity_of_pos ht, constantRateKprState_def]
  have hterm : t ^ (N - 1) / ((N - 1).factorial : ℝ) ≤ Real.exp t := by
    have hmem : N - 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have hle : t ^ (N - 1) / ((N - 1).factorial : ℝ) ≤
        ∑ k ∈ Finset.range N, t ^ k / (k.factorial : ℝ) :=
      Finset.single_le_sum (f := fun k ↦ t ^ k / (k.factorial : ℝ))
        (fun k _ ↦ by positivity) hmem
    exact hle.trans (Real.sum_le_exp_of_nonneg ht.le N)
  calc t ^ (N - 1) / ((N - 1).factorial : ℝ) * Real.exp (-(t * ((1 + τ) / τ)))
      ≤ Real.exp t * Real.exp (-(t * ((1 + τ) / τ))) := by gcongr
    _ = Real.exp (-(t / τ)) := by
        rw [← Real.exp_add]; congr 1; field_simp [hτ.ne']; ring

/-- Uniform upper bound `r(t) ≤ 1` on all of `ℝ` for `τ > 0` and `N ≥ 1`. -/
theorem responseRateDensity_le_one {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    responseRateDensity τ N t ≤ 1 := by
  by_cases ht : 0 < t
  · exact (responseRateDensity_le_exp hτ hN ht).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg ht.le hτ.le)))
  · rw [responseRateDensity_of_nonpos (not_lt.mp ht)]
    exact zero_le_one

/-- Integrability of `t ↦ t^m * detachmentDensity τ N t` on `ℝ` for `τ > 0`. -/
theorem integrable_pow_mul_detachmentDensity {τ : ℝ} (hτ : 0 < τ) (N m : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ m * detachmentDensity τ N t) volume := by
  have hgam_int : Integrable (fun t : ℝ ↦ t ^ m) (gammaMeasure 1 τ⁻¹) :=
    TauCeti.Probability.integrable_pow_gammaMeasure one_pos (inv_pos.mpr hτ) m
  rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi one_pos (inv_pos.mpr hτ)]
    at hgam_int
  have hdom : Integrable (fun t : ℝ ↦
      if 0 < t then t ^ m * (τ⁻¹ * Real.exp (-(t / τ))) else 0) volume := by
    have h_ind : (fun t : ℝ ↦ if 0 < t then t ^ m * (τ⁻¹ * Real.exp (-(t / τ))) else 0) =
        (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ t ^ m * (τ⁻¹ * Real.exp (-(t / τ)))) := by
      ext t; by_cases ht : 0 < t <;> simp [ht]
    rw [h_ind, integrable_indicator_iff measurableSet_Ioi]
    refine IntegrableOn.congr_fun hgam_int (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [Real.Gamma_one, div_one, Real.rpow_one, sub_self, Real.rpow_zero, mul_one,
      smul_eq_mul]
    rw [show -(τ⁻¹ * t) = -(t / τ) by ring]; ring
  refine hdom.mono' (((measurable_id.pow_const m).mul
    (measurable_detachmentDensity τ N)).aestronglyMeasurable) (ae_of_all _ fun t ↦ ?_)
  by_cases ht : 0 < t
  · simp only [ht, ↓reduceIte, Real.norm_eq_abs]
    have hnn : 0 ≤ t ^ m * detachmentDensity τ N t :=
      mul_nonneg (pow_nonneg ht.le m) (detachmentDensity_nonneg hτ.le N t)
    rw [abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (detachmentDensity_le_inv_mul_exp hτ N ht) (pow_nonneg ht.le m)
  · simp [ht, detachmentDensity_of_nonpos (not_lt.mp ht)]

/-- Integrability of `t ↦ t * responseRateDensity τ N t` on `ℝ` for `τ > 0` and `N ≥ 1`. -/
theorem integrable_mul_responseRateDensity {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 1 ≤ N) :
    Integrable (fun t : ℝ ↦ t * responseRateDensity τ N t) volume := by
  have hgam_int : Integrable (fun t : ℝ ↦ t ^ 1) (gammaMeasure 1 τ⁻¹) :=
    TauCeti.Probability.integrable_pow_gammaMeasure one_pos (inv_pos.mpr hτ) 1
  rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi one_pos (inv_pos.mpr hτ)]
    at hgam_int
  have hgam_scaled : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-(t / τ))) (Set.Ioi 0) volume := by
    refine IntegrableOn.congr_fun (hgam_int.const_mul τ) (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [Real.Gamma_one, div_one, Real.rpow_one, pow_one, sub_self, Real.rpow_zero, mul_one,
      smul_eq_mul]
    rw [show -(τ⁻¹ * t) = -(t / τ) by ring]
    field_simp [hτ.ne']
  have hdom : Integrable (fun t : ℝ ↦
      if 0 < t then t * Real.exp (-(t / τ)) else 0) volume := by
    have h_ind : (fun t : ℝ ↦ if 0 < t then t * Real.exp (-(t / τ)) else 0) =
        (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ t * Real.exp (-(t / τ))) := by
      ext t; by_cases ht : 0 < t <;> simp [ht]
    rw [h_ind, integrable_indicator_iff measurableSet_Ioi]
    exact hgam_scaled
  refine hdom.mono' ((measurable_id.mul (measurable_responseRateDensity τ N)).aestronglyMeasurable)
    (ae_of_all _ fun t ↦ ?_)
  by_cases ht : 0 < t
  · simp only [ht, ↓reduceIte, Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg ht.le (responseRateDensity_nonneg τ N t))]
    exact mul_le_mul_of_nonneg_left (responseRateDensity_le_exp hτ hN ht) ht.le
  · simp [ht, responseRateDensity_of_nonpos (not_lt.mp ht)]

/-! ### Section 3: Scaled detachment-sum measure and Chebyshev concentration -/

private lemma isFiniteMeasure_convPower_aux {μ : Measure ℝ} [IsFiniteMeasure μ] (m : ℕ) :
    IsFiniteMeasure (μ.convolutionPower m) := by
  induction m with
  | zero => rw [Measure.convolutionPower_zero]; infer_instance
  | succ m ih => rw [Measure.convolutionPower_succ]; infer_instance

/-- Scaled `M`-fold detachment sum measure `S_N = (μ_s^{*M}).map (· / (τ * M))`. -/
noncomputable def detachmentScaledSumMeasure (τ : ℝ) (N M : ℕ) : Measure ℝ :=
  ((detachmentMeasure τ N).convolutionPower M).map (fun x ↦ x / (τ * (M : ℝ)))

/-- Definitional unfolding of `detachmentScaledSumMeasure`. -/
theorem detachmentScaledSumMeasure_def (τ : ℝ) (N M : ℕ) :
    detachmentScaledSumMeasure τ N M =
      ((detachmentMeasure τ N).convolutionPower M).map (fun x ↦ x / (τ * (M : ℝ))) := rfl

/-- Finiteness of `detachmentScaledSumMeasure τ N M` for `τ > 0`. -/
theorem isFiniteMeasure_detachmentScaledSumMeasure {τ : ℝ} (hτ : 0 < τ) (N M : ℕ) :
    IsFiniteMeasure (detachmentScaledSumMeasure τ N M) := by
  have : IsFiniteMeasure (detachmentMeasure τ N) := isFiniteMeasure_detachmentMeasure hτ N
  have : IsFiniteMeasure ((detachmentMeasure τ N).convolutionPower M) :=
    isFiniteMeasure_convPower_aux M
  rw [detachmentScaledSumMeasure_def]
  infer_instance

/-- Total mass `(detachmentScaledSumMeasure τ N M).real univ = (1 - singleTrialProb τ N) ^ M`. -/
theorem detachmentScaledSumMeasure_real_univ {τ : ℝ} (hτ : 0 < τ) (N M : ℕ) :
    (detachmentScaledSumMeasure τ N M).real Set.univ = (1 - singleTrialProb τ N) ^ M := by
  have : IsFiniteMeasure (detachmentMeasure τ N) := isFiniteMeasure_detachmentMeasure hτ N
  have hconv_univ : ∀ μ ν : Measure ℝ, [IsFiniteMeasure μ] → [IsFiniteMeasure ν] →
      (μ ∗ ν) Set.univ = μ Set.univ * ν Set.univ := fun μ ν _ _ ↦ by
    rw [Measure.conv, Measure.map_apply measurable_add .univ, Set.preimage_univ,
      ← Set.univ_prod_univ, Measure.prod_prod]
  have hpow : ((detachmentMeasure τ N).convolutionPower M) Set.univ =
      ENNReal.ofReal ((1 - singleTrialProb τ N) ^ M) := by
    induction M with
    | zero => simp [Measure.convolutionPower_zero]
    | succ m ih =>
      have : IsFiniteMeasure ((detachmentMeasure τ N).convolutionPower m) :=
        isFiniteMeasure_convPower_aux m
      rw [Measure.convolutionPower_succ,
        hconv_univ ((detachmentMeasure τ N).convolutionPower m) (detachmentMeasure τ N), ih,
        detachmentMeasure_univ hτ N,
        ← ENNReal.ofReal_mul (pow_nonneg (by linarith [singleTrialProb_le_one hτ.le N]) m),
        pow_succ]
  rw [measureReal_def, detachmentScaledSumMeasure_def,
    Measure.map_apply (by fun_prop) .univ, Set.preimage_univ, hpow,
    ENNReal.toReal_ofReal (pow_nonneg (by linarith [singleTrialProb_le_one hτ.le N]) M)]

/-- Exact first moment of `detachmentMeasure τ N`:
`∫ t, t ∂μ_s = (1 - p(τ)) * τ - N * (τ / (1 + τ)) * p(τ)`. -/
theorem integral_id_detachmentMeasure {τ : ℝ} (hτ : 0 < τ) (N : ℕ) :
    ∫ t : ℝ, t ∂(detachmentMeasure τ N) =
      (1 - singleTrialProb τ N) * τ - (N : ℝ) * (τ / (1 + τ)) * singleTrialProb τ N := by
  rw [detachmentMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
    (measurable_detachmentDensity τ N).aemeasurable
    (ae_of_all _ (detachmentDensity_nonneg hτ.le N))]
  have hcompl : ∀ t ∉ Set.Ioi (0 : ℝ), detachmentDensity τ N t • t = 0 := fun t ht ↦ by
    rw [detachmentDensity_of_nonpos (not_lt.mp ht), zero_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), detachmentDensity τ N t • t =
      τ⁻¹ * ∫ t in Set.Ioi (0 : ℝ), ∑ k ∈ Finset.range N, t * constantRateKprState τ k t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [smul_eq_mul, detachmentDensity_of_pos ht, mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ t
  have hint_k : ∀ k : ℕ, IntegrableOn (fun t : ℝ ↦ t * constantRateKprState τ k t) (Set.Ioi 0) :=
    fun k ↦ by
      have hkpos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hrate : 0 < (1 + τ) / τ := by positivity
      have hgam : Integrable (fun t : ℝ ↦ t ^ 1) (gammaMeasure (k + 1 : ℕ) ((1 + τ) / τ)) :=
        TauCeti.Probability.integrable_pow_gammaMeasure hkpos hrate 1
      rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi hkpos hrate] at hgam
      refine IntegrableOn.congr_fun (hgam.const_mul (singleTrialProb τ (k + 1)))
        (fun t ht ↦ ?_) measurableSet_Ioi
      have hst := constantRateKprState_last_eq_singleTrialProb_mul_gammaPDFReal
        (Nat.succ_pos k) hτ (le_of_lt ht)
      rw [Nat.succ_sub_one, TauCeti.Probability.gammaPDFReal_of_nonneg (le_of_lt ht)] at hst
      simp only [smul_eq_mul, pow_one]
      rw [hst]; ring
  have heval_k : ∀ k : ℕ, ∫ t in Set.Ioi (0 : ℝ), t * constantRateKprState τ k t =
      singleTrialProb τ (k + 1) * (((k + 1 : ℕ) : ℝ) / ((1 + τ) / τ)) := fun k ↦ by
    have hkpos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hrate : 0 < (1 + τ) / τ := by positivity
    have hgam_mean := TauCeti.Probability.integral_id_gammaMeasure hkpos hrate
    rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hkpos hrate] at hgam_mean
    have hcongr_k : ∫ t in Set.Ioi (0 : ℝ), t * constantRateKprState τ k t =
        singleTrialProb τ (k + 1) *
          ∫ t in Set.Ioi (0 : ℝ),
            (((1 + τ) / τ) ^ ((k + 1 : ℕ) : ℝ) / Real.Gamma ((k + 1 : ℕ) : ℝ) *
              t ^ (((k + 1 : ℕ) : ℝ) - 1) * Real.exp (-((1 + τ) / τ * t))) • t := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have hst := constantRateKprState_last_eq_singleTrialProb_mul_gammaPDFReal
        (Nat.succ_pos k) hτ (le_of_lt ht)
      rw [Nat.succ_sub_one, TauCeti.Probability.gammaPDFReal_of_nonneg (le_of_lt ht)] at hst
      rw [hst, smul_eq_mul]; ring
    rw [hcongr_k, hgam_mean]
  rw [hcongr, integral_finsetSum _ (fun k _ ↦ hint_k k)]
  simp_rw [heval_k]
  have hsum_eq : ∀ n : ℕ, τ⁻¹ * ∑ k ∈ Finset.range n,
      singleTrialProb τ (k + 1) * (((k + 1 : ℕ) : ℝ) / ((1 + τ) / τ)) =
      (1 - singleTrialProb τ n) * τ - (n : ℝ) * (τ / (1 + τ)) * singleTrialProb τ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have h1τ : 1 + τ ≠ 0 := by linarith
      simp only [singleTrialProb_def, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp [hτ.ne', h1τ]; ring
  exact hsum_eq N

/-- Second-moment upper bound `∫ t, t^2 ∂(detachmentMeasure τ N) ≤ 2 * τ^2` for `τ > 0`. -/
theorem integral_sq_detachmentMeasure_le {τ : ℝ} (hτ : 0 < τ) (N : ℕ) :
    ∫ t : ℝ, t ^ 2 ∂(detachmentMeasure τ N) ≤ 2 * τ ^ 2 := by
  rw [detachmentMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
    (measurable_detachmentDensity τ N).aemeasurable
    (ae_of_all _ (detachmentDensity_nonneg hτ.le N))]
  have hsq_gam : ∫ t : ℝ, t ^ 2 ∂(gammaMeasure 1 τ⁻¹) = 2 * τ ^ 2 := by
    rw [TauCeti.Probability.integral_sq_gammaMeasure one_pos (inv_pos.mpr hτ)]
    field_simp [hτ.ne']; ring
  rw [← hsq_gam, TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi one_pos (inv_pos.mpr hτ)]
  have hcompl : ∀ t ∉ Set.Ioi (0 : ℝ), detachmentDensity τ N t • t ^ 2 = 0 := fun t ht ↦ by
    rw [detachmentDensity_of_nonpos (not_lt.mp ht), zero_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  have hint_l : IntegrableOn (fun t : ℝ ↦ detachmentDensity τ N t • t ^ 2) (Set.Ioi 0) :=
    ((integrable_pow_mul_detachmentDensity hτ N 2).congr
      (ae_of_all _ fun t ↦ by simp [smul_eq_mul, mul_comm])).integrableOn
  have hint_r : IntegrableOn (fun t : ℝ ↦
      (τ⁻¹ ^ (1 : ℝ) / Real.Gamma 1 * t ^ ((1 : ℝ) - 1) * Real.exp (-(τ⁻¹ * t))) • t ^ 2)
      (Set.Ioi 0) := by
    have h := TauCeti.Probability.integrable_pow_gammaMeasure one_pos (inv_pos.mpr hτ) 2
    rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi one_pos (inv_pos.mpr hτ)]
      at h
    exact h
  refine setIntegral_mono_on hint_l hint_r measurableSet_Ioi fun t ht ↦ ?_
  rw [smul_eq_mul, smul_eq_mul]
  simp only [Real.Gamma_one, div_one, Real.rpow_one, sub_self, Real.rpow_zero, mul_one]
  rw [show -(τ⁻¹ * t) = -(t / τ) by ring]
  exact mul_le_mul_of_nonneg_right (detachmentDensity_le_inv_mul_exp hτ N ht) (sq_nonneg t)

private lemma convPower_moments {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h1 : Integrable id μ) (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) :
    ∀ m : ℕ,
      Integrable id (μ.convolutionPower m) ∧
      Integrable (fun x : ℝ ↦ x ^ 2) (μ.convolutionPower m) ∧
      (μ.convolutionPower m).real Set.univ = (μ.real Set.univ) ^ m ∧
      ∫ x : ℝ, x ∂(μ.convolutionPower m) = (m : ℝ) * (μ.real Set.univ) ^ (m - 1) * ∫ x : ℝ, x ∂μ ∧
      ∫ x : ℝ, x ^ 2 ∂(μ.convolutionPower m) =
        (m : ℝ) * (μ.real Set.univ) ^ (m - 1) * (∫ x : ℝ, x ^ 2 ∂μ) +
        ((m : ℝ) * ((m : ℝ) - 1)) * (μ.real Set.univ) ^ (m - 2) * (∫ x : ℝ, x ∂μ) ^ 2 := by
  intro m
  have h0 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ := integrable_const 1
  induction m with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Measure.convolutionPower_zero]; exact integrable_dirac (by norm_num)
    · rw [Measure.convolutionPower_zero]; exact integrable_dirac (by norm_num)
    · simp [Measure.convolutionPower_zero]
    · simp [Measure.convolutionPower_zero]
    · simp [Measure.convolutionPower_zero]
  | succ m ih =>
    rcases ih with ⟨ih1, ih2, ihu, ihm1, ihm2⟩
    let ν := μ.convolutionPower m
    have : IsFiniteMeasure ν := isFiniteMeasure_convPower_aux m
    have hf1 : Integrable (fun p : ℝ × ℝ ↦ p.1) (ν.prod μ) :=
      (ih1.mul_prod h0).congr (ae_of_all _ fun p ↦ mul_one p.1)
    have hf2 : Integrable (fun p : ℝ × ℝ ↦ p.2) (ν.prod μ) :=
      ((integrable_const (1 : ℝ)).mul_prod h1).congr (ae_of_all _ fun p ↦ one_mul p.2)
    have hf1_sq : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) (ν.prod μ) :=
      (ih2.mul_prod h0).congr (ae_of_all _ fun p ↦ mul_one (p.1 ^ 2))
    have hf2_sq : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) (ν.prod μ) :=
      ((integrable_const (1 : ℝ)).mul_prod h2).congr (ae_of_all _ fun p ↦ one_mul (p.2 ^ 2))
    have hf12 : Integrable (fun p : ℝ × ℝ ↦ 2 * (p.1 * p.2)) (ν.prod μ) :=
      (ih1.mul_prod h1).const_mul 2
    have hsum1 : Integrable (fun p : ℝ × ℝ ↦ p.1 + p.2) (ν.prod μ) := hf1.add hf2
    have hsum2 : Integrable (fun p : ℝ × ℝ ↦ (p.1 + p.2) ^ 2) (ν.prod μ) :=
      ((hf1_sq.add hf12).add hf2_sq).congr (ae_of_all _ fun p ↦ by
        simp only [Pi.add_apply]; ring)
    have hint1 : Integrable id (μ.convolutionPower (m + 1)) := by
      rw [Measure.convolutionPower_succ, Measure.conv]
      exact (integrable_map_measure (by fun_prop) measurable_add.aemeasurable).mpr hsum1
    have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) (μ.convolutionPower (m + 1)) := by
      rw [Measure.convolutionPower_succ, Measure.conv]
      exact (integrable_map_measure (by fun_prop) measurable_add.aemeasurable).mpr hsum2
    have hu : (μ.convolutionPower (m + 1)).real Set.univ = (μ.real Set.univ) ^ (m + 1) := by
      rw [Measure.convolutionPower_succ, measureReal_def, Measure.conv,
        Measure.map_apply measurable_add .univ, Set.preimage_univ, ← Set.univ_prod_univ,
        Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ihu,
        pow_succ]
    have hm1 : ∫ x : ℝ, x ∂(μ.convolutionPower (m + 1)) =
        ((m + 1 : ℕ) : ℝ) * (μ.real Set.univ) ^ m * ∫ x : ℝ, x ∂μ := by
      rw [Measure.convolutionPower_succ,
        integral_conv (by rwa [← Measure.convolutionPower_succ]), ← integral_prod _ hsum1,
        integral_add hf1 hf2]
      have hi1 : ∫ p : ℝ × ℝ, p.1 ∂(ν.prod μ) = (∫ x, x ∂ν) * μ.real Set.univ := by
        simpa [integral_const, smul_eq_mul] using integral_prod_mul (μ := ν) (ν := μ) id (fun _ ↦ 1)
      have hi2 : ∫ p : ℝ × ℝ, p.2 ∂(ν.prod μ) = ν.real Set.univ * ∫ x, x ∂μ := by
        simpa [integral_const, smul_eq_mul] using integral_prod_mul (μ := ν) (ν := μ) (fun _ ↦ 1) id
      rw [hi1, hi2, ihu, ihm1]
      cases m with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [pow_succ]; ring
    have hm2 : ∫ x : ℝ, x ^ 2 ∂(μ.convolutionPower (m + 1)) =
        ((m + 1 : ℕ) : ℝ) * (μ.real Set.univ) ^ m * (∫ x : ℝ, x ^ 2 ∂μ) +
        (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1)) * (μ.real Set.univ) ^ (m - 1) *
          (∫ x : ℝ, x ∂μ) ^ 2 := by
      rw [Measure.convolutionPower_succ,
        integral_conv (by rwa [← Measure.convolutionPower_succ]), ← integral_prod _ hsum2]
      have hpoly : ∫ p : ℝ × ℝ, (p.1 + p.2) ^ 2 ∂(ν.prod μ) =
          ∫ p : ℝ × ℝ, (p.1 ^ 2 + 2 * (p.1 * p.2) + p.2 ^ 2) ∂(ν.prod μ) :=
        integral_congr_ae (ae_of_all _ fun p ↦ by ring)
      rw [hpoly,
        integral_add (f := fun p : ℝ × ℝ ↦ p.1 ^ 2 + 2 * (p.1 * p.2))
          (g := fun p : ℝ × ℝ ↦ p.2 ^ 2) (hf1_sq.add hf12) hf2_sq,
        integral_add (f := fun p : ℝ × ℝ ↦ p.1 ^ 2)
          (g := fun p : ℝ × ℝ ↦ 2 * (p.1 * p.2)) hf1_sq hf12,
        integral_const_mul]
      have hsq1 : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂(ν.prod μ) = (∫ x, x ^ 2 ∂ν) * μ.real Set.univ := by
        simpa [integral_const, smul_eq_mul] using
          integral_prod_mul (μ := ν) (ν := μ) (fun x ↦ x ^ 2) (fun _ ↦ 1)
      have hsq2 : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂(ν.prod μ) = ν.real Set.univ * ∫ x, x ^ 2 ∂μ := by
        simpa [integral_const, smul_eq_mul] using
          integral_prod_mul (μ := ν) (ν := μ) (fun _ ↦ 1) (fun y ↦ y ^ 2)
      have hcross : ∫ p : ℝ × ℝ, p.1 * p.2 ∂(ν.prod μ) = (∫ x, x ∂ν) * (∫ x, x ∂μ) :=
        integral_prod_mul (μ := ν) (ν := μ) id id
      rw [hsq1, hsq2, hcross, ihu, ihm1, ihm2]
      cases m with
      | zero => simp
      | succ m =>
        cases m with
        | zero => simp; ring
        | succ m =>
          rw [show m + 1 + 1 - 2 = m by omega, show m + 1 + 1 - 1 = m + 1 by omega]
          simp only [Nat.cast_add, Nat.cast_one]
          rw [pow_succ (μ.real Set.univ) (m + 1), pow_succ (μ.real Set.univ) m]
          ring
    exact ⟨hint1, hint2, hu, hm1, hm2⟩

/-- Chebyshev second-moment bound for `detachmentScaledSumMeasure τ N M`:
`∫ (y - 1)^2 ∂S_N ≤ 2 * N * p(τ) + 2 / M` for `τ > 0` and `M ≥ 1`. -/
theorem integral_sub_one_sq_detachmentScaledSumMeasure_le {τ : ℝ} (hτ : 0 < τ) (N : ℕ) {M : ℕ}
    (hM : 1 ≤ M) :
    ∫ y : ℝ, (y - 1) ^ 2 ∂(detachmentScaledSumMeasure τ N M) ≤
      2 * (N : ℝ) * singleTrialProb τ N + 2 / (M : ℝ) := by
  have : IsFiniteMeasure (detachmentMeasure τ N) := isFiniteMeasure_detachmentMeasure hτ N
  have h1 : Integrable id (detachmentMeasure τ N) := by
    rw [detachmentMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_detachmentDensity τ N).aemeasurable
      (ae_of_all _ (detachmentDensity_nonneg hτ.le N))]
    simpa [id, smul_eq_mul, mul_comm] using integrable_pow_mul_detachmentDensity hτ N 1
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (detachmentMeasure τ N) := by
    rw [detachmentMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_detachmentDensity τ N).aemeasurable
      (ae_of_all _ (detachmentDensity_nonneg hτ.le N))]
    simpa [smul_eq_mul, mul_comm] using integrable_pow_mul_detachmentDensity hτ N 2
  rcases convPower_moments h1 h2 M with ⟨hM1, hM2, hMu, hMm1, hMm2⟩
  let c : ℝ := τ * (M : ℝ)
  have hc_pos : 0 < c := mul_pos hτ (Nat.cast_pos.mpr hM)
  rw [detachmentScaledSumMeasure_def, integral_map (by fun_prop) (by fun_prop)]
  have hpoly : ∫ x : ℝ, (x / c - 1) ^ 2 ∂((detachmentMeasure τ N).convolutionPower M) =
      c⁻¹ ^ 2 * (∫ x : ℝ, x ^ 2 ∂((detachmentMeasure τ N).convolutionPower M)) -
      2 * c⁻¹ * (∫ x : ℝ, x ∂((detachmentMeasure τ N).convolutionPower M)) +
      ((detachmentMeasure τ N).convolutionPower M).real Set.univ := by
    have : IsFiniteMeasure ((detachmentMeasure τ N).convolutionPower M) :=
      isFiniteMeasure_convPower_aux M
    have hsq : Integrable (fun x : ℝ ↦ c⁻¹ ^ 2 * x ^ 2)
        ((detachmentMeasure τ N).convolutionPower M) := hM2.const_mul (c⁻¹ ^ 2)
    have hlin : Integrable (fun x : ℝ ↦ 2 * c⁻¹ * x)
        ((detachmentMeasure τ N).convolutionPower M) := hM1.const_mul (2 * c⁻¹)
    have hsplit : (fun x : ℝ ↦ (x / c - 1) ^ 2) =
        fun x : ℝ ↦ (c⁻¹ ^ 2 * x ^ 2 - 2 * c⁻¹ * x) + 1 := funext fun x ↦ by
      rw [div_eq_mul_inv]; ring
    rw [hsplit,
      integral_add (f := fun x : ℝ ↦ c⁻¹ ^ 2 * x ^ 2 - 2 * c⁻¹ * x) (g := fun _ ↦ (1 : ℝ))
        (hsq.sub hlin) (integrable_const 1),
      integral_sub (f := fun x : ℝ ↦ c⁻¹ ^ 2 * x ^ 2) (g := fun x : ℝ ↦ 2 * c⁻¹ * x) hsq hlin,
      integral_const_mul, integral_const_mul, integral_const, smul_eq_mul, mul_one]
  rw [hpoly, hMu, hMm1, hMm2]
  set a : ℝ := (detachmentMeasure τ N).real Set.univ
  have ha_eq : a = 1 - singleTrialProb τ N := by
    rw [show a = (detachmentMeasure τ N).real Set.univ from rfl, measureReal_def,
      detachmentMeasure_univ hτ N,
      ENNReal.toReal_ofReal (by linarith [singleTrialProb_le_one hτ.le N])]
  have hp_nn : 0 ≤ singleTrialProb τ N := singleTrialProb_nonneg hτ.le N
  have hp_le : singleTrialProb τ N ≤ 1 := singleTrialProb_le_one hτ.le N
  have ha_nn : 0 ≤ a := by rw [ha_eq]; linarith
  have ha_le : a ≤ 1 := by rw [ha_eq]; linarith
  have hm1_nn : 0 ≤ ∫ x : ℝ, x ∂(detachmentMeasure τ N) := by
    rw [detachmentMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
      (measurable_detachmentDensity τ N).aemeasurable
      (ae_of_all _ (detachmentDensity_nonneg hτ.le N))]
    refine integral_nonneg fun t ↦ ?_
    by_cases ht : 0 ≤ t
    · exact mul_nonneg (detachmentDensity_nonneg hτ.le N t) ht
    · simp [detachmentDensity_of_nonpos (not_le.mp ht).le]
  have hm1_eq := integral_id_detachmentMeasure hτ N
  rw [← ha_eq] at hm1_eq
  have hm1_le : ∫ x : ℝ, x ∂(detachmentMeasure τ N) ≤ a * τ := by
    rw [hm1_eq]
    have hsub : 0 ≤ (N : ℝ) * (τ / (1 + τ)) * singleTrialProb τ N := by positivity
    linarith
  have hm1_sq : (∫ x : ℝ, x ∂(detachmentMeasure τ N)) ^ 2 ≤ (a * τ) ^ 2 := by nlinarith
  have hm2_le := integral_sq_detachmentMeasure_le hτ N
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hquad_le : c⁻¹ ^ 2 * (((M : ℝ) * ((M : ℝ) - 1)) * a ^ (M - 2) *
      (∫ x : ℝ, x ∂(detachmentMeasure τ N)) ^ 2) ≤ a ^ M := by
    cases M with
    | zero => omega
    | succ m =>
      cases m with
      | zero => norm_num; exact ha_nn
      | succ m =>
        have hratio : ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) /
            ((m + 2 : ℕ) : ℝ) ^ 2 ≤ 1 := by
          have hpos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) ^ 2 := by positivity
          rw [div_le_one hpos]
          nlinarith
        have hm1_nn : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
        have hcoeff_nn : 0 ≤ ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * a ^ m :=
          mul_nonneg (mul_nonneg (by positivity) hm1_nn) (pow_nonneg ha_nn m)
        have hstep1 : c⁻¹ ^ 2 * (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * a ^ m *
            (∫ x : ℝ, x ∂(detachmentMeasure τ N)) ^ 2) ≤
            c⁻¹ ^ 2 * (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * a ^ m * (a * τ) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm1_sq hcoeff_nn) (sq_nonneg c⁻¹)
        have hstep2 : c⁻¹ ^ 2 * (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * a ^ m *
            (a * τ) ^ 2) = (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) /
            ((m + 2 : ℕ) : ℝ) ^ 2) * a ^ (m + 2) := by
          dsimp only [c]; rw [pow_succ, pow_succ]; field_simp [hτ.ne']; ring
        refine hstep1.trans ?_
        rw [hstep2]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hratio (pow_nonneg ha_nn (m + 2))
  have hterm1_le : c⁻¹ ^ 2 * ((M : ℝ) * a ^ (M - 1) * ∫ x : ℝ, x ^ 2 ∂(detachmentMeasure τ N)) ≤
      2 / (M : ℝ) := by
    have ha_pow : a ^ (M - 1) ≤ 1 := pow_le_one₀ ha_nn ha_le
    calc c⁻¹ ^ 2 * ((M : ℝ) * a ^ (M - 1) * ∫ x : ℝ, x ^ 2 ∂(detachmentMeasure τ N))
        ≤ c⁻¹ ^ 2 * ((M : ℝ) * 1 * (2 * τ ^ 2)) := by gcongr
      _ = 2 / (M : ℝ) := by dsimp only [c]; field_simp [hτ.ne', hMpos.ne']
  have hlin_le : - (2 * c⁻¹ * ((M : ℝ) * a ^ (M - 1) * ∫ x : ℝ, x ∂(detachmentMeasure τ N))) ≤
      - (2 * a ^ M) + 2 * (N : ℝ) * singleTrialProb τ N := by
    rw [hm1_eq]
    have hM1 : M - 1 + 1 = M := Nat.sub_add_cancel hM
    have hpowM : a ^ (M - 1) * a = a ^ M := by rw [← pow_succ, hM1]
    have heq : 2 * c⁻¹ * ((M : ℝ) * a ^ (M - 1) *
        (a * τ - (N : ℝ) * (τ / (1 + τ)) * singleTrialProb τ N)) =
        2 * a ^ M - 2 * a ^ (M - 1) * ((N : ℝ) * (1 + τ)⁻¹ * singleTrialProb τ N) := by
      dsimp only [c]
      have h1τ : 1 + τ ≠ 0 := by linarith
      field_simp [hτ.ne', hMpos.ne', h1τ]
      rw [← hpowM]; ring
    rw [heq]
    have hle1 : a ^ (M - 1) * ((N : ℝ) * (1 + τ)⁻¹ * singleTrialProb τ N) ≤
        1 * ((N : ℝ) * 1 * singleTrialProb τ N) := by
      have h1τ : (1 + τ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      gcongr; exact pow_le_one₀ ha_nn ha_le
    linarith
  calc c⁻¹ ^ 2 * ((M : ℝ) * a ^ (M - 1) * ∫ x : ℝ, x ^ 2 ∂(detachmentMeasure τ N) +
        (M : ℝ) * ((M : ℝ) - 1) * a ^ (M - 2) * (∫ x : ℝ, x ∂(detachmentMeasure τ N)) ^ 2) -
        2 * c⁻¹ * ((M : ℝ) * a ^ (M - 1) * ∫ x : ℝ, x ∂(detachmentMeasure τ N)) + a ^ M
      = c⁻¹ ^ 2 * ((M : ℝ) * a ^ (M - 1) * ∫ x : ℝ, x ^ 2 ∂(detachmentMeasure τ N)) +
        c⁻¹ ^ 2 * ((M : ℝ) * ((M : ℝ) - 1) * a ^ (M - 2) *
          (∫ x : ℝ, x ∂(detachmentMeasure τ N)) ^ 2) -
        2 * c⁻¹ * ((M : ℝ) * a ^ (M - 1) * ∫ x : ℝ, x ∂(detachmentMeasure τ N)) + a ^ M := by ring
    _ ≤ 2 / (M : ℝ) + a ^ M + (- (2 * a ^ M) + 2 * (N : ℝ) * singleTrialProb τ N) + a ^ M := by
        linarith [hterm1_le, hquad_le, hlin_le]
    _ = 2 * (N : ℝ) * singleTrialProb τ N + 2 / (M : ℝ) := by ring

/-- Chebyshev tail bound for `detachmentScaledSumMeasure τ N M`:
`S_N.real {y | ε ≤ |y - 1|} ≤ (2 * N * p(τ) + 2 / M) / ε^2`. -/
theorem detachmentScaledSumMeasure_real_abs_sub_one_ge_le {τ : ℝ} (hτ : 0 < τ) (N : ℕ) {M : ℕ}
    (hM : 1 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    (detachmentScaledSumMeasure τ N M).real {y : ℝ | ε ≤ |y - 1|} ≤
      (2 * (N : ℝ) * singleTrialProb τ N + 2 / (M : ℝ)) / ε ^ 2 := by
  have hint_sq : Integrable (fun y : ℝ ↦ (y - 1) ^ 2) (detachmentScaledSumMeasure τ N M) := by
    have : IsFiniteMeasure (detachmentMeasure τ N) := isFiniteMeasure_detachmentMeasure hτ N
    have h1 : Integrable id (detachmentMeasure τ N) := by
      rw [detachmentMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
        (measurable_detachmentDensity τ N).aemeasurable
        (ae_of_all _ (detachmentDensity_nonneg hτ.le N))]
      simpa [id, smul_eq_mul, mul_comm] using integrable_pow_mul_detachmentDensity hτ N 1
    have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (detachmentMeasure τ N) := by
      rw [detachmentMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
        (measurable_detachmentDensity τ N).aemeasurable
        (ae_of_all _ (detachmentDensity_nonneg hτ.le N))]
      simpa [smul_eq_mul, mul_comm] using integrable_pow_mul_detachmentDensity hτ N 2
    rcases convPower_moments h1 h2 M with ⟨hM1, hM2, -, -, -⟩
    have : IsFiniteMeasure ((detachmentMeasure τ N).convolutionPower M) :=
      isFiniteMeasure_convPower_aux M
    rw [detachmentScaledSumMeasure_def, integrable_map_measure (by fun_prop) (by fun_prop)]
    have hcomb : Integrable (fun x : ℝ ↦
        (τ * (M : ℝ))⁻¹ ^ 2 * x ^ 2 - 2 * (τ * (M : ℝ))⁻¹ * x + 1)
        ((detachmentMeasure τ N).convolutionPower M) :=
      ((hM2.const_mul _).sub (hM1.const_mul _)).add (integrable_const 1)
    refine hcomb.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [div_eq_mul_inv]; ring
  have hmk := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun y ↦ sq_nonneg (y - 1)) hint_sq (ε ^ 2)
  have hsub : {y : ℝ | ε ≤ |y - 1|} ⊆ {y : ℝ | ε ^ 2 ≤ (y - 1) ^ 2} := fun y hy ↦ by
    simp only [Set.mem_ofPred_eq] at hy ⊢
    rw [← sq_abs (y - 1)]
    exact pow_le_pow_left₀ hε.le hy 2
  have : IsFiniteMeasure (detachmentScaledSumMeasure τ N M) :=
    isFiniteMeasure_detachmentScaledSumMeasure hτ N M
  have hmono : (detachmentScaledSumMeasure τ N M).real {y : ℝ | ε ≤ |y - 1|} ≤
      (detachmentScaledSumMeasure τ N M).real {y : ℝ | ε ^ 2 ≤ (y - 1) ^ 2} :=
    measureReal_mono hsub (measure_ne_top _ _)
  have hmul : ε ^ 2 * (detachmentScaledSumMeasure τ N M).real {y : ℝ | ε ≤ |y - 1|} ≤
      2 * (N : ℝ) * singleTrialProb τ N + 2 / (M : ℝ) := by
    calc ε ^ 2 * (detachmentScaledSumMeasure τ N M).real {y : ℝ | ε ≤ |y - 1|}
        ≤ ε ^ 2 * (detachmentScaledSumMeasure τ N M).real {y : ℝ | ε ^ 2 ≤ (y - 1) ^ 2} :=
          mul_le_mul_of_nonneg_left hmono (sq_nonneg ε)
      _ ≤ ∫ y : ℝ, (y - 1) ^ 2 ∂(detachmentScaledSumMeasure τ N M) := hmk
      _ ≤ 2 * (N : ℝ) * singleTrialProb τ N + 2 / (M : ℝ) :=
          integral_sub_one_sq_detachmentScaledSumMeasure_le hτ N hM
  exact (le_div_iff₀' (sq_pos_of_pos hε)).mpr hmul

end Papers.arxiv_2405_10580
