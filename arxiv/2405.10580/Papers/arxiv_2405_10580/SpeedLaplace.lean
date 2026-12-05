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

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import Papers.arxiv_2405_10580.SingleTrial

import PaperLib.Analysis.Convolution.Titchmarsh.InitialZero
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.CharFun
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Multi-Trial Response-Time Measures and Laplace Transforms

This module formalizes the causal-convolution construction and exact Laplace transforms of the
multi-trial KPR response-time distribution from Section 7.2 of Eugenia Franco and Juan J. L.
Velázquez, "A stochastic version of the Hopfield-Ninio kinetic proofreading model"
(`arXiv:2405.10580`, DOI `10.1137/24m1664861`), under standard Lean axioms:

1. Detachment and response-rate densities `detachmentDensity` (`s(t)`) and `responseRateDensity`
   (`r(t)`), their measures `detachmentMeasure` and `responseRateMeasure`, iterated causal
   convolutions `iterPosConv`, the conditional multi-trial response-time density
   `multiTrialResponseDensity` (`Ψ_M(t)`), and the probability measure
   `multiTrialResponseTimeMeasure` (`multiTrialResponseTimeProbMeasure`).
2. Exact Laplace transforms `detachmentLaplace` and `multiTrialResponseLaplace` on the sharp
   half-plane `-(1 + τ⁻¹) < Re z` (away from the removable singularities `z = -τ⁻¹` and
   `ŝ(z) = 1`, where explicit continuous values are also proved), matching `\eqref{hat s}` and
   `\eqref{laplace psi_M}`.
3. Compiling counterexamples showing that literal `\eqref{hat s}` and `\eqref{laplace psi_M}`
   fail for `Re z ≤ -(1 + τ⁻¹)` (divergent integrals) and at `z = -τ⁻¹` / `ŝ(z) = 1`.

## Main declarations

* `Papers.arxiv_2405_10580.detachmentDensity`,
  `Papers.arxiv_2405_10580.responseRateDensity`,
  `Papers.arxiv_2405_10580.detachmentMeasure`,
  `Papers.arxiv_2405_10580.responseRateMeasure`,
  `Papers.arxiv_2405_10580.iterPosConv`,
  `Papers.arxiv_2405_10580.multiTrialResponseDensity`,
  `Papers.arxiv_2405_10580.multiTrialResponseTimeMeasure`,
  `Papers.arxiv_2405_10580.multiTrialResponseTimeMeasure_eq_withDensity`,
  `Papers.arxiv_2405_10580.isProbabilityMeasure_multiTrialResponseTimeMeasure`,
  `Papers.arxiv_2405_10580.multiTrialResponseTimeProbMeasure`.
* `Papers.arxiv_2405_10580.detachmentLaplace`,
  `Papers.arxiv_2405_10580.detachmentLaplace_eq`,
  `Papers.arxiv_2405_10580.detachmentLaplace_at_neg_inv`,
  `Papers.arxiv_2405_10580.detachmentLaplace_zero`,
  `Papers.arxiv_2405_10580.norm_detachmentLaplace_le`,
  `Papers.arxiv_2405_10580.multiTrialResponseLaplace`,
  `Papers.arxiv_2405_10580.multiTrialResponseLaplace_eq`,
  `Papers.arxiv_2405_10580.multiTrialResponseLaplace_of_detachmentLaplace_eq_one`,
  `Papers.arxiv_2405_10580.detachmentLaplace_literal_erratum`,
  `Papers.arxiv_2405_10580.multiTrialResponseLaplace_literal_erratum`.

## Source correspondence & scope

Compiled source: `arXiv:2405.10580` (`main.tex`, Section
`\label{sec:time M exp}`):
* `\eqref{eq:s}`: `detachmentDensity`, `responseRateDensity`.
* `\eqref{psi_M}`: `iterPosConv`, `multiTrialResponseDensity`, `multiTrialResponseTimeMeasure`,
  `multiTrialResponseTimeMeasure_eq_withDensity`.
* `\label{laplace psi_M}` and `\eqref{hat s}`: `detachmentLaplace_eq` (`-(1 + τ⁻¹) < Re z`,
  `z ≠ -τ⁻¹`), `detachmentLaplace_at_neg_inv`, `multiTrialResponseLaplace_eq`
  (`-(1 + τ⁻¹) < Re z`, `ŝ(z) ≠ 1`), `multiTrialResponseLaplace_of_detachmentLaplace_eq_one`.
  Literal `z ∈ ℂ` counterexamples are proved in `detachmentLaplace_literal_erratum` and
  `multiTrialResponseLaplace_literal_erratum`.
-/

@[expose] public section

namespace Papers.arxiv_2405_10580

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology ENNReal Convolution

/-! ### Private convolution, measure, and Gamma-Laplace helpers -/

private lemma complex_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ≠ 0 :=
  fun h ↦ hz.ne' (by simp [h])

private lemma integrable_posConv_of_nonpos {f g : ℝ → ℝ}
    (hf_m : Measurable f) (hg_m : Measurable g)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    (hf_np : ∀ t ≤ 0, f t = 0) (hg_np : ∀ t ≤ 0, g t = 0) :
    Measurable (posConvolution f g (ContinuousLinearMap.mul ℝ ℝ) volume) ∧
      Integrable (posConvolution f g (ContinuousLinearMap.mul ℝ ℝ) volume) volume := by
  have heq := MeasureTheory.posConvolution_mul_eq_convolution_of_nonpos hf_np hg_np
  have hmeas_prod : StronglyMeasurable fun p : ℝ × ℝ ↦ f p.2 * g (p.1 - p.2) :=
    ((hf_m.comp measurable_snd).mul
      (hg_m.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable
  have hmeas_conv : Measurable (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) :=
    hmeas_prod.integral_prod_right'.measurable
  have hint_conv : Integrable (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) volume :=
    hf_int.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hg_int
  rw [← heq] at hmeas_conv hint_conv
  exact ⟨hmeas_conv, hint_conv⟩

private lemma conv_withDensity_ofReal_posConv {f g : ℝ → ℝ}
    (hf_m : Measurable f) (hg_m : Measurable g)
    (hf_nn : ∀ t, 0 ≤ f t) (hg_nn : ∀ t, 0 ≤ g t)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    (hf_np : ∀ t ≤ 0, f t = 0) (hg_np : ∀ t ≤ 0, g t = 0) :
    volume.withDensity (fun t ↦ ENNReal.ofReal (f t)) ∗
        volume.withDensity (fun t ↦ ENNReal.ofReal (g t)) =
      volume.withDensity (fun t ↦
        ENNReal.ofReal (posConvolution f g (ContinuousLinearMap.mul ℝ ℝ) volume t)) := by
  rw [conv_withDensity_eq_lconvolution hf_m.ennreal_ofReal hg_m.ennreal_ofReal]
  refine withDensity_congr_ae ?_
  have heq := MeasureTheory.posConvolution_mul_eq_convolution_of_nonpos hf_np hg_np
  filter_upwards [hf_int.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hg_int] with x hx
  rw [heq, lconvolution_def, convolution_mul]
  have hint : Integrable (fun t ↦ f t * g (x - t)) volume := hx.integrable
  have hnn : ∀ᵐ t ∂volume, 0 ≤ f t * g (x - t) :=
    ae_of_all _ fun t ↦ mul_nonneg (hf_nn t) (hg_nn (x - t))
  rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
  refine lintegral_congr fun t ↦ ?_
  rw [ENNReal.ofReal_mul (hf_nn t), neg_add_eq_sub]

private lemma ae_nonneg_withDensity_ofReal_of_nonpos {f : ℝ → ℝ} (hf_m : Measurable f)
    (hf_np : ∀ t ≤ 0, f t = 0) :
    ∀ᵐ t ∂volume.withDensity (fun x ↦ ENNReal.ofReal (f x)), 0 ≤ t := by
  rw [ae_withDensity_iff hf_m.ennreal_ofReal]
  filter_upwards with t ht
  by_contra! hlt
  exact ht (by rw [hf_np t hlt.le, ENNReal.ofReal_zero])

private lemma integrable_exp_neg_mul_of_ae_nonneg {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ t ∂μ, 0 ≤ t) {z : ℂ} (hz : 0 ≤ z.re) :
    Integrable (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ)))) μ := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [hμ] with t ht
  rw [Complex.norm_exp]
  have hre : (-(z * (t : ℂ))).re = -(z.re * t) := by simp
  rw [hre]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hz ht))

private lemma ae_nonneg_conv {μ ν : Measure ℝ} [SFinite ν]
    (hμ : ∀ᵐ t ∂μ, 0 ≤ t) (hν : ∀ᵐ t ∂ν, 0 ≤ t) :
    ∀ᵐ t ∂(μ ∗ ν), 0 ≤ t := by
  rw [Measure.conv, ae_map_iff measurable_add.aemeasurable measurableSet_Ici]
  have hmem : ∀ᵐ p : ℝ × ℝ ∂(μ.prod ν),
      p ∈ {q : ℝ × ℝ | 0 ≤ q.1 + q.2} := by
    rw [MeasureTheory.Measure.ae_prod_iff_ae_ae (by measurability)]
    filter_upwards [hμ] with x hx
    filter_upwards [hν] with y hy
    exact add_nonneg hx hy
  exact hmem

private lemma integrable_and_integral_exp_neg_mul_conv {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {z : ℂ}
    (hμ : Integrable (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ)))) μ)
    (hν : Integrable (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ)))) ν) :
    Integrable (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ)))) (μ ∗ ν) ∧
      ∫ t : ℝ, Complex.exp (-(z * (t : ℂ))) ∂(μ ∗ ν) =
        (∫ t : ℝ, Complex.exp (-(z * (t : ℂ))) ∂μ) *
          (∫ t : ℝ, Complex.exp (-(z * (t : ℂ))) ∂ν) := by
  have hmul : ∀ x y : ℝ, Complex.exp (-(z * ((x + y : ℝ) : ℂ))) =
      Complex.exp (-(z * (x : ℂ))) * Complex.exp (-(z * (y : ℂ))) := fun x y ↦ by
    push_cast; rw [← Complex.exp_add]; congr 1; ring
  have hint_prod : Integrable
      (fun p : ℝ × ℝ ↦ Complex.exp (-(z * ((p.1 + p.2 : ℝ) : ℂ)))) (μ.prod ν) :=
    (hμ.mul_prod hν).congr (ae_of_all _ fun p ↦ (hmul p.1 p.2).symm)
  have hint : Integrable (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ)))) (μ ∗ ν) := by
    rw [Measure.conv]
    exact (integrable_map_measure (by fun_prop) measurable_add.aemeasurable).mpr hint_prod
  refine ⟨hint, ?_⟩
  rw [integral_conv hint]
  simp_rw [hmul, integral_const_mul, integral_mul_const]

private lemma integrable_and_integral_exp_neg_mul_convolutionPower {μ : Measure ℝ}
    [IsFiniteMeasure μ] {z : ℂ}
    (hμ : Integrable (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ)))) μ) (j : ℕ) :
    Integrable (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ)))) (μ.convolutionPower j) ∧
      ∫ t : ℝ, Complex.exp (-(z * (t : ℂ))) ∂(μ.convolutionPower j) =
        (∫ t : ℝ, Complex.exp (-(z * (t : ℂ))) ∂μ) ^ j := by
  induction j with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [Measure.convolutionPower_zero]; exact integrable_dirac (by simp)
    · simp [Measure.convolutionPower_zero]
  | succ j ih =>
    rw [Measure.convolutionPower_succ]
    have hconv := integrable_and_integral_exp_neg_mul_conv ih.1 hμ
    exact ⟨hconv.1, by rw [hconv.2, ih.2, pow_succ]⟩

private lemma integral_withDensity_ofReal_exp_Ioi {f : ℝ → ℝ} (hf_m : Measurable f)
    (hf_nn : ∀ t, 0 ≤ f t) (hf_np : ∀ t ≤ 0, f t = 0) (g : ℝ → ℂ) :
    ∫ t : ℝ, g t ∂(volume.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      ∫ t in Set.Ioi (0 : ℝ), (f t : ℂ) * g t := by
  rw [TauCeti.Probability.integral_withDensity_ofReal hf_m.aemeasurable (ae_of_all _ hf_nn)]
  have hcompl : ∀ t ∉ Set.Ioi (0 : ℝ), f t • g t = 0 := fun t ht ↦ by
    rw [hf_np t (not_lt.mp ht), zero_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ Complex.real_smul

private lemma constantRateKprState_laplace {τ : ℝ} (hτ : 0 < τ) (k : ℕ) {z : ℂ}
    (hz : -(1 + τ⁻¹) < z.re) :
    IntegrableOn (fun t : ℝ ↦ (constantRateKprState τ k t : ℂ) *
        Complex.exp (-(z * (t : ℂ)))) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), (constantRateKprState τ k t : ℂ) *
        Complex.exp (-(z * (t : ℂ))) = (1 + z + ((τ⁻¹ : ℝ) : ℂ))⁻¹ ^ (k + 1) := by
  let a : ℝ := ((k + 1 : ℕ) : ℝ)
  have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
  have hkpos : 0 < a := Nat.cast_pos.mpr hk1
  have hrate : 0 < (1 + τ) / τ := by positivity
  have hrate_eq : (1 + τ) / τ = 1 + τ⁻¹ := by field_simp [hτ.ne']; ring
  have hzneg : (-z).re < (1 + τ) / τ := by simp only [Complex.neg_re, hrate_eq]; linarith
  have : IsProbabilityMeasure (gammaMeasure a ((1 + τ) / τ)) :=
    isProbabilityMeasure_gammaMeasure hkpos hrate
  have hmgf := TauCeti.Probability.complexMGF_id_gammaMeasure hkpos hrate hzneg
  have hint_exp : Integrable (fun t : ℝ ↦ Real.exp ((-z).re * t))
      (gammaMeasure a ((1 + τ) / τ)) :=
    TauCeti.Probability.integrable_exp_mul_id_gammaMeasure hkpos hrate hzneg
  have hint_gm : Integrable (fun t : ℝ ↦ Complex.exp ((-z) * (t : ℂ)))
      (gammaMeasure a ((1 + τ) / τ)) := by
    refine hint_exp.mono' (by fun_prop) (ae_of_all _ fun t ↦ ?_)
    rw [Complex.norm_exp, show ((-z) * (t : ℂ)).re = (-z).re * t by simp]
  rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi hkpos hrate] at hint_gm
  have hint_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      (constantRateKprState τ k t : ℂ) * Complex.exp (-(z * (t : ℂ))) =
        (singleTrialProb τ (k + 1) : ℂ) *
          ((((1 + τ) / τ) ^ a / Real.Gamma a *
            t ^ (a - 1) * Real.exp (-(((1 + τ) / τ) * t))) •
              Complex.exp ((-z) * (t : ℂ))) := fun t ht ↦ by
    have hst := constantRateKprState_last_eq_singleTrialProb_mul_gammaPDFReal hk1 hτ ht.le
    rw [Nat.add_sub_cancel, TauCeti.Probability.gammaPDFReal_of_nonneg ht.le] at hst
    simp only [Complex.real_smul, neg_mul]
    rw [hst]; push_cast [a]; ring
  have hint_oi : IntegrableOn (fun t : ℝ ↦ (constantRateKprState τ k t : ℂ) *
      Complex.exp (-(z * (t : ℂ)))) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hint_gm.const_mul (singleTrialProb τ (k + 1) : ℂ))
      (fun t ht ↦ (hint_eq t ht).symm) measurableSet_Ioi
  refine ⟨hint_oi, ?_⟩
  have heval : ∫ t in Set.Ioi (0 : ℝ), (constantRateKprState τ k t : ℂ) *
      Complex.exp (-(z * (t : ℂ))) =
      (singleTrialProb τ (k + 1) : ℂ) * complexMGF id (gammaMeasure a ((1 + τ) / τ)) (-z) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hint_eq, integral_const_mul]
    congr 1
    rw [complexMGF, TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hkpos hrate]
    rfl
  rw [heval, hmgf]
  have h1τ : (1 : ℂ) + (τ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 : ℝ) + τ ≠ 0)
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hden : (1 : ℂ) + z + ((τ⁻¹ : ℝ) : ℂ) ≠ 0 :=
    complex_ne_zero_of_re_pos (by
      simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re]
      linarith)
  have hbase : (1 : ℂ) - (-z) / (((1 + τ) / τ : ℝ) : ℂ) =
      (1 + z + ((τ⁻¹ : ℝ) : ℂ)) * ((τ : ℂ) / (1 + (τ : ℂ))) := by
    push_cast; field_simp [hτc, h1τ]; ring
  have haC : (a : ℂ) = ((k + 1 : ℕ) : ℂ) := by dsimp [a]
  rw [hbase, haC, Complex.cpow_neg, Complex.cpow_natCast, singleTrialProb_def]
  push_cast
  have hpow : (((1 + z + (τ : ℂ)⁻¹) * ((τ : ℂ) / (1 + (τ : ℂ)))) ^ (k + 1))⁻¹ =
      (1 + z + (τ : ℂ)⁻¹)⁻¹ ^ (k + 1) * ((1 + (τ : ℂ)) / (τ : ℂ)) ^ (k + 1) := by
    rw [mul_pow, mul_inv, ← inv_pow, ← inv_pow, inv_div]
  have hcancel : (τ : ℂ) / (1 + (τ : ℂ)) * ((1 + (τ : ℂ)) / (τ : ℂ)) = 1 := by
    field_simp [hτc, h1τ]
  rw [hpow, mul_comm ((1 + z + (τ : ℂ)⁻¹)⁻¹ ^ (k + 1)), ← mul_assoc, ← mul_pow,
    hcancel, one_pow, one_mul]

/-! ### Section 1: Detachment, response-rate, and multi-trial response-time measures -/

/-- Instantaneous receptor-detachment rate density `s(t) = τ⁻¹ ∑_{k=1}^N n_k(t)` on `(0, ∞)`,
extended by `0` on `(-∞, 0]`. -/
noncomputable def detachmentDensity (τ : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  if 0 < t then τ⁻¹ * ∑ k ∈ Finset.range N, constantRateKprState τ k t else 0

/-- Definitional formula for `detachmentDensity`. -/
theorem detachmentDensity_def (τ : ℝ) (N : ℕ) (t : ℝ) :
    detachmentDensity τ N t =
      if 0 < t then τ⁻¹ * ∑ k ∈ Finset.range N, constantRateKprState τ k t else 0 := rfl

/-- On `(0, ∞)`, `detachmentDensity τ N t` equals `τ⁻¹ * ∑ k < N, constantRateKprState τ k t`. -/
@[simp]
theorem detachmentDensity_of_pos {τ : ℝ} {N : ℕ} {t : ℝ} (ht : 0 < t) :
    detachmentDensity τ N t = τ⁻¹ * ∑ k ∈ Finset.range N, constantRateKprState τ k t := by
  simp [detachmentDensity_def, ht]

/-- On `(-∞, 0]`, `detachmentDensity τ N t` vanishes. -/
@[simp]
theorem detachmentDensity_of_nonpos {τ : ℝ} {N : ℕ} {t : ℝ} (ht : t ≤ 0) :
    detachmentDensity τ N t = 0 := by
  simp [detachmentDensity_def, not_lt.mpr ht]

/-- Nonnegativity of `detachmentDensity` for `0 ≤ τ`. -/
theorem detachmentDensity_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (N : ℕ) (t : ℝ) :
    0 ≤ detachmentDensity τ N t := by
  by_cases ht : 0 < t
  · rw [detachmentDensity_of_pos ht]
    exact mul_nonneg (inv_nonneg.mpr hτ)
      (Finset.sum_nonneg fun k _ ↦ constantRateKprState_nonneg ht.le)
  · rw [detachmentDensity_of_nonpos (not_lt.mp ht)]

/-- Measurability of `detachmentDensity τ N`. -/
theorem measurable_detachmentDensity (τ : ℝ) (N : ℕ) : Measurable (detachmentDensity τ N) := by
  unfold detachmentDensity
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact measurable_const.mul
    (Finset.measurable_sum _ fun k _ ↦ (continuous_constantRateKprState τ k).measurable)

/-- Terminal response-rate density `r(t) = n_N(t)` on `(0, ∞)`, extended by `0` on `(-∞, 0]`. -/
noncomputable def responseRateDensity (τ : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  if 0 < t then constantRateKprState τ (N - 1) t else 0

/-- Definitional formula for `responseRateDensity`. -/
theorem responseRateDensity_def (τ : ℝ) (N : ℕ) (t : ℝ) :
    responseRateDensity τ N t = if 0 < t then constantRateKprState τ (N - 1) t else 0 := rfl

/-- On `(0, ∞)`, `responseRateDensity τ N t` equals `constantRateKprState τ (N - 1) t`. -/
@[simp]
theorem responseRateDensity_of_pos {τ : ℝ} {N : ℕ} {t : ℝ} (ht : 0 < t) :
    responseRateDensity τ N t = constantRateKprState τ (N - 1) t := by
  simp [responseRateDensity_def, ht]

/-- On `(-∞, 0]`, `responseRateDensity τ N t` vanishes. -/
@[simp]
theorem responseRateDensity_of_nonpos {τ : ℝ} {N : ℕ} {t : ℝ} (ht : t ≤ 0) :
    responseRateDensity τ N t = 0 := by
  simp [responseRateDensity_def, not_lt.mpr ht]

/-- Nonnegativity of `responseRateDensity`. -/
theorem responseRateDensity_nonneg (τ : ℝ) (N : ℕ) (t : ℝ) : 0 ≤ responseRateDensity τ N t := by
  by_cases ht : 0 < t
  · rw [responseRateDensity_of_pos ht]
    exact constantRateKprState_nonneg ht.le
  · rw [responseRateDensity_of_nonpos (not_lt.mp ht)]

/-- Measurability of `responseRateDensity τ N`. -/
theorem measurable_responseRateDensity (τ : ℝ) (N : ℕ) : Measurable (responseRateDensity τ N) := by
  unfold responseRateDensity
  exact Measurable.ite measurableSet_Ioi (continuous_constantRateKprState τ (N - 1)).measurable
    measurable_const

/-- Integrability of `detachmentDensity τ N` on `ℝ` for `τ > 0`. -/
theorem integrable_detachmentDensity {τ : ℝ} (hτ : 0 < τ) (N : ℕ) :
    Integrable (detachmentDensity τ N) volume := by
  have h_ind : detachmentDensity τ N =
      (Set.Ioi (0 : ℝ)).indicator
        (fun t ↦ τ⁻¹ * ∑ k ∈ Finset.range N, constantRateKprState τ k t) := by
    ext t; by_cases ht : 0 < t <;> simp [detachmentDensity_def, ht]
  rw [h_ind, integrable_indicator_iff measurableSet_Ioi]
  exact Integrable.const_mul (integrable_finsetSum _ fun k _ ↦ by
    have hk : IntegrableOn (constantRateKprState τ k) (Set.Ioi 0) := by
      simpa only [Nat.add_sub_cancel] using
        integrableOn_Ioi_constantRateKprState_last (by omega : 1 ≤ k + 1) hτ
    exact hk) _

/-- Total integral `∫ s(t) dt = 1 - p(τ)` for `τ > 0`. -/
theorem integral_detachmentDensity {τ : ℝ} (hτ : 0 < τ) (N : ℕ) :
    ∫ t : ℝ, detachmentDensity τ N t = 1 - singleTrialProb τ N := by
  have h_ind : detachmentDensity τ N =
      (Set.Ioi (0 : ℝ)).indicator
        (fun t ↦ τ⁻¹ * ∑ k ∈ Finset.range N, constantRateKprState τ k t) := by
    ext t; by_cases ht : 0 < t <;> simp [detachmentDensity_def, ht]
  rw [h_ind, integral_indicator measurableSet_Ioi, integral_const_mul]
  have hint : ∀ k ∈ Finset.range N, IntegrableOn (constantRateKprState τ k) (Set.Ioi 0) :=
    fun k _ ↦ by
      simpa only [Nat.add_sub_cancel] using
        integrableOn_Ioi_constantRateKprState_last (by omega : 1 ≤ k + 1) hτ
  rw [integral_finsetSum _ hint, Finset.mul_sum]
  have hterm : ∀ k : ℕ, τ⁻¹ * ∫ t in Set.Ioi (0 : ℝ), constantRateKprState τ k t =
      singleTrialProb τ k - singleTrialProb τ (k + 1) := fun k ↦ by
    have hk := integral_Ioi_constantRateKprState_last_eq_singleTrialProb (by omega : 1 ≤ k + 1) hτ
    rw [Nat.add_sub_cancel] at hk
    rw [hk, singleTrialProb_def, singleTrialProb_def, pow_succ]
    have h1τ : 1 + τ ≠ 0 := by linarith
    field_simp [hτ.ne', h1τ]; ring
  simp_rw [hterm, Finset.sum_range_sub']
  simp

/-- Integrability of `responseRateDensity τ N` on `ℝ` for `τ > 0`. -/
theorem integrable_responseRateDensity {τ : ℝ} (hτ : 0 < τ) (N : ℕ) :
    Integrable (responseRateDensity τ N) volume := by
  have h_ind : responseRateDensity τ N =
      (Set.Ioi (0 : ℝ)).indicator (fun t ↦ constantRateKprState τ (N - 1) t) := by
    ext t; by_cases ht : 0 < t <;> simp [responseRateDensity_def, ht]
  rw [h_ind, integrable_indicator_iff measurableSet_Ioi]
  by_cases hN : 1 ≤ N
  · exact integrableOn_Ioi_constantRateKprState_last hN hτ
  · have hN0 : N = 0 := by omega
    subst hN0
    exact integrableOn_Ioi_constantRateKprState_last (N := 1) le_rfl hτ

/-- Total integral `∫ r(t) dt = p(τ)` for `τ > 0` and `N ≥ 1`. -/
theorem integral_responseRateDensity {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 1 ≤ N) :
    ∫ t : ℝ, responseRateDensity τ N t = singleTrialProb τ N := by
  have h_ind : responseRateDensity τ N =
      (Set.Ioi (0 : ℝ)).indicator (fun t ↦ constantRateKprState τ (N - 1) t) := by
    ext t; by_cases ht : 0 < t <;> simp [responseRateDensity_def, ht]
  rw [h_ind, integral_indicator measurableSet_Ioi]
  exact integral_Ioi_constantRateKprState_last_eq_singleTrialProb hN hτ

/-- Subprobability measure on `ℝ` with detachment density `detachmentDensity τ N`. -/
noncomputable def detachmentMeasure (τ : ℝ) (N : ℕ) : Measure ℝ :=
  volume.withDensity fun t ↦ ENNReal.ofReal (detachmentDensity τ N t)

/-- Definitional formula for `detachmentMeasure`. -/
theorem detachmentMeasure_def (τ : ℝ) (N : ℕ) :
    detachmentMeasure τ N = volume.withDensity fun t ↦ ENNReal.ofReal (detachmentDensity τ N t) :=
  rfl

/-- Subprobability measure on `ℝ` with response-rate density `responseRateDensity τ N`. -/
noncomputable def responseRateMeasure (τ : ℝ) (N : ℕ) : Measure ℝ :=
  volume.withDensity fun t ↦ ENNReal.ofReal (responseRateDensity τ N t)

/-- Definitional formula for `responseRateMeasure`. -/
theorem responseRateMeasure_def (τ : ℝ) (N : ℕ) :
    responseRateMeasure τ N =
      volume.withDensity fun t ↦ ENNReal.ofReal (responseRateDensity τ N t) := rfl

/-- Total mass of `detachmentMeasure τ N` equals `ENNReal.ofReal (1 - singleTrialProb τ N)`. -/
theorem detachmentMeasure_univ {τ : ℝ} (hτ : 0 < τ) (N : ℕ) :
    detachmentMeasure τ N Set.univ = ENNReal.ofReal (1 - singleTrialProb τ N) := by
  rw [detachmentMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_detachmentDensity hτ N)
      (ae_of_all _ (detachmentDensity_nonneg hτ.le N)),
    integral_detachmentDensity hτ N]

/-- Total mass of `responseRateMeasure τ N` equals `ENNReal.ofReal (singleTrialProb τ N)`. -/
theorem responseRateMeasure_univ {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 1 ≤ N) :
    responseRateMeasure τ N Set.univ = ENNReal.ofReal (singleTrialProb τ N) := by
  rw [responseRateMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_responseRateDensity hτ N)
      (ae_of_all _ (responseRateDensity_nonneg τ N)),
    integral_responseRateDensity hτ hN]

/-- Finiteness of `detachmentMeasure τ N` for `τ > 0`. -/
theorem isFiniteMeasure_detachmentMeasure {τ : ℝ} (hτ : 0 < τ) (N : ℕ) :
    IsFiniteMeasure (detachmentMeasure τ N) :=
  ⟨by rw [detachmentMeasure_univ hτ N]; exact ENNReal.ofReal_lt_top⟩

/-- Finiteness of `responseRateMeasure τ N` for `τ > 0` and `N ≥ 1`. -/
theorem isFiniteMeasure_responseRateMeasure {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 1 ≤ N) :
    IsFiniteMeasure (responseRateMeasure τ N) :=
  ⟨by rw [responseRateMeasure_univ hτ hN]; exact ENNReal.ofReal_lt_top⟩

/-- Iterated causal convolution `(f^{*+ j}) *+ g` using `MeasureTheory.posConvolution`. -/
noncomputable def iterPosConv (f g : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => g
  | j + 1 => MeasureTheory.posConvolution f (iterPosConv f g j)
      (ContinuousLinearMap.mul ℝ ℝ) volume

/-- Zeroth iterated causal convolution returns `g`. -/
@[simp]
theorem iterPosConv_zero (f g : ℝ → ℝ) : iterPosConv f g 0 = g := rfl

/-- Successor iterated causal convolution prepends one causal convolution with `f`. -/
@[simp]
theorem iterPosConv_succ (f g : ℝ → ℝ) (j : ℕ) :
    iterPosConv f g (j + 1) =
      MeasureTheory.posConvolution f (iterPosConv f g j) (ContinuousLinearMap.mul ℝ ℝ) volume :=
  rfl

private lemma iterPosConv_props {f g : ℝ → ℝ} (hf_m : Measurable f) (hg_m : Measurable g)
    (hf_nn : ∀ t, 0 ≤ f t) (hg_nn : ∀ t, 0 ≤ g t)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    (hf_np : ∀ t ≤ 0, f t = 0) (hg_np : ∀ t ≤ 0, g t = 0) (j : ℕ) :
    Measurable (iterPosConv f g j) ∧ Integrable (iterPosConv f g j) volume ∧
      (∀ t, 0 ≤ iterPosConv f g j t) ∧ (∀ t ≤ 0, iterPosConv f g j t = 0) := by
  induction j with
  | zero => exact ⟨hg_m, hg_int, hg_nn, hg_np⟩
  | succ j ih =>
    rcases ih with ⟨ih_m, ih_int, ih_nn, ih_np⟩
    have hmi := integrable_posConv_of_nonpos hf_m ih_m hf_int ih_int hf_np ih_np
    refine ⟨hmi.1, hmi.2, ?_, ?_⟩
    · intro t
      rcases le_or_gt t 0 with ht | ht
      · rw [iterPosConv_succ, posConvolution_apply_of_nonpos _ _ _ _ ht]
      · rw [iterPosConv_succ, posConvolution_mul_apply_of_pos _ _ ht]
        exact intervalIntegral.integral_nonneg ht.le fun s _ ↦ mul_nonneg (hf_nn s) (ih_nn (t - s))
    · intro t ht
      rw [iterPosConv_succ, posConvolution_apply_of_nonpos _ _ _ _ ht]

/-- Conditional multi-trial response-time probability density `Ψ_M(t)` from `\eqref{psi_M}`. -/
noncomputable def multiTrialResponseDensity (τ : ℝ) (N M : ℕ) (t : ℝ) : ℝ :=
  (multiTrialProb τ N M)⁻¹ *
    ∑ j ∈ Finset.range M, iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t

/-- Definitional formula for `multiTrialResponseDensity`. -/
theorem multiTrialResponseDensity_def (τ : ℝ) (N M : ℕ) (t : ℝ) :
    multiTrialResponseDensity τ N M t =
      (multiTrialProb τ N M)⁻¹ *
        ∑ j ∈ Finset.range M, iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t :=
  rfl

/-- Nonnegativity of `multiTrialResponseDensity` for `0 ≤ τ`. -/
theorem multiTrialResponseDensity_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (N M : ℕ) (t : ℝ) :
    0 ≤ multiTrialResponseDensity τ N M t := by
  rcases eq_or_lt_of_le hτ with rfl | hτpos
  · cases M with
    | zero => simp [multiTrialResponseDensity_def]
    | succ m =>
      by_cases hN : 1 ≤ N
      · have h0 : multiTrialProb 0 N (m + 1) = 0 := by
          simp [multiTrialProb_def, singleTrialProb_zero_time hN]
        simp [multiTrialResponseDensity_def, h0]
      · have hN0 : N = 0 := by omega
        subst hN0
        simp only [multiTrialResponseDensity_def, multiTrialProb_def,
          singleTrialProb_zero_steps, sub_self, zero_pow (Nat.succ_ne_zero m),
          sub_zero, inv_one, one_mul]
        refine Finset.sum_nonneg fun j hj ↦ ?_
        clear hj hτ
        induction j generalizing t with
        | zero => exact responseRateDensity_nonneg 0 0 t
        | succ j ih =>
          rcases le_or_gt t 0 with ht | ht
          · rw [iterPosConv_succ, posConvolution_apply_of_nonpos _ _ _ _ ht]
          · rw [iterPosConv_succ, posConvolution_mul_apply_of_pos _ _ ht]
            exact intervalIntegral.integral_nonneg ht.le fun s _ ↦
              mul_nonneg (detachmentDensity_nonneg le_rfl 0 s) (ih (t - s))
  · refine mul_nonneg (inv_nonneg.mpr (multiTrialProb_nonneg hτ N M))
      (Finset.sum_nonneg fun j _ ↦ ?_)
    exact (iterPosConv_props (measurable_detachmentDensity τ N) (measurable_responseRateDensity τ N)
      (detachmentDensity_nonneg hτ N) (responseRateDensity_nonneg τ N)
      (integrable_detachmentDensity hτpos N) (integrable_responseRateDensity hτpos N)
      (fun _ ↦ detachmentDensity_of_nonpos) (fun _ ↦ responseRateDensity_of_nonpos) j).2.2.1 t

/-- Conditional multi-trial response-time measure on `ℝ`. -/
noncomputable def multiTrialResponseTimeMeasure (τ : ℝ) (N M : ℕ) : Measure ℝ :=
  (ENNReal.ofReal (multiTrialProb τ N M))⁻¹ •
    ∑ j ∈ Finset.range M,
      (detachmentMeasure τ N).convolutionPower j ∗ responseRateMeasure τ N

/-- Definitional formula for `multiTrialResponseTimeMeasure`. -/
theorem multiTrialResponseTimeMeasure_def (τ : ℝ) (N M : ℕ) :
    multiTrialResponseTimeMeasure τ N M =
      (ENNReal.ofReal (multiTrialProb τ N M))⁻¹ •
        ∑ j ∈ Finset.range M,
          (detachmentMeasure τ N).convolutionPower j ∗ responseRateMeasure τ N := rfl

private lemma convPower_detachment_conv_responseRate_eq_withDensity {τ : ℝ} (hτ : 0 < τ)
    (N j : ℕ) :
    (detachmentMeasure τ N).convolutionPower j ∗ responseRateMeasure τ N =
      volume.withDensity fun t ↦
        ENNReal.ofReal (iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t) := by
  have hd_m := measurable_detachmentDensity τ N
  have hr_m := measurable_responseRateDensity τ N
  have hd_nn := detachmentDensity_nonneg hτ.le N
  have hr_nn := responseRateDensity_nonneg τ N
  have hd_int := integrable_detachmentDensity hτ N
  have hr_int := integrable_responseRateDensity hτ N
  have hd_np : ∀ t ≤ 0, detachmentDensity τ N t = 0 := fun _ ht ↦ detachmentDensity_of_nonpos ht
  have hr_np : ∀ t ≤ 0, responseRateDensity τ N t = 0 :=
    fun _ ht ↦ responseRateDensity_of_nonpos ht
  have : IsFiniteMeasure (detachmentMeasure τ N) := isFiniteMeasure_detachmentMeasure hτ N
  have : SFinite (responseRateMeasure τ N) := by rw [responseRateMeasure_def]; infer_instance
  induction j with
  | zero =>
    rw [Measure.convolutionPower_zero, Measure.dirac_zero_conv, responseRateMeasure_def,
      iterPosConv_zero]
  | succ j ih =>
    have hprops := iterPosConv_props hd_m hr_m hd_nn hr_nn hd_int hr_int hd_np hr_np j
    rw [Measure.convolutionPower_succ', Measure.conv_assoc, ih, detachmentMeasure_def,
      iterPosConv_succ]
    exact conv_withDensity_ofReal_posConv hd_m hprops.1 hd_nn hprops.2.2.1
      hd_int hprops.2.1 hd_np hprops.2.2.2

/-- Identification of `multiTrialResponseTimeMeasure` as the Lebesgue measure with density
`ENNReal.ofReal (multiTrialResponseDensity τ N M t)` for `τ > 0`. -/
theorem multiTrialResponseTimeMeasure_eq_withDensity {τ : ℝ} (hτ : 0 < τ) (N M : ℕ) :
    multiTrialResponseTimeMeasure τ N M =
      volume.withDensity (fun t ↦ ENNReal.ofReal (multiTrialResponseDensity τ N M t)) := by
  cases M with
  | zero => simp [multiTrialResponseTimeMeasure_def, multiTrialResponseDensity_def]
  | succ m =>
    have hprops : ∀ j, Measurable
        (iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j) ∧
        ∀ t, 0 ≤ iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t := fun j ↦
      let h := iterPosConv_props (measurable_detachmentDensity τ N)
        (measurable_responseRateDensity τ N) (detachmentDensity_nonneg hτ.le N)
        (responseRateDensity_nonneg τ N) (integrable_detachmentDensity hτ N)
        (integrable_responseRateDensity hτ N) (fun _ ↦ detachmentDensity_of_nonpos)
        (fun _ ↦ responseRateDensity_of_nonpos) j
      ⟨h.1, h.2.2.1⟩
    have hsum : ∑ j ∈ Finset.range (m + 1),
        (detachmentMeasure τ N).convolutionPower j ∗ responseRateMeasure τ N =
        volume.withDensity fun t ↦ ENNReal.ofReal (∑ j ∈ Finset.range (m + 1),
          iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t) := by
      simp_rw [convPower_detachment_conv_responseRate_eq_withDensity hτ N]
      induction Finset.range (m + 1) using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, ih, ← withDensity_add_left (hprops a).1.ennreal_ofReal]
        congr 1; funext t
        rw [Finset.sum_insert ha, ENNReal.ofReal_add ((hprops a).2 t)
          (Finset.sum_nonneg fun j _ ↦ (hprops j).2 t)]
        rfl
    rw [multiTrialResponseTimeMeasure_def, hsum]
    by_cases hp : 0 < multiTrialProb τ N (m + 1)
    · have hmeas : Measurable fun t ↦ ENNReal.ofReal (∑ j ∈ Finset.range (m + 1),
          iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t) :=
        (Finset.measurable_sum _ fun j _ ↦ (hprops j).1).ennreal_ofReal
      rw [← ENNReal.ofReal_inv_of_pos hp, ← withDensity_smul _ hmeas]
      congr 1; funext t
      simp only [Pi.smul_apply, smul_eq_mul, multiTrialResponseDensity_def]
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)]
    · have hp0 : multiTrialProb τ N (m + 1) = 0 :=
        le_antisymm (not_lt.mp hp) (multiTrialProb_nonneg hτ.le N (m + 1))
      have hN0 : N ≠ 0 := by intro h0; subst h0; simp [multiTrialProb_def] at hp0
      have hp_pos := singleTrialProb_pos hτ N
      have hp_lt := singleTrialProb_lt_one hτ.le (Nat.one_le_iff_ne_zero.mpr hN0)
      have hm_pos : 0 < multiTrialProb τ N (m + 1) := by
        rw [multiTrialProb_def, sub_pos]
        exact pow_lt_one₀ (by linarith) (by linarith) (Nat.succ_ne_zero m)
      linarith

/-- For `τ > 0`, `N ≥ 1`, and `M ≥ 1`, `multiTrialResponseTimeMeasure τ N M` is a probability
measure. -/
theorem isProbabilityMeasure_multiTrialResponseTimeMeasure {τ : ℝ} (hτ : 0 < τ)
    {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) :
    IsProbabilityMeasure (multiTrialResponseTimeMeasure τ N M) := by
  have : IsFiniteMeasure (detachmentMeasure τ N) := isFiniteMeasure_detachmentMeasure hτ N
  have : IsFiniteMeasure (responseRateMeasure τ N) := isFiniteMeasure_responseRateMeasure hτ hN
  have hconv_univ : ∀ μ ν : Measure ℝ, [IsFiniteMeasure μ] → [IsFiniteMeasure ν] →
      (μ ∗ ν) Set.univ = μ Set.univ * ν Set.univ := fun μ ν _ _ ↦ by
    rw [Measure.conv, Measure.map_apply measurable_add .univ, Set.preimage_univ,
      ← Set.univ_prod_univ, Measure.prod_prod]
  have hpow_univ : ∀ j : ℕ, ((detachmentMeasure τ N).convolutionPower j) Set.univ =
      ENNReal.ofReal ((1 - singleTrialProb τ N) ^ j) := fun j ↦ by
    induction j with
    | zero => simp [Measure.convolutionPower_zero]
    | succ j ih =>
      rw [Measure.convolutionPower_succ, hconv_univ, ih, detachmentMeasure_univ hτ N,
        ← ENNReal.ofReal_mul (pow_nonneg (by linarith [singleTrialProb_le_one hτ.le N]) j),
        pow_succ]
  have hsum_univ : (∑ j ∈ Finset.range M,
      (detachmentMeasure τ N).convolutionPower j ∗ responseRateMeasure τ N) Set.univ =
      ENNReal.ofReal (multiTrialProb τ N M) := by
    simp only [FunLike.coe_sum, Finset.sum_apply]
    have hterm : ∀ j : ℕ, ((detachmentMeasure τ N).convolutionPower j ∗
        responseRateMeasure τ N) Set.univ =
        ENNReal.ofReal ((1 - singleTrialProb τ N) ^ j - (1 - singleTrialProb τ N) ^ (j + 1)) :=
      fun j ↦ by
        rw [hconv_univ, hpow_univ, responseRateMeasure_univ hτ hN,
          ← ENNReal.ofReal_mul (pow_nonneg (by linarith [singleTrialProb_le_one hτ.le N]) j)]
        congr 1; ring
    simp_rw [hterm]
    have hnn : ∀ j ∈ Finset.range M,
        0 ≤ (1 - singleTrialProb τ N) ^ j - (1 - singleTrialProb τ N) ^ (j + 1) := fun j _ ↦ by
      have : ((1 - singleTrialProb τ N) ^ j - (1 - singleTrialProb τ N) ^ (j + 1)) =
          (1 - singleTrialProb τ N) ^ j * singleTrialProb τ N := by ring
      rw [this]
      exact mul_nonneg (pow_nonneg (by linarith [singleTrialProb_le_one hτ.le N]) j)
        (singleTrialProb_nonneg hτ.le N)
    rw [← ENNReal.ofReal_sum_of_nonneg hnn, Finset.sum_range_sub', pow_zero, multiTrialProb_def]
  have hp_pos : 0 < multiTrialProb τ N M := by
    rw [multiTrialProb_def, sub_pos]
    exact pow_lt_one₀ (by linarith [singleTrialProb_le_one hτ.le N])
      (by linarith [singleTrialProb_pos hτ N]) (Nat.ne_of_gt hM)
  refine ⟨?_⟩
  rw [multiTrialResponseTimeMeasure_def, smul_apply, smul_eq_mul, hsum_univ,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top]

/-- `multiTrialResponseTimeMeasure` packaged as a `ProbabilityMeasure ℝ`. -/
noncomputable def multiTrialResponseTimeProbMeasure (τ : ℝ) (N M : ℕ)
    (hτ : 0 < τ) (hN : 1 ≤ N) (hM : 1 ≤ M) : ProbabilityMeasure ℝ :=
  ⟨multiTrialResponseTimeMeasure τ N M,
    isProbabilityMeasure_multiTrialResponseTimeMeasure hτ hN hM⟩

/-- Underlying `Measure ℝ` of `multiTrialResponseTimeProbMeasure`. -/
@[simp]
theorem coe_multiTrialResponseTimeProbMeasure (τ : ℝ) (N M : ℕ)
    (hτ : 0 < τ) (hN : 1 ≤ N) (hM : 1 ≤ M) :
    (multiTrialResponseTimeProbMeasure τ N M hτ hN hM : Measure ℝ) =
      multiTrialResponseTimeMeasure τ N M := rfl

/-! ### Section 2: Laplace transforms -/

/-- Laplace transform `ŝ(z) = ∫_0^∞ exp(-z * t) s(t) dt` of the detachment measure. -/
noncomputable def detachmentLaplace (τ : ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, Complex.exp (-(z * (t : ℂ))) ∂(detachmentMeasure τ N)

/-- Definitional formula for `detachmentLaplace`. -/
theorem detachmentLaplace_def (τ : ℝ) (N : ℕ) (z : ℂ) :
    detachmentLaplace τ N z = ∫ t : ℝ, Complex.exp (-(z * (t : ℂ))) ∂(detachmentMeasure τ N) :=
  rfl

/-- Integrability of `t ↦ exp (-z * t)` with respect to `detachmentMeasure τ N` on
`-(1 + τ⁻¹) < z.re` for `τ > 0`. -/
theorem integrable_exp_neg_mul_detachmentMeasure {τ : ℝ} (hτ : 0 < τ) (N : ℕ) {z : ℂ}
    (hz : -(1 + τ⁻¹) < z.re) :
    Integrable (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ)))) (detachmentMeasure τ N) := by
  rw [detachmentMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_detachmentDensity τ N).aemeasurable
    (ae_of_all _ (detachmentDensity_nonneg hτ.le N))]
  have hind : (fun t : ℝ ↦ detachmentDensity τ N t • Complex.exp (-(z * (t : ℂ)))) =
      (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ ((τ⁻¹ : ℝ) : ℂ) * ∑ k ∈ Finset.range N,
        (constantRateKprState τ k t : ℂ) * Complex.exp (-(z * (t : ℂ)))) := by
    ext t
    by_cases ht : 0 < t
    · simp only [Set.mem_Ioi, ht, Set.indicator_of_mem, Complex.real_smul,
        detachmentDensity_of_pos ht]
      push_cast; rw [mul_assoc, Finset.sum_mul]
    · simp only [Set.mem_Ioi, ht, not_false_eq_true, Set.indicator_of_notMem,
        detachmentDensity_of_nonpos (not_lt.mp ht), zero_smul]
  rw [hind, integrable_indicator_iff measurableSet_Ioi]
  exact (integrable_finsetSum _ fun k _ ↦ (constantRateKprState_laplace hτ k hz).1).const_mul _

/-- Integrability of `t ↦ exp (-z * t)` with respect to `responseRateMeasure τ N` on
`-(1 + τ⁻¹) < z.re` for `τ > 0`. -/
theorem integrable_exp_neg_mul_responseRateMeasure {τ : ℝ} (hτ : 0 < τ) (N : ℕ)
    {z : ℂ} (hz : -(1 + τ⁻¹) < z.re) :
    Integrable (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ)))) (responseRateMeasure τ N) := by
  rw [responseRateMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_responseRateDensity τ N).aemeasurable
    (ae_of_all _ (responseRateDensity_nonneg τ N))]
  have hind : (fun t : ℝ ↦ responseRateDensity τ N t • Complex.exp (-(z * (t : ℂ)))) =
      (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦
        (constantRateKprState τ (N - 1) t : ℂ) * Complex.exp (-(z * (t : ℂ)))) := by
    ext t
    by_cases ht : 0 < t
    · simp [ht, Complex.real_smul]
    · simp [ht, responseRateDensity_of_nonpos (not_lt.mp ht)]
  rw [hind, integrable_indicator_iff measurableSet_Ioi]
  exact (constantRateKprState_laplace hτ (N - 1) hz).1

/-- Exact closed form `\eqref{hat s}` for the detachment Laplace transform on `-(1 + τ⁻¹) < z.re`
away from `z = -τ⁻¹`: `ŝ(z) = (1 + τ * z)⁻¹ * (1 - (1 + z + τ⁻¹)⁻¹ ^ N)`. -/
theorem detachmentLaplace_eq {τ : ℝ} (hτ : 0 < τ) (N : ℕ) {z : ℂ}
    (hz : -(1 + τ⁻¹) < z.re) (hz_ne : z ≠ -((τ⁻¹ : ℝ) : ℂ)) :
    detachmentLaplace τ N z =
      (1 + (τ : ℂ) * z)⁻¹ * (1 - (1 + z + ((τ⁻¹ : ℝ) : ℂ))⁻¹ ^ N) := by
  rw [detachmentLaplace_def, detachmentMeasure_def,
    integral_withDensity_ofReal_exp_Ioi (measurable_detachmentDensity τ N)
      (detachmentDensity_nonneg hτ.le N) (fun _ ↦ detachmentDensity_of_nonpos)]
  have hcongr : ∫ t in Set.Ioi (0 : ℝ),
      (detachmentDensity τ N t : ℂ) * Complex.exp (-(z * (t : ℂ))) =
      ∫ t in Set.Ioi (0 : ℝ), ((τ⁻¹ : ℝ) : ℂ) * ∑ k ∈ Finset.range N,
        (constantRateKprState τ k t : ℂ) * Complex.exp (-(z * (t : ℂ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [detachmentDensity_of_pos ht]
    push_cast
    rw [mul_assoc, Finset.sum_mul]
  rw [hcongr, integral_const_mul, integral_finsetSum _ fun k _ ↦
    (constantRateKprState_laplace hτ k hz).1]
  have hterm : ∀ k ∈ Finset.range N,
      ∫ t in Set.Ioi (0 : ℝ), (constantRateKprState τ k t : ℂ) *
        Complex.exp (-(z * (t : ℂ))) = (1 + z + ((τ⁻¹ : ℝ) : ℂ))⁻¹ ^ (k + 1) :=
    fun k _ ↦ (constantRateKprState_laplace hτ k hz).2
  rw [Finset.sum_congr rfl hterm]
  set w : ℂ := (1 + z + ((τ⁻¹ : ℝ) : ℂ))⁻¹
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have h1τz : (1 : ℂ) + (τ : ℂ) * z ≠ 0 := by
    intro h0
    apply hz_ne
    calc z = (τ : ℂ)⁻¹ * ((1 + (τ : ℂ) * z) - 1) := by field_simp [hτc]; ring
      _ = -((τ⁻¹ : ℝ) : ℂ) := by rw [h0]; push_cast; ring
  have hwden : (1 : ℂ) + z + ((τ⁻¹ : ℝ) : ℂ) ≠ 0 :=
    complex_ne_zero_of_re_pos (by simp; linarith)
  have hstep : ∀ k : ℕ, (1 + (τ : ℂ) * z) * (((τ⁻¹ : ℝ) : ℂ) * w ^ (k + 1)) =
      w ^ k - w ^ (k + 1) := fun k ↦ by
    have hw1 : (1 + (τ : ℂ) * z) * ((τ⁻¹ : ℝ) : ℂ) * w = 1 - w := by
      have hmul : (1 + (τ : ℂ) * z) * ((τ⁻¹ : ℝ) : ℂ) = 1 + z + ((τ⁻¹ : ℝ) : ℂ) - 1 := by
        push_cast; field_simp [hτc]; ring
      dsimp only [w]
      rw [hmul, sub_mul, mul_inv_cancel₀ hwden, one_mul]
    calc (1 + (τ : ℂ) * z) * (((τ⁻¹ : ℝ) : ℂ) * w ^ (k + 1))
        = w ^ k * ((1 + (τ : ℂ) * z) * ((τ⁻¹ : ℝ) : ℂ) * w) := by rw [pow_succ]; ring
      _ = w ^ k * (1 - w) := by rw [hw1]
      _ = w ^ k - w ^ (k + 1) := by rw [mul_one_sub, ← pow_succ]
  apply mul_left_cancel₀ h1τz
  calc (1 + (τ : ℂ) * z) * (((τ⁻¹ : ℝ) : ℂ) * ∑ k ∈ Finset.range N, w ^ (k + 1))
      = ∑ k ∈ Finset.range N, (1 + (τ : ℂ) * z) * (((τ⁻¹ : ℝ) : ℂ) * w ^ (k + 1)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
    _ = ∑ k ∈ Finset.range N, (w ^ k - w ^ (k + 1)) := Finset.sum_congr rfl fun k _ ↦ hstep k
    _ = 1 - w ^ N := by rw [Finset.sum_range_sub', pow_zero]
    _ = (1 + (τ : ℂ) * z) * ((1 + (τ : ℂ) * z)⁻¹ * (1 - w ^ N)) := by
          rw [← mul_assoc, mul_inv_cancel₀ h1τz, one_mul]

/-- Exact value of the detachment Laplace transform at the removable singularity `z = -τ⁻¹` for
`τ > 0`: `ŝ(-τ⁻¹) = N / τ`. -/
theorem detachmentLaplace_at_neg_inv {τ : ℝ} (hτ : 0 < τ) (N : ℕ) :
    detachmentLaplace τ N (-((τ⁻¹ : ℝ) : ℂ)) = (N : ℂ) / (τ : ℂ) := by
  have hz : -(1 + τ⁻¹) < (-((τ⁻¹ : ℝ) : ℂ)).re := by simp
  rw [detachmentLaplace_def, detachmentMeasure_def,
    integral_withDensity_ofReal_exp_Ioi (measurable_detachmentDensity τ N)
      (detachmentDensity_nonneg hτ.le N) (fun _ ↦ detachmentDensity_of_nonpos)]
  have hcongr : ∫ t in Set.Ioi (0 : ℝ),
      (detachmentDensity τ N t : ℂ) * Complex.exp (-(-((τ⁻¹ : ℝ) : ℂ) * (t : ℂ))) =
      ∫ t in Set.Ioi (0 : ℝ), ((τ⁻¹ : ℝ) : ℂ) * ∑ k ∈ Finset.range N,
        (constantRateKprState τ k t : ℂ) * Complex.exp (-(-((τ⁻¹ : ℝ) : ℂ) * (t : ℂ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [detachmentDensity_of_pos ht]; push_cast; rw [mul_assoc, Finset.sum_mul]
  rw [hcongr, integral_const_mul, integral_finsetSum _ fun k _ ↦
    (constantRateKprState_laplace hτ k hz).1]
  have hterm : ∀ k ∈ Finset.range N,
      ∫ t in Set.Ioi (0 : ℝ), (constantRateKprState τ k t : ℂ) *
        Complex.exp (-(-((τ⁻¹ : ℝ) : ℂ) * (t : ℂ))) = 1 := fun k _ ↦ by
    rw [(constantRateKprState_laplace hτ k hz).2]
    simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast; ring

/-- Value of the detachment Laplace transform at `z = 0`: `ŝ(0) = 1 - singleTrialProb τ N`. -/
@[simp]
theorem detachmentLaplace_zero {τ : ℝ} (hτ : 0 < τ) (N : ℕ) :
    detachmentLaplace τ N 0 = ((1 - singleTrialProb τ N : ℝ) : ℂ) := by
  have hz : -(1 + τ⁻¹) < (0 : ℂ).re := by simp; linarith [inv_pos.mpr hτ]
  have hne : (0 : ℂ) ≠ -((τ⁻¹ : ℝ) : ℂ) := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.zero_re, Complex.neg_re, Complex.ofReal_re, zero_eq_neg, inv_eq_zero] at hre
    exact hτ.ne' hre
  rw [detachmentLaplace_eq hτ N hz hne]
  have h1τ : (1 : ℂ) + ((τ⁻¹ : ℝ) : ℂ) = ((1 + (τ : ℂ)) / (τ : ℂ)) := by
    have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
    push_cast; field_simp [hτc]; ring
  simp only [mul_zero, add_zero, inv_one, one_mul, h1τ, inv_div]
  push_cast [singleTrialProb_def]
  rfl

/-- Contraction bound `‖ŝ(z)‖ ≤ 1 - singleTrialProb τ N < 1` on `0 ≤ z.re` for `τ > 0`. -/
theorem norm_detachmentLaplace_le {τ : ℝ} (hτ : 0 < τ) (N : ℕ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖detachmentLaplace τ N z‖ ≤ 1 - singleTrialProb τ N ∧ 1 - singleTrialProb τ N < 1 := by
  have : IsFiniteMeasure (detachmentMeasure τ N) := isFiniteMeasure_detachmentMeasure hτ N
  have hae : ∀ᵐ t ∂(detachmentMeasure τ N), 0 ≤ t := by
    rw [detachmentMeasure_def]
    exact ae_nonneg_withDensity_ofReal_of_nonpos
      (measurable_detachmentDensity τ N) (fun _ ↦ detachmentDensity_of_nonpos)
  have hnorm : ‖detachmentLaplace τ N z‖ ≤ 1 - singleTrialProb τ N := by
    calc ‖detachmentLaplace τ N z‖
        ≤ ∫ t : ℝ, ‖Complex.exp (-(z * (t : ℂ)))‖ ∂(detachmentMeasure τ N) :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂(detachmentMeasure τ N) := by
            refine integral_mono_ae
              (integrable_exp_neg_mul_of_ae_nonneg hae hz).norm (integrable_const 1) ?_
            filter_upwards [hae] with t ht
            rw [Complex.norm_exp]
            have hre : (-(z * (t : ℂ))).re = -(z.re * t) := by simp
            rw [hre]
            exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hz ht))
      _ = 1 - singleTrialProb τ N := by
            rw [integral_const, smul_eq_mul, mul_one, measureReal_def, detachmentMeasure_univ hτ N,
              ENNReal.toReal_ofReal (by linarith [singleTrialProb_le_one hτ.le N])]
  exact ⟨hnorm, by linarith [singleTrialProb_pos hτ N]⟩

/-- On the closed right half-plane `0 ≤ z.re`, `detachmentLaplace τ N z ≠ 1` for `τ > 0`. -/
theorem detachmentLaplace_ne_one_of_re_nonneg {τ : ℝ} (hτ : 0 < τ) (N : ℕ) {z : ℂ}
    (hz : 0 ≤ z.re) : detachmentLaplace τ N z ≠ 1 := by
  have hle := norm_detachmentLaplace_le hτ N hz
  intro h1
  have hnorm1 : ‖detachmentLaplace τ N z‖ = 1 := by rw [h1, norm_one]
  linarith

/-- Laplace transform `Ψ̂_M(z) = ∫_0^∞ exp(-z * t) d(multiTrialResponseTimeMeasure)(t)`. -/
noncomputable def multiTrialResponseLaplace (τ : ℝ) (N M : ℕ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, Complex.exp (-(z * (t : ℂ))) ∂(multiTrialResponseTimeMeasure τ N M)

/-- Definitional formula for `multiTrialResponseLaplace`. -/
theorem multiTrialResponseLaplace_def (τ : ℝ) (N M : ℕ) (z : ℂ) :
    multiTrialResponseLaplace τ N M z =
      ∫ t : ℝ, Complex.exp (-(z * (t : ℂ))) ∂(multiTrialResponseTimeMeasure τ N M) := rfl

/-- Geometric-sum expression for `multiTrialResponseLaplace` on the full half-plane
`-(1 + τ⁻¹) < z.re` (including removable points where `ŝ(z) = 1`), for `τ > 0`, `N ≥ 1`, and
`M ≥ 1`. -/
theorem multiTrialResponseLaplace_eq_sum_geom {τ : ℝ} (hτ : 0 < τ) {N M : ℕ} (hN : 1 ≤ N)
    (hM : 1 ≤ M) {z : ℂ} (hz : -(1 + τ⁻¹) < z.re) :
    multiTrialResponseLaplace τ N M z =
      (∑ j ∈ Finset.range M, detachmentLaplace τ N z ^ j) *
        (1 + z + ((τ⁻¹ : ℝ) : ℂ))⁻¹ ^ N / (1 - detachmentLaplace τ N 0 ^ M) := by
  have : IsFiniteMeasure (detachmentMeasure τ N) := isFiniteMeasure_detachmentMeasure hτ N
  have : IsFiniteMeasure (responseRateMeasure τ N) := isFiniteMeasure_responseRateMeasure hτ hN
  have hd_int := integrable_exp_neg_mul_detachmentMeasure hτ N hz
  have hr_int := integrable_exp_neg_mul_responseRateMeasure hτ N hz
  have hsmul : (ENNReal.ofReal (multiTrialProb τ N M))⁻¹.toReal = (multiTrialProb τ N M)⁻¹ := by
    have hp_pos : 0 < multiTrialProb τ N M := by
      rw [multiTrialProb_def, sub_pos]
      exact pow_lt_one₀ (by linarith [singleTrialProb_le_one hτ.le N])
        (by linarith [singleTrialProb_pos hτ N]) (Nat.ne_of_gt hM)
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp_pos.le]
  have hterm_int : ∀ j ∈ Finset.range M,
      Integrable (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))))
        ((detachmentMeasure τ N).convolutionPower j ∗ responseRateMeasure τ N) := fun j _ ↦
    (integrable_and_integral_exp_neg_mul_conv
      (integrable_and_integral_exp_neg_mul_convolutionPower hd_int j).1 hr_int).1
  have hterm_eq : ∀ j : ℕ,
      ∫ t : ℝ, Complex.exp (-(z * (t : ℂ)))
        ∂((detachmentMeasure τ N).convolutionPower j ∗ responseRateMeasure τ N) =
      detachmentLaplace τ N z ^ j * (1 + z + ((τ⁻¹ : ℝ) : ℂ))⁻¹ ^ N := fun j ↦ by
    have hpow := integrable_and_integral_exp_neg_mul_convolutionPower hd_int j
    have hconv := integrable_and_integral_exp_neg_mul_conv hpow.1 hr_int
    rw [hconv.2, hpow.2]
    congr 1
    rw [responseRateMeasure_def, integral_withDensity_ofReal_exp_Ioi
      (measurable_responseRateDensity τ N) (responseRateDensity_nonneg τ N)
      (fun _ ↦ responseRateDensity_of_nonpos)]
    have hcongr : ∫ t in Set.Ioi (0 : ℝ),
        (responseRateDensity τ N t : ℂ) * Complex.exp (-(z * (t : ℂ))) =
        ∫ t in Set.Ioi (0 : ℝ),
          (constantRateKprState τ (N - 1) t : ℂ) * Complex.exp (-(z * (t : ℂ))) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [responseRateDensity_of_pos ht]
    rw [hcongr, (constantRateKprState_laplace hτ (N - 1) hz).2, Nat.sub_add_cancel hN]
  rw [multiTrialResponseLaplace_def, multiTrialResponseTimeMeasure_def, integral_smul_measure,
    hsmul, integral_finsetSum_measure hterm_int]
  have hsum : ∑ j ∈ Finset.range M, ∫ t : ℝ, Complex.exp (-(z * (t : ℂ)))
      ∂((detachmentMeasure τ N).convolutionPower j ∗ responseRateMeasure τ N) =
      (∑ j ∈ Finset.range M, detachmentLaplace τ N z ^ j) *
        (1 + z + ((τ⁻¹ : ℝ) : ℂ))⁻¹ ^ N := by
    simp_rw [hterm_eq, ← Finset.sum_mul]
  have hs0 : 1 - detachmentLaplace τ N 0 ^ M = (multiTrialProb τ N M : ℂ) := by
    rw [detachmentLaplace_zero hτ N, multiTrialProb_def]
    push_cast; rfl
  rw [hsum, Complex.real_smul, hs0, Complex.ofReal_inv, div_eq_mul_inv]
  ring

/-- Exact formula `\eqref{laplace psi_M}` for `multiTrialResponseLaplace` on `-(1 + τ⁻¹) < z.re`
away from `detachmentLaplace τ N z = 1`, for `τ > 0`, `N ≥ 1`, and `M ≥ 1`. -/
theorem multiTrialResponseLaplace_eq {τ : ℝ} (hτ : 0 < τ) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {z : ℂ} (hz : -(1 + τ⁻¹) < z.re) (hs_ne : detachmentLaplace τ N z ≠ 1) :
    multiTrialResponseLaplace τ N M z =
      (1 - detachmentLaplace τ N z)⁻¹ * (1 + z + ((τ⁻¹ : ℝ) : ℂ))⁻¹ ^ N *
        ((1 - detachmentLaplace τ N z ^ M) / (1 - detachmentLaplace τ N 0 ^ M)) := by
  rw [multiTrialResponseLaplace_eq_sum_geom hτ hN hM hz]
  have h1s_ne : 1 - detachmentLaplace τ N z ≠ 0 := sub_ne_zero.mpr hs_ne.symm
  have hgeom : ∑ j ∈ Finset.range M, detachmentLaplace τ N z ^ j =
      (1 - detachmentLaplace τ N z ^ M) / (1 - detachmentLaplace τ N z) := by
    apply eq_div_of_mul_eq h1s_ne
    linear_combination -(geom_sum_mul (detachmentLaplace τ N z) M)
  rw [hgeom]
  ring

/-- Continuous removable-singularity value of `multiTrialResponseLaplace` on `-(1 + τ⁻¹) < z.re`
when `detachmentLaplace τ N z = 1`: `Ψ̂_M(z) = M * (1 + z + τ⁻¹)⁻¹ ^ N / (1 - ŝ(0)^M)`. -/
theorem multiTrialResponseLaplace_of_detachmentLaplace_eq_one {τ : ℝ} (hτ : 0 < τ) {N M : ℕ}
    (hN : 1 ≤ N) (hM : 1 ≤ M) {z : ℂ} (hz : -(1 + τ⁻¹) < z.re)
    (hs1 : detachmentLaplace τ N z = 1) :
    multiTrialResponseLaplace τ N M z =
      (M : ℂ) * (1 + z + ((τ⁻¹ : ℝ) : ℂ))⁻¹ ^ N / (1 - detachmentLaplace τ N 0 ^ M) := by
  rw [multiTrialResponseLaplace_eq_sum_geom hτ hN hM hz, hs1]
  simp

/-- Literal counterexamples to the unrestricted `z ∈ ℂ` domain of `\eqref{hat s}` in Appendix B
(`main.tex` line 1931):
1. At `τ = 1`, `N = 1`, `z = -3` (where `Re z ≤ -(1 + τ⁻¹)`), the integral diverges (`∉ L¹`), so
   `detachmentLaplace 1 1 (-3) = 0 ≠ -1` (the literal RHS).
2. At `τ = 1`, `N = 1`, `z = -1 = -τ⁻¹`, `detachmentLaplace 1 1 (-1) = 1 ≠ 0` (the literal RHS). -/
theorem detachmentLaplace_literal_erratum :
    (¬ Integrable (fun t : ℝ ↦ Complex.exp (-((-3 : ℂ) * (t : ℂ)))) (detachmentMeasure 1 1) ∧
      detachmentLaplace 1 1 (-3) = 0 ∧
      ((1 + (1 : ℂ) * (-3))⁻¹ * (1 - (1 + (-3) + ((1⁻¹ : ℝ) : ℂ))⁻¹ ^ 1) : ℂ) = -1 ∧
      detachmentLaplace 1 1 (-3) ≠
        (1 + (1 : ℂ) * (-3))⁻¹ * (1 - (1 + (-3) + ((1⁻¹ : ℝ) : ℂ))⁻¹ ^ 1)) ∧
    (detachmentLaplace 1 1 (-1) = 1 ∧
      ((1 + (1 : ℂ) * (-1))⁻¹ * (1 - (1 + (-1) + ((1⁻¹ : ℝ) : ℂ))⁻¹ ^ 1) : ℂ) = 0 ∧
      detachmentLaplace 1 1 (-1) ≠
        (1 + (1 : ℂ) * (-1))⁻¹ * (1 - (1 + (-1) + ((1⁻¹ : ℝ) : ℂ))⁻¹ ^ 1)) := by
  have hnot :
      ¬ Integrable (fun t : ℝ ↦ Complex.exp (-((-3 : ℂ) * (t : ℂ)))) (detachmentMeasure 1 1) := by
    intro hint
    rw [detachmentMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_detachmentDensity 1 1).aemeasurable
      (ae_of_all _ (detachmentDensity_nonneg zero_le_one 1))] at hint
    have hre : Integrable (fun t : ℝ ↦ Real.exp (3 * t)) (gammaMeasure 1 2) := by
      rw [TauCeti.Probability.integrable_gammaMeasure_iff (a := (1 : ℝ)) (r := (2 : ℝ))
        one_pos two_pos]
      refine (hint.re.const_mul (2 : ℝ)).congr ?_
      filter_upwards [(volume : Measure ℝ).ae_ne 0] with t ht0
      rcases lt_or_gt_of_ne ht0 with ht | ht
      · have hpdf : gammaPDFReal 1 2 t = 0 := by
          rw [gammaPDFReal]; split_ifs with h0
          · exfalso; linarith
          · rfl
        simp [detachmentDensity_of_nonpos ht.le, hpdf]
      · have hpdf : gammaPDFReal 1 2 t = 2 * Real.exp (-(2 * t)) := by
          rw [TauCeti.Probability.gammaPDFReal_of_nonneg ht.le]
          simp [Real.Gamma_one]
        have hdet : detachmentDensity 1 1 t = Real.exp (-(2 * t)) := by
          rw [detachmentDensity_of_pos ht]
          simp only [inv_one, Finset.range_one, Finset.sum_singleton, constantRateKprState_def,
            pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
          rw [show -(t * (1 + 1)) = -(2 * t) by ring]
        have hexp : (Complex.exp (-((-3 : ℂ) * (t : ℂ)))).re = Real.exp (3 * t) := by
          have : -((-3 : ℂ) * (t : ℂ)) = ((3 * t : ℝ) : ℂ) := by push_cast; ring
          rw [this, ← Complex.ofReal_exp, Complex.ofReal_re]
        rw [hpdf, hdet, Complex.real_smul, RCLike.re_to_complex, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hexp, smul_eq_mul]
        ring
    exact (TauCeti.Probability.not_integrable_exp_mul_id_gammaMeasure
      one_pos two_pos (by norm_num : (2 : ℝ) ≤ 3)) hre
  have hlap0 : detachmentLaplace 1 1 (-3) = 0 := by
    rw [detachmentLaplace_def, integral_undef hnot]
  have hrhs1 : ((1 + (1 : ℂ) * (-3))⁻¹ * (1 - (1 + (-3) + ((1⁻¹ : ℝ) : ℂ))⁻¹ ^ 1) : ℂ) = -1 := by
    norm_num
  have h1 : detachmentLaplace 1 1 (-1) = 1 := by
    simpa using detachmentLaplace_at_neg_inv zero_lt_one 1
  have hrhs2 : ((1 + (1 : ℂ) * (-1))⁻¹ * (1 - (1 + (-1) + ((1⁻¹ : ℝ) : ℂ))⁻¹ ^ 1) : ℂ) = 0 := by
    norm_num
  refine ⟨⟨hnot, hlap0, hrhs1, ?_⟩, h1, hrhs2, ?_⟩
  · rw [hlap0, hrhs1]; norm_num
  · rw [h1, hrhs2]; norm_num

/-- Literal counterexamples to the unrestricted `z ∈ ℂ` domain of `\eqref{laplace psi_M}` in
Appendix B (`main.tex` line 1927):
1. At `τ = 1`, `N = 1`, `M = 1`, `z = -3` (where `Re z ≤ -(1 + τ⁻¹)`), the integral diverges, so
   `multiTrialResponseLaplace 1 1 1 (-3) = 0 ≠ -2`.
2. At `τ = 1`, `N = 1`, `M = 2`, `z = -1` (where `ŝ(-1) = 1`),
   `multiTrialResponseLaplace 1 1 2 (-1) = 8 / 3 ≠ 0` (the literal RHS). -/
theorem multiTrialResponseLaplace_literal_erratum :
    (¬ Integrable (fun t : ℝ ↦ Complex.exp (-((-3 : ℂ) * (t : ℂ))))
        (multiTrialResponseTimeMeasure 1 1 1) ∧
      multiTrialResponseLaplace 1 1 1 (-3) = 0 ∧
      multiTrialResponseLaplace 1 1 1 (-3) ≠
        (1 - detachmentLaplace 1 1 (-3))⁻¹ * (1 + (-3 : ℂ) + ((1⁻¹ : ℝ) : ℂ))⁻¹ ^ 1 *
          ((1 - detachmentLaplace 1 1 (-3) ^ 1) / (1 - detachmentLaplace 1 1 0 ^ 1))) ∧
    (detachmentLaplace 1 1 (-1) = 1 ∧
      multiTrialResponseLaplace 1 1 2 (-1) = 8 / 3 ∧
      ((1 - detachmentLaplace 1 1 (-1))⁻¹ * (1 + (-1 : ℂ) + ((1⁻¹ : ℝ) : ℂ))⁻¹ ^ 1 *
        ((1 - detachmentLaplace 1 1 (-1) ^ 2) / (1 - detachmentLaplace 1 1 0 ^ 2)) : ℂ) = 0 ∧
      multiTrialResponseLaplace 1 1 2 (-1) ≠
        (1 - detachmentLaplace 1 1 (-1))⁻¹ * (1 + (-1 : ℂ) + ((1⁻¹ : ℝ) : ℂ))⁻¹ ^ 1 *
          ((1 - detachmentLaplace 1 1 (-1) ^ 2) / (1 - detachmentLaplace 1 1 0 ^ 2))) := by
  have hnot : ¬ Integrable (fun t : ℝ ↦ Complex.exp (-((-3 : ℂ) * (t : ℂ))))
      (multiTrialResponseTimeMeasure 1 1 1) := by
    intro hint
    have hmeas : Measurable (multiTrialResponseDensity 1 1 1) := by
      unfold multiTrialResponseDensity
      refine measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ ?_)
      exact (iterPosConv_props (measurable_detachmentDensity 1 1)
        (measurable_responseRateDensity 1 1) (detachmentDensity_nonneg zero_le_one 1)
        (responseRateDensity_nonneg 1 1) (integrable_detachmentDensity one_pos 1)
        (integrable_responseRateDensity one_pos 1) (fun _ ↦ detachmentDensity_of_nonpos)
        (fun _ ↦ responseRateDensity_of_nonpos) j).1
    rw [multiTrialResponseTimeMeasure_eq_withDensity zero_lt_one 1 1,
      TauCeti.Probability.integrable_withDensity_ofReal_iff hmeas.aemeasurable
        (ae_of_all _ (multiTrialResponseDensity_nonneg zero_le_one 1 1))] at hint
    have hre : Integrable (fun t : ℝ ↦ Real.exp (3 * t)) (gammaMeasure 1 2) := by
      rw [TauCeti.Probability.integrable_gammaMeasure_iff (a := (1 : ℝ)) (r := (2 : ℝ))
        one_pos two_pos]
      refine hint.re.congr ?_
      filter_upwards [(volume : Measure ℝ).ae_ne 0] with t ht0
      rcases lt_or_gt_of_ne ht0 with ht | ht
      · have hpdf : gammaPDFReal 1 2 t = 0 := by
          rw [gammaPDFReal]; split_ifs with h0
          · exfalso; linarith
          · rfl
        have hden : multiTrialResponseDensity 1 1 1 t = 0 := by
          simp [multiTrialResponseDensity_def, responseRateDensity_of_nonpos ht.le]
        simp [hden, hpdf]
      · have hpdf : gammaPDFReal 1 2 t = 2 * Real.exp (-(2 * t)) := by
          rw [TauCeti.Probability.gammaPDFReal_of_nonneg ht.le]
          simp [Real.Gamma_one]
        have hden : multiTrialResponseDensity 1 1 1 t = 2 * Real.exp (-(2 * t)) := by
          rw [multiTrialResponseDensity_def, multiTrialProb_def, singleTrialProb_def]
          simp only [Finset.range_one, Finset.sum_singleton, iterPosConv_zero,
            responseRateDensity_of_pos ht, constantRateKprState_def, Nat.sub_self, pow_zero,
            Nat.factorial_zero, Nat.cast_one, div_one, one_mul, pow_one]
          rw [show -(t * (1 + 1)) = -(2 * t) by ring]
          norm_num
        have hexp : (Complex.exp (-((-3 : ℂ) * (t : ℂ)))).re = Real.exp (3 * t) := by
          have : -((-3 : ℂ) * (t : ℂ)) = ((3 * t : ℝ) : ℂ) := by push_cast; ring
          rw [this, ← Complex.ofReal_exp, Complex.ofReal_re]
        rw [hpdf, hden, Complex.real_smul, RCLike.re_to_complex, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hexp, smul_eq_mul]
    exact (TauCeti.Probability.not_integrable_exp_mul_id_gammaMeasure
      one_pos two_pos (by norm_num : (2 : ℝ) ≤ 3)) hre
  have hlap0 : multiTrialResponseLaplace 1 1 1 (-3) = 0 := by
    rw [multiTrialResponseLaplace_def, integral_undef hnot]
  have hs0 : detachmentLaplace 1 1 0 = 1 / 2 := by
    rw [detachmentLaplace_zero zero_lt_one 1]; norm_num [singleTrialProb_def]
  have hrhs1 : ((1 - detachmentLaplace 1 1 (-3))⁻¹ * (1 + (-3 : ℂ) + ((1⁻¹ : ℝ) : ℂ))⁻¹ ^ 1 *
      ((1 - detachmentLaplace 1 1 (-3) ^ 1) / (1 - detachmentLaplace 1 1 0 ^ 1)) : ℂ) = -2 := by
    rw [detachmentLaplace_literal_erratum.1.2.1, hs0]; norm_num
  have hs1 : detachmentLaplace 1 1 (-1) = 1 := detachmentLaplace_literal_erratum.2.1
  have hval : multiTrialResponseLaplace 1 1 2 (-1) = 8 / 3 := by
    have hz : -(1 + (1 : ℝ)⁻¹) < (-1 : ℂ).re := by norm_num
    rw [multiTrialResponseLaplace_of_detachmentLaplace_eq_one zero_lt_one le_rfl (by norm_num)
      hz (by simpa using hs1), hs0]
    norm_num
  have hrhs2 : ((1 - detachmentLaplace 1 1 (-1))⁻¹ * (1 + (-1 : ℂ) + ((1⁻¹ : ℝ) : ℂ))⁻¹ ^ 1 *
      ((1 - detachmentLaplace 1 1 (-1) ^ 2) / (1 - detachmentLaplace 1 1 0 ^ 2)) : ℂ) = 0 := by
    rw [hs1]; norm_num
  refine ⟨⟨hnot, hlap0, ?_⟩, hs1, hval, hrhs2, ?_⟩
  · rw [hlap0, hrhs1]; norm_num
  · rw [hval, hrhs2]; norm_num

end Papers.arxiv_2405_10580
