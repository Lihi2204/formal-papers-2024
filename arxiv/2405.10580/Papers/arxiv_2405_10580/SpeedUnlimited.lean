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

public import Mathlib.Analysis.Fourier.FourierTransform
public import Papers.arxiv_2405_10580.SpeedMoments

import PaperLib.Analysis.Convolution.Titchmarsh.InitialZero
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Probability.Density

/-!
# Unrestricted Detachment-Response Series and Finite-`M` Remainder

This module builds the infinite-trial unrestricted response-time series `u_∞` and its exact
finite-`M` truncation identity used in Theorem `\label{thm:time}`
(`main.tex`, Section 7.2 and Appendix B) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. Continuity of `responseRateDensity` (`N ≥ 2`), `detachmentDensity *+ g`, and `iterPosConv`.
2. Exact Laplace/Fourier transforms and total masses of `iterPosConv s r j`, together with the
   uniform upper bound `iterPosConv s r (j + 1) t ≤ τ⁻¹ * (1 - p)^j * p`.
3. The infinite-trial unrestricted response density `unlimitedResponseDensity` (`u_∞`), its
   continuity (`N ≥ 2`), integrability of `u_∞` and `t * u_∞`, and its exact Fourier transform
   `𝓕 u_∞`.
4. Exact finite-`M` truncation identity
   `p_M * F_N(t) = U_N(t) - ∫ y, U_N (t - y) ∂S_N(y)` (`multiTrialProb_mul_speedScaledDensity_eq`)
   linking `speedScaledDensity` (`F_N`), `speedUnlimitedDensity` (`U_N`), and
   `detachmentScaledSumMeasure` (`S_N`).
-/

@[expose] public section

namespace Papers.arxiv_2405_10580

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology ENNReal Convolution FourierTransform

/-! ### Section 1: Continuity and Laplace transforms of causal-convolution iterates -/

/-- Continuity of `responseRateDensity τ N` on `ℝ` whenever `N ≥ 2`. -/
theorem continuous_responseRateDensity (τ : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    Continuous (responseRateDensity τ N) := by
  have heq : responseRateDensity τ N = fun t : ℝ ↦ constantRateKprState τ (N - 1) (max t 0) := by
    ext t
    by_cases ht : 0 < t
    · simp [responseRateDensity_of_pos ht, max_eq_left ht.le]
    · have hle : t ≤ 0 := not_lt.mp ht
      rw [responseRateDensity_of_nonpos hle, max_eq_right hle, constantRateKprState_at_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  rw [heq]
  exact (continuous_constantRateKprState τ (N - 1)).comp (continuous_id.max continuous_const)

private lemma continuousAt_detachmentDensity_of_ne_zero (τ : ℝ) (N : ℕ) {x : ℝ} (hx : x ≠ 0) :
    ContinuousAt (detachmentDensity τ N) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy
    exact (detachmentDensity_of_nonpos (le_of_lt hy)).symm
  · have hcont : Continuous fun y : ℝ ↦
        τ⁻¹ * ∑ k ∈ Finset.range N, constantRateKprState τ k y :=
      continuous_const.mul
        (continuous_finsetSum (Finset.range N) fun k _ ↦ continuous_constantRateKprState τ k)
    refine (hcont.continuousAt (x := x)).congr ?_
    filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy
    exact (detachmentDensity_of_pos hy).symm

private lemma continuous_posConvolution_detachment {τ : ℝ} (hτ : 0 < τ) (N : ℕ) {g : ℝ → ℝ}
    (hg_m : Measurable g) (hg_int : Integrable g volume) (hg_np : ∀ t ≤ 0, g t = 0) :
    Continuous (MeasureTheory.posConvolution (detachmentDensity τ N) g
      (ContinuousLinearMap.mul ℝ ℝ) volume) := by
  have hcomm : MeasureTheory.posConvolution (detachmentDensity τ N) g
      (ContinuousLinearMap.mul ℝ ℝ) volume =
      fun t : ℝ ↦ ∫ x : ℝ, g x * detachmentDensity τ N (t - x) := by
    ext t
    rw [MeasureTheory.posConvolution_mul_comm,
      MeasureTheory.posConvolution_mul_eq_convolution_of_nonpos hg_np
        (fun _ ↦ detachmentDensity_of_nonpos),
      MeasureTheory.convolution_mul]
  rw [hcomm, continuous_iff_continuousAt]
  intro t₀
  refine continuousAt_of_dominated (bound := fun x ↦ τ⁻¹ * ‖g x‖) ?_ ?_
    (hg_int.norm.const_mul τ⁻¹) ?_
  · refine Eventually.of_forall fun t ↦ ?_
    exact (hg_m.mul ((measurable_detachmentDensity τ N).comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable
  · refine Eventually.of_forall fun t ↦ ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (detachmentDensity_nonneg hτ.le N (t - x)), mul_comm |g x|]
    exact mul_le_mul_of_nonneg_right (detachmentDensity_le_inv hτ N (t - x)) (norm_nonneg (g x))
  · filter_upwards [(volume : Measure ℝ).ae_ne t₀] with x hx
    have hsub : t₀ - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    have hcont_sub : ContinuousAt (fun t : ℝ ↦ t - x) t₀ :=
      (continuousAt_id (x := t₀)).sub (continuousAt_const (x := t₀) (y := x))
    have hcomp := ContinuousAt.comp (f := fun t : ℝ ↦ t - x) (g := detachmentDensity τ N)
      (continuousAt_detachmentDensity_of_ne_zero τ N hsub) hcont_sub
    exact continuousAt_const.mul hcomp

private lemma iterPosConv_nonpos_props {f g : ℝ → ℝ} (hf_m : Measurable f) (hg_m : Measurable g)
    (hf_nn : ∀ t, 0 ≤ f t) (hg_nn : ∀ t, 0 ≤ g t)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    (hf_np : ∀ t ≤ 0, f t = 0) (hg_np : ∀ t ≤ 0, g t = 0) (j : ℕ) :
    Measurable (iterPosConv f g j) ∧ Integrable (iterPosConv f g j) volume ∧
      (∀ t, 0 ≤ iterPosConv f g j t) ∧ (∀ t ≤ 0, iterPosConv f g j t = 0) := by
  induction j with
  | zero => exact ⟨hg_m, hg_int, hg_nn, hg_np⟩
  | succ j ih =>
    rcases ih with ⟨ih_m, ih_int, ih_nn, ih_np⟩
    have heq := MeasureTheory.posConvolution_mul_eq_convolution_of_nonpos hf_np ih_np
    have hmeas_prod : StronglyMeasurable fun p : ℝ × ℝ ↦ f p.2 * iterPosConv f g j (p.1 - p.2) :=
      ((hf_m.comp measurable_snd).mul
        (ih_m.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable
    have hmeas_conv : Measurable (iterPosConv f g (j + 1)) := by
      rw [iterPosConv_succ, heq]
      exact hmeas_prod.integral_prod_right'.measurable
    have hint_conv : Integrable (iterPosConv f g (j + 1)) volume := by
      rw [iterPosConv_succ, heq]
      exact hf_int.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) ih_int
    refine ⟨hmeas_conv, hint_conv, ?_, ?_⟩
    · intro t
      rcases le_or_gt t 0 with ht | ht
      · rw [iterPosConv_succ, posConvolution_apply_of_nonpos _ _ _ _ ht]
      · rw [iterPosConv_succ, posConvolution_mul_apply_of_pos _ _ ht]
        exact intervalIntegral.integral_nonneg ht.le fun s _ ↦ mul_nonneg (hf_nn s) (ih_nn (t - s))
    · intro t ht
      rw [iterPosConv_succ, posConvolution_apply_of_nonpos _ _ _ _ ht]

private lemma iterPosConv_dr_props {τ : ℝ} (hτ : 0 < τ) (N j : ℕ) :
    Measurable (iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j) ∧
      Integrable (iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j) volume ∧
      (∀ t, 0 ≤ iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t) ∧
      (∀ t ≤ 0, iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t = 0) :=
  iterPosConv_nonpos_props (measurable_detachmentDensity τ N)
    (measurable_responseRateDensity τ N) (detachmentDensity_nonneg hτ.le N)
    (responseRateDensity_nonneg τ N) (integrable_detachmentDensity hτ N)
    (integrable_responseRateDensity hτ N) (fun _ ↦ detachmentDensity_of_nonpos)
    (fun _ ↦ responseRateDensity_of_nonpos) j

private lemma integrable_exp_neg_mul_real_of_nonpos {f : ℝ → ℝ} (hf_m : Measurable f)
    (hf_nn : ∀ t, 0 ≤ f t) (hf_int : Integrable f volume) (hf_np : ∀ t ≤ 0, f t = 0)
    {z : ℂ} (hz : 0 ≤ z.re) :
    Integrable (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) * (f t : ℂ)) volume := by
  refine hf_int.mono' (((by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-(z * (t : ℂ)))).measurable.mul
      (Complex.continuous_ofReal.measurable.comp hf_m)).aestronglyMeasurable)
    (ae_of_all _ fun t ↦ ?_)
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf_nn t)]
  by_cases ht : 0 < t
  · have hle1 : Real.exp (-(z * (t : ℂ))).re ≤ 1 := by
      have hre : (-(z * (t : ℂ))).re = -(z.re * t) := by simp
      rw [hre]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hz ht.le))
    have hf_t := hf_nn t
    calc Real.exp (-(z * (t : ℂ))).re * f t ≤ 1 * f t := by gcongr
      _ = f t := one_mul _
  · rw [hf_np t (not_lt.mp ht), mul_zero]

private lemma integral_exp_neg_mul_posConvolution_of_nonpos {f g : ℝ → ℝ}
    (hf_m : Measurable f) (hg_m : Measurable g) (hf_nn : ∀ t, 0 ≤ f t) (hg_nn : ∀ t, 0 ≤ g t)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    (hf_np : ∀ t ≤ 0, f t = 0) (hg_np : ∀ t ≤ 0, g t = 0) {z : ℂ} (hz : 0 ≤ z.re) :
    ∫ t : ℝ, Complex.exp (-(z * (t : ℂ))) *
        ((MeasureTheory.posConvolution f g (ContinuousLinearMap.mul ℝ ℝ) volume t : ℝ) : ℂ) =
      (∫ t : ℝ, Complex.exp (-(z * (t : ℂ))) * (f t : ℂ)) *
        (∫ t : ℝ, Complex.exp (-(z * (t : ℂ))) * (g t : ℂ)) := by
  let fz : ℝ → ℂ := fun t ↦ Complex.exp (-(z * (t : ℂ))) * (f t : ℂ)
  let gz : ℝ → ℂ := fun t ↦ Complex.exp (-(z * (t : ℂ))) * (g t : ℂ)
  have hfz : Integrable fz volume :=
    integrable_exp_neg_mul_real_of_nonpos hf_m hf_nn hf_int hf_np hz
  have hgz : Integrable gz volume :=
    integrable_exp_neg_mul_real_of_nonpos hg_m hg_nn hg_int hg_np hz
  have hconv := MeasureTheory.integral_convolution (L := ContinuousLinearMap.mul ℂ ℂ) hfz hgz
  have hpt : ∀ t : ℝ,
      Complex.exp (-(z * (t : ℂ))) *
        ((MeasureTheory.posConvolution f g (ContinuousLinearMap.mul ℝ ℝ) volume t : ℝ) : ℂ) =
      (fz ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] gz) t := fun t ↦ by
    have hcoe : ((∫ x : ℝ, f x * g (t - x) : ℝ) : ℂ) =
        ∫ x : ℝ, ((f x * g (t - x) : ℝ) : ℂ) := (integral_ofReal (𝕜 := ℂ)).symm
    rw [MeasureTheory.posConvolution_mul_eq_convolution_of_nonpos hf_np hg_np,
      MeasureTheory.convolution_mul, MeasureTheory.convolution_mul, hcoe, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hexp : Complex.exp (-(z * (t : ℂ))) =
        Complex.exp (-(z * (x : ℂ))) * Complex.exp (-(z * ((t - x : ℝ) : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    dsimp only [fz, gz]
    rw [hexp]
    push_cast
    ring
  rw [integral_congr_ae (ae_of_all _ hpt)]
  exact hconv

private lemma integral_exp_neg_mul_responseRateDensity {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 1 ≤ N)
    {z : ℂ} (hz : 0 ≤ z.re) :
    ∫ t : ℝ, Complex.exp (-(z * (t : ℂ))) * (responseRateDensity τ N t : ℂ) =
      (1 + z + ((τ⁻¹ : ℝ) : ℂ))⁻¹ ^ N := by
  have hz' : -(1 + τ⁻¹) < z.re := by linarith [inv_pos.mpr hτ]
  have hlap := multiTrialResponseLaplace_eq_sum_geom hτ hN (M := 1) le_rfl hz'
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, pow_one] at hlap
  have hs0 : 1 - detachmentLaplace τ N 0 = (singleTrialProb τ N : ℂ) := by
    rw [detachmentLaplace_zero hτ N]; push_cast; ring
  have hp_pos : 0 < singleTrialProb τ N := singleTrialProb_pos hτ N
  have hp0 : (singleTrialProb τ N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
  have hmeas : Measurable (multiTrialResponseDensity τ N 1) := by
    refine measurable_const.mul ?_
    simp_rw [Finset.range_one, Finset.sum_singleton, iterPosConv_zero]
    exact measurable_responseRateDensity τ N
  rw [hs0, multiTrialResponseLaplace_def,
    multiTrialResponseTimeMeasure_eq_withDensity hτ N 1,
    TauCeti.Probability.integral_withDensity_ofReal hmeas.aemeasurable
      (ae_of_all _ (multiTrialResponseDensity_nonneg hτ.le N 1))] at hlap
  have hcongr : ∫ t : ℝ, multiTrialResponseDensity τ N 1 t • Complex.exp (-(z * (t : ℂ))) =
      ((singleTrialProb τ N : ℂ))⁻¹ *
        ∫ t : ℝ, Complex.exp (-(z * (t : ℂ))) * (responseRateDensity τ N t : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [Complex.real_smul, multiTrialResponseDensity_def, Finset.range_one,
      Finset.sum_singleton, iterPosConv_zero, multiTrialProb_def, pow_one, sub_sub_cancel]
    push_cast; ring
  rw [hcongr] at hlap
  apply mul_left_cancel₀ (inv_ne_zero hp0)
  rw [hlap, div_eq_mul_inv, mul_comm ((singleTrialProb τ N : ℂ))⁻¹]

/-- Exact Laplace/Fourier transform of the `j`-th iterate `iterPosConv s r j` on `0 ≤ z.re`. -/
theorem integral_exp_neg_mul_iterPosConv {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 1 ≤ N) (j : ℕ)
    {z : ℂ} (hz : 0 ≤ z.re) :
    ∫ t : ℝ, Complex.exp (-(z * (t : ℂ))) *
        (iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t : ℂ) =
      detachmentLaplace τ N z ^ j * (1 + z + ((τ⁻¹ : ℝ) : ℂ))⁻¹ ^ N := by
  have hd_eq : ∫ t : ℝ, Complex.exp (-(z * (t : ℂ))) * (detachmentDensity τ N t : ℂ) =
      detachmentLaplace τ N z := by
    rw [detachmentLaplace_def, detachmentMeasure_def,
      TauCeti.Probability.integral_withDensity_ofReal
        (measurable_detachmentDensity τ N).aemeasurable
        (ae_of_all _ (detachmentDensity_nonneg hτ.le N))]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [Complex.real_smul, mul_comm]
  induction j with
  | zero =>
    rw [iterPosConv_zero, pow_zero, one_mul]
    exact integral_exp_neg_mul_responseRateDensity hτ hN hz
  | succ j ih =>
    have hp := iterPosConv_dr_props hτ N j
    rw [iterPosConv_succ,
      integral_exp_neg_mul_posConvolution_of_nonpos (measurable_detachmentDensity τ N) hp.1
        (detachmentDensity_nonneg hτ.le N) hp.2.2.1 (integrable_detachmentDensity hτ N) hp.2.1
        (fun _ ↦ detachmentDensity_of_nonpos) hp.2.2.2 hz,
      hd_eq, ih, pow_succ', mul_assoc]

/-- Exact total mass `∫ iterPosConv s r j = (1 - p(τ))^j * p(τ)`. -/
theorem integral_iterPosConv_detachment_responseRate {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 1 ≤ N)
    (j : ℕ) :
    ∫ t : ℝ, iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t =
      (1 - singleTrialProb τ N) ^ j * singleTrialProb τ N := by
  have hc := integral_exp_neg_mul_iterPosConv hτ hN j (z := 0) (by simp)
  have h1τ : (1 : ℂ) + (0 : ℂ) + ((τ⁻¹ : ℝ) : ℂ) = ((1 + τ) / τ : ℝ) := by
    have hτ0 : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
    push_cast; field_simp [hτ0]; ring
  rw [detachmentLaplace_zero hτ N, h1τ] at hc
  simp only [zero_mul, neg_zero, Complex.exp_zero, one_mul] at hc
  have hcoe : ∫ t : ℝ, (iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t : ℂ) =
      ((∫ t : ℝ, iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ)
  rw [hcoe] at hc
  have hr : (((∫ t : ℝ, iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t : ℝ) :
      ℂ)) = (((1 - singleTrialProb τ N) ^ j * singleTrialProb τ N : ℝ) : ℂ) := by
    rw [hc, singleTrialProb_def]
    push_cast
    rw [inv_div]
  exact Complex.ofReal_injective hr

/-- Pointwise upper bound on `iterPosConv s r (j + 1)` by `τ⁻¹ * (1 - p)^j * p`. -/
theorem iterPosConv_detachment_responseRate_le {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 1 ≤ N)
    (j : ℕ) (t : ℝ) :
    iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) (j + 1) t ≤
      τ⁻¹ * ((1 - singleTrialProb τ N) ^ j * singleTrialProb τ N) := by
  let h := iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j
  have hp := iterPosConv_dr_props hτ N j
  rw [iterPosConv_succ, MeasureTheory.posConvolution_mul_comm,
    MeasureTheory.posConvolution_mul_eq_convolution_of_nonpos hp.2.2.2
      (fun _ ↦ detachmentDensity_of_nonpos),
    MeasureTheory.convolution_mul]
  calc ∫ x : ℝ, h x * detachmentDensity τ N (t - x)
      ≤ ∫ x : ℝ, h x * τ⁻¹ := by
        refine integral_mono ?_ (hp.2.1.mul_const τ⁻¹) fun x ↦ ?_
        · have hmeas : Measurable fun x : ℝ ↦ h x * detachmentDensity τ N (t - x) :=
            hp.1.mul ((measurable_detachmentDensity τ N).comp (measurable_const.sub measurable_id))
          refine (hp.2.1.const_mul τ⁻¹).mono' hmeas.aestronglyMeasurable
            (ae_of_all _ fun x ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp.2.2.1 x),
            abs_of_nonneg (detachmentDensity_nonneg hτ.le N _), mul_comm τ⁻¹]
          exact mul_le_mul_of_nonneg_left (detachmentDensity_le_inv hτ N _) (hp.2.2.1 x)
        · exact mul_le_mul_of_nonneg_left (detachmentDensity_le_inv hτ N _) (hp.2.2.1 x)
    _ = τ⁻¹ * ∫ x : ℝ, h x := by rw [integral_mul_const, mul_comm]
    _ = τ⁻¹ * ((1 - singleTrialProb τ N) ^ j * singleTrialProb τ N) := by
        rw [integral_iterPosConv_detachment_responseRate hτ hN j]

/-! ### Section 2: Unrestricted series `u_∞`, moments, and Fourier transform -/

/-- Infinite-trial unrestricted response-time density `u_∞(t) = ∑' j, (s^{*+ j} *+ r)(t)`. -/
noncomputable def unlimitedResponseDensity (τ : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑' j : ℕ, iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t

/-- Definitional unfolding of `unlimitedResponseDensity`. -/
theorem unlimitedResponseDensity_def (τ : ℝ) (N : ℕ) (t : ℝ) :
    unlimitedResponseDensity τ N t =
      ∑' j : ℕ, iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t := rfl

private lemma summable_iterPosConv_bound {τ : ℝ} (hτ : 0 < τ) (N : ℕ) :
    Summable (fun j : ℕ ↦
      if j = 0 then (1 : ℝ) else τ⁻¹ * ((1 - singleTrialProb τ N) ^ (j - 1) *
        singleTrialProb τ N)) := by
  have hp_pos : 0 < singleTrialProb τ N := singleTrialProb_pos hτ N
  have hp_le : singleTrialProb τ N ≤ 1 := singleTrialProb_le_one hτ.le N
  have hgeom : Summable (fun j : ℕ ↦ (1 - singleTrialProb τ N) ^ j) :=
    summable_geometric_of_lt_one (by linarith) (by linarith)
  have htail : Summable (fun j : ℕ ↦
      τ⁻¹ * ((1 - singleTrialProb τ N) ^ j * singleTrialProb τ N)) :=
    (hgeom.mul_right _).mul_left _
  rw [← summable_nat_add_iff 1]
  refine htail.congr fun j ↦ ?_
  simp

private lemma iterPosConv_norm_le_bound {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 1 ≤ N) (j : ℕ)
    (t : ℝ) :
    ‖iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t‖ ≤
      if j = 0 then (1 : ℝ) else τ⁻¹ * ((1 - singleTrialProb τ N) ^ (j - 1) *
        singleTrialProb τ N) := by
  have hp := iterPosConv_dr_props hτ N j
  rw [Real.norm_eq_abs, abs_of_nonneg (hp.2.2.1 t)]
  cases j with
  | zero => simp [responseRateDensity_le_one hτ hN t]
  | succ j =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    exact iterPosConv_detachment_responseRate_le hτ hN j t

/-- Summability of the infinite series defining `unlimitedResponseDensity τ N t` at every `t`. -/
theorem summable_iterPosConv_detachment_responseRate {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 1 ≤ N)
    (t : ℝ) :
    Summable (fun j : ℕ ↦ iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t) :=
  Summable.of_norm_bounded (summable_iterPosConv_bound hτ N)
    (fun j ↦ iterPosConv_norm_le_bound hτ hN j t)

/-- Nonnegativity of `unlimitedResponseDensity` for `0 ≤ τ`. -/
theorem unlimitedResponseDensity_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (N : ℕ) (t : ℝ) :
    0 ≤ unlimitedResponseDensity τ N t := by
  rw [unlimitedResponseDensity_def]
  refine tsum_nonneg fun j ↦ ?_
  induction j generalizing t with
  | zero => exact responseRateDensity_nonneg τ N t
  | succ j ih =>
    rcases le_or_gt t 0 with ht | ht
    · rw [iterPosConv_succ, posConvolution_apply_of_nonpos _ _ _ _ ht]
    · rw [iterPosConv_succ, posConvolution_mul_apply_of_pos _ _ ht]
      exact intervalIntegral.integral_nonneg ht.le fun s _ ↦
        mul_nonneg (detachmentDensity_nonneg hτ N s) (ih (t - s))

/-- Vanishing of `unlimitedResponseDensity` on `(-∞, 0]`. -/
@[simp]
theorem unlimitedResponseDensity_of_nonpos (τ : ℝ) (N : ℕ) {t : ℝ} (ht : t ≤ 0) :
    unlimitedResponseDensity τ N t = 0 := by
  rw [unlimitedResponseDensity_def]
  have hzero : ∀ j : ℕ, iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t = 0 := by
    intro j
    cases j with
    | zero => exact responseRateDensity_of_nonpos ht
    | succ j => rw [iterPosConv_succ, posConvolution_apply_of_nonpos _ _ _ _ ht]
  simp [hzero]

/-- Continuity of `unlimitedResponseDensity τ N` on `ℝ` for `τ > 0` and `N ≥ 2`. -/
theorem continuous_unlimitedResponseDensity {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 2 ≤ N) :
    Continuous (unlimitedResponseDensity τ N) := by
  have hN1 : 1 ≤ N := by omega
  have hcont : ∀ j : ℕ,
      Continuous (iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j) := by
    intro j
    cases j with
    | zero => exact continuous_responseRateDensity τ hN
    | succ j =>
      have hp := iterPosConv_dr_props hτ N j
      exact continuous_posConvolution_detachment hτ N hp.1 hp.2.1 hp.2.2.2
  change Continuous (fun t ↦ ∑' j : ℕ,
    iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t)
  exact continuous_tsum hcont (summable_iterPosConv_bound hτ N)
    (fun j t ↦ iterPosConv_norm_le_bound hτ hN1 j t)

/-- Measurability of `unlimitedResponseDensity τ N` for `τ > 0` and `N ≥ 1`. -/
theorem measurable_unlimitedResponseDensity {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 1 ≤ N) :
    Measurable (unlimitedResponseDensity τ N) := by
  have hpart : ∀ n : ℕ, Measurable (fun t : ℝ ↦ ∑ j ∈ Finset.range n,
      iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t) := fun n ↦
    Finset.measurable_sum _ fun j _ ↦ (iterPosConv_dr_props hτ N j).1
  refine measurable_of_tendsto_metrizable hpart (tendsto_pi_nhds.mpr fun t ↦ ?_)
  exact (summable_iterPosConv_detachment_responseRate hτ hN t).hasSum.tendsto_sum_nat

private lemma integrable_and_integral_mul_posConv_of_nonpos {f g : ℝ → ℝ}
    (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    (hf1 : Integrable (fun t ↦ t * f t) volume) (hg1 : Integrable (fun t ↦ t * g t) volume)
    (hf_np : ∀ t ≤ 0, f t = 0) (hg_np : ∀ t ≤ 0, g t = 0) :
    let h := MeasureTheory.posConvolution f g (ContinuousLinearMap.mul ℝ ℝ) volume
    Integrable (fun t ↦ t * h t) volume ∧
      ∫ t : ℝ, t * h t = (∫ t : ℝ, t * f t) * (∫ t : ℝ, g t) +
        (∫ t : ℝ, f t) * (∫ t : ℝ, t * g t) := by
  intro h
  let f1 : ℝ → ℝ := fun t ↦ t * f t
  let g1 : ℝ → ℝ := fun t ↦ t * g t
  have h1_conv := hf1.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hg_int
  have h2_conv := hf_int.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hg1
  have hae : (fun t : ℝ ↦ t * h t) =ᵐ[volume]
      (fun t : ℝ ↦ (f1 ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) t +
        (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g1) t) := by
    filter_upwards [hf1.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hg_int,
      hf_int.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hg1] with t h1t h2t
    dsimp only [h]
    rw [MeasureTheory.posConvolution_mul_eq_convolution_of_nonpos hf_np hg_np,
      MeasureTheory.convolution_mul, MeasureTheory.convolution_mul,
      MeasureTheory.convolution_mul, ← integral_const_mul]
    have hsplit : (fun x : ℝ ↦ t * (f x * g (t - x))) =
        fun x : ℝ ↦ f1 x * g (t - x) + f x * g1 (t - x) := funext fun x ↦ by
      dsimp only [f1, g1]; ring
    rw [hsplit]
    exact integral_add h1t.integrable h2t.integrable
  refine ⟨(h1_conv.add h2_conv).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_add h1_conv h2_conv,
    MeasureTheory.integral_convolution (L := ContinuousLinearMap.mul ℝ ℝ) hf1 hg_int,
    MeasureTheory.integral_convolution (L := ContinuousLinearMap.mul ℝ ℝ) hf_int hg1]
  simp only [ContinuousLinearMap.mul_apply']

private lemma integrable_and_integral_mul_iterPosConv {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 1 ≤ N) :
    ∀ j : ℕ,
      Integrable (fun t : ℝ ↦ t * iterPosConv (detachmentDensity τ N)
        (responseRateDensity τ N) j t) volume ∧
      ∫ t : ℝ, t * iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t ≤
        (j : ℝ) * (1 - singleTrialProb τ N) ^ (j - 1) *
          (∫ t : ℝ, t * detachmentDensity τ N t) +
        (1 - singleTrialProb τ N) ^ j * (∫ t : ℝ, t * responseRateDensity τ N t) := by
  have hs1 : Integrable (fun t : ℝ ↦ t * detachmentDensity τ N t) volume := by
    simpa using integrable_pow_mul_detachmentDensity hτ N 1
  have hr1 : Integrable (fun t : ℝ ↦ t * responseRateDensity τ N t) volume :=
    integrable_mul_responseRateDensity hτ hN
  have hs_nn : 0 ≤ ∫ t : ℝ, t * detachmentDensity τ N t :=
    integral_nonneg fun t ↦ by
      by_cases ht : 0 ≤ t
      · exact mul_nonneg ht (detachmentDensity_nonneg hτ.le N t)
      · simp [detachmentDensity_of_nonpos (not_le.mp ht).le]
  have hp_pos : 0 < singleTrialProb τ N := singleTrialProb_pos hτ N
  have hp_le : singleTrialProb τ N ≤ 1 := singleTrialProb_le_one hτ.le N
  have ha_nn : 0 ≤ 1 - singleTrialProb τ N := by linarith
  intro j
  induction j with
  | zero => exact ⟨hr1, by simp⟩
  | succ j ih =>
    have hp := iterPosConv_dr_props hτ N j
    have hstep := integrable_and_integral_mul_posConv_of_nonpos (integrable_detachmentDensity hτ N)
      hp.2.1 hs1 ih.1 (fun _ ↦ detachmentDensity_of_nonpos) hp.2.2.2
    refine ⟨hstep.1, ?_⟩
    rw [iterPosConv_succ, hstep.2, integral_iterPosConv_detachment_responseRate hτ hN j,
      integral_detachmentDensity hτ N]
    set a := 1 - singleTrialProb τ N
    set p := singleTrialProb τ N
    set Ms := ∫ t : ℝ, t * detachmentDensity τ N t
    set Mr := ∫ t : ℝ, t * responseRateDensity τ N t
    have h1 : Ms * (a ^ j * p) ≤ Ms * a ^ j := by
      have : a ^ j * p ≤ a ^ j * 1 := mul_le_mul_of_nonneg_left hp_le (pow_nonneg ha_nn j)
      rw [mul_one] at this
      exact mul_le_mul_of_nonneg_left this hs_nn
    have h2 : a * ∫ t : ℝ, t * iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t ≤
        a * ((j : ℝ) * a ^ (j - 1) * Ms + a ^ j * Mr) :=
      mul_le_mul_of_nonneg_left ih.2 ha_nn
    cases j with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, pow_one, mul_one,
        Nat.sub_self, Nat.cast_one, one_mul] at h1 h2 ⊢
      linarith
    | succ j =>
      simp only [Nat.add_sub_cancel] at h2 ⊢
      calc Ms * (a ^ (j + 1) * p) +
          a * ∫ t : ℝ, t * iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) (j + 1) t
          ≤ Ms * a ^ (j + 1) + a * (((j + 1 : ℕ) : ℝ) * a ^ j * Ms + a ^ (j + 1) * Mr) := by
              linarith
        _ = (↑(j + 1 + 1) : ℝ) * a ^ (j + 1) * Ms + a ^ (j + 1 + 1) * Mr := by
              push_cast; rw [pow_succ]; ring

/-- Integrability of `unlimitedResponseDensity τ N` on `ℝ` for `τ > 0` and `N ≥ 1`. -/
theorem integrable_unlimitedResponseDensity {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 1 ≤ N) :
    Integrable (unlimitedResponseDensity τ N) volume := by
  have hp_pos : 0 < singleTrialProb τ N := singleTrialProb_pos hτ N
  have hp_le : singleTrialProb τ N ≤ 1 := singleTrialProb_le_one hτ.le N
  have hsum_int : Summable (fun j : ℕ ↦ (1 - singleTrialProb τ N) ^ j * singleTrialProb τ N) :=
    (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_right _
  refine ⟨(measurable_unlimitedResponseDensity hτ hN).aestronglyMeasurable, ?_⟩
  have hle_pt : ∀ t : ℝ, ‖unlimitedResponseDensity τ N t‖ₑ ≤
      ∑' j : ℕ, ‖iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t‖ₑ := fun t ↦ by
    rw [unlimitedResponseDensity_def]
    exact eNorm_tsum_le_tsum_eNorm
  calc ∫⁻ t : ℝ, ‖unlimitedResponseDensity τ N t‖ₑ
      ≤ ∫⁻ t : ℝ, ∑' j : ℕ,
          ‖iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t‖ₑ :=
          lintegral_mono hle_pt
    _ = ∑' j : ℕ, ∫⁻ t : ℝ,
          ‖iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t‖ₑ :=
          lintegral_tsum fun j ↦ (iterPosConv_dr_props hτ N j).1.aemeasurable.eNorm
    _ = ∑' j : ℕ, ENNReal.ofReal ((1 - singleTrialProb τ N) ^ j * singleTrialProb τ N) := by
          refine tsum_congr fun j ↦ ?_
          have hp := iterPosConv_dr_props hτ N j
          rw [← ofReal_integral_norm_eq_lintegral_eNorm hp.2.1]
          congr 1
          have hcongr : ∫ t : ℝ,
              ‖iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t‖ =
              ∫ t : ℝ, iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t :=
            integral_congr_ae (ae_of_all _ fun t ↦ by
              simp_rw [Real.norm_eq_abs]; exact abs_of_nonneg (hp.2.2.1 t))
          rw [hcongr, integral_iterPosConv_detachment_responseRate hτ hN j]
    _ = ENNReal.ofReal (∑' j : ℕ, (1 - singleTrialProb τ N) ^ j * singleTrialProb τ N) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun j ↦ mul_nonneg (pow_nonneg (by linarith) j) hp_pos.le) hsum_int).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Integrability of `t ↦ t * unlimitedResponseDensity τ N t` on `ℝ` for `τ > 0` and `N ≥ 1`. -/
theorem integrable_mul_unlimitedResponseDensity {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 1 ≤ N) :
    Integrable (fun t : ℝ ↦ t * unlimitedResponseDensity τ N t) volume := by
  have hp_pos : 0 < singleTrialProb τ N := singleTrialProb_pos hτ N
  have hp_le : singleTrialProb τ N ≤ 1 := singleTrialProb_le_one hτ.le N
  have ha_nn : 0 ≤ 1 - singleTrialProb τ N := by linarith
  have ha_lt : 1 - singleTrialProb τ N < 1 := by linarith
  let b : ℕ → ℝ := fun j ↦
    (j : ℝ) * (1 - singleTrialProb τ N) ^ (j - 1) * (∫ t : ℝ, t * detachmentDensity τ N t) +
      (1 - singleTrialProb τ N) ^ j * (∫ t : ℝ, t * responseRateDensity τ N t)
  have hb_sum : Summable b := by
    have hgeom : Summable (fun j : ℕ ↦ (1 - singleTrialProb τ N) ^ j) :=
      summable_geometric_of_lt_one ha_nn ha_lt
    have hlin : Summable (fun j : ℕ ↦ (j : ℝ) * (1 - singleTrialProb τ N) ^ j) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1
        (by rw [Real.norm_eq_abs, abs_of_nonneg ha_nn]; exact ha_lt)
    have hshift : Summable (fun j : ℕ ↦ (j : ℝ) * (1 - singleTrialProb τ N) ^ (j - 1)) := by
      rw [← summable_nat_add_iff 1]
      simpa [Nat.cast_add, add_mul] using hlin.add hgeom
    exact (hshift.mul_right _).add (hgeom.mul_right _)
  have hle_pt : ∀ t : ℝ, ‖t * unlimitedResponseDensity τ N t‖ₑ ≤
      ∑' j : ℕ, ‖t * iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t‖ₑ :=
    fun t ↦ by
      rw [unlimitedResponseDensity_def,
        ← (summable_iterPosConv_detachment_responseRate hτ hN t).tsum_mul_left]
      exact eNorm_tsum_le_tsum_eNorm
  have hint_norm_summable : Summable (fun j : ℕ ↦
      ∫ t : ℝ, ‖t * iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t‖) := by
    refine Summable.of_nonneg_of_le (fun j ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun j ↦ ?_) hb_sum
    have hp := iterPosConv_dr_props hτ N j
    have hcongr : ∫ t : ℝ, ‖t * iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t‖ =
        ∫ t : ℝ, t * iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t :=
      integral_congr_ae (ae_of_all _ fun t ↦ by
        simp_rw [Real.norm_eq_abs]
        by_cases ht : 0 ≤ t
        · exact abs_of_nonneg (mul_nonneg ht (hp.2.2.1 t))
        · simp [hp.2.2.2 t (not_le.mp ht).le])
    rw [hcongr]
    exact (integrable_and_integral_mul_iterPosConv hτ hN j).2
  refine ⟨(measurable_id.mul (measurable_unlimitedResponseDensity hτ hN)).aestronglyMeasurable, ?_⟩
  calc ∫⁻ t : ℝ, ‖t * unlimitedResponseDensity τ N t‖ₑ
      ≤ ∫⁻ t : ℝ, ∑' j : ℕ,
          ‖t * iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t‖ₑ :=
          lintegral_mono hle_pt
    _ = ∑' j : ℕ, ∫⁻ t : ℝ,
          ‖t * iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t‖ₑ :=
          lintegral_tsum fun j ↦
            (measurable_id.mul (iterPosConv_dr_props hτ N j).1).aemeasurable.eNorm
    _ = ∑' j : ℕ, ENNReal.ofReal
          (∫ t : ℝ, ‖t * iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t‖) :=
          tsum_congr fun j ↦
            (ofReal_integral_norm_eq_lintegral_eNorm
              (integrable_and_integral_mul_iterPosConv hτ hN j).1).symm
    _ = ENNReal.ofReal (∑' j : ℕ,
          ∫ t : ℝ, ‖t * iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t‖) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun j ↦ integral_nonneg fun _ ↦ norm_nonneg _) hint_norm_summable).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Exact Fourier transform of `unlimitedResponseDensity τ N` for `τ > 0` and `N ≥ 1`:
`𝓕 u_∞ w = (1 + τ (2π w i)) / (1 + τ (2π w i) (1 + 2π w i + τ⁻¹)^N)`. -/
theorem fourier_unlimitedResponseDensity {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 1 ≤ N) (w : ℝ) :
    𝓕 (fun t : ℝ ↦ (unlimitedResponseDensity τ N t : ℂ)) w =
      (1 + (τ : ℂ) * (((2 * Real.pi * w : ℝ) : ℂ) * Complex.I)) /
        (1 + (τ : ℂ) * (((2 * Real.pi * w : ℝ) : ℂ) * Complex.I) *
          (1 + (((2 * Real.pi * w : ℝ) : ℂ) * Complex.I) + ((τ⁻¹ : ℝ) : ℂ)) ^ N) := by
  let z : ℂ := ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I
  have hz_re : z.re = 0 := by simp [z]
  have hterm : ∀ j : ℕ, Integrable (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) *
      (iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t : ℂ)) volume := fun j ↦
    let hp := iterPosConv_dr_props hτ N j
    integrable_exp_neg_mul_real_of_nonpos hp.1 hp.2.2.1 hp.2.1 hp.2.2.2 hz_re.ge
  have hp_pos : 0 < singleTrialProb τ N := singleTrialProb_pos hτ N
  have hp_le : singleTrialProb τ N ≤ 1 := singleTrialProb_le_one hτ.le N
  have hsum_norm : Summable (fun j : ℕ ↦
      ∫ t : ℝ, ‖Complex.exp (-(z * (t : ℂ))) *
        (iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t : ℂ)‖) := by
    have hgeom : Summable (fun j : ℕ ↦ (1 - singleTrialProb τ N) ^ j * singleTrialProb τ N) :=
      (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_right _
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun j ↦ ?_) hgeom
    have hp := iterPosConv_dr_props hτ N j
    have hcongr : ∫ t : ℝ, ‖Complex.exp (-(z * (t : ℂ))) *
        (iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t : ℂ)‖ =
        ∫ t : ℝ, iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t := by
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp_rw [norm_mul, Complex.norm_exp]
      rw [show (-(z * (t : ℂ))).re = 0 by simp [z], Real.exp_zero,
        one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp.2.2.1 t)]
    rw [hcongr, integral_iterPosConv_detachment_responseRate hτ hN j]
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hpt : (fun t : ℝ ↦ Complex.exp (↑(-2 * Real.pi * t * w) * Complex.I) •
      (unlimitedResponseDensity τ N t : ℂ)) =
      fun t : ℝ ↦ ∑' j : ℕ, Complex.exp (-(z * (t : ℂ))) *
        (iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t : ℂ) := by
    ext t
    have hexp_eq : Complex.exp (↑(-2 * Real.pi * t * w) * Complex.I) =
        Complex.exp (-(z * (t : ℂ))) := by
      apply congrArg Complex.exp
      dsimp only [z]; push_cast; ring
    have hsum_c : Summable (fun j : ℕ ↦
        (iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t : ℂ)) :=
      Complex.ofRealCLM.summable (summable_iterPosConv_detachment_responseRate hτ hN t)
    rw [smul_eq_mul, hexp_eq, unlimitedResponseDensity_def,
      Complex.ofReal_tsum, hsum_c.tsum_mul_left]
  rw [hpt, ← MeasureTheory.integral_tsum_of_summable_integral_norm hterm hsum_norm]
  simp_rw [integral_exp_neg_mul_iterPosConv hτ hN _ hz_re.ge, tsum_mul_right]
  have hnorm_s : ‖detachmentLaplace τ N z‖ < 1 :=
    (norm_detachmentLaplace_le hτ N hz_re.ge).1.trans_lt (norm_detachmentLaplace_le hτ N hz_re.ge).2
  rw [tsum_geometric_of_norm_lt_one hnorm_s]
  have hz_half : -(1 + τ⁻¹) < z.re := by rw [hz_re]; linarith [inv_pos.mpr hτ]
  have hz_ne : z ≠ -((τ⁻¹ : ℝ) : ℂ) := fun h0 ↦ by
    have hre := congr_arg Complex.re h0
    rw [hz_re, Complex.neg_re, Complex.ofReal_re] at hre
    linarith [inv_pos.mpr hτ]
  have h1τz_ne : 1 + (τ : ℂ) * z ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hz_re, mul_zero, add_zero, Complex.zero_re] at hre
    norm_num at hre
  have hW_ne : 1 + z + ((τ⁻¹ : ℝ) : ℂ) ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, hz_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [inv_pos.mpr hτ]
  have h1s_ne : 1 - detachmentLaplace τ N z ≠ 0 :=
    sub_ne_zero.mpr (detachmentLaplace_ne_one_of_re_nonneg hτ N hz_re.ge).symm
  rw [detachmentLaplace_eq hτ N hz_half hz_ne] at h1s_ne ⊢
  set W : ℂ := 1 + z + ((τ⁻¹ : ℝ) : ℂ)
  have hpow : W ^ N * W⁻¹ ^ N = 1 := by rw [← mul_pow, mul_inv_cancel₀ hW_ne, one_pow]
  have h1s_eq : 1 - (1 + (τ : ℂ) * z)⁻¹ * (1 - W⁻¹ ^ N) =
      (1 + (τ : ℂ) * z)⁻¹ * W⁻¹ ^ N * (1 + (τ : ℂ) * z * W ^ N) := by
    apply mul_left_cancel₀ h1τz_ne
    have hcancel_l : (1 + (τ : ℂ) * z) * ((1 + (τ : ℂ) * z)⁻¹ * (1 - W⁻¹ ^ N)) =
        1 - W⁻¹ ^ N := mul_inv_cancel_left₀ h1τz_ne _
    have hcancel_r : (1 + (τ : ℂ) * z) *
        ((1 + (τ : ℂ) * z)⁻¹ * W⁻¹ ^ N * (1 + (τ : ℂ) * z * W ^ N)) =
        W⁻¹ ^ N * (1 + (τ : ℂ) * z * W ^ N) := by
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h1τz_ne, one_mul]
    calc (1 + (τ : ℂ) * z) * (1 - (1 + (τ : ℂ) * z)⁻¹ * (1 - W⁻¹ ^ N))
        = (1 + (τ : ℂ) * z) - (1 - W⁻¹ ^ N) := by rw [mul_sub, mul_one, hcancel_l]
      _ = (W ^ N * W⁻¹ ^ N) * ((τ : ℂ) * z) + W⁻¹ ^ N := by rw [hpow, one_mul]; ring
      _ = W⁻¹ ^ N * (1 + (τ : ℂ) * z * W ^ N) := by ring
      _ = (1 + (τ : ℂ) * z) * ((1 + (τ : ℂ) * z)⁻¹ * W⁻¹ ^ N * (1 + (τ : ℂ) * z * W ^ N)) :=
          hcancel_r.symm
  have hB_ne : 1 + (τ : ℂ) * z * W ^ N ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1s_eq
    exact h1s_ne h1s_eq
  rw [h1s_eq]
  have hW_pow_ne : W⁻¹ ^ N ≠ 0 := pow_ne_zero N (inv_ne_zero hW_ne)
  dsimp only [z] at h1τz_ne hW_pow_ne hB_ne ⊢
  field_simp [h1τz_ne, hW_pow_ne, hB_ne]

/-! ### Section 3: Finite-`M` truncation identity and rescaled `U_N` -/

private lemma isFiniteMeasure_convPower {μ : Measure ℝ} [IsFiniteMeasure μ] (m : ℕ) :
    IsFiniteMeasure (μ.convolutionPower m) := by
  induction m with
  | zero => rw [Measure.convolutionPower_zero]; infer_instance
  | succ m ih => rw [Measure.convolutionPower_succ]; infer_instance

private lemma iterPosConv_add_right (f g : ℝ → ℝ) (k m : ℕ) :
    iterPosConv f g (k + m) = iterPosConv f (iterPosConv f g k) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc, iterPosConv_succ, ih, iterPosConv_succ]

private lemma iterPosConv_detachment_assoc {τ : ℝ} (hτ : 0 < τ) (N : ℕ) {g : ℝ → ℝ}
    (hg_m : Measurable g) (hg_nn : ∀ t, 0 ≤ g t) (hg_int : Integrable g volume)
    (hg_np : ∀ t ≤ 0, g t = 0) {B : ℝ} (hg_bd : ∀ t, ‖g t‖ ≤ B) (m : ℕ) (t : ℝ) :
    iterPosConv (detachmentDensity τ N) g m t =
      ∫ y : ℝ, g (t - y) ∂((detachmentMeasure τ N).convolutionPower m) := by
  have : IsFiniteMeasure (detachmentMeasure τ N) := isFiniteMeasure_detachmentMeasure hτ N
  induction m generalizing t with
  | zero =>
    rw [Measure.convolutionPower_zero, iterPosConv_zero,
      integral_dirac' (fun y ↦ g (t - y)) 0
        (hg_m.comp (measurable_const.sub measurable_id)).stronglyMeasurable]
    simp
  | succ m ih =>
    let ν := (detachmentMeasure τ N).convolutionPower m
    have : IsFiniteMeasure ν := isFiniteMeasure_convPower m
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦ g (t - (p.1 + p.2)))
        (ν.prod (detachmentMeasure τ N)) :=
      (integrable_const B).mono'
        ((hg_m.comp (measurable_const.sub measurable_add)).aestronglyMeasurable)
        (ae_of_all _ fun p ↦ hg_bd _)
    have hconv_eq : ∫ z : ℝ, g (t - z) ∂((detachmentMeasure τ N).convolutionPower (m + 1)) =
        ∫ x : ℝ, (∫ y : ℝ, g ((t - x) - y) ∂ν) ∂(detachmentMeasure τ N) := by
      rw [Measure.convolutionPower_succ, integral_conv]
      · rw [← integral_prod _ hint_prod, integral_prod_symm _ hint_prod]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        ring_nf
      · refine (integrable_const B).mono'
          ((hg_m.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
          (ae_of_all _ fun z ↦ hg_bd _)
    rw [hconv_eq]
    have hih : ∫ x : ℝ, (∫ y : ℝ, g ((t - x) - y) ∂ν) ∂(detachmentMeasure τ N) =
        ∫ x : ℝ, iterPosConv (detachmentDensity τ N) g m (t - x) ∂(detachmentMeasure τ N) :=
      integral_congr_ae (ae_of_all _ fun x ↦ (ih (t - x)).symm)
    rw [hih, detachmentMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
      (measurable_detachmentDensity τ N).aemeasurable
      (ae_of_all _ (detachmentDensity_nonneg hτ.le N))]
    have hm_np := (iterPosConv_nonpos_props (measurable_detachmentDensity τ N) hg_m
      (detachmentDensity_nonneg hτ.le N) hg_nn
      (integrable_detachmentDensity hτ N) hg_int
      (fun _ ↦ detachmentDensity_of_nonpos) hg_np m).2.2.2
    rw [iterPosConv_succ,
      MeasureTheory.posConvolution_mul_eq_convolution_of_nonpos
        (fun _ ↦ detachmentDensity_of_nonpos) hm_np,
      MeasureTheory.convolution_mul]
    rfl

/-- Exact finite-`M` remainder formula for `multiTrialResponseDensity`:
`p_M * Ψ_M(t) = u_∞(t) - ∫ y, u_∞(t - y) ∂(s^{*M})(y)`. -/
theorem multiTrialResponseDensity_mul_prob_eq_sub {τ : ℝ} (hτ : 0 < τ) {N M : ℕ} (hN : 1 ≤ N)
    (hM : 1 ≤ M) (t : ℝ) :
    multiTrialProb τ N M * multiTrialResponseDensity τ N M t =
      unlimitedResponseDensity τ N t -
        ∫ y : ℝ, unlimitedResponseDensity τ N (t - y)
          ∂((detachmentMeasure τ N).convolutionPower M) := by
  have hp_pos : 0 < multiTrialProb τ N M := by
    rw [multiTrialProb_def, sub_pos]
    exact pow_lt_one₀ (by linarith [singleTrialProb_le_one hτ.le N])
      (by linarith [singleTrialProb_pos hτ N]) (Nat.ne_of_gt hM)
  have hlhs : multiTrialProb τ N M * multiTrialResponseDensity τ N M t =
      ∑ j ∈ Finset.range M, iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) j t := by
    rw [multiTrialResponseDensity_def, ← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul]
  have hsplit := (summable_iterPosConv_detachment_responseRate hτ hN t).sum_add_tsum_nat_add M
  rw [← unlimitedResponseDensity_def] at hsplit
  have hsub : unlimitedResponseDensity τ N t -
      multiTrialProb τ N M * multiTrialResponseDensity τ N M t =
      ∑' k : ℕ, iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) (k + M) t := by
    rw [hlhs]
    have hcomm : (∑' k : ℕ,
        iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) (M + k) t) =
        ∑' k : ℕ, iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) (k + M) t :=
      tsum_congr fun k ↦ by rw [Nat.add_comm]
    linarith
  let νM := (detachmentMeasure τ N).convolutionPower M
  have : IsFiniteMeasure (detachmentMeasure τ N) := isFiniteMeasure_detachmentMeasure hτ N
  have : IsFiniteMeasure νM := isFiniteMeasure_convPower M
  have hF_int : ∀ k : ℕ, Integrable
      (fun y : ℝ ↦ iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) k (t - y)) νM :=
    fun k ↦ by
      have hp := iterPosConv_dr_props hτ N k
      refine (integrable_const _).mono'
        ((hp.1.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ iterPosConv_norm_le_bound hτ hN k (t - y))
  have hF_sum : Summable (fun k : ℕ ↦ ∫ y : ℝ,
      ‖iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) k (t - y)‖ ∂νM) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) ((summable_iterPosConv_bound hτ N).mul_right (νM.real Set.univ))
    calc ∫ y : ℝ, ‖iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) k (t - y)‖ ∂νM
        ≤ ∫ _ : ℝ, (if k = 0 then (1 : ℝ) else τ⁻¹ *
            ((1 - singleTrialProb τ N) ^ (k - 1) * singleTrialProb τ N)) ∂νM :=
          integral_mono (hF_int k).norm (integrable_const _)
            (fun y ↦ iterPosConv_norm_le_bound hτ hN k (t - y))
      _ = (if k = 0 then (1 : ℝ) else τ⁻¹ *
            ((1 - singleTrialProb τ N) ^ (k - 1) * singleTrialProb τ N)) * νM.real Set.univ := by
          rw [integral_const, smul_eq_mul, mul_comm]
  have hterm_eq : ∀ k : ℕ,
      iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) (k + M) t =
        ∫ y : ℝ, iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) k (t - y) ∂νM :=
    fun k ↦ by
      have hp := iterPosConv_dr_props hτ N k
      rw [iterPosConv_add_right]
      exact iterPosConv_detachment_assoc hτ N hp.1 hp.2.2.1 hp.2.1 hp.2.2.2
        (fun _ ↦ iterPosConv_norm_le_bound hτ hN k _) M t
  have htsum_eq : ∑' k : ℕ,
      iterPosConv (detachmentDensity τ N) (responseRateDensity τ N) (k + M) t =
      ∫ y : ℝ, unlimitedResponseDensity τ N (t - y) ∂νM := by
    simp_rw [hterm_eq]
    rw [MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    rfl
  have hfin : unlimitedResponseDensity τ N t -
      multiTrialProb τ N M * multiTrialResponseDensity τ N M t =
      ∫ y : ℝ, unlimitedResponseDensity τ N (t - y) ∂νM := hsub.trans htsum_eq
  linarith

/-- Rescaled unrestricted response-time density `U_N(t) = τ * M * u_∞(τ * M * t)`. -/
noncomputable def speedUnlimitedDensity (τ : ℝ) (N M : ℕ) (t : ℝ) : ℝ :=
  (τ * (M : ℝ)) * unlimitedResponseDensity τ N (τ * (M : ℝ) * t)

/-- Definitional unfolding of `speedUnlimitedDensity`. -/
theorem speedUnlimitedDensity_def (τ : ℝ) (N M : ℕ) (t : ℝ) :
    speedUnlimitedDensity τ N M t =
      (τ * (M : ℝ)) * unlimitedResponseDensity τ N (τ * (M : ℝ) * t) := rfl

/-- Nonnegativity of `speedUnlimitedDensity` for `0 ≤ τ`. -/
theorem speedUnlimitedDensity_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (N M : ℕ) (t : ℝ) :
    0 ≤ speedUnlimitedDensity τ N M t :=
  mul_nonneg (mul_nonneg hτ (Nat.cast_nonneg M)) (unlimitedResponseDensity_nonneg hτ N _)

/-- Vanishing of `speedUnlimitedDensity` on `(-∞, 0]` for `0 ≤ τ`. -/
@[simp]
theorem speedUnlimitedDensity_of_nonpos {τ : ℝ} (hτ : 0 ≤ τ) (N M : ℕ) {t : ℝ} (ht : t ≤ 0) :
    speedUnlimitedDensity τ N M t = 0 := by
  rw [speedUnlimitedDensity_def,
    unlimitedResponseDensity_of_nonpos τ N
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hτ (Nat.cast_nonneg M)) ht),
    mul_zero]

/-- Continuity of `speedUnlimitedDensity τ N M` on `ℝ` for `τ > 0` and `N ≥ 2`. -/
theorem continuous_speedUnlimitedDensity {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 2 ≤ N) (M : ℕ) :
    Continuous (speedUnlimitedDensity τ N M) := by
  unfold speedUnlimitedDensity
  exact continuous_const.mul
    ((continuous_unlimitedResponseDensity hτ hN).comp (continuous_const.mul continuous_id))

/-- Integrability of `speedUnlimitedDensity τ N M` on `ℝ` for `τ > 0` and `N ≥ 1`. -/
theorem integrable_speedUnlimitedDensity {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 1 ≤ N) (M : ℕ) :
    Integrable (speedUnlimitedDensity τ N M) volume := by
  by_cases hM : M = 0
  · subst hM
    have h0 : speedUnlimitedDensity τ N 0 = fun _ ↦ 0 := funext fun t ↦ by
      rw [speedUnlimitedDensity_def, Nat.cast_zero, mul_zero, zero_mul]
    rw [h0]
    exact integrable_zero _ _ _
  · have hpos : τ * (M : ℝ) ≠ 0 := mul_ne_zero hτ.ne' (Nat.cast_ne_zero.mpr hM)
    exact ((integrable_comp_mul_left_iff (unlimitedResponseDensity τ N) hpos).mpr
      (integrable_unlimitedResponseDensity hτ hN)).const_mul _

/-- Integrability of `t ↦ t * speedUnlimitedDensity τ N M t` on `ℝ` for `τ > 0`, `N ≥ 1`. -/
theorem integrable_mul_speedUnlimitedDensity {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 1 ≤ N) (M : ℕ) :
    Integrable (fun t : ℝ ↦ t * speedUnlimitedDensity τ N M t) volume := by
  by_cases hM : M = 0
  · subst hM
    have h0 : (fun t : ℝ ↦ t * speedUnlimitedDensity τ N 0 t) = fun _ ↦ 0 := funext fun t ↦ by
      rw [speedUnlimitedDensity_def, Nat.cast_zero, mul_zero, zero_mul, mul_zero]
    rw [h0]
    exact integrable_zero _ _ _
  · have hpos : τ * (M : ℝ) ≠ 0 := mul_ne_zero hτ.ne' (Nat.cast_ne_zero.mpr hM)
    have hcomp : Integrable (fun t : ℝ ↦
        (τ * (M : ℝ) * t) * unlimitedResponseDensity τ N (τ * (M : ℝ) * t)) volume :=
      (integrable_comp_mul_left_iff
        (fun s : ℝ ↦ s * unlimitedResponseDensity τ N s) hpos).mpr
        (integrable_mul_unlimitedResponseDensity hτ hN)
    refine hcomp.congr (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [speedUnlimitedDensity_def]; ring

/-- Exact Fourier transform of `speedUnlimitedDensity τ N M` for `τ > 0`, `N ≥ 1`, `M ≥ 1`. -/
theorem fourier_speedUnlimitedDensity {τ : ℝ} (hτ : 0 < τ) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (w : ℝ) :
    𝓕 (fun t : ℝ ↦ (speedUnlimitedDensity τ N M t : ℂ)) w =
      (1 + Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) / (M : ℂ)) /
        (1 + (Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) / (M : ℂ)) *
          (1 + ((τ⁻¹ : ℝ) : ℂ) +
            Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) / ((τ : ℂ) * (M : ℂ))) ^ N) := by
  let a : ℝ := τ * (M : ℝ)
  have ha_pos : 0 < a := mul_pos hτ (Nat.cast_pos.mpr hM)
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hτ0 : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hpull : (fun t : ℝ ↦ Complex.exp (↑(-2 * Real.pi * t * w) * Complex.I) •
      (speedUnlimitedDensity τ N M t : ℂ)) =
      fun t : ℝ ↦ (a : ℂ) * (Complex.exp (↑(-2 * Real.pi * (a * t) * (w / a)) * Complex.I) •
        (unlimitedResponseDensity τ N (a * t) : ℂ)) := by
    ext t
    have harg : -2 * Real.pi * t * w = -2 * Real.pi * (a * t) * (w / a) := by
      field_simp [ha_pos.ne']
    rw [speedUnlimitedDensity_def, smul_eq_mul, smul_eq_mul, harg]
    push_cast [a]; ring
  rw [hpull, integral_const_mul,
    MeasureTheory.Measure.integral_comp_mul_left
      (fun s : ℝ ↦ Complex.exp (↑(-2 * Real.pi * s * (w / a)) * Complex.I) •
        (unlimitedResponseDensity τ N s : ℂ)) a]
  rw [Complex.real_smul, abs_of_pos (inv_pos.mpr ha_pos), ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ ha_pos.ne', Complex.ofReal_one, one_mul,
    ← Real.fourier_real_eq_integral_exp_smul, fourier_unlimitedResponseDensity hτ hN (w / a)]
  have hsub : (((2 * Real.pi * (w / a) : ℝ) : ℂ) * Complex.I) =
      Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) / ((τ : ℂ) * (M : ℂ)) := by
    dsimp only [a]; push_cast; field_simp [hτ0, hM0]
  rw [hsub]
  have hmul_eq : (τ : ℂ) * (Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) / ((τ : ℂ) * (M : ℂ))) =
      Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) / (M : ℂ) := by
    field_simp [hτ0, hM0]
  rw [hmul_eq, add_right_comm (1 : ℂ) _ ((τ⁻¹ : ℝ) : ℂ)]

/-- Rescaled finite-`M` truncation identity:
`p_M * F_N(t) = U_N(t) - ∫ y, U_N(t - y) ∂S_N(y)`. -/
theorem multiTrialProb_mul_speedScaledDensity_eq {τ : ℝ} (hτ : 0 < τ) {N M : ℕ} (hN : 1 ≤ N)
    (hM : 1 ≤ M) (t : ℝ) :
    multiTrialProb τ N M * speedScaledDensity τ N M t =
      speedUnlimitedDensity τ N M t -
        ∫ y : ℝ, speedUnlimitedDensity τ N M (t - y) ∂(detachmentScaledSumMeasure τ N M) := by
  have hmul : multiTrialProb τ N M * speedScaledDensity τ N M t =
      (τ * (M : ℝ)) * (multiTrialProb τ N M *
        multiTrialResponseDensity τ N M (τ * (M : ℝ) * t)) := by
    rw [speedScaledDensity_def]; ring
  rw [hmul, multiTrialResponseDensity_mul_prob_eq_sub hτ hN hM, mul_sub,
    ← speedUnlimitedDensity_def]
  congr 1
  have hmeas_y : AEStronglyMeasurable (fun y : ℝ ↦ speedUnlimitedDensity τ N M (t - y))
      (detachmentScaledSumMeasure τ N M) :=
    (((measurable_unlimitedResponseDensity hτ hN).comp
      (measurable_const.mul (measurable_const.sub measurable_id))).const_mul _).aestronglyMeasurable
  rw [detachmentScaledSumMeasure_def, integral_map (by fun_prop) hmeas_y, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have ha : τ * (M : ℝ) ≠ 0 := mul_ne_zero hτ.ne' (Nat.cast_ne_zero.mpr (by omega))
  rw [speedUnlimitedDensity_def]
  have harg : τ * (M : ℝ) * (t - x / (τ * (M : ℝ))) = τ * (M : ℝ) * t - x := by
    field_simp [ha]
  rw [harg]

end Papers.arxiv_2405_10580
