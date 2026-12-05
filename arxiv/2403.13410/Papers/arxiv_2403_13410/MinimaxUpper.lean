module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc Trong Dang, Van Ha Hoang, Phuc Hung
   Thai, "Nonparametric density estimation for stationary processes under multiplicative
   measurement errors", arXiv:2403.13410, https://arxiv.org/abs/2403.13410. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_13410.Bias
public import Papers.arxiv_2403_13410.Variance

import PaperLib.Analysis.MellinTransform.Convolution
import Papers.arxiv_2403_13410.AlmostSure
import TauCeti.Probability.Quantile

/-!
# Minimax Mean Squared Error Upper Bound for the Mellin Deconvolution Estimator

This module establishes a uniform non-asymptotic variance bound over all admissible stationary
$\alpha$-mixing multiplicative measurement-error models and deduces the minimax MSE upper bound
over the local Hölder class $\mathcal{F}_{x,r}(A, s)$ (Section 4.2, Theorem 4.2,
`\label{th:upper-bounds-estimators}`):
$$\sup_{f_X \in \mathcal{F}_{x,r}(A, s)} \mathbb{E}|\widehat{f}_n(x) - f_X(x)|^2 \le
  \mathcal{O}\left(n^{-2s / (1 + 2\kappa + 2s)}\right).$$

## Main declarations

- `Papers.«arxiv-2403.13410».uniform_variance_upper_bound`: non-asymptotic variance bound
  $\mathrm{Var}(\widehat{f}_n(x)) \le C_{\mathrm{var}} / (n b^{1 + 2\kappa})$ uniform over the
  density and mixing parameters.
- `Papers.«arxiv-2403.13410».mse_eq_variance_add_bias_sq`: bias-variance decomposition for the
  pointwise mean squared error.
- `Papers.«arxiv-2403.13410».minimax_mse_upper_bound`: Theorem 4.2
  (`\label{th:upper-bounds-estimators}`) achieving the rate $n^{-2s/(1 + 2\kappa + 2s)}$.

## Source correspondence

- `main.tex` (`arXiv:2403.13410`): Section 4.2 (Theorem 4.2,
  `\label{th:upper-bounds-estimators}`) and Section 5.4 (`lines 784–800`).

## Formalization notes

- Inherits the strengthened kernel/error regularity (`AssumptionA`, `AssumptionB1` with derivative
  decay $(1 + |p|)^{-\kappa - 1}$, $\kappa > 1/2$, weighted $L^2$ derivative integrability for $K$,
  and `AssumptionB2` for $j \ne k$) together with uniform log-density bounds $y f_Y(y) \le M_1$
  and $u v f_{Y_j, Y_k}(u, v) \le M_2$; see `Papers/arxiv-2403.13410/README.md`.
-/

public section

namespace Papers.arxiv_2403_13410

open MeasureTheory Complex Filter ProbabilityTheory
open PaperLib PaperLib.ProbabilityTheory
open scoped Topology ENNReal

section UniformVariance

private lemma measurable_multConv_local {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (multConv f g) := by
  have hfn : multConv f g = fun y : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), t⁻¹ * (f t * g (y / t)) :=
    funext fun y ↦ by simp only [multConv_apply]; congr 1 with t; ring
  rw [hfn]
  have hp : Measurable (fun q : ℝ × ℝ ↦ q.2⁻¹ * (f q.2 * g (q.1 / q.2))) :=
    measurable_snd.inv.mul
      ((hf.comp measurable_snd).mul (hg.comp (measurable_fst.div measurable_snd)))
  exact hp.stronglyMeasurable.integral_prod_right'.measurable

private lemma estimator_ae_eq_and_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K g : ℝ → ℝ} {m : ℕ} {κ c C D x b : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D) (hb : 0 < b) (hb1 : b ≤ 1)
    (hx : 0 < x) {fY : ℝ → ℝ} {Y : ℕ → Ω → ℝ} (hY_meas : ∀ j, Measurable (Y j))
    (hY_law : ∀ j, P.map (Y j) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (fY y))
    (n : ℕ) :
    (∀ j : ℕ, ∀ᵐ ω ∂P, 0 < Y j ω) ∧
      (realMellinDeconvEstimator K g b Y n x =ᵐ[P]
        fun ω ↦ ((n : ℝ) * x)⁻¹ * ∑ j ∈ Finset.range n, deconvScore K g b x (Y j ω)) ∧
      MemLp (realMellinDeconvEstimator K g b Y n x) 2 P := by
  obtain ⟨D₀, _, hD₀⟩ := norm_deconvKernel_le hA hB1
  have hY_pos_ae : ∀ j : ℕ, ∀ᵐ ω ∂P, 0 < Y j ω := fun j ↦ by
    have h0 : P {ω | Y j ω ≤ 0} = 0 := by
      change P (Y j ⁻¹' Set.Iic 0) = 0
      rw [← Measure.map_apply (hY_meas j) measurableSet_Iic, hY_law j,
        withDensity_apply _ measurableSet_Iic]
      have hres : (volume.restrict (Set.Ioi (0 : ℝ))) (Set.Iic 0) = 0 := by
        rw [Measure.restrict_apply measurableSet_Iic,
          show Set.Iic (0 : ℝ) ∩ Set.Ioi (0 : ℝ) = ∅ by ext y; simp, measure_empty]
      exact setLIntegral_measure_zero _ _ hres
    filter_upwards [compl_mem_ae_iff.mpr h0] with ω hω using not_le.mp hω
  have hae_est : realMellinDeconvEstimator K g b Y n x =ᵐ[P]
      fun ω ↦ ((n : ℝ) * x)⁻¹ * ∑ j ∈ Finset.range n, deconvScore K g b x (Y j ω) := by
    have hall_pos : ∀ᵐ ω ∂P, ∀ j < n, 0 < Y j ω := by
      rw [ae_all_iff]; intro j
      by_cases hj : j < n
      · exact (hY_pos_ae j).mono fun _ h _ ↦ h
      · exact .of_forall fun _ h ↦ False.elim (hj h)
    filter_upwards [hall_pos] with ω hω
    have hint_pb : Integrable (fun p : ℝ ↦ kernelFourier K (p * b) / mellinOne g p) volume :=
      ((integrable_deconvIntegrand hA hB1 hb).comp_mul_right' hb.ne').congr
        (.of_forall fun p ↦ by simp only [deconvIntegrand_apply, mul_div_cancel_right₀ p hb.ne'])
    rw [realMellinDeconvEstimator_def,
      mellinDeconvEstimator_eq_sum_deconvKernel K g hb hint_pb Y n hx hω]
    have hnx_re : (((n : ℂ) * (x : ℂ))⁻¹).re = ((n : ℝ) * x)⁻¹ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_inv, Complex.ofReal_re]
    have hnx_im : (((n : ℂ) * (x : ℂ))⁻¹).im = 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_inv, Complex.ofReal_im]
    rw [Complex.mul_re, hnx_re, hnx_im, zero_mul, sub_zero, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hb_re : ((b : ℂ)⁻¹).re = b⁻¹ := by rw [← Complex.ofReal_inv, Complex.ofReal_re]
    have hb_im : ((b : ℂ)⁻¹).im = 0 := by rw [← Complex.ofReal_inv, Complex.ofReal_im]
    rw [Complex.mul_re, hb_re, hb_im, zero_mul, sub_zero, deconvScore_apply]
  have hsum_meas : Measurable
      (fun ω ↦ ((n : ℝ) * x)⁻¹ * ∑ j ∈ Finset.range n, deconvScore K g b x (Y j ω)) :=
    measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      (measurable_deconvScore hA hB1 hb x).comp (hY_meas j))
  have hsum_mem : MemLp
      (fun ω ↦ ((n : ℝ) * x)⁻¹ * ∑ j ∈ Finset.range n, deconvScore K g b x (Y j ω)) 2 P :=
    MemLp.of_bound hsum_meas.aestronglyMeasurable
      (|((n : ℝ) * x)⁻¹| * ((n : ℝ) * (D₀ * b ^ (-1 - κ)))) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |∑ j ∈ Finset.range n, deconvScore K g b x (Y j ω)|
            ≤ ∑ _j ∈ Finset.range n, D₀ * b ^ (-1 - κ) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
                abs_deconvScore_le hD₀ hb hb1 x (Y j ω))
          _ = (n : ℝ) * (D₀ * b ^ (-1 - κ)) := by simp)
  exact ⟨hY_pos_ae, hae_est, hsum_mem.ae_eq hae_est.symm⟩

private lemma deconvKernel_L2_bound {K g : ℝ → ℝ} {m : ℕ} {κ c C D : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    Integrable (fun u : ℝ ↦ ‖deconvKernel K g b u‖ ^ 2) volume ∧
      (∫ u : ℝ, ‖deconvKernel K g b u‖ ^ 2) ≤
        (2 * Real.pi * c ^ 2)⁻¹ *
          (∫ p : ℝ, (1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) * b ^ (-2 * κ) := by
  have hc := hB1.hc
  have hH_int := integrable_deconvIntegrand hA hB1 hb
  obtain ⟨hH_L2, hH_sq⟩ := memLp_two_and_integral_norm_sq_deconvIntegrand hA hB1 hb hb1
  obtain ⟨hW_int, hW_eq⟩ := plancherel_inv_two_pi_integral_norm_sq hH_int hH_L2
  have hfun : (fun u : ℝ ↦ ‖deconvKernel K g b u‖ ^ 2) = fun u : ℝ ↦
      ‖(2 * Real.pi : ℂ)⁻¹ *
        ∫ p : ℝ, Complex.exp (-I * (p : ℂ) * (u : ℂ)) * deconvIntegrand K g b p‖ ^ 2 := by
    ext u; rw [deconvKernel_def, deconvIntegrand_def]
  rw [hfun]
  refine ⟨hW_int, ?_⟩
  rw [hW_eq]
  calc (2 * Real.pi)⁻¹ * ∫ p : ℝ, ‖deconvIntegrand K g b p‖ ^ 2
      ≤ (2 * Real.pi)⁻¹ *
          (c⁻¹ ^ 2 * (∫ p : ℝ, (1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) *
            b ^ (-2 * κ)) :=
        mul_le_mul_of_nonneg_left hH_sq (by positivity)
    _ = (2 * Real.pi * c ^ 2)⁻¹ *
          (∫ p : ℝ, (1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) * b ^ (-2 * κ) := by
        rw [inv_pow]; ring

private lemma integral_Ioi_comp_log_mul_density_le {fY F : ℝ → ℝ} {M_1 b x : ℝ}
    (hb : 0 < b) (hfY_meas : Measurable fY) (hfY_nn : ∀ y : ℝ, 0 ≤ fY y)
    (hfY_log : ∀ y : ℝ, 0 < y → y * fY y ≤ M_1)
    (hF_nn : ∀ u : ℝ, 0 ≤ F u) (hF_int : Integrable F volume) :
    b⁻¹ * (∫ y in Set.Ioi (0 : ℝ), F ((Real.log x - Real.log y) / b) * fY y) ≤
      M_1 * ∫ u : ℝ, F u := by
  let h : ℝ → ℝ := fun z ↦ Real.exp z * fY (Real.exp z)
  have hh_meas : Measurable h := Real.measurable_exp.mul (hfY_meas.comp Real.measurable_exp)
  have hh_nn : ∀ z : ℝ, 0 ≤ h z := fun z ↦ mul_nonneg (Real.exp_nonneg z) (hfY_nn _)
  have hh_le : ∀ z : ℝ, h z ≤ M_1 := fun z ↦ hfY_log (Real.exp z) (Real.exp_pos z)
  have hM1_nn : 0 ≤ M_1 := (hh_nn 0).trans (hh_le 0)
  have h1 : (∫ y in Set.Ioi (0 : ℝ), F ((Real.log x - Real.log y) / b) * fY y) =
      ∫ z : ℝ, F ((Real.log x - z) / b) * h z := by
    calc (∫ y in Set.Ioi (0 : ℝ), F ((Real.log x - Real.log y) / b) * fY y)
        = ∫ y in Set.Ioi (0 : ℝ), y⁻¹ • (y * (F ((Real.log x - Real.log y) / b) * fY y)) :=
          setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
            rw [smul_eq_mul, inv_mul_cancel_left₀ (Set.mem_Ioi.mp hy).ne']
      _ = ∫ z : ℝ, Real.exp (-z) *
            (F ((Real.log x - Real.log (Real.exp (-z))) / b) * fY (Real.exp (-z))) :=
          integral_Ioi_inv_smul_eq_integral_exp_neg _
      _ = ∫ z : ℝ, F ((Real.log x - z) / b) * h z := by
          rw [← integral_neg_eq_self (fun z : ℝ ↦ Real.exp (-z) *
            (F ((Real.log x - Real.log (Real.exp (-z))) / b) * fY (Real.exp (-z)))) volume]
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          dsimp only [h]; rw [neg_neg, Real.log_exp]; ring
  have h2 : (∫ z : ℝ, F ((Real.log x - z) / b) * h z) =
      ∫ v : ℝ, F (v / b) * h (Real.log x - v) := by
    conv_lhs =>
      arg 2; ext z
      rw [show h z = h (Real.log x - (Real.log x - z)) by ring_nf]
    exact integral_sub_left_eq_self (fun v : ℝ ↦ F (v / b) * h (Real.log x - v)) volume
      (Real.log x)
  have h3 := Measure.integral_comp_mul_left (fun v : ℝ ↦ F (v / b) * h (Real.log x - v)) b
  rw [abs_inv, abs_of_pos hb, smul_eq_mul] at h3
  have h_eq : b⁻¹ * (∫ y in Set.Ioi (0 : ℝ), F ((Real.log x - Real.log y) / b) * fY y) =
      ∫ u : ℝ, F u * h (Real.log x - b * u) := by
    rw [h1, h2, ← h3]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only; rw [mul_div_cancel_left₀ u hb.ne']
  have hprod_int : Integrable (fun u : ℝ ↦ F u * h (Real.log x - b * u)) volume := by
    refine (hF_int.const_mul M_1).mono'
      (hF_int.aestronglyMeasurable.mul
        ((hh_meas.comp (measurable_const.sub
          (measurable_const.mul measurable_id))).aestronglyMeasurable))
      (.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hF_nn u) (hh_nn _)), mul_comm]
    exact mul_le_mul_of_nonneg_right (hh_le _) (hF_nn u)
  rw [h_eq]
  calc (∫ u : ℝ, F u * h (Real.log x - b * u))
      ≤ ∫ u : ℝ, M_1 * F u := integral_mono hprod_int (hF_int.const_mul M_1) fun u ↦ by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hh_le _) (hF_nn u)
    _ = M_1 * ∫ u : ℝ, F u := integral_const_mul M_1 F

private lemma scaled_var_deconvScore_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K g fY : ℝ → ℝ} {m : ℕ} {κ c C D M_1 : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hfY_meas : Measurable fY) (hfY_nn : ∀ y : ℝ, 0 ≤ fY y)
    (hfY_log : ∀ y : ℝ, 0 < y → y * fY y ≤ M_1)
    {Y0 : Ω → ℝ} (hY0_meas : Measurable Y0)
    (hY0_law : P.map Y0 =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (fY y))
    {b x : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hx : 0 < x) :
    x⁻¹ ^ 2 * (b ^ (1 + 2 * κ) * Var[fun ω ↦ deconvScore K g b x (Y0 ω); P]) ≤
      x⁻¹ ^ 2 * M_1 * (2 * Real.pi * c ^ 2)⁻¹ *
        ∫ p : ℝ, (1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2 := by
  have hc := hB1.hc
  have hM1_nn : 0 ≤ M_1 := (mul_nonneg zero_le_one (hfY_nn 1)).trans (hfY_log 1 zero_lt_one)
  have hψ_meas := measurable_deconvScore hA hB1 hb x
  obtain ⟨D₀, _, hD₀⟩ := norm_deconvKernel_le hA hB1
  have hZ_mem : MemLp (fun ω ↦ deconvScore K g b x (Y0 ω)) 2 P :=
    MemLp.of_bound (hψ_meas.comp hY0_meas).aestronglyMeasurable (D₀ * b ^ (-1 - κ))
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_deconvScore_le hD₀ hb hb1 x (Y0 ω))
  have hvar_le : Var[fun ω ↦ deconvScore K g b x (Y0 ω); P] ≤
      ∫ ω, (deconvScore K g b x (Y0 ω)) ^ 2 ∂P := by
    rw [ProbabilityTheory.variance_eq_sub hZ_mem]
    exact sub_le_self _ (sq_nonneg _)
  have hsq_eq : (∫ ω, (deconvScore K g b x (Y0 ω)) ^ 2 ∂P) =
      b⁻¹ * (b⁻¹ * ∫ y in Set.Ioi (0 : ℝ),
        ‖deconvKernel K g b ((Real.log x - Real.log y) / b)‖ ^ 2 * fY y) := by
    rw [← integral_map hY0_meas.aemeasurable (hψ_meas.pow_const 2).aestronglyMeasurable, hY0_law,
      integral_withDensity_eq_integral_toReal_smul hfY_meas.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [ENNReal.toReal_ofReal (hfY_nn y), smul_eq_mul, deconvScore_apply, mul_pow]
    have hre : ((deconvKernel K g b ((Real.log x - Real.log y) / b)).re) ^ 2 =
        ‖deconvKernel K g b ((Real.log x - Real.log y) / b)‖ ^ 2 := by
      rw [← Complex.re_add_im (deconvKernel K g b ((Real.log x - Real.log y) / b)),
        im_deconvKernel_eq_zero]
      simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hre]; ring
  obtain ⟨hW2_int, hW2_le⟩ := deconvKernel_L2_bound hA hB1 hb hb1
  have hI_le := integral_Ioi_comp_log_mul_density_le (x := x) hb hfY_meas hfY_nn hfY_log
    (fun u ↦ sq_nonneg ‖deconvKernel K g b u‖) hW2_int
  have h_prod : b ^ (1 + 2 * κ) * (b⁻¹ * (b ^ (-2 * κ))) = 1 := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hb, ← Real.rpow_add hb,
      show (1 + 2 * κ + (-1 + -2 * κ) : ℝ) = 0 by ring, Real.rpow_zero]
  calc x⁻¹ ^ 2 * (b ^ (1 + 2 * κ) * Var[fun ω ↦ deconvScore K g b x (Y0 ω); P])
      ≤ x⁻¹ ^ 2 * (b ^ (1 + 2 * κ) *
          (b⁻¹ * (b⁻¹ * ∫ y in Set.Ioi (0 : ℝ),
            ‖deconvKernel K g b ((Real.log x - Real.log y) / b)‖ ^ 2 * fY y))) := by
        gcongr; exact hvar_le.trans_eq hsq_eq
    _ ≤ x⁻¹ ^ 2 * (b ^ (1 + 2 * κ) * (b⁻¹ * (M_1 * ∫ u : ℝ, ‖deconvKernel K g b u‖ ^ 2))) := by
        gcongr
    _ ≤ x⁻¹ ^ 2 * (b ^ (1 + 2 * κ) * (b⁻¹ * (M_1 *
          ((2 * Real.pi * c ^ 2)⁻¹ *
            (∫ p : ℝ, (1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) * b ^ (-2 * κ))))) := by
        gcongr
    _ = x⁻¹ ^ 2 * M_1 * (2 * Real.pi * c ^ 2)⁻¹ *
          (∫ p : ℝ, (1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) *
          (b ^ (1 + 2 * κ) * (b⁻¹ * b ^ (-2 * κ))) := by ring
    _ = _ := by rw [h_prod, mul_one]

/-- Non-asymptotic uniform variance upper bound over all admissible stationary $\alpha$-mixing
processes satisfying `AssumptionA`, `AssumptionB1`, `AssumptionB2`, and uniform log-density bounds
$y f_Y(y) \le M_1$, $u v f_{Y_j, Y_k}(u, v) \le M_2$: for $b \in (0, b_{\max}]$ and $n \ge 1$,
$$\mathrm{Var}(\widehat{f}_n(x)) \le \frac{C_{\mathrm{var}}}{n b^{1 + 2\kappa}}.$$ -/
theorem uniform_variance_upper_bound {K g : ℝ → ℝ} {m : ℕ} {κ c C D x δ C_α M_1 M_2 : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hKft_deriv_L2 : Integrable (fun p : ℝ ↦ |p| ^ (2 * κ) * ‖deriv (kernelFourier K) p‖ ^ 2)
      volume)
    (hκ_half : 1 / 2 < κ) (hx : 0 < x) (hδ : 0 < δ) (hCα : 0 < C_α)
    (hM1 : 0 < M_1) (hM2 : 0 < M_2) :
    ∃ C_var > 0, ∃ b_max : ℝ, 0 < b_max ∧ b_max ≤ 1 ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (fX : ℝ → ℝ) (fY2 : ℕ → ℕ → ℝ → ℝ → ℝ) (X U : ℕ → Ω → ℝ),
        Measurable fX → (∀ y : ℝ, 0 ≤ fX y) → (∫ y in Set.Ioi (0 : ℝ), fX y) = 1 →
        (∀ j : ℕ, Measurable (X j)) → (∀ j : ℕ, Measurable (U j)) →
        IsStationaryProcess X P → IsStationaryProcess U P →
        IndepFun (fun ω j ↦ X j ω) (fun ω j ↦ U j ω) P →
        (∀ k : ℕ, 1 ≤ k →
          ProbabilityTheory.natProcessAlphaMixing X P k ≤ C_α * (k : ℝ) ^ (-(2 + δ))) →
        (∀ k : ℕ, 1 ≤ k →
          ProbabilityTheory.natProcessAlphaMixing U P k ≤ C_α * (k : ℝ) ^ (-(2 + δ))) →
        AssumptionB2 (fun j ω ↦ X j ω * U j ω) P fY2 M_2 →
        (∀ j k : ℕ, ∀ u v : ℝ, 0 < u → 0 < v → u * v * fY2 j k u v ≤ M_2) →
        (∀ y : ℝ, 0 < y → y * multConv fX g y ≤ M_1) →
        P.map (fun ω ↦ X 0 ω * U 0 ω) =
          (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
            (fun y ↦ ENNReal.ofReal (multConv fX g y)) →
        ∀ (n : ℕ), 1 ≤ n → ∀ b : ℝ, 0 < b → b ≤ b_max →
          Var[realMellinDeconvEstimator K g b (fun j ω ↦ X j ω * U j ω) n x; P] ≤
            C_var * ((n : ℝ) * b ^ (1 + 2 * κ))⁻¹ := by
  have hc := hB1.hc
  obtain ⟨D₀, hD₀_pos, hD₀⟩ := norm_deconvKernel_le hA hB1
  obtain ⟨D_L1, hDL1_pos, hDL1⟩ := integral_norm_deconvKernel_le hA hB1 hKft_deriv_L2 hκ_half
  let ν : ℝ := 3 + 4 / δ
  have hν_ge1 : 1 ≤ ν := by dsimp only [ν]; linarith [show (0 : ℝ) < 4 / δ by positivity]
  have hν_gt2 : 2 < ν := by dsimp only [ν]; linarith [show (0 : ℝ) < 4 / δ by positivity]
  obtain ⟨D_ν, hDν_pos, hDν⟩ :=
    integral_norm_rpow_deconvKernel_le hA hB1 hKft_deriv_L2 hκ_half hν_ge1
  let β : ℝ := (2 + δ) * (1 - 2 / ν) - 1
  have hβ_pos : 0 < β := by
    dsimp only [β, ν]
    have h1 : 1 - 2 / (3 + 4 / δ) = (δ + 4) / (3 * δ + 4) := by field_simp [hδ.ne']; ring
    rw [h1, sub_pos]
    have hnum : (3 * δ + 4 : ℝ) < (2 + δ) * (δ + 4) := by nlinarith [sq_pos_of_pos hδ]
    calc (1 : ℝ) = (3 * δ + 4) / (3 * δ + 4) := (div_self (by positivity)).symm
      _ < ((2 + δ) * (δ + 4)) / (3 * δ + 4) := div_lt_div_of_pos_right hnum (by positivity)
      _ = (2 + δ) * ((δ + 4) / (3 * δ + 4)) := by ring
  have hβ_ratio : (1 - 2 / ν) / β < 1 := by
    rw [div_lt_one hβ_pos]; dsimp only [β, ν]
    have h1 : 1 - 2 / (3 + 4 / δ) = (δ + 4) / (3 * δ + 4) := by field_simp [hδ.ne']; ring
    rw [h1]
    have hnum : (3 * δ + 4 : ℝ) < (1 + δ) * (δ + 4) := by nlinarith [sq_pos_of_pos hδ]
    have h2 : 1 < (1 + δ) * ((δ + 4) / (3 * δ + 4)) := by
      calc (1 : ℝ) = (3 * δ + 4) / (3 * δ + 4) := (div_self (by positivity)).symm
        _ < ((1 + δ) * (δ + 4)) / (3 * δ + 4) := div_lt_div_of_pos_right hnum (by positivity)
        _ = (1 + δ) * ((δ + 4) / (3 * δ + 4)) := by ring
    linarith
  let γ : ℝ := ((1 - 2 / ν) / β + 1) / 2
  have hγ_pos : 0 < γ := by
    have : 0 ≤ (1 - 2 / ν) / β :=
      div_nonneg (by rw [sub_nonneg, div_le_one (by linarith)]; linarith) hβ_pos.le
    dsimp only [γ]; linarith
  have hγ_lt1 : γ < 1 := by dsimp only [γ]; linarith
  have hγβ_gt : 1 - 2 / ν < γ * β := by
    have h1 : (1 - 2 / ν) / β < γ := by dsimp only [γ]; linarith
    exact (div_lt_iff₀ hβ_pos).mp h1
  let b_max : ℝ := min 1 ((4 : ℝ) ^ (-γ⁻¹))
  have hb_max_pos : 0 < b_max := by dsimp only [b_max]; positivity
  have hb_max_le1 : b_max ≤ 1 := min_le_left _ _
  let C_dav : ℝ := 10 * (2 * C_α) ^ (1 - 2 / ν) * (M_1 * D_ν) ^ (2 / ν)
  have hCdav_nn : 0 ≤ C_dav := by dsimp only [C_dav]; positivity
  let I_K : ℝ := ∫ p : ℝ, (1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2
  have hI_K_nn : 0 ≤ I_K := integral_nonneg fun _ ↦ by positivity
  let C_diag : ℝ := x⁻¹ ^ 2 * M_1 * (2 * Real.pi * c ^ 2)⁻¹ * I_K
  let C_cov : ℝ := 2 * x⁻¹ ^ 2 *
    ((M_2 + M_1 ^ 2) * D_L1 ^ 2 + C_dav * β⁻¹ * (2 : ℝ) ^ β)
  let C_var : ℝ := C_diag + C_cov + 1
  have hCvar_pos : 0 < C_var := by dsimp only [C_var, C_diag, C_cov]; positivity
  refine ⟨C_var, hCvar_pos, b_max, hb_max_pos, hb_max_le1, ?_⟩
  intro Ω _ P _ fX fY2 X U hfX_meas hfX_nn hfX_int hX_meas hU_meas hX_stat hU_stat
    hXU_indep hX_mix hU_mix hB2 hfY2_log hfY_log hY0_law n hn b hb hb_max
  have hb1 : b ≤ 1 := hb_max.trans hb_max_le1
  let fY : ℝ → ℝ := multConv fX g
  have hfY_meas : Measurable fY := measurable_multConv_local hfX_meas hB1.hg_meas
  have hfY_nn : ∀ y : ℝ, 0 ≤ fY y := fun y ↦ by
    by_cases hy : 0 < y
    · exact multConv_nonneg (fun u _ ↦ hfX_nn u) (fun u _ ↦ hB1.hg_nonneg u) hy
    · dsimp only [fY]; rw [multConv_apply]
      exact setIntegral_nonneg measurableSet_Ioi fun u hu ↦
        mul_nonneg (mul_nonneg (hfX_nn u) (hB1.hg_nonneg (y / u)))
          (inv_nonneg.mpr (Set.mem_Ioi.mp hu).le)
  let Y : ℕ → Ω → ℝ := fun j ω ↦ X j ω * U j ω
  have hY_meas : ∀ j : ℕ, Measurable (Y j) := fun j ↦ (hX_meas j).mul (hU_meas j)
  have hY_stat : IsStationaryProcess Y P :=
    isStationaryProcess_mul_of_indepFun hX_meas hU_meas hX_stat hU_stat hXU_indep
  have hY_law : ∀ j : ℕ, P.map (Y j) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (fY y) := fun j ↦ by
    rw [(hY_stat.identDistrib_coord j).map_eq]; exact hY0_law
  obtain ⟨hY_pos_ae, hae_est, _⟩ :=
    estimator_ae_eq_and_memLp hA hB1 hb hb1 hx hY_meas hY_law n
  let Z : ℕ → Ω → ℝ := fun j ω ↦ deconvScore K g b x (Y j ω)
  have hZ_meas : ∀ j : ℕ, Measurable (Z j) := fun j ↦
    (measurable_deconvScore hA hB1 hb x).comp (hY_meas j)
  have hZ_stat : IsStationaryProcess Z P :=
    hY_stat.comp_measurable (measurable_deconvScore hA hB1 hb x)
  have hZ_memLp : ∀ j : ℕ, MemLp (Z j) 2 P := fun j ↦
    MemLp.of_bound (hZ_meas j).aestronglyMeasurable (D₀ * b ^ (-1 - κ))
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_deconvScore_le hD₀ hb hb1 x (Y j ω))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnb_pos : 0 < (n : ℝ) * b ^ (1 + 2 * κ) := by positivity
  have hvar_decomp : (n : ℝ) * b ^ (1 + 2 * κ) * Var[realMellinDeconvEstimator K g b Y n x; P] =
      x⁻¹ ^ 2 * (b ^ (1 + 2 * κ) * Var[Z 0; P]) +
        2 * x⁻¹ ^ 2 * ∑ k ∈ Finset.range n,
          (((n - (k + 1) : ℕ) : ℝ) / (n : ℝ)) * (b ^ (1 + 2 * κ) * cov[Z (k + 1), Z 0; P]) := by
    rw [ProbabilityTheory.variance_congr hae_est, ProbabilityTheory.variance_const_mul,
      hZ_stat.variance_sum_range_eq (hZ_memLp 0) n]
    simp_rw [ProbabilityTheory.covariance_comm (Z 0)]
    have h1 : (n : ℝ) * b ^ (1 + 2 * κ) * ((((n : ℝ) * x)⁻¹) ^ 2 * ((n : ℝ) * Var[Z 0; P])) =
        x⁻¹ ^ 2 * (b ^ (1 + 2 * κ) * Var[Z 0; P]) := by field_simp [hn_pos.ne', hx.ne']
    have h2 : (n : ℝ) * b ^ (1 + 2 * κ) * ((((n : ℝ) * x)⁻¹) ^ 2 *
          (2 * ∑ k ∈ Finset.range n, ((n - (k + 1) : ℕ) : ℝ) * cov[Z (k + 1), Z 0; P])) =
        2 * x⁻¹ ^ 2 * ∑ k ∈ Finset.range n,
          (((n - (k + 1) : ℕ) : ℝ) / (n : ℝ)) * (b ^ (1 + 2 * κ) * cov[Z (k + 1), Z 0; P]) := by
      rw [← mul_assoc ((((n : ℝ) * x)⁻¹) ^ 2) 2 _,
        ← mul_assoc ((n : ℝ) * b ^ (1 + 2 * κ)) (((((n : ℝ) * x)⁻¹) ^ 2) * 2) _,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [mul_pow, inv_pow]; field_simp [hn_pos.ne', hx.ne']
    rw [mul_add, mul_add, h1, h2]
  have hdiag_le : x⁻¹ ^ 2 * (b ^ (1 + 2 * κ) * Var[Z 0; P]) ≤ C_diag :=
    scaled_var_deconvScore_le hA hB1 hfY_meas hfY_nn hfY_log (hY_meas 0) (hY_law 0) hb hb1 hx
  let c_cut : ℕ := Nat.floor (b ^ (-γ))
  have hc_ge4_real : 4 ≤ b ^ (-γ) := by
    have hle : b ≤ (4 : ℝ) ^ (-γ⁻¹) := hb_max.trans (min_le_right _ _)
    calc (4 : ℝ) = ((4 : ℝ) ^ (-γ⁻¹)) ^ (-γ) := by
          rw [← Real.rpow_mul (by norm_num), neg_mul_neg, inv_mul_cancel₀ hγ_pos.ne',
            Real.rpow_one]
      _ ≤ b ^ (-γ) := Real.rpow_le_rpow_of_nonpos hb hle (by linarith)
  have hc_ge4 : 4 ≤ c_cut := by
    have : (3 : ℝ) ≤ (c_cut : ℝ) := by linarith [(Nat.sub_one_lt_floor (b ^ (-γ))).le]
    have : 4 ≤ (c_cut : ℝ) := by
      exact_mod_cast Nat.le_floor hc_ge4_real
    exact_mod_cast this
  have hcov_sum_le : (∑ d ∈ Finset.Ico 1 (n + 1), b ^ (1 + 2 * κ) * |cov[Z d, Z 0; P]|) ≤
      (M_2 + M_1 ^ 2) * D_L1 ^ 2 + C_dav * β⁻¹ * (2 : ℝ) ^ β := by
    let m_cut : ℕ := min (n + 1) c_cut
    have hm_ge1 : 1 ≤ m_cut := le_min (by omega) (by omega)
    have hsplit := (Finset.sum_Ico_consecutive
      (fun d ↦ b ^ (1 + 2 * κ) * |cov[Z d, Z 0; P]|) hm_ge1 (Nat.min_le_left (n + 1) c_cut)).symm
    have hS1 : (∑ d ∈ Finset.Ico 1 m_cut, b ^ (1 + 2 * κ) * |cov[Z d, Z 0; P]|) ≤
        (M_2 + M_1 ^ 2) * D_L1 ^ 2 := by
      have h_each : ∀ d ∈ Finset.Ico 1 m_cut,
          b ^ (1 + 2 * κ) * |cov[Z d, Z 0; P]| ≤
            b ^ (1 + 2 * κ) * ((M_2 + M_1 ^ 2) * D_L1 ^ 2 * b ^ (-2 * κ)) := fun d hd ↦ by
        have hd_pos : 1 ≤ d := (Finset.mem_Ico.mp hd).1
        exact mul_le_mul_of_nonneg_left (abs_cov_deconvScore_le_small hA hB1 hKft_deriv_L2 hκ_half
          hD₀ hDL1 hY_meas hY_stat hY_pos_ae hB2 hfY_meas hfY_nn hfY_log hfY2_log hY0_law
          hb hb1 (by omega : d ≠ 0)) (by positivity)
      have hcard : ((Finset.Ico 1 m_cut).card : ℝ) ≤ b ^ (-γ) := by
        rw [Nat.card_Ico]
        exact (Nat.cast_le.mpr ((Nat.sub_le m_cut 1).trans (Nat.min_le_right _ _))).trans
          (Nat.floor_le (by positivity))
      have hb_comb1 : b ^ (1 + 2 * κ) * b ^ (-2 * κ) = b := by
        rw [← Real.rpow_add hb]; simp
      have hb_comb2 : b ^ (-γ) * b = b ^ (1 - γ) := by
        conv_lhs => rhs; rw [← Real.rpow_one b]
        rw [← Real.rpow_add hb]; congr 1; ring
      have hb1g : b ^ (1 - γ) ≤ 1 := Real.rpow_le_one hb.le hb1 (by linarith)
      calc (∑ d ∈ Finset.Ico 1 m_cut, b ^ (1 + 2 * κ) * |cov[Z d, Z 0; P]|)
          ≤ ∑ _d ∈ Finset.Ico 1 m_cut,
              b ^ (1 + 2 * κ) * ((M_2 + M_1 ^ 2) * D_L1 ^ 2 * b ^ (-2 * κ)) :=
            Finset.sum_le_sum h_each
        _ = ((Finset.Ico 1 m_cut).card : ℝ) * ((M_2 + M_1 ^ 2) * D_L1 ^ 2 * b) := by
            rw [Finset.sum_const, nsmul_eq_mul,
              show b ^ (1 + 2 * κ) * ((M_2 + M_1 ^ 2) * D_L1 ^ 2 * b ^ (-2 * κ)) =
                (M_2 + M_1 ^ 2) * D_L1 ^ 2 * (b ^ (1 + 2 * κ) * b ^ (-2 * κ)) by ring, hb_comb1]
        _ ≤ b ^ (-γ) * ((M_2 + M_1 ^ 2) * D_L1 ^ 2 * b) := by
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (M_2 + M_1 ^ 2) * D_L1 ^ 2 * b ^ (1 - γ) := by rw [← hb_comb2]; ring
        _ ≤ (M_2 + M_1 ^ 2) * D_L1 ^ 2 := mul_le_of_le_one_right (by positivity) hb1g
    have hS2 : (∑ d ∈ Finset.Ico m_cut (n + 1), b ^ (1 + 2 * κ) * |cov[Z d, Z 0; P]|) ≤
        C_dav * β⁻¹ * (2 : ℝ) ^ β := by
      rcases le_or_gt (n + 1) c_cut with hnc | hcn
      · dsimp only [m_cut]; rw [Nat.min_eq_left hnc, Finset.Ico_self, Finset.sum_empty]; positivity
      · dsimp only [m_cut]; rw [Nat.min_eq_right hcn.le]
        have h_term : ∀ d ∈ Finset.Ico c_cut (n + 1),
            b ^ (1 + 2 * κ) * |cov[Z d, Z 0; P]| ≤
              C_dav * b ^ (-(1 - 2 / ν)) * (d : ℝ) ^ (-(1 + β)) := fun d hd ↦ by
          have hd_ge1 : 1 ≤ d := by have := (Finset.mem_Ico.mp hd).1; omega
          have hbig := abs_cov_deconvScore_le_large hA hB1 hKft_deriv_L2
            hκ_half hδ hCα hD₀ hDν hX_meas hU_meas hX_stat hU_stat hXU_indep hX_mix hU_mix
            hfY_meas hfY_nn hfY_log hY0_law hb hb1 (x := x) 0 (d := d) hd_ge1
          rw [Nat.zero_add] at hbig
          exact hbig
        have htail := sum_nat_rpow_neg_le_tail hβ_pos (M := n + 1) (by omega : 2 ≤ c_cut)
        have hcm1_ge : (2 : ℝ)⁻¹ * b ^ (-γ) ≤ (c_cut : ℝ) - 1 := by
          have hfl : b ^ (-γ) - 1 ≤ (c_cut : ℝ) := (Nat.sub_one_lt_floor _).le
          linarith
        have hcm1_rpow : ((c_cut : ℝ) - 1) ^ (-β) ≤ (2 : ℝ) ^ β * b ^ (γ * β) := by
          calc ((c_cut : ℝ) - 1) ^ (-β)
              ≤ ((2 : ℝ)⁻¹ * b ^ (-γ)) ^ (-β) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hcm1_ge (by linarith)
            _ = ((2 : ℝ)⁻¹) ^ (-β) * (b ^ (-γ)) ^ (-β) :=
                Real.mul_rpow (by positivity) (by positivity)
            _ = (2 : ℝ) ^ β * b ^ (γ * β) := by
                rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg,
                  ← Real.rpow_mul hb.le, neg_mul_neg]
        have hbgb : b ^ (γ * β - (1 - 2 / ν)) ≤ 1 := Real.rpow_le_one hb.le hb1 (by linarith)
        calc (∑ d ∈ Finset.Ico c_cut (n + 1), b ^ (1 + 2 * κ) * |cov[Z d, Z 0; P]|)
            ≤ ∑ d ∈ Finset.Ico c_cut (n + 1),
                C_dav * b ^ (-(1 - 2 / ν)) * (d : ℝ) ^ (-(1 + β)) :=
              Finset.sum_le_sum h_term
          _ = C_dav * b ^ (-(1 - 2 / ν)) *
                ∑ d ∈ Finset.Ico c_cut (n + 1), (d : ℝ) ^ (-(1 + β)) := by rw [← Finset.mul_sum]
          _ ≤ C_dav * b ^ (-(1 - 2 / ν)) * (β⁻¹ * ((c_cut : ℝ) - 1) ^ (-β)) :=
              mul_le_mul_of_nonneg_left htail (by positivity)
          _ ≤ C_dav * b ^ (-(1 - 2 / ν)) * (β⁻¹ * ((2 : ℝ) ^ β * b ^ (γ * β))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcm1_rpow (by positivity))
                (by positivity)
          _ = C_dav * β⁻¹ * (2 : ℝ) ^ β * (b ^ (-(1 - 2 / ν)) * b ^ (γ * β)) := by ring
          _ = C_dav * β⁻¹ * (2 : ℝ) ^ β * b ^ (γ * β - (1 - 2 / ν)) := by
              rw [← Real.rpow_add hb]; congr 2; ring
          _ ≤ C_dav * β⁻¹ * (2 : ℝ) ^ β := mul_le_of_le_one_right (by positivity) hbgb
    rw [hsplit]; exact add_le_add hS1 hS2
  have hcov_le : 2 * x⁻¹ ^ 2 * ∑ k ∈ Finset.range n,
      (((n - (k + 1) : ℕ) : ℝ) / (n : ℝ)) * (b ^ (1 + 2 * κ) * cov[Z (k + 1), Z 0; P]) ≤ C_cov := by
    have h_abs : |∑ k ∈ Finset.range n, (((n - (k + 1) : ℕ) : ℝ) / (n : ℝ)) *
          (b ^ (1 + 2 * κ) * cov[Z (k + 1), Z 0; P])| ≤
        ∑ d ∈ Finset.Ico 1 (n + 1), b ^ (1 + 2 * κ) * |cov[Z d, Z 0; P]| := by
      calc _ ≤ ∑ k ∈ Finset.range n,
              |(((n - (k + 1) : ℕ) : ℝ) / (n : ℝ)) * (b ^ (1 + 2 * κ) * cov[Z (k + 1), Z 0; P])| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range n, b ^ (1 + 2 * κ) * |cov[Z (k + 1), Z 0; P]| := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
            have hr : (((n - (k + 1) : ℕ) : ℝ) / (n : ℝ)) ≤ 1 := by
              rw [div_le_one hn_pos]; exact Nat.cast_le.mpr (Nat.sub_le _ _)
            exact mul_le_of_le_one_left (by positivity) hr
        _ = ∑ d ∈ Finset.Ico 1 (n + 1), b ^ (1 + 2 * κ) * |cov[Z d, Z 0; P]| := by
            rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
            refine Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 1 k]
    calc 2 * x⁻¹ ^ 2 * ∑ k ∈ Finset.range n,
          (((n - (k + 1) : ℕ) : ℝ) / (n : ℝ)) * (b ^ (1 + 2 * κ) * cov[Z (k + 1), Z 0; P])
        ≤ 2 * x⁻¹ ^ 2 * |∑ k ∈ Finset.range n,
            (((n - (k + 1) : ℕ) : ℝ) / (n : ℝ)) * (b ^ (1 + 2 * κ) * cov[Z (k + 1), Z 0; P])| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ ≤ 2 * x⁻¹ ^ 2 * ((M_2 + M_1 ^ 2) * D_L1 ^ 2 + C_dav * β⁻¹ * (2 : ℝ) ^ β) :=
          mul_le_mul_of_nonneg_left (h_abs.trans hcov_sum_le) (by positivity)
      _ = C_cov := rfl
  have hnb_var : (n : ℝ) * b ^ (1 + 2 * κ) * Var[realMellinDeconvEstimator K g b Y n x; P] ≤
      C_var := by
    rw [hvar_decomp]; dsimp only [C_var]; linarith
  exact (le_div_iff₀' hnb_pos).mpr hnb_var |>.trans_eq (div_eq_mul_inv _ _)

end UniformVariance

section MinimaxUpperBound

/-- Bias-variance MSE decomposition: for $Z \in L^2(P)$ and $a \in \mathbb{R}$,
$\mathbb{E}[(Z - a)^2] = \mathrm{Var}(Z) + (\mathbb{E}[Z] - a)^2$. -/
theorem mse_eq_variance_add_bias_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : MemLp Z 2 P) (a : ℝ) :
    (∫ ω, (Z ω - a) ^ 2 ∂P) = Var[Z; P] + (∫ ω, Z ω ∂P - a) ^ 2 := by
  let μ : ℝ := ∫ ω, Z ω ∂P
  have hZ_int : Integrable Z P := hZ.integrable one_le_two
  have hZc_sq : Integrable (fun ω ↦ (Z ω - μ) ^ 2) P :=
    (hZ.sub (memLp_const μ)).integrable_sq
  have hcross : ∫ ω, 2 * (μ - a) * (Z ω - μ) ∂P = 0 := by
    rw [integral_const_mul, integral_sub hZ_int (integrable_const μ), integral_const,
      probReal_univ, one_smul]
    dsimp only [μ]; ring
  have hfun : (fun ω ↦ (Z ω - a) ^ 2) =
      fun ω ↦ ((Z ω - μ) ^ 2 + (μ - a) ^ 2) + (2 * (μ - a)) * (Z ω - μ) := by
    ext ω; ring
  have h_cross_int : Integrable (fun ω ↦ (2 * (μ - a)) * (Z ω - μ)) P :=
    (hZ_int.sub (integrable_const μ)).const_mul (2 * (μ - a))
  have hadd1 : (∫ ω, ((Z ω - μ) ^ 2 + (μ - a) ^ 2) + (2 * (μ - a)) * (Z ω - μ) ∂P) =
      (∫ ω, (Z ω - μ) ^ 2 + (μ - a) ^ 2 ∂P) + ∫ ω, (2 * (μ - a)) * (Z ω - μ) ∂P :=
    integral_add (hZc_sq.add (integrable_const _)) h_cross_int
  rw [hfun, hadd1, show (∫ ω, (2 * (μ - a)) * (Z ω - μ) ∂P) = 0 from by
      simpa only [mul_assoc] using hcross,
    add_zero, integral_add hZc_sq (integrable_const _), integral_const,
    probReal_univ, one_smul, ← ProbabilityTheory.variance_eq_integral hZ.aemeasurable]

private lemma bddAbove_bias_set {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {K g : ℝ → ℝ} {m : ℕ} {κ c C D x r A s b : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hx : 0 < x) (hr : 1 < r) (hA_pos : 0 < A) (hs : 0 < s)
    (hb : 0 < b) (hbr : b ≤ Real.log r) :
    BddAbove {e : ℝ | ∃ (fX' : ℝ → ℝ) (Y' : ℕ → Ω → ℝ),
      fX' ∈ localHolderDensityClass x r A s ∧
      (∀ j < 1, Measurable (Y' j)) ∧
      (∀ j < 1, P.map (Y' j) =
        (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦
          ENNReal.ofReal (multConv fX' g y)) ∧
      e = |∫ ω, realMellinDeconvEstimator K g b Y' 1 x ω ∂P - fX' x|} := by
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := localHolderDensityClass_uniform_bound hx hr hA_pos hs
  obtain ⟨M_K, hMK⟩ := hA.hK_bdd
  have hMK_nn : 0 ≤ M_K := (abs_nonneg _).trans (hMK 0)
  refine ⟨2 * (r * M₀ * M_K) + M₀, ?_⟩
  rintro e ⟨fX', Y', hfX', hYm', hYl', rfl⟩
  obtain ⟨hfXm', hfXnn', hfXi', _, _, _⟩ := mem_localHolderDensityClass_iff.mp hfX'
  rw [expectation_mellinDeconvEstimator_eq hA hB1 hfXm' hfXnn' hfXi' hb le_rfl hYm' hYl' hx,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hr_pos : 0 < r := by positivity
  have hnorm_le :
      ‖∫ u in Set.Ioc (-1 : ℝ) 1, Real.exp (-b * u) * fX' (x * Real.exp (-b * u)) * K u‖ ≤
        (r * M₀ * M_K) * volume.real (Set.Ioc (-1 : ℝ) 1) := by
    refine MeasureTheory.norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun u hu ↦ ?_
    have hexp_ge : r⁻¹ ≤ Real.exp (-b * u) :=
      (by rw [Real.exp_neg, Real.exp_log hr_pos] : r⁻¹ = Real.exp (-Real.log r)) ▸
        Real.exp_le_exp.mpr (by nlinarith [hu.1, hu.2])
    have hexp_le : Real.exp (-b * u) ≤ r :=
      (Real.exp_le_exp.mpr (by nlinarith [hu.1, hu.2])).trans_eq (Real.exp_log hr_pos)
    have hmem : x * Real.exp (-b * u) ∈ Set.Icc (r⁻¹ * x) (r * x) :=
      ⟨by nlinarith, by nlinarith⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (hfXnn' _)]
    exact mul_le_mul (mul_le_mul hexp_le (hM₀ fX' hfX' _ hmem) (hfXnn' _) (by positivity))
      (hMK u) (abs_nonneg _) (by positivity)
  have hvol : volume.real (Set.Ioc (-1 : ℝ) 1) = 2 := by
    rw [Real.volume_real_Ioc_of_le (by norm_num)]; norm_num
  rw [hvol, Real.norm_eq_abs] at hnorm_le
  have hx_mem : x ∈ Set.Icc (r⁻¹ * x) (r * x) :=
    ⟨mul_le_of_le_one_left hx.le (inv_le_one_of_one_le₀ hr.le), le_mul_of_one_le_left hx.le hr.le⟩
  have hfx_le : |fX' x| ≤ M₀ := (abs_of_nonneg (hfXnn' x)).trans_le (hM₀ fX' hfX' x hx_mem)
  calc |(∫ u in Set.Ioc (-1 : ℝ) 1,
          Real.exp (-b * u) * fX' (x * Real.exp (-b * u)) * K u) - fX' x|
      ≤ |∫ u in Set.Ioc (-1 : ℝ) 1,
            Real.exp (-b * u) * fX' (x * Real.exp (-b * u)) * K u| + |fX' x| := abs_sub _ _
    _ ≤ (r * M₀ * M_K) * 2 + M₀ := add_le_add hnorm_le hfx_le
    _ = 2 * (r * M₀ * M_K) + M₀ := by ring

/-- **Minimax MSE upper bound** (Theorem 4.2, `\label{th:upper-bounds-estimators}`):
under `AssumptionA` (`m ≥ ⌊s⌋ + 1`), `AssumptionB1` (`κ > 1/2`), `AssumptionB2` (`j ≠ k`),
uniform log-density bounds, and algebraic mixing decay $O(k^{-(2 + \delta)})$, choosing
$b_n = c_b n^{-1 / (1 + 2\kappa + 2s)}$ achieves
$$\sup_{f_X \in \mathcal{F}_{x,r}(A, s)} \mathbb{E}|\widehat{f}_n(x) - f_X(x)|^2 \le
  C_{\mathrm{mse}} n^{-2s / (1 + 2\kappa + 2s)}$$
for all sufficiently large $n$. -/
theorem minimax_mse_upper_bound {K g : ℝ → ℝ} {m : ℕ} {κ c C D x r A s δ C_α M_1 M_2 : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hKft_deriv_L2 : Integrable (fun p : ℝ ↦ |p| ^ (2 * κ) * ‖deriv (kernelFourier K) p‖ ^ 2)
      volume)
    (hκ_half : 1 / 2 < κ)
    (hx : 0 < x) (hr : 1 < r) (hA_pos : 0 < A) (hs : 0 < s)
    (hm_ord : strictFloor s + 1 ≤ m)
    (hδ : 0 < δ) (hCα : 0 < C_α) (hM1 : 0 < M_1) (hM2 : 0 < M_2)
    (cb : ℝ) (hcb : 0 < cb) :
    let b : ℕ → ℝ := fun n ↦ cb * (n : ℝ) ^ (-(1 / (1 + 2 * κ + 2 * s)))
    ∃ C_mse > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      sSup {mse : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (_ : IsProbabilityMeasure P) (fX : ℝ → ℝ) (fY2 : ℕ → ℕ → ℝ → ℝ → ℝ)
        (X U : ℕ → Ω → ℝ),
        fX ∈ localHolderDensityClass x r A s ∧
        (∀ j : ℕ, Measurable (X j)) ∧ (∀ j : ℕ, Measurable (U j)) ∧
        IsStationaryProcess X P ∧ IsStationaryProcess U P ∧
        IndepFun (fun ω j ↦ X j ω) (fun ω j ↦ U j ω) P ∧
        (∀ k : ℕ, 1 ≤ k →
          ProbabilityTheory.natProcessAlphaMixing X P k ≤ C_α * (k : ℝ) ^ (-(2 + δ))) ∧
        (∀ k : ℕ, 1 ≤ k →
          ProbabilityTheory.natProcessAlphaMixing U P k ≤ C_α * (k : ℝ) ^ (-(2 + δ))) ∧
        AssumptionB2 (fun j ω ↦ X j ω * U j ω) P fY2 M_2 ∧
        (∀ j k : ℕ, ∀ u v : ℝ, 0 < u → 0 < v → u * v * fY2 j k u v ≤ M_2) ∧
        (∀ y : ℝ, 0 < y → y * multConv fX g y ≤ M_1) ∧
        P.map (fun ω ↦ X 0 ω * U 0 ω) =
          (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
            (fun y ↦ ENNReal.ofReal (multConv fX g y)) ∧
        mse = ∫ ω, (realMellinDeconvEstimator K g (b n)
          (fun j ω ↦ X j ω * U j ω) n x ω - fX x) ^ 2 ∂P} ≤
        C_mse * (n : ℝ) ^ (-(2 * s / (1 + 2 * κ + 2 * s))) := by
  intro b
  obtain ⟨C_var, hCvar_pos, b_max, hb_max_pos, hb_max_le1, hvar_all⟩ :=
    uniform_variance_upper_bound hA hB1 hKft_deriv_L2 hκ_half hx hδ hCα hM1 hM2
  let P₀ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hP₀ : IsProbabilityMeasure P₀ := ⟨by simp [P₀]⟩
  obtain ⟨C_bias, hCbias_pos, hbias_all⟩ :=
    @bias_upper_bound K g m κ c C D hA hB1 x r A s hx hr hA_pos hs hm_ord
      ℝ inferInstance P₀ hP₀ 1 le_rfl
  have hexp_pos : 0 < 1 / (1 + 2 * κ + 2 * s) := by positivity
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr
  let b_cap : ℝ := min b_max (Real.log r)
  have hb_cap_pos : 0 < b_cap := lt_min hb_max_pos hlogr_pos
  have hb_tendsto : Tendsto b atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / (1 + 2 * κ + 2 * s)))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
    simpa [b] using hpow.const_mul cb
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hb_tendsto.eventually (Iic_mem_nhds hb_cap_pos))
  let N₀ : ℕ := max N₁ 1
  let C_mse : ℝ := C_var * cb ^ (-(1 + 2 * κ)) + C_bias ^ 2 * cb ^ (2 * s) + 1
  have hCm_pos : 0 < C_mse := by dsimp only [C_mse]; positivity
  refine ⟨C_mse, hCm_pos, N₀, le_max_right _ _, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbn_pos : 0 < b n := by dsimp only [b]; positivity
  have hbn_le_cap : b n ≤ b_cap := hN₁ n hnN1
  have hbn_le_max : b n ≤ b_max := hbn_le_cap.trans (min_le_left _ _)
  have hbn_le_logr : b n ≤ Real.log r := hbn_le_cap.trans (min_le_right _ _)
  have hbn_le1 : b n ≤ 1 := hbn_le_max.trans hb_max_le1
  have h_rate_pos : 0 ≤ C_mse * (n : ℝ) ^ (-(2 * s / (1 + 2 * κ + 2 * s))) := by positivity
  refine Real.sSup_le ?_ h_rate_pos
  rintro mse ⟨Ω, mΩ, P, hP, fX, fY2, X, U, hfX_cls, hX_meas, hU_meas, hX_stat, hU_stat,
    hXU_indep, hX_mix, hU_mix, hB2, hfY2_log, hfY_log, hY0_law, rfl⟩
  let Y : ℕ → Ω → ℝ := fun j ω ↦ X j ω * U j ω
  have hY_meas : ∀ j : ℕ, Measurable (Y j) := fun j ↦ (hX_meas j).mul (hU_meas j)
  have hY_stat : IsStationaryProcess Y P :=
    isStationaryProcess_mul_of_indepFun hX_meas hU_meas hX_stat hU_stat hXU_indep
  have hY_law : ∀ j : ℕ, P.map (Y j) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (multConv fX g y) :=
    fun j ↦ by rw [(hY_stat.identDistrib_coord j).map_eq]; exact hY0_law
  have hfX_props := mem_localHolderDensityClass_iff.mp hfX_cls
  have hvar_n := hvar_all P fX fY2 X U hfX_props.1 hfX_props.2.1 hfX_props.2.2.1 hX_meas hU_meas
    hX_stat hU_stat hXU_indep hX_mix hU_mix hB2 hfY2_log hfY_log hY0_law n hn1 (b n) hbn_pos
    hbn_le_max
  obtain ⟨_, _, hEst_mem⟩ :=
    estimator_ae_eq_and_memLp hA hB1 hbn_pos hbn_le1 hx hY_meas hY_law n
  let μ : Measure ℝ :=
    (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (multConv fX g y)
  have hfX_intOn := integrableOn_Ioi_of_nonneg_of_integral_one hfX_props.2.2.1
  have hg_intOn := integrableOn_Ioi_of_nonneg_of_integral_one hB1.hg_int_one
  have hconv_one : (∫ y in Set.Ioi (0 : ℝ), multConv fX g y) = 1 :=
    integral_multConv_eq_one hfX_intOn hg_intOn hfX_props.2.2.1 hB1.hg_int_one
  have hconv_intOn := integrableOn_Ioi_of_nonneg_of_integral_one hconv_one
  have hconv_nn : ∀ y ∈ Set.Ioi (0 : ℝ), 0 ≤ multConv fX g y := fun y hy ↦
    multConv_nonneg (fun z _ ↦ hfX_props.2.1 z) (fun z _ ↦ hB1.hg_nonneg z) hy
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    dsimp only [μ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hconv_intOn
        (ae_restrict_of_forall_mem measurableSet_Ioi hconv_nn),
      hconv_one, ENNReal.ofReal_one]
  let Y₀ : ℕ → ℝ → ℝ := fun _ u ↦ μ.quantile u
  have hY₀_meas : ∀ j < 1, Measurable (Y₀ j) := fun _ _ ↦ Measure.measurable_quantile μ
  have hY₀_law : ∀ j < 1, P₀.map (Y₀ j) = μ := fun _ _ ↦ by
    dsimp only [P₀, Y₀]
    exact @Measure.map_quantile_volume_Ioo μ hμ_prob
  have h_exp_eq : (∫ ω, realMellinDeconvEstimator K g (b n) Y n x ω ∂P) =
      ∫ u, realMellinDeconvEstimator K g (b n) Y₀ 1 x u ∂P₀ := by
    rw [expectation_mellinDeconvEstimator_eq hA hB1 hfX_props.1 hfX_props.2.1 hfX_props.2.2.1
        hbn_pos hn1 (fun j _ ↦ hY_meas j) (fun j _ ↦ hY_law j) hx,
      @expectation_mellinDeconvEstimator_eq ℝ inferInstance P₀ hP₀ K g fX m κ c C D hA hB1
        hfX_props.1 hfX_props.2.1 hfX_props.2.2.1 (b n) hbn_pos Y₀ 1 le_rfl hY₀_meas hY₀_law x hx]
  have hbias_le : |∫ ω, realMellinDeconvEstimator K g (b n) Y n x ω ∂P - fX x| ≤
      C_bias * (b n) ^ s := by
    rw [h_exp_eq]
    exact (le_csSup (bddAbove_bias_set P₀ hA hB1 hx hr hA_pos hs hbn_pos hbn_le_logr)
      ⟨fX, Y₀, hfX_cls, hY₀_meas, hY₀_law, rfl⟩).trans (hbias_all (b n) hbn_pos hbn_le_logr)
  have hbias_sq : (∫ ω, realMellinDeconvEstimator K g (b n) Y n x ω ∂P - fX x) ^ 2 ≤
      C_bias ^ 2 * (b n) ^ (2 * s) := by
    calc (∫ ω, realMellinDeconvEstimator K g (b n) Y n x ω ∂P - fX x) ^ 2
        = |∫ ω, realMellinDeconvEstimator K g (b n) Y n x ω ∂P - fX x| ^ 2 := (sq_abs _).symm
      _ ≤ (C_bias * (b n) ^ s) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hbias_le 2
      _ = C_bias ^ 2 * ((b n) ^ s) ^ 2 := by ring
      _ = C_bias ^ 2 * (b n) ^ (2 * s) := by
          rw [← Real.rpow_natCast ((b n) ^ s) 2, ← Real.rpow_mul hbn_pos.le, Nat.cast_ofNat,
            mul_comm s 2]
  let α : ℝ := 1 + 2 * κ + 2 * s
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have h_var_rate : ((n : ℝ) * (b n) ^ (1 + 2 * κ))⁻¹ =
      cb ^ (-(1 + 2 * κ)) * (n : ℝ) ^ (-(2 * s / α)) := by
    dsimp only [b]
    rw [Real.mul_rpow hcb.le (by positivity), ← Real.rpow_mul hn_pos.le,
      show -(1 / α) * (1 + 2 * κ) = -((1 + 2 * κ) / α) by ring,
      ← mul_assoc ((n : ℝ)),
      mul_comm (n : ℝ) (cb ^ (1 + 2 * κ)), mul_assoc (cb ^ (1 + 2 * κ))]
    have hn_comb : (n : ℝ) * (n : ℝ) ^ (-((1 + 2 * κ) / α)) = (n : ℝ) ^ (2 * s / α) := by
      conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]
      congr 1
      dsimp only [α]; field_simp [hα_pos.ne']; ring
    rw [hn_comb, mul_inv, Real.rpow_neg hcb.le, Real.rpow_neg hn_pos.le]
  have h_bias_rate : (b n) ^ (2 * s) = cb ^ (2 * s) * (n : ℝ) ^ (-(2 * s / α)) := by
    dsimp only [b]
    rw [Real.mul_rpow hcb.le (by positivity), ← Real.rpow_mul hn_pos.le]
    congr 2; ring
  have hmse_eq := mse_eq_variance_add_bias_sq hEst_mem (fX x)
  calc ∫ ω, (realMellinDeconvEstimator K g (b n) Y n x ω - fX x) ^ 2 ∂P
      = Var[realMellinDeconvEstimator K g (b n) Y n x; P] +
          (∫ ω, realMellinDeconvEstimator K g (b n) Y n x ω ∂P - fX x) ^ 2 := hmse_eq
    _ ≤ C_var * ((n : ℝ) * (b n) ^ (1 + 2 * κ))⁻¹ + C_bias ^ 2 * (b n) ^ (2 * s) :=
        add_le_add hvar_n hbias_sq
    _ = (C_var * cb ^ (-(1 + 2 * κ)) + C_bias ^ 2 * cb ^ (2 * s)) *
          (n : ℝ) ^ (-(2 * s / α)) := by
        rw [h_var_rate, h_bias_rate]; ring
    _ ≤ C_mse * (n : ℝ) ^ (-(2 * s / (1 + 2 * κ + 2 * s))) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
        dsimp only [C_mse]; linarith

end MinimaxUpperBound

end Papers.arxiv_2403_13410
