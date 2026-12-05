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

public import Papers.arxiv_2403_13410.BlockCLT
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Order.Filter.LiminfLimsup
import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Analysis.Normed.Ring.ProdSubProd

/-!
# Asymptotic Normality of the Mellin Deconvolution Density Estimator

This module establishes the asymptotic normality theory for the centered Mellin deconvolution
density estimator $\widehat{f}_n(x) - \mathbb{E}\widehat{f}_n(x)$ under stationary $\alpha$-mixing
observations (Section 4.1, Theorem 4.1 `\label{th:asymptotic-normality-estimators}`, proved in
Section 5.3 via the Bernstein block decomposition and Volkonskii–Rozanov decoupling in
`Papers/arxiv-2403.13410/BlockCLT.lean`).

## Main declarations

- `Papers.«arxiv-2403.13410».tendsto_charFun_sub_exp_variance_zero`: convergence of the centered
  normalized characteristic function $\mathbb{E}[e^{it T_n}] - e^{-t^2 \mathrm{Var}(T_n)/2} \to 0$.
- `Papers.«arxiv-2403.13410».asymptotic_normality_estimator`: Theorem 4.1
  (`\label{th:asymptotic-normality-estimators}`, `eq:33`–`eq:34`), establishing exact $\limsup$ /
  $\liminf$ characteristic-function envelopes, Gaussian weak convergence along every
  variance-convergent subsequence, and attainment of $\mathcal{N}(0, \sigma_1^2(x))$ and
  $\mathcal{N}(0, \sigma_2^2(x))$.

## Source correspondence

- `main.tex` (`arXiv:2403.13410`): Section 4.1 (Theorem 4.1) and
  Section 5.3 (`eq:69`–`eq:612`).

## Formalization notes

- In Theorem 4.1 (`\label{th:asymptotic-normality-estimators}`), `main.tex` states the mixing-gap
  condition $(n / b_n)^{1/2} \alpha_U(s_n) \to 0$ while omitting $(n / b_n)^{1/2} \alpha_X(s_n)
  \to 0$ (needed for $(n / b_n)^{1/2} \alpha_Y(s_n) \to 0$) and $b_n \to 0$; see
  `Papers/arxiv-2403.13410/README.md`.
-/

public section

namespace Papers.arxiv_2403_13410

open MeasureTheory Complex Filter ProbabilityTheory
open PaperLib PaperLib.ProbabilityTheory
open scoped Topology ENNReal

section AsymptoticNormalityEstimator

private lemma charFun_sub_exp_and_var_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K g fY : ℝ → ℝ} {fY2 : ℕ → ℕ → ℝ → ℝ → ℝ}
    {m : ℕ} {κ c C D M_1 M_2 δ C_α : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hKft_deriv_L2 : Integrable (fun p : ℝ ↦ |p| ^ (2 * κ) * ‖deriv (kernelFourier K) p‖ ^ 2)
      volume)
    (hκ_half : 1 / 2 < κ)
    {X U : ℕ → Ω → ℝ}
    (hX_meas : ∀ j : ℕ, Measurable (X j)) (hU_meas : ∀ j : ℕ, Measurable (U j))
    (hX_stat : IsStationaryProcess X P) (hU_stat : IsStationaryProcess U P)
    (hXU_indep : IndepFun (fun ω (j : ℕ) ↦ X j ω) (fun ω (j : ℕ) ↦ U j ω) P)
    (hB2 : AssumptionB2 (fun j ω ↦ X j ω * U j ω) P fY2 M_2)
    (hfY_meas : Measurable fY) (hfY_nonneg : ∀ y : ℝ, 0 ≤ fY y)
    (hfY_log_bdd : ∀ y : ℝ, 0 < y → y * fY y ≤ M_1)
    (hfY2_log_bdd : ∀ j k : ℕ, ∀ u v : ℝ, 0 < u → 0 < v → u * v * fY2 j k u v ≤ M_2)
    (hY0_law : P.map (fun ω ↦ X 0 ω * U 0 ω) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (fY y))
    (hδ : 0 < δ) (hCα : 0 < C_α)
    (hX_mix : ∀ k : ℕ, 1 ≤ k → natProcessAlphaMixing X P k ≤ C_α * (k : ℝ) ^ (-(2 + δ)))
    (hU_mix : ∀ k : ℕ, 1 ≤ k → natProcessAlphaMixing U P k ≤ C_α * (k : ℝ) ^ (-(2 + δ)))
    {b : ℕ → ℝ} (hb_pos : ∀ n : ℕ, 0 < b n) (hb_tendsto : Tendsto b atTop (𝓝 0))
    (hnb_inf : Tendsto (fun n : ℕ ↦ (n : ℝ) * (b n) ^ (1 + 2 * κ)) atTop atTop)
    {s : ℕ → ℕ} (hs_inf : Tendsto s atTop atTop)
    (hs_o : Tendsto (fun n : ℕ ↦ (s n : ℝ) / Real.sqrt ((n : ℝ) * b n)) atTop (𝓝 0))
    (hU_mix_s : Tendsto (fun n : ℕ ↦
      Real.sqrt ((n : ℝ) / b n) * natProcessAlphaMixing U P (s n)) atTop (𝓝 0))
    (hX_mix_s : Tendsto (fun n : ℕ ↦
      Real.sqrt ((n : ℝ) / b n) * natProcessAlphaMixing X P (s n)) atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) :
    let Y : ℕ → Ω → ℝ := fun j ω ↦ X j ω * U j ω
    let T : ℕ → Ω → ℝ := fun n ω ↦
      Real.sqrt (n : ℝ) * (b n) ^ (1 / 2 + κ) *
        (realMellinDeconvEstimator K g (b n) Y n x ω -
          ∫ ω', realMellinDeconvEstimator K g (b n) Y n x ω' ∂P)
    (∃ M : ℝ, ∀ᶠ n : ℕ in atTop, Var[T n; P] ∈ Set.Icc 0 M) ∧
    (∀ t : ℝ, Tendsto (fun n : ℕ ↦
      charFun (P.map (T n)) t - Complex.exp (-((t : ℂ) ^ 2 * (Var[T n; P] : ℂ) / 2)))
      atTop (𝓝 0)) := by
  intro Y T
  have hY_meas : ∀ j : ℕ, Measurable (Y j) := fun j ↦ (hX_meas j).mul (hU_meas j)
  have hY_stat : IsStationaryProcess Y P :=
    isStationaryProcess_mul_of_indepFun hX_meas hU_meas hX_stat hU_stat hXU_indep
  have hY_law : ∀ j : ℕ, P.map (Y j) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (fY y) := fun j ↦ by
    rw [(hY_stat.identDistrib_coord j).map_eq]; exact hY0_law
  have hY_mix_s : Tendsto (fun n : ℕ ↦
      Real.sqrt ((n : ℝ) / b n) * natProcessAlphaMixing Y P (s n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hX_mix_s.add hU_mix_s)
      (.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (natProcessAlphaMixing_nonneg _ _ _))
      (.of_forall fun n ↦ ?_)
    have hmul := natProcessAlphaMixing_mul_le hX_meas hU_meas hXU_indep (s n)
    calc Real.sqrt ((n : ℝ) / b n) * natProcessAlphaMixing Y P (s n)
        ≤ Real.sqrt ((n : ℝ) / b n) *
            (natProcessAlphaMixing X P (s n) + natProcessAlphaMixing U P (s n)) :=
          mul_le_mul_of_nonneg_left hmul (Real.sqrt_nonneg _)
      _ = _ := by rw [Real.sqrt_div (Nat.cast_nonneg n)]; ring
  obtain ⟨r, k, hblk_ev, hr_sqrt, hr_n, _, hks_n, hrem_n, hmix_k⟩ :=
    exists_block_params hκ_half hb_pos hb_tendsto hnb_inf hs_inf hs_o
      (natProcessAlphaMixing_nonneg Y P) (natProcessAlphaMixing_anti Y P) hY_mix_s
  obtain ⟨D₀, _, hD₀⟩ := norm_deconvKernel_le hA hB1
  obtain ⟨D_L1, _, hDL1⟩ := integral_norm_deconvKernel_le hA hB1 hKft_deriv_L2 hκ_half
  obtain ⟨D₂, _, hD₂⟩ :=
    integral_norm_rpow_deconvKernel_le hA hB1 hKft_deriv_L2 hκ_half (by norm_num : (1 : ℝ) ≤ 2)
  obtain ⟨err_cov, herr_cov_tendsto, herr_cov_ev⟩ :=
    sum_abs_cov_deconvScore_tendsto_zero hA hB1 hKft_deriv_L2 hκ_half hX_meas hU_meas
      hX_stat hU_stat hXU_indep hB2 hfY_meas hfY_nonneg hfY_log_bdd hfY2_log_bdd hY0_law
      hδ hCα hX_mix hU_mix hb_pos hb_tendsto x
  have hM1_nn : 0 ≤ M_1 := (mul_nonneg zero_le_one (hfY_nonneg 1)).trans (hfY_log_bdd 1 zero_lt_one)
  let Z : ℕ → ℕ → Ω → ℝ := fun n j ω ↦ deconvScore K g (b n) x (Y j ω)
  let μZ : ℕ → ℝ := fun n ↦ ∫ ω, Z n 0 ω ∂P
  let V : ℕ → ℕ → Ω → ℝ := fun n j ω ↦ x⁻¹ * (b n) ^ (1 / 2 + κ) * (Z n j ω - μZ n)
  let M_V : ℝ := x⁻¹ ^ 2 * (M_1 * D₂)
  let C_V : ℝ := x⁻¹ * (D₀ + M_1 * D_L1)
  let η_cov : ℕ → ℝ := fun n ↦ x⁻¹ ^ 2 * err_cov n
  have hMV_nn : 0 ≤ M_V := by positivity
  have hZ_meas : ∀ n j : ℕ, Measurable (Z n j) := fun n j ↦
    (measurable_deconvScore hA hB1 (hb_pos n) x).comp (hY_meas j)
  have hZ_stat : ∀ n : ℕ, IsStationaryProcess (Z n) P := fun n ↦
    hY_stat.comp_measurable (measurable_deconvScore hA hB1 (hb_pos n) x)
  have hV_meas : ∀ n j : ℕ, Measurable (V n j) := fun n j ↦
    measurable_const.mul ((hZ_meas n j).sub measurable_const)
  have hZ_memLp : ∀ n, b n ≤ 1 → ∀ j, MemLp (Z n j) 2 P := fun n hb1 j ↦
    MemLp.of_bound (hZ_meas n j).aestronglyMeasurable (D₀ * (b n) ^ (-1 - κ))
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_deconvScore_le hD₀ (hb_pos n) hb1 x (Y j ω))
  have hZ0_mean : ∀ n, b n ≤ 1 → |μZ n| ≤ M_1 * D_L1 * (b n) ^ (-κ) := fun n hb1 ↦
    abs_integral_deconvScore_le hA hB1 hKft_deriv_L2 hκ_half hDL1
      hfY_meas hfY_nonneg hfY_log_bdd (hY_meas 0) (hY_law 0) (x := x) (hb_pos n) hb1
  have hV_sup : ∀ n, b n ≤ 1 → ∀ j ω, |V n j ω| ≤ C_V / Real.sqrt (b n) := fun n hb1 j ω ↦ by
    have hbn := hb_pos n
    have hb_sq : (b n) ^ (1 / 2 + κ) * (b n) ^ (-1 - κ) = (Real.sqrt (b n))⁻¹ := by
      rw [← Real.rpow_add hbn, show (1 / 2 + κ) + (-1 - κ) = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg hbn.le, ← Real.sqrt_eq_rpow]
    have hb_mu : (b n) ^ (1 / 2 + κ) * (b n) ^ (-κ) ≤ (Real.sqrt (b n))⁻¹ := by
      rw [← Real.rpow_add hbn, show (1 / 2 + κ) + -κ = 1 / 2 by ring, ← Real.sqrt_eq_rpow,
        ← one_div, le_div_iff₀ (Real.sqrt_pos.mpr hbn), Real.mul_self_sqrt hbn.le]
      exact hb1
    have hD₀_nn : 0 ≤ D₀ := (abs_nonneg _).trans
      (by simpa using abs_deconvScore_le hD₀ zero_lt_one le_rfl x 1)
    dsimp only [V, C_V]
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hx), abs_of_pos (Real.rpow_pos_of_pos hbn _)]
    calc x⁻¹ * (b n) ^ (1 / 2 + κ) * |Z n j ω - μZ n|
        ≤ x⁻¹ * (b n) ^ (1 / 2 + κ) * (D₀ * (b n) ^ (-1 - κ) + M_1 * D_L1 * (b n) ^ (-κ)) :=
          mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
            (abs_deconvScore_le hD₀ hbn hb1 x (Y j ω)) (hZ0_mean n hb1))) (by positivity)
      _ = x⁻¹ * (D₀ * ((b n) ^ (1 / 2 + κ) * (b n) ^ (-1 - κ)) +
            M_1 * D_L1 * ((b n) ^ (1 / 2 + κ) * (b n) ^ (-κ))) := by ring
      _ ≤ x⁻¹ * (D₀ * (Real.sqrt (b n))⁻¹ + M_1 * D_L1 * (Real.sqrt (b n))⁻¹) := by
          gcongr; exact hb_sq.le
      _ = x⁻¹ * (D₀ + M_1 * D_L1) / Real.sqrt (b n) := by rw [div_eq_mul_inv]; ring
  have hV_memLp : ∀ n, b n ≤ 1 → ∀ j, MemLp (V n j) 2 P := fun n hb1 j ↦
    ((hZ_memLp n hb1 j).sub (memLp_const (μZ n))).const_mul _
  have hV_mean : ∀ n, b n ≤ 1 → ∀ j, ∫ ω, V n j ω ∂P = 0 := fun n hb1 j ↦ by
    dsimp only [V]
    rw [integral_const_mul, integral_sub ((hZ_memLp n hb1 j).integrable one_le_two)
        (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul,
      ((hZ_stat n).identDistrib_coord j).integral_eq, sub_self, mul_zero]
  have hV_var : ∀ n, b n ≤ 1 → ∀ j, Var[V n j; P] ≤ M_V := fun n hb1 j ↦ by
    have hbn := hb_pos n
    have hZ0_sq : ∫ ω, |Z n 0 ω| ^ (2 : ℝ) ∂P ≤ M_1 * D₂ * (b n) ^ (-1 - 2 * κ) := by
      simpa only [show (1 : ℝ) - 2 - 2 * κ = -1 - 2 * κ by ring] using
        integral_rpow_abs_deconvScore_le hA hB1 hKft_deriv_L2 hκ_half (by norm_num : (1 : ℝ) ≤ 2)
          hD₂ hfY_meas hfY_nonneg hfY_log_bdd (hY_meas 0) (hY_law 0) (x := x) hbn hb1
    have hVar_Z0 : Var[Z n 0; P] ≤ M_1 * D₂ * (b n) ^ (-1 - 2 * κ) :=
      (variance_le_expectation_sq (hZ_meas n 0).aestronglyMeasurable).trans <|
        (integral_congr_ae (.of_forall fun ω ↦ by
          simp only [Pi.pow_apply, Real.rpow_two, sq_abs])).trans_le hZ0_sq
    have hVar_Vj : Var[V n j; P] = Var[V n 0; P] := ((hZ_stat n).identDistrib_coord j).comp
      (measurable_const.mul (measurable_id.sub measurable_const)) |>.variance_eq
    have hpow : ((b n) ^ (1 / 2 + κ)) ^ 2 = (b n) ^ (1 + 2 * κ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hbn.le]; congr 1; push_cast; ring
    have hcancel : (b n) ^ (1 + 2 * κ) * (b n) ^ (-1 - 2 * κ) = 1 := by
      rw [← Real.rpow_add hbn, show (1 + 2 * κ) + (-1 - 2 * κ) = 0 by ring, Real.rpow_zero]
    rw [hVar_Vj]; dsimp only [V]
    rw [variance_const_mul, variance_sub_const (hZ_meas n 0).aestronglyMeasurable,
      mul_pow, hpow, mul_assoc]
    calc x⁻¹ ^ 2 * ((b n) ^ (1 + 2 * κ) * Var[Z n 0; P])
        ≤ x⁻¹ ^ 2 * ((b n) ^ (1 + 2 * κ) * (M_1 * D₂ * (b n) ^ (-1 - 2 * κ))) := by gcongr
      _ = M_V := by
          dsimp only [M_V]
          rw [show x⁻¹ ^ 2 * ((b n) ^ (1 + 2 * κ) * (M_1 * D₂ * (b n) ^ (-1 - 2 * κ))) =
            x⁻¹ ^ 2 * (M_1 * D₂) * ((b n) ^ (1 + 2 * κ) * (b n) ^ (-1 - 2 * κ)) by ring,
            hcancel, mul_one]
  have hcov_V : ∀ᶠ n : ℕ in atTop, ∀ (j N : ℕ),
      ∑ d ∈ Finset.Ico 1 N, |cov[V n j, V n (j + d); P]| ≤ η_cov n := by
    filter_upwards [herr_cov_ev, hb_tendsto.eventually (Iic_mem_nhds zero_lt_one)] with n hn hb1 j N
    have hbn := hb_pos n
    have hpow : ((b n) ^ (1 / 2 + κ)) ^ 2 = (b n) ^ (1 + 2 * κ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hbn.le]; congr 1; push_cast; ring
    have hterm : ∀ d : ℕ, |cov[V n j, V n (j + d); P]| =
        x⁻¹ ^ 2 * ((b n) ^ (1 + 2 * κ) * |cov[Z n (j + d), Z n j; P]|) := fun d ↦ by
      dsimp only [V]
      rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_sub_const_left ((hZ_memLp n hb1 j).integrable one_le_two),
        covariance_sub_const_right ((hZ_memLp n hb1 (j + d)).integrable one_le_two),
        covariance_comm (Z n j), abs_mul, abs_of_nonneg (by positivity),
        abs_mul, abs_of_nonneg (by positivity)]
      calc (x⁻¹ * (b n) ^ (1 / 2 + κ)) *
            (x⁻¹ * (b n) ^ (1 / 2 + κ) * |cov[Z n (j + d), Z n j; P]|)
          = x⁻¹ ^ 2 * (((b n) ^ (1 / 2 + κ)) ^ 2 * |cov[Z n (j + d), Z n j; P]|) := by ring
        _ = _ := by rw [hpow]
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hn j N) (by positivity)
  have hη_cov_zero : Tendsto η_cov atTop (𝓝 0) := by
    dsimp only [η_cov]
    simpa only [mul_zero] using herr_cov_tendsto.const_mul (x⁻¹ ^ 2)
  have hT_ae_sum : ∀ᶠ n : ℕ in atTop,
      T n =ᵐ[P] fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, V n j ω := by
    filter_upwards [hblk_ev] with n ⟨hn1, _, _, hb1, _⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have h_est_ae := est_ae_eq_sum_deconvScore hA hB1 hY_meas hY_law (hb_pos n) hx n
    have h_est_mean : ∫ ω, realMellinDeconvEstimator K g (b n) Y n x ω ∂P =
        ((n : ℝ) * x)⁻¹ * ((n : ℝ) * μZ n) := by
      rw [integral_congr_ae h_est_ae, integral_const_mul,
        integral_finsetSum _ fun j _ ↦ (hZ_memLp n hb1 j).integrable one_le_two]
      have hconst : ∀ j ∈ Finset.range n, (∫ ω, Z n j ω ∂P) = μZ n := fun j _ ↦
        ((hZ_stat n).identDistrib_coord j).integral_eq
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    filter_upwards [h_est_ae] with ω hω
    dsimp only [T, V]
    rw [hω, h_est_mean, ← mul_sub, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    have hsq : Real.sqrt (n : ℝ) * ((n : ℝ) * x)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ * x⁻¹ := by
      calc Real.sqrt (n : ℝ) * ((n : ℝ) * x)⁻¹
          = Real.sqrt (n : ℝ) * ((Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * x)⁻¹ := by
            nth_rw 2 [← Real.mul_self_sqrt hn_pos.le]
        _ = (Real.sqrt (n : ℝ))⁻¹ * x⁻¹ := by
            field_simp [(Real.sqrt_pos.mpr hn_pos).ne', hx.ne']
    calc Real.sqrt (n : ℝ) * (b n) ^ (1 / 2 + κ) *
          (((n : ℝ) * x)⁻¹ * ((∑ j ∈ Finset.range n, Z n j ω) - (n : ℝ) * μZ n))
        = (Real.sqrt (n : ℝ) * ((n : ℝ) * x)⁻¹) *
            ((b n) ^ (1 / 2 + κ) * ((∑ j ∈ Finset.range n, Z n j ω) - (n : ℝ) * μZ n)) := by ring
      _ = _ := by rw [hsq]; ring
  have hS_var_eq : ∀ᶠ n : ℕ in atTop,
      Var[T n; P] = (n : ℝ)⁻¹ * ∫ ω, (∑ i ∈ Finset.range n, V n i ω) ^ 2 ∂P := by
    filter_upwards [hblk_ev, hT_ae_sum] with n ⟨hn1, _, _, hb1, _⟩ hTae
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hsum_mem := (memLp_finset_sum_apply (Finset.range n) fun i _ ↦ hV_memLp n hb1 i).const_mul
      (Real.sqrt (n : ℝ))⁻¹
    have hsum_mean : ∫ ω, ((Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, V n i ω) ∂P = 0 := by
      rw [integral_const_mul,
        integral_finset_sum_apply_eq_zero _ (fun i _ ↦ hV_memLp n hb1 i)
          (fun i _ ↦ hV_mean n hb1 i), mul_zero]
    rw [variance_congr hTae, variance_of_integral_eq_zero hsum_mem.aemeasurable hsum_mean]
    simp_rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le, integral_const_mul]
  have hT_var_Icc : ∀ᶠ n : ℕ in atTop, Var[T n; P] ∈ Set.Icc 0 (M_V + 1) := by
    filter_upwards [hblk_ev, hcov_V, hS_var_eq, hη_cov_zero.eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n ⟨hn1, _, _, hb1, _⟩ hcov hvar hη1
    refine ⟨variance_nonneg _ _, ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hL2 := integral_sq_finset_sum_le (hV_memLp n hb1) (hV_mean n hb1) (hV_var n hb1) hcov
      (Finset.range n)
    rw [Finset.card_range] at hL2; rw [hvar]
    calc (n : ℝ)⁻¹ * ∫ ω, (∑ i ∈ Finset.range n, V n i ω) ^ 2 ∂P
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (M_V + 2 * η_cov n)) := by gcongr
      _ = M_V + 2 * η_cov n := by field_simp [hn_pos.ne']
      _ ≤ M_V + 1 := by linarith
  refine ⟨⟨M_V + 1, hT_var_Icc⟩, fun t ↦ ?_⟩
  let B_big : ℕ → ℕ → Finset ℕ := fun n j ↦ Finset.Ico (j * (r n + s n)) (j * (r n + s n) + r n)
  let A_small : ℕ → Finset ℕ := fun n ↦
    (Finset.range (k n)).biUnion fun j ↦
      Finset.Ico (j * (r n + s n) + r n) ((j + 1) * (r n + s n))
  let A_rem : ℕ → Finset ℕ := fun n ↦ Finset.Ico (k n * (r n + s n)) n
  let S_big : ℕ → Ω → ℝ := fun n ω ↦ ∑ j ∈ Finset.range (k n), ∑ i ∈ B_big n j, V n i ω
  let S_small : ℕ → Ω → ℝ := fun n ω ↦ ∑ i ∈ A_small n, V n i ω
  let S_rem : ℕ → Ω → ℝ := fun n ω ↦ ∑ i ∈ A_rem n, V n i ω
  have hL2_set : ∀ (A : ℕ → Finset ℕ) (c₀ : ℕ → ℝ), Tendsto c₀ atTop (𝓝 0) →
      (∀ᶠ n : ℕ in atTop, ((A n).card : ℝ) ≤ (n : ℝ) * c₀ n) →
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ ω, (∑ i ∈ A n, V n i ω) ^ 2 ∂P) atTop (𝓝 0) := by
    intro A c₀ hc₀ hcard
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero, add_zero, zero_mul] using
        hc₀.mul ((tendsto_const_nhds (x := M_V)).add (hη_cov_zero.const_mul 2)))
      (.of_forall fun _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (integral_nonneg fun _ ↦ sq_nonneg _)) ?_
    filter_upwards [hblk_ev, hcov_V, hcard] with n ⟨hn1, _ , _, hb1, _⟩ hcov hcn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hMV_cov_nn : 0 ≤ M_V + 2 * η_cov n := by
      have := hcov 0 1; rw [Finset.Ico_self, Finset.sum_empty] at this; linarith
    have hL2 := integral_sq_finset_sum_le (hV_memLp n hb1) (hV_mean n hb1) (hV_var n hb1) hcov
      (A n)
    calc (n : ℝ)⁻¹ * ∫ ω, (∑ i ∈ A n, V n i ω) ^ 2 ∂P
        ≤ (n : ℝ)⁻¹ * (((A n).card : ℝ) * (M_V + 2 * η_cov n)) := by gcongr
      _ ≤ (n : ℝ)⁻¹ * (((n : ℝ) * c₀ n) * (M_V + 2 * η_cov n)) := by gcongr
      _ = c₀ n * (M_V + 2 * η_cov n) := by field_simp [hn_pos.ne']
  have hS_small_L2 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ ω, S_small n ω ^ 2 ∂P) atTop (𝓝 0) :=
    hL2_set A_small (fun n ↦ ((k n : ℝ) * (s n : ℝ)) / (n : ℝ)) hks_n <|
      hblk_ev.mono fun n ⟨hn1, _⟩ ↦ by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        have hcard : (A_small n).card ≤ k n * s n := Finset.card_biUnion_le.trans <|
          (Finset.sum_le_sum (g := fun _ ↦ s n) fun j _ ↦ by
            rw [Nat.card_Ico, Nat.add_mul, one_mul]; omega).trans_eq
              (by simp [Finset.sum_const, smul_eq_mul])
        calc ((A_small n).card : ℝ) ≤ (k n : ℝ) * (s n : ℝ) := by exact_mod_cast hcard
          _ = (n : ℝ) * (((k n : ℝ) * (s n : ℝ)) / (n : ℝ)) := by field_simp [hn_pos.ne']
  have hS_rem_L2 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ ω, S_rem n ω ^ 2 ∂P) atTop (𝓝 0) :=
    hL2_set A_rem (fun n ↦ ((n - k n * (r n + s n) : ℕ) : ℝ) / (n : ℝ)) hrem_n <|
      hblk_ev.mono fun n ⟨hn1, _⟩ ↦ by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        simp only [A_rem, Nat.card_Ico]; field_simp [hn_pos.ne']; exact le_rfl
  have hR_L2 : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∫ ω, (S_small n ω + S_rem n ω) ^ 2 ∂P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hS_small_L2.const_mul 2).add (hS_rem_L2.const_mul 2))
      (.of_forall fun _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (integral_nonneg fun _ ↦ sq_nonneg _)) ?_
    filter_upwards [hblk_ev] with n ⟨_, _, _, hb1, _⟩
    have hsm_m := memLp_finset_sum_apply (A_small n) fun i _ ↦ hV_memLp n hb1 i
    have hrm_m := memLp_finset_sum_apply (A_rem n) fun i _ ↦ hV_memLp n hb1 i
    have hint_le : ∫ ω, (S_small n ω + S_rem n ω) ^ 2 ∂P ≤
        2 * ∫ ω, S_small n ω ^ 2 ∂P + 2 * ∫ ω, S_rem n ω ^ 2 ∂P := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hsm_m.integrable_sq.const_mul 2) (hrm_m.integrable_sq.const_mul 2)]
      exact integral_mono ((hsm_m.add hrm_m).integrable_sq)
        ((hsm_m.integrable_sq.const_mul 2).add (hrm_m.integrable_sq.const_mul 2))
        fun ω ↦ by nlinarith [sq_nonneg (S_small n ω - S_rem n ω)]
    calc (n : ℝ)⁻¹ * ∫ ω, (S_small n ω + S_rem n ω) ^ 2 ∂P
        ≤ (n : ℝ)⁻¹ * (2 * ∫ ω, S_small n ω ^ 2 ∂P + 2 * ∫ ω, S_rem n ω ^ 2 ∂P) := by gcongr
      _ = _ := by ring
  let W_big : ℕ → ℕ → Ω → ℝ := fun n j ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ B_big n j, V n i ω
  let S'_scaled : ℕ → Ω → ℝ := fun n ω ↦ (Real.sqrt (n : ℝ))⁻¹ * S_big n ω
  have hS'_meas : ∀ n : ℕ, Measurable (S'_scaled n) := fun n ↦ measurable_const.mul
    (Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun i _ ↦ hV_meas n i)
  have hT_aemeas : ∀ n : ℕ, AEMeasurable (T n) P := fun n ↦
    aemeasurable_scaled_est hA hB1 hY_meas hY_law hb_pos hx
      (fun n ↦ Real.sqrt (n : ℝ) * (b n) ^ (1 / 2 + κ))
      (fun n ↦ ∫ ω', realMellinDeconvEstimator K g (b n) Y n x ω' ∂P) n
  have h_step_a : Tendsto (fun n : ℕ ↦
      charFun (P.map (T n)) t - charFun (P.map (S'_scaled n)) t) atTop (𝓝 0) := by
    have hdom : Tendsto (fun n : ℕ ↦
        |t| * Real.sqrt ((n : ℝ)⁻¹ * ∫ ω, (S_small n ω + S_rem n ω) ^ 2 ∂P)) atTop (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.tendsto 0).comp hR_L2).const_mul |t|
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hblk_ev, hT_ae_sum] with n ⟨hn1, _, _, hb1, hk⟩ hTae
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hR_mem : MemLp (fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ * (S_small n ω + S_rem n ω)) 2 P :=
      ((memLp_finset_sum_apply (A_small n) fun i _ ↦ hV_memLp n hb1 i).add
        (memLp_finset_sum_apply (A_rem n) fun i _ ↦ hV_memLp n hb1 i)).const_mul _
    have hint_cf : ∀ {f : Ω → ℝ}, Measurable f →
        Integrable (fun ω ↦ Complex.exp ((t * f ω : ℝ) * I)) P := fun hm ↦
      Integrable.of_bound (by fun_prop) 1 (.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
    have hsum_meas :
        Measurable (fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, V n j ω) :=
      measurable_const.mul (Finset.measurable_sum (Finset.range n) fun j _ ↦ hV_meas n j)
    have hint_T : Integrable (fun ω ↦ Complex.exp ((t * T n ω : ℝ) * I)) P :=
      (hint_cf hsum_meas).congr (hTae.mono fun ω hω ↦ by dsimp only; rw [hω])
    rw [charFun_apply_real, integral_map (hT_aemeas n) (by fun_prop),
      charFun_apply_real, integral_map (hS'_meas n).aemeasurable (by fun_prop)]
    simp_rw [← Complex.ofReal_mul]
    rw [← integral_sub hint_T (hint_cf (hS'_meas n))]
    have hdiff_ae : (fun ω ↦ Complex.exp ((t * T n ω : ℝ) * I) -
          Complex.exp ((t * S'_scaled n ω : ℝ) * I)) =ᵐ[P]
        fun ω ↦ Complex.exp ((t * S'_scaled n ω : ℝ) * I) *
          (Complex.exp ((t * ((Real.sqrt (n : ℝ))⁻¹ * (S_small n ω + S_rem n ω)) : ℝ) * I) - 1) :=
      hTae.mono fun ω hω ↦ by
        dsimp only at hω ⊢
        have hT_sub : T n ω = S'_scaled n ω +
            (Real.sqrt (n : ℝ))⁻¹ * (S_small n ω + S_rem n ω) := by
          rw [hω]
          dsimp only [S'_scaled, S_big, S_small, S_rem, B_big, A_small, A_rem]
          rw [block_decomp_finset_sum (fun i ↦ V n i ω) hk]
          ring
        rw [hT_sub, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]; ring
    have hCS : ∫ ω, |((Real.sqrt (n : ℝ))⁻¹ * (S_small n ω + S_rem n ω)) * 1| ∂P ≤
        Real.sqrt (∫ ω, ((Real.sqrt (n : ℝ))⁻¹ * (S_small n ω + S_rem n ω)) ^ 2 ∂P) := by
      simpa using abs_integral_mul_le_sqrt_mul_sqrt hR_mem (memLp_const (1 : ℝ))
    have h_sq_pull : ∫ ω, ((Real.sqrt (n : ℝ))⁻¹ * (S_small n ω + S_rem n ω)) ^ 2 ∂P =
        (n : ℝ)⁻¹ * ∫ ω, (S_small n ω + S_rem n ω) ^ 2 ∂P := by
      simp_rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le, integral_const_mul]
    calc ‖∫ ω, (Complex.exp ((t * T n ω : ℝ) * I) -
              Complex.exp ((t * S'_scaled n ω : ℝ) * I)) ∂P‖
        = ‖∫ ω, Complex.exp ((t * S'_scaled n ω : ℝ) * I) *
            (Complex.exp ((t * ((Real.sqrt (n : ℝ))⁻¹ *
              (S_small n ω + S_rem n ω)) : ℝ) * I) - 1) ∂P‖ := by
            rw [integral_congr_ae hdiff_ae]
      _ ≤ ∫ ω, ‖Complex.exp ((t * S'_scaled n ω : ℝ) * I) *
            (Complex.exp ((t * ((Real.sqrt (n : ℝ))⁻¹ *
              (S_small n ω + S_rem n ω)) : ℝ) * I) - 1)‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, |t * ((Real.sqrt (n : ℝ))⁻¹ * (S_small n ω + S_rem n ω))| ∂P := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            ((hR_mem.const_mul t).integrable one_le_two).abs (.of_forall fun ω ↦ ?_)
          dsimp only
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_comm _ I]
          simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le
            (x := t * ((Real.sqrt (n : ℝ))⁻¹ * (S_small n ω + S_rem n ω)))
      _ = |t| * ∫ ω, |((Real.sqrt (n : ℝ))⁻¹ * (S_small n ω + S_rem n ω)) * 1| ∂P := by
          simp_rw [mul_one, abs_mul, integral_const_mul]
      _ ≤ |t| * Real.sqrt ((n : ℝ)⁻¹ * ∫ ω, (S_small n ω + S_rem n ω) ^ 2 ∂P) := by
          rw [← h_sq_pull]; exact mul_le_mul_of_nonneg_left hCS (abs_nonneg _)
  have h_step_b : Tendsto (fun n : ℕ ↦
      charFun (P.map (S'_scaled n)) t -
        ∏ j : Fin (k n), charFun (P.map (W_big n j)) t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [mul_assoc] using hmix_k.const_mul 16) (.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hblk_ev] with n ⟨_, hr1, _, _, _⟩
    let η : Fin (k n) → Ω → ℝ := fun j ω ↦ W_big n j.1 ω
    have hη_meas : ∀ j : Fin (k n),
        Measurable[⨆ (i : ℕ) (_ : j.1 * (r n + s n) ≤ i ∧ i < j.1 * (r n + s n) + r n),
          MeasurableSpace.comap (Y i) inferInstance] (η j) := fun j ↦ by
      let mB := ⨆ (i : ℕ) (_ : j.1 * (r n + s n) ≤ i ∧ i < j.1 * (r n + s n) + r n),
        MeasurableSpace.comap (Y i) inferInstance
      have hVi : ∀ i ∈ B_big n j.1, Measurable[mB] (V n i) := fun i hi ↦ by
        have hYi : Measurable[mB] (Y i) :=
          (comap_measurable (Y i)).mono (le_iSup_of_le i (le_iSup_of_le (Finset.mem_Ico.mp hi)
            le_rfl)) le_rfl
        have hg : Measurable (fun y : ℝ ↦
            x⁻¹ * (b n) ^ (1 / 2 + κ) * (deconvScore K g (b n) x y - μZ n)) :=
          measurable_const.mul ((measurable_deconvScore hA hB1 (hb_pos n) x).sub measurable_const)
        exact hg.comp (mα := mB) hYi
      exact Measurable.const_mul (m := mB)
        (Finset.measurable_sum (m := mB) (B_big n j.1) hVi) _
    have hLHS : charFun (P.map (S'_scaled n)) t =
        ∫ ω, (∏ j : Fin (k n), Complex.exp (I * (t : ℂ) * (η j ω : ℂ))) ∂P := by
      rw [charFun_apply_real, integral_map (hS'_meas n).aemeasurable (by fun_prop)]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      have hsum_eq : S'_scaled n ω = ∑ j : Fin (k n), η j ω := by
        dsimp only [S'_scaled, S_big, η, W_big]
        rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      dsimp only
      rw [hsum_eq, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, ← Complex.exp_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hRHS : (∏ j : Fin (k n), charFun (P.map (W_big n j)) t) =
        ∏ j : Fin (k n), ∫ ω, Complex.exp (I * (t : ℂ) * (η j ω : ℂ)) ∂P := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hWj : Measurable (W_big n (j : ℕ)) := measurable_const.mul
        (Finset.measurable_sum _ fun i _ ↦ hV_meas n i)
      rw [charFun_apply_real, integral_map hWj.aemeasurable (by fun_prop)]
      exact integral_congr_ae (.of_forall fun ω ↦ by
        change Complex.exp ((t : ℂ) * (W_big n (j : ℕ) ω : ℂ) * I) =
          Complex.exp (I * (t : ℂ) * (W_big n (j : ℕ) ω : ℂ))
        congr 1; ring)
    rw [hLHS, hRHS]
    exact (abs_integral_prod_exp_sub_prod_integral_exp_le hY_meas hr1 hη_meas t).trans_eq
      (mul_assoc _ _ _)
  let τ : ℕ → ℕ → ℝ := fun n j ↦ ∫ ω, W_big n j ω ^ 2 ∂P
  let V_blk : ℕ → ℝ := fun n ↦ ∑ j : Fin (k n), τ n j
  have hτ_le : ∀ᶠ n : ℕ in atTop,
      ∀ j : Fin (k n), τ n j ≤ (r n : ℝ) / (n : ℝ) * (M_V + 2 * η_cov n) := by
    filter_upwards [hblk_ev, hcov_V] with n ⟨hn1, _, _, hb1, _⟩ hcov j
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hL2 := integral_sq_finset_sum_le (hV_memLp n hb1) (hV_mean n hb1) (hV_var n hb1) hcov
      (B_big n j.1)
    rw [show ((B_big n j.1).card : ℝ) = (r n : ℝ) by simp [B_big, Nat.card_Ico]] at hL2
    dsimp only [τ, W_big]; simp_rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le, integral_const_mul]
    calc (n : ℝ)⁻¹ * ∫ ω, (∑ i ∈ B_big n j.1, V n i ω) ^ 2 ∂P
        ≤ (n : ℝ)⁻¹ * ((r n : ℝ) * (M_V + 2 * η_cov n)) := by gcongr
      _ = (r n : ℝ) / (n : ℝ) * (M_V + 2 * η_cov n) := by rw [div_eq_mul_inv]; ring
  have hV_blk_le : ∀ᶠ n : ℕ in atTop, V_blk n ≤ M_V + 2 * η_cov n := by
    filter_upwards [hblk_ev, hcov_V, hτ_le] with n ⟨hn1, _, _, _, hk⟩ hcov hτ
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hk_le : (k n : ℝ) * (r n : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left (k n) (Nat.le_add_right (r n) (s n))).trans hk
    have hMV_cov_nn : 0 ≤ M_V + 2 * η_cov n := by
      have := hcov 0 1; rw [Finset.Ico_self, Finset.sum_empty] at this; linarith
    calc V_blk n ≤ ∑ _j : Fin (k n), (r n : ℝ) / (n : ℝ) * (M_V + 2 * η_cov n) :=
          Finset.sum_le_sum fun j _ ↦ hτ j
      _ = (((k n : ℝ) * (r n : ℝ)) / (n : ℝ)) * (M_V + 2 * η_cov n) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 1 * (M_V + 2 * η_cov n) := by gcongr; exact (div_le_one hn_pos).mpr hk_le
      _ = _ := one_mul _
  have h_step_c : Tendsto (fun n : ℕ ↦
      (∏ j : Fin (k n), charFun (P.map (W_big n j)) t) -
        Complex.exp (-((t : ℂ) ^ 2 * (V_blk n : ℂ) / 2))) atTop (𝓝 0) := by
    let ε_tr : ℕ → ℝ := fun n ↦
      C_V * ((r n : ℝ) / Real.sqrt ((n : ℝ) * b n)) + ((n : ℝ) + 1)⁻¹
    have hC_nn : 0 ≤ C_V := by
      have hD₀_nn : 0 ≤ D₀ := (abs_nonneg _).trans
        (by simpa using abs_deconvScore_le hD₀ zero_lt_one le_rfl x 1)
      have hDL1_nn : 0 ≤ D_L1 := (integral_nonneg fun _ ↦ norm_nonneg _).trans
        (by simpa using hDL1 1 zero_lt_one le_rfl)
      dsimp only [C_V]; positivity
    have hε_tr_pos : ∀ n, 0 < ε_tr n := fun n ↦ by
      have : 0 ≤ C_V * ((r n : ℝ) / Real.sqrt ((n : ℝ) * b n)) := by positivity
      have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      dsimp only [ε_tr]; linarith
    have hε_tr_zero : Tendsto ε_tr atTop (𝓝 0) := by
      simpa [ε_tr] using (hr_sqrt.const_mul C_V).add
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop)
    have hMV_cov : Tendsto (fun n : ℕ ↦ M_V + 2 * η_cov n) atTop (𝓝 M_V) := by
      simpa using tendsto_const_nhds.add (hη_cov_zero.const_mul 2)
    have hdom : Tendsto (fun n : ℕ ↦
        (|t| ^ 3 * ε_tr n * (M_V + 2 * η_cov n) / 6) +
          (t ^ 4 * ((r n : ℝ) / (n : ℝ) * (M_V + 2 * η_cov n)) * (M_V + 2 * η_cov n) / 8))
        atTop (𝓝 0) := by
      simpa using (((hε_tr_zero.const_mul (|t| ^ 3)).mul hMV_cov).div_const 6).add
        (((((hr_n.mul hMV_cov).const_mul (t ^ 4)).mul hMV_cov).div_const 8))
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hblk_ev, hτ_le, hV_blk_le] with n ⟨hn1, _, _, hb1, _⟩ hτ hVblk
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hW_mem : ∀ j : Fin (k n), MemLp (W_big n j.1) 2 P := fun j ↦
      (memLp_finset_sum_apply (B_big n j.1) fun i _ ↦ hV_memLp n hb1 i).const_mul _
    have hW_mean : ∀ j : Fin (k n), ∫ ω, W_big n j.1 ω ∂P = 0 := fun j ↦ by
      dsimp only [W_big]
      rw [integral_const_mul,
        integral_finset_sum_apply_eq_zero _ (fun i _ ↦ hV_memLp n hb1 i)
          (fun i _ ↦ hV_mean n hb1 i), mul_zero]
    have h_exp_prod : Complex.exp (-((t : ℂ) ^ 2 * (V_blk n : ℂ) / 2)) =
        ∏ j : Fin (k n), Complex.exp (-((t : ℂ) ^ 2 * (τ n j : ℂ) / 2)) := by
      rw [← Complex.exp_sum]; congr 1; dsimp only [V_blk]; push_cast
      rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
    have htele : ‖(∏ j : Fin (k n), charFun (P.map (W_big n j)) t) -
          Complex.exp (-((t : ℂ) ^ 2 * (V_blk n : ℂ) / 2))‖ ≤
        ∑ j : Fin (k n),
          ‖charFun (P.map (W_big n j)) t - Complex.exp (-((t : ℂ) ^ 2 * (τ n j : ℂ) / 2))‖ := by
      rw [h_exp_prod]
      refine TauCeti.norm_prod_sub_prod_le_sum_norm_sub Finset.univ
        (fun j _ ↦ norm_charFun_le_one t) (fun j _ ↦ ?_)
      have hτ_nn : 0 ≤ τ n j := integral_nonneg fun _ ↦ sq_nonneg _
      have hcast : Complex.exp (-((t : ℂ) ^ 2 * (τ n j : ℂ) / 2)) =
          ((Real.exp (-(t ^ 2 * τ n j / 2)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      nlinarith [sq_nonneg t]
    have h_trunc_empty : ∀ j : Fin (k n), {ω | ε_tr n < |W_big n j.1 ω|} = ∅ := fun j ↦ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hbn_pos := hb_pos n
      have hsqrt_nb := (Real.sqrt_mul hn_pos.le (b n)).symm
      calc |W_big n j.1 ω|
          = (Real.sqrt (n : ℝ))⁻¹ * |∑ i ∈ B_big n j.1, V n i ω| := by
            dsimp only [W_big]; rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        _ ≤ (Real.sqrt (n : ℝ))⁻¹ * ((r n : ℝ) * (C_V / Real.sqrt (b n))) := by
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
              (inv_nonneg.mpr (Real.sqrt_nonneg _))
            exact (Finset.sum_le_sum fun _ _ ↦ hV_sup n hb1 _ ω).trans_eq (by
              simp [B_big, Nat.card_Ico, nsmul_eq_mul])
        _ = C_V * ((r n : ℝ) / Real.sqrt ((n : ℝ) * b n)) := by
            rw [← hsqrt_nb]; field_simp [(Real.sqrt_pos.mpr hn_pos).ne',
              (Real.sqrt_pos.mpr hbn_pos).ne']
        _ ≤ ε_tr n := by dsimp only [ε_tr]; linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]
    have hsum_terms : ∑ j : Fin (k n),
          ‖charFun (P.map (W_big n j)) t - Complex.exp (-((t : ℂ) ^ 2 * (τ n j : ℂ) / 2))‖ ≤
        |t| ^ 3 * ε_tr n * V_blk n / 6 +
          t ^ 4 * ((r n : ℝ) / (n : ℝ) * (M_V + 2 * η_cov n)) * V_blk n / 8 := by
      have hterm : ∀ j : Fin (k n),
          ‖charFun (P.map (W_big n j)) t - Complex.exp (-((t : ℂ) ^ 2 * (τ n j : ℂ) / 2))‖ ≤
          |t| ^ 3 * ε_tr n * τ n j / 6 +
            t ^ 4 * ((r n : ℝ) / (n : ℝ) * (M_V + 2 * η_cov n)) * τ n j / 8 := fun j ↦ by
        have hnf := norm_charFun_map_sub_exp_le (hW_mem j) (hW_mean j) t (hε_tr_pos n)
        rw [show (∫ ω, W_big n j.1 ω ^ 2 ∂P) = τ n j from rfl, h_trunc_empty j,
          setIntegral_empty, mul_zero, add_zero] at hnf
        have hτ_nn : 0 ≤ τ n j := integral_nonneg fun _ ↦ sq_nonneg _
        have hsq_le : τ n j ^ 2 ≤ ((r n : ℝ) / (n : ℝ) * (M_V + 2 * η_cov n)) * τ n j := by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hτ j) hτ_nn
        calc ‖charFun (P.map (W_big n j)) t - Complex.exp (-((t : ℂ) ^ 2 * (τ n j : ℂ) / 2))‖
            ≤ |t| ^ 3 * ε_tr n * τ n j / 6 + t ^ 4 * τ n j ^ 2 / 8 := by
              simpa [Complex.ofReal_pow, mul_comm] using hnf
          _ ≤ |t| ^ 3 * ε_tr n * τ n j / 6 +
                t ^ 4 * (((r n : ℝ) / (n : ℝ) * (M_V + 2 * η_cov n)) * τ n j) / 8 := by gcongr
          _ = _ := by ring
      calc ∑ j : Fin (k n),
            ‖charFun (P.map (W_big n j)) t - Complex.exp (-((t : ℂ) ^ 2 * (τ n j : ℂ) / 2))‖
          ≤ ∑ j : Fin (k n), (|t| ^ 3 * ε_tr n * τ n j / 6 +
              t ^ 4 * ((r n : ℝ) / (n : ℝ) * (M_V + 2 * η_cov n)) * τ n j / 8) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum,
              ← Finset.mul_sum]
    have hV_blk_nn : 0 ≤ V_blk n := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hMV_cov_nn : 0 ≤ M_V + 2 * η_cov n := hV_blk_nn.trans hVblk
    calc ‖(∏ j : Fin (k n), charFun (P.map (W_big n j)) t) -
            Complex.exp (-((t : ℂ) ^ 2 * (V_blk n : ℂ) / 2))‖
        ≤ |t| ^ 3 * ε_tr n * V_blk n / 6 +
            t ^ 4 * ((r n : ℝ) / (n : ℝ) * (M_V + 2 * η_cov n)) * V_blk n / 8 :=
          htele.trans hsum_terms
      _ ≤ _ := by gcongr
  have hV_diff : Tendsto (fun n : ℕ ↦ V_blk n - Var[T n; P]) atTop (𝓝 0) := by
    have h_Sbig_off : ∀ᶠ n : ℕ in atTop,
        |V_blk n - (n : ℝ)⁻¹ * ∫ ω, S_big n ω ^ 2 ∂P| ≤ 2 * η_cov n := by
      filter_upwards [hblk_ev, hcov_V] with n ⟨hn1, _, _, hb1, hk⟩ hcov
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      let Bf : Fin (k n) → Finset ℕ := fun j ↦ B_big n j.1
      have ⟨hB_sub, hB_ord⟩ := big_blocks_sub_ord hk
      have hoff := abs_sum_offdiag_block_cov_le (hV_memLp n hb1) (hV_mean n hb1) hcov hB_sub hB_ord
      have hrew_lhs : (n : ℝ)⁻¹ * ∫ ω, S_big n ω ^ 2 ∂P =
          (n : ℝ)⁻¹ * ∫ ω, (∑ j : Fin (k n), ∑ a ∈ Bf j, V n a ω) ^ 2 ∂P := by
        congr 1; refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        dsimp only [S_big, Bf]
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ ∑ i ∈ B_big n j, V n i ω) (k n)]
      have hrew_vblk : V_blk n =
          (n : ℝ)⁻¹ * ∑ j : Fin (k n), ∫ ω, (∑ a ∈ Bf j, V n a ω) ^ 2 ∂P := by
        dsimp only [V_blk, τ, W_big, Bf]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le, integral_const_mul]
      rw [hrew_lhs, hrew_vblk, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hn_pos), abs_sub_comm]
      calc (n : ℝ)⁻¹ * |∫ ω, (∑ j : Fin (k n), ∑ a ∈ Bf j, V n a ω) ^ 2 ∂P -
              ∑ j : Fin (k n), ∫ ω, (∑ a ∈ Bf j, V n a ω) ^ 2 ∂P|
          ≤ (n : ℝ)⁻¹ * (2 * (n : ℝ) * η_cov n) := by gcongr
        _ = 2 * η_cov n := by field_simp [hn_pos.ne']
    have h_Sbig_S : Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ * ∫ ω, S_big n ω ^ 2 ∂P - Var[T n; P]) atTop (𝓝 0) := by
      have hMV4 : Tendsto (fun n : ℕ ↦ M_V + 4 * η_cov n) atTop (𝓝 M_V) := by
        simpa using tendsto_const_nhds.add (hη_cov_zero.const_mul 4)
      have hdom : Tendsto (fun n : ℕ ↦
          2 * Real.sqrt (M_V + 4 * η_cov n) *
            Real.sqrt ((n : ℝ)⁻¹ * ∫ ω, (S_small n ω + S_rem n ω) ^ 2 ∂P) +
            ((n : ℝ)⁻¹ * ∫ ω, (S_small n ω + S_rem n ω) ^ 2 ∂P)) atTop (𝓝 0) := by
        have hsq1 : Tendsto (fun n ↦ 2 * Real.sqrt (M_V + 4 * η_cov n))
            atTop (𝓝 (2 * Real.sqrt M_V)) :=
          ((Real.continuous_sqrt.tendsto _).comp hMV4).const_mul 2
        have hsq2 : Tendsto (fun n : ℕ ↦
            Real.sqrt ((n : ℝ)⁻¹ * ∫ ω, (S_small n ω + S_rem n ω) ^ 2 ∂P)) atTop (𝓝 0) := by
          simpa only [Real.sqrt_zero, Function.comp_def] using
            (Real.continuous_sqrt.tendsto 0).comp hR_L2
        simpa only [mul_zero, add_zero] using (hsq1.mul hsq2).add hR_L2
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
        (.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [hblk_ev, hS_var_eq, hV_blk_le, h_Sbig_off] with n
          ⟨hn1, _, _, hb1, hk⟩ hvar hVblk hoff
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hSbig_mem : MemLp (S_big n) 2 P :=
        memLp_finset_sum_apply _ fun j _ ↦ memLp_finset_sum_apply _ fun i _ ↦ hV_memLp n hb1 i
      have hR_mem : MemLp (fun ω ↦ S_small n ω + S_rem n ω) 2 P :=
        (memLp_finset_sum_apply (A_small n) fun i _ ↦ hV_memLp n hb1 i).add
          (memLp_finset_sum_apply (A_rem n) fun i _ ↦ hV_memLp n hb1 i)
      have hSbig_bd : (n : ℝ)⁻¹ * ∫ ω, S_big n ω ^ 2 ∂P ≤ M_V + 4 * η_cov n := by
        linarith [(abs_le.mp hoff).1, hVblk]
      have hsum_sq_eq : (∫ ω, (∑ i ∈ Finset.range n, V n i ω) ^ 2 ∂P) =
          (∫ ω, S_big n ω ^ 2 ∂P) + 2 * ∫ ω, S_big n ω * (S_small n ω + S_rem n ω) ∂P +
            ∫ ω, (S_small n ω + S_rem n ω) ^ 2 ∂P := by
        have heq_fn : (fun ω ↦ (∑ i ∈ Finset.range n, V n i ω) ^ 2) = fun ω ↦
            S_big n ω ^ 2 + (2 * (S_big n ω * (S_small n ω + S_rem n ω)) +
              (S_small n ω + S_rem n ω) ^ 2) := funext fun ω ↦ by
          rw [block_decomp_finset_sum (fun i ↦ V n i ω) hk]
          dsimp only [S_big, S_small, S_rem, B_big, A_small, A_rem]; ring
        have h1 := hSbig_mem.integrable_sq
        have h2 : Integrable (fun ω ↦ 2 * (S_big n ω * (S_small n ω + S_rem n ω))) P :=
          (hSbig_mem.integrable_mul hR_mem).const_mul 2
        have h3 := hR_mem.integrable_sq
        have h23 : Integrable (fun ω ↦
            2 * (S_big n ω * (S_small n ω + S_rem n ω)) +
              (S_small n ω + S_rem n ω) ^ 2) P := h2.add h3
        rw [heq_fn, integral_add h1 h23, integral_add h2 h3, integral_const_mul]; ring
      have hCS_scaled : (n : ℝ)⁻¹ * ∫ ω, |S_big n ω * (S_small n ω + S_rem n ω)| ∂P ≤
          Real.sqrt (M_V + 4 * η_cov n) *
            Real.sqrt ((n : ℝ)⁻¹ * ∫ ω, (S_small n ω + S_rem n ω) ^ 2 ∂P) := by
        have hCS := abs_integral_mul_le_sqrt_mul_sqrt hSbig_mem hR_mem
        have hsq_pull : ∀ A : ℝ, (Real.sqrt (n : ℝ))⁻¹ * Real.sqrt A = Real.sqrt ((n : ℝ)⁻¹ * A) :=
          fun A ↦ by rw [← Real.sqrt_inv (n : ℝ), ← Real.sqrt_mul (inv_nonneg.mpr hn_pos.le)]
        calc (n : ℝ)⁻¹ * ∫ ω, |S_big n ω * (S_small n ω + S_rem n ω)| ∂P
            ≤ ((Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹) *
                (Real.sqrt (∫ ω, S_big n ω ^ 2 ∂P) *
                  Real.sqrt (∫ ω, (S_small n ω + S_rem n ω) ^ 2 ∂P)) := by
              rw [← mul_inv, Real.mul_self_sqrt hn_pos.le]
              exact mul_le_mul_of_nonneg_left hCS (inv_nonneg.mpr hn_pos.le)
          _ = Real.sqrt ((n : ℝ)⁻¹ * ∫ ω, S_big n ω ^ 2 ∂P) *
                Real.sqrt ((n : ℝ)⁻¹ * ∫ ω, (S_small n ω + S_rem n ω) ^ 2 ∂P) := by
              rw [← hsq_pull, ← hsq_pull]; ring
          _ ≤ Real.sqrt (M_V + 4 * η_cov n) *
                Real.sqrt ((n : ℝ)⁻¹ * ∫ ω, (S_small n ω + S_rem n ω) ^ 2 ∂P) := by gcongr
      rw [Real.norm_eq_abs, hvar, hsum_sq_eq]
      calc |(n : ℝ)⁻¹ * ∫ ω, S_big n ω ^ 2 ∂P - (n : ℝ)⁻¹ *
              (∫ ω, S_big n ω ^ 2 ∂P + 2 * ∫ ω, S_big n ω * (S_small n ω + S_rem n ω) ∂P +
                ∫ ω, (S_small n ω + S_rem n ω) ^ 2 ∂P)|
          = |(n : ℝ)⁻¹ * (-(2 * ∫ ω, S_big n ω * (S_small n ω + S_rem n ω) ∂P +
              ∫ ω, (S_small n ω + S_rem n ω) ^ 2 ∂P))| := by
            congr 1; ring
        _ = (n : ℝ)⁻¹ * |2 * ∫ ω, S_big n ω * (S_small n ω + S_rem n ω) ∂P +
              ∫ ω, (S_small n ω + S_rem n ω) ^ 2 ∂P| := by
            rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hn_pos)]
        _ ≤ (n : ℝ)⁻¹ * (2 * |∫ ω, S_big n ω * (S_small n ω + S_rem n ω) ∂P| +
              |∫ ω, (S_small n ω + S_rem n ω) ^ 2 ∂P|) := by
            gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos (by norm_num)])
        _ ≤ (n : ℝ)⁻¹ * (2 * ∫ ω, |S_big n ω * (S_small n ω + S_rem n ω)| ∂P +
              ∫ ω, (S_small n ω + S_rem n ω) ^ 2 ∂P) := by
            gcongr
            · exact abs_integral_le_integral_abs
            · rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
        _ = 2 * ((n : ℝ)⁻¹ * ∫ ω, |S_big n ω * (S_small n ω + S_rem n ω)| ∂P) +
              (n : ℝ)⁻¹ * ∫ ω, (S_small n ω + S_rem n ω) ^ 2 ∂P := by ring
        _ ≤ _ := by linarith
    have hoff_zero : Tendsto (fun n : ℕ ↦ V_blk n - (n : ℝ)⁻¹ * ∫ ω, S_big n ω ^ 2 ∂P)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hη_cov_zero.const_mul 2) (.of_forall fun _ ↦ norm_nonneg _) h_Sbig_off
    simpa using hoff_zero.add h_Sbig_S
  have h_step_d : Tendsto (fun n : ℕ ↦
      Complex.exp (-((t : ℂ) ^ 2 * (V_blk n : ℂ) / 2)) -
        Complex.exp (-((t : ℂ) ^ 2 * (Var[T n; P] : ℂ) / 2))) atTop (𝓝 0) := by
    have hdom : Tendsto (fun n : ℕ ↦ (t ^ 2 / 2) * |V_blk n - Var[T n; P]|) atTop (𝓝 0) := by
      simpa using (hV_diff.norm).const_mul (t ^ 2 / 2)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun n ↦ ?_)
    have hV_blk_nn : 0 ≤ V_blk n := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hVar_nn : 0 ≤ Var[T n; P] := variance_nonneg _ _
    rw [show -((t : ℂ) ^ 2 * (V_blk n : ℂ) / 2) = -(((t ^ 2 * V_blk n / 2 : ℝ) : ℂ)) by
        push_cast; ring,
      show -((t : ℂ) ^ 2 * (Var[T n; P] : ℂ) / 2) = -(((t ^ 2 * Var[T n; P] / 2 : ℝ) : ℂ)) by
        push_cast; ring]
    exact (norm_exp_neg_sub_exp_neg_le (by positivity) (by positivity)).trans_eq <| by
      rw [show t ^ 2 * V_blk n / 2 - t ^ 2 * Var[T n; P] / 2 =
          (t ^ 2 / 2) * (V_blk n - Var[T n; P]) by ring,
        abs_mul, abs_of_nonneg (by positivity)]
  simpa using ((h_step_a.add h_step_b).add h_step_c).add h_step_d

/-- Characteristic-function Gaussian approximation for the normalized centered Mellin deconvolution
estimator (Section 5.3, `eq:69`–`eq:612`): under the hypotheses of Theorem 4.1, for every
`t : ℝ`, $\mathbb{E}[\exp(i t T_n)] - \exp(-t^2 \mathrm{Var}(T_n) / 2) \to 0$. -/
theorem tendsto_charFun_sub_exp_variance_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K g fY : ℝ → ℝ} {fY2 : ℕ → ℕ → ℝ → ℝ → ℝ}
    {m : ℕ} {κ c C D M_1 M_2 δ C_α : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hKft_deriv_L2 : Integrable (fun p : ℝ ↦ |p| ^ (2 * κ) * ‖deriv (kernelFourier K) p‖ ^ 2)
      volume)
    (hκ_half : 1 / 2 < κ)
    {X U : ℕ → Ω → ℝ}
    (hX_meas : ∀ j : ℕ, Measurable (X j)) (hU_meas : ∀ j : ℕ, Measurable (U j))
    (hX_stat : IsStationaryProcess X P) (hU_stat : IsStationaryProcess U P)
    (hXU_indep : IndepFun (fun ω (j : ℕ) ↦ X j ω) (fun ω (j : ℕ) ↦ U j ω) P)
    (hB2 : AssumptionB2 (fun j ω ↦ X j ω * U j ω) P fY2 M_2)
    (hfY_meas : Measurable fY) (hfY_nonneg : ∀ y : ℝ, 0 ≤ fY y)
    (hfY_log_bdd : ∀ y : ℝ, 0 < y → y * fY y ≤ M_1)
    (hfY2_log_bdd : ∀ j k : ℕ, ∀ u v : ℝ, 0 < u → 0 < v → u * v * fY2 j k u v ≤ M_2)
    (hY0_law : P.map (fun ω ↦ X 0 ω * U 0 ω) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (fY y))
    (hδ : 0 < δ) (hCα : 0 < C_α)
    (hX_mix : ∀ k : ℕ, 1 ≤ k → natProcessAlphaMixing X P k ≤ C_α * (k : ℝ) ^ (-(2 + δ)))
    (hU_mix : ∀ k : ℕ, 1 ≤ k → natProcessAlphaMixing U P k ≤ C_α * (k : ℝ) ^ (-(2 + δ)))
    {b : ℕ → ℝ} (hb_pos : ∀ n : ℕ, 0 < b n) (hb_tendsto : Tendsto b atTop (𝓝 0))
    (hnb_inf : Tendsto (fun n : ℕ ↦ (n : ℝ) * (b n) ^ (1 + 2 * κ)) atTop atTop)
    {s : ℕ → ℕ} (hs_inf : Tendsto s atTop atTop)
    (hs_o : Tendsto (fun n : ℕ ↦ (s n : ℝ) / Real.sqrt ((n : ℝ) * b n)) atTop (𝓝 0))
    (hU_mix_s : Tendsto (fun n : ℕ ↦
      Real.sqrt ((n : ℝ) / b n) * natProcessAlphaMixing U P (s n)) atTop (𝓝 0))
    (hX_mix_s : Tendsto (fun n : ℕ ↦
      Real.sqrt ((n : ℝ) / b n) * natProcessAlphaMixing X P (s n)) atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) (t : ℝ) :
    let Y : ℕ → Ω → ℝ := fun j ω ↦ X j ω * U j ω
    let T : ℕ → Ω → ℝ := fun n ω ↦
      Real.sqrt (n : ℝ) * (b n) ^ (1 / 2 + κ) *
        (realMellinDeconvEstimator K g (b n) Y n x ω -
          ∫ ω', realMellinDeconvEstimator K g (b n) Y n x ω' ∂P)
    Tendsto (fun n : ℕ ↦
      charFun (P.map (T n)) t - Complex.exp (-((t : ℂ) ^ 2 * (Var[T n; P] : ℂ) / 2)))
      atTop (𝓝 0) :=
  (charFun_sub_exp_and_var_le hA hB1 hKft_deriv_L2 hκ_half hX_meas hU_meas hX_stat hU_stat
    hXU_indep hB2 hfY_meas hfY_nonneg hfY_log_bdd hfY2_log_bdd hY0_law hδ hCα hX_mix hU_mix
    hb_pos hb_tendsto hnb_inf hs_inf hs_o hU_mix_s hX_mix_s hx).2 t

private lemma variance_T_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K g fY : ℝ → ℝ} {m : ℕ} {κ c C D : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ j, Measurable (Y j))
    (hY_law : ∀ j, P.map (Y j) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (fY y))
    {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Var[fun ω ↦ Real.sqrt (n : ℝ) * (b n) ^ (1 / 2 + κ) *
        (realMellinDeconvEstimator K g (b n) Y n x ω -
          ∫ ω', realMellinDeconvEstimator K g (b n) Y n x ω' ∂P); P] =
      (n : ℝ) * (b n) ^ (1 + 2 * κ) *
        Var[realMellinDeconvEstimator K g (b n) Y n x; P] := by
  have hm1 := aemeasurable_scaled_est hA hB1 hY_meas hY_law hb_pos hx (fun _ ↦ 1) (fun _ ↦ 0) n
  have hm_est : AEMeasurable (fun ω ↦ realMellinDeconvEstimator K g (b n) Y n x ω) P := by
    simpa only [sub_zero, one_mul] using hm1
  have hpow : (Real.sqrt (n : ℝ) * (b n) ^ (1 / 2 + κ)) ^ 2 = (n : ℝ) * (b n) ^ (1 + 2 * κ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (hb_pos n).le]
    congr 2; push_cast; ring
  rw [variance_const_mul, variance_sub_const hm_est.aestronglyMeasurable, hpow]

/-- **Asymptotic normality of the centered Mellin deconvolution estimator** (Theorem 4.1,
`\label{th:asymptotic-normality-estimators}`, `eq:33`–`eq:34`):
under Assumptions A and B, mixing rates $\alpha_X(k), \alpha_U(k) \le C_\alpha k^{-(2+\delta)}$,
and bandwidth/gap conditions $b_n \to 0$, $n b_n^{1 + 2\kappa} \to \infty$, $s_n \to \infty$,
$s_n = o((n b_n)^{1/2})$, and $(n / b_n)^{1/2} \alpha_X(s_n), (n / b_n)^{1/2} \alpha_U(s_n) \to 0$,
at any continuity point $x > 0$ of $f_Y$, the normalized centered estimator $T_n$ has exact
characteristic-function $\limsup$/$\liminf$ envelopes matching $\mathcal{N}(0, \sigma_1^2(x))$ and
$\mathcal{N}(0, \sigma_2^2(x))$, converges in distribution to $\mathcal{N}(0, v)$ along every
subsequence whose normalized variance converges to $v$, and attains both limiting variances along
strictly monotone subsequences. -/
theorem asymptotic_normality_estimator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K g fY : ℝ → ℝ} {fY2 : ℕ → ℕ → ℝ → ℝ → ℝ}
    {m : ℕ} {κ c C D M_1 M_2 δ C_α : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hKft_deriv_L2 : Integrable (fun p : ℝ ↦ |p| ^ (2 * κ) * ‖deriv (kernelFourier K) p‖ ^ 2)
      volume)
    (hκ_half : 1 / 2 < κ)
    {X U : ℕ → Ω → ℝ}
    (hX_meas : ∀ j : ℕ, Measurable (X j)) (hU_meas : ∀ j : ℕ, Measurable (U j))
    (hX_stat : IsStationaryProcess X P) (hU_stat : IsStationaryProcess U P)
    (hXU_indep : IndepFun (fun ω (j : ℕ) ↦ X j ω) (fun ω (j : ℕ) ↦ U j ω) P)
    (hB2 : AssumptionB2 (fun j ω ↦ X j ω * U j ω) P fY2 M_2)
    (hfY_meas : Measurable fY) (hfY_nonneg : ∀ y : ℝ, 0 ≤ fY y)
    (hfY_int : (∫ y in Set.Ioi (0 : ℝ), fY y) = 1)
    (hfY_log_bdd : ∀ y : ℝ, 0 < y → y * fY y ≤ M_1)
    (hfY2_log_bdd : ∀ j k : ℕ, ∀ u v : ℝ, 0 < u → 0 < v → u * v * fY2 j k u v ≤ M_2)
    (hY0_law : P.map (fun ω ↦ X 0 ω * U 0 ω) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (fY y))
    (hδ : 0 < δ) (hCα : 0 < C_α)
    (hX_mix : ∀ k : ℕ, 1 ≤ k → natProcessAlphaMixing X P k ≤ C_α * (k : ℝ) ^ (-(2 + δ)))
    (hU_mix : ∀ k : ℕ, 1 ≤ k → natProcessAlphaMixing U P k ≤ C_α * (k : ℝ) ^ (-(2 + δ)))
    {b : ℕ → ℝ} (hb_pos : ∀ n : ℕ, 0 < b n) (hb_tendsto : Tendsto b atTop (𝓝 0))
    (hnb_inf : Tendsto (fun n : ℕ ↦ (n : ℝ) * (b n) ^ (1 + 2 * κ)) atTop atTop)
    {s : ℕ → ℕ} (hs_inf : Tendsto s atTop atTop)
    (hs_o : Tendsto (fun n : ℕ ↦ (s n : ℝ) / Real.sqrt ((n : ℝ) * b n)) atTop (𝓝 0))
    (hU_mix_s : Tendsto (fun n : ℕ ↦
      Real.sqrt ((n : ℝ) / b n) * natProcessAlphaMixing U P (s n)) atTop (𝓝 0))
    (hX_mix_s : Tendsto (fun n : ℕ ↦
      Real.sqrt ((n : ℝ) / b n) * natProcessAlphaMixing X P (s n)) atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) (hfY_cont : ContinuousAt fY x) :
    let Y : ℕ → Ω → ℝ := fun j ω ↦ X j ω * U j ω
    let I_spec : ℕ → ℝ := fun n ↦
      ∫ p : ℝ, ‖(b n : ℂ) ^ (κ : ℂ) * kernelFourier K p /
        starRingEnd ℂ (mellinOne g (p / b n))‖ ^ 2
    let σ₁_sq : ℝ := (fY x / (2 * Real.pi * x)) * liminf I_spec atTop
    let σ₂_sq : ℝ := (fY x / (2 * Real.pi * x)) * limsup I_spec atTop
    let T : ℕ → Ω → ℝ := fun n ω ↦
      Real.sqrt (n : ℝ) * (b n) ^ (1 / 2 + κ) *
        (realMellinDeconvEstimator K g (b n) Y n x ω -
          ∫ ω', realMellinDeconvEstimator K g (b n) Y n x ω' ∂P)
    0 ≤ σ₁_sq ∧ σ₁_sq ≤ σ₂_sq ∧
    (∀ t : ℝ,
      limsup (fun n ↦ (charFun (P.map (T n)) t).re) atTop = Real.exp (-t ^ 2 * σ₁_sq / 2) ∧
      liminf (fun n ↦ (charFun (P.map (T n)) t).re) atTop = Real.exp (-t ^ 2 * σ₂_sq / 2)) ∧
    (∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (v : ℝ), 0 ≤ v →
      Tendsto (fun k ↦ (φ k : ℝ) * (b (φ k)) ^ (1 + 2 * κ) *
        Var[realMellinDeconvEstimator K g (b (φ k)) Y (φ k) x; P]) atTop (𝓝 v) →
      TendstoInDistribution (fun k ↦ T (φ k)) atTop (id : ℝ → ℝ) (fun _ ↦ P)
        (gaussianReal 0 v.toNNReal)) ∧
    (∃ φ₁ φ₂ : ℕ → ℕ, StrictMono φ₁ ∧ StrictMono φ₂ ∧
      TendstoInDistribution (fun k ↦ T (φ₁ k)) atTop (id : ℝ → ℝ) (fun _ ↦ P)
        (gaussianReal 0 σ₁_sq.toNNReal) ∧
      TendstoInDistribution (fun k ↦ T (φ₂ k)) atTop (id : ℝ → ℝ) (fun _ ↦ P)
        (gaussianReal 0 σ₂_sq.toNNReal)) := by
  intro Y I_spec σ₁_sq σ₂_sq T
  have hY_meas : ∀ j : ℕ, Measurable (Y j) := fun j ↦ (hX_meas j).mul (hU_meas j)
  have hY_stat : IsStationaryProcess Y P :=
    isStationaryProcess_mul_of_indepFun hX_meas hU_meas hX_stat hU_stat hXU_indep
  have hY_law : ∀ j : ℕ, P.map (Y j) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (fY y) := fun j ↦ by
    rw [(hY_stat.identDistrib_coord j).map_eq]; exact hY0_law
  obtain ⟨hliminf_v, hlimsup_v, hσ_le, hσ1_lb, _, hC1_pos, hC1_le⟩ :=
    variance_liminf_limsup hA hB1 hKft_deriv_L2 hκ_half hX_meas hU_meas hX_stat hU_stat hXU_indep
      hB2 hfY_meas hfY_nonneg hfY_int hfY_log_bdd hfY2_log_bdd hY0_law hδ hCα hX_mix hU_mix
      hb_pos hb_tendsto hx hfY_cont
  have hσ1_nn : 0 ≤ σ₁_sq := by
    have h1 : 0 ≤ (fY x / (2 * Real.pi * x * (mellinUpperConst g κ) ^ 2)) *
        (∫ p : ℝ, |p| ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) :=
      mul_nonneg (div_nonneg (hfY_nonneg x) (by positivity))
        (integral_nonneg fun _ ↦ by positivity)
    exact h1.trans hσ1_lb
  have hσ2_nn : 0 ≤ σ₂_sq := hσ1_nn.trans hσ_le
  obtain ⟨⟨M_v, hvar_Icc⟩, hcf_diff⟩ := charFun_sub_exp_and_var_le hA hB1 hKft_deriv_L2 hκ_half
    hX_meas hU_meas hX_stat hU_stat hXU_indep hB2 hfY_meas hfY_nonneg hfY_log_bdd hfY2_log_bdd
    hY0_law hδ hCα hX_mix hU_mix hb_pos hb_tendsto hnb_inf hs_inf hs_o hU_mix_s hX_mix_s hx
  have hvar_eq : ∀ n, Var[T n; P] = (n : ℝ) * (b n) ^ (1 + 2 * κ) *
      Var[realMellinDeconvEstimator K g (b n) Y n x; P] :=
    variance_T_eq hA hB1 hY_meas hY_law hb_pos hx
  have hvar_liminf : liminf (fun n ↦ Var[T n; P]) atTop = σ₁_sq := by
    simp_rw [hvar_eq]; exact hliminf_v
  have hvar_limsup : limsup (fun n ↦ Var[T n; P]) atTop = σ₂_sq := by
    simp_rw [hvar_eq]; exact hlimsup_v
  have hT_aemeas : ∀ n, AEMeasurable (T n) P := fun n ↦
    aemeasurable_scaled_est hA hB1 hY_meas hY_law hb_pos hx
      (fun n ↦ Real.sqrt (n : ℝ) * (b n) ^ (1 / 2 + κ))
      (fun n ↦ ∫ ω', realMellinDeconvEstimator K g (b n) Y n x ω' ∂P) n
  have h_env : ∀ t : ℝ,
      limsup (fun n ↦ (charFun (P.map (T n)) t).re) atTop = Real.exp (-t ^ 2 * σ₁_sq / 2) ∧
      liminf (fun n ↦ (charFun (P.map (T n)) t).re) atTop = Real.exp (-t ^ 2 * σ₂_sq / 2) := by
    intro t
    let f_exp : ℕ → ℝ := fun n ↦ Real.exp (-t ^ 2 * Var[T n; P] / 2)
    let e_re : ℕ → ℝ := fun n ↦ (charFun (P.map (T n)) t).re - f_exp n
    have he_zero : Tendsto e_re atTop (𝓝 0) := by
      have hcast : ∀ n, e_re n =
          (charFun (P.map (T n)) t - Complex.exp (-((t : ℂ) ^ 2 * (Var[T n; P] : ℂ) / 2))).re :=
        fun n ↦ by
          have hexp_eq : Complex.exp (-((t : ℂ) ^ 2 * (Var[T n; P] : ℂ) / 2)) =
              ((f_exp n : ℝ) : ℂ) := by
            dsimp only [f_exp]; rw [Complex.ofReal_exp]; push_cast; congr 1; ring
          dsimp only [e_re]; rw [hexp_eq, Complex.sub_re, Complex.ofReal_re]
      have hre0 := (Complex.continuous_re.tendsto 0).comp (hcf_diff t)
      rw [Complex.zero_re] at hre0
      exact hre0.congr fun n ↦ (hcast n).symm
    have hf_Icc : ∀ᶠ n : ℕ in atTop, f_exp n ∈ Set.Icc (0 : ℝ) 1 :=
      .of_forall fun n ↦ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr <| by
        have := variance_nonneg (T n) P; nlinarith [sq_nonneg t]⟩
    have hsplit_eq : (fun n ↦ (charFun (P.map (T n)) t).re) = fun n ↦ f_exp n + e_re n :=
      funext fun n ↦ by dsimp only [e_re]; ring
    have hlim_eq := liminf_limsup_add_tendsto_zero hf_Icc he_zero
    let g_t : ℝ → ℝ := fun v ↦ Real.exp (-t ^ 2 * v / 2)
    have hg_anti : Antitone g_t := fun u v huv ↦ Real.exp_le_exp.mpr <| by
      nlinarith [sq_nonneg t]
    have hg_cont : Continuous g_t := by fun_prop
    have hb_le := isBoundedUnder_le_of_eventually_mem_Icc hvar_Icc
    have hb_ge := isBoundedUnder_ge_of_eventually_mem_Icc hvar_Icc
    have hc_le := isCoboundedUnder_le_of_eventually_mem_Icc hvar_Icc
    have hc_ge := isCoboundedUnder_ge_of_eventually_mem_Icc hvar_Icc
    have hsup : limsup (fun n ↦ g_t (Var[T n; P])) atTop =
        g_t (liminf (fun n ↦ Var[T n; P]) atTop) :=
      (hg_anti.map_limsInf_of_continuousAt (F := atTop.map (fun n ↦ Var[T n; P]))
        hg_cont.continuousAt hc_ge hb_ge).symm
    have hinf : liminf (fun n ↦ g_t (Var[T n; P])) atTop =
        g_t (limsup (fun n ↦ Var[T n; P]) atTop) :=
      (hg_anti.map_limsSup_of_continuousAt (F := atTop.map (fun n ↦ Var[T n; P]))
        hg_cont.continuousAt hb_le hc_le).symm
    rw [hsplit_eq, hlim_eq.2, hlim_eq.1]
    refine ⟨?_, ?_⟩
    · rw [show f_exp = fun n ↦ g_t (Var[T n; P]) from rfl, hsup, hvar_liminf]
    · rw [show f_exp = fun n ↦ g_t (Var[T n; P]) from rfl, hinf, hvar_limsup]
  have h_subseq_clt : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (v : ℝ), 0 ≤ v →
      Tendsto (fun k ↦ (φ k : ℝ) * (b (φ k)) ^ (1 + 2 * κ) *
        Var[realMellinDeconvEstimator K g (b (φ k)) Y (φ k) x; P]) atTop (𝓝 v) →
      TendstoInDistribution (fun k ↦ T (φ k)) atTop (id : ℝ → ℝ) (fun _ ↦ P)
        (gaussianReal 0 v.toNNReal) := by
    intro φ hφ v hv hV_lim
    refine TendstoInDistribution.of_tendsto_charFun (fun k ↦ hT_aemeas (φ k))
      aemeasurable_id fun t ↦ ?_
    have hV_T : Tendsto (fun k ↦ Var[T (φ k); P]) atTop (𝓝 v) := by
      simp_rw [hvar_eq]; exact hV_lim
    have hdiff_sub : Tendsto (fun k ↦ charFun (P.map (T (φ k))) t -
        Complex.exp (-((t : ℂ) ^ 2 * (Var[T (φ k); P] : ℂ) / 2))) atTop (𝓝 0) :=
      (hcf_diff t).comp hφ.tendsto_atTop
    have hexp_lim : Tendsto (fun k ↦ Complex.exp (-((t : ℂ) ^ 2 * (Var[T (φ k); P] : ℂ) / 2)))
        atTop (𝓝 (Complex.exp (-((t : ℂ) ^ 2 * (v : ℂ) / 2)))) :=
      Complex.continuous_exp.continuousAt.tendsto.comp
        ((tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
          hV_T)).div_const 2 |>.neg)
    have hcf_gau : charFun ((gaussianReal 0 v.toNNReal).map (id : ℝ → ℝ)) t =
        Complex.exp (-((t : ℂ) ^ 2 * (v : ℂ) / 2)) := by
      rw [Measure.map_id, charFun_gaussianReal, Real.coe_toNNReal v hv]; congr 1; simp; ring
    rw [hcf_gau]
    simpa only [sub_add_cancel, zero_add] using hdiff_sub.add hexp_lim
  obtain ⟨⟨φ₁, hφ₁, hφ₁_lim⟩, ⟨φ₂, hφ₂, hφ₂_lim⟩⟩ :=
    exists_strictMono_subseq_attaining_liminf_limsup hvar_Icc
  rw [hvar_liminf] at hφ₁_lim
  rw [hvar_limsup] at hφ₂_lim
  refine ⟨hσ1_nn, hσ_le, h_env, h_subseq_clt, φ₁, φ₂, hφ₁, hφ₂, ?_, ?_⟩
  · exact h_subseq_clt φ₁ hφ₁ σ₁_sq hσ1_nn (by simp_rw [← hvar_eq]; exact hφ₁_lim)
  · exact h_subseq_clt φ₂ hφ₂ σ₂_sq hσ2_nn (by simp_rw [← hvar_eq]; exact hφ₂_lim)

end AsymptoticNormalityEstimator

end Papers.arxiv_2403_13410
