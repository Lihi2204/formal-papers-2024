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

public import Papers.arxiv_2403_13410.KernelAsymptotics

import PaperLib.Analysis.MellinTransform.Convolution
import PaperLib.Order.Filter.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Asymptotic Variance Bounds for the Mellin Deconvolution Estimator

This module establishes the score moment/covariance bounds and the asymptotic $\liminf$ and
$\limsup$ variance theorem for the Mellin deconvolution density estimator $\widehat{f}_n(x)$
under stationary $\alpha$-mixing observations (Section 3, Theorem 3.2, `\label{th:variance}`,
`(3.1)`–`(3.2)`).

## Main declarations

- `Papers.«arxiv-2403.13410».deconvScore`: rescaled real deconvolution summand
  $b^{-1} \mathrm{Re} W_b((\ln x - \ln y)/b)$.
- `Papers.«arxiv-2403.13410».sum_nat_rpow_neg_le_tail`: harmonic tail bound
  $\sum_{k=N}^{M-1} k^{-(1+\beta)} \le \beta^{-1}(N-1)^{-\beta}$.
- `Papers.«arxiv-2403.13410».abs_integral_deconvScore_le`,
  `Papers.«arxiv-2403.13410».integral_rpow_abs_deconvScore_le`,
  `Papers.«arxiv-2403.13410».abs_cov_deconvScore_le_small`,
  `Papers.«arxiv-2403.13410».abs_cov_deconvScore_le_large`, and
  `Papers.«arxiv-2403.13410».sum_abs_cov_deconvScore_tendsto_zero`: moment and Davydov-type
  covariance tail bounds for `deconvScore`.
- `Papers.«arxiv-2403.13410».variance_liminf_limsup`: Theorem 3.2 (`\label{th:variance}`,
  `(3.1)`–`(3.2)`).

## Source correspondence

- `main.tex` (`arXiv:2403.13410`): Section 3 (Theorem 3.2,
  `\label{th:variance}`, `(3.1)`–`(3.2)`) and Section 5.1.

## Formalization notes

- Uses the sharpened $L^1$/$L^\nu$ kernel hypotheses ($\kappa > 1/2$, weighted derivative $L^2$
  integrability, and `AssumptionB1` derivative decay) together with bounded log-densities
  $y f_Y(y) \le M_1$ and $u v f_{Y_j, Y_k}(u, v) \le M_2$, and `AssumptionB2` restricted to
  distinct indices $j \ne k$; see `Papers/arxiv-2403.13410/README.md`.
-/

public section

namespace Papers.arxiv_2403_13410

open MeasureTheory Complex Filter ProbabilityTheory
open PaperLib PaperLib.ProbabilityTheory
open scoped Topology ENNReal

section VarianceHelpers

/-- Rescaled real deconvolution kernel summand
$y \mapsto b^{-1} \mathrm{Re} W_b((\ln x - \ln y)/b)$. -/
noncomputable def deconvScore (K g : ℝ → ℝ) (b x y : ℝ) : ℝ :=
  b⁻¹ * (deconvKernel K g b ((Real.log x - Real.log y) / b)).re

lemma deconvScore_def (K g : ℝ → ℝ) (b x y : ℝ) :
    deconvScore K g b x y = b⁻¹ * (deconvKernel K g b ((Real.log x - Real.log y) / b)).re := by
  rfl

@[simp]
lemma deconvScore_apply (K g : ℝ → ℝ) (b x y : ℝ) :
    deconvScore K g b x y = b⁻¹ * (deconvKernel K g b ((Real.log x - Real.log y) / b)).re := by
  rfl

/-- Integral-comparison tail bound: for $\beta > 0$ and $N \ge 2$,
$\sum_{k=N}^{M-1} k^{-(1 + \beta)} \le \beta^{-1} (N - 1)^{-\beta}$. -/
lemma sum_nat_rpow_neg_le_tail {β : ℝ} (hβ : 0 < β) {N M : ℕ} (hN : 2 ≤ N) :
    (∑ k ∈ Finset.Ico N M, (k : ℝ) ^ (-(1 + β))) ≤ β⁻¹ * ((N - 1 : ℝ) ^ (-β)) := by
  have hstep : ∀ k : ℕ, 2 ≤ k →
      (k : ℝ) ^ (-(1 + β)) ≤ β⁻¹ * (((k - 1 : ℝ) ^ (-β)) - ((k : ℝ) ^ (-β))) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      linarith
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ -β⁻¹ * t ^ (-β)) (f' := fun t : ℝ ↦ t ^ (-(1 + β)))
      (a := (k : ℝ) - 1) (b := (k : ℝ))
      (fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht
        have ht_pos : 0 < t := lt_of_lt_of_le hkm1_pos ht.1
        have hd : HasDerivAt (fun s : ℝ ↦ s ^ (-β)) (-β * t ^ (-β - 1)) t := by
          simpa using (hasDerivAt_id t).rpow_const (p := -β) (Or.inl ht_pos.ne')
        refine (hd.const_mul (-β⁻¹)).congr_deriv ?_
        have hexp : -β - 1 = -(1 + β) := by ring
        rw [hexp]; field_simp [hβ.ne'])
      (ContinuousOn.intervalIntegrable (ContinuousOn.rpow_const continuousOn_id
        (fun t ht ↦ by
          rw [Set.uIcc_of_le (by linarith)] at ht
          exact Or.inl (lt_of_lt_of_le hkm1_pos ht.1).ne')))
    have hmono : (∫ t in ((k : ℝ) - 1)..(k : ℝ), (k : ℝ) ^ (-(1 + β))) ≤
        ∫ t in ((k : ℝ) - 1)..(k : ℝ), t ^ (-(1 + β)) :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (ContinuousOn.intervalIntegrable (ContinuousOn.rpow_const continuousOn_id
          (fun t ht ↦ by
            rw [Set.uIcc_of_le (by linarith)] at ht
            exact Or.inl (lt_of_lt_of_le hkm1_pos ht.1).ne')))
        fun t ht ↦ Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hkm1_pos ht.1) ht.2 (by linarith)
    rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul, one_mul, hftc] at hmono
    linarith [show -β⁻¹ * (k : ℝ) ^ (-β) - -β⁻¹ * ((k : ℝ) - 1) ^ (-β) =
      β⁻¹ * (((k - 1 : ℝ) ^ (-β)) - ((k : ℝ) ^ (-β))) by ring]
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    linarith
  have h_ih : ∀ d : ℕ, (∑ k ∈ Finset.Ico N (N + d), (k : ℝ) ^ (-(1 + β))) ≤
      β⁻¹ * (((N - 1 : ℝ) ^ (-β)) - ((N + d - 1 : ℝ) ^ (-β))) := by
    intro d
    induction d with
    | zero => simp
    | succ d' ih' =>
      rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right N d')]
      have hs := hstep (N + d') (by omega)
      have hcast : ((N + d' : ℕ) : ℝ) - 1 = (N : ℝ) + (d' : ℝ) - 1 := by push_cast; ring
      have hcast2 : (N : ℝ) + ((d' + 1 : ℕ) : ℝ) - 1 = ((N + d' : ℕ) : ℝ) := by
        push_cast; ring
      rw [hcast] at hs
      rw [hcast2]
      linarith [ih']
  rcases le_or_gt M N with hMN | hNM
  · rw [Finset.Ico_eq_empty_of_le hMN, Finset.sum_empty]
    positivity
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNM.le
    have hNd_nn : 0 ≤ β⁻¹ * ((N + d - 1 : ℝ) ^ (-β)) := by
      have : (0 : ℝ) < (N : ℝ) + (d : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
      positivity
    linarith [h_ih d]

lemma measurable_deconvScore {K g : ℝ → ℝ} {m : ℕ} {κ c C D : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D) {b : ℝ} (hb : 0 < b) (x : ℝ) :
    Measurable (deconvScore K g b x) := by
  rw [show deconvScore K g b x =
      fun y : ℝ ↦ b⁻¹ * (deconvKernel K g b ((Real.log x - Real.log y) / b)).re from
    funext fun _ ↦ deconvScore_apply _ _ _ _ _]
  exact measurable_const.mul (Complex.measurable_re.comp
    ((continuous_deconvKernel hA hB1 hb).measurable.comp
      ((measurable_const.sub Real.measurable_log).div_const b)))

lemma abs_deconvScore_le {K g : ℝ → ℝ} {κ D₀ : ℝ}
    (hD₀ : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ u : ℝ, ‖deconvKernel K g b u‖ ≤ D₀ * b ^ (-κ))
    {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (x y : ℝ) :
    |deconvScore K g b x y| ≤ D₀ * b ^ (-1 - κ) := by
  rw [deconvScore_apply, abs_mul, abs_of_pos (inv_pos.mpr hb)]
  have hre_le : |(deconvKernel K g b ((Real.log x - Real.log y) / b)).re| ≤
      ‖deconvKernel K g b ((Real.log x - Real.log y) / b)‖ := Complex.abs_re_le_norm _
  calc b⁻¹ * |(deconvKernel K g b ((Real.log x - Real.log y) / b)).re|
      ≤ b⁻¹ * (D₀ * b ^ (-κ)) :=
        mul_le_mul_of_nonneg_left (hre_le.trans (hD₀ b hb hb1 _)) (by positivity)
    _ = D₀ * (b ^ (-1 : ℝ) * b ^ (-κ)) := by rw [← Real.rpow_neg_one]; ring
    _ = D₀ * b ^ (-1 - κ) := by rw [← Real.rpow_add hb]; congr 2

private lemma cov_Ioi_mul_density_eq {fY : ℝ → ℝ} {b x : ℝ} (hb : 0 < b) (F : ℝ → ℝ) :
    b⁻¹ * (∫ y in Set.Ioi (0 : ℝ), F ((Real.log x - Real.log y) / b) * fY y) =
      ∫ u : ℝ, F u * (Real.exp (Real.log x - b * u) * fY (Real.exp (Real.log x - b * u))) := by
  let h : ℝ → ℝ := fun z ↦ Real.exp z * fY (Real.exp z)
  let G : ℝ → ℝ := fun y ↦ F ((Real.log x - Real.log y) / b) * fY y
  have h_lhs : (∫ y in Set.Ioi (0 : ℝ), G y) =
      ∫ z : ℝ, Real.exp (-z) * G (Real.exp (-z)) := by
    calc (∫ y in Set.Ioi (0 : ℝ), G y)
        = ∫ y in Set.Ioi (0 : ℝ), y⁻¹ • (y * G y) :=
          setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
            rw [smul_eq_mul, inv_mul_cancel_left₀ (Set.mem_Ioi.mp hy).ne']
      _ = ∫ z : ℝ, Real.exp (-z) * G (Real.exp (-z)) :=
          integral_Ioi_inv_smul_eq_integral_exp_neg (fun y : ℝ ↦ y * G y)
  have h_neg : (∫ z : ℝ, Real.exp (-z) * G (Real.exp (-z))) =
      ∫ z : ℝ, F ((Real.log x - z) / b) * h z := by
    rw [← integral_neg_eq_self (fun z : ℝ ↦ Real.exp (-z) * G (Real.exp (-z))) volume]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [G, h]; rw [neg_neg, Real.log_exp]; ring
  have h_shift : (∫ z : ℝ, F ((Real.log x - z) / b) * h z) =
      ∫ v : ℝ, F (v / b) * h (Real.log x - v) := by
    conv_lhs =>
      arg 2; ext z
      rw [show h z = h (Real.log x - (Real.log x - z)) by ring_nf]
    exact integral_sub_left_eq_self (fun v : ℝ ↦ F (v / b) * h (Real.log x - v)) volume
      (Real.log x)
  have h_scale := Measure.integral_comp_mul_left (fun v : ℝ ↦ F (v / b) * h (Real.log x - v)) b
  rw [abs_inv, abs_of_pos hb, smul_eq_mul] at h_scale
  rw [h_lhs, h_neg, h_shift, ← h_scale]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  have hbu : (b * u) / b = u := mul_div_cancel_left₀ u hb.ne'
  dsimp only [h]; rw [hbu]

lemma abs_integral_deconvScore_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K g fY : ℝ → ℝ} {m : ℕ} {κ c C D M_1 D_L1 : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hKft_deriv_L2 : Integrable (fun p : ℝ ↦ |p| ^ (2 * κ) * ‖deriv (kernelFourier K) p‖ ^ 2)
      volume)
    (hκ_half : 1 / 2 < κ)
    (hDL1 : ∀ b : ℝ, 0 < b → b ≤ 1 → (∫ u : ℝ, ‖deconvKernel K g b u‖) ≤ D_L1 * b ^ (-κ))
    (hfY_meas : Measurable fY) (hfY_nonneg : ∀ y : ℝ, 0 ≤ fY y)
    (hfY_log_bdd : ∀ y : ℝ, 0 < y → y * fY y ≤ M_1)
    {Y0 : Ω → ℝ} (hY0_meas : Measurable Y0)
    (hY0_law : P.map Y0 =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (fY y))
    {b x : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    |∫ ω, deconvScore K g b x (Y0 ω) ∂P| ≤ M_1 * D_L1 * b ^ (-κ) := by
  let h : ℝ → ℝ := fun z ↦ Real.exp z * fY (Real.exp z)
  have hh_nn : ∀ z : ℝ, 0 ≤ h z := fun z ↦ mul_nonneg (Real.exp_nonneg z) (hfY_nonneg _)
  have hh_bdd : ∀ z : ℝ, h z ≤ M_1 := fun z ↦ hfY_log_bdd (Real.exp z) (Real.exp_pos z)
  have hM1_nn : 0 ≤ M_1 := (hh_nn 0).trans (hh_bdd 0)
  have hfY_dens : Measurable fun y : ℝ ↦ ENNReal.ofReal (fY y) := hfY_meas.ennreal_ofReal
  have h_meas := measurable_deconvScore hA hB1 hb x
  rw [← integral_map hY0_meas.aemeasurable h_meas.aestronglyMeasurable,
    hY0_law, integral_withDensity_eq_integral_toReal_smul hfY_dens
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have h_int_eq : (∫ y in Set.Ioi (0 : ℝ),
        (ENNReal.ofReal (fY y)).toReal • deconvScore K g b x y) =
      b⁻¹ * ∫ y in Set.Ioi (0 : ℝ),
        (deconvKernel K g b ((Real.log x - Real.log y) / b)).re * fY y := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [ENNReal.toReal_ofReal (hfY_nonneg y), smul_eq_mul, deconvScore_apply]
    ring
  rw [h_int_eq, cov_Ioi_mul_density_eq hb (fun u ↦ (deconvKernel K g b u).re)]
  have hW_int : Integrable (fun u : ℝ ↦ ‖deconvKernel K g b u‖) volume :=
    integrable_norm_deconvKernel hA hB1 hKft_deriv_L2 hκ_half hb hb1
  have hh_meas : Measurable h := Real.measurable_exp.mul (hfY_meas.comp Real.measurable_exp)
  have h_prod_int : Integrable (fun u : ℝ ↦
      (deconvKernel K g b u).re * h (Real.log x - b * u)) volume := by
    refine (hW_int.const_mul M_1).mono'
      ((Complex.continuous_re.comp (continuous_deconvKernel hA hB1 hb)).aestronglyMeasurable.mul
        (hh_meas.comp
          (measurable_const.sub (measurable_const.mul measurable_id))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_nn _), mul_comm]
    exact mul_le_mul (hh_bdd _) (Complex.abs_re_le_norm _) (abs_nonneg _) hM1_nn
  calc |∫ u : ℝ, (deconvKernel K g b u).re * h (Real.log x - b * u)|
      = ‖∫ u : ℝ, (deconvKernel K g b u).re * h (Real.log x - b * u)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ u : ℝ, ‖(deconvKernel K g b u).re * h (Real.log x - b * u)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, M_1 * ‖deconvKernel K g b u‖ :=
        integral_mono h_prod_int.norm (hW_int.const_mul M_1) fun u ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_nn _), mul_comm]
          exact mul_le_mul (hh_bdd _) (Complex.abs_re_le_norm _) (abs_nonneg _) hM1_nn
    _ = M_1 * ∫ u : ℝ, ‖deconvKernel K g b u‖ := integral_const_mul _ _
    _ ≤ M_1 * (D_L1 * b ^ (-κ)) := mul_le_mul_of_nonneg_left (hDL1 b hb hb1) hM1_nn
    _ = M_1 * D_L1 * b ^ (-κ) := by ring

lemma integrableOn_and_integral_abs_deconvScore_mul_inv {K g : ℝ → ℝ} {m : ℕ} {κ c C D D_L1 : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hKft_deriv_L2 : Integrable (fun p : ℝ ↦ |p| ^ (2 * κ) * ‖deriv (kernelFourier K) p‖ ^ 2)
      volume)
    (hκ_half : 1 / 2 < κ)
    (hDL1 : ∀ b : ℝ, 0 < b → b ≤ 1 → (∫ u : ℝ, ‖deconvKernel K g b u‖) ≤ D_L1 * b ^ (-κ))
    {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ |deconvScore K g b x y| * y⁻¹) (Set.Ioi (0 : ℝ)) volume ∧
    (∫ y in Set.Ioi (0 : ℝ), |deconvScore K g b x y| * y⁻¹) ≤ D_L1 * b ^ (-κ) := by
  have hW_int : Integrable (fun u : ℝ ↦ ‖deconvKernel K g b u‖) volume :=
    integrable_norm_deconvKernel hA hB1 hKft_deriv_L2 hκ_half hb hb1
  have hW_re_int : Integrable (fun u : ℝ ↦ |(deconvKernel K g b u).re|) volume :=
    hW_int.mono'
      ((Complex.continuous_re.comp
        (continuous_deconvKernel hA hB1 hb)).norm.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact Complex.abs_re_le_norm _)
  have h_exp_int : Integrable (fun u : ℝ ↦ |deconvScore K g b x (Real.exp (-u))|) volume := by
    have hcomp :=
      ((hW_re_int.comp_mul_left' (inv_ne_zero hb.ne')).comp_add_right (Real.log x)).const_mul b⁻¹
    refine hcomp.congr (Filter.Eventually.of_forall fun u ↦ ?_)
    simp only [deconvScore_apply, abs_mul, abs_of_pos (inv_pos.mpr hb), Real.log_exp]
    ring_nf
  have h_ioi_int :
      IntegrableOn (fun y : ℝ ↦ |deconvScore K g b x y| * y⁻¹) (Set.Ioi (0 : ℝ)) volume := by
    have h1 := (integrableOn_Ioi_inv_smul_iff_integrable_exp_neg
      (fun y : ℝ ↦ |deconvScore K g b x y|)).mpr h_exp_int
    exact h1.congr_fun (fun y _ ↦ by dsimp only; rw [smul_eq_mul, mul_comm]) measurableSet_Ioi
  have h_ioi_val : (∫ y in Set.Ioi (0 : ℝ), |deconvScore K g b x y| * y⁻¹) =
      ∫ u : ℝ, |(deconvKernel K g b u).re| := by
    have h1 : (∫ y in Set.Ioi (0 : ℝ), |deconvScore K g b x y| * y⁻¹) =
        ∫ z : ℝ, |deconvScore K g b x (Real.exp (-z))| := by
      have h_mul : (fun y : ℝ ↦ |deconvScore K g b x y| * y⁻¹) =
          fun y : ℝ ↦ y⁻¹ • |deconvScore K g b x y| := by
        ext y; rw [smul_eq_mul, mul_comm]
      rw [h_mul]
      exact integral_Ioi_inv_smul_eq_integral_exp_neg (fun y : ℝ ↦ |deconvScore K g b x y|)
    have h2 : (∫ z : ℝ, |deconvScore K g b x (Real.exp (-z))|) =
        ∫ z : ℝ, b⁻¹ * |(deconvKernel K g b ((Real.log x - z) / b)).re| := by
      rw [← integral_neg_eq_self (fun z : ℝ ↦ |deconvScore K g b x (Real.exp (-z))|) volume]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [deconvScore_apply, abs_mul, abs_of_pos (inv_pos.mpr hb), neg_neg, Real.log_exp]
    have h3 : (∫ z : ℝ, b⁻¹ * |(deconvKernel K g b ((Real.log x - z) / b)).re|) =
        ∫ v : ℝ, b⁻¹ * |(deconvKernel K g b (v / b)).re| :=
      integral_sub_left_eq_self (fun v : ℝ ↦ b⁻¹ * |(deconvKernel K g b (v / b)).re|) volume
        (Real.log x)
    have h4 := Measure.integral_comp_mul_left (fun v : ℝ ↦ |(deconvKernel K g b (v / b)).re|) b
    rw [abs_inv, abs_of_pos hb, smul_eq_mul] at h4
    rw [h1, h2, h3, integral_const_mul, ← h4]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [mul_div_cancel_left₀ u hb.ne']
  refine ⟨h_ioi_int, ?_⟩
  rw [h_ioi_val]
  calc (∫ u : ℝ, |(deconvKernel K g b u).re|)
      ≤ ∫ u : ℝ, ‖deconvKernel K g b u‖ :=
        integral_mono hW_re_int hW_int fun u ↦ Complex.abs_re_le_norm _
    _ ≤ D_L1 * b ^ (-κ) := hDL1 b hb hb1

lemma integral_rpow_abs_deconvScore_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K g fY : ℝ → ℝ} {m : ℕ} {κ c C D M_1 ν D_ν : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hKft_deriv_L2 : Integrable (fun p : ℝ ↦ |p| ^ (2 * κ) * ‖deriv (kernelFourier K) p‖ ^ 2)
      volume)
    (hκ_half : 1 / 2 < κ) (hν : 1 ≤ ν)
    (hDν : ∀ b : ℝ, 0 < b → b ≤ 1 → (∫ u : ℝ, ‖deconvKernel K g b u‖ ^ ν) ≤ D_ν * b ^ (-ν * κ))
    (hfY_meas : Measurable fY) (hfY_nonneg : ∀ y : ℝ, 0 ≤ fY y)
    (hfY_log_bdd : ∀ y : ℝ, 0 < y → y * fY y ≤ M_1)
    {Y0 : Ω → ℝ} (hY0_meas : Measurable Y0)
    (hY0_law : P.map Y0 =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (fY y))
    {b x : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    (∫ ω, |deconvScore K g b x (Y0 ω)| ^ ν ∂P) ≤ M_1 * D_ν * b ^ (1 - ν - ν * κ) := by
  let h : ℝ → ℝ := fun z ↦ Real.exp z * fY (Real.exp z)
  have hh_nn : ∀ z : ℝ, 0 ≤ h z := fun z ↦ mul_nonneg (Real.exp_nonneg z) (hfY_nonneg _)
  have hh_bdd : ∀ z : ℝ, h z ≤ M_1 := fun z ↦ hfY_log_bdd (Real.exp z) (Real.exp_pos z)
  have hM1_nn : 0 ≤ M_1 := (hh_nn 0).trans (hh_bdd 0)
  have hfY_dens : Measurable fun y : ℝ ↦ ENNReal.ofReal (fY y) := hfY_meas.ennreal_ofReal
  have hψ_meas := measurable_deconvScore hA hB1 hb x
  have hψ_nu_meas : Measurable (fun y : ℝ ↦ |deconvScore K g b x y| ^ ν) :=
    (continuous_abs.rpow_const (fun _ ↦ Or.inr (by linarith))).measurable.comp hψ_meas
  rw [← integral_map hY0_meas.aemeasurable hψ_nu_meas.aestronglyMeasurable,
    hY0_law, integral_withDensity_eq_integral_toReal_smul hfY_dens
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have h_int_eq : (∫ y in Set.Ioi (0 : ℝ),
        (ENNReal.ofReal (fY y)).toReal • |deconvScore K g b x y| ^ ν) =
      b ^ (1 - ν) * (b⁻¹ * ∫ y in Set.Ioi (0 : ℝ),
        |(deconvKernel K g b ((Real.log x - Real.log y) / b)).re| ^ ν * fY y) := by
    rw [← mul_assoc, show b ^ (1 - ν) * b⁻¹ = b ^ (-ν) by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hb]; congr 1; ring,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [ENNReal.toReal_ofReal (hfY_nonneg y), smul_eq_mul, deconvScore_apply,
      abs_mul, abs_of_pos (inv_pos.mpr hb),
      Real.mul_rpow (by positivity) (abs_nonneg _), Real.inv_rpow hb.le, ← Real.rpow_neg hb.le]
    ring
  rw [h_int_eq, cov_Ioi_mul_density_eq hb (fun u ↦ |(deconvKernel K g b u).re| ^ ν)]
  have hW_nu_int : Integrable (fun u : ℝ ↦ ‖deconvKernel K g b u‖ ^ ν) volume :=
    integrable_norm_rpow_deconvKernel hA hB1 hKft_deriv_L2 hκ_half hν hb hb1
  have hh_meas : Measurable h := Real.measurable_exp.mul (hfY_meas.comp Real.measurable_exp)
  have h_prod_int : Integrable (fun u : ℝ ↦
      |(deconvKernel K g b u).re| ^ ν * h (Real.log x - b * u)) volume := by
    refine (hW_nu_int.const_mul M_1).mono'
      (((continuous_abs.rpow_const (fun _ ↦ Or.inr (by linarith))).comp
        (Complex.continuous_re.comp (continuous_deconvKernel hA hB1 hb))).aestronglyMeasurable.mul
        (hh_meas.comp
          (measurable_const.sub (measurable_const.mul measurable_id))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hh_nn _)), mul_comm]
    exact mul_le_mul (hh_bdd _)
      (Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_re_le_norm _) (by linarith))
      (Real.rpow_nonneg (abs_nonneg _) _) hM1_nn
  have h_int_le : (∫ u : ℝ, |(deconvKernel K g b u).re| ^ ν * h (Real.log x - b * u)) ≤
      M_1 * (D_ν * b ^ (-ν * κ)) := by
    calc (∫ u : ℝ, |(deconvKernel K g b u).re| ^ ν * h (Real.log x - b * u))
        ≤ ∫ u : ℝ, M_1 * ‖deconvKernel K g b u‖ ^ ν :=
          integral_mono h_prod_int (hW_nu_int.const_mul M_1) fun u ↦ by
            rw [mul_comm]
            exact mul_le_mul (hh_bdd _)
              (Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_re_le_norm _) (by linarith))
              (Real.rpow_nonneg (abs_nonneg _) _) hM1_nn
      _ = M_1 * ∫ u : ℝ, ‖deconvKernel K g b u‖ ^ ν := integral_const_mul _ _
      _ ≤ M_1 * (D_ν * b ^ (-ν * κ)) := mul_le_mul_of_nonneg_left (hDν b hb hb1) hM1_nn
  calc b ^ (1 - ν) * (∫ u : ℝ, |(deconvKernel K g b u).re| ^ ν * h (Real.log x - b * u))
      ≤ b ^ (1 - ν) * (M_1 * (D_ν * b ^ (-ν * κ))) :=
        mul_le_mul_of_nonneg_left h_int_le (by positivity)
    _ = M_1 * D_ν * (b ^ (1 - ν) * b ^ (-ν * κ)) := by ring
    _ = M_1 * D_ν * b ^ (1 - ν - ν * κ) := by rw [← Real.rpow_add hb]; congr 2; ring

lemma abs_cov_deconvScore_le_small {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K g fY : ℝ → ℝ} {fY2 : ℕ → ℕ → ℝ → ℝ → ℝ}
    {m : ℕ} {κ c C D M_1 M_2 D₀ D_L1 : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hKft_deriv_L2 : Integrable (fun p : ℝ ↦ |p| ^ (2 * κ) * ‖deriv (kernelFourier K) p‖ ^ 2)
      volume)
    (hκ_half : 1 / 2 < κ)
    (hD₀ : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ u : ℝ, ‖deconvKernel K g b u‖ ≤ D₀ * b ^ (-κ))
    (hDL1 : ∀ b : ℝ, 0 < b → b ≤ 1 → (∫ u : ℝ, ‖deconvKernel K g b u‖) ≤ D_L1 * b ^ (-κ))
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ j : ℕ, Measurable (Y j))
    (hY_stat : IsStationaryProcess Y P)
    (hY_pos_ae : ∀ j : ℕ, ∀ᵐ ω ∂P, 0 < Y j ω)
    (hB2 : AssumptionB2 Y P fY2 M_2)
    (hfY_meas : Measurable fY) (hfY_nonneg : ∀ y : ℝ, 0 ≤ fY y)
    (hfY_log_bdd : ∀ y : ℝ, 0 < y → y * fY y ≤ M_1)
    (hfY2_log_bdd : ∀ j k : ℕ, ∀ u v : ℝ, 0 < u → 0 < v → u * v * fY2 j k u v ≤ M_2)
    (hY0_law : P.map (Y 0) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (fY y))
    {b x : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {j k : ℕ} (hjk : j ≠ k) :
    |cov[fun ω ↦ deconvScore K g b x (Y j ω), fun ω ↦ deconvScore K g b x (Y k ω); P]| ≤
      (M_2 + M_1 ^ 2) * D_L1 ^ 2 * b ^ (-2 * κ) := by
  let ψ := deconvScore K g b x
  let Z : ℕ → Ω → ℝ := fun i ω ↦ ψ (Y i ω)
  have hψ_meas := measurable_deconvScore hA hB1 hb x
  have hZ_meas : ∀ i : ℕ, Measurable (Z i) := fun i ↦ hψ_meas.comp (hY_meas i)
  have hZ_stat : IsStationaryProcess Z P := hY_stat.comp_measurable hψ_meas
  have hZ_memLp : ∀ i : ℕ, MemLp (Z i) 2 P := fun i ↦
    MemLp.of_bound (hZ_meas i).aestronglyMeasurable (D₀ * b ^ (-1 - κ))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_deconvScore_le hD₀ hb hb1 x (Y i ω))
  have hZ0_mean := abs_integral_deconvScore_le hA hB1 hKft_deriv_L2 hκ_half hDL1
    hfY_meas hfY_nonneg hfY_log_bdd (hY_meas 0) hY0_law (x := x) hb hb1
  obtain ⟨h_abs_Ioi_int, h_abs_Ioi⟩ :=
    integrableOn_and_integral_abs_deconvScore_mul_inv hA hB1 hKft_deriv_L2 hκ_half hDL1 hb hb1 x
  have hM2_nn : 0 ≤ M_2 := hB2.hM.le
  rw [covariance_eq_sub (hZ_memLp j) (hZ_memLp k)]
  have hmean_j : (∫ ω, Z j ω ∂P) = ∫ ω, Z 0 ω ∂P := hZ_stat.integral_eq j
  have hmean_k : (∫ ω, Z k ω ∂P) = ∫ ω, Z 0 ω ∂P := hZ_stat.integral_eq k
  have hmean_sq : |(∫ ω, Z j ω ∂P) * (∫ ω, Z k ω ∂P)| ≤
      (M_1 * D_L1) ^ 2 * b ^ (-2 * κ) := by
    rw [hmean_j, hmean_k, abs_mul, ← sq]
    calc |∫ ω, Z 0 ω ∂P| ^ 2 ≤ (M_1 * D_L1 * b ^ (-κ)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hZ0_mean 2
      _ = (M_1 * D_L1) ^ 2 * (b ^ (-κ) * b ^ (-κ)) := by ring
      _ = (M_1 * D_L1) ^ 2 * b ^ (-2 * κ) := by rw [← Real.rpow_add hb]; congr 2; ring
  have h_prod_bound : |∫ ω, Z j ω * Z k ω ∂P| ≤ M_2 * D_L1 ^ 2 * b ^ (-2 * κ) := by
    have hpair_meas : Measurable (fun ω ↦ (Y j ω, Y k ω)) :=
      (hY_meas j).prodMk (hY_meas k)
    have hfY2_dens : Measurable (fun z : ℝ × ℝ ↦ ENNReal.ofReal (fY2 j k z.1 z.2)) :=
      (hB2.hfY2_meas j k).ennreal_ofReal
    have hψ_prod_meas : Measurable (fun z : ℝ × ℝ ↦ ψ z.1 * ψ z.2) :=
      (hψ_meas.comp measurable_fst).mul (hψ_meas.comp measurable_snd)
    rw [show (∫ ω, Z j ω * Z k ω ∂P) =
          ∫ ω, (fun z : ℝ × ℝ ↦ ψ z.1 * ψ z.2) (Y j ω, Y k ω) ∂P from rfl,
      ← integral_map hpair_meas.aemeasurable hψ_prod_meas.aestronglyMeasurable,
      hB2.hfY2_law j k hjk, integral_withDensity_eq_integral_toReal_smul hfY2_dens
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have h_pos_ae_prod : ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume),
        (ENNReal.ofReal (fY2 j k z.1 z.2)).toReal • (ψ z.1 * ψ z.2) =
          Set.indicator ((Set.Ioi (0 : ℝ)) ×ˢ (Set.Ioi (0 : ℝ)))
            (fun w : ℝ × ℝ ↦ ψ w.1 * ψ w.2 * fY2 j k w.1 w.2) z := by
      have h1 : P {ω | ¬ (0 < Y j ω ∧ 0 < Y k ω)} = 0 :=
        ae_iff.mp ((hY_pos_ae j).and (hY_pos_ae k))
      have hm : MeasurableSet {z : ℝ × ℝ | ¬ (0 < z.1 ∧ 0 < z.2)} :=
        ((measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_lt measurable_const measurable_snd)).compl
      have hmap0 : (P.map (fun ω ↦ (Y j ω, Y k ω))) {z : ℝ × ℝ | ¬ (0 < z.1 ∧ 0 < z.2)} = 0 := by
        rw [Measure.map_apply hpair_meas hm]; exact h1
      rw [hB2.hfY2_law j k hjk, withDensity_apply _ hm,
        setLIntegral_eq_zero_iff hm hfY2_dens] at hmap0
      filter_upwards [hmap0] with z hz
      by_cases hmem : z ∈ (Set.Ioi (0 : ℝ)) ×ˢ (Set.Ioi (0 : ℝ))
      · rw [Set.indicator_of_mem hmem, ENNReal.toReal_ofReal (hB2.hfY2_nonneg j k z.1 z.2),
          smul_eq_mul, mul_comm]
      · rw [Set.indicator_of_notMem hmem]
        have hz0 := hz (by simpa [Set.mem_prod] using hmem)
        rw [hz0, ENNReal.toReal_zero, zero_smul]
    have h_prod_dom : Integrable (fun z : ℝ × ℝ ↦
        M_2 * (Set.indicator (Set.Ioi (0 : ℝ)) (fun u : ℝ ↦ |ψ u| * u⁻¹) z.1 *
          Set.indicator (Set.Ioi (0 : ℝ)) (fun v : ℝ ↦ |ψ v| * v⁻¹) z.2))
        (volume.prod volume) :=
      ((h_abs_Ioi_int.integrable_indicator measurableSet_Ioi).mul_prod
        (h_abs_Ioi_int.integrable_indicator measurableSet_Ioi)).const_mul M_2
    have h_prod_meas : AEStronglyMeasurable
        (fun z : ℝ × ℝ ↦ (ENNReal.ofReal (fY2 j k z.1 z.2)).toReal • (ψ z.1 * ψ z.2))
        (volume.prod volume) :=
      (hfY2_dens.ennreal_toReal.aestronglyMeasurable).smul
        ((hψ_meas.comp measurable_fst).mul (hψ_meas.comp measurable_snd)).aestronglyMeasurable
    have h_pt_prod : ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume),
        ‖(ENNReal.ofReal (fY2 j k z.1 z.2)).toReal • (ψ z.1 * ψ z.2)‖ ≤
          M_2 * (Set.indicator (Set.Ioi (0 : ℝ)) (fun u : ℝ ↦ |ψ u| * u⁻¹) z.1 *
            Set.indicator (Set.Ioi (0 : ℝ)) (fun v : ℝ ↦ |ψ v| * v⁻¹) z.2) := by
      filter_upwards [h_pos_ae_prod] with z hz
      rw [hz, Real.norm_eq_abs]
      by_cases hmem : z ∈ (Set.Ioi (0 : ℝ)) ×ˢ (Set.Ioi (0 : ℝ))
      · rcases Set.mem_prod.mp hmem with ⟨hz1, hz2⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hz1, Set.indicator_of_mem hz2,
          abs_mul, abs_mul, abs_of_nonneg (hB2.hfY2_nonneg j k z.1 z.2)]
        have h1 : z.1 * z.2 * fY2 j k z.1 z.2 ≤ M_2 := hfY2_log_bdd j k z.1 z.2 hz1 hz2
        have h2 : fY2 j k z.1 z.2 ≤ M_2 * z.1⁻¹ * z.2⁻¹ := by
          have hz1_pos : (0 : ℝ) < z.1 := hz1
          have hz2_pos : (0 : ℝ) < z.2 := hz2
          refine le_of_mul_le_mul_left ?_ (mul_pos hz1_pos hz2_pos)
          calc (z.1 * z.2) * fY2 j k z.1 z.2 ≤ M_2 := h1
            _ = (z.1 * z.2) * (M_2 * z.1⁻¹ * z.2⁻¹) := by
                field_simp [hz1_pos.ne', hz2_pos.ne']
        calc |ψ z.1| * |ψ z.2| * fY2 j k z.1 z.2
            ≤ |ψ z.1| * |ψ z.2| * (M_2 * z.1⁻¹ * z.2⁻¹) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = M_2 * (|ψ z.1| * z.1⁻¹ * (|ψ z.2| * z.2⁻¹)) := by ring
      · rw [Set.indicator_of_notMem hmem, abs_zero]
        exact mul_nonneg hM2_nn (mul_nonneg
          (Set.indicator_nonneg (s := Set.Ioi (0 : ℝ)) (f := fun u : ℝ ↦ |ψ u| * u⁻¹)
            (fun u hu ↦ mul_nonneg (abs_nonneg (ψ u)) (inv_nonneg.mpr (Set.mem_Ioi.mp hu).le))
            z.1)
          (Set.indicator_nonneg (s := Set.Ioi (0 : ℝ)) (f := fun v : ℝ ↦ |ψ v| * v⁻¹)
            (fun v hv ↦ mul_nonneg (abs_nonneg (ψ v)) (inv_nonneg.mpr (Set.mem_Ioi.mp hv).le))
            z.2))
    have h_prod_int : Integrable
        (fun z : ℝ × ℝ ↦ (ENNReal.ofReal (fY2 j k z.1 z.2)).toReal • (ψ z.1 * ψ z.2))
        (volume.prod volume) := h_prod_dom.mono' h_prod_meas h_pt_prod
    have h_abs_Ioi_nn : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), |ψ u| * u⁻¹ :=
      setIntegral_nonneg measurableSet_Ioi fun u hu ↦
        mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (Set.mem_Ioi.mp hu).le)
    calc |∫ z : ℝ × ℝ, (ENNReal.ofReal (fY2 j k z.1 z.2)).toReal • (ψ z.1 * ψ z.2)|
        = ‖∫ z : ℝ × ℝ, (ENNReal.ofReal (fY2 j k z.1 z.2)).toReal • (ψ z.1 * ψ z.2)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ z : ℝ × ℝ, ‖(ENNReal.ofReal (fY2 j k z.1 z.2)).toReal • (ψ z.1 * ψ z.2)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z : ℝ × ℝ, M_2 *
            (Set.indicator (Set.Ioi (0 : ℝ)) (fun u : ℝ ↦ |ψ u| * u⁻¹) z.1 *
              Set.indicator (Set.Ioi (0 : ℝ)) (fun v : ℝ ↦ |ψ v| * v⁻¹) z.2) :=
          integral_mono_ae h_prod_int.norm h_prod_dom h_pt_prod
      _ = M_2 * ((∫ u in Set.Ioi (0 : ℝ), |ψ u| * u⁻¹) *
            (∫ v in Set.Ioi (0 : ℝ), |ψ v| * v⁻¹)) := by
          rw [integral_const_mul,
            show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
            integral_prod_mul
              (fun u : ℝ ↦ Set.indicator (Set.Ioi (0 : ℝ)) (fun t ↦ |ψ t| * t⁻¹) u)
              (fun v : ℝ ↦ Set.indicator (Set.Ioi (0 : ℝ)) (fun t ↦ |ψ t| * t⁻¹) v),
            integral_indicator measurableSet_Ioi]
      _ ≤ M_2 * ((D_L1 * b ^ (-κ)) * (D_L1 * b ^ (-κ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h_abs_Ioi h_abs_Ioi h_abs_Ioi_nn (h_abs_Ioi_nn.trans h_abs_Ioi)) hM2_nn
      _ = M_2 * D_L1 ^ 2 * (b ^ (-κ) * b ^ (-κ)) := by ring
      _ = M_2 * D_L1 ^ 2 * b ^ (-2 * κ) := by rw [← Real.rpow_add hb]; congr 2; ring
  calc |∫ ω, Z j ω * Z k ω ∂P - (∫ ω, Z j ω ∂P) * (∫ ω, Z k ω ∂P)|
      ≤ |∫ ω, Z j ω * Z k ω ∂P| + |(∫ ω, Z j ω ∂P) * (∫ ω, Z k ω ∂P)| := abs_sub _ _
    _ ≤ M_2 * D_L1 ^ 2 * b ^ (-2 * κ) + (M_1 * D_L1) ^ 2 * b ^ (-2 * κ) :=
        add_le_add h_prod_bound hmean_sq
    _ = (M_2 + M_1 ^ 2) * D_L1 ^ 2 * b ^ (-2 * κ) := by ring

lemma abs_cov_deconvScore_le_large {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K g fY : ℝ → ℝ} {m : ℕ} {κ c C D M_1 δ C_α D₀ D_ν : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hKft_deriv_L2 : Integrable (fun p : ℝ ↦ |p| ^ (2 * κ) * ‖deriv (kernelFourier K) p‖ ^ 2)
      volume)
    (hκ_half : 1 / 2 < κ) (hδ : 0 < δ) (hCα : 0 < C_α)
    (hD₀ : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ u : ℝ, ‖deconvKernel K g b u‖ ≤ D₀ * b ^ (-κ))
    (hDν : ∀ b : ℝ, 0 < b → b ≤ 1 →
      (∫ u : ℝ, ‖deconvKernel K g b u‖ ^ (3 + 4 / δ)) ≤ D_ν * b ^ (-(3 + 4 / δ) * κ))
    {X U : ℕ → Ω → ℝ} (hX_meas : ∀ j : ℕ, Measurable (X j))
    (hU_meas : ∀ j : ℕ, Measurable (U j))
    (hX_stat : IsStationaryProcess X P) (hU_stat : IsStationaryProcess U P)
    (hXU_indep : IndepFun (fun ω (j : ℕ) ↦ X j ω) (fun ω (j : ℕ) ↦ U j ω) P)
    (hX_mix : ∀ k : ℕ, 1 ≤ k →
      ProbabilityTheory.natProcessAlphaMixing X P k ≤ C_α * (k : ℝ) ^ (-(2 + δ)))
    (hU_mix : ∀ k : ℕ, 1 ≤ k →
      ProbabilityTheory.natProcessAlphaMixing U P k ≤ C_α * (k : ℝ) ^ (-(2 + δ)))
    (hfY_meas : Measurable fY) (hfY_nonneg : ∀ y : ℝ, 0 ≤ fY y)
    (hfY_log_bdd : ∀ y : ℝ, 0 < y → y * fY y ≤ M_1)
    (hY0_law : P.map (fun ω ↦ X 0 ω * U 0 ω) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (fY y))
    {b x : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (j : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    let ν : ℝ := 3 + 4 / δ
    let β : ℝ := (2 + δ) * (1 - 2 / ν) - 1
    let C_dav : ℝ := 10 * (2 * C_α) ^ (1 - 2 / ν) * (M_1 * D_ν) ^ (2 / ν)
    b ^ (1 + 2 * κ) * |cov[fun ω ↦ deconvScore K g b x (X (j + d) ω * U (j + d) ω),
        fun ω ↦ deconvScore K g b x (X j ω * U j ω); P]| ≤
      C_dav * b ^ (-(1 - 2 / ν)) * (d : ℝ) ^ (-(1 + β)) := by
  intro ν β C_dav
  let Y : ℕ → Ω → ℝ := fun i ω ↦ X i ω * U i ω
  have hY_meas : ∀ i : ℕ, Measurable (Y i) := fun i ↦ (hX_meas i).mul (hU_meas i)
  have hY_stat : IsStationaryProcess Y P :=
    isStationaryProcess_mul_of_indepFun hX_meas hU_meas hX_stat hU_stat hXU_indep
  let ψ := deconvScore K g b x
  let Z : ℕ → Ω → ℝ := fun i ω ↦ ψ (Y i ω)
  have hψ_meas := measurable_deconvScore hA hB1 hb x
  have hZ_meas : ∀ i : ℕ, Measurable (Z i) := fun i ↦ hψ_meas.comp (hY_meas i)
  have hZ_stat : IsStationaryProcess Z P := hY_stat.comp_measurable hψ_meas
  have hZ_memLp : ∀ i : ℕ, MemLp (Z i) (ENNReal.ofReal ν) P := fun i ↦
    MemLp.of_bound (hZ_meas i).aestronglyMeasurable (D₀ * b ^ (-1 - κ))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_deconvScore_le hD₀ hb hb1 x (Y i ω))
  have hν_gt2 : 2 < ν := by
    dsimp only [ν]
    have h4 : 0 < 4 / δ := by positivity
    linarith
  have hν_pos : 0 < ν := by linarith
  have hM1_nn : 0 ≤ M_1 := (mul_nonneg zero_le_one (hfY_nonneg 1)).trans (hfY_log_bdd 1 zero_lt_one)
  have hDν_nn : 0 ≤ D_ν := by
    have h1 : 0 ≤ ∫ u : ℝ, ‖deconvKernel K g b u‖ ^ ν := integral_nonneg fun _ ↦ by positivity
    have h2 : 0 ≤ D_ν * b ^ (-ν * κ) := h1.trans (hDν b hb hb1)
    exact nonneg_of_mul_nonneg_left h2 (Real.rpow_pos_of_pos hb _)
  have hZ0_nu := integral_rpow_abs_deconvScore_le hA hB1 hKft_deriv_L2 hκ_half (by linarith : 1 ≤ ν)
    hDν hfY_meas hfY_nonneg hfY_log_bdd (hY_meas 0) hY0_law (x := x) hb hb1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_dav := ProbabilityTheory.abs_covariance_le_ten_mul_alphaMixing_rpow_self
    (mA := ProbabilityTheory.natPastSigma Z j)
    (mB := ProbabilityTheory.natFutureSigma Z (j + d))
    (ProbabilityTheory.natPastSigma_le hZ_meas j)
    (ProbabilityTheory.natFutureSigma_le hZ_meas (j + d))
    hν_gt2
    (ProbabilityTheory.measurable_natPastSigma_self Z j).stronglyMeasurable
    (ProbabilityTheory.measurable_natFutureSigma_self Z (j + d)).stronglyMeasurable
    (hZ_memLp j) (hZ_memLp (j + d))
  have h_eLpNorm_eq : ∀ i : ℕ, (eLpNorm (Z i) (ENNReal.ofReal ν) P).toReal =
      (∫ ω, |Z i ω| ^ ν ∂P) ^ (1 / ν) := fun i ↦ by
    have hp0 : ENNReal.ofReal ν ≠ 0 := (ENNReal.ofReal_pos.mpr hν_pos).ne'
    have hptop : ENNReal.ofReal ν ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (hZ_meas i).aestronglyMeasurable,
      ENNReal.toReal_ofReal hν_pos.le, ← ENNReal.toReal_rpow]
    congr 1
    have hint : Integrable (fun ω ↦ |Z i ω| ^ ν) P := by
      have h1 := (hZ_memLp i).integrable_norm_rpow hp0 hptop
      simp only [ENNReal.toReal_ofReal hν_pos.le, Real.norm_eq_abs] at h1
      exact h1
    have h1 := ofReal_integral_norm_eq_lintegral_eNorm hint
    simp_rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      Real.eNorm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at h1
    have h2 : (∫⁻ ω, ‖Z i ω‖ₑ ^ ν ∂P) = ENNReal.ofReal (∫ ω, |Z i ω| ^ ν ∂P) := by
      rw [h1]
      refine lintegral_congr fun ω ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hν_pos.le]
    rw [h2, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity)]
  rw [h_eLpNorm_eq j, h_eLpNorm_eq (j + d)] at h_dav
  have h_alpha_le : ProbabilityTheory.alphaMixing
      (ProbabilityTheory.natPastSigma Z j)
      (ProbabilityTheory.natFutureSigma Z (j + d)) P ≤ (2 * C_α) * (d : ℝ) ^ (-(2 + δ)) := by
    have h_sub1 : ProbabilityTheory.natPastSigma Z j ≤ ProbabilityTheory.natPastSigma Y j :=
      sSup_le fun m ⟨s, hs, hm⟩ ↦ hm ▸ (by
        dsimp only [Z]
        rw [show (fun ω ↦ ψ (Y s ω)) = ψ ∘ Y s from rfl, ← MeasurableSpace.comap_comp]
        exact (MeasurableSpace.comap_mono hψ_meas.comap_le).trans (le_sSup ⟨s, hs, rfl⟩))
    have h_sub2 : ProbabilityTheory.natFutureSigma Z (j + d) ≤
        ProbabilityTheory.natFutureSigma Y (j + d) :=
      sSup_le fun m ⟨s, hs, hm⟩ ↦ hm ▸ (by
        dsimp only [Z]
        rw [show (fun ω ↦ ψ (Y s ω)) = ψ ∘ Y s from rfl, ← MeasurableSpace.comap_comp]
        exact (MeasurableSpace.comap_mono hψ_meas.comap_le).trans (le_sSup ⟨s, hs, rfl⟩))
    calc ProbabilityTheory.alphaMixing (ProbabilityTheory.natPastSigma Z j)
            (ProbabilityTheory.natFutureSigma Z (j + d)) P
        ≤ ProbabilityTheory.alphaMixing (ProbabilityTheory.natPastSigma Y j)
            (ProbabilityTheory.natFutureSigma Y (j + d)) P :=
          ProbabilityTheory.alphaMixing_mono h_sub1 h_sub2
      _ ≤ ProbabilityTheory.natProcessAlphaMixing Y P d :=
          ProbabilityTheory.alphaMixing_natPastSigma_natFutureSigma_le Y P j d
      _ ≤ ProbabilityTheory.natProcessAlphaMixing X P d +
            ProbabilityTheory.natProcessAlphaMixing U P d :=
          natProcessAlphaMixing_mul_le hX_meas hU_meas hXU_indep d
      _ ≤ C_α * (d : ℝ) ^ (-(2 + δ)) + C_α * (d : ℝ) ^ (-(2 + δ)) :=
          add_le_add (hX_mix d hd) (hU_mix d hd)
      _ = (2 * C_α) * (d : ℝ) ^ (-(2 + δ)) := by ring
  have h_ident_j : (∫ ω, |Z j ω| ^ ν ∂P) = ∫ ω, |Z 0 ω| ^ ν ∂P := by
    simpa using ((hZ_stat.identDistrib_coord j).comp (measurable_norm.pow_const ν)).integral_eq
  have h_ident_jd : (∫ ω, |Z (j + d) ω| ^ ν ∂P) = ∫ ω, |Z 0 ω| ^ ν ∂P := by
    simpa using
      ((hZ_stat.identDistrib_coord (j + d)).comp (measurable_norm.pow_const ν)).integral_eq
  have h_nu_2 : ((∫ ω, |Z j ω| ^ ν ∂P) ^ (1 / ν)) * ((∫ ω, |Z (j + d) ω| ^ ν ∂P) ^ (1 / ν)) ≤
      (M_1 * D_ν) ^ (2 / ν) * b ^ ((1 - ν - ν * κ) * (2 / ν)) := by
    rw [h_ident_j, h_ident_jd, ← sq, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
      show (1 / ν) * ((2 : ℕ) : ℝ) = 2 / ν by norm_num; ring]
    calc (∫ ω, |Z 0 ω| ^ ν ∂P) ^ (2 / ν)
        ≤ (M_1 * D_ν * b ^ (1 - ν - ν * κ)) ^ (2 / ν) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hZ0_nu (by positivity)
      _ = (M_1 * D_ν) ^ (2 / ν) * (b ^ (1 - ν - ν * κ)) ^ (2 / ν) :=
          Real.mul_rpow (mul_nonneg hM1_nn hDν_nn) (by positivity)
      _ = (M_1 * D_ν) ^ (2 / ν) * b ^ ((1 - ν - ν * κ) * (2 / ν)) := by
          rw [← Real.rpow_mul hb.le]
  have h_alpha_rpow : (ProbabilityTheory.alphaMixing (ProbabilityTheory.natPastSigma Z j)
      (ProbabilityTheory.natFutureSigma Z (j + d)) P) ^ (1 - 2 / ν) ≤
      (2 * C_α) ^ (1 - 2 / ν) * (d : ℝ) ^ (-(1 + β)) := by
    have h12 : 0 ≤ 1 - 2 / ν := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
    calc (ProbabilityTheory.alphaMixing (ProbabilityTheory.natPastSigma Z j)
            (ProbabilityTheory.natFutureSigma Z (j + d)) P) ^ (1 - 2 / ν)
        ≤ ((2 * C_α) * (d : ℝ) ^ (-(2 + δ))) ^ (1 - 2 / ν) :=
          Real.rpow_le_rpow (ProbabilityTheory.alphaMixing_nonneg _ _ _) h_alpha_le h12
      _ = (2 * C_α) ^ (1 - 2 / ν) * ((d : ℝ) ^ (-(2 + δ))) ^ (1 - 2 / ν) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (2 * C_α) ^ (1 - 2 / ν) * (d : ℝ) ^ (-(1 + β)) := by
          rw [← Real.rpow_mul hd_pos.le]; congr 2; dsimp only [β]; ring
  have h_cov_prod : |cov[Z (j + d), Z j; P]| ≤
      C_dav * b ^ ((1 - ν - ν * κ) * (2 / ν)) * (d : ℝ) ^ (-(1 + β)) := by
    rw [ProbabilityTheory.covariance_comm] at h_dav
    calc |cov[Z (j + d), Z j; P]|
        ≤ 10 * (ProbabilityTheory.alphaMixing (ProbabilityTheory.natPastSigma Z j)
            (ProbabilityTheory.natFutureSigma Z (j + d)) P) ^ (1 - 2 / ν) *
          (∫ ω, |Z j ω| ^ ν ∂P) ^ (1 / ν) * (∫ ω, |Z (j + d) ω| ^ ν ∂P) ^ (1 / ν) := h_dav
      _ = 10 * (ProbabilityTheory.alphaMixing (ProbabilityTheory.natPastSigma Z j)
            (ProbabilityTheory.natFutureSigma Z (j + d)) P) ^ (1 - 2 / ν) *
          (((∫ ω, |Z j ω| ^ ν ∂P) ^ (1 / ν)) * ((∫ ω, |Z (j + d) ω| ^ ν ∂P) ^ (1 / ν))) := by ring
      _ ≤ 10 * ((2 * C_α) ^ (1 - 2 / ν) * (d : ℝ) ^ (-(1 + β))) *
            ((M_1 * D_ν) ^ (2 / ν) * b ^ ((1 - ν - ν * κ) * (2 / ν))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h_alpha_rpow (by norm_num)) h_nu_2
            (by positivity) (by positivity)
      _ = C_dav * b ^ ((1 - ν - ν * κ) * (2 / ν)) * (d : ℝ) ^ (-(1 + β)) := by
          dsimp only [C_dav]; ring
  calc b ^ (1 + 2 * κ) * |cov[Z (j + d), Z j; P]|
      ≤ b ^ (1 + 2 * κ) * (C_dav * b ^ ((1 - ν - ν * κ) * (2 / ν)) * (d : ℝ) ^ (-(1 + β))) :=
        mul_le_mul_of_nonneg_left h_cov_prod (by positivity)
    _ = C_dav * (b ^ (1 + 2 * κ) * b ^ ((1 - ν - ν * κ) * (2 / ν))) * (d : ℝ) ^ (-(1 + β)) := by
        ring
    _ = C_dav * b ^ (-(1 - 2 / ν)) * (d : ℝ) ^ (-(1 + β)) := by
        rw [← Real.rpow_add hb]; congr 2; congr 1
        have hν_ne : ν ≠ 0 := by linarith
        field_simp [hν_ne]; ring

lemma sum_abs_cov_deconvScore_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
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
    (hX_mix : ∀ k : ℕ, 1 ≤ k →
      ProbabilityTheory.natProcessAlphaMixing X P k ≤ C_α * (k : ℝ) ^ (-(2 + δ)))
    (hU_mix : ∀ k : ℕ, 1 ≤ k →
      ProbabilityTheory.natProcessAlphaMixing U P k ≤ C_α * (k : ℝ) ^ (-(2 + δ)))
    {b : ℕ → ℝ} (hb_pos : ∀ n : ℕ, 0 < b n) (hb_tendsto : Tendsto b atTop (𝓝 0)) (x : ℝ) :
    ∃ err : ℕ → ℝ,
      Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ (j N : ℕ),
        (∑ d ∈ Finset.Ico 1 N, (b n) ^ (1 + 2 * κ) *
          |cov[fun ω ↦ deconvScore K g (b n) x (X (j + d) ω * U (j + d) ω),
            fun ω ↦ deconvScore K g (b n) x (X j ω * U j ω); P]|) ≤ err n := by
  let Y : ℕ → Ω → ℝ := fun j ω ↦ X j ω * U j ω
  have hY_meas : ∀ j : ℕ, Measurable (Y j) := fun j ↦ (hX_meas j).mul (hU_meas j)
  have hY_stat : IsStationaryProcess Y P :=
    isStationaryProcess_mul_of_indepFun hX_meas hU_meas hX_stat hU_stat hXU_indep
  have hY_law : ∀ j : ℕ, P.map (Y j) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (fY y) := fun j ↦ by
    rw [(hY_stat.identDistrib_coord j).map_eq]; exact hY0_law
  have hY_pos_ae : ∀ j : ℕ, ∀ᵐ ω ∂P, 0 < Y j ω := by
    intro j
    have h0 : P {ω | Y j ω ≤ 0} = 0 := by
      change P (Y j ⁻¹' Set.Iic 0) = 0
      rw [← Measure.map_apply (hY_meas j) measurableSet_Iic, hY_law j,
        withDensity_apply _ measurableSet_Iic]
      have hres : (volume.restrict (Set.Ioi (0 : ℝ))) (Set.Iic 0) = 0 := by
        rw [Measure.restrict_apply measurableSet_Iic,
          show Set.Iic (0 : ℝ) ∩ Set.Ioi (0 : ℝ) = ∅ by ext y; simp, measure_empty]
      exact setLIntegral_measure_zero _ _ hres
    filter_upwards [compl_mem_ae_iff.mpr h0] with ω hω using not_le.mp hω
  obtain ⟨D₀, _, hD₀⟩ := norm_deconvKernel_le hA hB1
  obtain ⟨D_L1, _, hDL1⟩ := integral_norm_deconvKernel_le hA hB1 hKft_deriv_L2 hκ_half
  let ν : ℝ := 3 + 4 / δ
  have hν_ge1 : 1 ≤ ν := by
    dsimp only [ν]
    have h4 : 0 < 4 / δ := by positivity
    linarith
  have hν_gt2 : 2 < ν := by
    dsimp only [ν]
    have h4 : 0 < 4 / δ := by positivity
    linarith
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
  have hβ_ratio_lt1 : (1 - 2 / ν) / β < 1 := by
    rw [div_lt_one hβ_pos]
    dsimp only [β, ν]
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
  let C_dav : ℝ := 10 * (2 * C_α) ^ (1 - 2 / ν) * (M_1 * D_ν) ^ (2 / ν)
  have hM1_nn : 0 ≤ M_1 := (mul_nonneg zero_le_one (hfY_nonneg 1)).trans (hfY_log_bdd 1 zero_lt_one)
  have hCdav_nn : 0 ≤ C_dav := by
    dsimp only [C_dav]
    have : 0 ≤ M_1 * D_ν := mul_nonneg hM1_nn hDν_pos.le
    positivity
  let err : ℕ → ℝ := fun n ↦
    (M_2 + M_1 ^ 2) * D_L1 ^ 2 * (b n) ^ (1 - γ) +
      C_dav * β⁻¹ * (2 : ℝ) ^ β * (b n) ^ (γ * β - (1 - 2 / ν))
  have herr_tendsto : Tendsto err atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (b n) ^ (1 - γ)) atTop (𝓝 ((0 : ℝ) ^ (1 - γ))) :=
      hb_tendsto.rpow_const (Or.inr (by linarith))
    rw [Real.zero_rpow (by linarith)] at h1
    have h2 : Tendsto (fun n : ℕ ↦ (b n) ^ (γ * β - (1 - 2 / ν))) atTop
        (𝓝 ((0 : ℝ) ^ (γ * β - (1 - 2 / ν)))) :=
      hb_tendsto.rpow_const (Or.inr (by linarith))
    rw [Real.zero_rpow (by linarith)] at h2
    simpa [err] using (h1.const_mul _).add (h2.const_mul _)
  refine ⟨err, herr_tendsto, ?_⟩
  let c_seq : ℕ → ℕ := fun n ↦ Nat.floor ((b n) ^ (-γ))
  have hc_tendsto : Tendsto (fun n : ℕ ↦ (c_seq n : ℝ)) atTop atTop := by
    rw [tendsto_atTop]
    intro B
    let M_B : ℝ := max B 1
    have hMB_pos : 0 < M_B := by positivity
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hb_tendsto)
      ((M_B + 1) ^ (-γ⁻¹)) (by positivity)
    rw [eventually_atTop]
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hbn_pos := hb_pos n
    have hbn_lt := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos hbn_pos] at hbn_lt
    have hpow : M_B + 1 ≤ (b n) ^ (-γ) := by
      have h1 : (b n) ^ (-γ) ≥ ((M_B + 1) ^ (-γ⁻¹)) ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos hbn_pos hbn_lt.le (by linarith)
      rw [← Real.rpow_mul (by positivity), neg_mul_neg, inv_mul_cancel₀ hγ_pos.ne',
        Real.rpow_one] at h1
      exact h1
    have hfl : (b n) ^ (-γ) - 1 ≤ (c_seq n : ℝ) := (Nat.sub_one_lt_floor _).le
    linarith [le_max_left B 1]
  have hb_le1 := hb_tendsto.eventually (Iic_mem_nhds zero_lt_one)
  have hc_ge3 := hc_tendsto.eventually (eventually_ge_atTop (3 : ℝ))
  filter_upwards [hb_le1, hc_ge3] with n hb1 hc3 j N
  have hbn_pos := hb_pos n
  have hc_ge3_nat : 3 ≤ c_seq n := Nat.cast_le.mp (by exact_mod_cast hc3)
  let Z_n : ℕ → Ω → ℝ := fun i ω ↦ deconvScore K g (b n) x (Y i ω)
  have h_small : ∀ d ∈ Finset.Ico 1 (min N (c_seq n)),
      (b n) ^ (1 + 2 * κ) * |cov[Z_n (j + d), Z_n j; P]| ≤
        (b n) ^ (1 + 2 * κ) * ((M_2 + M_1 ^ 2) * D_L1 ^ 2 * (b n) ^ (-2 * κ)) := by
    intro d hd
    have hd_pos : 1 ≤ d := (Finset.mem_Ico.mp hd).1
    exact mul_le_mul_of_nonneg_left (abs_cov_deconvScore_le_small hA hB1 hKft_deriv_L2 hκ_half
      hD₀ hDL1 hY_meas hY_stat hY_pos_ae hB2 hfY_meas hfY_nonneg hfY_log_bdd hfY2_log_bdd
      hY0_law hbn_pos hb1 (by omega : j + d ≠ j)) (by positivity)
  rcases le_or_gt N 1 with hN1 | hN1
  · rw [Finset.Ico_eq_empty_of_le hN1, Finset.sum_empty]
    have h1 : 0 ≤ (M_2 + M_1 ^ 2) * D_L1 ^ 2 * (b n) ^ (1 - γ) := by
      have := hB2.hM; positivity
    have h2 : 0 ≤ C_dav * β⁻¹ * (2 : ℝ) ^ β * (b n) ^ (γ * β - (1 - 2 / ν)) := by positivity
    dsimp only [err]; linarith
  · let m_cut : ℕ := min N (c_seq n)
    have hm_ge1 : 1 ≤ m_cut := le_min hN1.le (by omega)
    have hsplit_sum :
        (∑ d ∈ Finset.Ico 1 N, (b n) ^ (1 + 2 * κ) * |cov[Z_n (j + d), Z_n j; P]|) =
        (∑ d ∈ Finset.Ico 1 m_cut, (b n) ^ (1 + 2 * κ) * |cov[Z_n (j + d), Z_n j; P]|) +
        (∑ d ∈ Finset.Ico m_cut N, (b n) ^ (1 + 2 * κ) * |cov[Z_n (j + d), Z_n j; P]|) := by
      have hm_le_N : m_cut ≤ N := Nat.min_le_left N (c_seq n)
      exact (Finset.sum_Ico_consecutive
        (fun d ↦ (b n) ^ (1 + 2 * κ) * |cov[Z_n (j + d), Z_n j; P]|) hm_ge1 hm_le_N).symm
    have hS1 : (∑ d ∈ Finset.Ico 1 m_cut,
          (b n) ^ (1 + 2 * κ) * |cov[Z_n (j + d), Z_n j; P]|) ≤
        (M_2 + M_1 ^ 2) * D_L1 ^ 2 * (b n) ^ (1 - γ) := by
      have hcard : (Finset.Ico 1 m_cut).card ≤ c_seq n := by
        rw [Nat.card_Ico]; exact (Nat.sub_le m_cut 1).trans (Nat.min_le_right N (c_seq n))
      calc (∑ d ∈ Finset.Ico 1 m_cut, (b n) ^ (1 + 2 * κ) * |cov[Z_n (j + d), Z_n j; P]|)
          ≤ ∑ _d ∈ Finset.Ico 1 m_cut,
              (b n) ^ (1 + 2 * κ) * ((M_2 + M_1 ^ 2) * D_L1 ^ 2 * (b n) ^ (-2 * κ)) :=
            Finset.sum_le_sum h_small
        _ = ((Finset.Ico 1 m_cut).card : ℝ) *
              ((M_2 + M_1 ^ 2) * D_L1 ^ 2 * b n) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hb_comb : (b n) ^ (1 + 2 * κ) * (b n) ^ (-2 * κ) = b n := by
              rw [← Real.rpow_add hbn_pos]; simp
            calc ((Finset.Ico 1 m_cut).card : ℝ) *
                  ((b n) ^ (1 + 2 * κ) *
                    ((M_2 + M_1 ^ 2) * D_L1 ^ 2 * (b n) ^ (-2 * κ)))
                = ((Finset.Ico 1 m_cut).card : ℝ) * ((M_2 + M_1 ^ 2) *
                    D_L1 ^ 2 * ((b n) ^ (1 + 2 * κ) * (b n) ^ (-2 * κ))) := by ring
              _ = _ := by rw [hb_comb]
        _ ≤ ((b n) ^ (-γ)) * ((M_2 + M_1 ^ 2) * D_L1 ^ 2 * b n) := by
            have hm_le : ((Finset.Ico 1 m_cut).card : ℝ) ≤ (b n) ^ (-γ) :=
              (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity))
            have hM2_nn : 0 ≤ M_2 := hB2.hM.le
            exact mul_le_mul_of_nonneg_right hm_le (by positivity)
        _ = (M_2 + M_1 ^ 2) * D_L1 ^ 2 * (b n) ^ (1 - γ) := by
            have hb_comb : (b n) ^ (-γ) * b n = (b n) ^ (1 - γ) := by
              conv_lhs => rhs; rw [← Real.rpow_one (b n)]
              rw [← Real.rpow_add hbn_pos]; congr 1; ring
            calc (b n) ^ (-γ) * ((M_2 + M_1 ^ 2) * D_L1 ^ 2 * b n)
                = (M_2 + M_1 ^ 2) * D_L1 ^ 2 * ((b n) ^ (-γ) * b n) := by ring
              _ = _ := by rw [hb_comb]
    have hS2 : (∑ d ∈ Finset.Ico m_cut N,
          (b n) ^ (1 + 2 * κ) * |cov[Z_n (j + d), Z_n j; P]|) ≤
        C_dav * β⁻¹ * (2 : ℝ) ^ β * (b n) ^ (γ * β - (1 - 2 / ν)) := by
      rcases le_or_gt N (c_seq n) with hnc | hcn
      · have hm_eq : m_cut = N := Nat.min_eq_left hnc
        rw [hm_eq, Finset.Ico_self, Finset.sum_empty]
        positivity
      · have hm_eq : m_cut = c_seq n := Nat.min_eq_right hcn.le
        rw [hm_eq]
        have h_term : ∀ d ∈ Finset.Ico (c_seq n) N,
            (b n) ^ (1 + 2 * κ) * |cov[Z_n (j + d), Z_n j; P]| ≤
              C_dav * (b n) ^ (-(1 - 2 / ν)) * (d : ℝ) ^ (-(1 + β)) := fun d hd ↦
          abs_cov_deconvScore_le_large hA hB1 hKft_deriv_L2 hκ_half hδ hCα hD₀ hDν
            hX_meas hU_meas hX_stat hU_stat hXU_indep hX_mix hU_mix
            hfY_meas hfY_nonneg hfY_log_bdd hY0_law hbn_pos hb1 j
            (by have := (Finset.mem_Ico.mp hd).1; omega)
        have htail := sum_nat_rpow_neg_le_tail hβ_pos (M := N) (by omega : 2 ≤ c_seq n)
        have hcm1_ge : (2 : ℝ)⁻¹ * (b n) ^ (-γ) ≤ (c_seq n : ℝ) - 1 := by
          have hfl : (b n) ^ (-γ) - 1 ≤ (c_seq n : ℝ) := (Nat.sub_one_lt_floor _).le
          by_cases h4 : 4 ≤ (b n) ^ (-γ)
          · linarith
          · push Not at h4; linarith [hc3]
        have hcm1_rpow : ((c_seq n : ℝ) - 1) ^ (-β) ≤ (2 : ℝ) ^ β * (b n) ^ (γ * β) := by
          calc ((c_seq n : ℝ) - 1) ^ (-β)
              ≤ ((2 : ℝ)⁻¹ * (b n) ^ (-γ)) ^ (-β) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hcm1_ge (by linarith)
            _ = ((2 : ℝ)⁻¹) ^ (-β) * ((b n) ^ (-γ)) ^ (-β) :=
                Real.mul_rpow (by positivity) (by positivity)
            _ = (2 : ℝ) ^ β * (b n) ^ (γ * β) := by
                rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg,
                  ← Real.rpow_mul hbn_pos.le, neg_mul_neg]
        calc (∑ d ∈ Finset.Ico (c_seq n) N,
              (b n) ^ (1 + 2 * κ) * |cov[Z_n (j + d), Z_n j; P]|)
            ≤ ∑ d ∈ Finset.Ico (c_seq n) N,
                C_dav * (b n) ^ (-(1 - 2 / ν)) * (d : ℝ) ^ (-(1 + β)) :=
              Finset.sum_le_sum h_term
          _ = C_dav * (b n) ^ (-(1 - 2 / ν)) *
                ∑ d ∈ Finset.Ico (c_seq n) N, (d : ℝ) ^ (-(1 + β)) := by
              rw [← Finset.mul_sum]
          _ ≤ C_dav * (b n) ^ (-(1 - 2 / ν)) * (β⁻¹ * ((c_seq n : ℝ) - 1) ^ (-β)) :=
              mul_le_mul_of_nonneg_left htail (by positivity)
          _ ≤ C_dav * (b n) ^ (-(1 - 2 / ν)) * (β⁻¹ * ((2 : ℝ) ^ β * (b n) ^ (γ * β))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hcm1_rpow (by positivity)) (by positivity)
          _ = C_dav * β⁻¹ * (2 : ℝ) ^ β * ((b n) ^ (-(1 - 2 / ν)) * (b n) ^ (γ * β)) := by ring
          _ = C_dav * β⁻¹ * (2 : ℝ) ^ β * (b n) ^ (γ * β - (1 - 2 / ν)) := by
              rw [← Real.rpow_add hbn_pos]; congr 2; ring
    rw [hsplit_sum]
    exact add_le_add hS1 hS2

end VarianceHelpers

section AsymptoticVariance

/-- Asymptotic $\liminf$ and $\limsup$ variance theorem (`\label{th:variance}`, `(3.1)`–`(3.2)`):
for stationary $\alpha$-mixing processes $X_t, U_t$ with $\alpha_X(k), \alpha_U(k) \le C_\alpha
k^{-(2 + \delta)}$, $n b_n^{1 + 2\kappa} \mathrm{Var}(\widehat{f}_n(x))$ has $\liminf$
and $\limsup$ given by $\sigma_1^2(x)$ and $\sigma_2^2(x)$ at continuity points $x > 0$ of $f_Y$. -/
theorem variance_liminf_limsup {Ω : Type*} [MeasurableSpace Ω]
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
    (hX_mix : ∀ k : ℕ, 1 ≤ k →
      ProbabilityTheory.natProcessAlphaMixing X P k ≤ C_α * (k : ℝ) ^ (-(2 + δ)))
    (hU_mix : ∀ k : ℕ, 1 ≤ k →
      ProbabilityTheory.natProcessAlphaMixing U P k ≤ C_α * (k : ℝ) ^ (-(2 + δ)))
    {b : ℕ → ℝ} (hb_pos : ∀ n : ℕ, 0 < b n) (hb_tendsto : Tendsto b atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) (hfY_cont : ContinuousAt fY x) :
    let Y : ℕ → Ω → ℝ := fun j ω ↦ X j ω * U j ω
    let I_spec : ℕ → ℝ := fun n ↦
      ∫ p : ℝ, ‖(b n : ℂ) ^ (κ : ℂ) * kernelFourier K p /
        starRingEnd ℂ (mellinOne g (p / b n))‖ ^ 2
    let C₁ : ℝ := mellinLowerConst g κ
    let C₂ : ℝ := mellinUpperConst g κ
    let σ₁_sq : ℝ := (fY x / (2 * Real.pi * x)) * liminf I_spec atTop
    let σ₂_sq : ℝ := (fY x / (2 * Real.pi * x)) * limsup I_spec atTop
    (liminf (fun n : ℕ ↦ (n : ℝ) * (b n) ^ (1 + 2 * κ) *
        Var[realMellinDeconvEstimator K g (b n) Y n x; P]) atTop = σ₁_sq) ∧
    (limsup (fun n : ℕ ↦ (n : ℝ) * (b n) ^ (1 + 2 * κ) *
        Var[realMellinDeconvEstimator K g (b n) Y n x; P]) atTop = σ₂_sq) ∧
    (σ₁_sq ≤ σ₂_sq) ∧
    ((fY x / (2 * Real.pi * x * C₂ ^ 2)) *
        (∫ p : ℝ, |p| ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) ≤ σ₁_sq) ∧
    (σ₂_sq ≤ (fY x / (2 * Real.pi * x * C₁ ^ 2)) *
        (∫ p : ℝ, |p| ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2)) ∧
    (0 < C₁ ∧ C₁ ≤ C₂) := by
  intro Y I_spec C₁ C₂ σ₁_sq σ₂_sq
  have hY_meas : ∀ j : ℕ, Measurable (Y j) := fun j ↦ (hX_meas j).mul (hU_meas j)
  have hY_stat : IsStationaryProcess Y P :=
    isStationaryProcess_mul_of_indepFun hX_meas hU_meas hX_stat hU_stat hXU_indep
  have hY_law : ∀ j : ℕ, P.map (Y j) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (fY y) := fun j ↦ by
    rw [(hY_stat.identDistrib_coord j).map_eq]; exact hY0_law
  have hY_pos_ae : ∀ j : ℕ, ∀ᵐ ω ∂P, 0 < Y j ω := by
    intro j
    have h0 : P {ω | Y j ω ≤ 0} = 0 := by
      change P (Y j ⁻¹' Set.Iic 0) = 0
      rw [← Measure.map_apply (hY_meas j) measurableSet_Iic, hY_law j,
        withDensity_apply _ measurableSet_Iic]
      have hres : (volume.restrict (Set.Ioi (0 : ℝ))) (Set.Iic 0) = 0 := by
        rw [Measure.restrict_apply measurableSet_Iic,
          show Set.Iic (0 : ℝ) ∩ Set.Ioi (0 : ℝ) = ∅ by ext y; simp, measure_empty]
      exact setLIntegral_measure_zero _ _ hres
    filter_upwards [compl_mem_ae_iff.mpr h0] with ω hω using not_le.mp hω
  obtain ⟨D₀, _, hD₀⟩ := norm_deconvKernel_le hA hB1
  obtain ⟨D_L1, _, hDL1⟩ := integral_norm_deconvKernel_le hA hB1 hKft_deriv_L2 hκ_half
  obtain ⟨hC₁_pos, hC₁_le_C₂⟩ := mellinLowerConst_pos_and_le_mellinUpperConst hB1
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le hC₁_pos hC₁_le_C₂
  have hpi_norm : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    norm_cast; exact abs_of_pos (by positivity)
  let Z : ℕ → ℕ → Ω → ℝ := fun n j ω ↦ deconvScore K g (b n) x (Y j ω)
  have hZ_meas : ∀ n j : ℕ, Measurable (Z n j) := fun n j ↦
    (measurable_deconvScore hA hB1 (hb_pos n) x).comp (hY_meas j)
  have hZ_stat : ∀ n : ℕ, IsStationaryProcess (Z n) P := fun n ↦
    hY_stat.comp_measurable (measurable_deconvScore hA hB1 (hb_pos n) x)
  have hZ_memLp : ∀ n : ℕ, b n ≤ 1 → ∀ p : ℝ≥0∞, ∀ j : ℕ, MemLp (Z n j) p P := fun n hb1 p j ↦
    MemLp.of_bound (hZ_meas n j).aestronglyMeasurable (D₀ * (b n) ^ (-1 - κ))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_deconvScore_le hD₀ (hb_pos n) hb1 x (Y j ω))
  have hZ0_mean_bound : ∀ n : ℕ, b n ≤ 1 → |∫ ω, Z n 0 ω ∂P| ≤ M_1 * D_L1 * (b n) ^ (-κ) :=
    fun n hb1 ↦ abs_integral_deconvScore_le hA hB1 hKft_deriv_L2 hκ_half hDL1
      hfY_meas hfY_nonneg hfY_log_bdd (hY_meas 0) (hY_law 0) (x := x) (hb_pos n) hb1
  obtain ⟨err_cov, herr_cov_tendsto, herr_cov_ev⟩ :=
    sum_abs_cov_deconvScore_tendsto_zero hA hB1 hKft_deriv_L2 hκ_half hX_meas hU_meas
      hX_stat hU_stat hXU_indep hB2 hfY_meas hfY_nonneg hfY_log_bdd hfY2_log_bdd hY0_law
      hδ hCα hX_mix hU_mix hb_pos hb_tendsto x
  let cov_term : ℕ → ℝ := fun n ↦
    2 * x⁻¹ ^ 2 * ∑ k ∈ Finset.range n,
      (((n - (k + 1) : ℕ) : ℝ) / (n : ℝ)) * ((b n) ^ (1 + 2 * κ) * cov[Z n (k + 1), Z n 0; P])
  have hcov_tendsto : Tendsto cov_term atTop (𝓝 0) := by
    have h_ev_bound : ∀ᶠ n : ℕ in atTop, |cov_term n| ≤ 2 * x⁻¹ ^ 2 * err_cov n := by
      filter_upwards [herr_cov_ev] with n hn
      have hbn_pos := hb_pos n
      dsimp only [cov_term]
      rw [abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h_abs : |∑ k ∈ Finset.range n, (((n - (k + 1) : ℕ) : ℝ) / (n : ℝ)) *
            ((b n) ^ (1 + 2 * κ) * cov[Z n (k + 1), Z n 0; P])| ≤
          ∑ d ∈ Finset.Ico 1 (n + 1),
            (b n) ^ (1 + 2 * κ) * |cov[Z n (0 + d), Z n 0; P]| := by
        calc _ ≤ ∑ k ∈ Finset.range n,
                |(((n - (k + 1) : ℕ) : ℝ) / (n : ℝ)) *
                  ((b n) ^ (1 + 2 * κ) * cov[Z n (k + 1), Z n 0; P])| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range n, (b n) ^ (1 + 2 * κ) * |cov[Z n (k + 1), Z n 0; P]| := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
              have hratio : (((n - (k + 1) : ℕ) : ℝ) / (n : ℝ)) ≤ 1 := by
                rcases Nat.eq_zero_or_pos n with rfl | hn_pos
                · simp
                · rw [div_le_one (Nat.cast_pos.mpr hn_pos)]
                  exact Nat.cast_le.mpr (Nat.sub_le _ _)
              exact mul_le_of_le_one_left (by positivity) hratio
          _ = ∑ d ∈ Finset.Ico 1 (n + 1),
                (b n) ^ (1 + 2 * κ) * |cov[Z n (0 + d), Z n 0; P]| := by
              rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [zero_add, add_comm 1 k]
      exact h_abs.trans (hn 0 (n + 1))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa using herr_cov_tendsto.const_mul (2 * x⁻¹ ^ 2))
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [h_ev_bound] with n hn
    simpa [Real.norm_eq_abs] using hn
  let φ : ℕ → ℝ → ℝ := fun n u ↦
    ‖∫ p : ℝ, Complex.exp (-I * (p : ℂ) * (u : ℂ)) *
      ((b n : ℂ) ^ (κ : ℂ) * kernelFourier K p / mellinOne g (p / b n))‖ ^ 2
  let diag_term : ℕ → ℝ := fun n ↦
    x⁻¹ ^ 2 * ((b n) ^ (1 + 2 * κ) * Var[Z n 0; P])
  have h_var_decomp : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (b n) ^ (1 + 2 * κ) * Var[realMellinDeconvEstimator K g (b n) Y n x; P] =
        diag_term n + cov_term n := by
    filter_upwards [eventually_ge_atTop 1, hb_tendsto.eventually (Iic_mem_nhds zero_lt_one)]
      with n hn hb1
    have hbn_pos := hb_pos n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hae_est : realMellinDeconvEstimator K g (b n) Y n x =ᵐ[P]
        fun ω ↦ (n * x)⁻¹ * ∑ j ∈ Finset.range n, Z n j ω := by
      have hall_pos : ∀ᵐ ω ∂P, ∀ j < n, 0 < Y j ω := by
        rw [ae_all_iff]
        intro j
        by_cases hj : j < n
        · exact (hY_pos_ae j).mono fun _ h _ ↦ h
        · exact Filter.Eventually.of_forall fun _ h ↦ False.elim (hj h)
      filter_upwards [hall_pos] with ω hω
      have hint_pb : Integrable (fun p : ℝ ↦ kernelFourier K (p * b n) / mellinOne g p) volume :=
        ((integrable_deconvIntegrand hA hB1 hbn_pos).comp_mul_right' hbn_pos.ne').congr
          (Filter.Eventually.of_forall fun p ↦ by
            simp only [deconvIntegrand_apply, mul_div_cancel_right₀ p hbn_pos.ne'])
      rw [realMellinDeconvEstimator_def,
        mellinDeconvEstimator_eq_sum_deconvKernel K g hbn_pos hint_pb Y n hx hω]
      have hnx_re : (((n : ℂ) * (x : ℂ))⁻¹).re = ((n : ℝ) * x)⁻¹ := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_inv, Complex.ofReal_re]
      have hnx_im : (((n : ℂ) * (x : ℂ))⁻¹).im = 0 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_inv, Complex.ofReal_im]
      rw [Complex.mul_re, hnx_re, hnx_im, zero_mul, sub_zero, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hb_re : ((b n : ℂ)⁻¹).re = (b n)⁻¹ := by rw [← Complex.ofReal_inv, Complex.ofReal_re]
      have hb_im : ((b n : ℂ)⁻¹).im = 0 := by rw [← Complex.ofReal_inv, Complex.ofReal_im]
      rw [Complex.mul_re, hb_re, hb_im, zero_mul, sub_zero]
      dsimp only [Z]; rw [deconvScore_apply]
    rw [ProbabilityTheory.variance_congr hae_est, ProbabilityTheory.variance_const_mul,
      (hZ_stat n).variance_sum_range_eq (hZ_memLp n hb1 2 0) n]
    simp_rw [ProbabilityTheory.covariance_comm (Z n 0)]
    dsimp only [diag_term, cov_term]
    have h_alg1 : (n : ℝ) * (b n) ^ (1 + 2 * κ) *
        ((((n : ℝ) * x)⁻¹) ^ 2 * ((n : ℝ) * Var[Z n 0; P])) =
        x⁻¹ ^ 2 * ((b n) ^ (1 + 2 * κ) * Var[Z n 0; P]) := by
      field_simp [hn_pos.ne', hx.ne']
    have h_alg2 : (n : ℝ) * (b n) ^ (1 + 2 * κ) *
        ((((n : ℝ) * x)⁻¹) ^ 2 *
          (2 * ∑ k ∈ Finset.range n, ((n - (k + 1) : ℕ) : ℝ) * cov[Z n (k + 1), Z n 0; P])) =
        2 * x⁻¹ ^ 2 * ∑ k ∈ Finset.range n,
          (((n - (k + 1) : ℕ) : ℝ) / (n : ℝ)) *
            ((b n) ^ (1 + 2 * κ) * cov[Z n (k + 1), Z n 0; P]) := by
      rw [← mul_assoc ((((n : ℝ) * x)⁻¹) ^ 2) 2 _,
        ← mul_assoc ((n : ℝ) * (b n) ^ (1 + 2 * κ)) (((((n : ℝ) * x)⁻¹) ^ 2) * 2) _,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [mul_pow, inv_pow]
      field_simp [hn_pos.ne', hx.ne']
    rw [mul_add, mul_add, h_alg1, h_alg2]
  let main_ker : ℕ → ℝ := fun n ↦ (b n)⁻¹ *
    ∫ y in Set.Ioi (0 : ℝ), φ n ((Real.log x - Real.log y) / b n) * fY y
  let mean_err : ℕ → ℝ := fun n ↦ x⁻¹ ^ 2 * ((b n) ^ (1 + 2 * κ) * (∫ ω, Z n 0 ω ∂P) ^ 2)
  have hmean_err_tendsto : Tendsto mean_err atTop (𝓝 0) := by
    have h_ev : ∀ᶠ n : ℕ in atTop,
        |mean_err n| ≤ x⁻¹ ^ 2 * (M_1 * D_L1) ^ 2 * b n := by
      filter_upwards [hb_tendsto.eventually (Iic_mem_nhds zero_lt_one)] with n hb1
      have hbn_pos := hb_pos n
      dsimp only [mean_err]
      rw [abs_of_nonneg (by positivity), ← sq_abs (∫ ω, Z n 0 ω ∂P)]
      calc x⁻¹ ^ 2 * ((b n) ^ (1 + 2 * κ) * |∫ ω, Z n 0 ω ∂P| ^ 2)
          ≤ x⁻¹ ^ 2 * ((b n) ^ (1 + 2 * κ) * (M_1 * D_L1 * (b n) ^ (-κ)) ^ 2) := by
            gcongr; exact hZ0_mean_bound n hb1
        _ = x⁻¹ ^ 2 * (M_1 * D_L1) ^ 2 *
              ((b n) ^ (1 + 2 * κ) * ((b n) ^ (-κ) * (b n) ^ (-κ))) := by ring
        _ = x⁻¹ ^ 2 * (M_1 * D_L1) ^ 2 * b n := by
            rw [← Real.rpow_add hbn_pos, ← Real.rpow_add hbn_pos,
              show (1 + 2 * κ + (-κ + -κ) : ℝ) = 1 by ring, Real.rpow_one]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa using hb_tendsto.const_mul (x⁻¹ ^ 2 * (M_1 * D_L1) ^ 2))
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [h_ev] with n hn; simpa [Real.norm_eq_abs] using hn
  have h_diag_eq : ∀ᶠ n : ℕ in atTop,
      diag_term n = (2 * Real.pi * x)⁻¹ ^ 2 * main_ker n - mean_err n := by
    filter_upwards [hb_tendsto.eventually (Iic_mem_nhds zero_lt_one)] with n hb1
    have hbn_pos := hb_pos n
    dsimp only [diag_term, mean_err, main_ker]
    rw [ProbabilityTheory.variance_eq_sub (hZ_memLp n hb1 2 0)]
    have h_sq_int : (∫ ω, (Z n 0 ^ 2) ω ∂P) =
        ((2 * Real.pi) ^ 2)⁻¹ * (b n) ^ (-2 - 2 * κ) *
          (∫ y in Set.Ioi (0 : ℝ), φ n ((Real.log x - Real.log y) / b n) * fY y) := by
      have hfY_dens : Measurable fun y : ℝ ↦ ENNReal.ofReal (fY y) := hfY_meas.ennreal_ofReal
      have hψ_meas := measurable_deconvScore hA hB1 hbn_pos x
      rw [show (∫ ω, (Z n 0 ^ 2) ω ∂P) = ∫ ω, (deconvScore K g (b n) x (Y 0 ω)) ^ 2 ∂P from rfl,
        ← integral_map (hY_meas 0).aemeasurable (hψ_meas.pow_const 2).aestronglyMeasurable,
        hY_law 0, integral_withDensity_eq_integral_toReal_smul hfY_dens
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [ENNReal.toReal_ofReal (hfY_nonneg y), smul_eq_mul, deconvScore_apply]
      dsimp only [φ]
      have hre_sq : ((deconvKernel K g (b n) ((Real.log x - Real.log y) / b n)).re) ^ 2 =
          ‖deconvKernel K g (b n) ((Real.log x - Real.log y) / b n)‖ ^ 2 := by
        rw [← Complex.re_add_im (deconvKernel K g (b n) ((Real.log x - Real.log y) / b n)),
          im_deconvKernel_eq_zero]
        simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have h_int_pull : (∫ p : ℝ, Complex.exp (-I * (p : ℂ) *
            (((Real.log x - Real.log y) / b n : ℝ) : ℂ)) *
          ((b n : ℂ) ^ (κ : ℂ) * kernelFourier K p / mellinOne g (p / b n))) =
          (b n : ℂ) ^ (κ : ℂ) * ∫ p : ℝ, Complex.exp (-I * (p : ℂ) *
            (((Real.log x - Real.log y) / b n : ℝ) : ℂ)) *
            (kernelFourier K p / mellinOne g (p / b n)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by ring)
      rw [mul_pow, hre_sq, deconvKernel_def, norm_mul, norm_inv, hpi_norm, mul_pow, inv_pow,
        h_int_pull, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hbn_pos,
        Complex.ofReal_re, mul_pow]
      have hb_pow : ((b n) ^ 2)⁻¹ = (b n) ^ (-2 - 2 * κ) * ((b n) ^ κ) ^ 2 := by
        rw [← Real.rpow_natCast (b n) 2, ← Real.rpow_neg hbn_pos.le, sq,
          ← Real.rpow_add hbn_pos, ← Real.rpow_add hbn_pos]
        congr 1; push_cast; ring
      rw [hb_pow]; ring
    rw [h_sq_int]
    have hb_cancel : (b n) ^ (1 + 2 * κ) * (((2 * Real.pi) ^ 2)⁻¹ * (b n) ^ (-2 - 2 * κ) *
        ∫ y in Set.Ioi (0 : ℝ), φ n ((Real.log x - Real.log y) / b n) * fY y) =
        ((2 * Real.pi) ^ 2)⁻¹ * ((b n)⁻¹ *
          ∫ y in Set.Ioi (0 : ℝ), φ n ((Real.log x - Real.log y) / b n) * fY y) := by
      have h1 : (b n) ^ (1 + 2 * κ) * (b n) ^ (-2 - 2 * κ) = (b n)⁻¹ := by
        rw [← Real.rpow_add hbn_pos, show (1 + 2 * κ + (-2 - 2 * κ) : ℝ) = -1 by ring,
          Real.rpow_neg_one]
      calc (b n) ^ (1 + 2 * κ) * (((2 * Real.pi) ^ 2)⁻¹ * (b n) ^ (-2 - 2 * κ) *
              ∫ y in Set.Ioi (0 : ℝ), φ n ((Real.log x - Real.log y) / b n) * fY y)
          = ((2 * Real.pi) ^ 2)⁻¹ * ((b n) ^ (1 + 2 * κ) * (b n) ^ (-2 - 2 * κ)) *
              ∫ y in Set.Ioi (0 : ℝ), φ n ((Real.log x - Real.log y) / b n) * fY y := by ring
        _ = ((2 * Real.pi) ^ 2)⁻¹ * (b n)⁻¹ *
              ∫ y in Set.Ioi (0 : ℝ), φ n ((Real.log x - Real.log y) / b n) * fY y := by rw [h1]
        _ = _ := by ring
    rw [mul_sub ((b n) ^ (1 + 2 * κ)), hb_cancel, mul_sub (x⁻¹ ^ 2)]
    simp only [mul_inv, mul_pow]; ring
  obtain ⟨hlem_inf, hlem_inf_lb, hlem_sup, hlem_sup_ub⟩ :=
    lemma1_asymptotic_kernel_integral hA hB1 hfY_meas hfY_nonneg hfY_int hfY_log_bdd
      hb_pos hb_tendsto hx hfY_cont
  let U_ker : ℝ :=
    (2 * Real.pi / C₁ ^ 2) * x * fY x * (∫ p : ℝ, |p| ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) + 1
  have hmain_mem : ∀ᶠ n : ℕ in atTop, main_ker n ∈ Set.Icc (0 : ℝ) U_ker := by
    have hsup_lt : limsup main_ker atTop < U_ker := by dsimp only [U_ker]; linarith [hlem_sup_ub]
    have hM1_nn : 0 ≤ M_1 :=
      (mul_nonneg zero_le_one (hfY_nonneg 1)).trans (hfY_log_bdd 1 zero_lt_one)
    let M_ker : ℝ := M_1 * (2 * Real.pi * c⁻¹ ^ 2 *
      ∫ p : ℝ, (1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2)
    have hbdd_le : atTop.IsBoundedUnder (· ≤ ·) main_ker := by
      refine ⟨M_ker, Filter.eventually_map.mpr ?_⟩
      filter_upwards [hb_tendsto.eventually (Iic_mem_nhds zero_lt_one)] with n hb1
      have hbn_pos := hb_pos n
      let H_n : ℝ → ℂ := fun p ↦
        (b n : ℂ) ^ (κ : ℂ) * kernelFourier K p / mellinOne g (p / b n)
      have hH_norm : ∀ p : ℝ, ‖H_n p‖ ≤ c⁻¹ * ((1 + |p|) ^ κ * ‖kernelFourier K p‖) := by
        intro p
        have hc_pos := hB1.hc
        have hg_inv : ‖mellinOne g (p / b n)‖⁻¹ ≤ c⁻¹ * (1 + |p / b n|) ^ κ := by
          have hg_pos := norm_pos_iff.mpr (mellinOne_ne_zero_of_assumptionB1 hB1 (p / b n))
          have hlow := hB1.hg_lower (p / b n)
          rw [Real.rpow_neg (by positivity)] at hlow
          rw [inv_le_comm₀ hg_pos (by positivity)]
          calc (c⁻¹ * (1 + |p / b n|) ^ κ)⁻¹ = c * ((1 + |p / b n|) ^ κ)⁻¹ := by
                rw [mul_inv, inv_inv]
            _ ≤ ‖mellinOne g (p / b n)‖ := hlow
        have hpb : b n * (1 + |p / b n|) ≤ 1 + |p| := by
          rw [mul_add, mul_one, abs_div, abs_of_pos hbn_pos, mul_div_cancel₀ _ hbn_pos.ne']
          linarith
        have hb_scale : (b n) ^ κ * (1 + |p / b n|) ^ κ ≤ (1 + |p|) ^ κ := by
          rw [← Real.mul_rpow hbn_pos.le (by positivity)]
          exact Real.rpow_le_rpow (by positivity) hpb hA.hκ.le
        dsimp only [H_n]
        rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hbn_pos, Complex.ofReal_re,
          div_eq_mul_inv]
        calc (b n) ^ κ * ‖kernelFourier K p‖ * ‖mellinOne g (p / b n)‖⁻¹
            ≤ (b n) ^ κ * ‖kernelFourier K p‖ * (c⁻¹ * (1 + |p / b n|) ^ κ) := by gcongr
          _ = c⁻¹ * (((b n) ^ κ * (1 + |p / b n|) ^ κ) * ‖kernelFourier K p‖) := by ring
          _ ≤ c⁻¹ * ((1 + |p|) ^ κ * ‖kernelFourier K p‖) := by gcongr
      have hH_cont : Continuous H_n := by
        have hg_ne : ∀ p : ℝ, mellinOne g (p / b n) ≠ 0 :=
          fun p ↦ mellinOne_ne_zero_of_assumptionB1 hB1 (p / b n)
        exact (continuous_const.mul (continuous_kernelFourier
          (integrable_kernel_of_assumptionA hA))).div
          (hB1.hg_diff.continuous.comp (continuous_id.div_const (b n))) hg_ne
      have hH_int : Integrable H_n volume :=
        ((integrable_rpow_one_add_mul_norm_kernelFourier hA).const_mul c⁻¹).mono'
          hH_cont.aestronglyMeasurable (.of_forall hH_norm)
      have hH_sq_pt : ∀ p : ℝ, ‖H_n p‖ ^ 2 ≤
          c⁻¹ ^ 2 * ((1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) := fun p ↦ by
        calc ‖H_n p‖ ^ 2 ≤ (c⁻¹ * ((1 + |p|) ^ κ * ‖kernelFourier K p‖)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hH_norm p) 2
          _ = c⁻¹ ^ 2 * (((1 + |p|) ^ κ) ^ 2 * ‖kernelFourier K p‖ ^ 2) := by ring
          _ = c⁻¹ ^ 2 * ((1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) := by
              rw [← Real.rpow_natCast ((1 + |p|) ^ κ) 2, ← Real.rpow_mul (by positivity),
                Nat.cast_ofNat, mul_comm κ 2]
      have hH_sq_int : Integrable (fun p : ℝ ↦ ‖H_n p‖ ^ 2) volume :=
        ((integrable_rpow_two_mul_norm_sq_kernelFourier hA).const_mul (c⁻¹ ^ 2)).mono'
          (hH_cont.norm.pow 2).aestronglyMeasurable (.of_forall fun p ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hH_sq_pt p)
      have hH_L2 : MemLp H_n 2 volume :=
        (memLp_two_iff_integrable_sq_norm hH_cont.aestronglyMeasurable).mpr hH_sq_int
      obtain ⟨hψ_sq_int, hψ_sq_val⟩ := plancherel_inv_two_pi_integral_norm_sq hH_int hH_L2
      have hφ_eq : ∀ u : ℝ, φ n u = (2 * Real.pi) ^ 2 *
          ‖(2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ, Complex.exp (-I * (p : ℂ) * (u : ℂ)) * H_n p‖ ^ 2 :=
        fun u ↦ by
          dsimp only [φ, H_n]
          rw [norm_mul, norm_inv, hpi_norm, mul_pow ((2 * Real.pi)⁻¹), inv_pow, ← mul_assoc,
            mul_inv_cancel₀ (by positivity), one_mul]
      have hφ_int : Integrable (φ n) volume := by
        rw [show φ n = fun u : ℝ ↦ (2 * Real.pi) ^ 2 *
            ‖(2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ, Complex.exp (-I * (p : ℂ) * (u : ℂ)) * H_n p‖ ^ 2
          from funext hφ_eq]
        exact hψ_sq_int.const_mul ((2 * Real.pi) ^ 2)
      have hφ_int_le : (∫ u : ℝ, φ n u) ≤
          2 * Real.pi * c⁻¹ ^ 2 * ∫ p : ℝ, (1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2 := by
        rw [show φ n = fun u : ℝ ↦ (2 * Real.pi) ^ 2 *
            ‖(2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ, Complex.exp (-I * (p : ℂ) * (u : ℂ)) * H_n p‖ ^ 2
          from funext hφ_eq, integral_const_mul, hψ_sq_val]
        have hH_int_le : (∫ p : ℝ, ‖H_n p‖ ^ 2) ≤
            c⁻¹ ^ 2 * ∫ p : ℝ, (1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2 :=
          (integral_mono hH_sq_int
            ((integrable_rpow_two_mul_norm_sq_kernelFourier hA).const_mul (c⁻¹ ^ 2)) hH_sq_pt).trans
            (integral_const_mul _ _).le
        have h1 : (2 * Real.pi) ^ 2 * ((2 * Real.pi)⁻¹ * ∫ p : ℝ, ‖H_n p‖ ^ 2) =
            2 * Real.pi * ∫ p : ℝ, ‖H_n p‖ ^ 2 := by field_simp [Real.pi_ne_zero]
        rw [h1]
        calc 2 * Real.pi * ∫ p : ℝ, ‖H_n p‖ ^ 2
            ≤ 2 * Real.pi *
                (c⁻¹ ^ 2 * ∫ p : ℝ, (1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hH_int_le (by positivity)
          _ = _ := by ring
      let h : ℝ → ℝ := fun z ↦ Real.exp z * fY (Real.exp z)
      have h_prod_int : Integrable (fun u : ℝ ↦ φ n u * h (Real.log x - b n * u)) volume := by
        refine (hφ_int.const_mul M_1).mono' ?_ (.of_forall fun u ↦ ?_)
        · exact hφ_int.aestronglyMeasurable.mul
            (((Real.measurable_exp.mul (hfY_meas.comp Real.measurable_exp)).comp
              (measurable_const.sub (measurable_const.mul measurable_id))).aestronglyMeasurable)
        · have hh_nn : 0 ≤ h (Real.log x - b n * u) :=
            mul_nonneg (Real.exp_nonneg _) (hfY_nonneg _)
          have hφ_nn : 0 ≤ φ n u := by dsimp only [φ]; positivity
          rw [Real.norm_of_nonneg (mul_nonneg hφ_nn hh_nn), mul_comm]
          exact mul_le_mul_of_nonneg_right (hfY_log_bdd _ (Real.exp_pos _)) hφ_nn
      dsimp only [main_ker]
      rw [cov_Ioi_mul_density_eq hbn_pos (φ n)]
      calc (∫ u : ℝ, φ n u * h (Real.log x - b n * u))
          ≤ ∫ u : ℝ, M_1 * φ n u := integral_mono h_prod_int (hφ_int.const_mul M_1) fun u ↦ by
            have hφ_nn : 0 ≤ φ n u := by dsimp only [φ]; positivity
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (hfY_log_bdd _ (Real.exp_pos _)) hφ_nn
        _ = M_1 * ∫ u : ℝ, φ n u := integral_const_mul M_1 _
        _ ≤ M_ker := mul_le_mul_of_nonneg_left hφ_int_le hM1_nn
    filter_upwards [eventually_lt_of_limsup_lt hsup_lt hbdd_le] with n hn
    exact ⟨mul_nonneg (inv_nonneg.mpr (hb_pos n).le) (setIntegral_nonneg measurableSet_Ioi
      fun y _ ↦ mul_nonneg (sq_nonneg _) (hfY_nonneg y)), hn.le⟩
  have h_tot_eq : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (b n) ^ (1 + 2 * κ) * Var[realMellinDeconvEstimator K g (b n) Y n x; P] =
        (2 * Real.pi * x)⁻¹ ^ 2 * main_ker n + (cov_term n - mean_err n) := by
    filter_upwards [h_var_decomp, h_diag_eq] with n h1 h2
    rw [h1, h2]; ring
  have h_err_tot : Tendsto (fun n : ℕ ↦ cov_term n - mean_err n) atTop (𝓝 0) := by
    simpa using hcov_tendsto.sub hmean_err_tendsto
  have h_err_mem : ∀ᶠ n : ℕ in atTop, cov_term n - mean_err n ∈ Set.Icc (-1 : ℝ) 1 :=
    h_err_tot.eventually (Icc_mem_nhds (by norm_num) (by norm_num))
  let α_c : ℝ := (2 * Real.pi * x)⁻¹ ^ 2
  have hα_nn : 0 ≤ α_c := sq_nonneg _
  have h_scaled_mem : ∀ᶠ n : ℕ in atTop, α_c * main_ker n ∈ Set.Icc (0 : ℝ) (α_c * U_ker) :=
    hmain_mem.mono fun _ h ↦ ⟨mul_nonneg hα_nn h.1, mul_le_mul_of_nonneg_left h.2 hα_nn⟩
  have hmain_bdd_le : atTop.IsBoundedUnder (· ≤ ·) main_ker :=
    ⟨U_ker, Filter.eventually_map.mpr (hmain_mem.mono fun _ h ↦ h.2)⟩
  have hmain_bdd_ge : atTop.IsBoundedUnder (· ≥ ·) main_ker :=
    ⟨0, Filter.eventually_map.mpr (hmain_mem.mono fun _ h ↦ h.1)⟩
  have h_alpha_prod : α_c * (2 * Real.pi * x * fY x) = fY x / (2 * Real.pi * x) := by
    dsimp only [α_c]; field_simp [Real.pi_ne_zero, hx.ne']
  have h_tot_liminf :
      liminf (fun n : ℕ ↦ (n : ℝ) * (b n) ^ (1 + 2 * κ) *
        Var[realMellinDeconvEstimator K g (b n) Y n x; P]) atTop = σ₁_sq := by
    rw [liminf_congr h_tot_eq]
    have hle1 := le_liminf_add_of_eventually_mem_Icc h_scaled_mem h_err_mem
    have hle2 := liminf_add_le_liminf_add_limsup_of_eventually_mem_Icc h_scaled_mem h_err_mem
    simp only [h_err_tot.liminf_eq, h_err_tot.limsup_eq, add_zero] at hle1 hle2
    rw [le_antisymm hle2 hle1,
      liminf_const_mul_of_nonneg hα_nn hmain_bdd_ge hmain_bdd_le.isCoboundedUnder_ge,
      show main_ker = fun n : ℕ ↦ (b n)⁻¹ *
        ∫ y in Set.Ioi (0 : ℝ), φ n ((Real.log x - Real.log y) / b n) * fY y from rfl,
      hlem_inf, ← mul_assoc, h_alpha_prod]
  have h_tot_limsup :
      limsup (fun n : ℕ ↦ (n : ℝ) * (b n) ^ (1 + 2 * κ) *
        Var[realMellinDeconvEstimator K g (b n) Y n x; P]) atTop = σ₂_sq := by
    rw [limsup_congr h_tot_eq]
    have hle1 := limsup_add_le_of_eventually_mem_Icc h_scaled_mem h_err_mem
    have hle2 := liminf_add_limsup_le_limsup_add_of_eventually_mem_Icc h_err_mem h_scaled_mem
    have hcomm : (fun n : ℕ ↦ cov_term n - mean_err n + α_c * main_ker n) =
        fun n : ℕ ↦ α_c * main_ker n + (cov_term n - mean_err n) := funext fun _ ↦ add_comm _ _
    rw [hcomm] at hle2
    simp only [h_err_tot.liminf_eq, h_err_tot.limsup_eq, add_zero, zero_add] at hle1 hle2
    rw [le_antisymm hle1 hle2,
      limsup_const_mul_of_nonneg hα_nn hmain_bdd_le hmain_bdd_ge.isCoboundedUnder_le,
      show main_ker = fun n : ℕ ↦ (b n)⁻¹ *
        ∫ y in Set.Ioi (0 : ℝ), φ n ((Real.log x - Real.log y) / b n) * fY y from rfl,
      hlem_sup, ← mul_assoc, h_alpha_prod]
  have hσ_le : σ₁_sq ≤ σ₂_sq := by
    rw [← h_tot_liminf, ← h_tot_limsup]
    refine liminf_le_limsup
      ⟨α_c * U_ker + 1, Filter.eventually_map.mpr (by
        filter_upwards [h_tot_eq, h_scaled_mem, h_err_mem] with n h1 h2 h3
        rw [h1]; linarith [h2.2, h3.2])⟩
      ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.rpow_pos_of_pos (hb_pos n) _).le)
          (ProbabilityTheory.variance_nonneg _ _))⟩
  refine ⟨h_tot_liminf, h_tot_limsup, hσ_le, ?_, ?_, hC₁_pos, hC₁_le_C₂⟩
  · have h1 : (fY x / (2 * Real.pi * x * C₂ ^ 2)) *
        (∫ p : ℝ, |p| ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) =
        α_c * ((2 * Real.pi / C₂ ^ 2) * x * fY x *
          (∫ p : ℝ, |p| ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2)) := by
      dsimp only [α_c]; field_simp [Real.pi_ne_zero, hx.ne', hC₂_pos.ne']
    have h2 : σ₁_sq = α_c * (2 * Real.pi * x * fY x * liminf I_spec atTop) := by
      dsimp only [σ₁_sq]; rw [← mul_assoc, h_alpha_prod]
    rw [h1, h2, ← hlem_inf]
    exact mul_le_mul_of_nonneg_left hlem_inf_lb hα_nn
  · have h1 : (fY x / (2 * Real.pi * x * C₁ ^ 2)) *
        (∫ p : ℝ, |p| ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) =
        α_c * ((2 * Real.pi / C₁ ^ 2) * x * fY x *
          (∫ p : ℝ, |p| ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2)) := by
      dsimp only [α_c]; field_simp [Real.pi_ne_zero, hx.ne', hC₁_pos.ne']
    have h2 : σ₂_sq = α_c * (2 * Real.pi * x * fY x * limsup I_spec atTop) := by
      dsimp only [σ₂_sq]; rw [← mul_assoc, h_alpha_prod]
    rw [h1, h2, ← hlem_sup]
    exact mul_le_mul_of_nonneg_left hlem_sup_ub hα_nn

end AsymptoticVariance

end Papers.arxiv_2403_13410
